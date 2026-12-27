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
private def s31168 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159514787880) (lf 972874283515314224) (lf 90117)) (node (lf 88859811120685952352403462) (lf 981890277923356712) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 8412679184486756958292) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023603) (lf 107757508788232) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 900825487650652224) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 8412616112101741101100) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573102740) (lf 1130534357749841932) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3227913) (lf 747674510937079820) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 9150539923744552026166) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029609626) (lf 1130534359494672422) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277119) (lf 999880488116797460) (lf 3277119) (lf 3277119))) (node (node (lf 10478164998020239933460) (lf 954873077803057176) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 8412634141899923931268) (lf 8486421113790339317824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214755541699262988326) (lf 999880487445102600) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539307) (lf 882793494874718240) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1138823) (lf 864785690750451723) (lf 107759119417412) (lf 1138823)) (node (lf 57727649128457) (lf 1035940071326973992) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214727) (lf 9150611998930776129622) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 999917870841004040) (lf 974951) (lf 974951))) (node (node (lf 385041) (lf 1116998269764829248) (lf 385041) (lf 385041)) (node (lf 26941055115281) (lf 8412679162496524402732) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108007568621101266) (lf 137998776188950) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3211543) (lf 999876090070286348) (lf 3211543) (lf 3211543))) (node (node (lf 30238247673875) (lf 109955994943512) (lf 30238247673875) (lf 30238247673875)) (node (lf 532535) (lf 963875879145439290) (lf 532535) (lf 532535)) (node (lf 1826911) (lf 138001863196740) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 972878684648833046) (lf 3342663) (lf 3342663))) (node (node (lf 10805829783) (lf 116555346771992) (lf 10805829783) (lf 10805829783)) (node (lf 48933703852103) (lf 8486529200181396406336) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731139051561) (lf 101165404733448) (lf 57731139051561) (lf 57731139051561)) (node (lf 3219847) (lf 828759099465662500) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 954863185889493046) (lf 118754235842640) (lf 1409392645)) (node (lf 94569476931722) (lf 125351439925288) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839167571) (lf 138003608412254) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583256) (lf 8191020978444014092300) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 1117002668079775816) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 1026920777309962294) (lf 1466531) (lf 1466531)) (node (lf 66526426767385) (lf 1130522264061280282) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277089) (lf 693635711844433940) (lf 3277089) (lf 3277089))) (node (node (lf 18143619768341) (lf 981879282806915096) (lf 18143619768341) (lf 18143619768341)) (node (lf 4765294659) (lf 1026932871938015290) (lf 4765294659) (lf 4765294659)) (node (lf 14899970208) (lf 138003608223824) (lf 14899970208) (lf 14899970208)) (node (lf 3424597) (lf 6272631660065350516762) (lf 3424597) (lf 3424597))) (node (node (lf 2886000675) (lf 94561892663336) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527523827993837576) (lf 954873079279550536) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315497005) (lf 765702099425329160) (lf 7315497005) (lf 7315497005)) (node (lf 94560952975371) (lf 828759099599880230) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 22541666164741) (lf 112159514787898) (lf 22541666164741) (lf 22541666164741)) (node (lf 95119232770189) (lf 981879282807029804) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 138003205521416) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16779149532) (lf 6125039685380314759180) (lf 16779149532) (lf 16779149532))) (node (node (lf 10805715085) (lf 116557561544788) (lf 10805715085) (lf 10805715085)) (node (lf 7986405415) (lf 8043681236124437119030) (lf 7986405415) (lf 7986405415)) (node (lf 52233044189211) (lf 138001058660388) (lf 52233044189211) (lf 52233044189211)) (node (lf 3391789) (lf 8191102047635353419796) (lf 3391789) (lf 3391789))) (node (node (lf 6107127827) (lf 116553870163992) (lf 6107127827) (lf 6107127827)) (node (lf 112713432342723) (lf 1035953265466703930) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280612) (lf 76970511663112) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3318163) (lf 972862188887408666) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 1026920777309929512) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291233317385788735498) (lf 8486457149184428113996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960177) (lf 101166478606344) (lf 16040960177) (lf 16040960177)) (node (lf 125353654517784) (lf 999890383721447462) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 155659) (lf 117657073008680) (lf 107764488405060) (lf 155659)) (node (lf 1035927981061849222) (lf 1116998268757737512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 8412697198885266473044) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 111055641034760) (lf 1859795) (lf 1859795))) (node (node (lf 5167521805) (lf 963875882433953856) (lf 5167521805) (lf 5167521805)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 1130494775867523092) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178765) (lf 7969759128750899150860) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 125353654567012) (lf 1220629) (lf 1220629)) (node (lf 3959840795) (lf 963870382929657910) (lf 3959840795) (lf 3959840795)) (node (lf 6241869909) (lf 138000118366250) (lf 6241869909) (lf 6241869909)) (node (lf 3440961) (lf 828747003898052630) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 1035937872303685656) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 8043735284817523802176) (lf 56629748359235) (lf 56629748359235)) (node (lf 130857387704486) (lf 765694402843820040) (lf 130857387704486) (lf 130857387704486)) (node (lf 3359091) (lf 87967910199328) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 918828891312324652) (lf 972885278631592004) (lf 1204363)) (node (lf 1400875) (lf 1026937269984591912) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 9150612001129799385178) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 5682263784414951669772) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 918844284475113544) (lf 647215) (lf 647215)) (node (lf 11215908654132681310224) (lf 981879283881033772) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1108007568621101206) (lf 137998776467478) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3326231) (lf 6493929535256949604372) (lf 3326231) (lf 3326231))) (node (node (lf 84022336846697872777953286) (lf 119852807553048) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 450607) (lf 105560230330426) (lf 450607) (lf 450607)) (node (lf 14967070935) (lf 1130534361507938372) (lf 14967070935) (lf 14967070935)) (node (lf 3375437) (lf 882787995705966614) (lf 3375437) (lf 3375437))) (node (node (lf 14966579351) (lf 1035945568885194776) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 9150620994035402981440) (lf 48933166964745) (lf 48933166964745)) (node (lf 58830516477995) (lf 84667764260872) (lf 58830516477995) (lf 58830516477995)) (node (lf 3441021) (lf 101166076461092) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074117765) (lf 1026920777309929483) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350187) (lf 819749694074175532) (lf 33538393350187) (lf 33538393350187)) (node (lf 14698586323) (lf 137999044263944) (lf 14698586323) (lf 14698586323)) (node (lf 16712122552) (lf 6051207673089068548108) (lf 16712122552) (lf 16712122552))) (node (node (lf 7600842271574581133446) (lf 1026932874555457612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416606373) (lf 7379562420672666271798) (lf 12416606373) (lf 12416606373)) (node (lf 119311441764553) (lf 1130493677161185312) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162407) (lf 6272613642368306118676) (lf 3162407) (lf 3162407))) (node (node (lf 48930482233367) (lf 864791188308672536) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235326147) (lf 981901273039798330) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 1130534363252768862) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 747682205236772890) (lf 3359063) (lf 3359063))) (node (node (lf 6644129827) (lf 954857684640038952) (lf 6644129827) (lf 6644129827)) (node (lf 1646788) (lf 8486466154184659615816) (lf 1646788) (lf 1646788)) (node (lf 15906676941) (lf 999889283538255880) (lf 15906676941) (lf 15906676941)) (node (lf 9060171800) (lf 909828290939273254) (lf 9060171800) (lf 9060171800)))) (node (node (node (lf 40134926016521) (lf 119852807700491) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 1116987273641410604) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 1130484879725854732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 210014640652382) (lf 7453205258689818394636) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9150485880549023481910) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1130525563267301412) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178801) (lf 792714905257377812) (lf 3178801) (lf 3178801))) (node (node (lf 86871821664394) (lf 126450682773528) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 1117019159478976570) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307497435301) (lf 76972793364488) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391845) (lf 738678306798600224) (lf 3391845) (lf 3391845))) (node (node (lf 15369281699) (lf 109955995090984) (lf 15369281699) (lf 15369281699)) (node (lf 927853687049044106) (lf 8412679180088710447180) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1949872) (lf 999892582073188360) (lf 1949872) (lf 1949872)) (node (lf 9329000472) (lf 882806693443436586) (lf 9329000472) (lf 9329000472))))) (node (node (node (node (lf 548883) (lf 126453166161960) (lf 111063023288394) (lf 548883)) (node (lf 22542605918217) (lf 981894675969933352) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464460) (lf 1026937270387376212) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 991349) (lf 6979895304) (lf 991349) (lf 991349))) (node (node (lf 95117487743109) (lf 1026926277217255488) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040468655) (lf 8486421102795223040044) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151174) (lf 137998642053140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162383) (lf 882806691430170636) (lf 3162383) (lf 3162383))) (node (node (lf 5704458261) (lf 1117019159478976523) (lf 5704458261) (lf 5704458261)) (node (lf 4094124077) (lf 1026920777712959542) (lf 4094124077) (lf 4094124077)) (node (lf 761941) (lf 138000118644778) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 7969714098252183502870) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 981896874993221656) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821732469624815622) (lf 9150539929242110165056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 82468069883912) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375481) (lf 828753601907441700) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 1026915282369413164) (lf 1071967769371164742) (lf 1597587)) (node (lf 58827831861283) (lf 981902372551442472) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 1117018059967381604) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 6272559594774731063308) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 981894678989979720) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 9150611975841031946284) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1130494776270176282) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 7969669061156398088212) (lf 3277083) (lf 3277083))) (node (node (lf 100615985488019) (lf 136347495235608) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187618913386528) (lf 963880277192015930) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14967038111) (lf 138003608223814) (lf 14967038111) (lf 14967038111)) (node (lf 3490125) (lf 999881587628425238) (lf 3490125) (lf 3490125))) (node (node (lf 4362346521) (lf 1117012562409111576) (lf 4362346521) (lf 4362346521)) (node (lf 44535120437257) (lf 8043699260418551283784) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355929156955920744490) (lf 765699900402040840) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3359103) (lf 972867686445547556) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 100064887128118) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 8412535047308448284716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134467) (lf 137999849668616) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 6051225687487578062860) (lf 2056411) (lf 2056411))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 3288473613) (lf 3288473613)) (node (lf 12349489316) (lf 8043645207327418089526) (lf 12349489316) (lf 12349489316)) (node (lf 136903762043081) (lf 137999447277600) (lf 136903762043081) (lf 136903762043081)) (node (lf 3309863) (lf 7453205263087864905748) (lf 3309863) (lf 3309863))) (node (node (lf 48929945329673) (lf 963870381587218456) (lf 48929945329673) (lf 48929945329673)) (node (lf 46734412161093) (lf 981902372551442490) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 693631310173929480) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 6494019610548032061466) (lf 3227993) (lf 3227993))) (node (node (lf 12013838499) (lf 94565113888808) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 8486529204579442917448) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960551) (lf 101166210138120) (lf 7449960551) (lf 7449960551)) (node (lf 109960223064088) (lf 101166210678822) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 79791760605864921497911300) (lf 126452897726522) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 7896071249239915102252) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 1130494775330652172) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 7453223273088327909388) (lf 3227907) (lf 3227907))) (node (node (lf 3422773267) (lf 117657073172566) (lf 3422773267) (lf 3422773267)) (node (lf 828762948696850582) (lf 8412634131997808754742) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765561280206010400794) (lf 1130500274633703462) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3359031) (lf 882786896194338836) (lf 3359031) (lf 3359031))) (node (node (lf 981871590588432522) (lf 918839882200645656) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377215173) (lf 7896107289032050409536) (lf 125908377215173) (lf 125908377215173)) (node (lf 1062975421309026468) (lf 747678904554258440) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3539301) (lf 8191102054232423186464) (lf 3539301) (lf 3539301))) (node (node (lf 15369281669) (lf 125351036928040) (lf 15369281669) (lf 15369281669)) (node (lf 1679437) (lf 981896876067078220) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 107764488110088) (lf 974947) (lf 974947)) (node (lf 100059182333963) (lf 7969876238833885413418) (lf 100059182333963) (lf 100059182333963))))) (node (node (node (node (lf 1138821) (lf 136348770959400) (lf 130854232637544) (lf 1138821)) (node (lf 57727112241161) (lf 1117002666804314152) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 8412697199984778100822) (lf 5436465227) (lf 5436465227)) (node (lf 991351) (lf 111057654333448) (lf 991351) (lf 991351))) (node (node (lf 7527046280383705464964) (lf 1035933476740448320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 8043735273822407524396) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 1130494776001740822) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 101164465848332) (lf 3293455) (lf 3293455))) (node (node (lf 14295408773) (lf 94560953106456) (lf 14295408773) (lf 14295408773)) (node (lf 499757) (lf 1116992771199942710) (lf 499757) (lf 499757)) (node (lf 14832853197) (lf 138000521101360) (lf 14832853197) (lf 14832853197)) (node (lf 3211591) (lf 738672809240461334) (lf 3211591) (lf 3211591))) (node (node (lf 253975) (lf 963886874261880856) (lf 253975) (lf 253975)) (node (lf 44535120453701) (lf 8412697187890150195264) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500754985) (lf 999881586956746760) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473785) (lf 747687705076613156) (lf 3473785) (lf 3473785)))) (node (node (node (lf 872488965) (lf 1116987274916986924) (lf 118754235842630) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 1035947767908483112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1513254010252525584) (lf 137999716098084) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1117028512710705334) (lf 666609715362562060) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1433739) (lf 1035937874786959432) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 864791188308705334) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882073) (lf 1130511268944838682) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490077) (lf 6125012668180596998164) (lf 3490077) (lf 3490077))) (node (node (lf 963857191810515078) (lf 900814488306286616) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953518240) (lf 109958276907066) (lf 12953518240) (lf 12953518240)) (node (lf 14967054497) (lf 1130522267282505802) (lf 14967054497) (lf 14967054497)) (node (lf 3260753) (lf 720660607472500762) (lf 3260753) (lf 3260753))) (node (node (lf 105563922088080) (lf 126450951569432) (lf 105563922088080) (lf 105563922088080)) (node (lf 57730333810761) (lf 9150503904843137646664) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742797) (lf 972865486348091400) (lf 7315742797) (lf 7315742797)) (node (lf 9059893259) (lf 7453250308979743342630) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 319495) (lf 105557411708939) (lf 319495) (lf 319495)) (node (lf 90673421238057828838834188) (lf 900814488306401324) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8043744303020015894674) (lf 138001863180296) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1711431637323710524) (lf 693631313126834188) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5435957257) (lf 1035944471588290644) (lf 5435957257) (lf 5435957257)) (node (lf 12349374612) (lf 9150449851752004452406) (lf 12349374612) (lf 12349374612)) (node (lf 16711885001) (lf 1130534359092019232) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 6494001592850987663380) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 1116992771199516696) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 1026940568519524410) (lf 55531042021381) (lf 55531042021381)) (node (lf 1035953273856082082) (lf 765688905285599240) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473755) (lf 999900282681540634) (lf 3473755) (lf 3473755))) (node (node (lf 15235080355) (lf 900819985864507432) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 9150620998433449492552) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 999890383049900040) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 117656804573208) (lf 972868784883286054) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 221195) (lf 7114014731) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573217476) (lf 137998105100300) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3350935) (lf 828753600296828940) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 1035947767908483083) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685179542) (lf 8043735279319965663286) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 122610245066907) (lf 1130514568285077542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3506491) (lf 81370840350740) (lf 3506491) (lf 3506491))) (node (node (lf 1812111373) (lf 1026926274868150296) (lf 1812111373) (lf 1812111373)) (node (lf 117111747289221) (lf 7822338327135587500096) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 81368558239752) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391851) (lf 999900283084193824) (lf 3391851) (lf 3391851))) (node (node (lf 88858040197222780681601030) (lf 900825483422728232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162629) (lf 1035940071595622476) (lf 59928820162629) (lf 59928820162629)) (node (lf 13651122103079349665842) (lf 122058139484168) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 105557411561483) (lf 972870984980430890) (lf 105557411561483) (lf 105557411561483)))))) (node (node (node (node (node (lf 155653) (lf 116557292929064) (lf 107764488126532) (lf 155653)) (node (lf 127005875298467) (lf 1026926274868150312) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 8486466160781729382484) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 972885277557686280) (lf 2056419) (lf 2056419))) (node (node (lf 1400971) (lf 918839882200645643) (lf 1400971) (lf 1400971)) (node (lf 385067) (lf 8486403088396713525292) (lf 385067) (lf 385067)) (node (lf 1761367) (lf 1130485979774369812) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 6494019602851450667020) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 1035953265466703883) (lf 12013756563) (lf 12013756563)) (node (lf 16711688377) (lf 8043744286519220420662) (lf 16711688377) (lf 16711688377)) (node (lf 9224362949183415074970) (lf 1130500274902138922) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309887) (lf 5903651740395191353366) (lf 3309887) (lf 3309887))) (node (node (lf 10478164998020239933452) (lf 963880277192015896) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 8412670170696942895236) (lf 918839884214009920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 81370839941128) (lf 131407143526567) (lf 131407143526567)) (node (lf 3285391) (lf 87966299504672) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 864785695783780396) (lf 972885277557784644) (lf 1204359)) (node (lf 10920940892388331929636) (lf 112157300195368) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989323) (lf 1035945569153761366) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 118754235842568) (lf 974935) (lf 974935))) (node (node (lf 647185) (lf 1116998268757737483) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 963864885371519020) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999917878962176150) (lf 1130514567211335702) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227927) (lf 5682272796012252938260) (lf 3227927) (lf 3227927))) (node (node (lf 30238650343447) (lf 112155286634520) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873567) (lf 981890277923356730) (lf 3959873567) (lf 3959873567)) (node (lf 6376087639) (lf 138001863278660) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 999900282413105174) (lf 3457353) (lf 3457353))) (node (node (lf 14966595743) (lf 1117009263874179096) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 1026926275271098432) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 882790193923571720) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375485) (lf 7969786163542802956324) (lf 3375485) (lf 3375485)))) (node (node (node (lf 2483134469) (lf 963870384875814966) (lf 122052770775120) (lf 2483134469)) (node (lf 95668988559498) (lf 1117018059967332392) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107603027) (lf 137998104625160) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988130267224) (lf 666609717644263436) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1433759) (lf 954875280517398604) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 1035927976698921014) (lf 1466515) (lf 1466515)) (node (lf 12691760790363645214744) (lf 1130525562596212762) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3359011) (lf 7969687075554907602964) (lf 3359011) (lf 3359011))) (node (node (lf 13745439023113) (lf 1026915279751708696) (lf 13745439023113) (lf 13745439023113)) (node (lf 5033746499) (lf 112157300195386) (lf 5033746499) (lf 5033746499)) (node (lf 14899937440) (lf 16845176912) (lf 14899937440) (lf 14899937440)) (node (lf 3473749) (lf 6493992588950267789338) (lf 3473749) (lf 3473749))) (node (node (lf 3422871587) (lf 864785690750451752) (lf 3422871587) (lf 3422871587)) (node (lf 99135754527527676485861384) (lf 9150539933640156676168) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941733) (lf 792723697592205320) (lf 1941733) (lf 1941733)) (node (lf 94567328481304) (lf 792724800862027814) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 40133852209157) (lf 116557292929082) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739125901) (lf 1026915279751823404) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 138003608223752) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974959) (lf 6272613637970259607564) (lf 974959) (lf 974959))) (node (node (lf 11879456909) (lf 1117009264881107028) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 8412616117599299239990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 51133398212635) (lf 137999715713060) (lf 51133398212635) (lf 51133398212635)) (node (lf 3440941) (lf 747678908983590932) (lf 3440941) (lf 3440941))) (node (node (lf 6107389979) (lf 117653516009496) (lf 6107389979) (lf 6107389979)) (node (lf 117111478853827) (lf 125351439925306) (lf 117111478853827) (lf 117111478853827)) (node (lf 107598678076771388835266596) (lf 909804095508938760) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342687) (lf 999883786651680794) (lf 3342687) (lf 3342687))) (node (node (lf 10773096719422698307588) (lf 100062672109608) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 113813212455107) (lf 954875278302806092) (lf 113813212455107) (lf 113813212455107)) (node (lf 1949932) (lf 882798990016725000) (lf 1949932) (lf 1949932)) (node (lf 126452897726488) (lf 828759099868315690) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 286731) (lf 119856096297000) (lf 12348686406) (lf 286731)) (node (lf 1035927981531652230) (lf 918844280247222312) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472097464516) (lf 981901274113589332) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1859763) (lf 5369282568) (lf 1859763) (lf 1859763))) (node (node (lf 5167489029) (lf 963875879145439243) (lf 5167489029) (lf 5167489029)) (node (lf 909359) (lf 7896125292435443646508) (lf 909359) (lf 909359)) (node (lf 65427317907527) (lf 1130496974890811412) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195149) (lf 765688909446594572) (lf 3195149) (lf 3195149))) (node (node (lf 1677893651) (lf 1117018059967332363) (lf 1677893651) (lf 1677893651)) (node (lf 3959775259) (lf 9150548930943806783542) (lf 3959775259) (lf 3959775259)) (node (lf 6241869901) (lf 1130514568553513002) (lf 6241869901) (lf 6241869901)) (node (lf 3473729) (lf 8191048005539336503318) (lf 3473729) (lf 3473729))) (node (node (lf 2214846491) (lf 109958276907032) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 8412670166292385923136) (lf 56630687899719) (lf 56630687899719)) (node (lf 135255434215590) (lf 792716001010696200) (lf 135255434215590) (lf 135255434215590)) (node (lf 3391859) (lf 999887085186564128) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 954857684640038923) (lf 111056043720774) (lf 1335435)) (node (lf 32438613270563) (lf 1035944469373550632) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449862223) (lf 1035947768177016922) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 5903624713299868942348) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 954873081225707592) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 9150566939844758159404) (lf 106114751783085) (lf 106114751783085)) (node (lf 1108007568553951382) (lf 1130534358420930582) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490073) (lf 828744804740546580) (lf 3490073) (lf 3490073))) (node (node (lf 84023517438318590189256710) (lf 125351036780568) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732417493144888000542) (lf 1116998268757737530) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 14967070927) (lf 138002265882694) (lf 14967070927) (lf 14967070927)) (node (lf 3391821) (lf 82468741365782) (lf 3391821) (lf 3391821))) (node (node (lf 999887088878043286) (lf 117654858416152) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 57729259986953) (lf 1116998268758081600) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164705535475786) (lf 999883785980035080) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3473789) (lf 7969876235535350530084) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221601413) (lf 1026920779927552054) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 87968782221320) (lf 14295916739) (lf 14295916739)) (node (lf 136905708208312) (lf 6124994649384040972300) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1187857) (lf 1035940071326973963) (lf 1187857) (lf 1187857)) (node (lf 12416606357) (lf 7527136373262611120182) (lf 12416606357) (lf 12416606357)) (node (lf 136903762043093) (lf 1130494776672829472) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211559) (lf 6493974571253223391252) (lf 3211559) (lf 3211559))) (node (node (lf 48929945346057) (lf 900819985864507416) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161633475) (lf 1026937269984591930) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 138004682096744) (lf 7181475939) (lf 7181475939)) (node (lf 3424599) (lf 7453232287984164061210) (lf 3424599) (lf 3424599))) (node (node (lf 87650737709102135901454371) (lf 981879282806915112) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1769673) (lf 963880278534307912) (lf 1769673) (lf 1769673)) (node (lf 15906676909) (lf 90166933094408) (lf 15906676909) (lf 15906676909)) (node (lf 9328607256) (lf 101166210482214) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 40134926082057) (lf 119856096297018) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 7379562415175108132908) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 1130485979237498892) (lf 119311307530437) (lf 119311307530437)) (node (lf 3162371) (lf 7969714092754625363980) (lf 3162371) (lf 3162371))) (node (node (lf 1543675923) (lf 1035945568885194763) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 7822338321638029361206) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765570287955625001034) (lf 137999715991588) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211569) (lf 972878684514615316) (lf 3211569) (lf 3211569))) (node (node (lf 981871590588432522) (lf 7114014744) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377182403) (lf 136347495776314) (lf 125908377182403) (lf 125908377182403)) (node (lf 129757741859012) (lf 675621309442588680) (lf 129757741859012) (lf 129757741859012)) (node (lf 3424613) (lf 6272640670563140157472) (lf 3424613) (lf 3424613))) (node (node (lf 11611185285) (lf 112155286781992) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 963882477557563468) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1933488) (lf 101166881308680) (lf 1933488) (lf 1933488)) (node (lf 136348502523928) (lf 909828291207708714) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 548899) (lf 9329000488) (lf 12348883024) (lf 548899)) (node (lf 57727112241189) (lf 1026930672914726952) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854107422429315212) (lf 9150611997831264501844) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958565) (lf 130849266253832) (lf 958565) (lf 958565))) (node (node (lf 112711552868493) (lf 1026926274868150283) (lf 112711552868493) (lf 112711552868493)) (node (lf 11745452199) (lf 918828889097732140) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 1130488178931875862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211535) (lf 909828289194442764) (lf 3211535) (lf 3211535))) (node (node (lf 5704425477) (lf 1117019160754192486) (lf 5704425477) (lf 5704425477)) (node (lf 499771) (lf 9150611981338590085174) (lf 499771) (lf 499771)) (node (lf 761933) (lf 1130534359763107882) (lf 761933) (lf 761933)) (node (lf 3178821) (lf 720658410730946582) (lf 3178821) (lf 3178821))) (node (node (lf 2080595991) (lf 1026932871938015256) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 8412679173491640680512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 909809593067159560) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408249) (lf 747687702794911780) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597603) (lf 1035922479140667403) (lf 118753162035270) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1035945568885194792) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130856783569098) (lf 1117019159479009382) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577781975) (lf 6493920523659648335884) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433745) (lf 1026930675263766600) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 1035922479409578028) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603545) (lf 1130496975293464602) (lf 48934106603545) (lf 48934106603545)) (node (lf 3375389) (lf 675621314945531924) (lf 3375389) (lf 3375389))) (node (node (lf 118209782145171) (lf 819749693805658136) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288670369) (lf 981894675969933370) (lf 106115288670369) (lf 106115288670369)) (node (lf 1004422578034032798) (lf 16845176902) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3178833) (lf 6051252716781923729434) (lf 3178833) (lf 3178833))) (node (node (lf 10625612834976808763408) (lf 1035953265466703896) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57730333745221) (lf 8412634141893413404744) (lf 57730333745221) (lf 57730333745221)) (node (lf 13355938164155175485482) (lf 792721498568917000) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3383707) (lf 6494019617145101828134) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 1116992772206690358) (lf 1105927) (lf 1105927)) (node (lf 90671650296583557193433100) (lf 819749697295401004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430134419) (lf 138000118136840) (lf 14430134419) (lf 14430134419)) (node (lf 893021) (lf 6125012663782550487052) (lf 893021) (lf 893021))) (node (node (lf 5435957261) (lf 963886877550231636) (lf 5435957261) (lf 5435957261)) (node (lf 12349489300) (lf 8412580088802280210486) (lf 12349489300) (lf 12349489300)) (node (lf 14564368585) (lf 1130514567882424352) (lf 14564368585) (lf 14564368585)) (node (lf 3326247) (lf 7969714097152671875092) (lf 3326247) (lf 3326247))) (node (node (lf 48930482233353) (lf 981884780365135896) (lf 48930482233353) (lf 48930482233353)) (node (lf 55530505183301) (lf 1026938369496236090) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 720652908340805640) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 828755800259641370) (lf 3359067) (lf 3359067))) (node (node (lf 15235063971) (lf 1116987273641295912) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 1026930673317609544) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449960527) (lf 91264163037192) (lf 7449960527) (lf 7449960527)) (node (lf 112159246352408) (lf 1071957877524906022) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 79791760605869320014209030) (lf 126450682773515) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062944631225090188) (lf 8043645201829859950636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 1130496974353940492) (lf 121510599237829) (lf 121510599237829)) (node (lf 3252619) (lf 7969732107153134878732) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 1117010364392734806) (lf 5570256915) (lf 5570256915)) (node (lf 1107986675685277862) (lf 918834386655871030) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765570287405265141786) (lf 138001058676774) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3408183) (lf 7969876226739257507860) (lf 3408183) (lf 3408183))) (node (node (lf 2214813717) (lf 954868679756480536) (lf 2214813717) (lf 2214813717)) (node (lf 117111478853765) (lf 8412616123096857378880) (lf 117111478853765) (lf 117111478853765)) (node (lf 129757741613220) (lf 792714901499052040) (lf 129757741613220) (lf 129757741613220)) (node (lf 3359079) (lf 747685506053357600) (lf 3359079) (lf 3359079))) (node (node (lf 1026915284114751620) (lf 126450682773544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388921925) (lf 9150566957436944203852) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 12348604424) (lf 974931) (lf 974931)) (node (lf 100064886702120) (lf 882798992432857130) (lf 100064886702120) (lf 100064886702120))))) (node (node (node (node (lf 1204357) (lf 819749693805658123) (lf 107757508804676) (lf 1204357)) (node (lf 26940786647049) (lf 954875276826345512) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 981902373625217110) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 118753162035208) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828891648401546) (lf 105562176831552) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189365801) (lf 8412670155297269645356) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804250415255) (lf 1130496975025029142) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326223) (lf 8191264172823892541452) (lf 3326223) (lf 3326223))) (node (node (lf 116558232961156) (lf 100059182333976) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362559543) (lf 900825483422728250) (lf 4362559543) (lf 4362559543)) (node (lf 1810645) (lf 1130525564072607792) (lf 1810645) (lf 1810645)) (node (lf 3227975) (lf 6272640665065582018582) (lf 3227975) (lf 3227975))) (node (node (lf 6375596055) (lf 981901273039798296) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964805) (lf 8486484164185122619456) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273269289) (lf 82470351585288) (lf 57731273269289) (lf 57731273269289)) (node (lf 3506553) (lf 6494019616045590200356) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409359877) (lf 100064886734902) (lf 122052770775110) (lf 1409359877)) (node (lf 783720904639398026) (lf 119853881704488) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513254010252492816) (lf 16845283398) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2039929) (lf 7453151215494289850380) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 109960223342664) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 900819985864540214) (lf 1466419) (lf 1466419)) (node (lf 66526426865737) (lf 137999044624410) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 6272586620770541846548) (lf 3522845) (lf 3522845))) (node (node (lf 963870385950048390) (lf 918828887084204056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953452704) (lf 1117002666804314170) (lf 12953452704) (lf 12953452704)) (node (lf 14832836769) (lf 1130525565817438282) (lf 14832836769) (lf 14832836769)) (node (lf 3342673) (lf 7453205266386399789082) (lf 3342673) (lf 3342673))) (node (node (lf 1335331) (lf 1117019159478976536) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 7896161336625625464904) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 999887084514967560) (lf 7315742765) (lf 7315742765)) (node (lf 100064886702087) (lf 8191120071929467584550) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 581639) (lf 105562444922938) (lf 581639) (lf 581639)) (node (lf 90673421238059478307602444) (lf 918828887084318764) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1744981) (lf 16844898312) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 7453178237092054122508) (lf 2056429) (lf 2056429))) (node (node (lf 3288604689) (lf 1035944469373550603) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 7527172402059630149686) (lf 1499191) (lf 1499191)) (node (lf 1117012018962530504) (lf 1130494776941264932) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3244331) (lf 828753600833699860) (lf 3244331) (lf 3244331))) (node (node (lf 3959676955) (lf 105557411708952) (lf 3959676955) (lf 3959676955)) (node (lf 97926090784102505085681668) (lf 1035947767908483130) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 792710503452475400) (lf 1876069) (lf 1876069)) (node (lf 3490139) (lf 101165405372442) (lf 3490139) (lf 3490139))) (node (node (lf 12013887651) (lf 918834384642424872) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1117002666804592712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 91266444738568) (lf 16040911055) (lf 16040911055)) (node (lf 119856096296984) (lf 8781559997477323096102) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 352267) (lf 9329000506) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 9150449846254446313516) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217428) (lf 1130514566540247052) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3514795) (lf 747674508655378444) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 119853881704459) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 8412670160794827784246) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245001371) (lf 137999850012710) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522875) (lf 909808493958610964) (lf 3522875) (lf 3522875))) (node (node (lf 2214764557) (lf 105560230330392) (lf 2214764557) (lf 2214764557)) (node (lf 125908377182341) (lf 7896125303430559924288) (lf 125908377182341) (lf 125908377182341)) (node (lf 57731273252903) (lf 909808493555515400) (lf 57731273252903) (lf 57731273252903)) (node (lf 3441003) (lf 101165808025632) (lf 3441003) (lf 3441003))) (node (node (lf 88859811084653856798556166) (lf 918839882200645672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 9150621000632472748108) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 12348882952) (lf 2056439) (lf 2056439)) (node (lf 105562444922920) (lf 101166881767472) (lf 105562444922920) (lf 105562444922920)))))) (node (node (node (node (node (lf 286725) (lf 116557561364520) (lf 909834889216999492) (lf 286725)) (node (lf 819750800901554310) (lf 1035933474257109032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793849485) (lf 963886875604074580) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 999906875724562440) (lf 2056403) (lf 2056403))) (node (node (lf 1663115) (lf 954868683179196480) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 900814490588217388) (lf 7449468971) (lf 7449468971)) (node (lf 52232775721031) (lf 1130488178797658132) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293449) (lf 828755799320117260) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 1035953267949748324) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 8412679167994082541622) (lf 136352328261814) (lf 136352328261814)) (node (lf 9224371956382669815962) (lf 138001058709546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 6125012669280108625942) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998019837231116) (lf 981894675969933336) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 8412670172895966150788) (lf 9150503900445091135552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 720658405899026440) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342703) (lf 87967910117408) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335431) (lf 900814492534374444) (lf 999906875724660804) (lf 1335431)) (node (lf 10920940888539839889416) (lf 1117004865827602472) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 7449731147) (lf 9150621006130030886998) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 122052770775048) (lf 974903) (lf 974903))) (node (node (lf 385055) (lf 1116998270033264704) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 9150548925446248644652) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 137998776270870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 5903633724897170210836) (lf 3277079) (lf 3277079))) (node (node (lf 47830836387863) (lf 116553870016536) (lf 47830836387863) (lf 47830836387863)) (node (lf 483383) (lf 1026926274868150330) (lf 483383) (lf 483383)) (node (lf 6376087631) (lf 1130522266879852612) (lf 6376087631) (lf 6376087631)) (node (lf 3195211) (lf 101165136936982) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 981902372551442456) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 9150611986836148224064) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930564976683) (lf 84667093172232) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391869) (lf 792723701350400036) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630618117) (lf 963870385144250422) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1117019159478976552) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 137998641561608) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 8781316788803793485836) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1695903) (lf 981896878281670732) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 100062672142390) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495359512) (lf 137999044902938) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3178789) (lf 6051252713483388846100) (lf 3178789) (lf 3178789))) (node (node (lf 48929945346069) (lf 1116987273641295896) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624713411) (lf 1117004865827602490) (lf 13624713411) (lf 13624713411)) (node (lf 14765719712) (lf 138004682096720) (lf 14765719712) (lf 14765719712)) (node (lf 3490133) (lf 6272640667264605274138) (lf 3490133) (lf 3490133))) (node (node (lf 6644097059) (lf 900814488306286632) (lf 6644097059) (lf 6644097059)) (node (lf 14497161412) (lf 8043744296414825070664) (lf 14497161412) (lf 14497161412)) (node (lf 1941709) (lf 101166075904008) (lf 1941709) (lf 1941709)) (node (lf 100064618266648) (lf 882806693175001126) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 22541666230281) (lf 116557561364538) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390243469) (lf 1035922479140782124) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974708232082422267924) (lf 16845176840) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974943) (lf 828750301761896460) (lf 974943) (lf 974943))) (node (node (lf 11879587985) (lf 1117009265149542484) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 8486403093894271664182) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909905947) (lf 1130514568150859812) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457325) (lf 6494019607249497178132) (lf 3457325) (lf 3457325))) (node (node (lf 85232590957989897410068490) (lf 119852807700504) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907571876035) (lf 1117018059967332410) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678076773038304034852) (lf 76971182751752) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3514795) (lf 6125057710773940551712) (lf 3514795) (lf 3514795))) (node (node (lf 11611185315) (lf 1116992771199516712) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 9150539935839179931724) (lf 120410282221763) (lf 120410282221763)) (node (lf 15973843120) (lf 93463186325512) (lf 15973843120) (lf 15973843120)) (node (lf 126450682494987) (lf 7969786166841337839658) (lf 126450682494987) (lf 126450682494987))))) (node (node (node (node (lf 548875) (lf 125353654517800) (lf 12348883014) (lf 548875)) (node (lf 8486322024707295297670) (lf 954873077803057192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 9150566961834990714964) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 118753161953288) (lf 1728691) (lf 1728691))) (node (node (lf 5167751181) (lf 981890277923356683) (lf 5167751181) (lf 5167751181)) (node (lf 11879702699) (lf 8043699245025388494892) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 137998641971220) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244301) (lf 7969786150348663422988) (lf 3244301) (lf 3244301))) (node (node (lf 5704425491) (lf 1117018061242564708) (lf 5704425491) (lf 5704425491)) (node (lf 11584825526706189451290) (lf 8412697182392592056374) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 761947) (lf 138000118448170) (lf 761947) (lf 761947)) (node (lf 3506497) (lf 6125039690877872898070) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 1117002666804314136) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 8486457142587358347328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135255904018598) (lf 101165136265224) (lf 135255904018598) (lf 135255904018598)) (node (lf 3506547) (lf 6272640672762163413028) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597579) (lf 963864884028997643) (lf 999910174259494982) (lf 1597579)) (node (lf 58827831877675) (lf 116555346772008) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1117012562409242714) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 6051198665889813790732) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187979) (lf 954873081494143048) (lf 1187979) (lf 1187979)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1130491477735243802) (lf 1777753) (lf 1777753)) (node (lf 3522841) (lf 675621312663830548) (lf 3522841) (lf 3522841))) (node (node (lf 84023517546408279848181766) (lf 126450682626072) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1581121) (lf 918844280247222330) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 16844980294) (lf 14967070879) (lf 14967070879)) (node (lf 3440973) (lf 82470351978518) (lf 3440973) (lf 3440973))) (node (node (lf 1318945) (lf 1117010363385823256) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 7822338331533634011208) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355938164705535475754) (lf 738678302235164680) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3506557) (lf 882795693897973796) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074183301) (lf 1035927976698888203) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416811) (lf 7379517379178834346028) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916691) (lf 137999446966280) (lf 14295916691) (lf 14295916691)) (node (lf 136905708208312) (lf 828744804203675660) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1140957193) (lf 112157300195339) (lf 1140957193) (lf 1140957193)) (node (lf 12013838485) (lf 7822284278442500816950) (lf 12013838485) (lf 12013838485)) (node (lf 14564384969) (lf 1130496975696117792) (lf 14564384969) (lf 14564384969)) (node (lf 3227943) (lf 828750302298767380) (lf 3227943) (lf 3227943))) (node (node (lf 18143619751945) (lf 918834384642424856) (lf 18143619751945) (lf 18143619751945)) (node (lf 15235375299) (lf 116555346772026) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 666609712007053320) (lf 7181492323) (lf 7181492323)) (node (lf 3490135) (lf 747682205907861530) (lf 3490135) (lf 3490135))) (node (node (lf 11208532131) (lf 1026915279751708712) (lf 11208532131) (lf 11208532131)) (node (lf 14497161412) (lf 9150548940839411433544) (lf 14497161412) (lf 14497161412)) (node (lf 15906480301) (lf 765703198936973320) (lf 15906480301) (lf 15906480301)) (node (lf 105562176487448) (lf 972878685722574886) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 79790579942186610048679940) (lf 125351036928011) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792728653582860428) (lf 7527136367765052981292) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510330785989) (lf 1130488178260787212) (lf 121510330785989) (lf 121510330785989)) (node (lf 3187075) (lf 720652913172807692) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 1035945571368353878) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 7896125297933001785398) (lf 135802102669463) (lf 135802102669463)) (node (lf 12765570287955625000986) (lf 1130534359360454692) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244337) (lf 882786895523250196) (lf 3244337) (lf 3244337))) (node (node (lf 119857371897994) (lf 136347495383064) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747322053) (lf 7527172407557188288576) (lf 117111747322053) (lf 117111747322053)) (node (lf 129757741858980) (lf 693635708220506120) (lf 129757741858980) (lf 129757741858980)) (node (lf 3457381) (lf 6494001599448057430048) (lf 3457381) (lf 3457381))) (node (node (lf 15369347237) (lf 116553870164008) (lf 15369347237) (lf 15369347237)) (node (lf 981896882577490058) (lf 9150548943038434689100) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 958563) (lf 96761721257992) (lf 958563) (lf 958563)) (node (lf 136348770959384) (lf 101166478917674) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523944) (lf 118759604682840) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 1035937872303685672) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097415308) (lf 9150621005030519259220) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 958549) (lf 111056043720712) (lf 958549) (lf 958549))) (node (node (lf 774698310208405636) (lf 1026926277485690944) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040452267) (lf 9150503889449974857772) (lf 16040452267) (lf 16040452267)) (node (lf 122610110882003) (lf 1130491477466808342) (lf 122610110882003) (lf 122610110882003)) (node (lf 3244303) (lf 101164465651724) (lf 3244303) (lf 3244303))) (node (node (lf 10182981044251920580612) (lf 136347495776267) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362575917) (lf 1035927976967716918) (lf 4362575917) (lf 4362575917)) (node (lf 1810651) (lf 138000521019440) (lf 1810651) (lf 1810651)) (node (lf 3195205) (lf 6125057705276382412822) (lf 3195205) (lf 3195205))) (node (node (lf 253979) (lf 112157300195352) (lf 253979) (lf 253979)) (node (lf 98531217821735768159698950) (lf 963875880487796800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 82468740972552) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424633) (lf 7453232293481722200100) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7158066364012550996100) (lf 94567328989228) (lf 122052099571782) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 1117010363385823272) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 16845283336) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577781943) (lf 828743704692031500) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695889) (lf 1026930675532202056) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 9150620983040286703660) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 1130500273828397082) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391773) (lf 5903651739295679725588) (lf 3391773) (lf 3391773))) (node (node (lf 118209782210711) (lf 94561892663320) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115221553312) (lf 1026930672914726970) (lf 106115221553312) (lf 106115221553312)) (node (lf 14967087321) (lf 138004682096710) (lf 14967087321) (lf 14967087321)) (node (lf 3211601) (lf 6125039693076896153626) (lf 3211601) (lf 3211601))) (node (node (lf 12953329823) (lf 125351439925272) (lf 12953329823) (lf 12953329823)) (node (lf 48933166948361) (lf 8486421118188385828936) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 101165807435784) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 828755801064947750) (lf 3408255) (lf 3408255)))) (node (node (node (lf 73735) (lf 1116992771199516683) (lf 73735) (lf 73735)) (node (lf 90673421238059478307651620) (lf 9150404810258172526636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698569923) (lf 138000520839176) (lf 14698569923) (lf 14698569923)) (node (lf 892989) (lf 6272586616372495335436) (lf 892989) (lf 892989))) (node (node (lf 2214731785) (lf 1026937269984591883) (lf 2214731785) (lf 2214731785)) (node (lf 101167016476820) (lf 8486367065097252634678) (lf 101167016476820) (lf 101167016476820)) (node (lf 16711885013) (lf 137999447359520) (lf 16711885013) (lf 16711885013)) (node (lf 3408169) (lf 720657311219318804) (lf 3408169) (lf 3408169))) (node (node (lf 10330573015638421454868) (lf 1026920777309929496) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042054213) (lf 117654858416186) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 738667307118723080) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 909828290133966874) (lf 3391835) (lf 3391835))) (node (node (lf 11476983971) (lf 100059450884136) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449927759) (lf 909818389160312840) (lf 7449927759) (lf 7449927759)) (node (lf 112159514787864) (lf 909818389160575014) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 1138699) (lf 126453166161978) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 8412580083304722071596) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119311307415701) (lf 1130500272888872972) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 738667311682322444) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 1026940568519524363) (lf 10134659219) (lf 10134659219)) (node (lf 1107986675685277846) (lf 9150503894947532996662) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 122610379350171) (lf 1130511269750145062) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359035) (lf 81369229738004) (lf 3359035) (lf 3359035))) (node (node (lf 2214813709) (lf 963875879145439256) (lf 2214813709) (lf 2214813709)) (node (lf 125907571875973) (lf 900825485704495168) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 101165002031112) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 792721502327144480) (lf 3457383) (lf 3457383))) (node (node (lf 1368103) (lf 7114014760) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1026932872340865100) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 12348686344) (lf 811091) (lf 811091)) (node (lf 9328607272) (lf 1071950177185087530) (lf 9328607272) (lf 9328607272))))) (node (node (node (node (lf 1335429) (lf 819749699509993516) (lf 972885277557702724) (lf 1335429)) (node (lf 57727649128485) (lf 981896874993221672) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 9150566962934502342742) (lf 6376005711) (lf 6376005711)) (node (lf 8121147479) (lf 122052099571720) (lf 8121147479) (lf 8121147479))) (node (node (lf 918828891447050372) (lf 105560230330379) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622121) (lf 954857686116761644) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976631447) (lf 1130500273559961622) (lf 122609976631447) (lf 122609976631447)) (node (lf 3195157) (lf 909804097522712588) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 3892641816) (lf 1237015) (lf 1237015)) (node (lf 532539) (lf 918839882200645690) (lf 532539) (lf 532539)) (node (lf 1810637) (lf 1130534360165761072) (lf 1810637) (lf 1810637)) (node (lf 3260743) (lf 828753600967917590) (lf 3260743) (lf 3260743))) (node (node (lf 778271) (lf 1026937269984591896) (lf 778271) (lf 778271)) (node (lf 57729259987013) (lf 981890278997311552) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500738633) (lf 720660604922314760) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539321) (lf 7969759141945038684196) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483101701) (lf 900819990092513334) (lf 999910174259544138) (lf 2483101701)) (node (lf 783720904639398026) (lf 1117012562409111592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1513254010118275088) (lf 138002266234954) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 13872496543863466164312) (lf 666609716033650700) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1302663) (lf 109960491778120) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 963870381587251254) (lf 3959873587) (lf 3959873587)) (node (lf 48933972287513) (lf 1130514567479771162) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178785) (lf 693635711173345300) (lf 3178785) (lf 3178785))) (node (node (lf 963870386419851398) (lf 954857684640038936) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115221553312) (lf 954875276826345530) (lf 106115221553312) (lf 106115221553312)) (node (lf 14899970264) (lf 138002266128458) (lf 14899970264) (lf 14899970264)) (node (lf 3375445) (lf 7969714100451206758426) (lf 3375445) (lf 3375445))) (node (node (lf 2617548835) (lf 136347495776280) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 8412670170690432434248) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693645) (lf 87967909806088) (lf 7315693645) (lf 7315693645)) (node (lf 9060024344) (lf 765703203097755686) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1237127) (lf 109960223064122) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 954857684640153644) (lf 97318390292645) (lf 97318390292645)) (node (lf 51133264076869) (lf 138002265882632) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056413) (lf 7969687071156861091852) (lf 2056413) (lf 2056413))) (node (node (lf 5436088337) (lf 1035944471856726100) (lf 5436088337) (lf 5436088337)) (node (lf 3691405351) (lf 7822320307239519846454) (lf 3691405351) (lf 3691405351)) (node (lf 1794139) (lf 1130496975964553252) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 747678906701889556) (lf 3260715) (lf 3260715))) (node (node (lf 6107160603) (lf 109955995090968) (lf 6107160603) (lf 6107160603)) (node (lf 97926681079912863791333380) (lf 119853881704506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 101164465094664) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539291) (lf 84667764621338) (lf 3539291) (lf 3539291))) (node (node (lf 15235113123) (lf 954863182198259752) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 8043735291414593568844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 1071947978161569800) (lf 16040911023) (lf 16040911023)) (node (lf 125353386082328) (lf 91266445082662) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 614411) (lf 136347495383051) (lf 614411) (lf 614411)) (node (lf 401455) (lf 7527172396562072010796) (lf 401455) (lf 401455)) (node (lf 972894631594852500) (lf 137998105182220) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178761) (lf 7453232280287582666764) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 119856096428122) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 8486457137089800208438) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 1130525563401519142) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211583) (lf 909808495569223700) (lf 3211583) (lf 3211583))) (node (node (lf 4093911053) (lf 1116998268757737496) (lf 4093911053) (lf 4093911053)) (node (lf 8412670172896167502018) (lf 8043699256020504772672) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61029808136231) (lf 81369229328392) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457387) (lf 882793492593016864) (lf 3457387) (lf 3457387))) (node (node (lf 88859811120682653817520134) (lf 954868679756480552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344827939107644646129676) (lf 1117004865827848268) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 107756837699592) (lf 2023651) (lf 2023651)) (node (lf 109960223064104) (lf 7969876242132420296752) (lf 109960223064104) (lf 109960223064104)))))) (node (node (node (node (node (lf 548869) (lf 117656804573224) (lf 107764488208452) (lf 548869)) (node (lf 1035923583015338118) (lf 105560230330408) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886871693) (lf 9150548947436481200212) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 107759119400968) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 954868679756480523) (lf 1155085) (lf 1155085)) (node (lf 385063) (lf 9150485875051465343020) (lf 385063) (lf 385063)) (node (lf 48934106488855) (lf 1130491477332590612) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326217) (lf 7453250294686092181516) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 125351439925259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124059) (lf 8486466144289054965814) (lf 4094124059) (lf 4094124059)) (node (lf 1810525) (lf 1130511270018580522) (lf 1810525) (lf 1810525)) (node (lf 3408193) (lf 6272586621870053474326) (lf 3408193) (lf 3408193))) (node (node (lf 10478164998020239884300) (lf 1026930672914726936) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 8412670172896167501956) (lf 7896161332227578953792) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135255904018658) (lf 747680004065902600) (lf 135255904018658) (lf 135255904018658)) (node (lf 3482023) (lf 909815092638990368) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 918828891043889196) (lf 107759119499332) (lf 1597575)) (node (lf 10920940892388331913224) (lf 981901273039798312) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989319) (lf 1117010363385987158) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 5534689831825006821388) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 918844284206678088) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 8412697176895033917484) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108004270019068054) (lf 1130525562327777302) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293463) (lf 6124994653782087483412) (lf 3293463) (lf 3293463))) (node (node (lf 47832447000599) (lf 117653515862040) (lf 47832447000599) (lf 47832447000599)) (node (lf 483375) (lf 1035933474257109050) (lf 483375) (lf 483375)) (node (lf 12913148743045081579550) (lf 1130525565414785092) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3342667) (lf 882787995034877974) (lf 3342667) (lf 3342667))) (node (node (lf 14966579355) (lf 1026938369496236056) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745223) (lf 1035933474525855808) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030076604459) (lf 909811792090447880) (lf 61030076604459) (lf 61030076604459)) (node (lf 3416479) (lf 999900283352629284) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 981884783653765174) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 136347495776296) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150867) (lf 137998775795720) (lf 14430150867) (lf 14430150867)) (node (lf 16712122584) (lf 5682272791614206427148) (lf 16712122584) (lf 16712122584))) (node (node (lf 1695919) (lf 1026932871938015243) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 1116992771199549494) (lf 12282388627) (lf 12282388627)) (node (lf 14564384981) (lf 1130534358689366042) (lf 14564384981) (lf 14564384981)) (node (lf 3195173) (lf 6125039689778361270292) (lf 3195173) (lf 3195173))) (node (node (lf 18143619768329) (lf 100059450884120) (lf 18143619768329) (lf 18143619768329)) (node (lf 14161584323) (lf 963886874261880890) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 138003608305758) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 828753601236353050) (lf 3539285) (lf 3539285))) (node (node (lf 3422904355) (lf 918828887084204072) (lf 3422904355) (lf 3422904355)) (node (lf 14497161412) (lf 8412679177889687191624) (lf 14497161412) (lf 14497161412)) (node (lf 1941677) (lf 909817289648668680) (lf 1941677) (lf 1941677)) (node (lf 100059182202891) (lf 101166210400294) (lf 100059182202891) (lf 100059182202891)))) (node (node (node (lf 40133852274697) (lf 117657073008698) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304007577765) (lf 94565114003500) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726246480931749908) (lf 138004682096648) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 909407) (lf 720652910891106316) (lf 909407) (lf 909407))) (node (node (lf 96767761850508) (lf 981902375571374166) (lf 96767761850508) (lf 96767761850508)) (node (lf 101717107957911) (lf 900819988146356278) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909840411) (lf 137999715794980) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522861) (lf 765693307493105684) (lf 3522861) (lf 3522861))) (node (node (lf 120407194820755) (lf 125351036928024) (lf 120407194820755) (lf 120407194820755)) (node (lf 117111747289283) (lf 126450951569466) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909316706469) (lf 999876089398525960) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 6272631663363885400096) (lf 3375461) (lf 3375461))) (node (node (lf 125905692565667) (lf 105557411708968) (lf 125905692565667) (lf 125905692565667)) (node (lf 8043708269824413548682) (lf 8043744298613848326220) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973843120) (lf 909820588183601160) (lf 15973843120) (lf 15973843120)) (node (lf 126453166161944) (lf 792726999885283370) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 286739) (lf 126450682626059) (lf 111063023091786) (lf 286739)) (node (lf 26940786663461) (lf 963880277192015912) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062962225558880396) (lf 8486529211176512684116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1126035161941164210) (lf 122052099489800) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81000834017446539126980612) (lf 981890281211904064) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 65426780905495) (lf 1130514567077117972) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326221) (lf 792710507210866700) (lf 3326221) (lf 3326221))) (node (node (lf 1677893637) (lf 126450951569419) (lf 1677893637) (lf 1677893637)) (node (lf 4362575931) (lf 9150566945342316298294) (lf 4362575931) (lf 4362575931)) (node (lf 6241820749) (lf 1130525563669954602) (lf 6241820749) (lf 6241820749)) (node (lf 3522881) (lf 828750302432985110) (lf 3522881) (lf 3522881))) (node (node (lf 270367) (lf 963882476215304216) (lf 270367) (lf 270367)) (node (lf 98531217785703672605851654) (lf 954868681233039424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 882787994900283400) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3252619) (lf 6494001601647080685604) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 981879286095626284) (lf 111057654333510) (lf 1335443)) (node (lf 58827831894059) (lf 1117009263874179112) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 9150621013826612281444) (lf 16040714443) (lf 16040714443)) (node (lf 16712130775) (lf 6124985642184786214924) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 963880280480464968) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 1026915280154820652) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 1130493676758532122) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195163) (lf 675621313334919188) (lf 3195163) (lf 3195163))) (node (node (lf 84023517546408279781031942) (lf 7113867288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362477601) (lf 954873077803057210) (lf 4362477601) (lf 4362477601)) (node (lf 14967038159) (lf 138003205521478) (lf 14967038159) (lf 14967038159)) (node (lf 3457357) (lf 909809595080851478) (lf 3457357) (lf 3457357))) (node (node (lf 2214846489) (lf 119853881704472) (lf 2214846489) (lf 2214846489)) (node (lf 57729796874309) (lf 7896125307828606435400) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535279146) (lf 747685501624123400) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539325) (lf 90165322760228) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221666949) (lf 1035927979182309430) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 7527091331768779194412) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698602707) (lf 137999715434504) (lf 14698602707) (lf 14698602707)) (node (lf 16711876792) (lf 675616916899020812) (lf 16711876792) (lf 16711876792))) (node (node (lf 2214731789) (lf 112159515033676) (lf 2214731789) (lf 2214731789)) (node (lf 12416491669) (lf 7896071254737473241142) (lf 12416491669) (lf 12416491669)) (node (lf 16711885015) (lf 1130500274231050272) (lf 16711885015) (lf 16711885015)) (node (lf 3260711) (lf 720657308937617428) (lf 3260711) (lf 3260711))) (node (node (lf 48930482233365) (lf 954863182198259736) (lf 48930482233365) (lf 48930482233365)) (node (lf 1613893) (lf 1117009263874179130) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 675616911396012040) (lf 15504023779) (lf 15504023779)) (node (lf 3178841) (lf 8191102050933888303130) (lf 3178841) (lf 3178841))) (node (node (lf 11476967587) (lf 1035922479140667432) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 792724797103849480) (lf 1957999) (lf 1957999)) (node (lf 105557411430411) (lf 999900283486847014) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 79791760533807327459983364) (lf 125353654517818) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907620) (lf 7822284272944942678060) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330785941) (lf 1130493675819008012) (lf 121510330785941) (lf 121510330785941)) (node (lf 3195139) (lf 6272631652368769122316) (lf 3195139) (lf 3195139))) (node (node (lf 5570224147) (lf 117654858416139) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 8043699250522946633782) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955624935450) (lf 1130496976098770982) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3309873) (lf 7453367392674450538516) (lf 3309873) (lf 3309873))) (node (node (lf 119857170497674) (lf 900825483422728216) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840344261) (lf 7822320312737077985344) (lf 125907840344261) (lf 125907840344261)) (node (lf 125909249589412) (lf 720657306387382280) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506533) (lf 828753601639006240) (lf 3506533) (lf 3506533))) (node (node (lf 125905692565637) (lf 119852807700520) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 8412697194487219961932) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958547) (lf 96764002959368) (lf 958547) (lf 958547)) (node (lf 94567328481320) (lf 101166479114282) (lf 94567328481320) (lf 94567328481320))))) (node (node (node (node (lf 1106053) (lf 136347495235595) (lf 122058139566174) (lf 1106053)) (node (lf 57727649128487) (lf 109958276907048) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695823) (lf 1117009263874359380) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 999910174259494920) (lf 2023543) (lf 2023543))) (node (node (lf 918813498284261508) (lf 1035933476472012864) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040452263) (lf 7896161321232462676012) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 1130493676490096662) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 999900281742016524) (lf 3260687) (lf 3260687))) (node (node (lf 14295408787) (lf 136348770959466) (lf 14295408787) (lf 14295408787)) (node (lf 532541) (lf 9150620988537844842550) (lf 532541) (lf 532541)) (node (lf 14832853205) (lf 1130514568956166192) (lf 14832853205) (lf 14832853205)) (node (lf 3162439) (lf 6272631657866327261206) (lf 3162439) (lf 3162439))) (node (node (lf 6375596059) (lf 1117004865827602456) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 9150548936441364922432) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 972859988789870600) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 8191102056431446442020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 1116987273641295883) (lf 6979977286) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 1026940568519524392) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396576851988690042896) (lf 137998105485324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577650871) (lf 7231790286609372577804) (lf 16577650871) (lf 16577650871))) (node (node (lf 1302667) (lf 1035937872303685643) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 1116987273641803820) (lf 12953460881) (lf 12953460881)) (node (lf 48934106505241) (lf 138001058578458) (lf 48934106505241) (lf 48934106505241)) (node (lf 3440925) (lf 6051225691885624573972) (lf 3440925) (lf 3440925))) (node (node (lf 819742003734659206) (lf 864785690750451736) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953518256) (lf 1035937872303685690) (lf 12953518256) (lf 12953518256)) (node (lf 14967087265) (lf 138002265931850) (lf 14967087265) (lf 14967087265)) (node (lf 3244369) (lf 6272613645666841002010) (lf 3244369) (lf 3244369))) (node (node (lf 12953329809) (lf 1117018059967332376) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 918844282260521032) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742821) (lf 87965628104712) (lf 7315742821) (lf 7315742821)) (node (lf 3441023) (lf 765703200816054310) (lf 3441023) (lf 3441023)))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651596) (lf 864785690750566444) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698569875) (lf 16845832200) (lf 14698569875) (lf 14698569875)) (node (lf 761917) (lf 6493947545257412608012) (lf 761917) (lf 761917))) (node (node (lf 3288473609) (lf 1026937272601968724) (lf 3288473609) (lf 3288473609)) (node (lf 11946721428) (lf 864791191127326774) (lf 11946721428) (lf 11946721428)) (node (lf 136903762026697) (lf 137999447556128) (lf 136903762026697) (lf 136903762026697)) (node (lf 3457321) (lf 6272640663966070390804) (lf 3457321) (lf 3457321))) (node (node (lf 10330573015638421438472) (lf 100062672109592) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 55531042086981) (lf 1117010363385823290) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 747674506507681800) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 972878684917268506) (lf 3440987) (lf 3440987))) (node (node (lf 12013854883) (lf 864791188308672552) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1035937872572366920) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449927727) (lf 91264834125832) (lf 7449927727) (lf 7449927727)) (node (lf 116557292929048) (lf 91264834388006) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 106507) (lf 9060565050) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8486367059599694495788) (lf 1433647) (lf 1433647)) (node (lf 121510330671253) (lf 101164465954828) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 6272640659568023879692) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 1026940571136852058) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 7896161326730020814902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066955) (lf 137999849930790) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391803) (lf 972858889278636052) (lf 3391803) (lf 3391803))) (node (node (lf 6241394715) (lf 981890277923356696) (lf 6241394715) (lf 6241394715)) (node (lf 125908377247941) (lf 9150485886046581620800) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 882786895388639240) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359083) (lf 972878685319921696) (lf 3359083) (lf 3359083))) (node (node (lf 56628540153895) (lf 136347495383080) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 9150611993433217990732) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 118759604551688) (lf 679987) (lf 679987)) (node (lf 105562176487464) (lf 909820590197129258) (lf 105562176487464) (lf 105562176487464))))) (node (node (node (node (lf 1597573) (lf 94567328596012) (lf 999906875724578884) (lf 1597573)) (node (lf 57727112224777) (lf 1026932871938015272) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 1026938369899003990) (lf 7449747535) (lf 7449747535)) (node (lf 8121147447) (lf 6979977224) (lf 8121147447) (lf 8121147447))) (node (node (lf 253969) (lf 105562445267008) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 9150539918246993887276) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804653068439) (lf 138001058545686) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162391) (lf 76972793921548) (lf 3162391) (lf 3162391))) (node (node (lf 17044108140563) (lf 105557411561496) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362526767) (lf 954868679756480570) (lf 4362526767) (lf 4362526767)) (node (lf 14832804045) (lf 138003608961118) (lf 14832804045) (lf 14832804045)) (node (lf 3293511) (lf 747680008495218710) (lf 3293511) (lf 3293511))) (node (node (lf 10805829787) (lf 1035944469373550616) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 9150566950839874437184) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738601) (lf 765696601867108360) (lf 66527500738601) (lf 66527500738601)) (node (lf 3187075) (lf 765702103586127908) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 918834388870463542) (lf 111057654382666) (lf 4630585349)) (node (lf 95669055742090) (lf 1035953265466703912) (lf 95669055742090) (lf 95669055742090)) (node (lf 1728595) (lf 16845283408) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583272) (lf 7969660049559096819724) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433735) (lf 1117002667811340360) (lf 1433735) (lf 1433735)) (node (lf 1499315) (lf 981884780365168694) (lf 1499315) (lf 1499315)) (node (lf 66526426865689) (lf 137999044706330) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 7453178241490100633620) (lf 3244321) (lf 3244321))) (node (node (lf 7896026205551422750854) (lf 963864884028997656) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1597507) (lf 981896874993221690) (lf 1597507) (lf 1597507)) (node (lf 122060556402848) (lf 1130534361910591562) (lf 122060556402848) (lf 122060556402848)) (node (lf 3391829) (lf 720660609754202138) (lf 3391829) (lf 3391829))) (node (node (lf 2885984291) (lf 819749693805658152) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 8486457146985404858440) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 747687700647411720) (lf 7315693613) (lf 7315693613)) (node (lf 9328459800) (lf 8781415882289246978086) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 1368199) (lf 109960491499578) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 963864884029112364) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 16844980232) (lf 48933972254741) (lf 48933972254741)) (node (lf 1941725) (lf 6051252709085342334988) (lf 1941725) (lf 1941725))) (node (node (lf 5436219409) (lf 116555346771979) (lf 5436219409) (lf 5436219409)) (node (lf 3691307031) (lf 7896107283534492270646) (lf 3691307031) (lf 3691307031)) (node (lf 52233044189259) (lf 1130500274499485732) (lf 52233044189259) (lf 52233044189259)) (node (lf 3375405) (lf 7453232284685629177876) (lf 3375405) (lf 3375405))) (node (node (lf 3959644179) (lf 112155286781976) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115941660810297348) (lf 1117012562409111610) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076773038304280644) (lf 882782497342062600) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211615) (lf 84669375234074) (lf 3211615) (lf 3211615))) (node (node (lf 1351717) (lf 981884780365135912) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918090) (lf 8412670172889455689804) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 792726996127137800) (lf 131407076245678) (lf 131407076245678)) (node (lf 125351036649483) (lf 972868785957175334) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 1155211) (lf 136348770959418) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 7822320301741961707564) (lf 7449485359) (lf 7449485359)) (node (lf 990909030104334484) (lf 1130525561656688652) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3211529) (lf 8191102043237306908684) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 1117012562409111559) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 954863183674900534) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675162) (lf 137999850209318) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244351) (lf 81370840432660) (lf 3244351) (lf 3244351))) (node (node (lf 6241394701) (lf 918844280247222296) (lf 6241394701) (lf 6241394701)) (node (lf 7822338331541218279556) (lf 8412634137495366893632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 972858889278226440) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506539) (lf 882793493264105504) (lf 3506539) (lf 3506539))) (node (node (lf 88859811120685952419553286) (lf 963875879145439272) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114897932) (lf 8043744303011894837332) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023635) (lf 909834881834975240) (lf 2023635) (lf 2023635)) (node (lf 109960491499560) (lf 882802290967740464) (lf 109960491499560) (lf 109960491499560)))))))
set_option maxRecDepth 524288 in
private def p31168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b165628cc4990b00e401e8c6d16ab32bc132c0e304ca0ae2562cac5190a458410f8b55196d45fe03f80e304ca44da562ccb718922b1443b916122fe45ba384c7950e1145fe0a1814d192632b40d082e91962085465a917d81ca06e28b7c96b193f0c744bd4ac582122b1443b4b4d83aa0a4c1214ac58c0e0bf41694877993e45f45628c8510ee45bc5a6517d993e06b466090eea2f7329c3338caaa2f30a3c10251758c7e459e32c87930f4e1e9236bc7870dad327e64f832510ed327e8b388510ca22b1464f916b1909327e43b8b4d22ea457c8b291610286327c1999179196a0884662517990a245de328916aa2eb2144328916b1891459e5628cad190e435464a8c4d0286255a562c65122aa2b12660c1a722e52b1643b915f22ca45845628c93169a31240a38cb7195a0ccc65a821b16ab0b3c6574b4d864a255a562c05d16a921de43b8ac51982324c5a68b5581ea04dc0d081a922e52d365628cc1192632145aa8cc3035221dc8ba8b4d22ce04f28bac11112d52d566608c850ca22d742918b5512d6459c0888b4ca2cf19743029166a2e719742a04cc1958a21ec8af91650ca243540b6816f0162067c00d80f706763254641817b18d60acc04a4ac5958a0b7c312887710f619445ae915f22ca25ac0938b5522e60ce419d830316d645d40848641169a045c0b78cad0292131c66046418c22110c25f85090c8119ee33d8744a2eb181c16b90c91996050464450c9851e43228b9c87b0ca245ac8af9165196e0ccc8a551718c3218fa8aac08122a91d563d38754a2df0534624516b833e05b28b0d16b023a27d430385fb064a278c8b082f48f2b1e5c3ca516ba2d6327a8b6c699015545ae4fa9161863a0c948b08a06993f327c86a8cb68e7f1e9c39f5169862627d28b0c2fd13c5457e196916122bd459e263847aa2cb4584594516380b2435c0fc912519654586192831d15ad457e1908ac4a2bb0204120823f005e030c861515b8b22416a8acd109067943560d290d4a2af0204328915581ee05ba884c0e12211454e017801b03e60b5a831d0631891454655585231549453e13c827b19dd45362138cf6a19702c405b90caa297196c2f55149859e31122eac0590d2e1b3c05585d50401451e3c786cca28b083c10a8c4ea2871e3c3405141885233da89fc0570156444c09746f58f661bd289ec0db01ae313289dccf90afa34aa345c7a10d15434686882a4a0bf17e432c905f0f1144e62b090df8bf2437c3b351378092025289ac7a10db1444688886cca247016489151338d221e7c344510d8096026233cc425085234aa33bc721015619e434d466d8d921b4433686770cfa1c7c88651318d2a02aa339c0ab0d221a5433686730cfa1c6c886d10d00e144be055838f0d2a44b63c7871aa257098411f512980b2016c67b5127885a14ca892c1bb0485448e0e081faa2430d0c2468394a23f00bc121511d8852345286ac08121a9446e03680030251446632d85e6a22f444c055510fa21e02aa88ac78f0d45444e35191118f1e1a52887c697210204a2153c0ab0d320a9c377c6770ddd4436003838ea21701e403d8cb2a21301fc86551078f3e1a7a882c057007a03540a390cf80da02ac867867c8d631e0c35850e1a1c21b22881c193025144063cf86c8a1ff1e8435750fd839e090a87dc79f0e2d43e620d805b032e43de055869121eb19b43998434a1e71e8434950f1a19e1af2877c65121db02040b650eb81620ae2874c0f5026d439e35287830d9d4396094806d21c71a7c870c79f0cf91a763d0869ca1bf1ecc3c4507b810a41ea86ec6770da11de63d38778a19b43346a250db8da202ac33b8698a1ab194486a50d98102435286bc1c103f1435607e8170a1a70a8c868c0ab0dd2433e3cf8690a19b037c15186e90cda1a44055841b1a69432e0238094a193073410250c785fe1922862c65d0c0a0dc423c50c38ca243060408170a17f196c2f150bd86da42ee28f8478a173132c32550b783ae076430750b589ae191a320c4630e8a190433dc67b0f3542ce0b18180a16306b419e50af857e0b4a856c63105fe192a855c6310602192a854c1d300691bc63d986f0a14f184432050a58a321982851c5c50cc1428635b87418f2e1d023a9c7530f661aca355c67b0d551be63ad87650df1427e3d98752a13b039415c509b8922426639e87498f661d22157c2b7055e032284bc02f0062156284ac1270925424e26a8646a12315ac32f8478a11f1854257844108c1423600d803106fd422e50d8be50b3e2f7a844d0891c360e8c7065089a10a387c1d38e0aa10f1b243cf86e8a10b0ee41d08e10a1071c74840c7830d4941fe309856520fb19643b587970f51074e0e881d30c1d41ee21683eea0f3178c2f582910862032283bc0fb08b141d628e8410a0e717f430484a48c9b18b4326507181ea046a837c51d082941b626c864ea0d717343305069886a419e38b90658f3e1cca254c4a90bfe128a831cc5d09ce318a830c1f103d200d282fc7b30f4508ee0ea823aa0bb16e41ea85aea0b7184431f856120b31e4c3b4c7a70ed1415e12a90558cb21b943c387aaa0a71734828c51d0cc1413e30685ff034a0bd2826c7910f631ecc3d8504b8c22187425c864082d704140b550498c1217fc2c58587052e0812823c6110c3e1902822c44b089a00d231ec6110c79) (ReplayFast.packedGroup 6 0xcac1858c9b048600cc1f78ca30832329201bc6070bf6047401b82a70a4a0b7c17d85d50e02275465682df023a33040d58abd01da0b7c14380c5018602dc02a806706161a9c0ff81f90aea06ec2ef824323591a9e0c486d10ec21a9c0978523036a31d255eccc10356347c68d833318ea058c55c49d5806e0a9c29282df023a181c2fd82fb0baa1c04143805501ae2af46648cad13aa3522656c2df0baa32b438049d580f20a1c6658d0f06162752665c189018a030c05b8651048608fc019824507de434c2128d3a9993015414382df0baa035c55e870100f233040c480c3016e019c33390cd2342091411f4abd818a030c2ef857519fe07fa380c2871982030c05b8abd22c61b443b086990d0a33040c48055197e331406c841d077a02ac00080708bab330410c8cc50432084410a82df050e062406280c300aa01e46658ccf19ae33240e0830b06561bfc380878f0f061b342ea8201237a3362665c211042a0b7c14381a31996030c033830b19be3384199816318e93386682919119c1019e3288067157d33fe84382a88f171e9c3c585f88a4b0a9c01b811d1982181c2fd82df05f6149455e8cad199633ae18e89d4999708646a34cad850e32b265ac1c1237132be1228232995b068c03c8cd119aa062402a80d9074a106c8cb4abd9986068c656452585be46c408e85fb0c0a148418e852309562af2033c0ed00f2148408e81890bf618142928523227e2af425284cd128e019c55d42a7806e047466080c5018602dc32886070bf618146588ccb03460bec67e82a70dba139c67c83ef19ee12ac019848d048633bc1858c8986422af236ec32123610a9e01b8ccb034633f48a680c3023a181c2fd82fb198232c403c8189018a02dc02a86510dba33bc121823f006609141f78cf909ce31d41598cf101ae09f41534c758ca22b441928b228dbb00dc66581a319fa04746608cb10ca217ec302830b0dba2c8c29184ab16411b7601b8ccb0506068c67e914d0dba33c41998cf28dbb33046588079031202c405b805501ae0a9c122824b048e31c489b8cda8d7f1074696469f8d021e3c35f81b283fb0154108803d00d900de0c4869f0dba00dc0a380d5035a030c05b8055050e4394108821918ea08fc644918b0d4605d43c781fd0dfe0cec195830b18e645fc66e4c899982331263ac6dd0d3e06b40fe82b306751b7634f8cc1006e051c06a818901860154658918b0dba1a8c63881730f1e322437f90cb18ea33bc141830b06551a7e6608037028e035406182df19621b7463881731912432c63a8cef061632bc34f895a995f3224679865b059e09ba63ac24500aa46741308cf119b609f410d803d054601b4376d1430dd91b76660817519611a7e0b98c890566432a01bc321065a051c06a8cc1031201540fe8cb100f2462c34f86a50f3e1e0c33e86970dba02ac01b8cdb007a01b410f8cfe806f035405880b700aa31d40368037007231c48bf809519e209848a74c75998232c414e8cf122fe05d463846dd818a030c30185fb22823404367c58b0bbd07f60a380d5198206248d786cf196a07f4657919119660a048728219198907f60a380d51982062406280c300aa08440de90e522360a243b08cc70da207f2367c189235e33ac0a380d500aa01e48c5869f0d4a1e7c3c1867d0d2e1b3c36e8c75223a00e4108806ca35f051c06a821504f6439236ec055028e06248c586a50f061b3c34f879f0cfa035406280c30dba46bc872806d0512001401e91bb03fb07f48dec5750bbd46be1088219235d46ee689919119d91b7602a81470312462c35287830dba01e405880c303820a0415c91b9848a4622675c14701aa06240618055237201e48c5869f0d4a1e7c3c1867d0d2e1b3c8dd82150422086488e826519d544760c480c50186337c0e082810156080488e85750bbe34728ddc14701aa062406280c300aa4394036827b05020a24002803d19be07f48ce85750bbe344a8dcc14701aa33040c480c32372439413d8281196a467465951b99982030c10a821116ab2d5465a51b78516344a8dac0d501b233528d9cce3043e34ca892c0c3016e435c0fc91251935439602a911b0ec21b440fc800f000a439288dc0550d0a1a9c88d5111a22207fa660c19f198146c6328831d157d46be67591911a2146b63338d12999333348c88cc899af035466b50f1815643c40d951aba33a31aa8d4c427194143f616f8c9ca1e7005405590f30cdd337e66f8d03010643f28d3c2910bbd46868d08cc6a323073c8c851a58f3e1ccc21d51a380ba06a424c8138a3430c2c689519f8e0a1c828cec07f04be08fa899d1330155466e34980aaa33310748cbc0ab20cb10ec8328690a32b0a442f1519381062d32384c70906614646041825d0481463e14b85e4a31b450c346518b81da04a28c4c30b0465460e0729182a193017c8645183833e430c011802f21aa020430385fb23060bea8c3c07b046546168b882230dae1e628c1c28f0192460c10351718c2245c28c1c5db217d05b60408651051e0ae4058816ca2ef02048bb516b862a0a7c1984c83958a0204328916b1905321e1468242990721dc64182fd190d1bde3d386f6990f2b1486a88770c0e17ec17a4c83958a45bc86a8c87029a051c8ab8c82990f435464a814322ae321a562cac51891460617e82f4a2c31cec347c7050d1d)) (q (ReplayFast.packedGroup 6 0x138687e8297052209dc06380b909c21394273819702c601e402a86511a6630f41f583ef07e20d148668cfb1a3234b4691821501ae109c01f839f06530ca405550cd832e01e402a80d9083a43340558d210d220ec487a511d842a149261ec055187a34dc68b8cf901b210740e082150156149434886930d2a1e7c3d0878f0dd21b6436682a5047207e42dd82490a9a047287ec0370cba194432d911d010a10bc1f583ef004e43f288ecd3305064502699c4e7032e01e4328911d1a660214217802707dd43f6064834521fa10528a0c4e7032e01e402a8d3701b2107405586910f3e1ccc6959137883a03640335125890604e2699c4e7032e01e488e90cb1a66342288ecd37083a336469550fd81c617aa865c083052a090c0198651085e0fba699cd33084e139c03c80370cba194432d8cd9010a10bc1f583ef07e200cc1a284152196038486680c921f30a546864cd980aa342c69b8083169a0a5406c8cd89a67109c2738079006e1974328865b1a66021421783eb07de0fc40198345082a432c8668d0d052a090a866c07901b20e9487c50cb84ee09f4064824301c6340a699c05519a6342c69b80d501062d3414a8cd984860e9467c81cf050e3394660c0ab042200f4194c695228601c201bccc10652036465f832901b200dc6964caf9a92123465546bf9a8a199c6a045d39a6634fa01bc6050d7e068c2fd81a109560ca406c80372326174c6868caf0ca23504185848d16a132be01b919306520364686830b0d7e068419480c50ba618140d185fb0956036406680b70ca2350463e8d4309ce12341d58d3716620fac20183c88d7f46d4194ccc1065232ec1948cc1006e464c885818900aa336465781a10346421c35f80ab0d261e843578ca11a1203b4670c30b02c932be01b832919c2421c0d491931a120c2c657469b8d3602aa699c6671a75347e69a86671a61336666080372326442c06283291a3e421c0c4805503461afc05586910f3e1ccc05b86511a6634c469683bd09ce10dc66c8d2aa10f0a0c8c98d089a3f33840d481631a3e02a46574ce79a6a107c6964cd188323512657c3292296330401b9193221601546998cd11942342469683bd02ea051c6578c790db645fc3c791b319cd347e67081a91a3d32be668817302ea323463c917f219632bc6714d1f8652452c66080372326442c0c48cd1194234240ba828318f245fc8d9910519c5339e340807299c30ca467086bf8d7e34c2670c03723260ca468482831982442c0c4805501561a443cf87330652337e69982e11a590ca619490be8d4f442c353816501da45ea353d1a106161a9a66cc3f107d5335e1f88434999f050c0954caf837e32ba666c055028e04aa665c20b05720b6c196832a999300741034cad8b4e0f8264ec283236d325616d8204992710a420d8d448653452c01b91931982031405b865d0ca2180c32d83290842106c6868cbf1a8634dc1d583eb07de0d1418583c90ad6348c20a8b350aba45fc6734329818a030c2ef8575006e33048c9910b031202dc02a8651065234446a18283074a02ac6498695086e1e3c1f8871b07d60e3c1a18d3c8653031406185df0aea330401b9193016e015432883ab192a32741948393071e123419f834307de328c0d08cd28653442c0c4871b0e3a1e3c3c186950d4a02ac1418ccd1966068464d80ed091a0ca40974c9d80aa02dc0628189006e464c660910b0186177c2ba83ab192632740d1843b1a81327664a8055016e03140c480372326330488580c30bbe15d41d58c930876335264ac055016e03140c480372326330488580c30bbe15d41d58c9308760eac8a580c50186177c2ba8cc1006e464c88581891a1a32fc1418673043e339c0ba917f18f9324e32887370e761e3c382871b0d360e3c055833f06860a0c1f78d0a98d7442c6598cbf0506465a55ec39313ab469438b4701a2861cda37fc31920bd1b46141830b0022004c0b283d9047119ce02a86728d4f199c6874699891a44fa2eac69101550b861de843a80cf0e9421d4037806e0684033917285bb0a2c1438d00854f00f40f141ab874a10d208ec2e105ba417a01bc067006e33040c480c3016e01546498c99194e01e408e91a90356326c12181cf192e08442ea8cab05120a9c29280d7019a46ac64e45d5806e33046498067194e02dc06280c30356326c1218c99039e325c10891a9023a01e40c480550bbe15d42e982870a4b436c0fd41ab806e019c65391a9193204746608c9300f2062406280c300aa0a042928cab0bbe15d40d581fb0da21d8434c80ab0ba703646524525806e019c3338ca680cf00dc0d48c9900ce06ae10c8ca880cf00dc0d48c99034632542fd80c50186180c03381ab023a33046498079050e03540c480550a4a1b443b086990156107c2148d2c8a4b0a1c19081f880cf00dc0d48c99023a0a1c06280c300aa019c0fd85750bbe32ac153c57d1941047606180b7037607041218c9a80cf015401b81a91982324c64c81a3192a035403382870d921e7c374811d055243f208ec1a9006e068c64a80d51982324c03c8c99050e062402a86d10ec21a6405586cd0f1e1b6c06280c30c0617ec08e8c9b03820c2c11c85d303571b3c655411d998206a464981a3192a030c8ce817518d5019e03c82870312031406180b70ca2449436886cd0ec21e3c34c86ff0156) (ReplayFast.packedGroup 6 0x1b142f5466b810a194421683ef068a0cfc018802720ce19aa364c3a9073e3492335c28300f200dc02a8cfb1a32348c0e08215007e0e7c038867d0f3e19ac364801521ae03b416d8137194919e6328811d006e019c2168533090602141f78345067e0fac1f8815d0506065403c805501561a4434a879f0f1e1ccc38d86791a4234b4367c3b108691b16042865107de0d1401383eb0cb60a3c06480e320dd19e602a81ab071a0e7c691406780ce44346958067221a4462033c06702ba0a0c03c819500aa198e05586910f3e1ccc66f44e9832a01e469944e385be20ea11bc4311a6907261d28d3680cf05741418079032a015405586930f421abc36c872500ce071c69b83a500f2065402a9196838f0c2c141819500f213a427186d10b4e0f7411c887b046e0fc42e081bf0392071c12286630632023482f8c371872012404e40678cb617ac0ae828300f2065402a80ab0d221e7c3998679051e1b140338d368d8b017c0ae828300f2065402a80ab0d2a1e3c38d86930f421b6435786910f3e1ccc185811d006e194436882a7074a33040d5838d0aea0fc41ea83f50906332443d82370a66091405a84310132320233cc11d0c0617ec33c8d3f08621b3a33cc15d050601e40ca805501561a543c7871b0d261e8436c86af0d221e7c399830b023a1b4433c82a70522351233cc03700aa19441d281ab071a0f5424182390a6607042188d00854f00dc02a8651049a14cc24183950aea177c6a2424d886235120aec195023a01e40ae824d054e432c6498ce6854f342420d8d0c849b194401b842d0a66120c04283ef068a0cfc013803300aa0a9c5a690cb04860b7414680ab0d221a543cf878f0cfa1c6c12686790d8a33da33cc055071a0e541cf857d19e90a9e328842d010a0fbc1a2833f07d60fc46848d07054e0e7c38b879f0e6610d4686415d99a219e4668828b032a01e402a80ab0d221e7c399815d2326058468442a7806e0154328853309060e341d28d0c82c3464c0338d0c82bb33441458195023a33b40b0815d032a01e467b828b00aa02ac15380bf0d8b020c34a878f0d9a1a443cf86e9051600dc02a8d15042a1b141228241005e06ec0fc82db05be04dc65046c585160a92153c083047e090c12281bb039e1a443cf86c51a2a338c10a82a682bb020c1458079032a015405586950f1e1b3438d803718de33e489d8d17042a07ec0ff81bb00260b6c16f8243072a328c05f815c98df01e402a80ab0d2a1e3c38d80370ca20d0c6378cf119b6031c2998483071a0e9467d4cdb81061a443cf86c5047e090c12281bb039e336c01e821b03c531be1a1808300aa02ac34a878f0e3600dc328857d19820e542418533018e090c68c81bb22390586041807900aa02ac14691911a5208fc12182450376058469586930f4219bc348879f0d1201e402a8ce318f200f4693416180f2015405586930f4219bc637803d1a2633e41a181609a2701542be82110a4931be34987a10cde01e402a8ce518de0d0c01c816099db0a2c03c819500aa02ac34a878f0e36342c6778d090afa33046864cd1823a43d469f8cd11a26020c5a68d0105ba065403c805501561a4434a879f0f1e19f438d81bd1a3a085469a834319da0e946a24ced810600dc02a8651071a01c42418039007a14cc6408ced018e44aa0dec6950f1e1b346898083169a340416e803700aa46ec1468211037a090c0fc8025005e0b6c16f8137195543d60ca807921f2464c684914121ea344438b83ab0f3e1ccc21d8d0ca1cb0b7c8725141a21a34ac88cc4191a594436210841b1a6d43f613e828719e143e6866914aa1eb194401b84310a66120c02a8cd906860e541c68575074a43e42ef50cd8862419e30185fb0d9f0a443674d3381da21c616f913e89c334cc03c8195061644648338d491a6210a4142805501561a443cf86950f1e1c6c366887100be1a4c3d086d90e660a3c6a084e119d215d410381bb0ba208e2270c0850ca21382438cd49050a34c4214803700aa180c2fd8cfd0b1e07042be820110e20e4c16d82df090604f465350679a620e946a04d3381b235025b3c58f0afa2d9a694c28d2339349e12483d102c1346e66b83ec9883199c6a24c3d871a138621a833f07e20fb2126c0551a0234d468e8d29042a00fc1cf8070849300e4047415d890604f208ed0bf0ca2138408e8085085e0fac1f78d3107e20cfc1a28d27007e0e7c6a0807900aa036420d815d04ee0a4414b8d1b19fa08540ca832882bb106c06c85df0aea10dc8338ce8823b138469d84e309d231040b1807900aa350406c841902ba09dc1488297052a346c67e8d0f042a07040ca80ab0d261a543d0878f0db21b34868823921ae093412485a9023905762708d3b1a82106461e815d1a1e06546994c7f842a31fa699c4e119fe34ea660c41900aa0d0c6604cff8bbe15d420c80d900f2015414180ab0d261a543d0878f0d5e1b6438d86d11a6233a602a8cc1874a0e3a0aec4e11a82036403c803700aa020c5a6823f048633f41228025039e032467482b50422346c13d815d21a130f62708d3b187a350263fccff21ad05860b08014987b138469883a5016a02ec20c80d902c601e402a819509ca343c14180ab0d221a4c3cf87a10e661b6421b83f107aa0fcc1fa82371a4e31fc122910c89cb01545a6824319fa073c1438cc119d1))) (q (q (ReplayFast.packedGroup 6 0xa0c1d5912e81e303cc08e919300f201540788361193a02ac34987a10e4a03cc1b0811d2326019c03c816109c210b412686a71a6d0d862188d4081e303cc08e919300ce015407880f3188103c603c8651085e34dc61f8d0d06860a0c18580ab16ba1a4c2d285a90cca1e8435786d90e4a03c40b240f3832a01e402a811d01e6421c33140f381e60fbc1b090be8d1f1a543c7871b0d261e8439286af023a464c0338079006e015432884e10a66120c1c6816100223382270c06700f2352468784e10d4e34ea1b0c3a5023a0a3c8c983610cf30e9401b80550ca214cc241867886c3019c3288d0f19fe0c2c1b08d3a87df0fbc85f44e587ea23121f7c11d051e03cc2ef857500be019c03c803700aa194434780e50192021443584e5064e02aa1b0c86b16660fac1f7836107911a9e1a18cac8d1f14848b940f381e642fa0b0c6910f3e1ccc0b040f3823a464c033807900aa1944218842f032a1a3c61d8d091a6234ac185828316ba02ac2d285a90cca1a4c3d086af0db21c940b286d101e30f6c289800f01e603c437f82328d1f01e402a86a701560a0c08e91931a0a10c408e828f2326017c033807900aa17ec30286a70156176c105820705d20734255868f050619446888c9b19ba123410f8a308d4f0e94832468f8506343a272c6950f1e1c6c34987a10d5e1ba467442dda22202aa0d5c28121ad04760d5811d082e419c69684291a89047627281ab0d1e065403c805520ce0b7405586950f1e1c6c6a2811d1a591a3e03386510c0617ec05d80c7086210b41268d2d19f634dc2c7857d18562d6c2d3831d19da2e6c159823e89cb06ac27290670d7d13960d584e50d7d174e1ed85a50b52199428980f301e21bfa272c195035601e402a842f1a6e33ec6968343050e02ac34a878f0e3610cc1c783ab1a8510ce2bd8d42846f1c640dec7a10e4906ae0d584170836107c8338d34835710cc0d5906705ba194401b85330906419c03c819500aa02ac34a878f0e3606f434987a10e4a1b6435786910f3e1ccc33e8cf71a6a13a465084991a5e0eec21a83f1046e34ac1efc08507d508de03380790ba60fd46568c791a5234220dec055074a13920d5c1950866019c03c8055086210b416e80ab0d221a4c3cf87a10e661c940de8cf719f234041a18717035506f603c819500aa02ac34987a10e4a1b64348879f0d1210b406380bb00ce06f41d282371a561a3c1ef83db0b4e001c35341bd80f2065402a80ab0d261e8439286d90d5e1a443cf867d0bf610c4301858f085a030403381bd1a561a3c2e983da837b01e40ca805501561a543c7871b0d261e843578067006e19440de830b02ca2d6c074801101da15f41c69125195506f603c819500aa02ac34a878f0e3606f4676857d232219cc660821119c910ce390843320ce347a5a6c05501561a443cf867d00e2001429247218866019c02a87211a3d2af619981b88e43065420b80c7017601e42178d2b19ee0a1c05586910d261e7c3d086890d5e1b64392868f07b6001c36886a79a1234a411f8c79048a023a347c287016a02ec03c83f107e60fd46908c791a52012c6848cb50131174e0ca807900aa001c36880711a1208448c88ce2886710cc83382dd074a106c033807902b200dc02a8651032a02ac34986950f421e3c357871b09ca120c8b980e50ba602141f780270062032414681390d4d174e34a878f0e361a4c3d087250836019c03c85d319d21a3c89d857d07b61c5e65683f519de34a4638468f8d2a1e3c38d841b0ba633a4680857b1a95174e1a185d289cb0e341c9833f068619ac89d8d3e88670e9420d8079006e01540ca868f05ba10cc05586910f3e1ccc38b848309ca030405d8651027200c468d44e580f2065402a80ab0d261e8435780c70176019c0ac86a7195e13948c88243091a325c0dd8d1319311c5e34a878f0e361a443cf873301760e9420d80550ca230f2347c195018e030405d841b00f200dc02a868f09061c5c0558283050e33f4677848d0486326401781388e2f0e9420d90648d1f10bc0ca80c701760e9420d807900aa1c5c0558283050e336467783431a5208fc1c68c71048a1c841fa868f04911c5e02a86930d2a1e843c786af0e361ba41c646fd8dfa15ec67e848d19311bf66a3848d19511ba60ca806700f200441a1816506163362364c0ab222604aa340c33f068619ac69b4679852e106c2ef8575157904762148651006e14cc2418055023a0cfc1a1866b227607241c9466b8ca2057604283ee823b10a432880370a66120c02a83950afa33ea050d067217d019e03380d91a5a047403380d5019a036463e807f01ae3464051830b019600dc32886030bf602840e3906702ba35142c783eb19aa33ec20185390afa1b241e38b36838f017c14780c88143047421680a082bb419c69b8d450b4e0572051cc7d1a523432050c06701b2033406b80a30142032c0ca811d00aa03040638431049a34dc68c8c7d068634a4686830b0b4e05740e387a10e321bf4335838f0aea332c4fa82b300ca45ba335c06913e9071e35786d90e4a071a0aec6030bf62d9c67d4067823a00dc033842d0cf2057433586c5229519ae0428651023a10b41f783451a420fac1f88cf719ce419c68a8d2d042a00fc02a83b100e21a043c787370879057633c811d006e019c216815d0cb610a420d8d450cd6) (ReplayFast.packedGroup 6 0x198e01b8c4d031e01f4147919300be020432886630aea177c10380c5005e05c21f7c0a122ee0fba33cc03718ad0fbe05090d50c0e17ec17d83ee8b53015c02c8c9887df056443b90d5010200dc6288c5d189a311c143818f05be0fbc63385a718a60a34121802f2186069c2d443ef80fa016401b829118be0fac20c80ab0d2a1e3c36683ef040206ec0e0824318a50fbe01b8c650af6316a050c233229642fc01b8c5d01420fbc33c868e8d2306840644679861619e401b8c5b0d220d0c01b8c5b18be31941d1805b06160a0c072828f2326442c32886030cb61a5c15c8265048a313c2b681bf23121b6c3c7871b071e15d42ef843120c627bc2ca8b588d2f00dc1998c568d2300dc62f80e50cba194432d8c4308220fd44308b3f20c6068c21881c68d1f02848c983d88d0307340f943efa29642fc0509193221606543408d0b1a6e0fbc6958d3d0506016c20d83a3232d1a060ca80a1051e45cc21885df0aea464c88586628cf3108488c4663806e314c1f58c5f18b63194141841900b60d0c2d2c3a3225d08fe34b80aa814302848a540f399d6275a050c0f3018a0282079c0f3046700dc62440f380f208cc0798083051a08fc1228d292322065401b8c5d006e319c2128c5100b216922e9c03718ce16a63338c62846700dc6248079046603cc041828d047e091469491912252450401b8c5d0b4b00dc6288c5f189e310c143804307ea034c272d133011d03ce07990bf0467065486684e081e742fc01b8c4904660f6486686070bf60bec01b865118a2311c83180f2846742fc8338037189210c401b84330466318a219c03718b908ce1ec85a5221608cc3d086cb0ebe139c894841700ba00dc6288c5b0382149c241813d05b608042bd8c64846710c420b87250db21abc273803718a230d40e0830b0da208e411985d302c905860b0906687df34dc06e8cd287d700dc62680dd18bd0f6601b8c52846708cc00781c102ca33e42738cfc86c3015405580550d2a1e3c3518c9502510c9e29c84a6806f00dc8a540a387aa2842033c28304fa340a01bd0bf00ce00dc21983270146019c1ec836120ce019c01b805f038e0abc65d82b502d90d8634c841b074a419c33c836087b31974328865b010201fc0428c6d0822139465e436180ce13848c9805f0d3200dc02a81c7055e0ad40b68c6a864f028c34c8067006e19442fd86050176105c217843109c20fbc1ec8cbf06c234dc86a817100fa329425580e9091a2d4419383ea87df019c21884e1082e030405d8699052200dc02a86510b5232ec03d828321aa05c40558ca101d203dc34a8c8d0f1e050c35181290d1e0b7c67b43d980ce10c4270842f082e02ec0518699052200dc32885fb0c0a0f643318cbd1a7601ec14190d502e2328c25580e9091a2d441f5c325227d0f661ec919300ce10c42708417018202ec34c8291006e015432883eb21aa05c401780e901ee081c2ba8cc1054e1c7414187831a1e326c64586a5091a333a1f5c07d07b2464c1d280670862138420b80b501761a64148829900aa32cc14183ef01560fc41f983f50d2232e4636879f0096026433e82b3198a32145aa821f00e10f66033843109c210bc20b80bb0d320a4401b865107b233e43318cbd1a760a1c03d868087b3019c21884e1082e02ec14880370ca20f6486a8171005e090c1f585a585060a1c67743eb868601f41d2869900aa0a9c05586950f1e1c6c37e838c87b3019c21884e1082e1a646588287054e15ec66240a380ce00dc2198067006e028c8778cba81471a641ec80a3050601ec03380550ca2106c1d290670cf2138405585a50d221e7c3999137086e330c69d83f101020faa34cc067006e0364219d0ef197d0f66033843109c210bc20b80c10176028c141807b006e015432880ab0d2a1e3c35183d90d1e10cc65f836121aa05c465280e901ee12346678c908d1f019c01b80550ca232ec86a8171194200bc07480f7191a050c09482db22f110ce033803700aa19442d28cbd1a7643540b88ca301d203dc2468ccf191d0f66051807b0506019c21884e1082e015405586930f4219bc21780bb07b21a3c67d84331a6d0f6603d8067190600dc02a8651197633dc695817103820f6407480f7002a00ec646468f80ce10c4270842f082e02ec01b86510b4a32f469d8cf90d0343540b88ca301d20b7c34c40a380ce00dc051919321de32ca332d0fb0cf9028e83380a30522019c05d842f086219942d4866309c20a1c21940a3819a0364051443380fa105c033805501561a543c7871b0b4a32fc1b0843321aa448465245a980ce00dc3288cbb0b523422332c067006e194465885a919dd198e03380370ca232f468585a9a23e05c22d2c06719060f541f744e18332067465390d519850fbe03e83a500aa43da153c05500fa19dc66040f1a1fe1c62033c0f101b2033406b80670ca23464051830b13de03c4033865100ca2592126c6dd18e9072602a8c7e823b120c29940f386160b7c55f40f1a29600dc08e80f101e634b4079841708421b1469b40f3882e106c20c86c51a5503c60ca80f101e634b20b0c65d08621502078c0f3023a0a3c8c9806700f200dc02a80f1049a327405586930d2a1e843c787250e360fbc34784e10d8a05840e483430d4e0a9a1f7c079023a464c14780f301e23104126c0550bbe34342ba86811a86)) (q (ReplayFast.packedGroup 6 0x334e28a8cd18ca21982667c6b90e4d33361b8909099971d042314cc98b62243a2fbc5f7061a21ca662c619214d330e38a8734997f154c2a880349973112427e4c8d8a12323265ac4ad214d32be3308c918b6a3242656c5b50cc132ae03c807d0a0e145428d88f9191a236a654c5070cc1329e15985ea994b459c31e4ca3839e08f2650c5c91937243c4818c9980fa01ec6474c9784b207844074c958f2a1dea649c795214d324603e807b0b86240c4878c8f8a9616c2646c44309e11c7e02c871f225a4374898800b03f5322e03f80e10191321e28c8502990b012c04b4c8387be05741a2906e990306640ca819d1e1531fe1a183ab0ccb0e3c332807098fb015c246877d210604ba344d1070d110cae01f80d704420edc03840ab84fa0cbc8b680ab065531e601f839f071e31d6332806e98e3145428e90c10036025a637c1a501fa05a227cc5cd082505ae27c816a98db040c0b44c6b834a04da633c19905be04a2632c44f0a2a14a427e4c6381ee31860cf816898bf07cc16082d298bb034c02283fb011d316e2f0866098b3316420e84272055316681e841b2059315e26e853298ab15643074c5382f6396a628d19f0719313e28e840a989b43840fd4c498f2e0dfa55ec0e51579311e87081f8988b0afc1684c43883a1752620c3bb187f01bc61ec6870e7610ea55ec1a1157930ee0d4813698730a4415c469180ba1a4261bc0c303710a161429130986b147c3304c2b823603e41684b9b8992111c85e4b6786820e325aac05106fd2d463cb838294630b243074015a1020052508c0e1037109ae13586608f6700cc1c047ad8baa1a6c33e919f0f591ebe0e981f28f5b01c4003838c8f57123409747a9893204f23d3d14300e11e7e3cf81368f4b0d041c747a38e1e19623d0d07d0ac51e7e07f82d28f2f0d241a3860e8f1f065c2ea478d8b8a0262154c6ef05511a5616786948f13051c38b45a9808e16a217cc63705e50bc6178860105f10d8602f836089cb01dc272452580b2149216ec05905b90a9e21082a6839309ec0e4466d80b619b23c3c18d22091e1603d91888d9f03643674783883a10ea353c07d0d4d13a614384e88efb108c8904171831a05c23bbc18d19991dae20d8ce8849301dc124476587764212038c05500e101b602a806c80df0154037407380aa01ca2b1c6130ac507e602c81f8811f01dc047416580f205921c8c05b07210e3e02d838e871b016c1c6439580b60e521c9c05b0725080602c820083f701640fd41ff80b207fa097c057025d04ae02b812a825b015c096412980ae04a21edc07d07b5119630a846488d3185423444678c2a119a231c61508c508e603d823887c301f41f0463f8c2218fa321c6110c85118630a84608acb184c2b2455f8c26157a2b0c6130ac11d2e3cb874a8ea31e5c3b547258f4e1c92395c7a70e551b863d386e08d6b1e9c35a46718f1e19c2388c78f0ea117563cf85d48e1f1c4438746fb8e221bea373c7110dcd1aee38886ba8d5b1c44356475b8eca1d6a3a6c7650e991d163b287448e631d9439846b98eca1ae23bac7870ef91dce3c387748e5f1e1c39747238f0e1c8a3b6c7870ed919d63d9867483971ecc0e547638f661dda3b0c7b30ee51c1638287848ebf1c143b1473b8e0a1cea360c7830d8119be3d0866e8e2b1e8438a46c78f421b1a32cc7af0cb11c9e3d686588e4b1e9432c47218f46196238dc7ab0cb11b0e3d486588bf31e342fc46758f1217e20e5c6c30395005633a80148ce319c400a466f8cde00520d5c05903551c5e076805722051c0e02f91788dff457c8b246fd8c5e42e21f3c08507cd027603f809c813301fc04c420580be08121f4c08507d10fb604283ec841b017c106420980be0822103c05f040d082e02f820a8487020c121423d810608f211dc08304750906041824089ff194427f45018ca21402281c6510a0513f632884fc826f017409b413d80ba04f209fc05d027d025e03f8096812b01fc04a409b80fe026a09dc05d027504e602e813882d702040b54169810205a20b7c08102dd141632885048dd3020c64344e1832a1382372c62d0c8d1b7601b8c608db700dc62f46d9806e316a368c03718b11b3601b8c508d7f00dc62746af806e311a352c03718891a8e01b8c428d3300dc63246978b92198234acd7b02f2358a349c1a10d1f017487446638f0e1b922d4c0e100fe025c8298094884b01740d0813687df13441f5c62f0c8d0f761ee817502e638ea1eece6902f23b421ebc2cf1dbd099603f80e10129093629d866082db068c29940ab8ec21c0a050c7050e4d019e33c80a122ee00dc62e816d0156464c03380a100fa435401b8c55227a311c626805703320cbc8ab8c45028243bc0d38c63084643c2055c03718ba028486a86070bf60bec0b6833b049a056443b83d700fa43f486a85a9006e314462a913d188e313416f8199065e02ac4eb8695228a1e3c351914902e303ac0a0812882db0fbc02f80a1010219440b6819f02e200bc8c1917882db028486a81590c0e17ec0b682f504c905b6050815902da099643b83ef2326028401b8c5d18a6198c2d38c66846b00c41c2416d87de028401b8c5d0cc6319c01b919318a6169c212828321aa311c02b8c4d031e01f41478c5f07d602ac34987a10db21c9417e816d048a08d400981bf07ba313c1fa82651885) (ReplayFast.packedGroup 6 0x3482692c0831a4a396c0ba81791d91396e692807f010638c40b98e629af701fc0418e6f02ea3d9a6a5c08500cd352669a8d2f017602dc2a28541098e14ca6a3c6c30f2a33126a2c5bb119d350e78b82df1f1935061ea84ea9a7f110c2314d2f810a020428b8d2e9a7b3a8c71381751d4934ee22084b308c534e67638d6f04323b52693cd2710fd34de288862b024e12cc08884932132118a69ac0290032046a699c54b045a0f542d84d3180fe020c0408e511e82092c7a14d2f8892140a696cd9f04223d12695cd2b05be3a8c781817b1c8d34ae03f80811e6a3ae40bd8e529a53171c1384d27864a215a692c07f0106020472a8f3702f63aea691c7750b593486192885098ff108463f4d1f83da09ca68ec16311f9346e2dd88509a3300e4037918d0491345e317864a9a2b00a405b81369997332c3614cd999b21182652c6111949344e0bc8e6a9a230a4c0ea82069a1f438c094446d9a1a0734381863503e6170c2a7856b057e198430782d305ea11b48384d0d851e0f82685ca2914360d4c5064d098be217d424841dd83b6077430743e1839a081a11bc42106860e5411b83e09a0f039419982b89a0708847e84d01850e0674898425f829604b204cc0e304be026267fc0e50346032267dd0590c7d33c62a5856299db01445a84ce186ae0d444594cd587ea0fcc71b4cc999560c1263acc75071932be71f814b1c4d32ae31784cf0c8d325e0708e3c992303ac0768e288d93015c364491180a200d2487c1bf049e461a481c55511f318d430748eb831a445c09648db898e13341bf48cb8f6219a245bc317163d21ce2a485608ec31d843b348338a9244e23aec51b0cc11d5e28d84788e97186432046df889e13fa2fbc0f702d10e1e67085f7070e1dfa2fbcce10dbe0e1e1c386b900ee01e40c181ad0eb617dc65585448bef0e1c35c807700f206142fb891109aa33c446d46df870e1b7c46d86150e963384393474b8dbe236c6488655070e01e403b87570eba1aec3a5475780f201f46558c8d0ead1d2e67881848dbf17dc48884d510661b7c28f8ced11951b7e3a586df120520ce1c38ce10e4e01f403d85ed19910e1e2fb89110a22144c28688db119623e426a8449217a0e1a3f2c5fb0cc11d2e1c385c306e211e4396c6090ad51b7e2db890e8803112485e4387880220cc18c8386880322dc36f84010e57171c3304387916e1b7c1c3874b02121cb448184010e561f9446d472b88f21cac3ac8663192d1f962df8613195e0d5466c87e508d11cb62fb89110c8e22dc36f85fb19e91b7e28d8cfb11b510062fb872d12210e1e1c386df11b61d2c23b840110661734475477b8ea21dea36fc387080220cc2e688b719f61b7c3abccd111f11b7e03c807d0eae3232200c3870dbe236c66a8873080133562dd890e880322dc67d838719aa0d14200853d085a19ac3304cd5869e22dc3f288b70e96042467d861500fa34e46578c9b99b211a236fc3770632240c2df8c970dbe1d8c66a4c978b7e01dc03d8c96870f232c28983868e53170c2f5438791960e1c676834f00fa01dc1fe87290ec633fc1b58c9a99ff1d2c1c38477009e0e042e188eb8bee2444330872d8bf6191a1c3c8cb0e96013c1a788b700fa01dc46d837f0a1e0d141c38ced07f90e1e03c807d0e5a1ca43a0909f211e32344758c6511f10df61be801f070d32861a2837e909b191c2fe856c8e9722dc3a588db19f601e403e884d191a23e43288ca10cc133f6305857099b31d143934ca1916e1d2c46d8cfb00fa01e44268c8d11f21944657861500ee16d465088cb06a20ff43948763192132862da85cd19b23282657c50f2146232a426c74b11b633ec3ab88f90ca21d643ba8cae8eaf17dc4888757069e0d5448185c310991d5e28484430eae1d0423087e5897a1f9267dc5071956147428a8757119623e43a083510886119c678c1110fc921362b585fd0c8d1d2e28d86f511f211ec21f84470e5623ac3ab86230a461d2c67884930bfe17dc488864b0bee24443f2812705fe2132678c4b70fc91bd628b844908f517de678879322e217dc37a890299e317dc4818779121e32662db8c98996b1cfc3b4855f0bea1182395c07900fa10fc224844711f223ac279c52309e517de2fb8cb50f261d54655872b119633c467ac5c30cc133c603c807d0ca233d447c837719e133e6224847e8e57170c2898cb50f261d54655872b0bee01f403b8ced07fa0d3c67a866099ef07b416b4cf580f201f4302865108fe23e4678cc8d11b521ce188887299d718dc2554ce58c6e0bd266fc44708f932d62fb8ce519d632d466f8cef86e2120265ac619196933b62dc890e99d7146c66fc8db19be3312672c619116e33948534ce98e361dd42d84ce78c1215b42b58051068e0dfa672c5f7095a12ec25a88db11d6146c671c44708f5203e3c98cc48deb167c40745f78bee1bd428888da8deb1bd447c84490bee141c30c85131196338c31f90a7095a11e485e8377116e16744814ce38bee144c46586f511f2194428386530f261de4650866099bb0ddc2b84cd59932243a37ac50d0bef042403c807719ba19540c286b30dea337432a807900f6335447c807d213e17dc2784cdd99ba3386189887299bf12fc3f24cdd8212184403c807719b71c9c35c818499ab184466a8cd31922171c66cc77510660c6438d4cd58b6a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c9e02e8f7f074a407c79385391ef93dfe8128f290a72051c7bf50399bf60e746f848cb8c7a232c3c84fd9876e40e2474c05f1fb223a47eb511fa23e0eec1de9038a23f40cc1df9036a23b447477acef51af20ef477c511d892607161d283ab1dfd070e0e281c30ce9124e2498d7ca2331c748969081226200240955117873a3802889c54b0b6e1582888c54f0ad9443630485fd094d37be6f78ddaa217008c00b811a9e7315242af458d850e43922c4c58d0bfa1622733d00b073e401a72cce591e7205e47334e5982f605cc72c5105a20e04a27bec1471ef9440e2e790fd8c3219a287cc2110f7923ae16f828711d543de01380170b8a170c1c050f18182009c87850f58a2e19826cecd531ade35340ba8d6c9aa743d46a981791b3943d60bd81731aa143c62e283e8a007400c6f944939b060e8c6bc44658c56110424984648ccb004c00286649d9b166c1c58e108e2b170c2b5435d807e01bc1ae87150cfd1eee2df87ba824701747664121824604848795003874a0ec480143018c620c0432450ef874a0e8c71250e98b96198286ac62f21a9439e2208460a17b18c417f90bc98f30d0463c48e980be0e841dd8dd2908723a442181f7100d43866fb81491b193b3676690e11aea01740a08d8ca1c301746da8ecd9d9a051c0a68eaa9d9b3b340a18f0ea1af0804873812ea1ab0c0c3244f79828e3de26f7c20f1bdd3abe0a3814d1d5d3dc684883829b6736bc10b8db29edb08641108f6c9b773dc46dd82191f15433612e82b89a73017c69c4ee99dd235cc10c8ed8a1871f8c3e8838b0fb13e8610a82111f4133f62e581ed19fa0b4285ec05f00ba0afc17b509180be423e2a7858aa10f1a0c38e83a5071a001c037466d8cda07ea842c34107360e32833c28903f51e9e21a87a70e6d3dd67ba82151ee5419605a80b30bbd418e201905f868a0f9a81ed0b7040940b62738164a057064c076812e9f7b0d343074fb3850208027b3c04f07020e1423a83ca9e8706640974f41885e0d341f44f378e361dd42d547598eea1d6278bc13905f53c2e3c987690abd3c1e2238ee58c6e183a76fc3551da3152c2af472f86321cba764c54f0ad53aee398876e994315b42b5805119411cbe2e0808d0e361cbc1ff4ea38c6e1282738c2c3022e0b5a6bdc36506ea00d211ac01b046934ce2df831503c20a7c12d4d298096027268dcdd11f8a0e7c7e3457f8ba215fa68bc1f71fa131364338014908b31340384015802a20ec05c802b040a202440f8d1500fe352c430808d1c9a0b7c73c44938e7a1d242494015864a0052420c511107f044469d481d8ada182c16847bb83c215923a6c5b91a6513462688d1689230a042ea43d18c5a1922115c34321e505c60158204821b18341694015802a215c404810d02c639c440e4113899e345a086c809010a020442385150a02140c2ff864b0a720ce200ac8091a2a021404086111af60c441928d1b1d4621042888015108e145463285010a062114290843f0bfe182430e84b11a521c84392874d0f621e4c24886690c7a15dc2e78587109d005642085111a361eec188861100fe01d4041808102c6196439086bb213e32346a5883f011a0f4472a8e47030a060c1158113021a00540b84d4b8a3a352a751cd2f108e058c738c08301023d4c11688509cdf046c16945f98bf239ae3a284609cd3143c6984d458b82351272bc7251b631e4c3214d29862218443cd8727208e346a404c8091a52219c6bdc3251039352e2e28e5a9a8716e441a4d378a2614344624d1f80fe020c2e58d1e9a5b134c23c4d299012349e40f886780fe020c1598d2890130c0c6938d4b1012219c41d4d2b8c66129a433c3190c3e18440428d2d1a6a21942888d2b10d61454632866110ce16d42588d309a5734ac330851d10c20234042807f0f9621ec08883d51c7534b6697851b10d61984695c7f5048a021403f80190056170c2e2887b10de07cc43081e1011a0f547384d218a36131c6714cdb9d8a05d471648099a2a01fc04180811012336c6958d211a4a34d4697851f101620040b1808d1ca934861998d211a6d34ae04180b90056081403f8d2b059e34941998d370a2a1474734808d1d06356410a8e769a5734ac05c802b040a09140418f8d1a5a3e6c10b8f9e9a5b02040418f410172341c6bd4d2b817200ac1028245010634ac6968dcd043e3ef2696c0b900fe020c1088ebb1ab2341c0ba8db09a57020c0408d2c9a43058c28a880a99b7202468a83031a4e02e40158205048a08b46908d0719b5347672382df1ca5336e28383110c22214468e8d2b021234d428f88cf0b82023466d4d2b80fe02046954d219a422022698cc930d8534861168d211a3b145468e4d2180fe020472b8d31059e1fa428d851d11c2233c088808d1c51202668a82451a96348419988091a6e395c7378d309a6f02e40158205010602047838f451ea2367c16f8ea290130ccc05c802b040a020c1858e6b1a86202475d8dcd04363eca404c08501021fcc3df81631016319428185011a5e202421f85211a6e201275dc211041e377a6a1c0b9005608140418f8d1f36350c6e08ea3842a1fca735c661003200ac1228e6a9d0701fc0418e8302f23b92737c661003200ac735c5c303e539a60b188c49caf01fc040824f048e395a72dc08500fe10426a4c54b0ac134866a48d25045a) (ReplayFast.packedGroup 6 0x13fa34ec1a70bed19be28690b28bc3155c01a45278b8e0ae2247c0f505ce04da230c28f040d0eb60258094808b0eb41fd80d308360d040229069210901161d683fb008a034c259835b198610d222fc5bd0abd071630d85491e1618fa092c5bd20b5014e2be9066804b014c0128397038a43dc0128053038a01741cb81250d5e19821e1c2bf05ad071602e8d8f073e0e947944053804a07141cf83a50756014c81343898a3e11fa0e2c0531ef9045609586a10d3a04520e1c50908861182029cc710f1a117c01281c500a60e5c87b8143072e070c2398fd70cc1070e01380170706070c2a790911dea191426d41c380be387c0e1857b1bad070e08888d880a71e3402984d508be1e340298645072e009401380170706424426790c280a71ee42938c71072e0d3c3c684ad038a03ac0128027002e1fac308848f0706136c3ee90a70f321e4439185e121221f8c1c48597078600ec0cc848300a604ac350866f00be01747ee8f89038614e421f84aa8bc30e5c247901f024a1f92247c48f0fd5149e0e281410f1a117c0128397004e005c2938645099e13547b890c28a4f07140a08397031a0d3c3c684ad01d6009401380170fd6123c1c184db0fae120c09586a90ebe1f742f090a7084e149c3c9850908861f4a3eec6170c3642443f145e1872e1e340e281410fd6123c26d84830f720634638834f095a03ac012805f214e1e643c887230f6219a42e784290516162436487e301aa15dc1e1448f9ac21e342568025038a04241cb805f1a4217841bb90c3091a123c3ee85890b3a173c4654d618f1a12b401281c502120e5c02f8027002e0dfc46d84d50bc2430c3f5848d091e16242e78d098cd241348534c71872e00941d1812521ee3caa469c4fb21811f661cf90268fa71cfc230478d9a120092375c17b02e6397234bc5ff0c1a0bea2f0cd210fb1117e01285e108be40e22f0c3970cf243dc092866088bf35dc0124409833612340954025804a102422f839721ee13a66bc83b1076e40da22fd11f0a763c9a204c02508123e141de8f828813071405e802302e610240b48f5c8813071401283bd0812008c05e8168881305cc7af4025838a37cc01284091b6e1b6405e80af002e05ec0b98d611b4a025c04a8c7120d510262048e0d00be374c02e8d91017a02bc01185390372383c1998ded1c16037c20e84e902d23692204c397004e005c204845b08be37f41bf851d203e3c9a204c1090bc21a5c6b086d9015e005c04b80950b9a19842048e0b075a37f234bc69702f2369234bc0bd004643022f0c4ad00ba1bd446985290951009670580250eca3832092c027002e146c37540259c16071402e8d910db21a5c0938141024a36dc29d85391c1e19842e3841d00be374c3c6802504f60a246f685e11c2500967d7805f1ba602fc02980252262451c3e98ecc9f5f02fc012807b1d9b08f46f2478d815e005c069878d1ac11f4e0e0828103563b3410046978d2e146c70586d9072e19842e287d321ee43c46fe83f31c111a5e36c83971f5e147434b8f7c9f5f1f5c1cb8027002e1f4c1bf83511bf90e6e304847e838b0e6c0e28f7d9efa37f470583af1c213df67be8ef31c0d3df61ce83991c3d3bde1d78e0a9deb017c319858a9b1f01746c783991b293bce1d191169c4318cc255439b9c420edc1d8839b206d3bb6128808e9c430e6c0e28d79a0360ef481043a78b863b221cdc3ab074a0e7c81381c587360e9c1cb8027002e35e4710837f08ea07141cb8027002e0dfc23a805d1ad6360c24688db09aa23cc2d188069c430e6c7be83970d4a14747104d799dea3df41cd4d77874a0eac809439b9f5e0e5c0138023002e147428d837f0736046c77943b58c3a429a1cdc023002e046c1cd8d79076a3bb21cdc3a9073635da779cd7f1dee0e7c7794fd98a36046a7d7c3a70a4214f2795c6990cc13c9e36c86609a1323a48448d090742387a70ece1d203a0efc8104e1d876a3f6270dc39f07560ea481448e9875223a2684d0891c4523a61d283ab20810e9e1cb911d1a120e9c47483a5073e0ea470d8e1d2045386e1d388e91a12386a733c1c10a49386e1d483ab073e00dc1cb866121ee40a2474d11d1a120e9c02e88e91c360eec8058f2b059e052c87c8fae9c3700dc1cb90330762399c80e4e158502448a1d3cd09223a0e5c1d38e151c36383470583ad1cce37f270dc3a71c2a0e5c7938e1b0732399c7014f27874e38541cb83a107363804733ce1d1c4343dc3304e1d804e005c23b86eb8a3a0dfa363c6c70dd5385606080bd00ba18142fd8651094e14ca1d3ce0f1c420e9c7124d099a1244747338e151c3a0e647be8e049c2b44746848e671e4e0e5c29a8e15073240947be86d10cc140967038475203d3f5e06080271eff19ac0334e159cce342488e8f271c3d359670a83f71ac93c9e1d1839d1efa3802733cd09223a382c73383af1efa37f269fc5091a7d399e7088d09a23a017c02e8d09069e0ec41cf8e67206a3f5c79585391f0603540a3818d050e439410882cf1f5d342688e8f7f0a6a3c9c01b84ad2216131c26a84750fb219843f58d0920360eac8134d098b6a18741d283bd0c7a1e4c3c887690e9234242af85c30fb9407e0138017070617241bf4f7f9efe0e947be90249eff407c7bec47522151a5e013801707061a5c1bf4f278046005c79384750235)) (q (ReplayFast.packedGroup 6 0x1edc87e493d927a2e4254bca9709622a5c25f897494ff29fc25884bf13492f0630c8cfa88bb18643098cfb08ba3df25cbcc05096212fc4d54a97970e12e44b94a7f933612e45ff49a1a40247fc25e84b317990f8e1f19074927b2e5c259897c87c7320c1f1907a927324f425d84bf127124f653f84c11279262e4d084bb097e262a4d0cbc1098226824ccc4bb0982266249fca97096212fc49f4a97952e12e449e4c05980a12e44d04bcba40a12ec2588bcaa40b2f0425a8c04a4070d548e25201980e268c25b8bc2a3ff263425789aca3fb2a7c55284b3128930ee2538c3b094120960128824a3f7152c2d550958a4642528fcc4cd078947de30f8cfaa3eb077c8f85095888a42528f4c35723d147ce3189116a36346c439051f1860a0b42312c6230c4a2c2a8f7c62d222d47b626c8544a3d702d429951e986aa2ee28f3c3530b421eea8f2c443088a301a819d1b72065478e2569046a3c318cc30785e18aaa17828efc5c506da102a8eed1790069476e30f913aa3b30d9c23f51d780a20e0401981f2a277152c2db913aa16742cc2b050598b6e41628e4c5b7239147562648ce2a3a701443d7513b8b3e44ea8e8c5c50829473e1ab9091198547368b08434a397167c4ee4d4983c2352432151c98b3e41625fac61317e92a762df85b71539416631e8d49a0b235228e3c631218d16b62a585aca38b41f476851c384b2470637387709a471c6c2a58d22a37f10bc7de815c8eb31d642d545ef88ce17bc7684bf597ea1b0a872c79707012abe8728aaea37b29cc0f08a00a37717bc2b24e6b86ae39aa81ec297207946e62289060a36f10b41ef51b588a2183a8d9c3cf069e102a8d8d09f09d915be1ba856ea35f07342c551ad885a0fa28d5c297040946a62a7856ea34f170c88851a58b8615ca8d0d1a10b8216e454e51a197c616ec544519d803a00cc1bf48f98a9e23e25dfcbbf0b2e16645064bbf977e168c5155197804a1f42698c6111a6140ce1ef903309554656146823ca3170d141f45189a31216e42dd8a94a3132adc2e08bfca30f148c87e50278b92409a8c1c34507d933a622384cb19d145ee14785e4a2f318d42ab860ea2ef038c04a51738b3a27e28b7d0590c79459e2cf89daa2cb145c22484790dea0d148b1c04f0701351e3088d46a2bf18cc30751378b6e44da8adc051009a11fa8abc5c30bc53e0e2e38f82a29f178c29385e899f716dc67d8ed0a29b16fc3924e6b9cd63b428a4c3551a5a39ae735876e983b110460e514580a20e0a8a0c5d10c4219a289ec44319b132d61ab8cb4a277078482d5139845209ca89bc5bb14e941ae895906aa267147429e5091a1221dba897c5490c36456a895d1950bd544a68d385eaa24b039461b82b899b3185466c5123810e061a890c7470d5a055a88fc633094144760d8916a87fb0ff475d8562a22f136432350f987fa3aec7685089a1120fa287bc2990bd13ef61a58fbc8fcb44442c485e90fca4322872c5b721c9422606380b5211143c62a685d10b552fd63a88cc2955f2abc2df85bd15252abe55785c117e943962dd85b9151d422615c9088a1b3415412c4731811a1c9c39883fc8093012404b50cb8a262f92861c51316f142ce82c8642a1231d142345089885e179a843c1ad02a942160438274a0ef16f40e2506b885e177a833c32115f1413683e85609e6f152c2db8f36a07312d44c34ea39d4612a251fc5a30b2e28fa81acc630a7d22fe01288be9103009444048bb804a22ea37cc6f9061940ce0628136a05b18242c347098e12429a647c5b7191d3cae30f863e99d318bc25045ef8e8a1dba2f6cce90bda17bc2d8875909e133a63908ce9213e3caa7d9c04109c91ede7d987b6a04f0dbc7645025834a4362811c54f204318b42c3501fa0ee183a3eec4530c1d1d963ee87648c83044432045b38a9a17442d9501d863a2d9280dc4d90a793f761b783c89f671e548b84faf833e03227c1c2b30bcd3df6392879322e13dd630c905a9ee31e4c31e4f6d804a22aa7afc6130b6e152c67447a781b21e9a397c5130e5d1e3606c878c838b16440e24ef381b2421a776cf6d1ee9345e2cc8d169a0301646804c7d833631f2153c0d9054d072606b81c8998716dc661466f862619ba021c0431dd938761d58ef29c37386c70e4edf832e40b2696c5b71dbd13ce22284f299e317142f5478585061e123c1c0dd0f051a9e21086a68efb016c3be4cc78a3634b265dc1a1027132c62db8cf098d703f46354249819a09222c7c07900fa32f465d807b1966464c65890cb198e180c2fd858e9ebb19440b7803121da03140ae806682d7069c0b54d438b82350a79ec29304753cae2fa84f08b1f15f42c783869e5319ec8254f2789a614f2785c1cd04093bd626a864a9d9b0d3c3ab4ea39d461a4a72ec4c908f1383e2698e0b88921d5a6f6c59503c216fc43946d5851e082a112c59503c216fc11288730ed21b526ebc1cd041136de305858a9b1f051c2c64d7981ae19926bbd0e300dd19b6199917c8ccb19943364d6183823eca45bc313116d344e80890190b4e3fba661c35719e11bae3758d131e7931c628d847a91d314344cd48d981ca150a465c3a509d11f9631a854f0b0d1f763ee90888ecb1f7470f87651c451f76474911e8faf0d5c1aa8a0a8f7330541ab8bfa8f1b0eec21d475f839e07ca357c5150892) (ReplayFast.packedGroup 6 0x1bb637682a2a2cb086c0364ead9eba08ca656d1650a05124e01c806e82fb06b428d854509a6135423a817d2536124c2e385c5150e02345dc44938a3606b42a284d308ea4a6c2a0817b02ea32b40d384930b9617347604493835a146c2a28475098e13540be929b09261714757449382ea05ec6568fe51d5a124a94dc17b0d4a1982757c997011a2512756c1471d5e0e947564ec182d235b600d929a995b3af476083a51ad905f60bd81ad0a36151423a86a5095a05f40bf8cad1a8d3aa60d381689b1706a409e4d739d52362c6b9529d80f601e472a529b80620e02869c07b04f2091c86952998b9615aa91ac1d5052608127f2c0fd24693c9e3408cd1857e0bf402682d28a4b0034009852499530d148d64a918b8e09ba547c0f50275082e14b820a951714ac29e467b897e144469843b58cf60ed2527c51b1e4d209e52789c7104e17ec3168633152a2a2c2cf85a3151e29f41d385c306e20d3c5448ca924e1209e52789c7104e334454a859f15222a3a668ca4f138e209c5488a8f0b4247bc53e4a918b86469c2a785eb2192162a527c9c7104e293c54885990b362a5453e906d06060c845364827904e471c54a4827938e16642cf8a91151e469c31a89c7104e2a2c8638a950b3e168c5478a7d074e170c1a78371151249c4283850919a22a32413c635104e3f948638a94904f271c15f882710520c0417e8a950b3e2a3c2a7867923713f9649d82bf104e20a44e385990b3e168c5488a8f14fa153c1d391a723720d3c1b88a89097e3f9294bc5550b1519a630d85d10cd10d3630484ff0a060d348d65121a24211a294ac42d07cd12963068601094947f649f91fca527147c20a529188a6129a947c2fd215d4a361898724a517184418985131ef949ce17e8c448edb152c3b6877524e61582852c6512149395e3088513062e395a944d07b09414a1e0288d969a47184c6915271896249c466252858afa15e48064d7984f635e2941c0df086d0ca602a8328a50310841a1838c8f57066c3d54ea9829a051c754527f9c9e353c10c8e4aa4fb0b7c7e64f7981ae01c2791cf231ef237e2457c025115d49ee07780eb08c549e62e78d088de71e2c37982e2a4ef41f422f4f0d828605046de4ea78a2232922c0c7610b01361e02f805d1b0e3c7c786821f029a3c541678ea6a4eb123463a52738b5a077c114826ea4e31e4c39f90e6a4df0bf4178526d8b8649ae1b88ec8a4d30f7c2e28c82a037147480d4ef388363bca933c14124cd31662908c58a3f714748f651df8b6e47ea2d6c5b70b593b4628f91de99bb16dc76840d18b923372021c0d1008548fe28a923e83cf172c0f3511981ea32ea090c057024123ae02c88eaa21f015c88740ab831e02aa207c05722311036207865f0819499e0c6922aa4cb0ec401f806e98eb051c77983a521021ddc008800318e94536309914c8563184c39242ab85620aac06452638a161b0a930c04f211a046a92fc61d097218f292ec04f06fd44a616182d29dd70a4467f4e1ba252178a6fbceeb1bee050c790441380fe02142094e0d9c36380c7068e22a4b704cc88652599cd2486a92bc5dd0bd149562ff8601020d494e2a8836b0ad548ee91d8b7d0a1e2e2290ad2150ae544f6284913c9b1705340a08d8aa4a31614307524f8886119a4a3c31d128d493631a858aa4970fb403341e78aa6079c2b65249833e4302923c3df00cd49162a9922ea36b18dc8da4fdf9f62388c1088fdea48741942f342ad84e609d41568242a4830afc4814255845a095291fc5290dbd48ee284850b16f10f0603583c09fcb194430c90a70f261cfc7f2831d14ba070c5304fe594de070c5394fa386d6112c23f4f9d8b8216ec5a14e8d8b8216ec5c147dd8c661f726cbc0851b2d3a26328923a9ce739cc7f28e8d049e3e8a739ce73048e09447444e739ce6092c7ce523d86420c74524523b9cd23b9291cc0ad01720ae291bc0af017e0ae2772c44f1dc948b6063922ca46b069409c50eb818643aa919d065187148c6028856aa45f170c2b6522d816a0ae2758c1cf0481365e1a280349aff365c7698d7f028e3ac2915c0eb02553c4615982749b2f36e46cb814d1e2136e60a081431b7131662118c58a373488c90d91b8a4530b3c33c51eb816247aa913c1a9020d48963088e56a4470afc77252218b8607b42b94e0d873a38328f2d1ad0a0530768f28c1d1819487e31a8e690c1d485e2e181ed2221482e90592169f430c7455d49e78b82096a079c9e701e5083e1078dc51f423e42877cb91063a2d3a821c1010c1d40ee81d90ef208548761d183bd1be5486e31b87dca4330b0416180349cd30b1490c4deb80be39a224dc49b092e183a107c20f1bd54866163803493cf0c8419289e68ffb00943fe4ff9852e081a7b0cff906163d825d4cb69063a2ea2684c6191a11485e595832515b148561bf85510ad92b5e73882d7058200d254bcad70ba22b52107c21b041e374249eca9712793fee6fd8ffb042a3f42909c63708a60b1c30752118a421eda907c2d905ae0afc1824c89863a32226f5cfc11f4237aa904c04f24120dfa906cb1f064a2b32905c321063a2b1a904c2bf0f2d481e5a385231691481607c80fb0c1d189630c8624980b30147e082191bd5480645087f70b32225a8ffc0ff094d39a602e82f0980b085c1108dd0979b18442588e688f6f))) (q (q (ReplayFast.packedGroup 6 0x1fc03a81bd1e963d247298f0508460eac066848d050619dc94041bd846206f2138c08301023eec0de8f4e84630c04626422f8432088410f8f8e84571084115415b845a21fa08fc87f1032245c044821f0442086401b80b90032020c015811f040a1f9c0ad8867107208b493982fd08da3f8a0adcd1f02b5057e22284ec82b702e4056808301020ae441c822d1f363f8c7a882cf1d05047e044827102b6057c08f807f010602047a28e771f1a05e41678ed682bf021403f80811f2a39f47a5817907ad056e03f80811cf63d247c98179059e3b7208fc08900fe02041d5811f0616394a08fc343084208c4116822f00aa02dc03a80290102033401c815b02be1394047868d225a450c33892810926047c24181391e09057e04083f51e99056e0ad815f21e509c602a808500fe01d404180811f9239e47a38fc71f6a033401c815b02be10841a1822f046243ca044c0bb0172020c015808904e211bc10391c7122e244c43f8d1f107208b42ef86448dc721ac11688fc8d2b08b443583d510c1191632285790aee3eda322cff50af63efa2d2c1791cc111be04482710c8a0a6405c80ad0106170c1d391a7069e077c2d282b906020bf415f8917107221fc16985bb045a095408483d90dc6198447c87410a0e11bc21f846711c9191668f8083238e245c40c887f107208b46ef829f114a0bf46f044e39a3e0ae2138c27109c6169668f808889c702e40568c4d05710f6e72c8ebc873b19141ce8d55048e356a1cec24b049e370a138c08904e20e7442b88a5063621fa1cec089017602e41ce85df0b8617921cec0b90b86153c316858b1e164442138c07f010600542e58270846f18046db412b810a02042ff85150a0502260958089046e471c4894237825608dc2ca91c7103108de486886f06020c7444a412b811204ac27141bd8616216c190883a825704ac428832510f504ae68a80b90056083405d80830bbe04ac0de857b109e0c9443a41bd9b9a169c6ee412b817200ac10680851b26375476382df109d048622384c7094d022e23a8382811315d4271808500fe01d404180810fce1ffc68a808b190202246a78d891b32364c14184270686365402d80d30b49022e0788d2f024204ac04180851bce01fc6ac802d003247bc1c1808b1bc504ae0788d2f010a01fc016801901020c2c6a88da723de0e0c6d1808b881a3874045412181e234bc016801923de0e0c70e885e81e302ec05b8cab0a65022631687ff07a234542ba807f010602040448d671b5637a4185828301e21c6489a890f1b9205e41678d8081e3021470b8343084200b400c838f072e0e740908e04811318b42ba8085005a00640418081084e12340448da71bce0c2c14180f1072a0e4c1a083971bfe0486849838281e302040428da70106379c03f8d630e3244d448786951b8d02262ba807f01021df438c90ff01e202246a8830b01da3b7a078c77d0e3a420424680830102367c076902b064a03c2044c5750efa44b4213819900b601d40408283011244c40698da881170fdc4544089832603b41a18421091a139c63e877d046e1c6438e90ff037a420476f83db025608bc1188089011604823ffc62d218d1f9e48688190b42204446040f1810602046cf8d891bd21df40788ede8c8b35646e082511bbd138e32284e3122e0214704890d1a96204446888b911820d4c6fe44e38c5a192417f80b9005608146e980811b4a020c6f280b7005204dc6c8830b09c5191632288ed0fce16542c988110ffd1f9e3f380b9005620341038dd303ee0bfc42548ed921a165440c48b9805a0064468838507aa34bc4804811805a00646a582a387960a8c1e447e78c9202ec05c802b0c62177c1068e130af2374a322c9130c8a241440885a1079622e2322c811120a02dc01485a111720fbc09c88ed0fce37cc6c881270c8a431c427439b8a3e0ddc1cd80d0a5b716e42898724990f00c422a8c871d5213f28b7d16f19b92d26286851116914b6613980e3012d4b5e29e92d58cbe178a75dc5290a790ffe2de83ff1d761592183c30709d94b4e86f855ea0d3106c8349280a5a3036493252cf87ea1e9a8e2c5b723894b361928b30a59737bc2f152c9897e269a963c5dd0bc94b1631a82faa587082c36a85e4a3ff47fc61d52c183c2444a27bc34b09ee057212ac31104a91ece00e87b2a57f011c04e52bd8066081295dc7032192496616082d09f87172c2b64f998a3e0ddc23c4eeba4b200d26f7c4311dd51b1e3638def1b951b1e363821504223e92363cf9904363f0a151c38509a60e020f1c05500ae016c6c841bf81ae09e40df803d048e086c15186c703c54ae68b2821b0dd943d632890f4a56f145486052b59efe0d1403352b39a42146c26392b1809e11e284dd0e70882426a6a0c4451a814abe2e48572a55b03dc07d84fe9cbb111c72e52ab82f605cc7294b27984a26ec2598c1495ab2c9c1928ad4a06303340384fdb852a090a7eac51f09013b4e1a9845e9d9f185428887249d8f3b1c7ea85771fb53b1e2bd857920613af675e8e389d733ae47174ec39c7e3b0c0ba8ed29d7b3b3c0ba8ebc9d733ae40ba8ec69e7f05ec0bc8f3e82e305c40645165807a4592954c22100e54a9e01e806ea1c343840a981471e414a960168380a54703b409552a183ba08f294fc42d09f6417a94dc51b0a813be677f83a51df1) (ReplayFast.packedGroup 6 0x87c7168f0b1a1a0b6c2ba8e390756235c72081a71c521e243549081233e1a0c03780070ed638f2076c23b01da39146a680d503120314061805518d20aa416d90c91c5a00f41058205246a01b42ba85851c62450c85b8e39112a31fc2138e3b09ee3902154cd4d01aa38e41d588d700e6390433e81a7220e1e24714423b9a9a03540c480c31c6609f4197822104760b6c154911a84773534197827d01aa3c2c71692b9048a091c11d8e3081db353406a80ed1c52069c40c47878f0e237691a807b1c61235e06a848d084e31d471e40ed851606246a680791c7215dc21483ab0ce603b410f81cd1c5903b607680790312030c1b048cf85b60812464c0d9065122e613c88b91c65231691a8e308e0b217c10f8e2d1c6a0ba4864469181ca1a422ecc5751c7a0a4c718807b051e38cc14b8e4500ae09dc06380c301be107c34d919b0e0a43fc2ec85a70cce38ec720853309ba13ec7148c9106160592007c19900ae0b7c4619131227e451c00782009187002400590d6918303fc82148b5916a38f245cce3d116a38e40728e2b1a9a051c71e80cb074a30f495348b5883638e2456c147026e389a432c483091a219244fc89f072522a62f5865f0a89227e1d28e3c9133063c13e85d4912b01ec1419130911f38d41748e2e90f71e5c48848759c6a21be1748e2690d706a409c48678af6390a432c13f1c4d075e0e681d705ad217e06c807090b7037c21d4857874a3532428c2e91c69213e21684f6909701ec7334847842e390a422c57d085244b48a3838f0026014a41dc1a31c811f5620f8e3c8af315e43ea80010016211241acd111c6120be41782211a9920be2bb83a301be106c41789d5071d20be06f83a3083620bc418c737087520be00380df0746450c0388d4c9047106c71e418b831638ac212881f81fa0654714418b831631ac71448198cce3902193c3270955204e16890af1023013408d480d8442086c7d8480b90162b4c1928b2490170c8418e8ac089d72b5419084ea900b48f4525832514ad20067bb8db502963c3a3ffc14b02a2054c75247f599aa3bc23f7c7ef1df60fdc71e47ef87f60fcc71d47b98f7230ba3edc0cd1a311f56144821916991f2e06c8c408d931b2420787c380220e323bec77d1f523f441088dfa8efb1df410c82131b891df67c8821f1ba11d366028ffa89eb069c27a90ec8d8f251c4a446959dda36cc6de427184e23d9410c8dac84e3087c1098dae845f3ba41178d83042a3b8a117c271042e35c210ec6c7043a08bc34a86c7043a08bc6e1471b86423e8210ec6c7043a087c1098dce8d2b085c6df464582fe34ca275c31d158513a61d283991c0d139e288851317c11396223915e89c718745e6446f888212c423144138b92104a1eec4430222118a010c4e507ba11bc3ea802109ce191427184e90f7e167c3f08d1f0fd208b43e144e989c6008427287db1a5e184403f808103621a5427488051aa6167c2d185990442235c45688dd0662347c81384ea89d31394237808109d11a562378081022213a61858eb489c70084272846f09d234bc05c80ad10ca1f2c08881b10fea35bc2cf822110de138c765464589ca0f742378d2489cf13a42738d2489d34a3c62644e790b6139c68f889f045a208a273c85b09ce1fbc116889e87bb1f546a583dd0efa13a4273c02110ce139a274c7db00421844274871b0eea1fbc322874d11ee21bc34a89088e9b00842cf880b10261d343fa47ef804220c42cf87ee8efb352c1ee864509ca008404280810ffe167c40588130fea1df43df47ff810a020447b886f0fc224243bec16303620f5479d4695845a1b8a1eec3dd0b86352c68f877d0d291fee2e1875c8efb0214040877d104e20d440f83d502c632f43ae477d810a01fc3be87fb011a1ffc43d83d518f61d723ffc08102c608b4562875c8ff7218411688ce8efb020c04086e310c2058c659875c8dc7021403f8083010202347438e5507aa058c43d469580fe020c462882f011a1b8c639875c87bb139401480190236347c1ee882f0dc634921eecd4b003200a408d84e500fe020469283dd0efa1a5447088cf10f620d4088808d02c638a234ac69507aa209a3edc31706320c4c693885a8dd71bac76147d58faa34bc28885131a96230a3eacd4b1a6d1df63ed87d507aa1fa21eec08500fe02041ee877d18a63cea3f3c4d30a891df6042807f01020f7475f475986e21cb466344138a3e0ddc209471986e2397233bc86b10c20f5443d4645804223242cf880089db134c63844eb8e0e1c94274cd451a86209a272c0b7015a13940dc44e7912a167c3fd44e5989a49cc0158867003207cc626928f09ca02142e180670cc1139601480191fb111be6978d3487af0f542dc875909d50c062e285e284e308641108ed884630c0c1e841bd8c263cda0b8c5c31c35047e300860b0b0d02261d584e880430224010811e8257336c75b40f19cbe3ccc0bc8ec48043471c01087f5004208c43f9831b0ff500861188021010a00ac040817101e204ac0de90490dca14d428141bd909e0c8444c412b8aea16542cd80f1025602ec05c85df222e455c45a4171810a02040b885150a0105c61188021016e02ec05680b902e208641388085010602040de8f451f72139c435888f0636211a0dec231004202dc05d80ad017205c410c82711a2a02046408055010a)) (q (ReplayFast.packedGroup 6 0x123402b88d7227e22547188293047104161008e2f05b6014c713819b0a4205647148105005e08241028e210bb108060298e2705be38e41008e450afa014c713819b091a235c0748947118644fa100c2011c66014c713819b1c72123446b80e90522251c4388239805e01ec48842019a9a04b40298e27033638e424688d7042a062e433871f0a4a0e520acc18b1c66056471780531c4e0b7c100418b831639140ac8e2f00a6389c0c980791c72235c0748023005203b41488947047203240728d4d1c5638f40a3841b05be443a11cc18b1c8a014c713819300f238e402b88d7082e10bc218869b1c76390471e919f0686123442b838c84030804096802f116a169c4884201825a062c72281591c5e014c7138e39052a38c416f88230b4d062e4a380531c4e056471782df1c7210a40298e270326235c03c80570d36467c8b690dd02b238bc2be80e9221e0b741008013071e01ac6a64159805e08e40ac812d08c238ca0acc159047219cc01786cb05260a3c7188e330316169a365c239122519ce71c8053004600a401780ed082e10a42138e451c820a5c10680c9058e041c22b845323d5169e71c80531c4e01e40c980e911ae44fc2438e3f091a390402b830b015608fe29c8e2a847338e4411805302b2169c14b89470b06389c0c980791c72015c46b80e90062006c0118029005e03b4634823f210208e43d5902b1c82120c218853308ae487c10245a7a4aa047c2c38609020d10ae0a38e2a85c30b84721413d827a38da210c2150f0a00140fc4239805e233a0e0d13f03170b6c10441659a9a04f61958e4280a738e433980531c8a0a5c717813d052a38c40e088d7052238cc423886703f504f633980531c8a0a5c717805901fa38a414a8e3106160a44719812d103e031c03c88d701d200c4365914721fe108489840538ce604f4719828d051e38c471781650d96014c2ba86b11c29014e0b286cb0ce604f4719828f1c5e016407e8e29051a38c418581c1103e01e446b87d5233638e42be80531a9a01944b4416581fa38a4339813d1c660a34718830b051e38bc0e0881f018e235c0748031226a43fc11c81650b4e2d3209ece39027a38bc0968d4d085638d407e8e2901fe040446b802f05d2062c104442b8442390a09ec847025a1ea4720842b103e016407e8e2900f2235c898912d22da43740768e390afa014c16e801305b60e54241813c8f531f540968d4d103e016407e8e2900f2235c89880ed1c7215f442282dd07520b6c3d48e3e903338bc358cad51c8519ce07e8e2901d200bc40c89d50d6219cc218842f15863902339c9d50d62251c07e8e290ce638bc0178ac50aea38e47218ad51222065446b80e900620c2c425842182ca10845a6c4dd02ba38ea56ac2191a992b162ef8818958738ec76f830b122127564a380fd1c5206543398e2f00b201e446b88b5047d206640c89478d4238f2488c2431c61206672280fd1c5206543398e2f00b201e446b80e9006200bc1218e3103820c2c48882390b4e38ec3ea823f0d62059426e907b1031244603c88d7226a1f548cd467390a224420c5cc6912123914214857500f2390c1d5818b0ce5244e0178206922300bc102412f825e420c940490f98fa389a46bc277005e090c46b49098b064942482c70110b523f620e87ca91ef03b409c48ed8322466246bc2831c6120d60cc914300ae1a8444a8e310cfa43ec00480110baa0a1c7178d4d11ae34423b5c19900ae1a840a388e111da19f48a190fb220e04a40088e3908361dac44a8575106923b6350819f00dd23860cc8007000600f40948e2d0d5234348cf88d78aea1dac71c4785842a3de22bcc0d502a601ba207c07b048e434211dc40f071903b66a680ed1c7a067e1de8e4281db38f435080ed1c5e067c20e8e411a9a1c5c11d419f9a9a067c7158e3d0d4203b4717857900f200040048e29034a389c0a38d7718cd15e671e86a10af203b471781890f0920ee343873b0f051e2639d8434833f38f4350857901da38bc0c4819f1a9a38a403c8785850e2d3438bc2191c851a8606c8d4c8af335342ba80ed1c5e062406280c31c8615e42ef8e448d070e645b3466798ea3532140c2810ccd15e610c82890af108ee0768e2f031206a40d18e271b1e38aa0ebc65f0bd504b606b8d4c81db03b442881d681db389c06180ed040a04b416d8e391a9a051c7158e35033e068c7148c911c821a0c3d540ed9a9a08ec71580ed107508ee11d8e2681db0734716803d03aa38c403d80ed03120a0c7218e3d077a036420e83288d071a843549135233e1a0c0dd81cd03aa38b47188785048a091c6838e328d07081c2ba8e391c86109c1d582a8847735340a3823a8ccf38cc8c88e3081db35340768e27018638d427b82e91e1503b6061866705b63534076814700d638ac27b819f03460f846488e410aea38e43d5848d084e1aa48cf83928ccf030c10281cd09ee3532076ce431a9a06240618c690d06087c1108e411c5a38d47198f0b05d20b9416d82eb1c4e03b4715819f1a0e38a4648825d0e2e38c4350830b21fe3b7c0b286671c7613748df8e44825b030c1038e431c72081416d8575031235341d586831c82109c4288e27091a0aa4841812c8d0706a40d18e2701da38aa27bce2d043e390a154c48d0725075e06181d7040908ee72180ed9a9a0354061823b01da) (q (ReplayFast.packedGroup 6 0x3c03d8e3103aa01f471d8003015e4a1c716800900020b6c0038e270332032c6a680531c66039c0948caf027a19f48838e390f5614e4720413d9a9a086c038c0030196067c03841298252438c8b2412f820a002400082db000e389c0cc8003019635340978e3301ca38f471583b1028e343c037412f820a01ec7188003019635340b286850dde390c11082a5048a3cf2082c0071c4e066400180cb1a9a01542ea867d1c7a014c082813d1c6504160038e270332353400180cb015e02b40078c6900a638cc71a82e505d60284716803d0436067c19440a1839a21ea029c0031a9a03940e34005800e389c0cc80030196353400280138e2e1632002c2db000e389c0cc8003019635340a38e2b192e039471982151c720e9400280010016311c3c24007800e066c71740079c72001c87d8e3d03fe120c6a683a50836219c1c940078006001c0ff8d4d18d2004c71780a10c66014c71f8497216e1c0c009888e80a707fc0018d4d000e004c71780a10c6619f40728e2b1c7a032c05780ad001e31a41dd815300a649947168e3721920734177887a802719f46a687170006001c0728e2b1c7a07fc24180cb1a9a004c71f84991c72390420d8191050e062a009c3bb02a601ca003ce391c66066c717827b1a9a08540ff8483000e19f487d9101020a219c0fd801307210416003867d1c66066c717827b03fe120c6a683a91c7e219c24c812f1c81001e00780ed026e3534719819b1c5e08540ff84830006032c05780ad001e31a416d8637000e390424e84991c7e0ea402980711c5a00fc08281d310f638da003c27b1a9a08540018427031606447158c9710ae0704210800718a21b4a0c5c0030196062a0cdc00f01da214409b412f884e43ec00180cb1a9a01541c98395074a003464b81ab0ba9000e0018e38825b00fc1d8885e820b003c076813705ce38d2001ce3d020a000c717827b1a9a085409683a50836219c332400580aa175489883290f5a19f48a3800500e6049c0fc400380060a5c87b8104800738f402f81051a9a03b4721802104420ef406482391c7220bc722819b086210bc1068e411c760b6c0ce8875091a04bc9408003233e1a1c0e042399c8638e42ba84171a9a0ef4082882f1c8a10bc71d8cc1225a1cdc42d41059c6604147214201851a43320e3c0571c5507061d2885e82b322b471541059a9a003c0768021020a15d411c81c11c5e056468689471c5a00f471c857707563914038842f086219f471d8e4121f64a0471a848d10de21920e0c1050af638e2082c1051a9a017c71782191c72251c1438823047d04160108d4d001e03b463481c10432087c7178e2d1c6a071c86481cd05d6105c172894710f638dc71c8c79020a19b471541c184020a242c482890402008407681c71c72047c71e8d4d075600840078c690d420a3c71690c9039a18d443d8e37038200fc8cf868710bd0a260108d4d051238bc0ac8d0d1c5a251c71c828f9a9a0eac01e8417001e03b463f80711c7619f421690fb1c820e4c154887510c90a261008e451a9a0a244a38e39085208fe1d58664840300846a680ed052238f406486a1082e10bc2188e391c763904660807d225a080411c8c7f007a38b46868d011c5d08e66a68219043e38bc6868e2c840303b40108e3d1a9a10bc71d8e391982467c343912d00fa10c47208417077a1a846808e2f0b0a0804382806f1c4e38d4336842a840335340078c69000600fc01e8e371c5a43240e6887b05b60bbc48741ff801e23da0e0c41b07321e920d5c1911c55066e72284311c82016c3508417039a07547168e3104f20674207415981da02840e34105828e21d2050c6d501ca38ac71e80579c6a0b6c174876b1c4d014e01e80cb0af201c4715821b01ca38ca007ce39104638f400780531c55003e71c80a11c5e215c0148023001e39140828e411bde38cc02b8d4d10ce35e202bc00f1c8a028471781051c82008c01480531c5637bc6a682151c65014e4a380571c72014c3338e26801f015c0298e27014238bc4a388d71c7215f40074057928e38e40298e27090e38fc0828e4100ae063411f40579c72014c7138483014238bc16f80570472219c46b80a11c5e1ac416e4057820a39040ac8e2901da031c02b807d1c76047627d853280af047471980a11c5e014c713805711ae44c48a3819b1c8a0a5471888470355066e71c88d70afa211c0ff411d814238bc71c80531c4e015c46b8291051a3914718857d00f6436c6b040a1820a390471c80531c4e0284715811d090e14e471f411d9a9a07042ba80531c4e015c0cd828f1c6604b446b82931c6201ec0cc9131225a227c71c40a18336041472082931c620a5c722807b11ae0a3c719812d00a6389c02b81990d3602841009131222a031c07480ed023a1ddc6a641c1820a39040cd82931c620a5c722807b11ae0a3c719812d00a6389c02b81990d36028410080c701d200bc076811d038108060ac8e291c72137427d86a71c75066e0cd8e3d1c72014c71380e9005e35341d289130aea0e4c38e9081040a0b6c7a1419b820a390471c80531c4e121c71f819b1a9a051c11f419b9a9a014c7138e3d128e235c074802f033606641b0419b9c720e940828e4102b238a4018807d000238ec037842d09f60f9c34383f10f1104164a38e3901d2014c71381050f5644541008e2f0336) (ReplayFast.packedGroup 6 0x490261bc5eb0cbe15025fac4310a652f8620f843a979b145475d4bbb8a8a068c29e4b4d8b7a41fa56ac199032a063c7814ac58c2245d2561c42f07d11e3e03c878e954f40649428fd0952314448654a8b8632297251fca3f151625642588950951712cc25f8b0a947f253c57b84b916011a760d0833921d5104603d827922610eb628e85eb0822038c1d641ef8b9607bc0f38d7a8817143c1ab9091041905ae0b5869d09ea11ea1d6c411075a102a518ca3117ee17045584a318b7e16f454a4a2d9f32182406849f58c2647124eac019254905260a48d6a84db01fc13641ef83de15aa4d0c133020d26664cc859f0b462dca4ccd173140507be65f81ef0ae5260e1e588809303111c3ab474b82221d2a487c4c7121e34824a3ced51e1a3c4a489cb8d0ba22e3a488c9f10b6e27d236fc49918de1b7a487d23f0a5240d247bc69d18c2150a3bbc4fd0a0518862de877687bb14241ee457f8c4215fa154c427055113a61d184e887cb0f9464342558b760952470c50b1a81035e06b92a891bb145454548d7883e4a0a10ac2151a051a0e20d8682919f173485241f98c6607e2462c51f23b1230e2e28c4e8927033424948b985662a4245ac039206122b63199296913f171c78848958a2e32e2447c077253921d622392b288bb16dc22e45f98c2a17e2438c5c7055921be2db8e6a90cf16f45fa43fd8b7a0ff2055c0db01552196311909490af143c8e74851828a36e2425c6511dc9211e35889a0858b0b148bc48458b3a28fa41ac04d2151064e0c992a2905f012c1a284030701208e27d907a852b0a5465147e58b86176c3f2481fa006402a40cc51b09aa14f237eca2d0b3e3042247c4cb091e1bf2400c12702a91f5e1038d0d0aa615b23eac2b70e511eb61aa909a8f57044489047a98c5a408c8479111052e3c2a3d2c5c521e91e1e30a8cca8f0b14340b191b08eef143c65a419b8c2a066a3b5c633088e1282398c6111ef91c7e30985930a9216f483e8ed28e3b14440888f2908dd1c5e18c86c28e0b14742a046ef86fa0e0c02590748dab16dc2df8a788aff15342bf46d386320234289905504b51b2e0f6920e8d8f0dbc38a46b18d6212d44cc46b18d6212e425f8bba8d63260425889828d4f4b2c2f5408b809e022a251c449098e14a491f8c6f09451a8625380f518751a167b78f1d028e3742339c2ff188919be18182d10c021922336c30305a21804325466789aa193a332c4cb07d5123e2238ce308f2013c1c0803106920d1425084a7035204dc24780671e0d17be15f91b88bb3106c21b45a7883631d22c6c60b058e0b146bd87148b0b16dc901457d86de4aba2bbc319062629a20d5c42d035515be30a8c9a89fb05a40b781a709f9118670083f51bfd10ae2158461143d149600e802f023513de0598c3688c3342c21583511425117e0278b5088571f5c685442181c2026a207c4150a32057420643e785060a1c7b5422b80fa08aa1ddc3570bdd0e56297854287230afc92091dc8713171c87a4379997e4a621b0c313199e19ba1a1c1ed15ad0bae73683f71f010b9e07b924885c3038416ec047012d0a9651886488527115c22a9060851f48647bf860e851b322456742898b8216f45534281805e006c0f9427b862634c2123c51f214508fe2e29050847316dc69142219f2e08646e4421b8b8e329a106c35708bd07fe1bc838883fb153c2b741fb99a249ca0aac64302aa1aac3cd41f98aaa161a0eac2e504064ad490d887a839f3fbc1858f5a838f0afc93982fd251e0cdc179804d08d906ae1a2815c833f0c4c591419b8a220444665400b80163a3c73a82471d15062e6fb818b1d5605446c6418b829605146ba41658186081a0acc2b3066d028602f80a0827b4384400412f888e3e62094c3190b821cc2082c3190b82023428990d881db0db47ea40a98c121c52038c5cb0ae101b618a914c80c707ac08c82d680af10740ce85d480a703dc86040138d8e0c84007c32512b5002e0058fe7049e3e92005c25104963e7a004c0dd1885001e0258d96800b035493a400380160b6c0298e2f000e389c00280030012432471688b91189002600980088017001400780031c7a014c717800b000e389c6a680131c56051c00280a9014a032c470806d0cfa20d48824053800e389c6a680131c56051c00180cb00a638b40fe86870e76001471e80a905c1014e002827b0501002e40c80131c5600146a6827d1c6638f402b800a8027001400180e5001f09f47194005916a0012004c0e7000500160038e270006032c6a68199001238cc0728e2b028e00140098e2e800b001c7138d4d0006002471980e51c5600148648e2d0f0e002e6a690c909ed00260028d4d0012086c10a81051c5a073471740098006032c6a68055000e389c0cc80092262451c2ea867d001638bc16f858d084238f40318070801700146a6800b007a38b40e6800301660812005c005000e389c0cc8d4d00aa000c06580090baa19f4059800f01da433c4568e2b192e3c2c09e8e2c801300140038e27000602cc057800f00f601f4000800b1c6238ec0048e2d039e4a1c71b810500a619f488081291e1638ba094c2df03f1041600180b31a9a08541028e2e80a7000c0658d4d001e03b4096806d192e0562004c005000e389c6a6821b001238bc16f87f080132374002c0051c5e04140978e371c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b9a656c449195932be2cf89d8994f14742a2476d8b6e1db264dcb2f097e2572649cadd097e252a38dc71b15921c6c58dc325163513c611684f09917077412046f983c244ba278c3d5088a058c37c84f097a316645e84c8189722cc263ec54b16e931ee22388c098e314342898bb095c314345704c4f8a1a2cca623c31706262c6a5eac0b5018a06e21fbc3f717aa0fd41f98e9097ab40141fd8e928047008c6b283f307f6358a1fbce95201e0fdc803498797aa261c25c8bc6975f12e45d74bc5979e261425c8bc49887149416b4c41836e032204dc0e30135005e00b8c7c95af005c62746c9802e1b2250ac01718f523ce00b8c4291cf005c62048e3802e311a41ac017106907be00b81ee8d4f005c3534343802e0d0a2c6c0170b190a4e00b829286f3005c1bc41d5802e07522f0c0170bc1230600b91e0851f005c1474391802e0e42003c017000d21ee00b887a917f005c94348bb802e487a459c017197d0aae00b82aa9163005c6f748af802e365a455c0171d1117be00b85ee914f005c90c489b802e2b5a442c0171cd1218e00b8d7a90bb005c67f4853802e322a157c017055d210e00b9078907b005c83040c9802e032201ac0170069209600b9044902b005c8244807862e06c419840a38146285a401c61d0962324a400c317063229aa3fec2bd21bd1fae2de85b7176d1f8e0ef91128fb333642f98d308fa3171485247c58b3e27a23dec6211ee1066e25f819a8c2f025400f907a89a316fc2db8a8484ab095488944618c3e2b1212ac2550ee10d9e2cf8591142904ae1ea812a833718846d840bf978647a45ea405f8b8a41ba02ec3672175009e07a8138804b230409c402388c2357a00bc0bf004e0c0c01380170046044c4574023804e42f400b80270f7a136401384d107a2017c4218fcc802f005c01384d50c2d005e01280270046005c26c864b0c0239ba012c7bd0046005c01287d11156110402e87d911561f447eb853b0cc216d442e83130335017602e8023002e046c0c547bd817e009c18184ad0c2f193c013435b86820d6a22cc4b91001048e2208786818307b42e5881c804f009c060812307960f2426984cd069e200c3de880720961e4c39f88848547172482842378b7a498a091c027102903063fe8027804e22fc01380c1004a048c41e82371eda12fc82387930e7e3db40128fd7047e229c287811107ba11a44588ce10a2a33d211bcfd70a3619843958025004e048c41e8825004a170c45991db1175048e05f805f00ba49ba060c027232d02be44d82d6804f009c10d80be804f02fc02f80270046005c471865f0a0e145428d851d0796046c25684cd0a7614d422c82a307920d3c0608567251e02bc30b82d3024608dc3f18d170f89185e7eb82c90c1e185c85387930e7e214c8d087ea90a7070c87388e68fd709ec43140af90a61fac4798127015d030606091a71c350a8e471851d0545238e7eb823f19ea0a8a0a2c14505ad0a8e01380170545224608d928e8f93110c0cd46958c3202f62898ac4815f238c05e80af00ba008c00b854102364adc28e8111012e34f216fc4410bf108be181864e842f165479c41458c1a31c20a0c51719f102fe05e80af037202bc05f8891028a0ae402f82df043a0b3c11787c900ba1a546b981411902085c6c34c97a12613542ff8c709923339c6754c8784e23da43e6cdbd04223dca0a2cc531fae08fc2e3875d0f9a224405e917d0f9201740138023002e046c69c81451afe321c3e481111ed91f363e681b10f91321e26c83c90d960e12640c05d028205346cd4aa789b20f2a3e4c7cd063a1f22450c41b071922463fe8891099a22843fe889109b21ef440388150e3a200a450c89109a61ff244dc60d08fd225e2908d08828b01743ff8d85028a35ba448c3cb0ff90ed625883b5110b144444248818b7a152493b42df85be1f3402f805d05e20c843e247f7a4fa3c823ecc11b02450b7e16f87d92216048a16fc0bd015e06e416f805d09a604f216fc7cd00be017401287d9232e06c43428f0f1bd60b7c41e47d9817a02bc0dc47cd954e077c3fb88a1112e017c440889b0fb218643e6874d246e485c1e58891095a4722553c7cd00be1df43fb48a18aea1f6431d92010f9a22845534bd9895a0f2a553c05f154d22862ba88a09307146c29e48a1818202fc2ef47d991021f6445048898a1a4a32442c4b121cd1f363e68889110213344c147cd8f9a22043ecc4d913051f3618287cd05fe22823e6c7d90f261cfc44080bd015e06e43e6846f110a1f9e28d87e68fb30bfc3e6904b1141166e3ec859b185e16845ec459b8b3616545ea47d99432290c2c98a4489d313a470f87d9206d047e30586010c0e18342c5903d023d232e596859d168113a646584e91c21292618c8a4898ff17f42ff84d7199911be288811108dd31f69028471106931ce2a981cd0ad91dee1fa8248800b316470c903f205e3e1c0028f2e825733743bd91de81e303c409546c981023eba078c0f102f605cc72844598a2a146c22c42558dce095221ccc73087108ee364800d047531ee040904f1886014a214c42907250bae1758f8698f3184c30a8c1298eb10641fa843518e745840474c6980f601dc03e8e8698cf044442b4c538b8e17aa628c4d30a361202627d04508fd311e8da8eea988719443078c4188ae115401a434b8696) (ReplayFast.packedGroup 6 0x1cfc392846923412f1e1038ff922f51f4e6628d470f261f4c8d04bbd85fa4a3c07a82f496ab170c38a8b550ad92ece16791a4974349cc947811710791b1631b84470d892d8601085730ada0dec459472d86ee1cb47cc4b338c6e0bf415f881302660bd2509c5530929281609c82f4935333049648c00933f26a460184b9133d26a625f84b1135127ce18085c520d60eb24c5d09724250246048898b13e6280c2cc8ba1063a2d82501c9f1063a280a4f9c5910b3e27cc18e8a04941f0c5c189831914ad2836019801f03e527fe2898bde936712fc60785991451266649585991365262e17e8159122112ae22384aa93031abc216883e92230bf4939928f11960ce47938637108b44641784367908a0d9c4228bd1142507e60fc89e88fd7050476086ae8123024410d87ea91970afc17e92731e4e0bca44bc2bf230120fe2248517101f1ddc07b85028fd7008437ed27303f60a0479385e124991a4601082af258e032230bc5c50c2e0eb22c3c0210a864b5c67581b50bb6334209ac0210a2a14f45dd85450a5606dc06482af24ad04862ed8586812304d404886910fd60afc0108119022e178431a850102421bf426483c48fd71a4415f8135012218d43f585010242111c26486c482431f9c0b680c70bb604823f5c1350122182427646fd8c6a0afc0108119022e1784280836d08e2460c377c0670c1d1b16307865d08f51a4609a8a4f0121140632884490c1d128618b92da88af00740f582d702d7011c4384135812205ac09a83cb095a148493c434d895a342209ac16b0b9e024405083cb095a128404880a102d60afc1e5834d095a176c2ee853b08aa1cac84e813488ab4ad41e441358bb6173c6298cf122962abc48484550fd604d491d8d090a46067c6a3445588aa115c1f48c610a010d3604880a102d60f2c25685db0bba173c31a834d094330dc2a082990a0e14546848cc50f261e7439f870f094204d42918977107e2e22250c31d240e0c5c6408331122206c42cf8966869b0afc01082fb0d22446465d8c5322a505ae04880a1217e17a42f1865f0b8e18d418090eb245a45f42a08533205a0afc31a860f07920d3411a8168826b27fc2cf8b92814313341e540918122128409a80a10a42173c2ed851b1a1212b4670816b195a2eec2994589896a130449344a1826a26644c184ad198a1e7438784a119e21c1414c81ad062e0cc2250c999012204d405085db130612b466287930ed20c743ca851b057e12847f292c50b12194492345898a362424226844924921502250c9990c221abc1ef88cb00ce1cac2508315188e168c4e045838972130459840a1a17e18d42c48203060204d428d82bf0c7600842c386090aaa125423f920f1ada028224ac119199904d6048863b09b6024409a899919c20df418e8e0d09291286557926314c227bc59991e716b112564f4859f166904d667181350b3e11465e384b1177904d650784b11419048605a914e812304d42e780910242342429084c7094107e62ce89f0826b02440fc8875098e260418083808123336c2ed8897057e02442988499092a04d4484914b0d8a019a09ac2bf2589024615f889719b618d40488583109604d4255860508a246fc37e85c50dde230a37ec021057e02441018cdb0b0618d444b813509561814471843f109617742e78121176617ac40786fd056a2abc4c546fd857219840f5850705ae042416e91390c761cfc3bc846321161bf482e85ad181104d615f849705d219e44844091857e18d417d8cdb0bba176c0908021026604d4064924d0c06155c2f0823f1332090c04887eb955e1faa048c5c7012207ac139489799b6173c090889719f1336e09083010bc62ece2da898b93321fae662863b0c221e4c640908b0dfa22dc96d44e58c1212aa250c4470c6a1282090c4ad0c6a338468185db0fd6260466d8555115a048417792b509c91fae6718d030bba176c2e784ad19c22664308898b0fd62ecc290852921fa1ed43d88cff0a0e0c5c3924cff99c200842a2885d22961a9c395880119fd2ece2568cf91a051fae3f585b91765340e2568d030a62178c2f4865f22fa151266dc87519b5340e25692d69a034ac423d4cff8b6a31c43904cf98bba176c0108ceb019204d42544ceb91b2075e0eb853c99c7168c2ce84bb145133860108a598b8a29648994cdb8702260266ac83508fd33462ee80c8999f176c2c446d38b821b4a666c1170069332e28a8544998312e4258899c997f080c9264cbd91ce0e4264dc51315b5320618b8ece91831144460480d9c463f7c40687032001313e288851317592ce618c8a8295c30e243e2cae9064a2cea1c4cae119360e2430f83250f8929663538ca6921f148465747c58a3612b459a8a590f8a313c4878c8112b91f163088b390f261f148b84b398e4a16dc59c4a598a360c6452c8b390b8e19843e286051d9a33ea1c4c325071132be28d8cae87132cd46628793197a19441c48a59196608fc2898b2c997b33143c887490f261da45998b390b6e152c4ae87c510ca157c5988cb9869e32d62638980995f131c29e4c9b95c232bc1928c9a995f2b841928cc50f261cfc59a8b2f0a2232cc6578a5899670c648a64caf8a22257408883dd08d22ccc1ab88cf16592b86571861115c21e4c657917095c32aec5718ae119664a32570cae10a261f4456d4cb38b6e)) (q (ReplayFast.packedGroup 6 0xa4c0b392270a09105620a8a510b6e294a20ac5bb0b7e2c421e2c325163d0eb636a913717450bbe26983ca812b02540dec091037a03ca0fcc2d103f20b4a0dec59f1015025604a8319062606f20fcc281102106f64e0859f14c5025601080950b6a2abc082d0a519e20c0489582b70bb60412094c2c11885041608280c8812b025430880210e4a1e4c09485eb0bd2197c2ed85dd23c604d62a28bbb188104a630f8091004204d409490c9199e0abc0aec1b5067104d630887250f6a0ccc69884ad0b0e1514290910325a904a6048811f05a104868d78814820b17141d681b524d2185c38240958146041404a80a303f20f142dd831913b2023430887270d72134c09040958b8a33c41808c350a3e0db476882b70bb619ac20a801f012904160de8aaf014607e41e289d906320bbc04886110252219c0ae810482530c6427186110122157409487d907aa12b425f813512a515761a7855d23f22c124ecc09122ce2bc20dec30103f20f142e78319078a16ec2e280910c221c843b181bd075904863f38b610dea1f9c52784ed1a4205b42ff86090241273e54e8a9b0b7630424c4c5110a262baa1a6c511069921d6319908e8cf7144c5bf45af8a26288a219c4d307650f160488a510b3e26fa1d9c36d078906f61e781bc85df02448e58afa83f30244588859f13c506f60de85af02bb08b456040a3876616641778a1702ba2ef44e78a7d03f2170c048867b177e494c3ae90f507da028c21943b385de0ecc50b815d139e29f40fc89d9177a273c59c85130c3e2b9430889cf16722ef428987250f262a0c04685c31312412c25f8bc9177e21d43ae809d0d45285e0ae89cf13e50bbe0ae82ef139f024431d83670b47030410d83048b2f144c51042ef942e0bbc2cb85a302ba146c0fc85c316aa02744e74ab38c3a187c58349cf8cc2273c510808d0d450bbe0ae8a171666285c1774a39811a2cba519c5c10b722aca177c5970b4605743088bbf139e288417783b906a21704094913d19b20f3c51c844118ca28ca50bc15d13e50ee618c89ce8767057450b859917ad0bbe1dc83b305dd2b9630890a7115a1e4a4ecc09113b21664572459d8a262eda0aec15d174216725e9c83f0de929f65e98a7d0b722a125e9c5bb0b822eda5b0c1ad150304240c3459d8b3a2d82268c4d1150216ec5e94bc78b9a30d23d2c36b058212522cec7a5242e1e9410d859d0122202a044c0891c3a3bdc6fe43aba43a37d41d5900a8f4b05743d28ba18122146c577c5c3234e07a433083690bf6423a53cc5130a1a2bba53ac6a11a4128de18c8a74924314345f747a582ba16742d189cd14f2290449585bb0c3e0c642608d310a1a144c51b87a5143d19ee4e289d91242187c33d4b2f8222000a0aec09102ba03cc2d1871a95bb469c0f483a70042153c319811f02424ad4307845310f51c5e18c8317138505760488ba10e2e057456e8325165d1c5e90b81f882bb02440fc85c3234e07a41b48ba1074e0d3c0ae908f0bf619842838bc70e2d13c615e84f0978f49c4966471795ce29342dd87169743057431d88f389b61d921b4d0c9258e08120aec21b03f2153c3198121234e0e9c0288021012207a408f88f302ba4ad4624415d8b860da40ae83ac900712d425d8c008e2f184456e8a4d15be1444401871696c302441c44a79812227842d18ae28cf70c6433d41f981220e242d181f9064a02444ec859d13c1286e07a886a94272f542a14897a40a046a413c4470a9e488a3ebce8d104e16e453c458d86de0f121a6c51314350d0e2a88a1282630bb4098802483df008441e41d587ee282a048c0910042170c0ea85eb068607bc0f382b50406006c0f6809710e10d0e04885c3069a178c2f5912b0686419415c434d8122170c0ea85eb22560d0c15c909d004216343ac90271d9218d48d3854f069e0dd40f488f3014247ac6758541095a197428388f9087e283c3e943438122170c0ea85eb225607ec947927305fa07a45ef80f506861f5c1784343a51e170c0fd927303d22f7c07a8635112d075604885c30042075428d925316aa0d340f3849506850d3604885c30bc6173c89585eb00420754929851b174242742a085450a420d32296c52d0a812d5600d837b16aa2d825deca0b0b322ed25aad253004215ac30486030bfa3352599cc4f0b2e139a456c72525b616ec41343a387b60eac1d18d531af907560ea809103da075404882030b8622462b9856d242a182c0278cf68407170c180820320d61cbe033823e84070c041d385db06d23dfc11f41d581221ca404881d5003e170c1018031112222aa177c6110b46165c4e7872f1441075604887290122075410182ef16aa22b4599908d06fe07ec87581389667024410182ef16aa17f430585c30042469441e8bbd115522b62e18553178e17f430582fa915748b470d42ef812227cc101c021074e469c028820300620d1c1a280670721080e1d391a700a2153c31a85c30042162c5aa888504060c0467883ad11e6176c8bf926883ab02442e18c0303aa178c2f58b3324650756099863700420e9c8d3854f024222ac02888ad0236075417782d29807024460185c31c3627cc2978c90980718dc01083a7234e153c09088ab115a075415f8ce49157469c2e185eb22fe0e9c02886370a9e04840108b551156320c1d64bdf8042218c459856a97a3) (ReplayFast.packedGroup 6 0xf940ff4155837a050421e83170c861e6c35587930e7e1ad412286f70ba248942db85b915f606c4088871d02aa055c0c3927b1e861a2412446f78b8e18ec18288ce88df32044ee443d828206f431d83050b8e05ac56985b7119e174454e9224857310fc6634141864218ec182814102d606f430f86f7141e0ae449b89730b763a9a15cc1bd0c3e18f43c9873f0f361aac31d8305028205ac15c843d0dee11bc2dd8a0f037a187c75383c488df29ac537806b0a2204441ee846f08d2055c5398a7106a206b4294870514d91bde31d8305028215fe2e188ce887b18ec182861f0c7a170c3c989c30e2e16ec4678ecf13f90f260fb857e857318ec182814102d6170c0de861f0c7a1e4c3088397202a0f242f584cd202644ac582909d05723dec06580e31bf63a640a384930d0e1cec250843c879318ec18281bd028240540b585c30bd61334895922d05722c1484e83c901c63dec6fd8e99028e24dc046897082d7347c0f686cb19fa0b443d2816a86630dac45341778b8618ec182881c82d7483c094816b18550506405861f037a16dc3ae8141208e45bc82c87930f3a0d3c3bc870f141e11840bb86f70b8a230c1e791df0b9e179c14c83308def0d340f08c811cae2a220bbc1bd0c760c1430f916f069e1bdc0bb83888def134c80a439f83c2296a0a0c75d0b6e187c0de863d0f261da43bc911319ba0d3c50781410f7a230c1e78c8f1d9e2c7a0bbc81f07320e7c6fa41418c3e18f43c9876919ba0d3c88985b7141e32d43bc86f70c22489496d850d237a050441f810902320f3c8ef85cf02ee171402f91770bcd05de4b8817716391d762e3861f0c760c140de863d0f261da488981df241e0b4430382c110e2011c3ae8c2a8f7b2cbc0f08a6f0f7a29b2597c9fd0f7a27ea467c6790eb917464c488cf13b116b611685d10b592ca65bc83d517112c7e58f822d14dd2c9e0d687048a0b18042824b078636259a53ac633088e131c53a4b0595ba3c924a9ce0b12a5166e18d8b5287370344209839a88b33e74533439b86860e6a0bbc2bd14da2dec116817708b10de6738837900e2182c03141ff8c1a07fa0aec51502b913962fe84e486cf0d9c2cd40df81be2f82267c4cf1799169e06a85a687cb14641f248998c2231e2409c055219d123e317848e8457016c11543bb8b7a0eea285c2bf1025036e06d88988013064400443d78a160f5a4cfc99f164d2bbe287886e86f3347c1bc4ae5809e30aa545c31315152b76547912902752b0618c831314cd2a6e18b8a9a92b70c5c4ad4ab9862e2ab425c8ab3863224da556c31914e12a761898ab892b70c4c4ad4a9b86262c824bac4c112e9299618c8a6e94a3294425884bf12c529464b084b9168d28de18b8313163928ce18b8313165128ae26084b5135528862e3875c918b144c4ca42cb8c1a0b2c4624981907e0fa406285f71301287603190e4942f18cc22384c91875284e307879708e249724ffc9b3198d25d625a897486630cc40d8801282ef05dc18649f18a1a2ffa4a0c50d1281278e2868ac493b314442868af8918b23140ffc2c1092a07fc45349c18a1a144c5f849b386e60d8c24a882509d926660de8730890311e4240844b092924fe189831913812486189831914c5237618c8a9a915b0c4c18b8b248abb146c2ae48758a52319450983e890cf134c40ace0b080223745e9836307d11e1622285230f091dae264876a8e13429c384879305321ad4891827483fb07c40fe472d8a2624822e4c5c90e59204628885130fb314345ee47d78a26143450e47d58a22144c5f147d38a26287a3acc51315e11b1e58284b912a91a4630e861f1609186e28989928c2f132466f45a386e246920dec095012218ec2d181bc81830c1406045a5a42e386a0dec095043606f22ccc591134d103e75c92ab0b4a3cd21e4c5c30afa0dbc3638cf122fe154420743b98a2227fa1dac61b1565059e30582c10586028e4318714812b028c04a81670b86178c70d89f3085e173c3ac86190796019c25684cd079219841a785070a2a0ed4348416781460bbc04a89f30c32059c1dc89b313310ee62c8859f145612fc49641678c760ee40b3869087730ee42cc85910c2d0ee61dc859f06322ab23dac317146d1a8618c831314c91a466a386910b322b9451185c113a11a465198ae517f1185e18989f08b0f0b4c1b98363114d157631984c9088e1a848ea400f801e2522296c3570bf1141630691fe89c72ae41888a4a86d3144486142938a22253a082c5111599025604a8507020a1f941d392b519e904160de80a305de025428380910c76041457781678a22144c845415d836a14b2082c0210b8a041204ac15d141e02540ae82930122008456e8619074e0d3c05187e5204e49b42e183690bba03242f580e502ce12b46758ccb0a65059e0488611214e351c3c987d702ce32221b4d15701290a4e2e190eb0bd5059e39f872521ce46820aec0a3012a1f9481383a706ca0fa40108375114e170c8d381e917be0d3c93680910faa1a441b488750bc6173c149815d059e059c1da8319127d0ed630c8d090caa09ec18c9207076a297a0aec5c30fca1f540ae869085270254051926d204e00848d383a7069e0dd41b287e507d2170c3ea8691012207a41b48875114e2f7c0ae82cf02ce2f643088d470fa633148d0844308821e4c4568c1a82cf))) (q (q (ReplayFast.packedGroup 6 0x24c451a89e50da2049c79646d1946a0e2c522417d9b7a05f46b443b78db61b441cc86d8875f0edc3ec83bd075e37c23eccdfb076240223dacc210a4630a21d5c3ab0f691ef617e880911351ed66fd9013074a40322aac60b0aaa155c3cdc49505a51e2e0938b128ebb301c0938b008e3b28941ea8a3c8e3314440888355212234b238bc22d153d161630985848dff0b44169804d20e10f3e1b881fd24d646a432f82cf079d0fde1fb8bb68def058c43b43b7a02637d41db90068d8f33f40f686ab95ca0b621bcc35706f11a562a4840a8d1315145dd917c8ba3195c96d87d88b93144c544459b8a3a44cc4618bbb224d160e28e8ca707c62eec508455d898212d44d345038b6e43e2271c5130a1a2a3226fc5130a1a2cfa25dc5130a1a2df2250c513168111be3b4877919ba46cc8ef44618a221434604445d8a2230021f1c3e32265114622480a9068a140a21ec9030bc222ea20ad1090a890f3e0f48ad686f31da439f855f0bea119a18dc08300fe09ca149c5b916fd07fe2dc8b4082d716e452d40af9f4602bc1bd889a82af200c228412f83da347c67e82d106ca0dd445341058a964b4a05ecc51136607940a240a988924794357400f820a003c05489570972130425f8b0915ce2bfc5cd851b196a15745798719069e2c5483b8b108153003c0ab800f020a12fc0548321171d02a6054810509820c840078b751736157428d8cb517062e9c38c834f20ee2e8a054c1050972003c1908b94801f04140de800f017a2524054812f12aa0a4c18b8731129e12ec4a584ad0b7216344a6412f817a003c08280a9129e25240de831708b902a600780bd1292041425681bd02d602a4097894d0b720c5c34a40a982d6003c05e8105095a254425a80a9129505ae00780bd1292041425681bd12aa0c5c30c85b719f62b141a7850d12a502f60078105095a06f431d84c1097e05ac51f8acd192602f42db85b915f6163457540bd862e1cc44ec8529089e447c05e8afc82d7041426084b9001e12b40de816b06360de4097851b0e32326c56d831703fd0de626084b9095a02a456f431b959e2b240bfc51b0e3105ae08284c10972003c25681bd02d605fc65a834f06362f04571431b996a0d3c3088b9b0c3218fc67d879309422bc20bfc4c1097212b456f817f0a2614345768401160505fe18b86c70b6e1cc20b5cacf15922b4c65a8b9b0aba0d3c1b18acb152e21d40958ad0817b45c43c887b10f261de48789141079e137c6329066801f0c840078321020a12fc1e2817f0c3e041425681bd0c2205ac18d80bd062e18fc3c98379025e0ecc23084a308790ece2dd85b912750de630f81bd0c7e1e4c18b84ad0c220de496d85c905710de630f81bd0c7e1e4c18b84ad0c2243141b88e0b06f216ec230850708f233bc07d844b087a104c41e8a2c86f3187c0de863f0f260c5c30892db047e24ea05ec31b02d605fc30f8105037a24dc55985bb095a0de409780bd12e10de6256897512de0dc470589e312ed0c6e0b5817f0c3e041425681bd063618fc3c9876906f2111c1d990bb069e337458343b3862e187c0de8aaf08de11821bcc16b02fe187c08281bd15720ecc2718378876704140bf816b157206f430f84ad082a16ec23083b308df18fc3c986110c3633ec1a78e0b087b4b6c2868990882b187c31f87930c22250c96d85b712761184200894086f340e44d3431b82d605fc49b897923b6247a0b5c17f0c3e041425681bd098205ac28d831b025e1c6453e8801094631c4562431b820a0de418d8583020a05ac25680a886f305ac08284c1097212b428d83790e322c6a1bccb7101530dc4054875682d70414260817f0c3e12b40de86110c7e1e4c3b4816b196a0d3c66e83890f6a32d45cd8363155e21d4396872482d7041420a831b0972166c0b5858282ff18ec0608321037a10f40bf861f12e625e42db851108dd05fe08284ad0c760de4190817e89c712b431d85b719f62b141a7850d1c162f1425a89a482ff10f430f81bd12f205fc21e810512ea25bc0b5c54b0b6e187c0de863b02d511be4ad8ac4887b0c8421e8105097e48321bcc1ed1a3e05141bc87a523e110f6190843c82d705ac82d82bb23e910f608284c10c3e06f4308863f0f2610540f6839b07ca2db462392da882b04142608389037a187c08284b90c7e1e4c3b48611082a4b6c21e8cb517360d3c66e8b7e887b041425c861f037a2e4c0b582bd164110560de863f0f261da41898b21196a0d3c66e8b2487cb07b41b883788573263c25a897e84b716dc2dc899283ff16e4398417f997233ea0b5c63f0f2618442a58cfb0f160d3c15c415792f60c6c4b541558ca214543954105820a1bfa0a0ca2324c628ea082c1bd0c22050408289491236190c3c9879d0dc21c3c0aa8933062a16ec14f916b03fe48944aa829325b605fc4a6825b03be0e6a0aac1bd028204144a4863b060a0c5c0aa816b12a905562e385b7244a233c1494105837a0414321879d0e1e05040aa863b060a055c1f2911d02aa20121f2c5c3037a190c3c989bf0b76233c2374157837a190c3ce870f082a055c88e880482af190c3c9831702ad04160de814102aa138c4eb8a4b0b7618ec18281ff15a648942e188cf020907fe2dd8d4882ab18ec182816b02a9055e23792250c861e4c30887f313c2152c85992db0a1a077c4ed89df05a2) (ReplayFast.packedGroup 6 0x14d4002816f074602541704005844640ec62c800500fa06fc143820b1df2091c034817b1d0223ac72742879232248c19d89308257008c16c812b0229057623a9260825748bc67a860b0aa211cc92e82d68047045491080e7022a0a1c0f480af0fb20b240f881b705fa432416783330606026c2e187150112178c4a48f41004602543e2402382560b0c011815d029a0baa143d1a5022b0b6407383af06fa11cc330811504ce475a08ac0e705660b641d7837d08ea1ecc073919505fa0c0c57082d7015e0ccc4048d6d023e0d9c694847505ae1804239833305fa045463591a30dbe04dc81d9183031231646ce8ef9048e053406a84e9111e03c4207828710250456223845b090612ac65484fd15aa06fc1da8d9d09d2045477c43b59d663cfc72741bf83aa082a011cddb004606fa16cc0e706661f6416c80ae844704ac111864305c32ee45e1898d14722a1a111c7930f321b8436b822305c206fc1cec319011a279a19dc5c1096d0b8654181f714990b662a185310a5e0aba078c0f11b390b2e38e8a4685872b6c1928b2c81cf33c407342479f120e947c241d583aa251a105cd831ad205ec6de41d5829a051c75940e78e52039c16780af1a420df41d741bf92762b6a0dbc54f02fb1f744608034822b03ac08a415d8fde1fd4777412b938a16242e08a0a81cf039c095914b054504ae073812b05ae182c917412b81ce02bc09584c724c24692095c0e705fa02bc19d86930255039e678815d02521f6418182fd02fa12b457086dd04820cec0da84210bd2039c1058367043a002c27a417d82ba1f6418182fd015e0cb40be82d70c1a181c30082c315c20cec0db81b5084a17ac25285c70a5e322c21080c90bd206fc14b821c82fb0574094830305fa0cb410d833b05c22b8412081bf03aa05f400583bf073905f649c817c83ab39cc40641bf86fa10ac12381d51c0e3eb47ff81bf1fe5091e7018ffd1f5606fc7f841d5877e02541ce89d282fb2a7c25e894482bb02bc2518caf196a06ac39780af196a0bf4251830314ea1ecc1b38209043608746948aaf048205720b0c0310705057600589d309c61e920a2c5c30ae104ae886922e815f11b416c812b08e602bc2e1837719ea43d40a0d18300cd02be23681d505b202bc028821b23ae1a041238cf106020ccc0b0412b85b202bc02881d5059e11b4336847b0c0a112c1238cf5070102be16c81d50fb20c0c17e846d1ce2146c0a284ad08ea11ac16b80af05820b2c36e8ae10482047c104836702560d148c191ad02ba1faa095cd290a3604ec1a7877709fa04ac199817d01e22abc36883b50c7a1e540a0412b8bd2087400585cf138e272c4e6812b13a10516236851b05b207543ec830305fa051410d87650a7a15145dd85ff0666442435380e7048e11dc67a85b504120d9c10e858885b3075418182fd08da0b64167851b08fe18142bf47bd9e1a366a16cc46d03aa1f6416c83af86060bf41d740e78bd2176c2ee80c9036e039a3d2c93f0e6119b628d846c8aa7091c1c042d98aa60b622ffc65100ce0d148c1907b22650506308893f0e62050467d872c88ef091c00e80330f661ef423b8cf48aa7170c2a9857085b3170c2b8860b0aa20b622c4ca0b138a286428984b786321cc2078c0f10422103a0a0d16902810f8e2898cb285b3125416b41d583aa49cc16c846d0436005416885890f4a11d43368ae107c61df408f84b706ce40522c4c46d03aa0b44306875709aa146c3039273082b33d44a643e3a5760cda0f7c8b91ba1075610d81d5002a11b428d81ef00a2162445380510a36475c62f841507c5162623a858905a6181c67a41ef83aa11b428d81ef0eae17fc302864b0aff33d41d7c08915c107be23681d509aa0ebc2bf8ae083ab11b428d821b251e045c4a781d508ea0f8c8eb8cf506d607bc34c43e38b8a43d41f141d588da0afc28d81d519ea0e9c2fd895305e5075610d846d03aa1d5c2ff8605038d0fde5f6852317e5075623684d504364a3c4a7805f03f6146c7938a0d0ebe20141b3898107da02241fb874d03a90fde34c8c5b1a260fda4a9cd0d066d25464d685231361253e8bf9158914f07a41b5879a8b13014423a8c5e896f162425b479b914e1e6a4a6c3af15c1252e7e6814b1e3923264648329019a3a52127cf151e36093c7254941a02640241fd8e9891733f1c1d28fca9153170c40e480d901a168404a8ab08dbb22e47ed8f8288db1b74236866f24e622a236ec46d0cde136c42386dd0b8615cc917860b0aa20b5c151925c9153136c45444f589ea2462404c70306751fde02788968dd7013c1c144f5939a274438c89c888db13d410d86eb045e11b417e83330e5222a2236c4f504361bac117846d0b862502236c80909ea086c375822f108e1b742f5894103e211b417887f70eca2ba404a9014928307e415f88a98eca2b82375c4db0606192429d85fb0c0233d40fc44f586720c0c26d88a9067245fc181884709b625042a2854309ea1baa4a4c95d064a252a4a0c2cf067124ee0fb8bb492672f2c6138c17095e2f6a467c9ab0a4626ba43ac3130f09207e018801f023509ee13d83191269202656e82bf0dfd201615f88038c6a0bca400c8bf068a07a41c144e9807600e400141b381aa06ca044c08909d11fce027805105b112de49884b714691f6617e8808824318242ff81208da3)) (q (ReplayFast.packedGroup 6 0x33d48d28507069e2f6431e87930e7e11a454591a10be50186738802380460b5c03082ef152215dc95f81090276046c02791a714620a34905800502470ebc0918378875f12b41e64123824615bc27e8c2086f30c9458042ef80c20b5c01186190212046c8f8800503fa01943ea834d077244ec13dc5110b9101960de863f0f262abc5628a8b12420de42fb406180c247c4433800480c30b5c09d92bf00c201942bb8a3104f60a36563896d16ca2d5c5348b4513ee049c0f0808d1c9109ee04a8613064a2c2c3c28b0e80cb01840de8aaf0c3218fc3c8874904f6190c2fb928b00c909ee5628a79064a137a032c065063224d425c8a5e80cb195c13d831914c2219452f4061804647c400283cf05a1008e31c82ef0ca20b5c08492bf075e103c094813b103e082412085590c1e10fc1dd8a9100ca0a3420a8425004613d4030859516d110561468571155e22644cf91fd147e152412787fd0855008e5578551084a008c3024065946a28bc4fb8931096601921ddc415077626243ea83b923b60c9419d43bb837a2abc3988a8b12422b041dd85f6882b06f4557834d0f49103e31c82ef05ae0ebc8f8841500090ebe328846c85df0b5c31c840f05de207c92583ae85df47c41778004881f47c4002840f082b04a443191a4881f47c42d180048647270c2dd8a0685c71e5c077420783b222cc05c8206859701fc4384255876624ba115c2cb0f9a14c2112c9b107aa265a0e5ca25011a274a082cb8517560f545cf40ef83a63152032c9e5144a290c51a8a2f148e0af41ab84a880c301845898595162d01862b882bd00c230bc3dc8c25094a3052030c59503ee1534207402380c22bd45808b131632008c5854061913215c415e8061186630bc3dc8c25020a3052030c2bd113215c40fb84150a9a103c2b1854d03ee0af444c822d085608940f085810ece0194030825503961bc43b1867505360b8c64780ef064608aa207c8991826308420784410de510565fe8c31184e105460b44f589ea30c2165c9f713a60b2c523822d1fed160631481f70b2a16046f6464386262922315c1f716b513f627e8c068c0b2d3c5a2886f16c917fe289850d17e517ce30886c3194a1d042f9861d0c3e118c57b45f786320c4c52d45f19a5e153c15585008ba72c2c42089588ba30c1436345898412375c92c458786ae22022bfc06305a207943cd45718ae22c2c3138b168ae318a43158c248ac72a7c54a8a55156a2a9455b83570c521654082c4410209154660b8c330d2a2ff2051c1e90145093e5b48ac712da093c5ab428d985e308458989b7051a07dc0938f1a8a633da478c81471b9513f61ab8bec8857078427e842a8a5b14342888a2689fb37b43dc424f824e07dc12744f18aee13c44e940a39166028a278ca3d0a1a28f45238a3513ca27dc2788a2489eb30cc2ca8a4689cb46842e085bb03862fc2212c425136d0ed64cb896d12b226c41da8944898f046463d44b79ce2285a255c31706262caa254c62b094b11042a585f8875f207c29283ae86c314341b0449b8532421223ec51317f506de40783e9235a03142fb84fe817f06dc05f447b8c261e8223bc4c9088e161c23e428d851a30c2236c9811f7a20fa212c95912da0af4212442b8ac632c42a48c32884b25644cb89bb135a268c31484158a921104296440f8f1630821dac08d07690efe3088ca50c7a1f5428885d10f25070601e81c0876b058c68e40fb81f6145417043af8ab2407a1d1c31d09750cf631d855d130d06ae0d5831709622ab2095c5f102550cee2888a5c866b14442868a9886630a245f743278b7a16fc53642eb8b8a0db4949428788ea0baa0eac1d50f7a360a137c28704dd0bde43d82d485d7207c37542e1a55a46b440742d9977606e42a242c399ba3ce44dc42ab86f60cc2146cb65045a2ac2143c311062a2caa137ca69061e29ea123cc170e2e2d3a111c28d064a322459041bfa5b209ba0dbc1b7037e304a105c5110a1a30320e3cd451a8620a20dfc35106aa2fda0dbc35306aa2f920adc15b107106ae18b8a648257184c8264115969e2a7c5f28c0d0eba02340b18e4681cf144447440af908a0cd2011c44115dd001610d80e7000a008c08a80ae81cf0014011860705a617ec30280af06721a4c1934023800a0cdc05780230c6e0afc9398005025606d407381c7196a414c0f68a1c81cf18dc15f81fb251e49cc28588970dfe00a417b8d0d0a9e1394073852f0555008e0d58729043600140d5833d047e06fc0da8023015e475c65a81b703f106fe00281ab067a06d401180af05a206de3068601064d06ae00280af0566005409581b5055e008c29781ab036e33d429d84a8836f08fc08991d7129906ae05782b3002a04ac0da82af0a5e32bc002802302260b4435584a50a761052095c005067104568a5860705a217ec67282f31196019c09981cd1a1a22fc1d340e7857e07e204acb6500bf0c9458940238d261e7a002c30305fa02bc0738333000a18142fd86510cba019c011809500be06ac2a0405f8c06196c2b8917f00bd0256033865115c20edc95a81ab085e174a011d03300620fb2002c23f05b20454011815d000a01a667b81ed0c163f0a002c2d90046057408a84ad01ce0ccc14c87d906060bf405784831a5204ac0ef82c9219207c40f485690ace06dc330849b0a0e11cc8468ca10a2a) (q (ReplayFast.packedGroup 6 0x5dc30f80050b7a008c0ef81250c7e152c3c987690aca0d3c0cf812b04362b020cfc7d51c1e27020bbc0230436077c30c81250c7e152c3c983e314a5008e011800b02ee067c5bf8229063a1282114c023001605dc0cf8b7f057202448b8879d0e1e1e4c35a82bf062e1cc42da8aaf05ae04241148992833f067c011800b02ee22b20cfc5130046003c04887310046003c15f81bd033e05dc00586550b6a194c2dc8aaf22e20b5c3c9879d136a042435a870f045306c4403849b030d067e0bb8023001619ec0de8ba30b7222b43984177804605dc51b8177062e05dc15c82bf05ae0c9c08c833b0caa02440118a0f12b62a6c92f87930ef228cc2a585c700ca06fc0198229130216c41ea819e80cb0194156433b857205dc0488023064e32d41a78bc114650c9e0bb82b90122008c4ad819b116d0876291821c85df0d5c233417786f60c9c15c82bf06760244011873105de05540bb42ef812245c43ce870f0f261da439882ef063a27ac4af911d14b50bbe25d8a6d13f607846f6856105de2e021bdc5b70676008c5c18369863a2d0a193c33b05720c9c04880230e620da42888378864f0cec15c8023064e2de41bcc31d16790c9e30c85bf0ca616d415f8091064e0de416b810922e21e4c39f861902aa0dec25f831d12bd0dee69f8709036226421bcc31d14b50c9e193836f82aa2df4320897084b3078412c433b8572144c2de832381221cc2177c5470c6a140215cc023001d0aae04683d51d390a366a58a5884ab145c22840a98a2e02a2127c2bf0a090176225805c848731fc85a42418c1a285211ad15d254108ae06e88ec844703dc47b421d888a0f5a104cf830b9e1db2011c21b004504ae0958ac4804749cc011420786ae1592011c0150c76008a0e3c6511a5e112445d41c381a631d20dbc8f1096a22f2032c04700c905fe5e986f51c160d144c04145857213045d74129886214f2091c0d3087103ee111871b071613aa04ec6370ddd002e31d809d057e002c68f860b00e20aac0b380050ba10276005809d073604a443885cb0ae6100c397409d80160b5c2e5845703ce21c4032c1bf05ba02cc121406193be0c944f7400ba34e469404e806124e6019431d81bd06ea0dbc69480fb095a170c91792450482002c0bf925b0235002e8fe88ab001503ee04e81bd00c249cc032836f245e18241b2834f141e184430c817f021218f43c9873f01f606dc5e8409da34a0184939806513e618ec04e40fb877e13948d081c3151a16e4554409da4c2483a032d1a700c20afc03282d70232045c0a28cb5024501960308371073649cc15f863b00ca18d42a785f12306019c04e406580c249cc507836b06e20e6c0de8065095a03ec398817713021bd207dca7d01f613041d98c9e80cb06f40309273141e0dac1cd863b00ca1cc40bb8981241d019610381bd00c249cc1b8837b069e0e6c15f81c701f601941048e711165082642581411e0d01968b887990e460c740324207837a45c43c887b100c249cc507836b0736170c103873106460c7407d42078b2e16bc33490890a4222540bb4065840e17045388a77126e0194535420797022dec5b6806512e105fe939863b241d05de1d184de82470afc2fe88b3040e02dc78b409d9426483a032c38b07810186030863b0046003c2be800480c300540074023804601840de800f00ca001404e812302fe45c43c9817715160c6452d8621097e24d20bbc65522e21e4c3b48005088e12dc350821702d70d3c6634123813a45c43c987690c322abc5628123064a29e425189888247137c091844f0a5213342518ded223e139a04ec619124202745578ac480cb24fc0b581bd00c905ae00286530a0e0d343e98e5d069e12dc0e285968247144c52d409d89420c943ac40658c3245c45628793013a45342de89c680c3008c0bb806100ca06f430c863f0f26048c0b5817f0e620c944c4417f864a190a0b5c16b000a184432a85b50ca649140b391a50412207416b834f02122f4410e84ad06660e5470d41238c3206f431f87990ee61e4c011817700c205ac032861101f6048c392864315820f24350416b800a18cc2a79111023e07f432d889705ad048e0028b49022b13345e640fb88b23e740b54065869a24fc0de80050c32184431f87310f26059c8d291a105ae0d3c0848bd1097e0952030c17f0009008e0328061004615dc44c8a3115221c9c3a280fb0aee22645188a910e4e1d141bc83250ba503ee5a78b57108225b2011c0230582183407d89ff000903ee032920a80c301940118061241502764e685c1143d01960118065013a047c55780fb022a139c1a68989225e0c940f0833a822b186408a8a8b073e190a08acd31158a16444cf40fb92420ee44d48d46813b008c00780050c1a0b044ff4065804605dc030c1670009008e011806100ca2a442bb801b013a0b5c08480f523e2001416880fb146208d4091828c81f7001407a80f700360274018802f0482170c8d3922f0412151c5ec91a5069e03ec3128a91183a13c41f681150bf208742f183331c360ed4218822b22a2093c15e8b0b0a462c3a115c22b0443088410f82131bb108ae1158e25028e3cc208ac115134506de28381b680cb0184011803105ae47c4177810900ca03ec40840658c3201921cfc93f0d420714897832506ae0e7a177c1bd000a042430c922f0c06) (ReplayFast.packedGroup 6 0x108a154cfcb016a0fc41fd918b1f890a568a1821484f309e46e841c187e20fec0e04279801a3f2c20e81ef0196037c39b843507e20fd41fd8fc903833f141a28ac281bf00e40d681ef1f9602c40568cf3225a450c24985790d0a05341c48fcd1db603d401384830c6e125c450833f106a3112006cfd3001a3f046e880e51ede016c0f78fcb01be1e0c39b85d703de02c4896914308520aa424984831e3a05341fc40df9ede01dc7e581ef0455003603b805b1f9607bc065827f01be015c39940099f8e3f3c0048fcf1f9201f40708f6f01c63f0402d8fcb03de00347da812d84f208aa006c0e31f96003404982611d61024e6e8820f03823e42004c009001b1a1c39d800c80133f2c20e81ef0196002421d400d83de3f2c20e84a0801303847b78dd100b63f2c20e81ef01961cdc399912d01260024252878f001a1a147a3838d09063f92049c0e31f8202d413f82791fa63ed404983e900663f6a049c0e31f8209e47da827f1fa637447e5809308060a547e2820f0259085610a88b4894b015439b873322860024000806e8943032c21d449b82a23b6a0e1cdd100723f047e5841d03de02cc1fa81c30f4e0914125847d041d124676d846d88da3f2223ecca31f6911b60ba8f4701ee234a211c2951f69103e342814d0932286c76d43f9804e3b6a1e0c4991e390e267b78dd10d0a05343478eda86fb31cc8d5433b8e661e3217cc2ff0cf1080641e800a83d7221417c41d78c0607b4917415982b22ea20b2c1ed112105660ac8b17064a2da20acc16505fa05620b2d27303be4a3c08482fd02ca11f45fd8b6906262ad495f808d18ee02342e086590da61aec14c90b1030d059617e80af18662da40ac8ab5045a341411f40afa3260afc94782fd24e6464419d8637015d048e17f8631000a43541e883c102c901263b283cb009242b420740498eca01241e5845880931d9429e865f0bd6075c2a191330a7a008c024865d130623641e580051872091423481e503d60df41c480050c76024415f8123157a211c8be9073016e238a091ce99202637ec80b89410072107409141d78a7a44cc28389830a86075c46c876507960a440028c3908d20df45ea84690046001410086c90712311c0488f61244a40a482083f916590f666068bf306a22f3a1dbc0390082360a1c1c41d084640fa159c4fb25290a162358382840b01ec142417d82fa019c00f8031006622bc1db417d8066081436682b308da05f2159c0330d32081436686030bf6452c37483d90db21c6c185858b0af60acc43b822d1505081632d8703231e0812236c6030bf607d42c5417d957627a40fb8b36823f00b408f817c88d307b400543bb877627e2233c00516e60c7459a44599676001418e8b7688a3471c2284457837a3dd2227c005089e2dc2228c0710c91113e18e8b3088732ddc18e8b3a886313a4037442b9262246449186110da5109e2e185e3085e3d0438a8cd320bd074e30781d3020622fa212c0d500e51056504831d13ed01260708048859303d43cb88348257024409542a583c2279214bc945045a25b20aec41907e61b3a0a7c3990bb1052603d84908243441c87d848d084e1f0c20440fb9afe1ffc07d8851029e361207dc7ff029235ba038c005060a01c431680fb0c06019c810858b085e0a5c95e866a81f703ec002830500e20574090854f192e0b22090c62d02420a92164c15d0592001418280710c5a33b400280890e350576038811f05ae03ee03880fb02ba103c143808882bb0b3c0ae91a881f7001418286e500e3001403880fb0db10ebe51091d680e30014182807109aa1d942074071881e01c411f83ae881f001438d4161803605821f1c511124901c6038840f02ba01a41f1440f800a0c142e1884d03da0f8a0aec2a302b90fb60588c6c80e32ecc03883e3800a455c919872880e333dc0f6860b00e10f5e318864a879f3f1c2138fce879b229418e887e82b7056c48b421d948a291c2a6821c878f0a7c36940c3857e18c40b290af022e030c62243c189ae42aa1dfc885006a238c7ae82c686db43ac9168532843b28d45128a3d043a291a163c2c706d90ed62898b84869b18c477a42f5a13234fa179c117098d0bc6178911906710b5631890b90c620d320b2c2bf05aa42bc0b281e518890b5615f83b505aa0a04061c2f307c20bd4061813887770c744f443b58a4a059617a82f302ca009a1d9c6130a1e161a1d1c59307450ebe1be8088874711042579148837f07740df439f8a1a24a21cdc61310650e5634c823e86f7194465e436d88a626821a6c2bf005202dc502433ba3260bca193c0c3018a177a136c08304d9018600781bd00c109ee28e836d149e134c6638c510a8a213c884840c8413173c23741258b9a0acc1044061843604943e880050b8a45c43c987690c32184c828827b06260c9c444928d1d9e018419d833588660cd219dd13b0f76302c1a78176864f16dc2df86f7155109ee092851d0b8a45c43c9827b158211bc15cc5cf060109ee8b887930c3209ec286914d0e6216dc533427b94c22d7489d806084530c4c53041258ab604920cfd1cd18b904960de800f0436008c0cf8005024a077c13d812b0452134c0bb834f02fe27048fb8a7884f7008c0ef861920b60c642a58a92845326243ea834d23b609ea0cfc21b155d049600781bd024905de26983c6824b))))) (q (q (q (ReplayFast.packedGroup 6 0x20c0428f471f6a10341858860804f37447e08e79052a0fec34687370492010c46b824504963e442118fd2804b32ec78e400d883e10747e988b11f9d00266e88009035a054c7e682791f9e053476d86851f8e0f3c00686ff08b611d47e28d1b1e8e03d416881df004a45fc0ba8e78804b0d0401f80790322035402a8fc104fa036c89883290e2644b4602835b06be0e341c785bd09061224245813b07360b6c18480aa801b06b40a68edb0d0a03d40d2816880130afc0048e79035a1a1463584908013182c30081ad02a63f3413c814d1db61a140008cf3008e0afc5478097059a225c0688475099233a468d8ae0800302c4004800d009a009473c8dd101c63f040008fcf001a3dbc7e581ef00a63ed40138261041e20ec212405380aa01ec0964027801202cc013404d857e0e22012c04d1db600347b78025016205d4029404d801a00f60bd8f6e801b002405a80b10166214c0728e791f8203e4006402783b608f2006c00d0d1a02c405980b510a639e46e88039004a3f2c0658c5d0ef6023c7e28fc907e2417a006c0271db602c405980b510a639e46e880011f9e00240f7912d2286124c0a18f1d01fe32ec2418fc725020032013c02500023f3c00482e71e8e065c16680b1016602d44298e7900ee374401c80e51f823f2c0008fcf083a07bc065820f1f2222d446482510cfe09fc3458fd30ef6023c0e08fc8804b0004004860d1f9600947a384ff0cbe14640138e7902ea05e47b78edb01ca3f0401e804d009e083c7c882751f8a09441fd89c6807b00240128f47004e39e40bc8edb00021abc305860119e6225a013c0010012183401284ff0a32197c7a380e11ede05cc76d92bf059a0b04032402587da0022006c00d1f9100060128e790002070c7e2400180023742012c009004e3dbc05881750079001e0b98f468003009c7b780011e3a0634012805500123f2c0658fc70836037c0718fc1027e450c2088fb503b6035c03e80791f923d1c0818006827f00240f78fcb019601bc049803b02b9035e0138f6f1f8e037c0718fc11f96106c0008f1d031a009402a832f01b61af40d940018012000405880ff057e04fa012c027000200243058601016233cc0128684804f0004004860b0c0202c46798dd101ae009c7e280ad016a02cc42e8fc10162214c73c8dd11f9605441f883f519523f2207cc24504a203e20a8c1ef092619fc345800901661f6c021824501f3092c7c88fb503a208f2013c0ad016a02cc42e8fc10162214c73c8dd10012180430681ef1f96032c67983fb004e3d1c0a887db02f209141288edb1f2203e402688350f5e0cfc2ad835c82a302c46e880010012182c3008cf301af009429c894a804f02c405980b510a639e47e583fb015a21747e08dd103de009c3ed853902a23f32013c0090c02183405982450496035a000cfcb0906009c7e280011ba24b4433e8045a1f61a0c7e3403d98da3d1a000c0271f8a3f2c7e3841b007a12647e68045000239e201ec0090c02183425385390d09009e7e580270079035e11a8fb4807b120c004860b0c0218340f78fcb016a02cc0568cf3000239e401e8f6f10ba37447e0827d01ae3f340c781951e8e3f1c0a884930cfa43ec4509281067e3f2415981d307e20fe20a8c15118c63b6a0c7cdd10072015403b800903de032c2ea83290cfa083c249815102bb0b3476d40d7815a02d4059803d1ede21747e0827d000239e46e8803900aa01dc241800903de032c24c8fc71e3a066411d869b0652050c8cf820f1db64a040e880f9117e3f2201ecdd1031e000473c8077090607bc7e580cb00aa00e406b8fcd007a15e433e91070baa0c7c0ba825f1e8e31bc78e400183de3f2c06580e301c237447e08f6f065e063c06b8fcd007a000419d40d786563f1a01ec1530d3e15e2004cfcb0012009e20d8fc68013009c73c80d71f9a37440708f6f02a63f2c3e58429090605747e280271cf203847b78dd100123f2c0568cf3007600f476d8f911f8e169c78e849f093a0b22214c0271cf2035c0708009199647aa19dc05501b60cea0aec027038639e2013c0d71f9a3f2c0138fc502ba01147e3415d885202b405a8009016605747b7885d1f8237440f7846c804f10a405680b5001202cc0ae8f6f10ba3f046e881ef004e11b63ed824504a2092c23e8f90804f10a405680b5001202cc0ae8f6f10ba374406b8fcd1f9602c4679894b02a23b6c01380f5093e12743cb883507f23f1a214c0091f960fc41fa83fb1f9232a47e2440f99e619820aecdd10072035c7e6800903de3f2c2bc86870e7605d47a3815d1f8a10a41f883f5081d10a60f78fcb019602c40bd84351db61064236415d9ba2035c7e6803903de15e4343873b1f960024058815d085112460ba8f4680a7014c7a3442982f612421fccfc11f22024c8c6804281af002406b8fc701be14e47b740df9cf237447e5841b03de032c06f873707f23f1421a817507e20fd47a3840fa53e3f221fcc41b07f610da06bc00903de038c0708dd11f8209e41fc80d71fa10fe67e58fc7083607bc0658c3c8657120c24c85a71e390aa6241928084f33dbc2078dd0838737447e380e31f823f2c20d81ef1fa2241419540099f9e3f1c0048e7904f23dbc072800d03863f22006cdd1007203947e0800d1f9610740f780cb055210d43d38735041e1a2c12482450496) (ReplayFast.packedGroup 6 0x169201ec017007a0db4394403da2ae005c01e8bf5064e080c8db8067234e06a401f8cf50a6a0ce437282fd059e03ec4b6832512b100f60de8043242100b68f58842802f080c8db8019002e14bc0b840178c660e9c2a791a70406170c03380a1005a34849298016805b01442a7837f19ce4674911811e8033347c10191b7009232ac05080050b8648e400c803d0bc9006603f802d00320e9c033804706fe209c0074049817602dc29940438b9e455a01fc03f0b86012429d8661084e019a01fc5c30092178c2f5853b007e19848bf804323a101262e180490a6e1a9c2f585e3010a019c62d40498b860112023c0211072245c46882ab1201011602485e28087019c21792b4807f00fc91785c3109a32ac26c80418bfa114201fc72911520ccc07285c3241e06e489281a3007e075c126403f8b8644cc9228064807b02e405d85de807303c401c83da8077144c2e086c28073056451a838b1431009e08684ec804b06f467d401f8aa64512008c5890001003628e8022801315f48d2837506ca236c1e54007937a044460b40019f963f440068edb1ba200ec0008fc90012106406c8026800300047b780111f8a3f2c003842d0049001e7e580011ede00447e2801f001a3b6c01c8007090612647e38f1d08360e645b3908324cd001e01c80011ede003476d800702e604747a3403980023dbc7e580111f8a00967e78dd10762011a000cfcb1f8e00240088fc51ba24b44343873b2286036402a803f007239e400f80251e3a32ec01e81a100363d1c03c8001032e0102000c41b00223f140428001226209dc064842f1fa6081413f8fb5029e3f041f88098804b007c01f8025001200447e28dd125a219f48838409008100960068edb01d203ac012403f80223f14004803f0cfa4b446e8403f890600440228fc4807300e40438dd1019a374424180111f8a007c0068edb00123f1c68d84310cfa43ec8838b67014e0f3c91583c08073003476d803f003e00f478e85391f9e003476d80eb00223f140048fcb1f8e0e6420d8409091a1aa48cf8b668023007c0068edb001200e473c80111f8e3f2c069817b02f23dbc7a38dd103de10c433e803d1e3a0484020c5391f9d00f607e8cba803f007c0208fce803f007c01e8e79080e1014207401f8086007c8d64043807a39e40008096807b003476d803d00823f3c0d180431e8e13ec8764043801a05e476d40419f9a003476d8dd10076002447e8fca807300042018c8480233f2c6e8800d1db600fc24183451f8e07bc0698009001a3b6c020806f0d0e1cec20d867d21f60e3400880391e3a069424c8fcf00b601dc0428001008610bc064827700ad010e7e38009001a3b6c02080d300de19f402d80771fa60a2c02b403980123bcc840841b032610247a38fcf19ae0aca013c3bd187d001e0068edb0346069c0038f6e801b3f1c7e5800d1f8a106c01c8dd0801b3f2c7e380431f9a002400083a1001a1cdc8a180271f92012c73c84931ba1012e20182dc801b3f1c006881f00863f341d0841b1ba2036421a83f107964972013c0431f9a0e84896804b250100367e380431f9a0e8420d8001004e0d1402e8fc9190a39e406983f5086a1cdc006912d0551009e026800d88b63f1c0218fcd0742106c0048027089e130c83683710e9e3f4487d800d07250136238845b1f8e010c7e683a10836002424184c30e9e1c4487d873725023f2402985290099014e7518542809b10b494a906307e239e40698434808737447e3804d1f9607bc20d80d900723f1423a805307e210d4021873680a700e47e280d900120004642925d1cf20d142498fc90d0e0fd43c4404d9f8e3f2c1cb8dd10836036402188308073002401c92d10e021b3a025c483004d011e3c1819101ba002439b8739094a450c360849300e64a9c0d98e79053a3e448bf8fc0808737440049143092601cc73c874d22fe1df201cc00107e20fec16e8e78804f12142438fcf14363c72006c599135900267e58dd1004e00340048f6f000214ec28e8fcd05ba126a013cfc7083600340048f6f0002010c0dc80271ba207bc04f8039000200247b780430372009c04f80a5065a33cc0068fc7048a198413582691f82083c3768092808700247b781a11e3a00346798dd1028616a476d40279f8e106c00680091ede06d46e881ef01b2009c01cd1090842099476d83f10036012c0a184351f8a3c7439b8341027244b4241838c804f33cc0068dd101b20cb47e3841b00b609ac3308f9104c609a47e0820f21a63ed2006c039001a252c6e8400d80123dbc0068fc5004e00e478e8dd102863b6c23a804f19e614ec330811b185615a41338280807300247b7803922323b6c73c8fe5007d00e673c80091ede068401c868f1db631ac01fc1791e8d00e601c80091ede0684000928f037100e60068fc519e63f440108039068e0d249114039809e07aa013cfd11ba23f0473c80091ede301401c83bd042a1a1c39d803f0a72009a01fc64f037a286201cc3971f8239e40048f6f1ba2301401c885f07961a1c29c873b004f0f3c42d400d801a0ec46e8400d9cf20fec1a78027007e00247b7800d07f6034c0218245033d010e0048f6f001a374402a83fb01a6449421b8733036a0034069807719e60abc0218fd30516175402b8199032a3f3c78e8f470a564092021c8b118b614ec024403f8102)) (q (ReplayFast.packedGroup 6 0x1e4c3b4855f0aca151c0ef802300ba02ec45d84b90585030e05e84ad01861864012834f1c161ac2061c0bd0186000c0ab40c3895a382c289814506ee0cf205ec4ad018612e430e80bd1c1610041a78371118a009430d40bd817a032400183b8817b02f4064c4ad0519030e25688150006117414680bd8ca6008c3ea81df0a96115a05dc65300c200940e381c5184502d628d8d210fce293c27684d3025211240b6404b85fe445c02540b1862a16fc3708645056102ae058895b0156015411780aa816302ac55380a30006259c05a895f06a602c428989f512d502d61ca80b18162001c05585a10b2a028c8f789688167146c4d984808157000c4b380b501661e4c3b4896b015624d49608006815725b405a80b30f261e443d887550156258c0aa89650a46461c47085cf0602257a05ac1bd12d902ce8b8896c815702ac058c00312cd02ae4b68061037a45c43c987690156256c93981df222625aa055c96d037a45c43c980b112c202ac76740b192da06f430c80ab158a14342518964815716dc4b540a78a1a2692051c00512de0c744ae4007800e028c029c05307a1028e05583e30146000c495893100c20244053400781560f8c0518003125624b400389310b22029e39885b7125d001e4968007008a000c4958593015624941aa83e3014627d44974007925a02ac00183ef124e029c48f8003000e24aa055c0ab000a247c18e891c815702ac05889310606247c269800312560fbc3728927000e24b2058c0b10146000c495806101221cc42de8433124502ae001892b016624c40308091015502ce269864e815702c426980031256018415f80aa8163134c289839f0802248a055d1710f261864051800312561efc562914d0b7a2464491805d0afd029e18186490c02086c0fc40a581220182051c3131239001e3df8575065a001c28983e3124613544c180a5194d001e18b800712461c7c02291f30642246a003c7bf0b8a028c1c580070089028e19687bf0c4e15d405180a5203620640228925074624ba052c4f717aa171428e853910ba490c16c40a38a3a47b42a28705008a12b426a85210f5a249204fc2ff0185026e26980bc81330d1c14240978a1e0bba049c557197d021e284924e80e700c4170406f8b8a160a02dc1f10145016625e871880af0144400405589b20012029c2ff23de012a026c65102fa492a025ccab00e1012633382ff0cca01c2023c1df0045011600283ba808702448b840418b2a37b43b083c8807f45c43c98755060e1cc201dc319007500b617f8631057e19e43f98b508033045c08c80a30b45005e2a5847a800f47ec353901a8007170c6698003002e080c01f85c3005a010c8c18041000e011400c851b09aa14fa022c0670089006601691c70b86010402180030406001c1bf817d0031011610185c307a21b9431684d5211e312417287a8803301049178003000a07b400c4041805a32ac0018040808700b465580030b8601042b5403d844a26f2016c203005a170c0de86990006001400782bf08d200f467388f90033170c33080190bd500f634c87fa805b000c00b8203007e170c94d85ff000a059413791890a8612b4016803d136230341ec81110add00f68c4826f007a26344d18351227900f68c4826f007a2e445e18a9f145e0a7c0d8806b100e312c3d1403da31209bc3e4402d932e2fcc3e48be4803348cc96a4007a46215b2001c03f0406005c1cb87290b86178c001804509b204bc04d80070a8219742668019005a37e474b81cb1d5e087c10c8f231f4e000434e813901fe04044848d0c805b00fc10180170b86011426c84cd00061ca4097809b072e001c00c802d00863572016c021007e080c00b83970e52170c00187e7008a1364097809b000e13340168e6502ce254437f81471c9900b601f8203002e0e5c39485c30006011426c812f000e133402140199d32010c80b4007801606f48c890131bf63fbc7bd901701ba1e0c02a807b083a064439982830ba9000e00b85c3008a136439482030006086c15a81e70d9607b416e82ac8007005c01f85410a0e19742e18045099a1364256872905321f9c2f1820300060c1491c9233057e469c2a783a703fa23e40ef82cf014604c41a7843f0d2e07d400381bd03aa46142154007941e462466c90ee8007170c00b804509b200fc10187e70e52133404d85e305220adc17e87d9084e0df40b3800302120b5c8c88019000e072c021817b1b75001e003802d008e254401e8111048e398a023ce9b1cfe359c10c871c807b2544088814d048e3562016cea11cda35a40a6895080330e5c0de80191d423a7c7368e8b1d020e0c3c180dd033a01640a48732803306f400c85750fca03240c4817b1f120f9c7c38f85054e36f200cc32721da3cfa001c2030e52109c01f8017072e026c001800b23220b3c634802c800700fc1018017072e1ca42e1804509b213342f182fd06fa109c04d85cf00060b3c54791a722aa087400c927f007a25440238271028e35541098d56808f39d474082111ad100f61108ea08033010c1108f6302ea3e2a001c09b0006006401e80431b0208647704043a2a202341fb403d9e023bfc77e83f507ed00b600581bd23223b546c18f011dfe3b9c02a82830455006604d8003039606f46c18f011dfe3bf41db8383259d005e00b80190b8600b401e85c3018a) (ReplayFast.packedGroup 6 0x45547a94035815a013c048807500f201f40fd82fd057e49cc94781e503be21cc2b083870a8e18d4307803504823d5201ac635240a0d2c01a40858086325464c407780ee02b411f4077809e220c001889300c216f4048928b10b1013e05d80b7010a01dc44384d50ff2013c410800301861b944498387016247046f640c3816e021402788210b76227203bc0b7010a013c410831900f201dc3e781110a22061435986b70e8202ec03e909f191a223442084cf111502de05b804f01860c8440d40c3809e02dc3e081b1062e02ec03c807705fe0d341eb8113105612b441685110222110423190a1030502de06180b706421fc2061c31700f201dc03d829f0186032412b865303061ae4386916a8187030c0d881e100061f7a061c29f062e01dc03d8253019206c406140c98cc61c2c8b540c3816e0c843e340b7a38e02ea027c15500f201f403b807b01861e043bf86bb0eb6032c00180b70a1a323427984ef0a42013c18b85ed1ebe060c2dc8b27118d013e05d80ad010a221c027888a816f055404280b6818702ec0aa80c30196000c06440cb80f201f447d850d191a13cc27788df121e23ba064c07900fa01ec64c85b311ea0e1c646862d21262352061c0bb00fa01ec3ad8003018616cc0298386818705540568085113a23ec48383170a1a184c39385bd047e2332027c51b009d02f618e887881770214451831d10f902de446831d10d10216042805580aa08ba056cf5d0b1d021604280b7122a32643c086fb017602b441b40bb99321e0437385b70162205a05bc085102e16d448a8c990f021b9c05885c7106d02c603b807b06320962056c87d00f201dc03d8313061a0af442a8cd305fa31149479155066e45fc12e8e54810b000c4854029805200c42bf8280810716fc3984081816245aa03fc1810ea6057a037c5c50bcd013e5e3802f21d2123a017ccb506e21324004802f189a32ac05680b7037200a409b8305027a1fb403087e0805f00bc00481e5196a0d8c24a84770436013c182402f996a0dcc1b1800900de00bc44d406f815a02e4136831b189a149a017cb9b001200bc03782dd1992002425b90651f0501be017800909920fac44f8304809f18bc85a402f8992093c16840098012006e26483ca8013006c00480bd01760afc31b8447003a0b8c65a401d86ce1a6200dc51b057e006c0048447003a11fc17982cf00fe021469784f90101007600d8009088e02f48ad8005057e240c1c08d2108ea0bcc697806e8037002433c82cf1a410026027800909922e6c15f8447003611e46808363005e3c1c00e80830aae0b2a017c651028100765cd80bd057e18dc2238f070b8e00ba00dc04f00122e6c31b84470cbe197400e400989922e6c05e82bf0c6e111c8ea801b0c2e1b1432f865d06e6002418d8c7b005d013e15f82d70b8e013c65a8637088e11d42534083888e020c21e404f863602f405d82bf0c6e111c2418133196a11d402780c31e0e1e5c21e8381006a07740ec82730b5220bc1b383f10eca01140518c871fbe054c70f8e191c22037483440c38ca2019c1a29288803b007403240bd857e33dc15f81d71e0e172c0f6831b068502ee26586370c8d00be2ac80ef003b00740df401b86c6185a004c4cd0266114c6958083058e3d744c58009010600c400d8029005e159c1df4083826618dc94884cd0062000c08b86ea8103008404280830102073c33b9010814f08342fa809680bb0d5c8dd8096807f2d4c18e8b928017000c005803f019601740de80bd0e62157405d8433014d02f601f88ad007e157405d80cb018602f40da8921149e2fd47c140bd8aba1f9c05d40a784b616e425c8be88017032c2568a2b017600fc06483710eae1134225800b017a12e405340bd8fd220f2053c8f1107900fe065805d037a02f451580bb007e029c25c87310b7a10cc5f540a7837a1cc42de8433132900fe05e8a2b0176030c05380cb00ba06f432a80cd09721114467803f12d503360668317172903364788061095a49cc05981e506322a8a05ec0cb018602f4256834f02ee166c05d83530289032e02e81bd172e000c4d485b70e622e5c00189a90a9616dc030863b08ae077c939893d061e2942061c0cd0196030c0de91710f261da400189a9008f011c88940cd8196030c2568d2f0dea382c1a7825501ee033405d8619004a1574005836b107903362568814819712b45cb8a2b102a02ea064cc1f097226d2061c4ad018606f40648519095a18ec42380cb0b1a26a2065c61900ba12b40de80610b6e152c8b8899920b61e640ef80cb19e2049434440cba4e606aa064c4ad0892382c2008f99069e02ec5e0855c81872e5c5158401017502f630c80248177028c25c844e814f306c25c89ae80bb12b405d805d014e030c258861d017a00941a7859b102102f62868c0a814f017405d80a7097214344d7850d037a187431f87930ed212d425c911303be008c2198984814f02ec289850d17ce02f426080a6817b10cc227405d817612b405e80c30a2614345f3805d1831030e28889f0817b02ec25684b9096a143453f80bd00ba10cc23340bd8a1a144c4c8405d80ba104c7cc844d040102ee256863b017a030c4998e0b0176032425a8c1f06ee144c5f540c988ce0ddc2ce40bb80c212b431d80bd018624cc705834f0dea013c22481b70ca2194c0de86190086))) (q (q (ReplayFast.packedGroup 6 0x61c39b810f0216007a031c0570092086c5cf405980ae01245cf821b00ae000c6148a3d15560784309801120ae2d7c1168c2c8093015c18e8b5e808b015c0028045000a00740018063009201ec03c803500220164073899b0b0a26ba02cc04900f601e4002803500fa003402c8b9c80fb00d4024807b00d6007419089d915f206c41aa84bd0f5501ee002801d14020c844ef4079800a007401a80030b42018e58683211731015e02b8079003a3f7403c80430f26007402b807b0022021403e8089229a09ec031852c8113298418e8a7280fb01f45ac408580f20afc00e805700f60bf49479273129e0bac0fc407980c2000c03c40638ca6015c03d861900c2010c00e879300c644ec13d808880af01ec30c805709c61f5c001872d2276270202bc0570022266202bc07b0006015a03dc07b043602142db8b5d063a2e7203dc07b00220c8c283808500861e4c3b4801d0122171c395808b0866022410490be8117008c3f189c0811300447678c0a810b11a45ac821b00fb0c745cc407b88d2018403ccb59064a2c32031c33509c5004603c8317062627bc591806316be048c00882310c562afa031c31300f22d6418b8b2306320184939806316b901e618b807908d207b41898b230cde2d7a03cc3190451018e02187930ed206f40ef911316b211a4530405786620a242df8a8c80a7006400e40218e76008201ec8a509a6014c02b8a7b0136088c01e8155173d015e00c8ba5170a134c50481e1011a05dc1a783b5170a2eac0bf81050a960ff2029c4d301da100413d8223007a2e7a022c01d241500e60f083c6806b001400e871a805b0a4c5d1402b928616ec4da40298a1a1c92012c4d9045d00360018b8b004a2e340158b910b2200a42e383c5159a010c3c98779005a077c0068155171e244c2db90f108de2ca2016c02b17220f1456680430f261da40018b8b004a2e342c89113171d00ae4b98003171600945c689fd0b2a00a42e38cab170e055404f8b89159a4b0c29181f7024e3f846c58f1e805300a400e920c8053000c0148aa7172100a65c58a6f0b7e00945c686f913f900960018b8b00a62e444fe8619004a29bc89d8b8e804b014c5c880031716009400e8060804b05545c485c700a62e440018b8b13fa167c8b887910f6218642f18b8f0b9e00948c3834f23f22e1a010c0350d35007e01a8670803b007c0ef801d000a471c01481ed08ce05540108699072a2884638802b16ee2ee405f8317169900ae01480210d3228841ca8155003a028c0158bb10e962eb2015c01d0146007c01481ed08ce00841ca8699144200140aa8c7103be066c2de8b6f062e04aa010c01d238e001401040298006471c00f81df003a001423384d108b2115c63e801d008a010c22b87930f3a152c3878081150900860488438803f19cc00e80050872024434c823f00450076044801d007218d400f802105d2423a010c54f0c6a0afc33c88f9215e11c43fb401f807218d415f8093003e19e43cb806300420b4402b82f7005233b200fc039005a024c31a801d057e0ba49268603069201e400f802a80f300e400e82e9249a0d243b2808b0c06182431a82bf00a1018e8068dfb0752405404582d2805b18d415f82ff005a193433c82d508d6155430740398072000c03140398006471c00e82bf06ce1a6485782ed0f2e00e48a282d68073007485782e905da471c1b38699057e00e4004844700a3474c16b40398eca3f941b386990f2e11cc395801f13e6008c6b68d29197600e200fc051003d015e3cb849508bd00ae3cb8005242e483c22f9163092a173418d401d8056015c00e91a700c70a1c3b24057803a0afc3b2805708ea0b5a02bc765003a0eac17f82bf00f21a6416b82ff09b618dc15f845f05464822015c3c3003b0eac17f801d0bf618dc31a800306ce1d9426d8395075d00761d5802b05fe007402b8567057e0bec1f080b9018e4ad42f788f280af07a42b38051057e0dac17d83e10172031c412828e803b00ac1d582ff003a014402b87af01321d9202bc2bf003a33b40288797178e0e02015c051057e000c015816116a2015c033402b80060eac16781e3057e00ac03e824503ca018c03d88bf105e0d146b6810707e2208c962823f0d4a3dfc35186db2326105c21784e1193a034c7d9407d80a2024c0f9407b800600ac15f81e50e5e35b4033887a8057014401589d503e6147c2e68e5a80f3000c1b3407589aa08ba031c063104900461818231002100f60b18233144100661f280191a5e104c41c890111a2056c371401980320dc46284007800e25f418e80aa800f001c03a8997000626dc10d8945007a07844d18eaf137a02ac4a283110b7a0a5c8e18cc280ef133489940758fa226c405581631d5a08fa027c595076500f64db8007128a07844cb8613137a152c18c8eaf0a260f1c4be800509a605dc3f3834f035a32c41fe876f007a1ae454086f4806b01d40278035065a003c04280bd006901d60018035063a21b201ac04f006a000c0de807500ee3cac4244077806a010c0274075806a013c0218060806b01dc3c987690e7e1de400180750fa201e464c804f00c24a3c084927303be07ec0488651119a16f4053803510e6237c0f9838708920b1203cc04f00f621b4192884901220bf40578fee80eb013c03a806110920c94436407580f201ec17e928f015e) (ReplayFast.packedGroup 6 0x14400e8119022e020421980850002026c01883910ed6178405780b5013900c6053861301121c843b186c30ea2013c72e834f042e00c42d68036816f48a43d7408185f21ebc33940518c6e002422382bf003a475430b865d00a1013e0538095016e020402780a4816f02dc28e831d00d9020628d8080816f029c28e80370b2a025402483b30a3600fa058c42f01610236057823e80eb011c0468048804b00140128075016e042494780aa816f00140128090816b10b4058407580ea04246908007016a001426984ed149e1134435818a816b042400287e7016a02da013c0050fce02d401380b7866617a201ad0131bf600d4806407d872e01f201ac3a5006901ae03580348167168401a40b189ba0f7a008c515002102be328801080b3016400240ad89a602ca00cc243003102460888006811302242898090811302242198099800a020e00e8082812302440448099064a01c4433801c8123144c024408981121f4404840ab80be02a6192803e80c7176c2f14057853e201c003402f82aa0042000c05700020c74031400b801600ba029c00b00a500f6005803c8033002c00c40078016001a053c00b02b1029600584148147002c0e5409f80160a9204dc00b0799026600585fe812b002c25540938016091a048c00b0415022e005826e8113002c5484085801628c2041c00b2415020600590ee80ff002c472407d8016131203dc00b161501e60058b5680ef002c595407380162f92038c00b15e901be0058bec80db002c5c2406380162eaa030c00b15b1017e0058b0080bb002c54f405b801629ea02bc00b16d501260058b44808f002c534404380162b1a01fc00b169d00ee0058a54806f002c4fb40318016274a016c00b141100ae00589e48003086c001800b148e00145b58ab7065a00bc0f0802b02b237b43b886e7064a2c6493981fb251e0bf405786810502046c4a7800108662ff4046839d1d0a07246ae402b8016245c37e800b009100a62248010804700c402d8a0c801f49cc9478f2705e1002e001800f0056002c0168433004628340148037015100a601481bd08662abc3968730806f00b4005843300460a04754802d001610cc0118281006e22540b74037805a002c2198023141a0a041f480c502d100ae01680291241002e0168029124200ac00581bd00521cc401b84608057002c01681bd139e45c43c9873f005200ac25f83dd002200de08a800e801700b401480371242002c021891100ad002e00581bd244a00a401d8460806f00b40de800b00521a4431e87910e9200dc4ce88dd139e300457d88650e62004401dc7d1077100de0de802900161a4431e87930e7e06f40148511006e0c64398802b0b76210460f4037954221044a1402d8436171c669802d001e008c66980110c3200a4219803700da2d2a01bccd300221864014831d001a19044bc402d805222b400881bd0076077c00780370e5a1cc40168046806f45c43c887b10f321b5c014823f006e089c14c806f0b9e1edc8c3852100ee00fa016c029063a00b202bc31d0759011e0ff8b6280872d8c2dd8a62807700ec0018029140500ee0018029001e06f452091710f261e5401d821b139900ee2dd80290c220c6401d8ecf143e10cc514402980ba018404880430f261da402f802303be444c3ca8057008e112400880290c2228cc11b404780c2015c01485bd0122010c3c98769001e017c01181df02d61592014c0610122017c01181df00861e4c3b491130052011c10d8b82808f017c1b480a522e21e4c3b4805f008d015e030802900ba015c03185bd00861e543088155002222dc931406380ba015c006805f06f1015e014805f00ba018c04880430f261da40ef80570c320dbc30c802902aa004418e806d8c8202aa031c02300bf0184048839480bb086c014c02900c2156c488405985fa293c285402980c2283c00780590866134c01181df00ba010c3c98769012218442b2834f1c1600a4008405d8ab62aba02cc06100861e74387879300ba0164040806d0a220c744f6405980c2017402c8511063a297202cc05d00861e4c507861100b21c9202ec0430f261844006851100ba295c36a928c80bb0244507808280b316dc18e8a6680af16f4103402f80b2015c008901d174a00145b2800702c6133402f80050c6e0afc94782fd24e607ec8aa8f57196e3684017814b0dfe3c2202cc05716ca40745d28c210f6a0174589928f05fa001c08480110a1a0c4c0b191551eb201fc50d8f09028e368202bc05700b2025202ec32516c9016680e8ba5251e0bf4939805912a60bc202cd01d174a07ec93982fd251e0afc328890d0a2a200c0e68f2711ce0dec829807280af40745d281150009012658c832516d5003e00e800e805f00bc22387ae801f00140074045869e0d4c0bb803480430074038401f86aa00d2008c011154e0112008c057008a007c00885ff0866082a00fc057000630a42db8c2c8023015c0248b9f147a000c61480450022016414c806315560a6c150801f19e22fca00fca3d03c2001c480801f0b2a17ac2f481590cbe17742ed8c2d026a12b42698c671819007e0468a3d03c223fc1cb801f181a0d5c08887bb07fe01743b785f50d720ff40c38419035e008421d401f811a28f40f088ff12020e5c3f38177035a0d3c4d98c2d0f760ffc28181bb0ede10641e986b90876)) (q (ReplayFast.packedGroup 5 0x45ac05181868023003c006831d0091003e003800d0022003c0028007007a01da008c00500b6002c006806d0b7a001c044808b005a011400b4009800e002418e8078801f00740268a20801b00140038433010500160038009000a006400682fd0436003a006c0070436001400c8433002a02b401980271ece05da003c011001a086c0038005099a000c12781f8800f0044001800b001a086c011801b000e02240fc8607057608fc021835700020b6c312854b006a12cc16f401b8022008c001800b001a009410d802b00f6001c04481f91a760aec39e801b003d00ae006821b000600440074023801a0014001821b00fe02a402f927303f6008c3af828100b2024c7f68d05047e01cc1c291ad1fd20fcc7f54011801a0bf4055803f001a001c012802b000200dc01c803b0022197c0208043864a0122020c0030016143c1ab8035024e12cc69d84650e8e148435690870a8100d619280788023000c005800d004a00d433085e30022173c02183570081010e005854b010e1d0c3ba85ab07aa0106020806e807702bc85f80b100cd00e600680050b8a08fc0318454806f003400080030016009417e821b0076027c51f885700e200e411f402b8006002c0068025000e0bf410d80a70a9200dc01d802b00f628fc2ca8ded08161dbc038874500a634ea01bc0a70006002c17e821b00020c9401b404189660bd4432403f801a028400240378086011c020803680731afc91486a4803f185422086230ce9003601a8039009e002c44c800d007e022404a87270e8a01441a7801f06ae0124048802f1a7e12b4461851d22662eec21691f918ad014601a87270e8a00fc0488087005d003601c804f1132014402b8095006a022402e831d0019017643a81630e4e1d1435c801d009e002c122844301220d840438097030a1e1c0d680cf06b2023c256868d0e2201f40d88ca700d9015e192831d00c101460178038809f03040278fdd0039013e2e3804e8073014401c808b0006002c044914d0e0e015c052405180ba00e6028805b0072022c03b8001045a022415c823880a714240464039806a0294044808b0006002c44c803900a601b402d8357002f078400b4053806a022c044800311320294005805300bb0c7402340538cb21b9c18e80751a6500e6039805d00720032028c0030015013e0f381ed00ca01a201ac0030063002c2db80008037152c0004017802e0002004c01b0cca000c0058031016600240158005064200b2018c01b0cca0024002830500690026004803104860072018c053001318dc004844700a2046404080b724e6002c00484470c6e014408c80810116111c0048637057e) (q (ReplayFast.packedGroup 2 0x2002c62f0001000e000906d000e0014079801300d6000c40580b31bf5001e02a8000800b471c000c0030016184c0078005012a00c40448721213e001c00480110a4623840004007800e00340178084800f00bc0038029001e0264006800b0c260014044808b0cb21c3c35d84ed0fce04240d6831d008e) (ReplayFast.packedGroup 1 0x1000e0f2c000c001000a000a000c0010005001600280208003012c000400789b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31168 : (runProg 6 (evenMask 217) (s31168,get4 s31168 0) p31168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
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
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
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
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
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
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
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
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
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
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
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
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31168 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4148 u84 84),(R Z7728 u116 116),(R u1 Z4 1)⟩,⟨Z943,(R Z5119 u84 84),Z943,Z943⟩,⟨Z1956,Z5755,Z1956,Z1956⟩,⟨(R u121 Z2957 121),(R (R Z6858 u68 68) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4422,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5252,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u122 122),Z6100,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3353,(R Z6969 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,Z5471,Z1427,Z1427⟩,⟨Z2345,Z6448,Z2345,Z2345⟩,⟨Z3610,(R Z7170 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u14 Z675 14),(R Z4839 u76 76),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1761,Z5603,Z1761,Z1761⟩,⟨Z2637,(R Z6745 u68 68),Z2637,Z2637⟩,⟨Z3809,(R Z7466 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4203,(R (R Z7801 u99 99) u116 116),(R u65 Z24 65)⟩,⟨Z989,(R Z5143 u84 84),Z989,Z989⟩,⟨(R u7 Z1990 7),Z5805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6878 u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4462,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1194,Z5279,Z1194,Z1194⟩,⟨(R Z2236 u99 99),(R Z6208 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3424,(R Z7034 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z496,(R (R Z4756 u76 76) u84 84),Z496,Z496⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5512 u93 93),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2401,(R Z6604 u99 99),Z2401,Z2401⟩,⟨Z3651,(R Z7253 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4864 u76 76) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1823,Z5638,Z1823,Z1823⟩,⟨Z2682,(R (R Z6769 u28 28) u68 68),Z2682,Z2682⟩,⟨Z3868,(R Z7512 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4332,(R (R Z7844 u104 104) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5179 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),Z5942,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6898,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4508,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5425 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2262,Z6280,Z2262,Z2262⟩,⟨Z3472,(R Z7063 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z547,(R Z4776 u76 76),Z547,Z547⟩,⟨(R u1 Z1663 1),(R Z5536 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z6680 u104 104),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3710,Z7308,Z3710,Z3710⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5059 u84 84) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1842,(R Z5668 u117 117),Z1842,Z1842⟩,⟨(R u62 Z2792 62),(R Z6794 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z3983 u76 76),(R Z7578 u28 28),(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨Z155,(R Z4380 u93 93),Z155,Z155⟩,⟨Z1108,(R Z5227 u93 93),Z1108,Z1108⟩,⟨Z2157,(R Z6016 u68 68),Z2157,Z2157⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6933,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4576 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u31 Z1359 31),Z5446,(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2299,(R Z6364 u28 28),Z2299,Z2299⟩,⟨Z3528,Z7104,Z3528,Z3528⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4816 u76 76) u93 93),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1739,(R Z5572 u93 93),Z1739,Z1739⟩,⟨Z2582,(R (R Z6724 u68 68) u99 99),Z2582,Z2582⟩,⟨Z3756,(R Z7393 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z877,(R Z5096 u84 84),Z877,Z877⟩,⟨Z1897,Z5712,Z1897,Z1897⟩,⟨(R u120 Z2908 120),(R (R Z6819 u28 28) u68 68),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4028 u76 76),(R Z7630 u116 116),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4156 u84 84),(R (R Z7746 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R Z5125 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z5762,Z1968,Z1968⟩,⟨(R u121 Z2961 121),(R (R Z6863 u68 68) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z262 14),Z4434,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u7 Z1148 7),Z5258,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,Z6120,Z2200,Z2200⟩,⟨Z3372,Z6978,Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z4680 u117 117),Z440,Z440⟩,⟨(R u31 Z1459 31),(R Z5477 u117 117),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u62 Z2354 62),(R Z6468 u99 99),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3616,(R Z7178 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z4844 u76 76),Z705,Z705⟩,⟨Z1768,Z5609,Z1768,Z1768⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6752 u68 68),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3833,(R (R Z7481 u104 104) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4212,(R Z7813 u116 116),(R u65 Z28 65)⟩,⟨Z1023,(R Z5151 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5826,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6885,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4472,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u56 56),(R Z5288 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2240 u99 99),(R Z6228 u116 116),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3430,Z7042,Z3430,Z3430⟩⟩,⟨⟨Z514,(R (R Z4760 u76 76) u84 84),Z514,Z514⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5517 u93 93) u117 117),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u112 Z2428 112),Z6628,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3671,(R Z7267 u104 104),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z749 71),(R Z4871 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z5645,Z1827,Z1827⟩,⟨Z2738,(R (R Z6774 u68 68) u104 104),Z2738,Z2738⟩,⟨Z3876,(R (R Z7529 u28 28) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4347,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1078,(R Z5208 u93 93),Z1078,Z1078⟩,⟨(R u121 Z2115 121),(R Z5968 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6903,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4532,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1316 90),Z5431,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2270,Z6296,Z2270,Z2270⟩,⟨Z3498,Z7070,Z3498,Z3498⟩⟩,⟨⟨Z553,(R Z4800 u76 76),Z553,Z553⟩,⟨(R u65 Z1695 65),(R Z5543 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6708,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R Z7325 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z830 1),(R Z5063 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),Z5675,(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u126 Z2815 126),(R Z6803 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R (R Z3994 u76 76) u93 93),(R Z7591 u28 28),(R (R Z3994 u76 76) u93 93),(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z160,(R Z4391 u93 93),Z160,Z160⟩,⟨Z1118,(R Z5233 u93 93),Z1118,Z1118⟩,⟨Z2162,Z6032,Z2162,Z2162⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6940,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,Z4602,Z387,Z387⟩,⟨Z1375,Z5452,Z1375,Z1375⟩,⟨Z2313,Z6392,Z2313,Z2313⟩,⟨Z3545,(R Z7126 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4821 u76 76) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1744,(R Z5579 u93 93),Z1744,Z1744⟩,⟨Z2605,(R (R Z6729 u68 68) u116 116),Z2605,Z2605⟩,⟨Z3776,(R Z7409 u116 116),Z3776,Z3776⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5103 u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1920 u117 117),Z5719,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6826 u68 68),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7644 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4172 u84 84),(R (R Z7757 u28 28) u116 116),(R u1 Z16 1)⟩,⟨Z973,(R Z5130 u84 84),Z973,Z973⟩,⟨(R Z1974 u104 104),(R Z5775 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R (R Z6867 u68 68) u99 99) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z285,Z4446,Z285,Z285⟩,⟨(R u71 Z1165 71),Z5263,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2210,(R Z6152 u104 104),Z2210,Z2210⟩,⟨Z3382,(R Z6993 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z453 14),Z4703,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u62 Z1509 62),(R Z5495 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6488 u116 116),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3620,Z7198,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R Z4851 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1789,Z5615,Z1789,Z1789⟩,⟨Z2668,(R (R Z6757 u68 68) u99 99),Z2668,Z2668⟩,⟨Z3858,(R Z7491 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4232,(R Z7822 u99 99),(R u65 Z32 65)⟩,⟨Z1041,(R Z5157 u84 84),Z1041,Z1041⟩,⟨(R u71 Z2023 71),(R Z5858 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6889,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4482,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z5301,Z1222,Z1222⟩,⟨Z2245,Z6244,Z2245,Z2245⟩,⟨Z3446,Z7049,Z3446,Z3446⟩⟩,⟨⟨Z531,(R (R Z4766 u76 76) u84 84),Z531,Z531⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5523 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u112 Z2434 112),(R Z6644 u99 99),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3677,(R Z7290 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u14 Z770 14),(R Z4881 u76 76),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1831,Z5655,Z1831,Z1831⟩,⟨(R Z2744 u61 61),(R Z6781 u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3880,(R Z7562 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4356 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z5216,Z1088,Z1088⟩,⟨(R u121 Z2123 121),(R Z5980 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6918,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5435,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2276,(R Z6324 u99 99),Z2276,Z2276⟩,⟨Z3505,Z7076,Z3505,Z3505⟩⟩,⟨⟨Z561,(R Z4804 u76 76),Z561,Z561⟩,⟨Z1723,(R Z5551 u93 93),Z1723,Z1723⟩,⟨(R u121 Z2541 121),(R Z6715 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,Z7332,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5069 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,Z5693,Z1876,Z1876⟩,⟨(R u63 Z2836 63),(R (R Z6808 u28 28) u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4002 u76 76),(R (R Z7595 u28 28) u116 116),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨Z164,(R Z4402 u93 93),Z164,Z164⟩,⟨(R Z1126 u94 94),Z5238,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z404 1),(R Z4608 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1388 u95 95),Z5458,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2320 u61 61),Z6408,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3572,(R Z7147 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z651 u93 93),(R Z4827 u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1752,Z5589,Z1752,Z1752⟩,⟨(R Z2611 u122 122),(R Z6735 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3783,Z7420,Z3783,Z3783⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5109 u84 84) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1924,(R Z5728 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4131 u84 84),Z7663,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4184 u84 84),(R (R Z7768 u28 28) u116 116),(R u65 Z20 65)⟩,⟨Z980,(R Z5136 u84 84),Z980,Z980⟩,⟨(R u7 Z1981 7),Z5790,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6872 u68 68) u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z296,Z4452,Z296,Z296⟩,⟨Z1182,Z5269,Z1182,Z1182⟩,⟨Z2222,Z6184,Z2222,Z2222⟩,⟨Z3388,(R (R Z6999 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4751 u76 76) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5504 u117 117),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u126 Z2382 126),(R Z6516 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3644,(R Z7213 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4859 u76 76),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1819,Z5626,Z1819,Z1819⟩,⟨Z2675,(R Z6761 u68 68),Z2675,Z2675⟩,⟨Z3862,(R Z7499 u116 116),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4248,(R (R Z7828 u99 99) u116 116),(R u1 Z36 1)⟩,⟨Z1049,(R Z5167 u84 84),Z1049,Z1049⟩,⟨(R (R Z2054 u48 48) u56 56),Z5898,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R Z3069 u127 127),(R Z6894 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4496,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5418 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2252,Z6264,Z2252,Z2252⟩,⟨Z3456,Z7055,Z3456,Z3456⟩⟩,⟨⟨(R Z541 u76 76),(R Z4772 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z5528 u93 93) u117 117),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u112 Z2487 112),Z6660,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3692,(R Z7300 u99 99),Z3692,Z3692⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z4894 u76 76) u117 117),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1835,Z5661,Z1835,Z1835⟩,⟨(R u62 Z2780 62),(R Z6789 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨(R Z3895 u76 76),Z7572,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1101,(R Z5223 u93 93),Z1101,Z1101⟩,⟨Z2131,(R Z6000 u68 68),Z2131,Z2131⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6925 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4570,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5441,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u112 Z2285 112),Z6348,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3519,Z7096,Z3519,Z3519⟩⟩,⟨⟨Z599,(R Z4811 u76 76),Z599,Z599⟩,⟨Z1732,(R Z5560 u93 93),Z1732,Z1732⟩,⟨(R Z2556 u117 117),(R Z6719 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3738,(R Z7359 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z853 65),(R Z5090 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z5700,Z1888,Z1888⟩,⟨(R Z2848 u56 56),(R Z6815 u68 68),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R Z4014 u76 76),(R Z7614 u99 99),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4407 u93 93) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u122 122),(R Z6076 u99 99),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3328,(R Z6961 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),Z4631,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1392 u95 95),Z5465,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2334,Z6428,Z2334,Z2334⟩,⟨Z3595,(R (R Z7156 u99 99) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u14 Z657 14),(R Z4832 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1756,Z5598,Z1756,Z1756⟩,⟨Z2620,(R (R Z6741 u68 68) u99 99),Z2620,Z2620⟩,⟨Z3803,(R Z7450 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z938,(R Z5115 u84 84),Z938,Z938⟩,⟨Z1936,(R Z5743 u117 117),Z1936,Z1936⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6845 u28 28) u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4139 u84 84),(R Z7683 u116 116),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4150 u84 84),(R (R Z7741 u28 28) u99 99),(R u1 Z5 1)⟩,⟨Z958,(R Z5121 u84 84),Z958,Z958⟩,⟨Z1957,Z5756,Z1957,Z1957⟩,⟨(R u121 Z2958 121),(R Z6859 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4427,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5253,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2189,Z6104,Z2189,Z2189⟩,⟨Z3355,Z6971,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),Z4675,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1433 90),Z5473,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2346,Z6452,Z2346,Z2346⟩,⟨Z3611,Z7173,Z3611,Z3611⟩⟩,⟨⟨(R u14 Z676 14),(R Z4840 u76 76),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1762,(R Z5604 u117 117),Z1762,Z1762⟩,⟨Z2652,(R (R Z6746 u68 68) u116 116),Z2652,Z2652⟩,⟨Z3823,(R (R Z7469 u99 99) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4204,(R Z7808 u104 104),(R u65 Z25 65)⟩,⟨(R Z992 u28 28),(R (R Z5144 u84 84) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1992 7),(R Z5807 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6879 u68 68) u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4463,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1203,(R Z5281 u117 117),Z1203,Z1203⟩,⟨(R Z2237 u99 99),Z6212,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3425,Z7037,Z3425,Z3425⟩⟩,⟨⟨Z499,(R (R Z4757 u76 76) u84 84),Z499,Z499⟩,⟨(R u31 Z1565 31),(R Z5513 u93 93),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨(R u63 Z2413 63),(R Z6612 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3656,(R Z7254 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z740 71),(R Z4866 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,(R Z5639 u117 117),Z1824,Z1824⟩,⟨Z2686,(R Z6771 u68 68),Z2686,Z2686⟩,⟨Z3873,Z7518,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4334,(R (R Z7846 u104 104) u116 116),(R u1 Z41 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5181 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5956 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6899 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4516,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5426 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2264 u48 48),Z6284,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3477,Z7064,Z3477,Z3477⟩⟩,⟨⟨Z548,(R Z4778 u76 76),Z548,Z548⟩,⟨(R u1 Z1672 1),(R (R Z5538 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R Z6684 u104 104) u116 116),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3712,Z7309,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z825 1),(R Z5060 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1844,Z5670,Z1844,Z1844⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6795 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨(R Z3984 u76 76),(R Z7586 u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨Z156,(R Z4382 u93 93),Z156,Z156⟩,⟨Z1112,(R Z5229 u93 93),Z1112,Z1112⟩,⟨Z2159,(R Z6020 u68 68),Z2159,Z2159⟩,⟨(R u63 (R u31 Z3229 31) 63),Z6934,(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4582,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),Z5448,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2304,(R Z6376 u99 99),Z2304,Z2304⟩,⟨Z3530,(R Z7105 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4817 u76 76) u93 93),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1740,(R (R Z5573 u93 93) u117 117),Z1740,Z1740⟩,⟨Z2585,(R Z6725 u68 68),Z2585,Z2585⟩,⟨Z3757,(R Z7395 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5098 u84 84) u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1898,(R Z5713 u117 117),Z1898,Z1898⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6821 u68 68),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z4030 u76 76),(R Z7633 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4160 u84 84),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R Z5127 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1971 u104 104),(R Z5764 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2962 121),(R (R (R Z6864 u68 68) u99 99) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z265 14),Z4435,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5259,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2206,Z6124,Z2206,Z2206⟩,⟨Z3373,(R Z6980 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u14 Z441 14),Z4687,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨(R u31 Z1461 31),Z5479,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u62 Z2356 62),Z6472,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3617,Z7185,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4845 u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,Z5611,Z1773,Z1773⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6753 u68 68),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3835,(R Z7486 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4215,(R (R Z7818 u99 99) u104 104),(R u65 Z29 65)⟩,⟨Z1028,(R Z5152 u84 84),Z1028,Z1028⟩,⟨(R u7 Z1997 7),(R Z5828 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6886,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4474,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5290,Z1210,Z1210⟩,⟨(R Z2241 u99 99),Z6232,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3437,(R Z7043 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z515,(R (R Z4762 u76 76) u84 84),Z515,Z515⟩,⟨(R u31 Z1574 31),(R Z5519 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u112 Z2429 112),(R Z6632 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3672,(R (R Z7273 u99 99) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4872 u76 76) u117 117),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1828,(R Z5648 u117 117),Z1828,Z1828⟩,⟨(R Z2740 u61 61),(R Z6776 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3877,Z7542,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4348,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z5969 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6904,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z334,Z4535,Z334,Z334⟩,⟨(R u90 Z1317 90),Z5432,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2271,Z6300,Z2271,Z2271⟩,⟨Z3500,Z7071,Z3500,Z3500⟩⟩,⟨⟨Z555,(R Z4801 u76 76),Z555,Z555⟩,⟨(R u65 Z1703 65),(R Z5545 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),(R Z6712 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3719,Z7326,Z3719,Z3719⟩⟩,⟨⟨Z833,(R Z5065 u84 84),Z833,Z833⟩,⟨(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R Z5676 u117 117),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116),(R (R (R (R Z1869 u68 68) u99 99) u104 104) u116 116)⟩,⟨(R u126 Z2816 126),(R (R Z6804 u68 68) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3996 u76 76) u93 93),(R (R Z7592 u28 28) u104 104),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨Z161,(R Z4392 u93 93),Z161,Z161⟩,⟨Z1121,Z5235,Z1121,Z1121⟩,⟨Z2164,Z6036,Z2164,Z2164⟩,⟨Z3317,Z6942,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z389 1),Z4603,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,Z5454,Z1376,Z1376⟩,⟨(R Z2316 u61 61),(R Z6396 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3546,(R Z7133 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1746,(R (R Z5582 u93 93) u117 117),Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6731 u68 68),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3778,Z7411,Z3778,Z3778⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5104 u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1921 u117 117),(R Z5721 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z6829 u28 28) u68 68),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z4042 u76 76),(R Z7646 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4176 u84 84) u117 117),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z17 1)⟩,⟨Z974,(R Z5132 u84 84),Z974,Z974⟩,⟨Z1975,Z5777,Z1975,Z1975⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6868 u68 68) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z289,Z4447,Z289,Z289⟩,⟨(R u71 Z1167 71),(R Z5264 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2212,Z6172,Z2212,Z2212⟩,⟨Z3384,(R Z6995 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u14 Z458 14),Z4704,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5497,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6492,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3632,(R Z7200 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z716 7),(R Z4853 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,Z5619,Z1790,Z1790⟩,⟨Z2669,(R Z6758 u68 68),Z2669,Z2669⟩,⟨Z3859,(R Z7494 u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4235,(R (R Z7823 u99 99) u104 104),(R u65 Z33 65)⟩,⟨Z1044,(R Z5160 u84 84),Z1044,Z1044⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5864 u117 117),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z3058 121),Z6890,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4490,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),(R Z5303 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2246,Z6248,Z2246,Z2246⟩,⟨Z3451,(R Z7051 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z535,(R Z4769 u76 76),Z535,Z535⟩,⟨Z1649,(R Z5524 u93 93),Z1649,Z1649⟩,⟨(R Z2453 u127 127),(R (R Z6648 u99 99) u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3689,Z7293,Z3689,Z3689⟩⟩,⟨⟨(R Z783 u48 48),(R Z4889 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1832,Z5657,Z1832,Z1832⟩,⟨(R Z2745 u61 61),(R Z6782 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3881,Z7567,Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z88,Z4362,Z88,Z88⟩,⟨Z1097,(R Z5218 u117 117),Z1097,Z1097⟩,⟨(R u121 Z2125 121),(R Z5984 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3191 62),Z6919,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4554,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5437,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u112 Z2279 112),Z6328,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3506,Z7078,Z3506,Z3506⟩⟩,⟨⟨Z564,(R Z4805 u76 76),Z564,Z564⟩,⟨Z1724,(R Z5553 u93 93),Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z6716 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R Z7333 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z847 65),(R Z5071 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,(R Z5694 u117 117),Z1877,Z1877⟩,⟨(R u63 Z2839 63),(R (R Z6811 u68 68) u99 99),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4006 u76 76),(R Z7596 u28 28),(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨Z166,(R Z4403 u93 93),Z166,Z166⟩,⟨(R Z1127 u94 94),Z5239,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,Z6056,Z2173,Z2173⟩,⟨Z3322,Z6955,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),Z4614,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1389 u95 95),(R Z5460 u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2321 u61 61),(R Z6412 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3574,Z7148,Z3574,Z3574⟩⟩,⟨⟨(R u14 Z653 14),(R Z4828 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1753,Z5592,Z1753,Z1753⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6737 u68 68),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3784,(R Z7421 u116 116),Z3784,Z3784⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5110 u84 84) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1925,Z5730,Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4132 u84 84),(R Z7665 u116 116),(R Z4132 u84 84),(R Z4132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4195,(R (R Z7798 u99 99) u104 104),(R u65 Z21 65)⟩,⟨Z982,(R Z5138 u84 84),Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z5792 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R (R Z6874 u68 68) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4454 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1183,Z5271,Z1183,Z1183⟩,⟨Z2225,Z6188,Z2225,Z2225⟩,⟨Z3390,Z7024,Z3390,Z3390⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4753 u76 76) u84 84),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u31 Z1554 31),(R Z5509 u93 93),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6524,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3645,Z7215,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z723 7),(R Z4860 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1820,Z5627,Z1820,Z1820⟩,⟨Z2676,(R (R Z6762 u68 68) u116 116),Z2676,Z2676⟩,⟨Z3863,Z7501,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u93 93),(R (R Z7830 u99 99) u116 116),(R u1 Z37 1)⟩,⟨(R Z1070 u93 93),(R (R Z5168 u84 84) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5926 u99 99),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4498 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,(R Z5419 u93 93),Z1235,Z1235⟩,⟨Z2256,(R Z6268 u99 99),Z2256,Z2256⟩,⟨Z3458,Z7056,Z3458,Z3458⟩⟩,⟨⟨(R Z543 u76 76),(R Z4773 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5530 u93 93),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u112 Z2493 112),Z6664,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3696,Z7301,Z3696,Z3696⟩⟩,⟨⟨Z811,(R Z4896 u76 76),Z811,Z811⟩,⟨Z1836,Z5663,Z1836,Z1836⟩,⟨(R u62 Z2781 62),(R Z6790 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3914,Z7575,Z3914,Z3914⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4372 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1102,(R Z5224 u93 93),Z1102,Z1102⟩,⟨Z2136,(R (R Z6004 u68 68) u99 99),Z2136,Z2136⟩,⟨(R u126 Z3197 126),Z6926,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4571,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z5443,Z1341,Z1341⟩,⟨(R Z2292 u76 76),Z6352,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3521,(R Z7097 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4813 u76 76) u93 93),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1734,(R Z5561 u93 93),Z1734,Z1734⟩,⟨Z2560,(R Z6720 u68 68),Z2560,Z2560⟩,⟨Z3739,(R (R Z7360 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z854 65),(R Z5091 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5703 u117 117),Z1893,Z1893⟩,⟨(R u120 Z2857 120),(R (R Z6816 u68 68) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4020 u76 76),Z7622,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5245,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u122 122),Z6080,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3337,(R Z6964 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),(R Z4635 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1393 u95 95),Z5467,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2336,(R Z6432 u104 104),Z2336,Z2336⟩,⟨Z3596,(R Z7158 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4834 u76 76) u117 117),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1758,Z5599,Z1758,Z1758⟩,⟨Z2623,(R Z6742 u68 68),Z2623,Z2623⟩,⟨Z3805,(R (R Z7451 u28 28) u116 116),Z3805,Z3805⟩⟩,⟨⟨Z940,(R Z5116 u84 84),Z940,Z940⟩,⟨Z1937,Z5745,Z1937,Z1937⟩,⟨(R u121 Z2954 121),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4140 u84 84),(R (R Z7695 u28 28) u116 116),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4152 u84 84),(R Z7742 u28 28),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5122 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1959,(R Z5757 u117 117),Z1959,Z1959⟩,⟨(R u121 Z2959 121),(R Z6860 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4430,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5254 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2194,Z6108,Z2194,Z2194⟩,⟨Z3357,(R Z6972 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),Z4676,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5475,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2347,(R Z6456 u28 28),Z2347,Z2347⟩,⟨Z3613,Z7175,Z3613,Z3613⟩⟩,⟨⟨(R u14 Z677 14),(R Z4841 u76 76),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1763,Z5606,Z1763,Z1763⟩,⟨Z2657,(R Z6749 u68 68),Z2657,Z2657⟩,⟨Z3825,(R (R Z7472 u99 99) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4206,(R Z7809 u104 104),(R u65 Z26 65)⟩,⟨(R Z994 u28 28),(R Z5146 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1993 7),Z5809,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6881 u68 68) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4464,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u56 56),Z5283,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2238,(R Z6216 u104 104),Z2238,Z2238⟩,⟨Z3427,Z7038,Z3427,Z3427⟩⟩,⟨⟨Z500,(R (R Z4758 u76 76) u84 84),Z500,Z500⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5515 u93 93),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u63 Z2415 63),Z6616,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3663,(R (R Z7255 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R Z4868 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,Z5641,Z1825,Z1825⟩,⟨Z2729,(R (R Z6772 u68 68) u99 99),Z2729,Z2729⟩,⟨Z3874,(R Z7520 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4336,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5185 u84 84),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R Z5960 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,Z6900,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z331 71),Z4524,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u48 48),(R Z6288 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3488,Z7068,Z3488,Z3488⟩⟩,⟨⟨Z550,(R Z4782 u76 76),Z550,Z550⟩,⟨(R u65 Z1692 65),(R Z5540 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),(R Z6688 u104 104),(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,⟨Z3713,Z7320,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z827 1),(R Z5061 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z5672,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6796 u28 28) u68 68),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨(R Z3990 u76 76),(R Z7589 u28 28),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨Z158,(R Z4384 u93 93),Z158,Z158⟩,⟨Z1114,(R Z5230 u93 93),Z1114,Z1114⟩,⟨Z2160,(R (R Z6024 u68 68) u116 116),Z2160,Z2160⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z6936 u28 28),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u71 Z368 71),Z4584,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,Z5449,Z1369,Z1369⟩,⟨Z2308,Z6380,Z2308,Z2308⟩,⟨Z3531,Z7107,Z3531,Z3531⟩⟩,⟨⟨Z625,(R (R Z4818 u76 76) u93 93),Z625,Z625⟩,⟨Z1741,(R Z5575 u93 93),Z1741,Z1741⟩,⟨Z2586,(R (R Z6726 u68 68) u104 104),Z2586,Z2586⟩,⟨Z3763,Z7398,Z3763,Z3763⟩⟩,⟨⟨(R u90 Z895 90),(R Z5100 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1902,Z5715,Z1902,Z1902⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z6822 u68 68) u99 99),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R Z4031 u76 76),Z7639,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4168 u84 84),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u1 Z14 1)⟩,⟨Z969,(R Z5128 u84 84),Z969,Z969⟩,⟨(R Z1972 u104 104),Z5766,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2963 121),(R (R Z6865 u68 68) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4439,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1158 71),Z5260,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z6144 u99 99),Z2207,Z2207⟩,⟨Z3375,Z6988,Z3375,Z3375⟩⟩,⟨⟨(R u14 Z447 14),Z4688,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R Z1472 u61 61),Z5482,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6476 u104 104),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3618,Z7189,Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),(R Z4847 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,Z5612,Z1787,Z1787⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z6754 u28 28) u68 68),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3840,Z7489,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4219,(R Z7820 u99 99),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5153 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R Z5833 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6887,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4476,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),Z5298,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2242,Z6236,Z2242,Z2242⟩,⟨Z3439,(R Z7046 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z518,(R (R Z4763 u76 76) u84 84),Z518,Z518⟩,⟨Z1606,(R Z5521 u93 93),Z1606,Z1606⟩,⟨(R u112 Z2431 112),(R (R Z6636 u99 99) u104 104),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3674,(R (R Z7276 u99 99) u116 116),Z3674,Z3674⟩⟩,⟨⟨Z758,(R Z4874 u76 76),Z758,Z758⟩,⟨Z1829,Z5653,Z1829,Z1829⟩,⟨(R Z2741 u61 61),(R Z6779 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3878,(R Z7544 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4351,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1080,Z5210,Z1080,Z1080⟩,⟨(R u121 Z2119 121),(R Z5972 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6907 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4539 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1322 90),Z5433,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 Z2273 112),Z6304,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3501,(R Z7072 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z557,(R Z4802 u76 76),Z557,Z557⟩,⟨(R u65 Z1704 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z6713 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3722,(R Z7327 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z840 65),(R Z5067 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5678,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u126 Z2818 126),(R Z6806 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3998 u76 76),(R Z7593 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨Z162,(R Z4399 u93 93),Z162,Z162⟩,⟨(R Z1123 u94 94),Z5236,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2167,Z6040,Z2167,Z2167⟩,⟨Z3318,(R Z6944 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),Z4604,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5455,Z1377,Z1377⟩,⟨(R Z2318 u61 61),Z6400,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3547,(R Z7145 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4824 u76 76) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1749,Z5587,Z1749,Z1749⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6732 u68 68),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3780,Z7412,Z3780,Z3780⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z5105 u84 84) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1922 u117 117),Z5723,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2935 57),(R (R Z6832 u68 68) u99 99),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4044 u76 76),(R (R Z7647 u28 28) u104 104),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4182 u84 84),(R (R Z7764 u28 28) u116 116),(R u1 Z18 1)⟩,⟨Z976,(R Z5133 u84 84),Z976,Z976⟩,⟨(R Z1976 u104 104),Z5781,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6869 u68 68) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4448,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),Z5266,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2216,Z6176,Z2216,Z2216⟩,⟨Z3385,(R (R Z6996 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z464 u26 26),(R Z4715 u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1515 62),(R Z5499 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6508 u99 99),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3633,Z7202,Z3633,Z3633⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4855 u76 76) u117 117),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1791,(R Z5621 u117 117),Z1791,Z1791⟩,⟨Z2670,(R (R Z6759 u68 68) u104 104),Z2670,Z2670⟩,⟨Z3860,Z7495,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4240 u117 117),(R (R Z7824 u99 99) u104 104),(R u65 Z34 65)⟩,⟨Z1046,(R Z5163 u84 84),Z1046,Z1046⟩,⟨(R Z2052 u48 48),(R Z5874 u68 68),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3059 121),(R Z6891 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4492,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),Z5305,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2250,Z6252,Z2250,Z2250⟩,⟨Z3452,Z7053,Z3452,Z3452⟩⟩,⟨⟨Z538,(R (R Z4770 u76 76) u93 93),Z538,Z538⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5526 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u112 Z2481 112),(R Z6652 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3690,Z7294,Z3690,Z3690⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z4890 u76 76) u117 117),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1833,Z5658,Z1833,Z1833⟩,⟨Z2772,(R (R Z6783 u28 28) u68 68),Z2772,Z2772⟩,⟨Z3882,(R Z7568 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4363,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1098,Z5220,Z1098,Z1098⟩,⟨(R u121 Z2126 121),(R Z5988 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3192 62),Z6920,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z339 7),Z4567,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5438,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u112 Z2280 112),(R Z6332 u104 104),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3509,(R Z7080 u116 116),Z3509,Z3509⟩⟩,⟨⟨(R Z569 u28 28),(R Z4807 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1726,(R (R Z5555 u93 93) u117 117),Z1726,Z1726⟩,⟨(R u121 Z2547 121),(R Z6717 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,(R Z7356 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5088 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨(R u63 Z2842 63),(R Z6812 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4008 u76 76),(R Z7612 u99 99),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4404 u93 93),Z194,Z194⟩,⟨(R Z1128 u94 94),Z5241,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2177,Z6060,Z2177,Z2177⟩,⟨Z3323,(R Z6957 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z415 65),Z4627,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1390 u95 95),Z5462,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2325,Z6420,Z2325,Z2325⟩,⟨Z3589,(R (R Z7153 u99 99) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u14 Z654 14),(R Z4829 u76 76),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1754,(R Z5594 u117 117),Z1754,Z1754⟩,⟨Z2613,(R (R Z6738 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3789,(R Z7442 u116 116),Z3789,Z3789⟩⟩,⟨⟨Z917,(R (R (R Z5111 u84 84) u93 93) u117 117),Z917,Z917⟩,⟨Z1928,(R Z5739 u117 117),Z1928,Z1928⟩,⟨(R u57 Z2945 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z7672 u99 99),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4196,(R Z7799 u99 99),(R u65 Z22 65)⟩,⟨Z983,(R Z5140 u84 84),Z983,Z983⟩,⟨(R u7 Z1986 7),Z5794,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3021 57),(R (R Z6875 u68 68) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4455 u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1187,(R Z5273 u117 117),Z1187,Z1187⟩,⟨Z2228,Z6192,Z2228,Z2228⟩,⟨Z3413,(R Z7025 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z493,(R (R (R Z4754 u76 76) u84 84) u93 93),Z493,Z493⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5510 u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6532,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3647,(R Z7217 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R Z4862 u76 76),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1821,(R Z5628 u117 117),Z1821,Z1821⟩,⟨Z2680,(R Z6764 u68 68),Z2680,Z2680⟩,⟨Z3864,Z7508,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4322,(R Z7834 u104 104),(R u1 Z38 1)⟩,⟨(R Z1072 u117 117),(R Z5170 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5930,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R Z3092 u64 64),(R Z6896 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4500 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5422 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2257,Z6272,Z2257,Z2257⟩,⟨Z3469,(R Z7061 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R Z544 u76 76),(R Z4774 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5532 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z6668 u116 116),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3707,Z7303,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4899 u76 76) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,Z5666,Z1837,Z1837⟩,⟨(R u62 Z2789 62),(R (R Z6791 u68 68) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R (R Z3978 u76 76) u84 84),(R Z7576 u116 116),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4374 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5225 u93 93),Z1103,Z1103⟩,⟨Z2147,(R Z6008 u68 68),Z2147,Z2147⟩,⟨(R u126 Z3198 126),Z6928,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4572,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u31 Z1352 31),Z5444,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2295,Z6356,Z2295,Z2295⟩,⟨Z3522,(R Z7100 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4814 u76 76) u93 93),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1735,(R (R Z5562 u93 93) u117 117),Z1735,Z1735⟩,⟨Z2576,(R (R Z6721 u28 28) u68 68),Z2576,Z2576⟩,⟨Z3741,(R (R Z7378 u99 99) u104 104),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z856 65),(R Z5092 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5709,Z1894,Z1894⟩,⟨(R u120 Z2858 120),(R Z6817 u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4026 u76 76),(R (R Z7625 u104 104) u116 116),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5247,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R Z2186 u122 122),(R Z6084 u104 104),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3351,Z6965,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R Z4636 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1421 90),Z5468,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2342,Z6440,Z2342,Z2342⟩,⟨Z3608,(R Z7161 u116 116),Z3608,Z3608⟩⟩,⟨⟨(R u14 Z666 14),(R Z4836 u76 76),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1759,Z5600,Z1759,Z1759⟩,⟨Z2632,(R (R Z6743 u68 68) u104 104),Z2632,Z2632⟩,⟨Z3806,(R Z7461 u99 99),Z3806,Z3806⟩⟩,⟨⟨Z941,(R Z5117 u84 84),Z941,Z941⟩,⟨Z1949,(R Z5748 u117 117),Z1949,Z1949⟩,⟨(R u121 Z2955 121),(R (R Z6856 u68 68) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4142 u84 84),Z7708,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4154 u84 84),(R (R Z7743 u28 28) u104 104),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R Z5123 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1960,Z5759,Z1960,Z1960⟩,⟨(R u121 Z2960 121),(R (R Z6861 u68 68) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z247,Z4431,Z247,Z247⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5256,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2198,Z6112,Z2198,Z2198⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨Z436,(R Z4679 u117 117),Z436,Z436⟩,⟨(R u31 Z1450 31),Z5476,(R u31 Z1450 31),(R u31 Z1450 31)⟩,⟨Z2348,Z6464,Z2348,Z2348⟩,⟨Z3615,Z7176,Z3615,Z3615⟩⟩,⟨⟨(R u14 Z678 14),(R Z4843 u76 76),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1764,Z5608,Z1764,Z1764⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6751 u68 68),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3830,(R Z7477 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4210,(R (R Z7810 u104 104) u116 116),(R u65 Z27 65)⟩,⟨(R Z996 u28 28),(R Z5149 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1995 7),(R Z5812 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z6884,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4470,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),Z5286,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2239 u99 99),Z6224,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3428,Z7040,Z3428,Z3428⟩⟩,⟨⟨Z503,(R (R Z4759 u76 76) u84 84),Z503,Z503⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5516 u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R Z2423 u48 48),Z6620,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3670,(R Z7265 u99 99),Z3670,Z3670⟩⟩,⟨⟨(R u71 Z746 71),(R Z4870 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1826,(R Z5643 u117 117),Z1826,Z1826⟩,⟨Z2735,(R Z6773 u68 68),Z2735,Z2735⟩,⟨Z3875,(R Z7528 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4340,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R Z5188 u84 84) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2112 121),(R Z5964 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6901,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4531,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),(R Z5429 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2269 112),Z6292,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3489,Z7069,Z3489,Z3489⟩⟩,⟨⟨Z551,(R (R Z4799 u76 76) u93 93),Z551,Z551⟩,⟨(R u65 Z1694 65),(R Z5542 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z6704 u116 116),Z2507,Z2507⟩,⟨Z3715,(R Z7322 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z828 1),(R Z5062 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1866 u68 68) u99 99) u104 104),Z5674,(R (R (R Z1866 u68 68) u99 99) u104 104),(R (R (R Z1866 u68 68) u99 99) u104 104)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6800 u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z3991 u76 76),(R (R Z7590 u28 28) u99 99),(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4388 u93 93),Z159,Z159⟩,⟨Z1115,(R (R Z5231 u93 93) u117 117),Z1115,Z1115⟩,⟨Z2161,(R Z6028 u68 68),Z2161,Z2161⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z6939 u99 99),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4590,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1370,(R Z5450 u117 117),Z1370,Z1370⟩,⟨Z2310,(R Z6384 u104 104),Z2310,Z2310⟩,⟨Z3534,(R Z7116 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z638,(R (R Z4820 u76 76) u93 93),Z638,Z638⟩,⟨Z1743,(R (R Z5577 u93 93) u117 117),Z1743,Z1743⟩,⟨Z2596,(R Z6728 u68 68),Z2596,Z2596⟩,⟨Z3775,Z7399,Z3775,Z3775⟩⟩,⟨⟨Z897,(R (R Z5102 u84 84) u93 93),Z897,Z897⟩,⟨Z1919,Z5717,Z1919,Z1919⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6823 u68 68),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R Z4032 u76 76),(R Z7641 u116 116),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4171 u84 84),(R (R Z7754 u28 28) u104 104),(R u1 Z15 1)⟩,⟨Z971,(R Z5129 u84 84),Z971,Z971⟩,⟨(R Z1973 u104 104),Z5774,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6866 u68 68) u99 99),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z270,Z4440,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2209,Z6148,Z2209,Z2209⟩,⟨Z3380,(R Z6990 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u14 Z451 14),(R Z4695 u117 117),(R u14 Z451 14),(R u14 Z451 14)⟩,⟨(R u62 Z1504 62),Z5486,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2365 62),Z6484,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3619,(R Z7192 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4850 u76 76),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1788,(R Z5613 u117 117),Z1788,Z1788⟩,⟨(R Z2665 u99 99),(R Z6756 u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3854,Z7490,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4224,(R (R Z7821 u99 99) u116 116),(R u65 Z31 65)⟩,⟨Z1038,(R Z5155 u84 84),Z1038,Z1038⟩,⟨(R u71 Z2019 71),Z5855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3047 121),Z6888,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4478,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R Z5299 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2244,Z6240,Z2244,Z2244⟩,⟨Z3443,(R Z7048 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z519,(R (R (R Z4764 u76 76) u84 84) u117 117),Z519,Z519⟩,⟨(R u31 Z1614 31),(R Z5522 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u112 Z2432 112),(R Z6640 u99 99),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3675,(R Z7281 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u14 Z759 14),(R (R Z4879 u76 76) u117 117),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1830,Z5654,Z1830,Z1830⟩,⟨(R Z2743 u61 61),(R Z6780 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3879,(R (R Z7547 u99 99) u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4352,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z5211,Z1082,Z1082⟩,⟨(R u121 Z2121 121),(R Z5976 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6915 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4540 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1328 90),Z5434,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u112 Z2274 112),Z6308,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3503,(R Z7075 u99 99),Z3503,Z3503⟩⟩,⟨⟨Z559,(R Z4803 u76 76),Z559,Z559⟩,⟨Z1712,(R Z5549 u93 93),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z6714 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3725,Z7329,Z3725,Z3725⟩⟩,⟨⟨(R u65 Z843 65),(R Z5068 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨Z2825,(R Z6807 u68 68),Z2825,Z2825⟩,⟨(R Z3999 u76 76),(R Z7594 u28 28),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4400 u93 93),Z163,Z163⟩,⟨(R Z1124 u94 94),Z5237,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2169,Z6048,Z2169,Z2169⟩,⟨Z3319,Z6947,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z402 1),(R Z4607 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,Z5456,Z1381,Z1381⟩,⟨(R Z2319 u61 61),Z6404,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3550,Z7146,Z3550,Z3550⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4826 u76 76),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1750,Z5588,Z1750,Z1750⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6733 u68 68),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3782,(R Z7413 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z909,(R (R Z5107 u84 84) u93 93),Z909,Z909⟩,⟨(R Z1923 u117 117),Z5726,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2936 57),(R (R Z6837 u68 68) u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4124 u84 84),(R (R Z7650 u28 28) u116 116),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4183 u84 84),(R (R Z7766 u28 28) u116 116),(R u65 Z19 65)⟩,⟨Z977,(R (R Z5134 u84 84) u117 117),Z977,Z977⟩,⟨Z1977,(R Z5784 u117 117),Z1977,Z1977⟩,⟨Z3018,(R Z6871 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u78 78),Z4450,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1174 71),Z5268,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2219,Z6180,Z2219,Z2219⟩,⟨Z3386,(R Z6998 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u90 Z476 90),(R Z4716 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5501,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u126 Z2380 126),Z6512,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3642,Z7203,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z720 7),(R Z4857 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z5623,Z1818,Z1818⟩,⟨Z2674,(R Z6760 u68 68),Z2674,Z2674⟩,⟨Z3861,Z7498,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z35,Z4247,(R (R (R Z7825 u99 99) u104 104) u116 116),Z35⟩,⟨Z1047,(R Z5166 u84 84),Z1047,Z1047⟩,⟨(R Z2053 u56 56),Z5878,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3060 121),Z6893,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4495,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R Z5308 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2251,(R Z6256 u28 28),Z2251,Z2251⟩,⟨Z3454,Z7054,Z3454,Z3454⟩⟩,⟨⟨(R Z540 u76 76),(R Z4771 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z5527 u93 93),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u112 Z2484 112),(R Z6656 u104 104),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3691,Z7295,Z3691,Z3691⟩⟩,⟨⟨(R u112 Z804 112),(R Z4892 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1834,(R Z5659 u117 117),Z1834,Z1834⟩,⟨(R u62 Z2777 62),(R (R Z6786 u68 68) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3883,(R Z7571 u99 99),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1100,(R Z5222 u93 93),Z1100,Z1100⟩,⟨(R u121 Z2128 121),(R (R Z5992 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3193 62),Z6921,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4568,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5439 u117 117),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2282,(R Z6344 u116 116),Z2282,Z2282⟩,⟨Z3512,Z7095,Z3512,Z3512⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4809 u76 76) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1729,(R Z5557 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z6718 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,(R Z7358 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z851 65),(R Z5089 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R Z5698 u117 117),Z1885,Z1885⟩,⟨(R u63 Z2843 63),(R (R Z6813 u68 68) u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨(R Z4010 u76 76),(R (R Z7613 u99 99) u104 104),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4406 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5242,Z1129,Z1129⟩,⟨Z2180,(R Z6061 u28 28),Z2180,Z2180⟩,⟨Z3326,Z6959,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),Z4628,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,Z5464,Z1391,Z1391⟩,⟨Z2332,(R Z6424 u99 99),Z2332,Z2332⟩,⟨Z3591,(R Z7154 u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u14 Z656 14),(R Z4830 u76 76),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1755,Z5596,Z1755,Z1755⟩,⟨Z2619,(R Z6740 u68 68),Z2619,Z2619⟩,⟨Z3801,(R Z7449 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z926,(R (R Z5113 u84 84) u93 93),Z926,Z926⟩,⟨Z1931,Z5741,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4138 u84 84),(R Z7676 u116 116),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4200 u93 93),(R Z7800 u99 99),(R u65 Z23 65)⟩,⟨Z986,(R Z5142 u84 84),Z986,Z986⟩,⟨(R u7 Z1987 7),(R Z5803 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3022 57),(R (R (R Z6876 u68 68) u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4456 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨Z2234,(R Z6196 u28 28),Z2234,Z2234⟩,⟨Z3422,(R (R Z7029 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z494,(R (R Z4755 u76 76) u84 84),Z494,Z494⟩,⟨(R u31 Z1558 31),(R Z5511 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u126 Z2391 126),(R Z6560 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3649,(R Z7225 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z733 71),(R Z4863 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨Z2681,(R Z6767 u68 68),Z2681,Z2681⟩,⟨Z3866,(R Z7510 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4328,(R (R Z7835 u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5178 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2083,(R Z5934 u104 104),Z2083,Z2083⟩,⟨(R (R Z3093 u28 28) u64 64),Z6897,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4506,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5423 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2258,(R Z6276 u104 104),Z2258,Z2258⟩,⟨Z3471,Z7062,Z3471,Z3471⟩⟩,⟨⟨Z545,(R Z4775 u76 76),Z545,Z545⟩,⟨Z1659,(R Z5534 u93 93),Z1659,Z1659⟩,⟨(R (R u112 Z2503 112) u128 128),Z6672,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3708,(R Z7305 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u1 Z817 1),(R Z5058 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,Z5667,Z1838,Z1838⟩,⟨(R u62 Z2790 62),(R Z6793 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R (R Z3980 u76 76) u84 84),Z7577,(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4376 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5226 u93 93),Z1105,Z1105⟩,⟨Z2151,(R (R Z6012 u68 68) u104 104),Z2151,Z2151⟩,⟨(R u126 Z3207 126),Z6932,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4575 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 Z1358 31),Z5445,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2297,Z6360,Z2297,Z2297⟩,⟨Z3527,Z7101,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z605 14),(R (R Z4815 u76 76) u93 93),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1736,(R Z5564 u93 93),Z1736,Z1736⟩,⟨Z2581,(R Z6723 u68 68),Z2581,Z2581⟩,⟨Z3752,(R (R Z7381 u99 99) u116 116),Z3752,Z3752⟩⟩,⟨⟨Z864,(R Z5094 u84 84),Z864,Z864⟩,⟨Z1895,Z5711,Z1895,Z1895⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6818 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4027 u76 76),(R Z7628 u116 116),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5248,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u122 122),Z6092,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3352,Z6968,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),Z4641,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1424 90),(R Z5469 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2344,(R Z6444 u116 116),Z2344,Z2344⟩,⟨Z3609,(R (R Z7165 u104 104) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u14 Z667 14),(R Z4838 u76 76),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1760,Z5602,Z1760,Z1760⟩,⟨Z2635,(R Z6744 u68 68),Z2635,Z2635⟩,⟨Z3808,(R Z7463 u104 104),Z3808,Z3808⟩⟩,⟨⟨Z942,(R Z5118 u84 84),Z942,Z942⟩,⟨Z1950,Z5753,Z1950,Z1950⟩,⟨(R u121 Z2956 121),(R Z6857 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4144 u84 84),(R Z7710 u116 116),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31168 ok31168)
