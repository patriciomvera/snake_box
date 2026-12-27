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
private def s37016 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125351036649483) (lf 101166881767472) (lf 90117)) (node (lf 10920940892388331913224) (lf 1026930672914726952) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388872717) (lf 8043744303011894837332) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 107757508788232) (lf 974899) (lf 974899))) (node (node (lf 253969) (lf 136347495383051) (lf 253969) (lf 253969)) (node (lf 91880723694654925561987088) (lf 8412634126500250615852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990910679573217476) (lf 792710508083281932) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3162371) (lf 828755799320117260) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 3892641816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11584825526706189451290) (lf 8412697182392592056374) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1810525) (lf 1130514568150859812) (lf 1810525) (lf 1810525)) (node (lf 3375405) (lf 7010456384819777716246) (lf 3375405) (lf 3375405))) (node (node (lf 8191210140627843104918) (lf 1117004865827602456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747322053) (lf 8412670166292385923136) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012188368994) (lf 76971182751752) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3318163) (lf 999887085186564128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 119852807553035) (lf 118759604682840) (lf 1335435)) (node (lf 33538393350187) (lf 1035945568885194792) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062970472097415308) (lf 9150566962934502342742) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 991349) (lf 6493920523659648335884) (lf 991349) (lf 991349))) (node (node (lf 1695919) (lf 918844284475113544) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 8486529189186280128556) (lf 12282388643) (lf 12282388643)) (node (lf 16577716439) (lf 1130522263658627092) (lf 16577716439) (lf 16577716439)) (node (lf 3326217) (lf 76972793921548) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233365) (lf 954857684640038936) (lf 48930482233365) (lf 48930482233365)) (node (lf 96111964126363120197550110) (lf 918844280247222330) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6376087583) (lf 1130507971483648042) (lf 6376087583) (lf 6376087583)) (node (lf 3440955) (lf 7969849206241004863510) (lf 3440955) (lf 3440955))) (node (node (lf 11208532131) (lf 125351439925272) (lf 11208532131) (lf 11208532131)) (node (lf 15503794371) (lf 1116998268758081600) (lf 15503794371) (lf 15503794371)) (node (lf 57731273269289) (lf 82470351585288) (lf 57731273269289) (lf 57731273269289)) (node (lf 3441003) (lf 855785095276511268) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 963864884028997643) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 7527091331768779194412) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396576851988690042896) (lf 137998105485324) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 7231799293808627335180) (lf 16712130743) (lf 16712130743))) (node (node (lf 96767761850508) (lf 1035944471856726100) (lf 96767761850508) (lf 96767761850508)) (node (lf 11437512784544503578662) (lf 7822284278442500816950) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764553) (lf 1130491477735243802) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326231) (lf 7969687075554907602964) (lf 3326231) (lf 3326231))) (node (node (lf 2214813717) (lf 1116992771199516696) (lf 2214813717) (lf 2214813717)) (node (lf 106115288670369) (lf 116555346772026) (lf 106115288670369) (lf 106115288670369)) (node (lf 14899937440) (lf 138003608961118) (lf 14899937440) (lf 14899937440)) (node (lf 3457353) (lf 6493992588950267789338) (lf 3457353) (lf 3457353))) (node (node (lf 11611185285) (lf 100059450884136) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 8486466154184659615816) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742821) (lf 792723697592205320) (lf 7315742821) (lf 7315742821)) (node (lf 3424633) (lf 882806693175001126) (lf 3424633) (lf 3424633)))) (node (node (node (lf 106507) (lf 1035927976698888203) (lf 106507) (lf 106507)) (node (lf 11879702695) (lf 7822284272944942678060) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 138000520839176) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 828750301761896460) (lf 2056411) (lf 2056411))) (node (node (lf 1677893651) (lf 119856096428122) (lf 1677893651) (lf 1677893651)) (node (lf 9076653869361651925142) (lf 7896125297933001785398) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 1130496975696117792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 828755799856988180) (lf 3277089) (lf 3277089))) (node (node (lf 2080595991) (lf 1026926274868150296) (lf 2080595991) (lf 2080595991)) (node (lf 1859779) (lf 7822320312737077985344) (lf 1859779) (lf 1859779)) (node (lf 59930430971973) (lf 16845176912) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473749) (lf 101165405372442) (lf 3473749) (lf 3473749))) (node (node (lf 100067236438178) (lf 126450682773544) (lf 100067236438178) (lf 100067236438178)) (node (lf 99739700883462732043010058) (lf 954875278302806092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 972870983906312200) (lf 7449927759) (lf 7449927759)) (node (lf 3408255) (lf 7969786166841337839658) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286727) (lf 136347495104523) (lf 882802290967740464) (lf 286727)) (node (lf 90067113590792198824411146) (lf 954875276826345512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 9150548947436481200212) (lf 121509793849541) (lf 121509793849541)) (node (lf 13651122103079349665842) (lf 111057654333448) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 647199) (lf 954868679756480523) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 7896161321232462676012) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573102740) (lf 855760902866583564) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3252619) (lf 765688909446594572) (lf 3252619) (lf 3252619))) (node (node (lf 100066162565266) (lf 116553870016536) (lf 100066162565266) (lf 100066162565266)) (node (lf 499771) (lf 9150611981338590085174) (lf 499771) (lf 499771)) (node (lf 6241820749) (lf 1130496976098770982) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 6125057705276382412822) (lf 3178801) (lf 3178801))) (node (node (lf 4362346521) (lf 1035944469373550616) (lf 4362346521) (lf 4362346521)) (node (lf 125907571875973) (lf 8412679173491640680512) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 693635708220506120) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 8191102056431446442020) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 136347495235591) (lf 972885277557784644) (lf 1597603)) (node (lf 26941055082509) (lf 1035947767908483112) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 1035945569153761366) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 7453151215494289850380) (lf 991351) (lf 991351))) (node (node (lf 2214731789) (lf 109960491778120) (lf 2214731789) (lf 2214731789)) (node (lf 12013838485) (lf 9150620983040286703660) (lf 12013838485) (lf 12013838485)) (node (lf 48934106603593) (lf 1130494776001740822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326221) (lf 828744804740546580) (lf 3326221) (lf 3326221))) (node (node (lf 10330573015638421454856) (lf 1035922479140667416) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 105565935550622) (lf 1026930672914726970) (lf 105565935550622) (lf 105565935550622)) (node (lf 14967070927) (lf 1130525563669954602) (lf 14967070927) (lf 14967070927)) (node (lf 3244351) (lf 909809593470238742) (lf 3244351) (lf 3244351))) (node (node (lf 11476983971) (lf 136347495776280) (lf 11476983971) (lf 11476983971)) (node (lf 15503843523) (lf 8412634141893413404744) (lf 15503843523) (lf 15503843523)) (node (lf 66527500509225) (lf 101165404733448) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 7453367401470543560740) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 1026915282369413164) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 864785690750566444) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 138001460928574) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 6051225687487578062860) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5570224147) (lf 1117009265149542484) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 8486367065097252634678) (lf 101717107957927) (lf 101717107957927)) (node (lf 136903762043081) (lf 1130496975293464602) (lf 136903762043081) (lf 136903762043081)) (node (lf 3162395) (lf 6493974571253223391252) (lf 3162395) (lf 3162395))) (node (node (lf 2214764557) (lf 116553870163992) (lf 2214764557) (lf 2214764557)) (node (lf 106115624206496) (lf 117654858416186) (lf 106115624206496) (lf 106115624206496)) (node (lf 7181475939) (lf 1130522266477199422) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 6272640667264605274138) (lf 3391821) (lf 3391821))) (node (node (lf 1026915284114751620) (lf 954863182198259752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 981894677043822664) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693613) (lf 90166933094408) (lf 7315693613) (lf 7315693613)) (node (lf 3539321) (lf 999900283486847014) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1155211) (lf 105557411708939) (lf 1155211) (lf 1155211)) (node (lf 12819226795) (lf 864785693569187884) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400632852) (lf 138002265882632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 761917) (lf 7969714092754625363980) (lf 761917) (lf 761917))) (node (node (lf 5704425477) (lf 1035953265466703883) (lf 5704425477) (lf 5704425477)) (node (lf 12953526455) (lf 9150503894947532996662) (lf 12953526455) (lf 12953526455)) (node (lf 12765561280206010400794) (lf 1130507970812559392) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227943) (lf 7969849205141493235732) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 954873077803057176) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 8486403099391829803072) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076771388835266596) (lf 1130534363252768862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408215) (lf 999883786651680794) (lf 3408215) (lf 3408215))) (node (node (lf 1035927981531652258) (lf 918839882200645672) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455107) (lf 8486466156383682871372) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407076245678) (lf 855780690384781320) (lf 131407076245678) (lf 131407076245678)) (node (lf 100064886702087) (lf 909828291207708714) (lf 100064886702087) (lf 100064886702087))))) (node (node (node (node (lf 548883) (lf 100064886702120) (lf 104465953325118) (lf 548883)) (node (lf 96218878664867) (lf 1035940071326973992) (lf 96218878664867) (lf 96218878664867)) (node (lf 130305886871693) (lf 8486529211176512684116) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 122052770775048) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1026926274868150283) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 9150539918246993887276) (lf 12953460881) (lf 12953460881)) (node (lf 103367511432038939215151126) (lf 1130525561656688652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795))) (node (node (lf 963870386419851410) (lf 126450682626072) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564735) (lf 900825483422728250) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 1130514568285077542) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873))) (node (node (lf 12953329809) (lf 1026938369496236056) (lf 12953329809) (lf 12953329809)) (node (lf 125908377182341) (lf 8412697187890150195264) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 972858889278226440) (lf 16040911015) (lf 16040911015)) (node (lf 3539301) (lf 7010528450110397169700) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 819749699509993516) (lf 972885278631592004) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 125351439925288) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695947) (lf 1026940568922259546) (lf 1695947) (lf 1695947)) (node (lf 974951) (lf 666609717644263436) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 1026932874555457612) (lf 3288473609) (lf 3288473609)) (node (lf 101167016476820) (lf 918834384642457654) (lf 101167016476820) (lf 101167016476820)) (node (lf 48934106505241) (lf 855766400424722454) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260687) (lf 675621314945531924) (lf 3260687) (lf 3260687))) (node (node (lf 6107389979) (lf 864791188308672536) (lf 6107389979) (lf 6107389979)) (node (lf 1581121) (lf 954875276826345530) (lf 1581121) (lf 1581121)) (node (lf 1004422578034032798) (lf 1130514568956166192) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3375425) (lf 6272613645666841002010) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 900814488306286632) (lf 15235113123) (lf 15235113123)) (node (lf 126457663258818) (lf 7896161336625625464904) (lf 126457663258818) (lf 126457663258818)) (node (lf 61030076604459) (lf 747685501624123400) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 1071946878650482724) (lf 3359091) (lf 3359091)))) (node (node (node (lf 22541666230281) (lf 1116987273641295883) (lf 22541666230281) (lf 22541666230281)) (node (lf 7449485359) (lf 963864884029112364) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 137998641561608) (lf 14430150867) (lf 14430150867)) (node (lf 1693419988264583272) (lf 828747003226963980) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 117654858416139) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 7822320307239519846454) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 1130514567479771162) (lf 16711885001) (lf 16711885001)) (node (lf 3293467) (lf 7453205263087864905748) (lf 3293467) (lf 3293467))) (node (node (lf 10478164998020239933452) (lf 126450682773528) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 5570650179) (lf 119853881704506) (lf 5570650179) (lf 5570650179)) (node (lf 15369789603) (lf 1130514570298343492) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 828755800259641370) (lf 3178833) (lf 3178833))) (node (node (lf 56628540153895) (lf 1116992771199516712) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270277) (lf 9150611991234194735176) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 101166210138120) (lf 1941677) (lf 1941677)) (node (lf 3391869) (lf 855775195645329446) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1155085) (lf 117657073008698) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 7896107278036934131756) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 16845176840) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 7453223273088327909388) (lf 1941725) (lf 1941725))) (node (node (lf 1237015) (lf 1117018061242564708) (lf 1237015) (lf 1237015)) (node (lf 136352328261814) (lf 8486457137089800208438) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 1130525562998865952) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457321) (lf 909808493958610964) (lf 3457321) (lf 3457321))) (node (node (lf 12819112095) (lf 1035937872303685656) (lf 12819112095) (lf 12819112095)) (node (lf 55531042086981) (lf 7896125303430559924288) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307497435301) (lf 720652908340805640) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 747685504442744864) (lf 3359067) (lf 3359067))) (node (node (lf 26940786663433) (lf 1026926274868150312) (lf 26940786663433) (lf 26940786663433)) (node (lf 927853687049044106) (lf 981896876067078220) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15973843120) (lf 107764488110088) (lf 15973843120) (lf 15973843120)) (node (lf 94560952975371) (lf 7453340383171314171946) (lf 94560952975371) (lf 94560952975371))))) (node (node (node (node (lf 1204357) (lf 112159514787880) (lf 107764488208452) (lf 1204357)) (node (lf 94569476931722) (lf 1026937269984591912) (lf 94569476931722) (lf 94569476931722)) (node (lf 990904631520952460) (lf 1117009263874359380) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 1116998268757737483) (lf 1433739) (lf 1433739)) (node (lf 3959840787) (lf 9150548925446248644652) (lf 3959840787) (lf 3959840787)) (node (lf 16577667287) (lf 1130491477332590612) (lf 16577667287) (lf 16577667287)) (node (lf 3211529) (lf 101164465848332) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 94561892663320) (lf 18143619768329) (lf 18143619768329)) (node (lf 4362592311) (lf 981890277923356730) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 137999850209318) (lf 14832804045) (lf 14832804045)) (node (lf 3473719) (lf 855785094336987158) (lf 3473719) (lf 3473719))) (node (node (lf 2885984291) (lf 1026940568519524376) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 1026926275271098432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 101165136265224) (lf 57731273498697) (lf 57731273498697)) (node (lf 3309929) (lf 7010555471708161441828) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 900814492802809900) (lf 122052770775120) (lf 2483134469)) (node (lf 95119232770189) (lf 136347495776296) (lf 95119232770189) (lf 95119232770189)) (node (lf 1958095) (lf 1035953265735155812) (lf 1958095) (lf 1958095)) (node (lf 7986798647) (lf 6124994649384040972300) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 1117004867103031372) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 100062672142390) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 1130522263792844822) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211543) (lf 6272586620770541846548) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 963870381587218456) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1441187618913386528) (lf 1117004865827602490) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 14832836769) (lf 1130534360165761072) (lf 14832836769) (lf 14832836769)) (node (lf 3506497) (lf 7453205266386399789082) (lf 3506497) (lf 3506497))) (node (node (lf 10773096719422698307588) (lf 1026915279751708712) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1646665) (lf 954873079279550536) (lf 1646665) (lf 1646665)) (node (lf 13355938164705535279146) (lf 999887084514967560) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3539315) (lf 765703203097755686) (lf 3539315) (lf 3539315)))) (node (node (node (lf 79791760533807327459983364) (lf 954863185889493046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243495) (lf 94565114003500) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 137999446966280) (lf 14698602707) (lf 14698602707)) (node (lf 16712122552) (lf 7969687071156861091852) (lf 16712122552) (lf 16712122552))) (node (node (lf 12013756563) (lf 1026940568519524363) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 8486403093894271664182) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 137999044902938) (lf 52233044189211) (lf 52233044189211)) (node (lf 3490077) (lf 6493992585651732906004) (lf 3490077) (lf 3490077))) (node (node (lf 2214846491) (lf 918839882200645656) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 1117018059967332410) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 138002266128458) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 909828290133966874) (lf 3342673) (lf 3342673))) (node (node (lf 88859811120685952419553286) (lf 116553870164008) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829040083011) (lf 7896161338824648720460) (lf 58829040083011) (lf 58829040083011)) (node (lf 1957999) (lf 91266444738568) (lf 1957999) (lf 1957999)) (node (lf 3506557) (lf 972868785957175334) (lf 3506557) (lf 3506557)))) (node (node (node (lf 774698310208405636) (lf 125353654517818) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 9150485875051465343020) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237829) (lf 1130488178260787212) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449862207) (lf 828753600296828940) (lf 7449862207) (lf 7449862207))) (node (node (lf 84022336846697872777953286) (lf 136347495776267) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 8412679167994082541622) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 1130496975964553252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244331) (lf 5903651740395191353366) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 963882476215304216) (lf 14966579355) (lf 14966579355)) (node (lf 125907571876035) (lf 918839884214009920) (lf 125907571876035) (lf 125907571876035)) (node (lf 1062975421309026468) (lf 792710503452475400) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490139) (lf 101165808025632) (lf 3490139) (lf 3490139))) (node (node (lf 57727649128485) (lf 918844280247222312) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 9150611993433217990732) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 12348882952) (lf 958547) (lf 958547)) (node (lf 105557411430411) (lf 882798992432857130) (lf 105557411430411) (lf 105557411430411)))))) (node (node (node (node (node (lf 155653) (lf 125353654517784) (lf 7969849220534656024624) (lf 155653)) (node (lf 1400875) (lf 1035937872303685672) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 8412679184486756958292) (lf 51132727140365) (lf 51132727140365)) (node (lf 811091) (lf 972885277557686280) (lf 811091) (lf 811091))) (node (node (lf 385041) (lf 136348770959418) (lf 385041) (lf 385041)) (node (lf 11215841098488869093392) (lf 8486421102795223040044) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990910679573217428) (lf 1130500272888872972) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488019) (lf 105557411561496) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834533905444192282) (lf 981884781439172662) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241869909) (lf 1130525563267301412) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 828750302432985110) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 963886874261880856) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 8486457142587358347328) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 999876089398525960) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342687) (lf 6272640672762163413028) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597579) (lf 119856096297000) (lf 122058139566174) (lf 1597579)) (node (lf 26941055131661) (lf 117654858416168) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8486529212276024311894) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 828743704692031500) (lf 958565) (lf 958565))) (node (node (lf 927837191354318986) (lf 954873081494143048) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12282388627) (lf 1026915280154820652) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 1130488178931875862) (lf 14967038103) (lf 14967038103)) (node (lf 3178765) (lf 999876090070286348) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 963864884028997656) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691372703) (lf 954873077803057210) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376054863) (lf 1130514568553513002) (lf 6376054863) (lf 6376054863)) (node (lf 3473723) (lf 8191210135125922136086) (lf 3473723) (lf 3473723))) (node (node (lf 11476967587) (lf 1117018059967332376) (lf 11476967587) (lf 11476967587)) (node (lf 14430101705) (lf 7822338331533634011208) (lf 14430101705) (lf 14430101705)) (node (lf 66527500738633) (lf 720660604922314760) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457387) (lf 999900283352629284) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 963864887586111532) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 8412535047308448284716) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1513254010252525584) (lf 137998776573974) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16577781975) (lf 7453160222693544607756) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 116555346771979) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 7896071254737473241142) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762043093) (lf 1130493676758532122) (lf 136903762043093) (lf 136903762043093)) (node (lf 3424537) (lf 6051252713483388846100) (lf 3424537) (lf 3424537))) (node (node (lf 2214813709) (lf 105557411708952) (lf 2214813709) (lf 2214813709)) (node (lf 869299194036617376) (lf 1117009263874179130) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 14765719712) (lf 1130511271360757822) (lf 14765719712) (lf 14765719712)) (node (lf 3162443) (lf 828752501724708890) (lf 3162443) (lf 3162443))) (node (node (lf 15369347237) (lf 864791188308672552) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 963880278534307912) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742797) (lf 101166075904008) (lf 7315742797) (lf 7315742797)) (node (lf 3449251) (lf 909828290939273254) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 100064887128118) (lf 221195) (lf 221195)) (node (lf 12819243183) (lf 7896071249239915102252) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 16845832200) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958525) (lf 7010483400919983849484) (lf 958525) (lf 958525))) (node (node (lf 5704425491) (lf 1117012562409111559) (lf 5704425491) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 8043699250522946633782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955625001034) (lf 1130500274231050272) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195173) (lf 765693307493105684) (lf 3195173) (lf 3195173))) (node (node (lf 4228112411) (lf 105560230330392) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 7896107289032050409536) (lf 14161633475) (lf 14161633475)) (node (lf 57731139018789) (lf 138004682096720) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490133) (lf 909811794104107034) (lf 3490133) (lf 3490133))) (node (node (lf 126455515504802) (lf 7114014760) (lf 126455515504802) (lf 126455515504802)) (node (lf 99740291179273090748661770) (lf 9150539935839179931724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 93465468026888) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3441023) (lf 792726999885283370) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 136348770959384) (lf 972874283515314224) (lf 155659)) (node (lf 90068884478223274941366282) (lf 963882476215304232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 8412697198885266473044) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056439) (lf 118753162035208) (lf 2056439) (lf 2056439))) (node (node (lf 647215) (lf 963875879145439243) (lf 647215) (lf 647215)) (node (lf 12953460911) (lf 8043735273822407524396) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 1130507969470382092) (lf 1761367) (lf 1761367)) (node (lf 3260675) (lf 7010555458514021908492) (lf 3260675) (lf 3260675))) (node (node (lf 117658348609682) (lf 117653515862040) (lf 117658348609682) (lf 117658348609682)) (node (lf 4362575917) (lf 1035927976967716918) (lf 4362575917) (lf 4362575917)) (node (lf 761941) (lf 1130500274633703462) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 6272631657866327261206) (lf 3211569) (lf 3211569))) (node (node (lf 4362346513) (lf 116555346771992) (lf 4362346513) (lf 4362346513)) (node (lf 125908377247941) (lf 8486466149786613104704) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007335) (lf 720657306387382280) (lf 15504007335) (lf 15504007335)) (node (lf 3424613) (lf 747687705076613156) (lf 3424613) (lf 3424613)))) (node (node (node (lf 873787397950750852) (lf 136347495235595) (lf 999906875724660804) (lf 873787397950750852)) (node (lf 90671650296583557193433100) (lf 119853881704488) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6375989323) (lf 9150621006130030886998) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 666609716033650700) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 954875280517398604) (lf 3288473613) (lf 3288473613)) (node (lf 12416491669) (lf 1116987273641803820) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882133) (lf 1130496975025029142) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162383) (lf 7010438369321756573716) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421438472) (lf 94565113888792) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 105565935485086) (lf 1035937872303685690) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967070879) (lf 138000118644778) (lf 14967070879) (lf 14967070879)) (node (lf 3277119) (lf 82470352060438) (lf 3277119) (lf 3277119))) (node (node (lf 12013854883) (lf 819749693805658152) (lf 12013854883) (lf 12013854883)) (node (lf 15503909059) (lf 8486421118188385828936) (lf 15503909059) (lf 15503909059)) (node (lf 13282128667113555558440) (lf 855768595756695560) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309935) (lf 7969876235535350530084) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73735) (lf 1035922479140667403) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 900814488306401324) (lf 3288719403) (lf 3288719403)) (node (lf 5839167571) (lf 138002266234954) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 981902375839809622) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957911) (lf 864791191127326774) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368585) (lf 1130500273828397082) (lf 14564368585) (lf 14564368585)) (node (lf 3195163) (lf 828750302298767380) (lf 3195163) (lf 3195163))) (node (node (lf 6241394701) (lf 117653516009496) (lf 6241394701) (lf 6241394701)) (node (lf 106115221553312) (lf 1117010363385823290) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181492323) (lf 1130525565012131902) (lf 7181492323) (lf 7181492323)) (node (lf 3440973) (lf 828753601236353050) (lf 3440973) (lf 3440973))) (node (node (lf 1368103) (lf 981884780365135912) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 9150566955237920948296) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315497005) (lf 1071946878649925640) (lf 7315497005) (lf 7315497005)) (node (lf 3187075) (lf 101166210678822) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1269899) (lf 105562444922938) (lf 1269899) (lf 1269899)) (node (lf 16040452267) (lf 9150449846254446313516) (lf 16040452267) (lf 16040452267)) (node (lf 102762974708232082422267924) (lf 16844980232) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1711431637323710524) (lf 720652913172807692) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14295408787) (lf 125351439925259) (lf 14295408787) (lf 14295408787)) (node (lf 16711622839) (lf 7896161326730020814902) (lf 16711622839) (lf 16711622839)) (node (lf 12765570287405265141786) (lf 1130514567882424352) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260711) (lf 855765300040679444) (lf 3260711) (lf 3260711))) (node (node (lf 6375858207) (lf 963880277192015896) (lf 6375858207) (lf 6375858207)) (node (lf 46734412161093) (lf 900825485704495168) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 666609712007053320) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424599) (lf 6125057710773940551712) (lf 3424599) (lf 3424599))) (node (node (lf 26940786663461) (lf 954868679756480552) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 963882477557563468) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960177) (lf 96764002959368) (lf 16040960177) (lf 16040960177)) (node (lf 2684551175) (lf 101166478917674) (lf 2684551175) (lf 2684551175))))) (node (node (node (node (lf 548899) (lf 9328607272) (lf 972881985465417790) (lf 548899)) (node (lf 783720904639398026) (lf 112157300195368) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1026937270387376212) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056419) (lf 130849266532360) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 1026926277485690944) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 8412679162496524402732) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564384979) (lf 137998105378828) (lf 14564384979) (lf 14564384979)) (node (lf 3547567) (lf 101164465651724) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 7113867288) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244535) (lf 918839882200645690) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853197) (lf 137999850012710) (lf 14832853197) (lf 14832853197)) (node (lf 3359031) (lf 747680008495218710) (lf 3359031) (lf 3359031))) (node (node (lf 105563922088080) (lf 1035945568885194776) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412670172896167502018) (lf 981890278997311552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 999880487445102600) (lf 16577781927) (lf 16577781927)) (node (lf 3359079) (lf 7969759141945038684196) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 94567328596012) (lf 999906876395864132) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 1117018059967332392) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 9150612001129799385178) (lf 14966972619) (lf 14966972619)) (node (lf 974935) (lf 8781316788803793485836) (lf 974935) (lf 974935))) (node (node (lf 5435957257) (lf 1035940071326973963) (lf 5435957257) (lf 5435957257)) (node (lf 11946721428) (lf 963870381587251254) (lf 11946721428) (lf 11946721428)) (node (lf 66526426882073) (lf 1130507970141470742) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293455) (lf 5903651739295679725588) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 900819985864507416) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 981896874993221690) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967087321) (lf 138000521101360) (lf 14967087321) (lf 14967087321)) (node (lf 3408193) (lf 6493974574551758274586) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 918828887084204072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200129730) (lf 8043735289215570313288) (lf 126458200129730) (lf 126458200129730)) (node (lf 58830516477995) (lf 765699900402040840) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 6494019617145101828134) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40133852274697) (lf 1116987274916986924) (lf 40133852274697) (lf 40133852274697)) (node (lf 3154468903) (lf 981879282807029804) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 137998775795720) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 7010456379322219577356) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403111059) (lf 117657073172566) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 7896107283534492270646) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117012018962530504) (lf 137999044706330) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3375389) (lf 7969714097152671875092) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998019837231116) (lf 7114014744) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 6644392003) (lf 1117012562409111610) (lf 6644392003) (lf 6644392003)) (node (lf 15504007363) (lf 138002265931850) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 7010528444612839030810) (lf 3211601) (lf 3211601))) (node (node (lf 88858040197222780681601030) (lf 105557411708968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14497161412) (lf 1035937872572366920) (lf 14497161412) (lf 14497161412)) (node (lf 15906676941) (lf 855775192826560520) (lf 15906676941) (lf 15906676941)) (node (lf 3416479) (lf 882796791798988838) (lf 3416479) (lf 3416479)))) (node (node (node (lf 5167751181) (lf 119852807700491) (lf 5167751181) (lf 5167751181)) (node (lf 1450033) (lf 8412616112101741101100) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 138004682096648) (lf 119311307530389) (lf 119311307530389)) (node (lf 16779149532) (lf 7969732107153134878732) (lf 16779149532) (lf 16779149532))) (node (node (lf 30238650343447) (lf 126450951569419) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638710399003) (lf 954863183674900534) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245066907) (lf 137999447556128) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522857) (lf 909808495569223700) (lf 3522857) (lf 3522857))) (node (node (lf 14966595743) (lf 109958276907032) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021381) (lf 8043699256020504772672) (lf 55531042021381) (lf 55531042021381)) (node (lf 129757741859012) (lf 738667307118723080) (lf 129757741859012) (lf 129757741859012)) (node (lf 3391835) (lf 8191102054232423186464) (lf 3391835) (lf 3391835))) (node (node (lf 57727649128487) (lf 1035933474257109032) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982156300426) (lf 9150566957436944203852) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1949872) (lf 12348686344) (lf 1949872) (lf 1949872)) (node (lf 94567328481304) (lf 855777393057972266) (lf 94567328481304) (lf 94567328481304))))) (node (node (node (node (lf 1335429) (lf 116553870016523) (lf 107764488405060) (lf 1335429)) (node (lf 95668988559498) (lf 1035944469373550632) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062962225558880396) (lf 8412697199984778100822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 1116998270033264704) (lf 1695883) (lf 1695883)) (node (lf 1499315) (lf 8412697176895033917484) (lf 1499315) (lf 1499315)) (node (lf 14564384919) (lf 1130494775867523092) (lf 14564384919) (lf 14564384919)) (node (lf 3227913) (lf 855760901994168332) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233367) (lf 864785690750451736) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576148527) (lf 1026926274868150330) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826911) (lf 1130534359494672422) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 972878684648833046) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 119853881704472) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 9150611986836148224064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 855766396733407240) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342697) (lf 7969786163542802956324) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630618117) (lf 918828891312324652) (lf 130849266532432) (lf 4630618117)) (node (lf 97318390243469) (lf 819749694074175532) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 9150621013826612281444) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 6272568601973985820684) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805715085) (lf 1026937269984591883) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 1116992771199549494) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426767385) (lf 1130525562327777302) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227927) (lf 7010456383720266088468) (lf 3227927) (lf 3227927))) (node (node (lf 119857371897994) (lf 981884780365135896) (lf 119857371897994) (lf 119857371897994)) (node (lf 106115691389105) (lf 963886874261880890) (lf 106115691389105) (lf 106115691389105)) (node (lf 14899970264) (lf 104465953628222) (lf 14899970264) (lf 14899970264)) (node (lf 3522881) (lf 7969714100451206758426) (lf 3522881) (lf 3522881))) (node (node (lf 11611185315) (lf 1035922479140667432) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 9150539933640156676168) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355929156955920744490) (lf 87967909806088) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3252619) (lf 828759099599880230) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760605864921497911300) (lf 963870385144250422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468967) (lf 1116987273641410604) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 137999715434504) (lf 14430134467) (lf 14430134467)) (node (lf 136905708208312) (lf 6051252709085342334988) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14161240211) (lf 1026940571136852058) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 900819988146356278) (lf 105015642742935) (lf 105015642742935)) (node (lf 51133398212635) (lf 1130534358689366042) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522845) (lf 828753600833699860) (lf 3522845) (lf 3522845))) (node (node (lf 2214846487) (lf 954868679756480536) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 1117019159478976570) (lf 15235326147) (lf 15235326147)) (node (lf 59930430972003) (lf 1130534361910591562) (lf 59930430972003) (lf 59930430972003)) (node (lf 3375445) (lf 101165405175834) (lf 3375445) (lf 3375445))) (node (node (lf 88859811120685952352403462) (lf 117653516009512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 8043735291414593568844) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 1071947978161569800) (lf 7449960551) (lf 7449960551)) (node (lf 3539325) (lf 999890383721447462) (lf 3539325) (lf 3539325)))) (node (node (node (lf 918813498284261508) (lf 126450682773515) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605737) (lf 7822338316140471222316) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237781) (lf 1130491476795719692) (lf 121510599237781) (lf 121510599237781)) (node (lf 210014640652382) (lf 8191102043237306908684) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517438318590189256710) (lf 136348770959466) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834534455804051498) (lf 8486466144289054965814) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224371956933029609626) (lf 1130500274499485732) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260715) (lf 6051225692985136201750) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 981896874993221656) (lf 12819095703) (lf 12819095703)) (node (lf 117111747289283) (lf 9150503900445091135552) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757741613220) (lf 101164465094664) (lf 129757741613220) (lf 129757741613220)) (node (lf 3539291) (lf 8191210140623480274976) (lf 3539291) (lf 3539291))) (node (node (lf 57727112224777) (lf 954873077803057192) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 1035940071595622476) (lf 44535388921869) (lf 44535388921869)) (node (lf 958515) (lf 972881979022753800) (lf 958515) (lf 958515)) (node (lf 112159514787864) (lf 909820590197129258) (lf 112159514787864) (lf 112159514787864)))))) (node (node (node (node (node (lf 286725) (lf 126450682494987) (lf 855780693203468336) (lf 286725)) (node (lf 32438613270563) (lf 109958276907048) (lf 32438613270563) (lf 32438613270563)) (node (lf 100344827939107644646129676) (lf 8486466160781729382484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811059) (lf 107759119400968) (lf 811059) (lf 811059))) (node (node (lf 647185) (lf 918839882200645643) (lf 647185) (lf 647185)) (node (lf 11215908654132681342992) (lf 918828889097732140) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 972894631594852500) (lf 101164465954828) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195139) (lf 765688907835981836) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 109955994943512) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575931) (lf 9150566945342316298294) (lf 4362575931) (lf 4362575931)) (node (lf 6241869901) (lf 137999715991588) (lf 6241869901) (lf 6241869901)) (node (lf 3457325) (lf 7969714098252183502870) (lf 3457325) (lf 3457325))) (node (node (lf 2214846489) (lf 981901273039798296) (lf 2214846489) (lf 2214846489)) (node (lf 125908377215173) (lf 954868681233039424) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208400238713586335782) (lf 76972793364488) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 126450682626059) (lf 972881980096708670) (lf 1335443)) (node (lf 59926672416811) (lf 1117010363385823272) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436465227) (lf 1026938369899003990) (lf 5436465227) (lf 5436465227)) (node (lf 958549) (lf 7010429357724455305228) (lf 958549) (lf 958549))) (node (node (lf 1187857) (lf 981894679258415176) (lf 1187857) (lf 1187857)) (node (lf 12416606373) (lf 9150611975841031946284) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002144061571222) (lf 1130491477466808342) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 5682272796012252938260) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 981879282806915096) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144030826654) (lf 963880277192015930) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913148743045081579550) (lf 138000118448170) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506491) (lf 7453367393773962166294) (lf 3506491) (lf 3506491))) (node (node (lf 12013838499) (lf 126450951569432) (lf 12013838499) (lf 12013838499)) (node (lf 15503843529) (lf 7896125307828606435400) (lf 15503843529) (lf 15503843529)) (node (lf 66527500738601) (lf 738675003700232200) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506539) (lf 101166076461092) (lf 3506539) (lf 3506539)))) (node (node (node (lf 11074183301) (lf 981879282806915083) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 819749697295401004) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513254010252492816) (lf 137999045009434) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781943) (lf 675616915288408076) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 116557561544788) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8043645207327418089526) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384969) (lf 1130494776270176282) (lf 14564384969) (lf 14564384969)) (node (lf 3490073) (lf 6125039689778361270292) (lf 3490073) (lf 3490073))) (node (node (lf 6241394715) (lf 109955995090968) (lf 6241394715) (lf 6241394715)) (node (lf 106115624272048) (lf 1026938369496236090) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 1130514569895690302) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 7010501423015074758682) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565637) (lf 900819985864507432) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 9150548940839411433544) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742765) (lf 855774093314916360) (lf 7315742765) (lf 7315742765)) (node (lf 3473785) (lf 101166210482214) (lf 3473785) (lf 3473785)))) (node (node (node (lf 352267) (lf 1116992771199516683) (lf 352267) (lf 352267)) (node (lf 16040468655) (lf 8043645201829859950636) (lf 16040468655) (lf 16040468655)) (node (lf 51133264076869) (lf 138001460477960) (lf 51133264076869) (lf 51133264076869)) (node (lf 893021) (lf 7231844329804901122060) (lf 893021) (lf 893021))) (node (node (lf 1677893637) (lf 1117012562409111563) (lf 1677893637) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 8412634131997808754742) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955625000986) (lf 138001058627616) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162407) (lf 972878684514615316) (lf 3162407) (lf 3162407))) (node (node (lf 6375596059) (lf 1116998268757737496) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 8043681241621995257920) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280644) (lf 1130534362850115672) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3539285) (lf 84669375315994) (lf 3539285) (lf 3539285))) (node (node (lf 126456052375714) (lf 136347495383080) (lf 126456052375714) (lf 126456052375714)) (node (lf 99740291233317385855918090) (lf 8043744298613848326220) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040911055) (lf 1071950177184858120) (lf 16040911055) (lf 16040911055)) (node (lf 3506559) (lf 855785095679164458) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286731) (lf 94567328481320) (lf 1071953475720249392) (lf 286731)) (node (lf 90068884532267570048622602) (lf 981896874993221672) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 981901274113589332) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 6979977224) (lf 2023651) (lf 2023651))) (node (node (lf 81605370723245044590002182) (lf 963875882702389312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 8412670155297269645356) (lf 12953460909) (lf 12953460909)) (node (lf 52232775720983) (lf 1130514566540247052) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 7969786150348663422988) (lf 3318163) (lf 3318163))) (node (node (lf 117659959222418) (lf 119852807553048) (lf 117659959222418) (lf 117659959222418)) (node (lf 532541) (lf 9150620988537844842550) (lf 532541) (lf 532541)) (node (lf 761933) (lf 138001058676774) (lf 761933) (lf 761933)) (node (lf 3244337) (lf 6493992586751244533782) (lf 3244337) (lf 3244337))) (node (node (lf 10625612834976808763408) (lf 1117009263874179096) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 117111747289221) (lf 963875880487796800) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 101165002031112) (lf 16577847527) (lf 16577847527)) (node (lf 3457381) (lf 8781397866791225835556) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 136348770959400) (lf 107759119499332) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1117012562409111592) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 1117010363385987158) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 7969660049559096819724) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 981896878281670732) (lf 5435957261) (lf 5435957261)) (node (lf 12349489316) (lf 864791188308705334) (lf 12349489316) (lf 12349489316)) (node (lf 48934106603545) (lf 1130500273559961622) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211535) (lf 7453160227091591118868) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1116987273641295896) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 109958276907066) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14967038159) (lf 1130534359763107882) (lf 14967038159) (lf 14967038159)) (node (lf 3309887) (lf 6051252716781923729434) (lf 3309887) (lf 3309887))) (node (node (lf 15235080355) (lf 94561892663336) (lf 15235080355) (lf 15235080355)) (node (lf 15503909071) (lf 918844282260521032) (lf 15503909071) (lf 15503909071)) (node (lf 13282196222757367775272) (lf 84667764260872) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3342703) (lf 882795693897973796) (lf 3342703) (lf 3342703)))) (node (node (node (lf 188423) (lf 1035922481624170540) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 918828887084318764) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 138003608412254) (lf 6107603027) (lf 6107603027)) (node (lf 66528440295513) (lf 6272586616372495335436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10403094675) (lf 1035945568885194763) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 9150449851752004452406) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 138001058578458) (lf 16711885013) (lf 16711885013)) (node (lf 3244315) (lf 7010483405318030360596) (lf 3244315) (lf 3244315))) (node (node (lf 10478020867438598586380) (lf 119852807700504) (lf 10478020867438598586380) (lf 10478020867438598586380)) (node (lf 1597507) (lf 1026940568519524410) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 138001460822078) (lf 15504023779) (lf 15504023779)) (node (lf 3457357) (lf 7453232287984164061210) (lf 3457357) (lf 3457357))) (node (node (lf 30239321546787) (lf 1026920777309929512) (lf 30239321546787) (lf 30239321546787)) (node (lf 57730333745161) (lf 8486529204579442917448) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941733) (lf 765703198936973320) (lf 1941733) (lf 1941733)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1400971) (lf 112159514787898) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 7527172396562072010796) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726246480931749908) (lf 138003205521416) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056429) (lf 6272631652368769122316) (lf 2056429) (lf 2056429))) (node (node (lf 14295408773) (lf 125353654567012) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 8043735279319965663286) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610379350219) (lf 137999447359520) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 7453367392674450538516) (lf 3309863) (lf 3309863))) (node (node (lf 10805829787) (lf 981894675969933336) (lf 10805829787) (lf 10805829787)) (node (lf 55530505183301) (lf 9150485886046581620800) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681061) (lf 675616911396012040) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490135) (lf 6272631663363885400096) (lf 3490135) (lf 3490135))) (node (node (lf 22542605918217) (lf 963875879145439272) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221763) (lf 9150548943038434689100) (lf 120410282221763) (lf 120410282221763)) (node (lf 1949932) (lf 1071953475719790600) (lf 1949932) (lf 1949932)) (node (lf 2684551179) (lf 972878685991010346) (lf 2684551179) (lf 2684551179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411561483) (lf 104465953521726) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 1117004865827602472) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 9150611997831264501844) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056403) (lf 5534689831825006821388) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 105560230330379) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 8486466138791496826924) (lf 1466419) (lf 1466419)) (node (lf 14967054551) (lf 1130485979774369812) (lf 14967054551) (lf 14967054551)) (node (lf 3383707) (lf 972878683977744396) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 136347495235608) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592315) (lf 954868679756480570) (lf 4362592315) (lf 4362592315)) (node (lf 1810645) (lf 1130522264866586662) (lf 1810645) (lf 1810645)) (node (lf 3408183) (lf 6494019608349008805910) (lf 3408183) (lf 3408183))) (node (node (lf 1335331) (lf 117654858416152) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 9150566950839874437184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108016365720846502) (lf 81370839941128) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408231) (lf 765702103586127908) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 864785690750451723) (lf 111057654382666) (lf 4630585349)) (node (lf 97318390292645) (lf 126450951569448) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 9150621008329054142554) (lf 16040714443) (lf 16040714443)) (node (lf 974903) (lf 5682272791614206427148) (lf 974903) (lf 974903))) (node (node (lf 3288604689) (lf 112157300195339) (lf 3288604689) (lf 3288604689)) (node (lf 12349374612) (lf 981884780365168694) (lf 12349374612) (lf 12349374612)) (node (lf 66526426865737) (lf 1130514567211335702) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 6051225691885624573972) (lf 3326223) (lf 3326223))) (node (node (lf 120407194820755) (lf 918834384642424856) (lf 120407194820755) (lf 120407194820755)) (node (lf 1441187619047702576) (lf 1026932871938015290) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967087265) (lf 1130522265537675312) (lf 14967087265) (lf 14967087265)) (node (lf 3440961) (lf 7010483408616565243930) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 954857684640038952) (lf 1351717) (lf 1351717)) (node (lf 126458200178888) (lf 8412670170690432434248) (lf 126458200178888) (lf 126458200178888)) (node (lf 13355938164705535475786) (lf 101165807435784) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3424627) (lf 828755801064947750) (lf 3424627) (lf 3424627)))) (node (node (node (lf 40134926082057) (lf 100064886734902) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228243499) (lf 1026915279751823404) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 137999044263944) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988130267224) (lf 7231817308207136849932) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013723795) (lf 1117010363385823243) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8043681236124437119030) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 1130522264061280282) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 720657311219318804) (lf 3391773) (lf 3391773))) (node (node (lf 10478164998020239884300) (lf 136347495383064) (lf 10478164998020239884300) (lf 10478164998020239884300)) (node (lf 1614019) (lf 1035953265466703930) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 1130522267282505802) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 828759098794573850) (lf 3244369) (lf 3244369))) (node (node (lf 88859811084653856798556166) (lf 109955995090984) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 9150620998433449492552) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 91264834125832) (lf 15906676909) (lf 15906676909)) (node (lf 3441021) (lf 882796793409601574) (lf 3441021) (lf 3441021)))) (node (node (node (lf 81000834017446539126980612) (lf 119856096297018) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189365801) (lf 8486403088396713525292) (lf 26941189365801) (lf 26941189365801)) (node (lf 121510330785989) (lf 1130484879725854732) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986864223) (lf 738667311682322444) (lf 7986864223) (lf 7986864223))) (node (node (lf 47832447000599) (lf 1117019159478976523) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064422427) (lf 9150539923744552026166) (lf 33539064422427) (lf 33539064422427)) (node (lf 122610245001371) (lf 1130534359092019232) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 81370840432660) (lf 3162411) (lf 3162411))) (node (node (lf 10671579287) (lf 1117002666804314136) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 8412634137495366893632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741858980) (lf 747674506507681800) (lf 129757741858980) (lf 129757741858980)) (node (lf 3440987) (lf 972878685319921696) (lf 3440987) (lf 3440987))) (node (node (lf 57727112241161) (lf 105560230330408) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982089117834) (lf 8486529206778466173004) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1933488) (lf 118759604551688) (lf 1933488) (lf 1933488)) (node (lf 100059182202891) (lf 8781505956480817807402) (lf 100059182202891) (lf 100059182202891))))) (node (node (node (node (lf 1597573) (lf 116557561364520) (lf 111063023288394) (lf 1597573)) (node (lf 1417261) (lf 116555346772008) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 8486484176279750525014) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 918844280247222279) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 981879283881033772) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 138001058529300) (lf 14967038163) (lf 14967038163)) (node (lf 3260681) (lf 8191264172823892541452) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 900814488306286616) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 105560230330426) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 1130500274902138922) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 999900282413105174) (lf 3359035) (lf 3359035))) (node (node (lf 3422904355) (lf 1117012562409111576) (lf 3422904355) (lf 3422904355)) (node (lf 8412670172896167501956) (lf 1035933474525855808) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755017) (lf 82468740972552) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359083) (lf 792723701350400036) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630814725) (lf 954857684640038923) (lf 999917871512141912) (lf 4630814725)) (node (lf 130304007577765) (lf 7084369473998944649260) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513254010252525640) (lf 1117018059967381604) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16712130791) (lf 6493929530858903093260) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456909) (lf 1026937272601968724) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 7379562420672666271798) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900403601495359512) (lf 137998776467478) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3277079) (lf 7231817312605183361044) (lf 3277079) (lf 3277079))) (node (node (lf 119857170497674) (lf 1026920777309929496) (lf 119857170497674) (lf 119857170497674)) (node (lf 106115691389089) (lf 981901273039798330) (lf 106115691389089) (lf 106115691389089)) (node (lf 122060556402848) (lf 138001461477438) (lf 122060556402848) (lf 122060556402848)) (node (lf 3547567) (lf 720660609754202138) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 94565113888808) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 8043744296414825070664) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164155175485482) (lf 747687700647411720) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3375481) (lf 792724800862027814) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79791760605869320014209030) (lf 981884783653765174) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449600047) (lf 7379562415175108132908) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 137999849668616) (lf 14430134419) (lf 14430134419)) (node (lf 136905708208312) (lf 6125039685380314759180) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7748434236364146507923) (lf 1035947767908483083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 9150485880549023481910) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909905947) (lf 1130493677161185312) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178785) (lf 8191102047635353419796) (lf 3178785) (lf 3178785))) (node (node (lf 4228128799) (lf 963875879145439256) (lf 4228128799) (lf 4228128799)) (node (lf 1663171) (lf 136347495776314) (lf 1663171) (lf 1663171)) (node (lf 57731139264581) (lf 138003205521488) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391829) (lf 972878684917268506) (lf 3391829) (lf 3391829))) (node (node (lf 127005875298467) (lf 119852807700520) (lf 127005875298467) (lf 127005875298467)) (node (lf 58829979639883) (lf 8412670172889455689804) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 792726996127137800) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359103) (lf 1071947978162110502) (lf 3359103) (lf 3359103)))) (node (node (node (lf 918828891648401546) (lf 7114014731) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055115281) (lf 7896125292435443646508) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652350) (lf 747674510937079820) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84023517546404981246148614) (lf 94560953106456) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584834534455804051482) (lf 963870382929657910) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224362949183415074970) (lf 138001058660388) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309867) (lf 6272586621870053474326) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 1026932871938015256) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 7896161332227578953792) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 882782497342062600) (lf 1892455) (lf 1892455)) (node (lf 3244383) (lf 882793493264105504) (lf 3244383) (lf 3244383))) (node (node (lf 57727649128457) (lf 963880277192015912) (lf 57727649128457) (lf 57727649128457)) (node (lf 42336231399437) (lf 9150621000632472748108) (lf 42336231399437) (lf 42336231399437)) (node (lf 974947) (lf 104460584468488) (lf 974947) (lf 974947)) (node (lf 116557561364504) (lf 93465468338218) (lf 116557561364504) (lf 116557561364504)))))) (node (node (node (node (node (lf 548869) (lf 9329000472) (lf 7969876242132420296752) (lf 548869)) (node (lf 58827831877675) (lf 1117002666804314152) (lf 58827831877675) (lf 58827831877675)) (node (lf 100344827939109294114897932) (lf 963886875604074580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 679987) (lf 111056043720712) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 918839886428602432) (lf 385055) (lf 385055)) (node (lf 11215908654132681310224) (lf 9150503889449974857772) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 990909030104334484) (lf 138001058463756) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227907) (lf 7969759128750899150860) (lf 3227907) (lf 3227907))) (node (node (lf 118209782210711) (lf 112155286634520) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124077) (lf 1026920777712959542) (lf 4094124077) (lf 4094124077)) (node (lf 761947) (lf 1130534359360454692) (lf 761947) (lf 761947)) (node (lf 3522861) (lf 720658410730946582) (lf 3522861) (lf 3522861))) (node (node (lf 4362346527) (lf 1026937269984591896) (lf 4362346527) (lf 4362346527)) (node (lf 117111478853765) (lf 9150539929242110165056) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911075) (lf 675621309442588680) (lf 16040911075) (lf 16040911075)) (node (lf 3375461) (lf 828753601907441700) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 9329000488) (lf 909834883848290372) (lf 1597587)) (node (lf 24741897609229) (lf 1026940568519524392) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 9150611998930776129622) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 1035937872303685643) (lf 1140957193) (lf 1140957193)) (node (lf 12416606357) (lf 1035922479409578028) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 5903633724897170210836) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421454868) (lf 1026915279751708696) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 105565935550638) (lf 981894675969933370) (lf 105565935550638) (lf 105565935550638)) (node (lf 14967070935) (lf 1130522265135022122) (lf 14967070935) (lf 14967070935)) (node (lf 3522875) (lf 882787995705966614) (lf 3522875) (lf 3522875))) (node (node (lf 15235063971) (lf 1117019159478976536) (lf 15235063971) (lf 15235063971)) (node (lf 15503909065) (lf 8043699260418551283784) (lf 15503909065) (lf 15503909065)) (node (lf 57731139051561) (lf 765696601867108360) (lf 57731139051561) (lf 57731139051561)) (node (lf 3539307) (lf 855774096133701668) (lf 3539307) (lf 3539307)))) (node (node (node (lf 13221666949) (lf 981879286095626284) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 9150404810258172526636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1513254010118275088) (lf 137999716098084) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577650871) (lf 675616916899020812) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 1117009263874179083) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 8412580088802280210486) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16711885015) (lf 765696606900404250) (lf 16711885015) (lf 16711885015)) (node (lf 3522841) (lf 6272613642368306118676) (lf 3522841) (lf 3522841))) (node (node (lf 1812111373) (lf 112155286781976) (lf 1812111373) (lf 1812111373)) (node (lf 106115624272032) (lf 1035945568885194810) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913040483) (lf 138001460625470) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 7453223280784909303834) (lf 3375437) (lf 3375437))) (node (node (lf 15369281669) (lf 918834384642424872) (lf 15369281669) (lf 15369281669)) (node (lf 57730333810761) (lf 8412697192288196706376) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693645) (lf 999889283538255880) (lf 7315693645) (lf 7315693645)) (node (lf 3506553) (lf 972878685722574886) (lf 3506553) (lf 3506553)))) (node (node (node (lf 614411) (lf 1116992772475125814) (lf 614411) (lf 614411)) (node (lf 11745452199) (lf 8412580083304722071596) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400632900) (lf 138001863180296) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 892989) (lf 7453205258689818394636) (lf 892989) (lf 892989))) (node (node (lf 5704458261) (lf 1117012563684425818) (lf 5704458261) (lf 5704458261)) (node (lf 9076653868811560468630) (lf 918834386655871030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765570287955624935450) (lf 855771897982861344) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211559) (lf 101165002719252) (lf 3211559) (lf 3211559))) (node (node (lf 4228112407) (lf 918844280247222296) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8412616123096857378880) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 138003608305758) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359063) (lf 972862188887408666) (lf 3359063) (lf 3359063))) (node (node (lf 126456052433063) (lf 900825483422728232) (lf 126456052433063) (lf 126456052433063)) (node (lf 99740291233317385788735498) (lf 8412679180088710447180) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 101166881308680) (lf 16040911023) (lf 16040911023)) (node (lf 3539327) (lf 882806693443436586) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 286739) (lf 100059182333963) (lf 882809992917844030) (lf 286739)) (node (lf 90068884532267569981440010) (lf 1026932871938015272) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 9150566961834990714964) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023635) (lf 118754235842568) (lf 2023635) (lf 2023635))) (node (node (lf 1187979) (lf 981890277923356683) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 954857686116761644) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856315822162) (lf 137998105182220) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3449251) (lf 792710507210866700) (lf 3449251) (lf 3449251))) (node (node (lf 117659959279767) (lf 125351036780568) (lf 117659959279767) (lf 117659959279767)) (node (lf 499757) (lf 1116992771199942710) (lf 499757) (lf 499757)) (node (lf 1810651) (lf 1130507971215212582) (lf 1810651) (lf 1810651)) (node (lf 3260721) (lf 6272640665065582018582) (lf 3260721) (lf 3260721))) (node (node (lf 12953329823) (lf 981902372551442456) (lf 12953329823) (lf 12953329823)) (node (lf 125907840311429) (lf 9150548936441364922432) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941351) (lf 855765297221763080) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 6494019616045590200356) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 819749693805658123) (lf 1071964470836330564) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 1035953265466703912) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449862223) (lf 8486529214475047567450) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 8191020978444014092300) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 1026932871938015243) (lf 2214731785) (lf 2214731785)) (node (lf 12349489300) (lf 900819985864540214) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882121) (lf 138001058545686) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244303) (lf 7969669061156398088212) (lf 3244303) (lf 3244303))) (node (node (lf 6107160603) (lf 100059450884120) (lf 6107160603) (lf 6107160603)) (node (lf 105015575691422) (lf 1117002666804314170) (lf 105015575691422) (lf 105015575691422)) (node (lf 14967038111) (lf 1130507971886301232) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 6125039693076896153626) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 864785690750451752) (lf 12013887651) (lf 12013887651)) (node (lf 117661570236610) (lf 9150503904843137646664) (lf 117661570236610) (lf 117661570236610)) (node (lf 61030211084331) (lf 738678302235164680) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 972867686445547556) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 94567328989228) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 954857684640153644) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 137998104625160) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 6493947545257412608012) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013707411) (lf 1035945571368353878) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 7527172402059630149686) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026697) (lf 1130507970409906202) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277083) (lf 7231844334202947633172) (lf 3277083) (lf 3277083))) (node (node (lf 10478164998020239933460) (lf 125351036928024) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 5033730115) (lf 1035947767908483130) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1130534361105285182) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 6494019610548032061466) (lf 3490125) (lf 3490125))) (node (node (lf 30239724216359) (lf 100062672109608) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098123517960) (lf 1026930673317609544) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1941709) (lf 792724797103849480) (lf 1941709) (lf 1941709)) (node (lf 3375485) (lf 7969849215037097885734) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1663115) (lf 116557561364538) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 7822320301741961707564) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400518164) (lf 138003608223752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056413) (lf 7010501415318493364236) (lf 2056413) (lf 2056413))) (node (node (lf 116558232961156) (lf 1117018059967332363) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711688377) (lf 8412670160794827784246) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350171) (lf 1130522264463933472) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326247) (lf 882786896194338836) (lf 3326247) (lf 3326247))) (node (node (lf 10805829783) (lf 1026930672914726936) (lf 10805829783) (lf 10805829783)) (node (lf 55531042054213) (lf 7822338327135587500096) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 693631310173929480) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227993) (lf 828753601639006240) (lf 3227993) (lf 3227993))) (node (node (lf 57727112241189) (lf 981890277923356712) (lf 57727112241189) (lf 57727112241189)) (node (lf 8043708269824413548682) (lf 8412697194487219961932) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973843120) (lf 104465953177608) (lf 15973843120) (lf 15973843120)) (node (lf 9328459800) (lf 101166479114282) (lf 9328459800) (lf 9328459800))))) (node (node (node (node (lf 1138821) (lf 105562444922920) (lf 1071961177267748926) (lf 1138821)) (node (lf 95669055742090) (lf 981901273039798312) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062970472097464516) (lf 9150621005030519259220) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056371) (lf 5682263784414951669772) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 105562445267008) (lf 1302667) (lf 1302667)) (node (lf 3959873587) (lf 963864885371519020) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 1130488178797658132) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 999900281742016524) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 819749693805658136) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356211759) (lf 963875879145439290) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810637) (lf 1130525563401519142) (lf 1810637) (lf 1810637)) (node (lf 3424567) (lf 7453250300183650320406) (lf 3424567) (lf 3424567))) (node (node (lf 2617548835) (lf 1117010363385823256) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 8486529200181396406336) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 720658405899026440) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457383) (lf 828759099465662500) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409392645) (lf 864785695783780396) (lf 118754235842640) (lf 1409392645)) (node (lf 97318390292621) (lf 1117019159478976552) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 1117012562409242714) (lf 1827023) (lf 1827023)) (node (lf 7986798679) (lf 6051207673089068548108) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 112159515033676) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 1026920777309962294) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 137998776270870) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162391) (lf 6125012668180596998164) (lf 3162391) (lf 3162391))) (node (node (lf 86871821664394) (lf 954863182198259736) (lf 86871821664394) (lf 86871821664394)) (node (lf 1441187619047702560) (lf 112157300195386) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 14967054497) (lf 1130525564072607792) (lf 14967054497) (lf 14967054497)) (node (lf 3473729) (lf 7231844337501482516506) (lf 3473729) (lf 3473729))) (node (node (lf 55528357437477) (lf 981879282806915112) (lf 55528357437477) (lf 55528357437477)) (node (lf 126458200178882) (lf 8486457146985404858440) (lf 126458200178882) (lf 126458200178882)) (node (lf 13355938164705535475754) (lf 972865486348091400) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3506547) (lf 7453250308979743342630) (lf 3506547) (lf 3506547)))) (node (node (node (lf 79790579942186610048679940) (lf 918834388870463542) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449468971) (lf 1035922479140782124) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 87968782221320) (lf 14295916691) (lf 14295916691)) (node (lf 16712122584) (lf 7453178237092054122508) (lf 16712122584) (lf 16712122584))) (node (node (lf 14161207443) (lf 1117010364661170262) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 8412616117599299239990) (lf 135802102669463) (lf 135802102669463)) (node (lf 52233044189259) (lf 1130525562596212762) (lf 52233044189259) (lf 52233044189259)) (node (lf 3440925) (lf 6272631656766815633428) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 900825483422728216) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 125351439925306) (lf 13624713411) (lf 13624713411)) (node (lf 1035953273856082082) (lf 1130525565817438282) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260753) (lf 7453277323980437848090) (lf 3260753) (lf 3260753))) (node (node (lf 88859811120682653817520134) (lf 112155286781992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 50032947060803) (lf 1117002666804592712) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 999890383049900040) (lf 15906480301) (lf 15906480301)) (node (lf 3473789) (lf 91266445082662) (lf 3473789) (lf 3473789)))) (node (node (node (lf 112711552868493) (lf 125351036928011) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622125) (lf 900814490588217388) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 1130485979237498892) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986864191) (lf 6272640659568023879692) (lf 7986864191) (lf 7986864191))) (node (node (lf 47832447049751) (lf 136347495776263) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576050203) (lf 8043744286519220420662) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 1130494776941264932) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195179) (lf 999880488116797460) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 954875276826345496) (lf 12819095707) (lf 12819095707)) (node (lf 117111478853827) (lf 8486421113790339317824) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909249589412) (lf 765688905285599240) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473755) (lf 999900283084193824) (lf 3473755) (lf 3473755))) (node (node (lf 26940786647049) (lf 1116998268757737512) (lf 26940786647049) (lf 26940786647049)) (node (lf 1679437) (lf 1026932872340865100) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 122058139484168) (lf 958563) (lf 958563)) (node (lf 9328607256) (lf 7969876238833885413418) (lf 9328607256) (lf 9328607256))))) (node (node (node (node (lf 1204363) (lf 117657073008680) (lf 12348883024) (lf 1204363)) (node (lf 26941055131685) (lf 1117009263874179112) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 981902373625217110) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1126035161941164210) (lf 6272559594774731063308) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1695903) (lf 918844280247222283) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 9150566939844758159404) (lf 1466515) (lf 1466515)) (node (lf 14430134423) (lf 1130507970007253012) (lf 14430134423) (lf 14430134423)) (node (lf 3293449) (lf 909804097522712588) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 918828887084204056) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228341791) (lf 1116998268757737530) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 138001058709546) (lf 6376087631) (lf 6376087631)) (node (lf 3391803) (lf 101165136936982) (lf 3391803) (lf 3391803))) (node (node (lf 6644129827) (lf 1035953265466703896) (lf 6644129827) (lf 6644129827)) (node (lf 14430052547) (lf 9150620994035402981440) (lf 14430052547) (lf 14430052547)) (node (lf 66527500754985) (lf 972859988789870600) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391851) (lf 8781442902787499622436) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 954857688331354156) (lf 1071975465952804952) (lf 10000375941)) (node (lf 792728653582860428) (lf 7379517379178834346028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396576851988690042896) (lf 1117019159479009382) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130775) (lf 828744804203675660) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879587985) (lf 1035944469373550603) (lf 11879587985) (lf 11879587985)) (node (lf 11437260579116744491030) (lf 7527136373262611120182) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564384981) (lf 1130534358420930582) (lf 14564384981) (lf 14564384981)) (node (lf 3293463) (lf 7453178241490100633620) (lf 3293463) (lf 3293463))) (node (node (lf 981871590588432522) (lf 100062672109592) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691323553) (lf 1026937269984591930) (lf 106115691323553) (lf 106115691323553)) (node (lf 14899970208) (lf 138002266783818) (lf 14899970208) (lf 14899970208)) (node (lf 3195205) (lf 6272631660065350516762) (lf 3195205) (lf 3195205))) (node (node (lf 15369281699) (lf 1116987273641295912) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 8412679177889687191624) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 765702099425329160) (lf 1941613) (lf 1941613)) (node (lf 3408249) (lf 855785095410728998) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1138699) (lf 1026920777309929483) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 7527136367765052981292) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 138000118136840) (lf 14698569923) (lf 14698569923)) (node (lf 16711876792) (lf 6272613637970259607564) (lf 16711876792) (lf 16711876792))) (node (node (lf 1220629) (lf 119853881704459) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 7822338321638029361206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 1130494776672829472) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 6494019607249497178132) (lf 3244321) (lf 3244321))) (node (node (lf 6375612447) (lf 981890277923356696) (lf 6375612447) (lf 6375612447)) (node (lf 1728707) (lf 7527172407557188288576) (lf 1728707) (lf 1728707)) (node (lf 59930162520133) (lf 138003608223824) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424597) (lf 999900282681540634) (lf 3424597) (lf 3424597))) (node (node (lf 127005875364007) (lf 125351036928040) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979607107) (lf 8486457149184428113996) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960527) (lf 93463857414152) (lf 7449960527) (lf 7449960527)) (node (lf 3383707) (lf 7010555475006696325162) (lf 3383707) (lf 3383707)))) (node (node (node (lf 918828891447050372) (lf 9329000506) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416605713) (lf 8043699245025388494892) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 1130496974353940492) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640521278) (lf 6494019602851450667020) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 84023517546408279848181766) (lf 100059182333976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11584834534455803985946) (lf 9150548930943806783542) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9224371956382669815962) (lf 1130507971080994852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326251) (lf 828747003898052630) (lf 3326251) (lf 3326251))) (node (node (lf 14966841503) (lf 112157300195352) (lf 14966841503) (lf 14966841503)) (node (lf 125908377182403) (lf 8043735284817523802176) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 909804095508938760) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277151) (lf 87967910199328) (lf 3277151) (lf 3277151))) (node (node (lf 10920940892388331929636) (lf 981894675969933352) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162629) (lf 1117004865827848268) (lf 59928820162629) (lf 59928820162629)) (node (lf 974931) (lf 909834881834975240) (lf 974931) (lf 974931)) (node (lf 119856096296984) (lf 972870984980430890) (lf 119856096296984) (lf 119856096296984)))))))
set_option maxRecDepth 524288 in
private def p37016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32828f6c4c7097e28e450e86210c52194c22685030f7e11a43aec7d30eb9479e8f189f523ce185c8f4c2af2276333264ec113199a44ec64e51e7a3d6479c8f491c2a3d70c244f151e98c52188438e87df0f7a194c08d8912a3cf278c8e391e585d2273a8f1cce9199e447c65991cd193e044c48951db843634828ecc33123b647628f0c4bf0905477e8ed8b1ca3bb013c89081d322ea33228edc31d062a2b2a86cc305238e0cd486c871ca3b30c6455c51d7823231528e9c06b23a547560bb832ea3a7086410b8025013a44028e8c59720d1473e8e2834aa23f05d488f51cd80d6472e33091c9819a04f28e3c297063a0bf28e2c0bb22bd470e1778a38a383009400c91bf83920aca8ded13b055d41d683a8c54a3772a7c28e8a98a373092c1268d08a36f10ac8ce51b582f60b3c197513b819a44ea8d9c51b0a7d44560488097222946c68d891b318ea050463c51b38292050c64b51b1993233040a38c7aa35f09cc8d6c66d0be944ae0bd912aa3570aac6285191a322328c0ac8ca48bc3013c35886eb011a17840ed51a184e645aa8a4c20b011a452437b46898cc2428c6914683809e094404686af0d121ba435586830e124682898c06d04d2085c10d821d032a44c28d0d1a1224146a63dd86e8a34f07ac0f88c5aa34b1eec34d51a38cc2428c63451a1856e0c9c1988286a33f1984216919da14634428cdc04d011a459408051998fbe1c728cbc09f065d465633090a2a32702d40588c58a323056c0b08cc0a2d31bdc8b48282a31f185c3058171227a0b8c19746a58f9a1a928c6d11b050541b6304866b20da1ec28c5d1870cfd462631090e7230f19ac83687dca30b45c46af512f8c1244bc3c35183808201e28c0c065009e066c8b9820b0dce45fe3e686f6a2c7458c374517d809e45ca8b8c43722e145ee35587cb0d4545e6357808ca2ef10cc2985175832a086a8b9c19b03a945c633084a30a6145be330842d214634c288fc06b223d00260328223015600228b6c057000603e28b5c66d0be145a63e6870a8e231c4404651678f761aea8b2c6bb22c71eec35747118d62427407c4285811a1acc142868d8d1a1c4237ac16102ca32ea004c2510cc20a0488e8709001201343418cab0dea428c10585b11969458603180651991457e0349114a2bb1f2c35b515b809a00cc057811922b3015c88cc08d22321a5a8abc26d059a0782367c7a90d9d45561668326a2630934027808d223a1abc1988689064e1ba415b81d28dcb44c4372515382c203e28a8c7cb0dc9453e3e686caa29b068c10d514b811a1b2c8a4c7cd0d59451e0b88263067e0caa8a2d1190db9450e330914180d604ea89fc091052544f60b8833d065544ee0bb9100a273032c08451378d7a1ea4375513581f2015c899c6b722631f2c34b512f8fbe1ec2893c06d224d423e037908ea25b1a34376479f8fa61e7a88bd1171ac544ae1678108a2531bb4046868d0d65447e330911ea24f09a410b5125867a0c9a891c06b223d44860cd81d2a23f034c09f511d8502446e046870922331f2c35551178cc202e414087090d061aac04684252221445601f8078a22719842159111a146356a887c09101260cba886c26d221706840f0510985d61962883c26d220b06840f151038cde18541c28480a203198487fc06b027d43f621b8530a0ab18a482a50fb8c2a182c1d883b3086e1292194c66d0bd90c9e194809d064d43e613885e921ef027c19550f587021c6e28c84808d271a4c38d50f38986196a878c1ab035a187a877c4cf0cad43b623487630ca61a4634887c6a1d71cc419b50e98262053a34ac7bd0d2a1f74873c6290cfd43960c1834aa1c70a6c15750e18c820bac32d50df8c820bb432d50dd8e720cda86dc1a70055436634a8730a1af1cc434a87dd21ab18d433f50d3866e0b0c868c731219f1f7c38950cd8c42194a865c5130ce5432607a82c2a18f173c33947b58f6a1822862c6d70ebf1f0c3af47718ee21f7c36946c58d221b12861c045039143063bc87850e4942fe3ef8770a17b02fc149468f8d1e1c5c16150bb891e42e63ad87678fbe1d9a85bc2910516028a85ac025004e155a859c0f50921084e1348212a163133432b50af8ae619c424050ad8c6a0c6416050ab8c4a12a42258466a15300640138394a14f128c24e80dca14b0d7483b50a380de10c41ae83f4a14328245f185a517b9427e37287cb0e1142763d486bca137026c01550998c4615ac84bc66b0f161f0c3ea41a7834a069c30f50958c8610c41d8509388620eba848c06f18de423e21983f4a11b195c31e863f076d422e2f685f504ca422621d80a288c7034423150878a2e1072842c60d0c321292841c4250885420606580eea0ff145c210507d89a2197a83dc5d70ce541e63e58750a0ef01bc21883eea0eb31a426f8c6ea0e741bc15650718cd60cd43e887d30e6541be0e381bf005541b63ef87cea0d706a410950698c4219442b390678f7e1e263e98788a0cb08b4831c66b0e0a1ebc3eb50618c2a417e2eb905d8a2e19ca82dc61d0c1e05d40bb82e0a0b3147c275842d0cf5415e28283db09d1410e2c89042a0ab1944829c67d20a31ef4827c7df0fb94136310862d0966194a09cc0db0271412e310862f0ca5412622a84570055411e14b8313208b0c1417d50438352099c0f4504183a207fa327c6210c9d) (ReplayFast.packedGroup 6 0x483e065912a846f01a411b8216a2f745ec046520d8d5a0232905c4272413023483cc44520f21aaa903c2650bd948160368c9ea40747c419c52018286311464351ff80da08d410c515784de17ba677c1a122ad32e66778cb8a3fb469435351fb818e03e28fbc2f70411328605f8ca0a3d305dc8f2c263065532860b69101004a447c03586170c16451c65082e6a37b019410441ffa27607fc37887c4994309840518ca103c544ee310913a99431794194413b80d619841308293012204ea64cc06b23d13256185827b0671198e18283150669194e5a0806b0cc2479438e865305d2198a624c16902ce439c17e87c18fc21c7e3e9871e8cc72d0488f871d0c2e182c8de82e08ca72d0488f871d0c2e182c32982e105c605dc136832a8ca72d0438e8663192a32844a98963060a194c19a81fd05d626a431090550bb20ca2329c9531682447c33787330e6a1cec3e987c30e7a1c7c3e087e705fa17ec300867f0a3631244d48653094e14f264ad11f1932047c08c91cd1929326688f8ca5022a473464c4b41968231528f9c2e905c147b63ac872f0d512d065a08cd899ab330c64bc0bd04760a4a5a0cb41192e198c0fd8cd51999311603480bd0476460a5a0cccd18aa2d04622871d0cc60bac8f6895312c626a418a8305199e0b3466281f103ea0cd489d91f1a3c61cd28f6c115023e328c660816f05a633140f88ccb22d702fc0c94ca192a60c544b14b4181be2d0438e4c9f8352099c10d4b418c2e0ba4157471d8e3a32848f8916b192e2d048f68c9ea3e332840c191d7228547be13081e0a3cf19448f0c66b0f7e1f4c3e846f18f5e1bc2650cca116820c7438e4ca1a3c2218c330916b1942479464b4ca18e3a2d0464f91e723b2477c331811519420d048f78ccb03fa33628f7c86323d319848f251e790c619848f28c54a3c345ac6608c99223e329462c8115127d45ae33091c922d5475e0bc90d899df33bc652812518a533be08e811b18b132e665c8cef023231b28b5cb410e3a47648ef866322d6328c64f8c55023233346608341199607dc66ac2ab1985327e18e893e9683327c66a8ca3168245ae0658109169305bc0be90d89683327c66a8ca3192e2d2466b817d23ae2d048b5810ea3af039c4a94b4999aa325c3308b510a3a2d244a9916b01ce2d028b5c66f0c2a478286cc66f0a7d335664f887f0e3a47648ef83110cc2447c09d813d012205b400c80cd0692329464a814918ee0a3403c4c9f8e3a2ae415d863510fe19845a891d923be0c444a980f51692327c1a3834905de2d7486c80df21da2d04075813d1982046c25f8cd4a1db188422684b90a0643b2348c6910ec5436630b82b3195e337c0898c9a995f09848854c9f90fe19848f2871d23b2477c666834123591c7638e91e88fbb0cec193471d8e3a21fc3ee82ab23ee0c9c65789528fbb1c7486c87dd193e479c4a950d98e3a0c9c4a991f323dd1c7686c871d159647ec8f4833b23e245aa8dac617056545ae565833b067a33048b591b51946475c49f51fb9a7a1f7438e91f70556327c8f3893ea27718a4328471da1b244ec38e83271a7a1f741558c9f23ce258a38ec71d23d1472e30b91bc8e3b44ec33082ab05de472c3ee8ccf193e01ac8f389a90e3a47941a4471d852e19bc1a0830905fa1c7439387df0e7a1ef43f3904b21ce129c8fcc51b0a79472e31a833b23e60a5c3318ccb06120bf43908c550f8607c438b82c0a27743643318617055a0acc8e591f722760cec6618ccb03f233628fbc6170566198466791c980d647228e5c2f105de0c9c44b91cb199d47d63f087738fa61dca8f9c33b23e305dc8b5832ea3df333c64b833d198247b608f8c54995f037c8e58ccf067a32bc8eb8cc0a3d3185c8f48d3ca27b18bc32882c103e60cd286cc305227a0a5c17e87270e7a1f9c19883270cc634f43ee80f105e243546248305052e0bf439087c30e2e1c743ef87311a7a1f7486c90ad066e07ac0898cff0556327a624c51b0cc2182c30a899b0a3a31244ca513d86620c9c69e8ccf00d61f740788661127e0bc489e8d4b02f204fc0668c9f23cf0454632513d8cc22c0c30586150a36147457e8c49898e1292389d1670df1198e4f1866303061c4c4fa8315060a31244e790eba38e1c743ef90ea9893479c33088270cc605b409f80cd13c61c4c4fa8305062a44f407881830c2e182c8f68c4905c2327c19b87330e6a1f4c3e1871f0f820bf44898601022e194c8f751ed8cc6479c0b68713065609c419451e793c61c4c4fa83150cc6333c8a3817122d60caa389c6630e26479c667833d1999479e3318661104e47960b6813a8e2744f407889e30c2e182c188831d139e1c4c17051e38f861f0289ed13d1941470e359808ca27b198c4f187130fba451c89e916b84e245aa3eecccf223e32ca389c315063a47944fa466393c6198c1888315063a27d44e782e9068d198e413866123c6198c3898cc08cc7244c3ee91e3104e19846508caf0242198c1678ca30e2705dc09d46639942278c4e78327052e18d416187130e2a1f7c3e987bd0e3e0bf43318653238532be657817b223e0b3c08480cb192d32be651913b192932866578c9da23e3332511c76d0f0a1f923eed1e30cc228ac8f38331064e244c08d8113193a32848f68a230c66147433f87dd0fbe1ef482691ef85d628e2650ccd52276)) (q (ReplayFast.packedGroup 6 0x19848518ceb07ba0f6c67680b3011a1aac35787cb0f761d4435d86e9087e47ec02a92308dbb335c0b98cc08d6f0aec917825923ae027c04e86b70cf20c5428e8cdb156617a41d38cd9155e0f2c66946b7a45e0c54104c0c700c6146c07881570c16185428f851d23362acc25284c5125e014c55741cf839a03c48eb809d0cc2185c3058cc519be463c0b982e71a1e345c0e7820905091a6e18c8ab2850b0c6491741cf839a337c0b98d17236e0274078918f1a1e185c30582e723ae33140318157013e025c0258661039e342410d8217005208741fa8d1109be1a041468d0b0162093c14246818cc22b1418e8b18839f073466f81731a2e0274078918f1a1e475c662866105ee073c58c820989be46720e7c09d01e2073466f918f1a1e09540b98d17236e073c68581d7868234320e7d1d7198a018c0ab8091012e012c0588285043a088c10f8c7d230633da0e6c2090d0207348d681cf056e1f7468641cf84121a040e691d7198a04640578157009647ec35b87cb0dba06320e6c17f023202bc8eb8157013e025c025866103ae321c67c8d430dbe1b843dd87a90d0e1a6c35d86e90d621c3c69c805703e2073c0e68ccb1a6e018c063808d002a10ac1a692109a73046405781570096000400180fb1a7207c40e78d37011a10ac8ca8d309a73122c08c80af013e0274025805d077234e467d825322e644562be83b49a7302bc69c4d43823202bc0ab818c9a7309341434cf9823202bc0ab8cf8990f075c15b8119015e055c3ee8c8719fa33e664d8cd58d361eec36f818c990f475c9008ccc83af475c0ab9113190e332c666833b03ad321e0ab9113023202bc025806323f61adc35e81430f961ea40eb86970d621bac64d8d390676321a64dc04b03da00cc02b4c87990e311467e4681823202bc8eb815700961a0464d911319f2333c69791fb0d6e050c3e58cd519161a5c02c8c45006633fa67cc1570d02326c1048119015e060c04e80970096096489a81ed03ea350c10b911523f61aec0a187bb03ae1ca41a4832105ee31fc6228cf8a22b475c66c4d4399361a040c181d7051a0d2264dc68123ae082408c80af02ae02740258cc51a1e47ec6a186bb18fa05043dd8c9b0e5244548ed8d0904aa320e17b83208d03475c1048119015e02743408cc51a1e350c63e8141193644548ed8d0905ee48b46418942a45b326c686866d055609028edc21d009608dc11c8d0b19ee093c0fb80330502015c88cd1a50e19350e8eb81431989320e0a08c9b051a4452340d1d70576333c031916d015e03c40ab8091012e012c66a8d470d0200b40178033006a322c67f8d4300f201ec622821d081a486c6a281f1049a109488e4209823202bc07891d702ae024404b804b0662082415b832719060aec667806319aa45b46a38681005a00bc0198035191633fc6a1807b188a103490d8d4503e20934212911900b91a068eb8ccf018e018c0c18119015e055c04f8097009619bc33080590d2e1f2c34086b7002a03ec1a6848b07ea35142a1834f1a8646e61e883aea2db027404b81950336476a66ac18301e2475c0c08d470792335424a8d4899ab0ee404f83bf1a86330e1aa83ae99070cc410482b7064e0c6468742098662046405780f123ae055c02581d7198a018c8fd86b70d7a1f2c3d486970d6208240468c8319ee00cc02b81fb1a31320e0578091012e012c6418057005a00bc63e8c4500f2342c11c91b89907475c66282791a1631140a18c7c8413198430b860b236e345c0bf82e71a1e48bc8ec83dd2339075e08c80af23ae055c88982091996075c66191ff1992094c89a81f519b1075e08c80af23ae055c04f809d009607b40cb913522da096c3c08cdb0dda075a104c1572226335408c80af0096018c8fd86b70d7a1f2c3d486970d621bac1048c831a7200bc0f68056a227046405781f1049a44d2104c04b0232055c8fd86bd0f521bac35b87cb0d2e02bc04f809d0412444c89a805704b600140198d0703af075c8b7c57d0bd1444e0f681f52459341e69691ff1a0d0826025811902ae47ec35e87a90df61bac3588063015e027c048809d0336094c04681db0afa0a4c2f4821d0416082488985dd05ee05fc6a74cd5823202bc0ab809d0096335403191fb0d6e1af43e587a90d2e1ac4375923d03e207b40fa8d39192e341269cc157013e027467d819b04a602340ed916f0afa17a469c523d823202bc0ab809f013a012c89a8057049a094c12d8005006633ec0eb82370afa17a46964cd5823202bc8eb8157013a335489a824d04a6332c11b8cc899ab475c04e81f103da3354665523b84aa092c69752398b2217a291bc04b006a0f1402c51b78cc246da91ac0b319d948ce1998286a463027404b912103a645d68ba8ce0a26b012c8b687810dda074c0078005226945b6025869f0d7e45b28b1d16303b1475e0b691d6a45f198418a8ab4a45b3414915d1ff1a5548a633c8d2ca44f1ea43954cdd99c247fc66e5225815e33ca911c1f51a99451604691450319488604686ab0f961c24143521f846e31da90ec6610856428c65a521b9a5e0aec656511384a6066c03286b10dd602340ed857d0bba17a48898d68a3ab098c8ea521981960aba37ec7810df933ee67d8d1d229b01b48a65217859e1f7290ac2650bd1484e9098cdaa3ff068c8ff521385ee34b2908c3f51a61) (q (ReplayFast.packedGroup 6 0x353c06382f70265321e6598cb507be0f9a35ac6b5011931f633c8d5698f732ec26f8cb4988732fc2168cb48fbb10946b14007800e0ca2395c6612221001e003809f013a48e2387c6611a96428c26f8d448dbf1a2426f8d288dbb027c04880970cde1984336807900fa007402183f5082d1a16025811901f50f9e2d883e68d070adc0f0467584aa48222f0d1a50ea90f7e12a82f70022004c09983df041d1776355808c87cb48ec1278d2086a70f2c22243518cc2357c17cd0a3084a355a15ed1611992066c17a41cd8856354a003c00702de073486c42b98572096c12e8d0e8573346c12c8d4e8413087414141cf857a0ae48364007839a001c8eb8157013a025c0258ca3195232ec0318209243a073c655821b0346329c0f682f9197e096c1a882f50162029c90f8cac86a315fc65e42f9800e475c65181cd1976025c04f809d039e32ac10d8ca90346329c0f6921d0412018c0ab804b0cde17a42be82f905ea0964659918f0a7d0bd689481d4839f001c0e68cbb243a32a410491d71946018c0ab809f013a012c12982f5197e17a42be81cf03aa1bb43c086b3011a0be60598cb685eb001c6548253039a32ec90e820923ae328c0318c4302ae02740258661232a32d426f85b116a219d433c82f505f232cc8c78ca5015e023435687cd0dee1d1410583e507ce172c1a88353028a41b20e6c00702fa32a40e681cf83ea32f20e6c00702fa32a40bf8cb302e6329430b860b05ce07348ec82850412475c651806304b202bc0ab804b039e1bb43c086b3011a0f748ca8cb4839f096418c81d2839b001c0be8ca90412475c651806302fe32cc12c8173194a02bc30b860b05ce055c04f809d009619840e781d50afa17742f48cad197e428c65a842d011a1ab43e686f7039a32ac17b85b1041d177610491d71946018c65280af1966055c02582730692477c3878cbf0bba321a104c09d012e06540cd821b1955073e0be800702e6329405791d71946018c654817f196609640ab804b0dda1e04359808d0cc232dc8518425196907368eb817d194605cc652809d046e00260a18c76800f055c04e804b0c2e182c07881cd039e001c004831104b20aec17385e10d0a1b7434180a7041205cc36f923118f61ba411b87bb19c21ca4641420985760c4407891d703021cac06382bb04b2027c04e80970096082417b87dd03b2074c2be81950bd2086c91447dd82ae1bb43c086bf020214740c786808d070aec2f08685018e018c12c831101e2475c0ab804b0fba06043958683032e074c37687810d661afc046852302011f760ab82bb04b21784342804b02e61b7c91886ed0dd21e043dd869f0e520c8417b8cdd006633b402d83cb19e51cae18891d70302350469b83410d0204c455646dd839a073c0038009057603c430b860b06220b9c2f0868504b2012c13980b10dba1cac36f87dd1ad11b7e15d85e10d0a0c440b983490d021b7c56547dd80c609643ee8d2905ee27023eec157013e027404b86610436085c014821d07ea44742168d568e57012c12c82bb0bc202c436e868500c6475c0ab809d012e082433c91172426087410b46dd813e02742f4857d0d6e0762342c25923ae027404b86dd23ba1bb43c086b30d3e475c0ab804b19a63364059842707960234000805a8bc3475c0fa8cd903ea07b40f882bb04b2055c04f809d0096018c3428ce3244a33740cd82f706421ca439587bb0f521ba42f081db22de33d2342c1ed03e20aec12c81730fba1a0e04e820905ee33ec341834102621a02341cd1f23fe33f2104c66104122ad2004c1cf0d06488c8eb8683199e073467481cf01e2185c30582e7013a1a1463e8007199634f400486612146351426f89ee990f096c02580b1244100268eb8ccf00c645b40ab8091013a025c0258341243602c4126870f1a9e10bc88e821d042e3484004821f1916460c67f470f849a027c04e85e90afa075435bd09f050d1a0e04e80f1039a1a1463e8007039e475c8c78cc10e1e321c341824d04a6338c670828d224d1a0e8eb8cc100c6055c04f809d012e012c672833b19c602c43418cf50bd215f4143870d0f761ba40ea917322e91a0e671842f22621a0c6704007839a03c48eb809d0d6e1a140038ccf231e3302342c17302fe33a2003c6b7039e0734078809d000e07d46a6918f19e5001e04e80f1039a1adc63e8331039e027c04b866f0cc2185c305866d190e0b9c6658007049a094c90d8d21043608dc0148c8b07ea351c20e8d4507f6137c5064007a2da031c0318157013e012c3308d470166109c04686ab0d5a1abc3e587cd0f761a5c34287450dd207542be90a31a8a137c66d834d000e0ec41dc805a99b7024404b804b002a0f84016802f07ee01ec64547b38fa61ecc3044ccba2da018c0ab804b0cc2332c0e986ed0f021acc8518d45085602340598d469997027c04e80970cde1984336824d04a634bc690821b046e00a464583f51a8e10746a283fb138d321e0e781cd01e2027433786610cda463c19382b7232a33ac26f8c87049a094c6718ce1046e31ec676841d07f62832643c04b232a33ac215806302ae48c437687810d6648d40464c7d9a96463c67846b7839e073407891d70c2e182c18882bb05ce48bc8ec86b70dba1b7c3ee8ab3862a27023eec1f51acd1b7e15d82590dbd1c3e0fa8cf28dbf05cc03181570096) (ReplayFast.packedGroup 6 0x23435687cd0e8a04bc83c83c9192619d41f3816300c604bc35687cd0d960bdc09980c3000e328c6b28cbf8936042a649c3b900c6058c025808d0d5e1eec37486ad0f9a1b2c097834d0022004c1d88cbf026519d635687cd0e8a04bc0318cdf19b50f7e0b18063000e012c33082650bd2428c2be8ced07be19d40b1812f00c6001c025866104b2023435687cd0e8a136c1e58d591a560f841fd82f7192621d405e80a299e3012c04686ab0f961a5c02d800505e90f7e0b1806300960f7c33acd19079619d46844ced80da085c14780a287bf004c0b180630096096404682f50d5a07d40f687cd1ab2341436586f707be48aa63ec43906510f9e1f38c7c99bf19e46ab8d2907c208dc1fd8c90997f15f418e81da9957345c33c8d1a833f0d040c9412fa35a337c330812f000e32ac298819f197e19bc674c4950a85337e66f832899c71984298866f0c2e182c131914706560cbc2a1833b092e0b8a659d171092a32cc6a480c702c20474670c08d22ca03ea66fc12f033e32ac8d68cdd8cc2001c298866f0cda09948518495193e17a42a18069074e451c645841d1a9a35141fd83cb114132fe8a38d46995b19841fac06f07e932ae0978c8f88760ca20cfc12f000e067c05280b1014e02cc69986bd05ee323c0348437194e4654188851b0c2e182c6a991850e1e344c17382bb18822ae42d88d62994f098405146bd991e08dc692419f8cc2428c0cf4209877e10fa0cfc20905ee058c0978063000e012c330819f084614c42458ca722e2125465a8d55018e047407d86bd0f521bec6558ccb1ab610a46a94cab996a095418880070c2e182c68882e703360aec1078855226a177c0f88d5b188234c2653c12f0412067c17b842507ba198400384230a62146c003849512a61c3c08e8d5c9883099464f419f841209540b1812f00c6001c0258661011a1ab435787cd0f761b2c37b87450d7631040cf9171086e32d429880c70916125407d811d1aa93106104825500c6058c025808d0d5e1eec35d812f000e198421b8531091619dc6538225188213748b88cb4994f311c8d646778cc2001c21b85310916012c33b8495018e03ec08e8d64988f098491c4c418cc204bc00384370a62122c104825500c6058c025808d0d5e1eec35d86ad0f9a1bdc35587cb0ea20bdc28d82250336083c1ed84dd21061c3e8c28cb68cef45c465f44dd82c6018c26e44e1809617a42be870f1ac1136e0259208833f0bdc12a816300c6138426d83df0b620f8c107887f041a0fdc2e58199033e067410e8677061e01cc8368c41188e010403f46f58fc219ea104d1950dea0824214842d1aa5082637a825d02c604bc03180070096198404686af0f761aec104920522e210dc6558531018e122c24a80fb023a349a104c6f5025e1f7466e812f02c60974031804b011a1abc3dd86bb04120896003804b0cc245c421b8ca90a62031c245849501f6047468a420980da0974025808d0d5e1eec35d86ab0f961c2418880070cc2337c0508531091645c424a8cad03e208941048218844b1abc3dd86e90d561f2c34b804b005206540d181d503a615f415d90fb194e0ee41124cad8096486c69a8cad023a03fa66fc06d000e19bc330866d042e086c0d18247086e14c405184950176150a66ec06d025e001c12f8c9f8cde198421b85310146125405f85428fbb09740318163000e19846849171086e337465546f5825e1bd46ad87dd1a5a01b464f8d1b06220ae40b18063000e19848b88437197e337629880c70576122c8cd4cdb8d5e1eec3748d2d00da327c68d83110572001c0258d0704be07b40cb821b03a6009415b82bb021232fa37ac43b0dea332e1379238989b0aec89a4c4b849e096468546f5800e46b42d9c661087614c4245816300c619bc1329171092a150c05f80a300da348c6848d251956096421284dd818e0aec8cd423784be08da112c03300b508860178074839f0d0469f412f8652198485184dd1aae136c2708c4d0262018c0258d5f01661094097824904ca09bc138826b1a6e345c6a58d2903e2066c0b1808d0d5a1abc3e687bb0dee1ba48c6820f2242089411085b3039d04be26e8d571abe10940598007009610e40978d291896021c0b186f502b2352c678832f0656451c15b82db066234dc68b86b783e21ada625c5e90afa13746ab84250166018c02592391a2e359c129819b0e1f07d417a412f89ba357c0598063000e012c0368c9f042e086c68b821d0346028c681828f03da34dc126812f23191ade35b912089bb332c138870f199609bc132824909b2137426f81650262018c3308cdb2146312a660ccc10119312e0258c4b1aa634c468880b3084e066c0f8808d05ea1aac35686af0f961f343dd87090dee1ba4141820f03a61714110854b039d336e665826b09be1a22665c0070cde19843368439199601bc66e4ccb9996137c3378d45235a451c29f4ccb800e19bc330866d1996095466d806f086a33761f983f501460d5c66e842099b7137c0b280630096354c0598427011a1abc3dd86e9087217a42be92391a2235640fa91729997137c0b280631996336c3444ccb9a4601b464f821b032a068c6654cdd817a17d266dc06d04d6086c0148661086a0fd2665c04b1aa6344468084390166109c12c81ed0bd215f417a4cc18d5e469402d4cbd9ac619e46af4ca3997e)))) (q (q (ReplayFast.packedGroup 6 0x1a24004911f025a185c305801305c2075a009c009025a004c0ebc71d0d5648140038c6918be075c2d88c728277009c1cd40138d5600240038c6903ae31cc003920518be16c42168255223e314c0268c5902ba019c1308c6b07ca023435687cd0dee1d14174813b043a082c009819907c6316c1fd8c97189d1aae0048c990d551ace0038c628d571a24004911f0c2e182c17386aa8d6301340278ca88d5704b438e911f00d6001c62e8c6918b2314c12c815d0576194c63985b118be097c10d8025220205e4387465380ce013c003826518d60f94212808d0d5e1eec374865303b606540cd821b18bd194e132857d0b6710e42f444db82de028a1a8c1a103910026194800903af10e466541cf84d617a2097c3b908890146358808c801346b436586890652018c0e78157013e027404b86170c1617a42be80091a223564027825900a20b9c65a80c7057604bc0cd81d703b6355c37686e902e61e043dd8ceb0d7e1ca407c8189190504be691812f042e07bc14682f99566270a0ebc2bb018e0964027866105ee066c55a81db0a3a194c37640519aa6055c04f816f02fa136c17c808d0d561f2c3a8844507720ef41e38d511aaa0d5424d83ae8013073c04e8097000e19bc30b860b0cda1cac173805123fe08dc10b841d051a0a140eb817306a2317415d800886a30a1409887dc83af137c04e809f0bd215f403181571a061af464885b306a2345c6af8d6703de013412c80ad0571014630b860b0e560b9c0e78063000e01440eb81cd05ee31740b980070d660aec62946b38336013c04e809f0bd215f40ab866115722ad40ed83dd0dda1e0435983e5011900260048ca483af185c305872b05ce073c003818103ae1b7483a82848dbb0a3436e41d78cde19b435e841d0dbe0bdc3ee85b30576075a36fc6611a4a342463f86df07f60aec57147dd8cc22ae455a83db15611cae5a481ce83af075c14241cf839e1b2e0038c54839f073c344c00718c9073e03186cb039e01b412f8217043a08dc8ff8163000e31a40038c73085a317402786888e1f19e463746cb839e10e412f8cec8d7b19b4337841d0cc231ec65b8c7707f62ccc18e8ae28d13001c62e8c6b18b6313c12c803907f602b48bd80748ceb33a429846538f021afc08045b389be31ec15d8d16839f0ca40038c5504ca185c305865305ce19bc330866d039a10e42f485b3193e14c40348495074e10742a181cf1a8a351c6a68c8b1a920fec1e388a0839f198417b885510ea21fc436831907b6073c43545b38c2e182c17380070cc231746298c6520ea16ca329c329039a001c1328653017e10e4051917118aa001c33090750cea3192340c00718d1194e33791710a7d136e6a980b719d50f960038c59016e31aa0e6c00718bd0146028825504a6343a028c4db1a41001e0e683e5000e09b419782cd239607341f2800704da0cbc1668051199913868f491d506760b8a1f2d1ad039a014400386170c16098c195832f0676327417143df8096023402586af0f761aec34180f8839b07348d6431f87b627fa15ed23b07ca34720e6c32900a2001c1ef8051000e1a0421c831f04ca014400384e11996073464f82f8839b099421c85e90afa0c7c3448051000e012c30b860b193e33b485b81cd050a0b9c88f8cc519b209640fa82bc89c319bc330866d00d601a40378c79083a138466844db84b2342218fc051000e0c7c1efd143199d0c7e02880070d0210e466582650d1210e42f4857d07be095410180510ca6012c33786610cda428c26d806b00d233146688cd9083a10941ed81f510da0c7c15e44db8cc21a2485183df04aa01940288007009631040e682f9011a1aac3e587510d7a35641e584da8d7b1a24028865307b6420a344c051000e02cc340d14319a50f7e028800707be48148a18cc887bf0f7c1328051000e10e467686891a4a33246848d2b00ce109403582590796327c0e684da87bf029c05986bc839b059c0b58cbb223e335a097cd2323fe3402028c1cd016202cc6998051039a02bc1ef4051839a02cc05380b1025e19846998d470d7a0bdc4ee81cd025e1984028894c850b0a1434046b780961ada2d9c2f705762ad20e6d1ad065231f462381cc89c30fec45641cd98fa073400391470cde338c29f44dd8c4241521f3d14721b10f7e003826306560cec8a38ce48573458c046422584a644820e6c3df1a8e0f7c09780070cc2185c3058225039a16cc851917105ce310c6b1919f0576177c58141cd8cc2428c0e68d5e844b058c0978063000e012c1f385b30572023435787bb0d7608941f383df086e001c09785b305721984298848b0a36137438743e782c6018c1ef83e7197a001c1328ced1a26349412c819b09c10f9e1ef843919790f7e1ef83e70d96108c214842519ba1caa365c3e707be018c003804b0cc2323c2988cdd09160ae465946778f9a1d121f3c3df025e001c1f38429084a16cc39543e782c60f7c0978063000e012c337866107ce14c424585b30572023435686af0f9a1eec36586f70e8a1aec33b8225214645c424a84dd190e150c3ee80bf192701b412f80a287e701bc1f945b38cc209948518c9f0b6619d617b887487cf10dc1efc06318fa0be41ef8d4b1a1e0594194800704ca33b46a68d210796094c26d42f98cc2109c17c43df98fa0f7c15c8cab0cc2428c03181630096) (ReplayFast.packedGroup 6 0x34462818d109a7347c419b4d37894e433269ac6731a2b16fc68a4d338b7e19ca698c06300ce1404287851511ba344445f4d2fa3321b4a696c28d0be934ae8f0864e9a5317e43354d2783460852692c5d31a4723cc4748d2180ce01946894d1d846206dc4124d1ba3c61e8268bd1e32199345603380650b9a23a44798d138a9216ea181c297063a0c0a688c44d09d1343e03480bb0145342e28984fc9a130d548dc4d07808601ea682c3f307ea0d5c83f4d0382da04e2351d15d0d4534061278333064133fe01a80b103fa0f1402d4cfd82ea034c09b44f38bae107a09cc4f3027133ee06c813699f305d40844cf782ce0aec07c4cf588b2143c29384f699e70334676c16d026d33ae0e4829d055d00ee056803b080201d2625c21f0332312a674c5eb0ce5339601380cf01a20edc671c5870b1a187a66fc4d50a6133762ab861e99b7052472b4cd986c20d7c30f4cd78a2e105a372c6e503a9334e17b89008e271c4c107419f817e067a665c19719361b940e94cc585360ab265ec437076d32ee21385dc996f02f48af4cb5879232ce02c8cab8d4232a63ac8444833f05bc0cf4ca582fa0422651d0d10669328619d832498bf094c0cd8065009e45e48d48c5e993f09941494c9d813a064a64cc25722f1325e21485dc992314643394c7782fe31da647c0ef019e0ab2645c4c108a243d2643c5e30e5e1bba641c049072931f60858027075d31ee3ef839898f309342bf85e298ef09c48444c73886e0eba00ad09d002931c605d819298df024c048832a98db46643e74c6b86aa0e52634c2b7065d319e014839698cb069c0e44c6386aa0eda630c1710655317e0e982b706493176245857d076d316e8d2805a98b310e41aa83b0988f311c0844c558e7619aa629c27118a310e40514c4f84e20caa625c24b22d2082a624d0970ad1311e06a82ae98870d541cc4c418cd61cec19b47df86b60d6430f47db82ca17723ecc05722662c0a3ebc42908811f4e138832c8fa31a7c34682868d5f00fc35742e58c8e0b7a16ec2dd0c220b921f2c16b07c90bd602782f48573013c15c46b7849a1ada3e6c16118911f2e0ad915a8f87425425247bb80ca47da104c0b304111ed621384448f5f093c919413f82b604fa342c15b0d091eb60ad91128443018411047ab84a646023d4c6612121016e025805a80af012c02b40598096016202ec04b00b915a6311856883a7013c0e9407580c201d2105c065041504ce031813287c7019c1f141db809e076a0eac04f03a9076602781d88203013408040fb809a03ea07ec04d01f903fe02680fe81f3013407c43e180ce0f82235c62508d511be312846e88db189423644698c4a11a2107c065041d194631086508cab188432a44678c4a119a106c065041915ae311856a8acb188c2b245678c46159a3c5c7c30f691dae3e1876a8e2f1f0c38b46c38f861b0a3c2c7c30f151dbe3e987d08e931f4c3a447038fa61c0a36ac7d30da91a1e3dd86868e871eec3b745dd8f96177239ec7cb0e851cee39e873a8e4f1cf439347078e7a1c1a379c73d0de51b6e39e86da8d8f1cf436347798f0a1de23b6c7850ed91d8e3c287628e9f1e143a746d98f0a1b623d1c7af0f451e5e3d787968e9b1ebc3a647418f5e1d023c6c7af0f191a2e3ef868a8f3b1f7c3ce47938fbe1e4a397c72f0f591e6e397879a8f071cbc3c147598e5e1d623c0c7810f551e663c087988eff1ea43bf46e18f521b8239fc7cd0e7d1b8e3e686e28cd71f6c33547d58fb219aa3e8c7d10cd51f3e3e7866a8f731f5c33547b78faa19aa304c7b90c111ec63db86088d171ec430440158d160052343c68700292d2617b816304aa0c82112c04f04492c0e063804d22a52ace8ec91de956318fc879421380da084a1f7c06f07dd01fe034807e87e301bc1f8421b80da086a10ac06d0429085e0368216914301b4835421980da086227cc66109f113ee33084fa89fb198427e44f78cc213da03dc06900f501e6034807880fb01a403e413980d604e209bc06b026d04f6035813c89ff198427f401387aa004a3eec00723451d1631e86568e5b0d74849472b800e31b2387c00718cd1c160038c608def001c62e46ed800e316a374c00718b11b7e0038c528dbb001c62846c9800e313a35ec00718e11aee0b791388d631ebc38246af817601a403d905f00f11ab60b7810889931324355c63f0cad194e3298143028238a2329ce67028e3b42270c5d7082d0f9e0208069017601e21f2c51d0a3e466a15ec5390ce50a160b98530846f1e0439640138012185c3058013223e1382009c0130012075e131832f02fe0f9a009c6b3056e004c004826306760cac0bf9147000e317483a81d7000e19845158c9718b607bc63841d7800e31640eb8b40802700248a38013046e001c62a8c5903af050c627408d8f961b22009c00904c60cec1959147242e464404b800718ba317c12985b10ca631ca004c6b3001232640038c65000e31a4009808d240a0af40048067223e001c630919318a631640268167066647346288113228605e4637842b228902360038c65000e31a4004911f0c2e182c173801306920a14096871d07ba019c625911f0d62001c62e8c612326314c62c82bb02ce0ccc04689c30d5e469c3dd86bb235604fe062811301f1004e355800900d61984009816d027e009465091ee8027)) (q (ReplayFast.packedGroup 6 0xbc02c91fd0441434e18290d29fdb01b40358f5d1fda0bdc80950d38c5e0a5c18990d2a35718fc32d4ebb803e025c0844d4d9a9a1eda6b2cd6508cd34ae3108d2a9ca73aec0a48e52a34f05040a18e249cd3051c73451a384ce06a40f1519fa46e467689980f888eb02fc8ca81a123de191413081c9052617342a68573067e0a6c339861f055e0b8423a9080a32b09848825193943228241b689faa323171410387cf23320bea8c7c1af0362187a8c2c0650496470a8c1c0bf06820a4a8c0c3f107ea144c453517b80ce10ac2ee517583fa3f2a8b9c25902d645e28b8c11d01fd45be0bb8136a2db18c433e5169817e45960b880a28817102c3395163817e45860b980a2a2b710e41da5153804e34dc82480eea28b190c2a98594a287419c328513186160cda894c5490ad1449e0248c7aa24b0fec1fc8e26a243444c178511f9c5a047470a511da3ea1392889c63f098e195a163c0bb1c550afe15f8601058d312e2d88c4aa22316440f4510189860e52879c263052542ae059842519c1427e03682690145424e13681e09da303140638e169caf0adc8924ce1809a33826a5c049005534de2a98d358c8a187a698c437076911fe218847e9a3b05dc13483249a2b0c7482590510cfd23d6131832e91e70c3458a48e98a8e159a3c9c7930f0d237628a8672917f145424048b38c5243b2453c45909f121860668136873b3b441ce4749851a0d2a1cec749073a1e923a4ced110c20e761ce86d900c2018c0a881830ef21d2469885428e930e7436c806100c6054c3a488f5099a440445f4861873a218445f8625114e3b443ea48a790c222fc68a8667073a018c03088b30ef61b6c45348b380c6019c6988d111a69229e880815290c31d2447a84cd11ba218428c909311652186453886111d123761ce8ed10faa019c03285f71a950e763a488f50a16143428388bf11662374266845321ea0e72466c60b0ce5229e1ce85cd070a120443dc6190ae521862e088f29097114c87a4805899a2092380c30521e511fe1ae83b0873b11fc425830f073911fe453870108fe1d2e2e88672873b229c380839d10c2037c3a588e908fe21ec40288be90f7120469b87770d623472402c5c90c46444c1b78d65100a11ba3a5c74911ea195c45387010c1642ba380c515222222fa23fc7490e9623d21cec39d10f622fc430847f0e02212c2eb88cc9aab1e143d0487b873a1c0442585d7114e444443d8d359aba237243dc06300ce427c6884701873a1c0445f8d5510f634d26aac5c511e534d64539111073a34d41ab840b0a7610cc65686729a6b0d9c4538805114e218406f91110c4a019c6aa91131a473594237470187160c3c47485c91a3a1c043ce8e569a3b172403080651a390e76459850d07391d1e2e685f4873b22cc1ce909306ce019c03084050e8e1e7469a837f1a4534d6430839d08fe011c1cb85cd119b1d2447a86730e97182c32b439d916621840238367114e019c03088bf072a14241ab839d212610121cec06300ce1d2c3a3875f217e42ac68888cd19ea23721c9c393003a0e72692c6570c1a15d2430c8a710c222fc888806300ce34d468888dd0cc2349433951178c3615e26b2c7630fa934964538861117e444403380631a6a344446e86612226189403085bf1a4a22cc1b584050e8e1e7468a4d258b7e175c6b28d24a227142486388b29a6b218445f9111213e237433087770f4634d284fc74911ea444c1b3836f11d2173484f51138a0611343ba875f08ce201625b8804a223140469885170a1e1dd445988dd0ebe0dac226846d2203039c402509f8ae6183432b48618a2a209446e84830892114469b88cd0eea18cc28e876b213e1244307874911ea196c3a488f5100a03d41758860a13f12c440248258a22114c2414749a13e1efc89d8749104a23a284fc74911d21e7c4798d218b8234826a4c75d0f12159430184669a6f018c033844908a6114446e88cd09d7147427547499a9234dc3df87731a621d24459909f215f1734339509f80c6019c33090af11ba0e2c84f50fb88a6121a879c31505fd1d262e6850d1a6e1efc3b98d310e9235240338061212610141b390af0ce543660e182b2a15f018c03386150cc2121c46e909f9a2222fa43dc30710f5424613785e8a0f3191c1704e6788a2121269bcd4920f2424469b8e67212b0e142444d378c5234da849c5c311e5424628a8e67917e399c6a350798c52229c83c90cca1131ee43d185baa10718642ba857300920d641ca50799a92129c25a84af117e233428a907588a2120a6b3c79d0e0120962d288249a9335246b3850b117d359e6b388dd08a6352428086290a1a22cc83a8651219a129c24090f50716229c2d188e8a0eb352428688b31ace237433085010cca1efc3cf8d250ce541ae1c585789caf34844794d678a0e352606f806300c2395c33381530da6466472b866700c601946b388dd00ce42fc6a484e89caf395c768c30910f5399e25c88049caf037c310806300c235a63ea86d902a5359e3108d611abe34542e88d658f46212c18787b89ac7146c27c4d618b7e357e2878d5d8cc219ca6adc75f0e41356636c87d49aaf0e148574d538aa200aa6a8c7631a9f1f1c8664d4d8ebe11a26a5c5bb11e53526303830110f5351e31490cc9a8b09a41954d4386ce15926a0c5510a9e00aa69fc45309ed) (q (ReplayFast.packedGroup 6 0xbf47aa8f4306220aec1a384751e95229640f8839198e36ac04d80230ffe229425f84cb075d22966d580691d8e3fb425d84b3114a232c22891df21ea3cc47484ec78132025c1974cc79072207c66386211dfa3b84763850d1df622aa763c2971d8d3b8610385c5052e0c1c034801f002e01b42858c6d1d02051c0778ee09dfb231441c881f198e0c1c037806900d6142c77d88b70b9601cc72891db09f6478477e4ec7863a4642663c81f1072143c28b8cc7052e188410385c50a020c1c8c8866b18da0c443838ec72425331e40f85170a1e22dc8ed8cc68f631ec47a4c76308cd3d1e2848d169e7f172c8fb4efd8a364622763c34500e609cc1174e6d8bb219f26d2c76f1aa31efc32a4d33860e18843e387d52096472a41cd211106220e441f8d33107e0c24285862110763a2c3b787bf1aa1331e037806900d639446638f589aa3142c184862f1e7e433409884ab1d8d34ce28583090c5e188428b8d331e7e1dbc09887bf23ae43342558842907320c440f8ebb1b56211c037806900d61fcc0988e511eb23bfc07a884308a212fc7ae84bb107243d441d8cc787f63d6a40fd2111d760bbc6d2881f1cda21c44188099004207846638d51101a01bc00b802100d634cc77e883f1b5619cc42381311df6173441d884f03920f6c7a68f4703d63d5a77ec3090a163bf40988f3f8c423be277ec62f00de01ac42391d709f6210c28d84ab1a293bee2e792089aa30c2431786210a02354441f8dab0a32211c41d81311d163be63358727238d35466a884b90fe535462808d510fe6039c2348f41089a3b1e8eb88429d17170c4274cc790e202648c1833b101a00840f08831198e3ccc6d5884702622374037806b0b9a173c427884910760f6c2d28f629cff143428388ac9cef01a403685d523b9331e75c8e6305ee331a738c4cb090139b640f8dcd906621c6034806d051a47f240fc2ef1b4a484440f8855061e18bc310806f1cda3ccc437850b1b9a21d42878cf50ce621c42df84ab1a2d37366e686730a2e21b4039806f00d21fdc43f80e707b638a2736cdab0a2a21d43398dcd902608740378069002e00842e685cf10fe21e40e4886d036e01cc1ed8e709b67145425f90749b4f1e048e14d699d86050c70d481f9d7601a4036806b103e35a46d98da71d723ccc6d585191046206409880731c99369e1a0833d1d16369a6d9c06d013200840f080691b660aac75c8341067a369c2878517242601cc73f8d7703e239da6d9cdb3013200840f0821d00da3e0c6e68f8f03e63e526e6c06b00da3cfc04c91831cd936ce04c802103c208740368ec71b6637340fd8fb89b670264034806d03da487c6bb9183028636ca763c06d00d63be2745c1310a1e208a727c621063a41526b4c81f1d760bbc6d280990042078410e82071c9e0cec8c18d689cdf3a6c1138fa69ad31404183862110c639bc66380df1e66146445b85cb00e635a2663c06900d6331c7314e4f9c9e207a68bcd170f6d393e1038e4f1cdf143c8ed4e4f80d201ac7278efb0556201c28a8517118a22dc07380731c2d207e75d821d24223b1c1a0833d103e369c727921d1df5369e04c802103c201b40358efd1e923d3c7a98da70576486a40fc33d0682026401081e100da39bc7458f91103e487c6e681f71f65207e037806b10221fbc098882319ea13f427d8dab103e112428d8f351039487e0f681eb1bb93e4604c802103c201b47c18f8f1f2236fc90dc1f110213a2e33980170042087490d4e7f80d201b473f81471dbd39be19e8341043a01a417b8e8b243a39ba745c227043e3a2a90ec673002e008490dc5cd0391484e09888ac9c9f01a40358227043e393a737ce6f04463e62904c06f00d210727b6c5490acd3b1e9048eb9040e026404b832f23c2398a75cc06d1d723db40a181471d8d3db675c806900da387c0a08e5e9cdb01a40368e6d02863db2908c099012e01bc1978008a4133ccc6d5809b012e150c29f84bf0a6148063db91e31a8d47de2e288b69f233e4478582bb1f0546e61ed84e29fe311342344dab80de01ac2888daa9f6f3a9470a81431d4d3d1631d90c89e83112c25684689b4b3aec4418da50262239c28788831d76369409888e710ce01bc03591b909f613f446b851b0892114c464880b1e6b142c31d80f5095a039c24890b908d13cce00f801701dd3c5e10383db1fe23c5c15d8fb69e03152410383db0b753bee034806d00d6392479f82231e8136ae22984fc9b4b01b40358dab23ee369415588fb040e3d4c19e8eb89b4b47dc6d5809900420784416806900da01ac4058f011c923d1477d8f3f1b4a088c19d833d02323cca780c06d00d623ec1038ef99b4e07b47a44dab90ce214c18e8daa998f331c15d8ea51df2052471a4dab80d201b4035880b23fa0cec1a08f011e6a04646d54cc780d201ac7978eb70292392a636c06d00d60c046638c6ca3fb174412151fb8f461c8a8fbc31d10cd3cc603988ac9d7301a4036806b1c9a3cc40a48eb8a3eb1e8c2db51e1863a218a8efc31d10b947760e18244a30f461c33e5191860e46428edc13111c1475e0378cf5108d469e30d82b29cc701a40358e539cc6394a766c62f23ad398e8d38ecd028e398a8ecc71f0e291a3e34787e29ca7394c79a51d7858643348eac6930f9147363478720a397171443151b980de01ac22c84fca36f) (ReplayFast.packedGroup 6 0x17e42dd877709d142263e79089217e49f20d8c1b1034615d294dd29b0fc54a9e1c18e40a24705d4891446388c6187a952c45d0c3d43b607390ec8d2b1a5486652a38a96176c2de52a1862a2d6294fc4d10a754a7669c904aa537478c89d529982da028a94bc28d0be14a563b787bf22754a4e3149068a5231efc327528f8c464a3a3e0c7c10cf94a3e2e0854921113b862858ee090cf142c4334fb981663ee2699c50d1a65345631a8d14a4a702cc9294efb8b2e3bea917c0b9050d45ce027917299cb10e467246b781621ada734c5c11cd143a618490e8807300e49175231809e48c27c7c1651f1d3ab62e08eaca2d3098c8b444eb889e13aa946c5cf0be91eee12a87baa51702dc3da47af816a1eba738c5151ce10d3e212834ea51305e491e528782de042a894c5c1225132fe0698cbea22309bc888528586324352941c17f0fa533e60698cf88443029c11047a9800e1ea2940c0630cc2019c8518cd0a4ff198409e80272282027c1fa8177001104e60bc81389d17172c74548a184ce228293ec60309d149ee21b84951a1149e6348904ca4ef132c29d5275899a196a939c367117d49c62608480a4df132c936c453117d49ae2cd81b70b9223a2934c26103cd499e0d081e4a4cb04649045263a26601627adc33d22413cee0cd8f5a91e70c244794e6986e244a272cce591cd23cea930c5150905497e2838984a4bb02fc2a0525b8c8e19141d952598c8e128c171525786e20dbc4fc5255982e0dc45fe50fd893a43f2929c3c9088949460d181c8a49f143c22984f8a49b05e443050e98a0e43a21f0c61f0fbe0dd62aa802a869f0d3c1fc83e0807b00f41de856306e9492e069912aa49317441495247808601e2922c5c70ac93bee31585471df61942921c5c720d1490628c848688cf140c2268466a47f19ec82890cca47b13d487f523b82b602d467052398eba119a72cc1490282396291bc60f0c3a0b9a91ac33d0649353e316848f0eda353a919c619090d48c6030824d01561ad23d6c2bb0f5948be1148074a45b17347205047840e411a915c62d219948a628a80eea44b02c40f8824d0bba338434b800300ad488e0cd82f4a2fb094c8be4ccb83da332a385c69522751b8e371870aa44346a40ea521f8236056c0c64e0780261a026c0ce0707fa36027f8c5031fe148762a485c10acd486e2a685749bd737ac6ec52138a8e1592904c259189947de8ae80f8a3c317646d1c6290cf5362618a90e69ae314443394d6f88d6362c6b581431b1111ae2358d71028e368a235c149028235ba071c63b0896038c23551df8b9a15ca8eec03500b20dd439f86989073172441c42ed8c820bb432c51db8baa19ca88bc63f222d475e2258466a233446414151cb9bea046c6cc51ab83b644dc080511785de19627bbc1191eed43d618c90d51eff0cd47bec73b0fcd37ae0f58dea9ee73df41e28f7e9b733dcc6dc81f51f01415611a82929f2f07c40f68f96a02f17540e19117055934060ae8d009fdb093417a4cbf82ea32fa7dcc43f18b7316c3aa4fb788720ec27d9c095012617a21f7c35707dd3e4687881e09f1f137c0994f8382c2031c0804f6386ca187a7adc25303b53d5e06b849f0221369e0b38100990f019c2d8819b1b4e321c0ea4da79b4e3d5610586ff0e5e178a6d3c27d1b4e178a7a9cd390ca93d3e3af87349e9b187c7a1c43506ca0fc279ac7b90f4616d23bbc7a30eed3cc608582e69e03042c00f80a29dfb078c01080a29df71efc3c485649dc301cc18788669d8f114475dc6470c3d39462e38e509d5b0dbc752c5490ac939461b685a30ac939160b8909e9a670c3c6994e418a9a15ca71ac74f0f1d34ce2e58073198f1ee43a6840691970a7c07582b2914b0de41c4802a90cf0554862846c8277006409d48638b920c2c0db827b04652136021807e9087176c2c1483f90e20052372c6e500b5005600a8855013200840f0881f10663aec04b806918da21b40398e3f1cf20aec1978e9081c71d6c3b38490802b207c75d80e3002a03a44318843107e196c426884e907f01bc034801f002e01ac26680ef107e1fcc22580e701ea3cd47528ead1f6e146c26f853909f6211a426c09b0132025c31e884d0bd20cbc2ed831d202d218e40f80e90136025c035886309aa04c42988f5f10ce081c28e88d290cf01b40358f5090c7207c18e8863040e03a4037806b11c2234c6d5850f09f613f4462851b08923cd440348638132025c036832f1fc92176285885b81ce3d0200ac015103e214c63688b900e6216c10388fa90b701a40368e8090b31e1439048578aea186c1564839836e15aa418c1311ea11fa62e18f0087af0f5c72283f91c810f5e1fd83fd1e4d081612985dc827f18f432c40e3802a219c40f80e30262218c41840e9898e46aa071c81f0132025c037806b10ba143c27d84fd065e183c32d8537068d005640f8ebb00de01ac41c88a511962164285801510ba143c67a84fb09fa216c28d84490c5a12ac699876d091d005642c850b23961fa4183862100d2017c036806b026219ac3e786db217e3444636885700e60f5c7268e3502a6054410280e901c6005409f4c6d8a2e3bea465cdab10ba04c4431c06d00d63d441038862914b484466388dd10723aec908881f052e0c1c3108069002e01ac2df88a50a0e04c43358c6d1ca23bfc3938223044e))))) (q (q (q (ReplayFast.packedGroup 6 0xc744e953f984de078a829d0f900113ffe31490529ecf3ffc81282f71ecd321e12d8c86a7ef2d6c18a8b9ea47f18a491f5225809e48929facb1f063a2b329f9c3950a9e15d29f8c8cb05660a740154ac99596176c56453dd83ee07ac6e841b18362086a9edd3dd27b540066fc900103e23f2a9f7c64708ba0a8c30f53ed8a364a6a9f5c2b505660a6c178469b862a1a6a790d3eb1e41411618a9044a7d704546fd4de79f763e5c6f353e986320c5455d53e79676147459e53e5819e034430f53b18c524ec29f0d3e11f7607d46f353e3940e287c2548a24a15b0a5c0e890aca7c307cc0fe8dd09e8f18842558f46a5374a6c6d153dba7b62e1a9eed3dd09564f7425c895ca79f4f3c25584b9131d4f7e314914288cb18a4311914308ca4a52603cc07095612e44ca53dd96fa12cc4ad53cf930a12cc60044b189624f3c25b84ad17890fa61f49086a7b72e3c256896487d334141f4908e9243248425a84b91239248653784bb12414f669ec84b5097225ca9eccbb90976262a4c1c4b50976260a491d3d9095612e449153d9951212cc4904c07980e12cc4c553d7a7ae12d42558bc2a7af2ee42578c06a7ab2d842578b7ca7a70dbc9be53d18c861652258cc09131a12c45dd53cf92ea12a44cb53cd95222a64256892c8ed718ec22783db0a0a1474859876b09c54f2e5b18abd01ea255a728c5491ca14f263188c2aa78f024c048832ca78b0d541d953c38a9216d2859c51d21654f0628d92849cdb18a43f08e6ca77f18bc8a153bd8c8a16529ddc1b5276542ce22790b2a74b0dc49d253b9898a150a9dbc51b0a814ed632092f0a6bb4d743e753b385e20ab29d8c6330c6a2bfa9d7cf7d0cf94eb633b8752a75718f49785377889e4dda9d4c4d10a854e9e04a8530a74b0dbc5d753a386da169c41c53a1894e412a82bc50520ad154e321861f06eb154c1ba539f8b9e0e0420b539da66200aa9cdc62f2619288e024839700520722248ca2309214e6630384e4a61b15242e0930c8d2b18a434a52d5a5aa159a9abc30b26ad419e2e09066a72f130483a539580923192986c5a526194e4e2e78420a7231c0c399538f86e24b4c734538d8b921704555538ba3da10fa9c4c5a513914abe957937e9edb06dc7b6865497ef188c5fb4a8f8b92170454750678c9e3db68338f6ca2630c2c62a9130a6ef18ec07a9376a11342247345377a6ee13929c3c31906694e16028877f0a494476319844f0a3a447433f53838c8244229c0c63523154dfe2a485b6a6fb425c752537b84624de63838790a3eb1ee42a491f48b0707442c153778ed612429bac4351ec60fd23bbc7770b694dce23690891d494dc6361873497ef2fdc3db52e78fbe0e5a551d2e715454dbe53281b713dd4afe31192bea6db42242b54f4986e23d229b5c51b0e154da67a7846ea0a7414c86653678ec61f1c6a3536588b641ba9b1c43307e54d8622d861ea6bf0f541b38416a6bb42fc272535b8c622f029acc3890aed09fe13f827700a14d5e13d90f4a6ab10cc1f853538a9a15da9a8c5cd24354d3e2ec851b1b454d362e6857aa6974d2c2e585c3151d4d2e5f085c514f54d2600d8029072934d62a68d34a68f4d1c2ce859f13f54d1e5db85a914354d1613d83349a2f188468b50ab80ce42aa82bc7cf217e415a9a1c35707e14d069a085c30b8a2a1a9a0caab0b962ffa7bfcf7f0cf94cfe28e8da2a67b165499dc439075d4a9e2e992a6a6730d5c83b4775891e1dae3b58774a66f17642f7533584f607fa999c2610bdd4cc632285550c3d4cbe05e8078a65b168c4f3532ba0ce193a994c5a5138d4c9e288845309022094992c357008e0e5a900c62124014c8e321861ea617170498550dd8db2437286bd0d7066d4c860248045090d4c7e18c9070a63b09ec838531b8b9a17b294bc5d1252d4c662f692490be54c5e2ec82730be1450e2e091431d494c562e4876e9e933d24752506d86de3ab47a4cf490f1d15762ae906ca6271e1439a53118bb618c433d530f889a35926a4c3711a914c360db9068a617171453352c3a40e4b0a984c5170a754b4e969878ea60f14243dc51d18a8e18ac8e853058a96176c2c04d538af615d41c78d52a60709cc2fa5207a40e17d290ad2150be94c0632282e2a5ff1cd4361812aa5fb02fc64e82929acb18946b252fb80e2055297cc7650d8e04aa97bc18919294bd62028e350ad14bce2ec85eca5e3134432b52ef880a38d475252c98c564b22972d2e507e14bb6020807ea5d709cc2f94f6386c63d8a973c5c125cd4b96050809525c94ba62a585db0b6939b673685ec97ef1e147344aa3954617242e38a8495472a8c2e58bf6a5cf17142e18a80a5cb0a4c96752e3a0c608c23a7c0730faa1d3c20252e1808201ea96fc50d17c54b762868b6ea5b70c6419b52d984e6090296bc5c30b822fe296ad0670ca94b4e3b1846ea5a304b445352cf886a17c2966c183024d4b2e0388246a593165c32852c78b8e3bea962c35d08620fc2961c4350bd14b0618c8aeca57f15242e092bda12e159a95dc2710be13cd62a485c11e694ae6257896ea56f16a42ce8a2ea56b1e1489452b38c6614748c552b183124aaa957c7a10f0a3a92956ccf30a794a76189929ca5570c6494e5203a4064332689c5c11a254aa631a83190cf949f631786508fcb1f9433d50898ec61e3a2fbd0890bee) (ReplayFast.packedGroup 6 0x16a769c26b04353b3e28c84889d8b0db49224e658c4a142c3b74e559caa051c0a08e649cab39540a48f369d6f3adc70e4ec19c5a3b040a18ed29d7b3af40a18ece9d6f3adc0a18ec49e7b05240a38f3ca9a30aac1a554bf806652faa67c1fd00b9472e01980589e37472c09281191e35533606380faa99714542a154c9a31e0852a63c43309ea0fbaa62c1832987145429f54c188660fbaa5fc1f700ad52f693f86caa9774c9c27e54b9805e0162a5bc5d10b9e29e40398baea96b14540c1854324f614faa59c98100e624b2a41c019290552c614b82fca95f05e409b522f82fa043a88dc251223648baa56c98117da03d45745483804e0e5aa40c24b050d50de2ea8572a84306a413381e0a6cf034ca1b527788620d741db522b86a246be14d82e9008a0aba88cc35726a944262e88240a203032c08641e784de079a6aec17b021d2a0e294853a950312e42858d1694fb02c488c805a8d231a449154a41884a110241dc51524ed0bb628580e708dd0afe41d89b3057e0bb45208a870b4a16a45408a6d26a248b40e3836706f20e1481f8a7b0a160abc06f891f09724d9c2374a4185da04fc15f42ed857e26cc1768a41150e16942d48a8114da48b42e6838514f60bc448f84b90bea17b41a085d907a24edc91f4a41857e26cc5208a810b4e4eac5364a418e8a0bbc9a8922d0b9a071c52085f51d5e0d5488083ae948348b41e88744857f26cc1768a411506167c2d0859b03a22a1c5368a8125e2132453e907d123e03d41778a5f0c1618348ef8367070a0c648578a7b057e140425694810e290bb61769383150d0bb64d9859f0b4a2a0c54093510c8a26cc1768a7d22122a1c2d285a9150229b491685cd06ce0e1453d94830a02140c6ae8a7e85db191417691af22122a1a176c9b3053620ec17682e9150e1694540854d0d6650828d7c91f053620ec52f89b30b3e16942d48a83150229b42a6922d26a250841b3838514f6293425c8305235d52ae31585db0cf50d9630c84f909fa0d949aa52f9a5f211ba96dc30d25b552a630e861109494f3649193cca94f146421054a585d2438aa51c3090edd528631083090a1a4a52a4fc2e91989521e2a4878d0f46521c2b350cb8cc2432a6d2c6210a1a0c346d2549d8092367a860d0c109c947d631191f4a90712aca418d468d1f18d434790d4a93730f42e38bfea93302e42204cc180963302a4bd0f103c9391e0368069047e203201ec3f9007935b67238d6d03ea38e2a4ac0b100b53dde34e80589e3b3c747bb8df6819303240628468a9270a5c16054918bb248fa162c7b30e2a0b12a47d097248936ee08a81131b7552362858d2aa9171e4c2c25489852e0c4c1605487a6fe06d41018240a90b187c23982b2a9071efca40c75d23ad51fe2e6947d870a3902a3dc3f30b9e3412a3cd18f043551d62c893f8a53f145c94f522f84a248ba9e1c11328e94e7e2e093c2a6ff17049bf506b8a324e7a752c5c11d4902ae2e9906a807302ac01c52a58a1e4a920dec5d5037951de0659286a2a7428c004513d8052454a388c6212279106e02687108833106c3388418a8eb056ca175473877e00d402c54718dd61a7402b800503a94c563119314a8df188c3b7546d8a0a1edaa35c047215203baa34c62d0966193aa33c0470729519614f82ae9a7334e4328521584ca458a772d2150bd937d67728df5022a3c6a20fc06900de107a9eed03d27b9518e168861ea8c3179c2f9545f8a9e0dfc2b953f3a7e615ea987c503261d51765b485db16d5516e8a38008a79318a49e4458f8b1e187aa2cc44d08d924be18a892ea8af05fc1955455a0ee00220dec551037a15d2a29d2050b2a51462f3821aa89f05b487f544d87e60022a25c55128614d8632393609fb33ebc70781ed1fb151267d985f08513091412382890435511e14d8d36a88b081c380543f840e08b29ead3d5095612d45b152a58a4e229a1e7c055079d46be3308629219a1f2439d87bf0eba4a94a1f8315235e0cd2a1fca4f08ce294a952ca6108ce29927f0c5cb0b8a2cda7cdceaf0be53e4e2e585c516f13a3632192a49b3f01bc6cf4e878cc250fa739ce731fc23a341138f9a9ce739cc10f82291d0d39ce73982231f25510e18c83151475510618a82fca87f40f475d543d811e0264149421784be085a75dc4591d7550ee9e883ae9d5f02847575439840e0beaa1bc175021544fe04e913ea1e731bc87954359f66327aa19c0490ae550c62e685749d5f02541494d9f86ae00aa6c8cd9f1da6364408c8eaea85f031407d542d851a091a782c271065d367e6db8d9f023e3c126dbc113022a36daa15c28d04820d24a14c2690435509e004833b235950966568008a8470b8c16f817b02155086a069365a7ba4d929a2c30b2689507e15586b2a74f02449d353c98c664f22a0ec26d03c5506e13885e8a83310dc1d854179f6617caa0ac17d01b9504e3108da4a8230c1418a8336a81f0c148e3540d85363aeaa05c307238d50267db85f2a80f117406e4f21a6aa13f2774cf211dd15016322903d0c3d4fd62e681c324354fa69f493f4a8070c5455753fb8b9608ca7cbc355207d0be69fd82f89bcf379c6e18f971f0d50065c3831516854ffe17193fd81ae187a9eec647254940fe14e829f005540f615093fc9bcf4f746f35025a07e409433c903ca7fb0a8c01553fb8632)) (q (ReplayFast.packedGroup 6 0x128487848d79eea36d408e8f02918b047409181251d4d23064608227043e38f2460ce3704463c3245ec107116f191c25248ada24a3bba1fec8ad1de20ff471548ad88020fe471448a38166316c43c4897823203fa449c43928ea164401483b690ff495461d475380920e6a33bc0a7236d0f8e1fc88790b621d4c33b83e290f30fe4520487184b607d4678486f816632d2435cc2b0b4a288242ac5a513fd21264248fa51f9607b46fc4849909207d40f78dc290933e1c0fd8dd0906f4f8480044ef82f213bc8a04833925e24c240ec1ef03ea372a40cc8191ed607d46d7481983f607bc6d84281850220747c28819050220747c28dc0904f078c17348238632500a40ec28103f207ec0f78dce903307cc6de48178296218a409c63326b520362e38a6c8813102427694c08fff142c2868bde8ff7170c82b47f788a24c8a3f9c62120e11fa63168f468eef112c2558468883f174c20f4653889a11ae0738468864b224c32987770ffe235c3f4880d0fee0c943f785a5100639dc40382070fe50c963fb88d711261ddc3fd832519b636ac310806900d606244098817103a11ac2d285a90b3e07f445e88a311820ce473b92a71e7d205e44987771b5601a40358ecb1d660bdc40e8e531b1607d41668eb690271ddc04c809700d201ac0738eb305ee0cac72947f791ae224c3bb87fb1b560264047886f0fee039c0c488131b1616940fe88791b7e3b22192c7770132025c19288551cc5203644986530eee3ae23f4c7fb0fd23ae23fdd4a5107d1fa643587e91cee225c10388368fd321ac3fd880d040e225a329c7ff18da194c41987e90ff7235c43888168fd3336c46b86211d161ee43d1880d10321fa446d88790ff623b23f4c8d70b4a208c41387e91025203646b88490b4a2032419cc6d0ca6206444988d700de01ac43f85a51046209c40988330fdd21fe037806b11b621e440188ed106704c40c483db1e711fee10388468ca7194c2e68c6d1cee20cc3fd484f8b9a2372419c06f00d621fc15f884f10660f6c0988cd111b921fe0378069115a22dc03988c510fe0f6c64688dc918b01ac09882071682237245bc86d040e22da456c06d00d6211c436813119922372423c06f00d201b403580731d0639341ed813110fd1fee034806d115a211c03988e118fe2372329c893003e005c0778e770ca6211c4708eb88ca731b400b801f01de224c034806b1d72194c3fd8dcd118a22dc43f884f01ce01cc0988e169b9b54541ed82be99b70c3418783091b9a21aa455ce591d811ffe3ff8dab0a16143463688aa8fff31b473f47fb8ffe1fec1ed88068ca701bc034806b0ca63afc66d8f38aa3f132c2a14ebf80de01a403586531d7d54761c2887b1ce1107e28c838b083d22c61c2927090eb21d443683db10fd206646b88b10b4a2062908c4cb24c13cfe399876f1d173cfc74582be9127025c04792110325205e44985a5102d48a6335873b2821484641f949f004221c400b81c9107e5294908806f0b9a19cc004833f2359484600f801724511dde6d58f3289c70f6c2e1877709c53cd62e785ec9db30bbc09f4e8585d6484404c808f249219ca6eec22704463b6246bc09b0046235c88983af27560eda46bcf3510a631b445c806d11f601a403580731106081c726813111ce31b445c80731bba01bc034806d00d636ac28792a509f6232446b851b0c66220c1038e851d060fe485d84ad1015377628485051bb93cd663688b911f621c42e88ff51abe226c473850507b63cd44414ff58ba217b279ac3050bb239dc4788f2d8c463cd2761c5cd1dc93ad61038ff490ab0c5442a4d699ad23ad272dce5b1e5a051c7614f8583ea07f40fd8f84aa37081c44155198132025c19551fd80d201b48fe5517889e1392470c875040e2382a8ac20710ea0f6c4364e5d828e39726dfce77052535e66df95151ae6087c6bc55158446089c6e055138a1e13f27fac5db1fe93776a8988c890ab0c6442a4dbf9aee36fc1148ddcaa2736ac4734d538ba6354aa88c47f0839543e2e98572a46714641c59233015554362e1850d0edd342e013845f1a1652bc27b532ba6563a9259ec5070a162cf21f5c3eb0a5213daa85c245017a01ea9d7c315275e5042a84c53b2a0f19c42f65505898a540e293853aaa0303140b480fa9c6b0cf494144078b8e101c71a856a85e70bcc27254ffa25e1592a7ec0b328e53ee61fd8fb8a6fb17049be4d398c5e34e2a7dc4390bd9331e2e38cc6a9f3433c3e754f79bd617b2a7ac4b9132153ce2f385eea23702e488d54f18c8a0b9a2c1c6390b0553be0f392690bdd53b61829070a9d7011c9f554e984da44340f081ab0559539e0db921ca9cb125439654e386c613c41fa549385be0b8c0bd93ff1d8e042aa1fc307287d319e00d8c66a7bb00fc03f5215853a0ab28eac5d50ae93ef628c838b09013e2e9ee802a9bd710ec90a4dc9863a18bc2cf86e323aa44ea371c1d129250a061408deb1b910a0614081f103da3e72140cf8b03ee3ef20dcc1f903d637620ccc0b104960664019821f03ee0a0437181b89ae319846b844918c66124433f54e1a84a0d5c00454df9b66145425f94dd808e120285dd1d7089642eaa6dc31d052e0bea8dcc44f237153662e9857aa9af033406884f8a4e311449384e4b8292050472554d59856269c2568c16a9a709640ec4f37814e) (q (ReplayFast.packedGroup 6 0x46948ae889701f2122c0058cd3112638ca7c2ced11eeb05b402c4cf782ce01347688001000600cc07c8e1b22ce46542c88e3319a710a412e917890e307c4a4a43df815e05d60928058802335ac0088e2b02db0f2c71840119c563b440088e1d02da109c7178d6b1de20f7a0b6cd6b02da38647158ed10022387443880630002002c70b817502ee3854712811924c633da438c16d1c3238ac7688cd3002238740ab8e3103ea0f7c6788e2f04b23894438805d1eab1a843ac928a82db38ac7688cd3002238740ab816d02e235ac70b8e2500c609646788ef183ea38c2768c0b31ad5334e6b5857d002238740ab809f013a38c427885e91c652c0e899805c90e305c40bd8e190232385239fc253160513c60fa825b09e10f7e0088e1d02ae05f40bf81731c2a38949328e18816319c42fa4083816235aa008c0111b9a020a01ecdbd1c4900460088e331c2a35ac39f803d07bd19e61e68e30802351d46b586791c3200444384679807a3852008c1a11c3600cc0d48e1f00ca00440ab8e1902e2389412a8e311c560f2c059842719810f7e70c81711c4a05cc71783df28ea3bc21efce1902e238940b68e17002206a46698e1e807b35ac00880af02320f7c71994750342386c01980570d2e457401e815702ee3d5476880fa87bf35ac08c80af02ae1eb41ef86790002000c019841b1c36094412b8b039c4247fc70f4679823200441ef80af02ae19e402b800b233919e639f804b0022055c05783df0fb2456470b825d02ee3892008cd6b00221cfc7198e53034251d2008ce311ad6055c04e8c751eea07ec0fe8e2f1c36388c710910b05a60b3416482b705aa385471280111c3205b48c18e171da208d45818e1f0d720bdc8a78f8f026619e471484d526ea38ca7bac17d02fe05cc70a80111c31394e70d81fb1c611cfe39f81191c2a05ec712817d1991391628a84868e7f38640b88e2502e633221efc2b70107027472981e0807b38c4008cd6b010638cc00881fb07be386a008c0831c66004415b859103cd00460418e331ad602bc0ab809f1c8a386c01987d900ae385c34b869902f2457439f8e2f112e03e4245848d002238b42c88d0924ee389c714803d1c55391604183df1c65020e6b580af1c4a020c70b817919911f2e3e584eda842019470f43df813a16448824083830603c4096818100c6020c04f8d6b18ea0f7c01481a111b6386c1db81fb0b261f2c878842d29c638a21efc0831ad61eb4063806302ae02741ef4083813e024404e8d6b0106095c12e82511c3e389471081a91c8a05ec0bb8e191c2a385c08c91ff1c3600cc0fd86830fb1099e19280a3213e09b41318e1f1c3a3884032819b04ce02c47f684ed079638aa7b5c4231c560f2c05984449eaf02cc6604f558b22122c0148f3e9e8f14dc0604f3f88720eda0d5c2571c66092c710859103553ce6a108e1e9e1b02fc26d4f03999238ca778c6791c65336e1dc83c507620d547134c53803a4cea133c3250afe314c71940b99c6610a405c857d0492028424583a719b6385402681671de238741338e1f230a1e042f185b10cf238a4717852721453bc60b3804d05763bbc8bc919b2352003c0ed4eef801600348d54cdb8756336a765c1db226e3e0a643c42d190d332e06a93fc835735ac05f8e191c5602940498ccb1c3a06ac76581e2835702946b58e2b017e38646658e1d0126078c0528d6b1c5602fc70c8ccb1c3a06ac0d680290232056c025809518ea0ec41db88ed0772122c71691cb0d2e1a748d2915d0dc2398c07f921f1c4a0adc19893c69d9731d421284271c5238bc46d92769997019408c815b04a607b466587cb24120adc21384291c4638947178e331d930cec9414ec182323afe0848e149d73128c7174eb3aa2614c2753c5f50ce2150a745c57f1c6139fe0ae824f0bb9398e032825522f139660428089084a109c2148e291c5e38cc03792771bd610247104d4b8fbe352a72bc17d0215394e0d081ab056538f6059805a9b9f02e42224dcd85a6388a6e1c3b90e59370612b8f549b7f10cca714dbd859a388a6dac065244536c670f8c799a3a385a0f9c1f31c6121c60b98e2e8e5f13d485144ed8afe07cc8be86ef0e5e21c42d884ed1c5121c663c87ad885238aa17ac24d009e0bd48c68195033608741098e1e89e315fc205887089db07cc1b2d0a309da0d9471244ed82d6058c71784f51c2d0d96715835d0afe02240ab8325049a31d43d68e1702c2059470a8e2f094613c427692770216043c00c82b7280a076437783650eb20fdca4c47ad89ea38bc0b48e150dcb492c71141119c5615f4126840b064a09cc63a8cf10852109c7198e2f081238640608c771c4a1eb470a817d09460444396440b8002003437244098afa164470e8e31049a07cc7158d6b0796161c71484090815161e033842519e104461d083a7064a07cc2c3857d02220adca6991510d2e016c016810b01ae5012204c53708120f4a205ce311ad6164470e81f3049a539439684a31c2a313488f91351c4a395c711440986aa4d542048c75081504460888f5701aa338a626ce15223e31326d7c1f71c35336e1d78cd18946332633c8e2e996b0ab48718c8d808a03ba63fc1fd03ee3eba62dd2a117352d065c08315167d24be4978ac7063a2c6a497c319062a2ada476c4990926187a470d443147a0c7452448db893a) (ReplayFast.packedGroup 6 0x3854026803d0186009c1b2826104c6097c70e8e251c3e059c03281f3238645e21b2c1591c2a00f4061801f0022028c05280bf1c5635ac70c811902b603e420d909d00021a747ba432182b238540128c7502d2056c0b08e2f1c32385c68180d90b26078a028c06502b2385401e80c3003e0094008816700a238841908e1d04c2083465380bf1ad6386408c836508360f763d6858f1c650d9613080250d050c8610681591c2a0aec0cd80511c42059c032804d007a030c013801f002207cc37c9179041e177c7198265014635ac11bc0bf1c3238c408c924b226901460ac8e1502ce0194026803d0186009c11b8e2900a2387415d820d03e645e42128e2a80a30144106c43708723c0a028cc7500a2385c06c80db0b2608dc7148065004e00941db83b10da2122c1dc842d041a38cc15b9110846f014470b80db01b20194013802518ea10c41b28e1d0b260edc1d886d109160ee4367820d82b238540b3803d0186369c35c86bf213a45fc11b869d064235ac1ee820f041a001413d805a87bb177c8488e3286cb10c40288e1702b238540b38065009a00f4061802703360aec0f986f90e5245e48de832104f61cbc1128e2f0dd6148c84e8da683e7459c8d4810118ba3cea028c1591c2a059c06181f3026613548d580c302b238540b381f3026600f403284d506ca014470e82bb07ca38bc0cd804d004e10241db848b23363e0c1ee8712881315f46438f3b1c661bac20492271a0238621b2c437086238bc26f8e2880a3019401e81591c2a059c026812d0d9a014484e91850f02009c01283651c661b442be90a31c5216c42f146d182b238540b3803d0186009c01283b70916466c367c2b703c90d96137859106c91b360ac8027004a108c36691110b220a8ca0383b68d9b38cc21691aa83e7056470a816700ca013401e86cd0d9e459c02881f31c3a1bec13786d0969335ac3ddccff1c611bee21181591c2a009c01283650dcf1644368c7ad1c650d960f483b7056e122c7c141f38da208dc37e86cd2352066c15d87bb03a609ec5a44159807a030c01380d31c2e018c1b2815903e638cc132827104d609bc7108e251c3e387404182f7009e1b9c90f8e2f200238a47c7842b22951b9e0f98e3301ae035463a8ce283e70d940f98e2104be098470f8e1d0df61b9c678857d236e45f2678c36503e6388406982631c4a03540508027076e429c66446fb81a6385c1b281f31c42098c712825f1c3e0bdc1308e1d03360564050803d0186009c8bf914f041e04cc2d8926283e70d9405080d701aa009c0128c7503e638742c983b7020a07920f9c1f301061bec717842f1ad605641b280a1002213c41dc8c7d1c62126c634c3cd1c5913c62788e308df71eb40418d6b02b2034c70b8063007a0d94050802709460edc1d7857d077233c20acc3650142024c0698e17003e02240b2815902c638bc70c8e2518ee45a41368e331ad6388470e81f10022099e1338e3086cb034c70b8027003e449470e9057242e49947198eb31c5231a470c8f0d1c421bec0b28e2f09460ebc1dc83651c611bee00f801120ae028c6348e19058e49947198f0d1c4210a490b80a50df638948928e1d01a6385c031922305e931a69328e330f5a31a2911d2651c6644947458e1c98d3034c70b8159224a38749328e331d16449470e80d31c2e018c01e801f0022415c05180a5242e1bec6348e249d67004437d8e251d6604141974eb3a4ca38cc21683d5242e007c00890570146029437d8e25224a38740698e1701ae00f401383b70afa488c7598e2ea4cb415c37d8e2501ae035463a8ce32835488e031816518d331a415c5217a24a483670e91b7a49638c282bc6fb1c4a449470e905703e6388490b8e22a0af415c70f80d31c2e035c21b8431087238bc27f8e291c66137c2d88a2a8df7034c70b80c3004a1bec90686cf244610ec21a91b71c5d488e37d80d701aa31d46719222a4c713541fa8e28a49707d46b552238bd21bea8dbce291f1e0bdc8db5001a0023cfa90fc4a31e7d483637d91c301a6385c0b191251c3a013c03180d701aa00f463a8051241638bc71584251c52128c6719276a417109c71546fb8df6470e7688e2aa36f086c70f46fb9c66034c70b8163224a38740278063007a030c01380250436387c0cd82f70df6083c2d88e290f5a0144367813309aa423c66446fb80c600f406186fb22fe1b3c9068133085a13548d5d0a31c5144966e691248b27162c2c9861ea24b00940f0403da24a092401281e1224a46ac719825d007946ae8928249004a163e2c881e28b1316242c751259c3a094c70f824920af009410d5001886a46027f6c5e11b9d1b960b4816502d6385470b86e51c493ebe213886e9f4b00440854f8582be482a7b5c57f04b607d40ea86ef0eb23daa12bc02500223afc2148ed10afa00a463a804d1f0a3e9470e82610352164c7c88e1f00ca095c8e185dd0f021d442f185b11c5210c485183f108b20fdc6e184409f4b3e1476881950042004412d8fa500ca019c70f8e2904be068c2188e1b014635ac05f81ed1c32075408c91510d2e326a7d2c25b009a10a47688195002245e48d481db0576388c712826319413e16010816902b6059c7178e191c4a10dc8b4425982ce46940268ed11cc6387c34b800b0bba096470e85912345334e0b3804d1da2046467b8f850d2e)))) (q (q (ReplayFast.packedGroup 6 0x389c7158d6b011200b417a8e1d084a0efc714810124ed0ede01e80110216128c0ed42f585ea09bc975802c86cb0a946a542f5805a09cc0088e31064a028c17a802d04e60f92016ce21005a38c2169ce2505763afa12fc035077e228a12bc25f20a907ce0ec8e18832f3b0470c40db879207ca016c02d0afa036c70e82d31ad5036e0168325002215fc1db8e32805b0c946b5801107c600b40fa81fb1c3a386c7118ca719de38947198437199100b61f18e33064a35ac008802d1c3a096c0cb8c930146387c8e1826300ca45f471291a904ae036c70a816705761eb41b242579ad60f141e68e271c5a49ec3d691731c5d00b620483e31c660c940088ca7084600f41d48e2b0a4600b484d81dd04ad148e6b58e2b07963b440f944099ad6102470e82d385a638aa278d0f103c510261f18e33064a00440cb8c930146387c8e1826322fa38948a886971ad6336c6b5805d00b600d406d8e27223e0d541e883b0832f35ac7b5819b1c3e47fc0cb8e1a87c70c9400883b784ca31421a9ceb91c290c8601e8fa485eb38840418439086238cc71481e3034206a470d8e1f03f2312a169c1e91c5e109c76891951c3600cc71883cb03f607ce655805a83d3004421b81f304c207a477e41f383e638b41e4843718ea388416983b70916128c46d8e15223e102434b915d03ca078c15b826d01fe059c71242d383e638b41e48ed100520d341aa835d1c4e38a421291a327f2387c1f18e3283e710dc93d816d092a389c1db9277006a008c7148e3103e638840fe88a283e7004465381e9a4d202fc70c8e2b03b3388c15b82d3059a38546698e2482b307c41268083007a00448d291a900ba076488f82b7021104460418444820307c412680830afa161c71481111c6103ce70a81671899036e01e801119a2042a028c26100a1021627a8530810301949028e1e80a336f40f0403d9ad604042be80db056e056470a803d004e007c0288e1d057638947118085010205a40ad816101e638bc70c8e17086e0cf468e91691c3e38840cd81f103aa454434b805d07720ebc24a8c691c6102160ac8e1501b6014470e8e23057638946b58085020215f415b803d002207a40f98ca11c4107ce01e8083010a04042be8d6b03e236d470f81591c2a036c15d8e25056e0bd40f98063066231e20f9c08305ea0a1c00692210e1907a613182691c42387c04181f11b6901466b5808501b60adc0ac8e15009a00948f7942103c238c47108e1f04da020c0fe8e2502ce01448c283130d1a5202042c0851ad5076e71584271c5d021606d82b702b23854012801103b6021408c87ad1c46386471991111c3a0aec0f98e2483b7108c06d82b7003e009400881db012638c40fe81f51c42329c70e41db83c20d4a042c1db010a022421181010afa056470a803d0186009c02e83b9075e122c07d909d28e21b9c70e41db8112108c06d82b702b23854061869722ba454407d848b1c56109421484271cb238a47198e2f0642387471882bb03ea076c7128e231d9203020edc1010afa036c0ac8e1500220aec8be8e25213e387a080ce2b004e04041d883b702b2385400f81e91c5e12546b5911f03b602240ad81671c3238948b48e211ad63b441dc8e311956533a0edc02702020edc0f48e2f092a05646b5911f1da20ec41dc848b1c2a00f406180fb03b642ac84e8e290d3a0c8402e83539de238720f4ced102b238540b484271ad6076e013810107620ee41db848b02b2385401e80c303b603ec670909d00023dda0edc02702020ec406d82b702b2385400881191c4638640f48e1d0576076c7128e3303e70cf43e941e9804a0792080c0db056e056470a803d0186009c01280a1084610dc218843903d238bc7148e2b1c6638740b480671da20aec7128e23020233840ed83b31eb635ac08c8e1883b70ee42788d6a820338ac76881591c2a013421184371c5e05a401e84311c52019c2ee869701b6009c24580f5091a0ecc71683d11c4e51cc6b540db81b610dc71781591c2a108c0b48e2b1da200f42188e2900ce013435a87591ad603f61a98e3081b738ac01380db076215f41d78159007a3b440808e2f092a38b46b5852301fa447c1e48e210d7e42740f9912d0d3a387402c800503b5148e01380db075e040471784951c5a056407e909d223e0f2434e840882033b4401380db076215f41d7845d0916056470a803d018631d40b484272336018c7778e171c3a03642c940db82b20ee406d909d0d3a35ac0808e1d03e63884204911f07a210b63dd8e268813020ca678e30864305640128429084e38cc717911105461cbca7180dc83e700940f9826107b904066b580db213a1a7435f912d077200f40ec81011c4202140f94101877200f4778810100b507660f88871020300140e940db8772056470a8027002231d42168e2502020204044816902b605840f98e2f1c32385c71080d901b635ac1908e1d03e203f41db81d919c60b1c133c2671c6503f60ac8e150186122c24a911f01f9076601e8027076e15f40ec8ca90ddd0c861368320820310b471283b902b2385401e80c3004e007c08080f909160edc6b5857d023238647158e3122d23b4472c8408885b0ee40ac8e15007a030c01381671b4e03e424583b70afa35ac08c8e191c5638c472c8ed103e610261b28e1d07cb16442f9436583ea102c15c41f382b2) (q (ReplayFast.packedGroup 6 0x3470c8119005a029401e81a922de385c3ec80331c3608d41094057805a38ac0088e1d001e020c70a8d6b001a386408c80050116021c052825d19ee38cc02b869704b247da008c0831c2a35ac0068e19023200b405280111c36326c3508759000a38ac04580fc80230014126873e801f48340068e19000a35ac0088e25049e388471581d9001d003601680bf00173884002824f1c4a092c70f82511c66093470e8dbd20850016041802d014a35ac0028081001603dc1638e59084e10a40068e2f1c66387424a80f31c4638d4712400b817238846b581f10016387207bc0b9018200b2005c0b91c4200146b5800b1b5d02e604080050112020c70a802d014a35ac05f87ad1c5638647198427001a04647178e1d1c463b240808e248103001404480831c2a00b40528d6b056e020470e8237000a0adc0408e1d1c56109c71780890106385401680a51ad6388406081f11cb244d424a911e810338ac006cd6b084e10a47178e330b2207a2005c1a1005a024c1ee40058016001470e800d002336f46b5910d1ca500360028e1d0016020c70a802d012635ac008800d0232388c70c82cd2469003600680831c2a058470b800b007a45ba006c0051c3a02040418e15005a02946b5804b22b2000c019841b1c360adc0b64005801635ac0418e15000a388c08c8e19067a03da002d1b7005a02940068e2101f20cc43e891b7005a02946b580570172000400240f9801603de016809300220caa05cc02d010638540ad8e19058e05a471780a51ad651cc02e8e27079249ec7164005801a38848db80831c2a00b405280951ad6012c2ee917922b2489434b91a9000a122c02e81d507724452006d1b70016020c70a802d014a35ac05f8e1902b644d471182b70676003403280631b6100360418e15005a02fc70c815b1c56029404a8d6b009617748ac8697000600d405c8ce11c4e083c716400b8106385401680a51ad638940b3800d1c4202fc70c81190016040470e400b810638546b5802d001a388405f8e19001632bc70d87cb001f35ac6578e52801b002c6b5800d03ee07c40888e1b03423872006c02d014a35ac02580831c2a38940b3800d22f246a48b385dd0d2e002c04a80f71c4e03e470e82bb0572065c2be800f1b4e122c63140f9801635ac07c80331c3605b60d0802d0126078207cc00b0106385471281671ad6012c01680a5001a177434b8093007a00448ac8ec11c320b1c885816d1c3503de6b5803501f100360058e25010638540168093007a01940338001001a387c71480f71c36068ca4e8e27022203e434b9151032e442c70e41978576074a088c02d012635ac0f881e11c3903e601680a51ad600f400881db00ae0b1c0cb40f78016020c70a8e251ad607dc07b8e1d0576203a07bc4ed0017389407b8e1d03e608347138e2b007a019470f81a900ce38a4016949d1c36002c00082b7010638540b380a5012a35ac0888e2101f2447c0b6869722ba369c107c48b1a1105b66b581f7005a02940b6805a81f303e489994be841b07cc0058001056e020c70a8167005a02946b5820d1c4202fc7158e19077e04648ce8058841b07cc0328e1f005a02946b58b490d3e1a3471881fd0506087445041f3810638540b3802d014a35ac02585dd0d2e38ac08881f3085a38820f9c0831c2a059c6b5802d014a023c01e8c750222388471182c905aa056470d803303ee05b466041598342352a088c02d1ad602fc0f940f7810638547128167005a02946b580f702033bc490440f7856e020c70a8e2502ce00b405280951ad6447c08c8e19058e02fc71081f101ee04046848e26820300d40ed83bf19821a5c006915103a503de04181cb0c8e0a6c1734083805a020c19084a30936497205cc3c9024a0172041c321093638b46b586790642128c717849b1ad638840418e1d005a02940ac87550f6a38aa041c03d00223734084402d817200b421b86e51c5d00b605c8d6b022238540b4815b1c5e38640168537223d00b66b5802d05ea38740f880b9022238540b38e250022427c70f810101061a5c8a8822501ee242a088c1010641020e0808e2b1ad600b417a8e1d03e2020c0ed805d1c4e0ee46614101841a389405c81011ad600b417a8e1d03e200440888e1502c205a470b8e2f00d631dc13341119c56040417a8e1d005a35ac24d8e2d079205643aa8110841b02e40b3816b06a502e67158101005a0bd470e824d1ad607c4041803d0022083c70f80b91c4e00d41df81db19821a5c033800d22a238a40e98431056e427c16940b9841e387c0368e2b020200b417a8e1d049a35ac0f88083009600441aa820d22f2019c7148431213e028c712826b1c660a1c2be80b91b86102a143c2f51c3a3a2c1ce420d841e387c0368e2b005a00441db820d0762427c05183af1c4a09ac05c420d9ad6012c016808305ea387412684311c5207c421b8e2f22f61c241438331041e387c008820d1a8a3892107ce2b020200b417a8e1d049a35ac0f8808300960044032819b1b6a46148bc857d0dfa46940ed8e2706aa0edc23f8fb7076238a471980a10b62446c1078331062a317c71243b79ad600b417a8e1d03e238ac8d281db1c4e0ee41e8815883b700d41df8e3c820338ac9058e2f005a0bd470e824d010635ac0f883b7020203cc7128429084a38cc714806f18ed04060ed927b092a) (ReplayFast.packedGroup 6 0x120a7c1c6110c3616527bec41d248e105a7bbcf7717f2172c5524f778b92171c5434f75a71a2a942e28c3c9ed717242e382be9eb73ef430c80aa90e321c419b4ca38626328c8564f538c464df27a4c31321d53ce686e90e88c5718ac2cf865091830c5478d46bf849602d4460428386260a5c31787150e661efc38882c105860cdc19a93c3016a093435f868d05053cde0c18c409e4b14bc45e4eab81be36ca6c7cd8f023a3aaa6c3c11b1b0d08fe034823e86570cac13192ba9e370cdc78ad1f1227507160e285729e17041406e4f079e0e16942d48b669e0f4cb44f841c59a8207142bd4f038a1604c42268efda18252c23c0c1310a0e1e02778c31921ad3bbe22888be9dc3060c8fc48b381ce22ca754c4bf1d5236ca768c3150f9e462c8cc86011b993b3e18994b09d933b546dd8f068f8711643e14ec59706176c5c24ec193be17044f14ca7994e351a3e1c7c309ed3afe28d80f10d1d3aee29393089d73471c28d92d08f8711643e188a69d670c5434a4ea9a54a149c9564e8f8c22185c30e947885f752c417d8d99226e45f2745d24d19da1502742c72f09f9396606c813c891f113c28e848e9ca70c7486a4775889e1dd471d4cd38b8e334a329c5030ca5210e3188842912f056c44b4d0b85de3a121f6c3ed1a1538f62e2943e9c7714148dc41b983ee06e2541c50f150538d621494989c6707c48ba4033879600ca718c5d721950fae28783ea99af173c66b4e2f814e52e2716c28d221138ae0178f369c531744a164d3f8a2234fa713c45129bd389600987dc9c4719848a94e21804644f270fc29b26c911962e084649c3b1744a1547b18c4a1ec270dc2a327fd38662e882889c2f17047a44bf78b8e2fda70ac5c725e937d631990b29bb714249c74db7822e36da6e6c3052881371e3308eba8963260c2584dc38b824aba6dec2a1266136d62d192b69b631cb420e4daf808a436a6cfc26122c536660b094cc9b1b10ac1fc834f275a0822109c1a3042500ce01981fb1c7909ae1358d269ad71454266853a89db183430d861309d9358e28b85d30706105a50eca1d0b4a304a450c4c31141356607a81268dc718e43714d4d83c646542a885749a930a443a34d4586de42ea696c0e725f1348e63183d29a3b173c6b841b383ba06ca681c2971e8934063128d4c99ef18cc18a86631efa19fa678c50702624d7266dc1892821334e2848d48843f189410f4cd18c424a522c1c5470b05332631185990a8e171c84b8ec49977142c07392790eed32a60c4904d194f47c4a0847e58a2e14fa3b6c6330896123c3b687e499430dc422580e71dc132762e085c914d1210e2a5884299370c3c039850d20c608ca643c555043531e60e193ea98eb0e0c8ef498398ea12bc4c14c7598ea12cc25c8bb098eb25a4255896a98d353dc2fa48c180ca4522389c713118238ea62fc453097e149c9528cf506ae1f0e67e87c284db0b84171826d09e1317635e86ed03de1bda628cf6f1e2204646e84c4d85d63312625c2ef055a184432c4b4982620c240c4831321d234bca5848db899a197a46bcd410ae5228e26186aa9143114483a8481008e0d541cb4871a1a20b02419d0f127f1207614b87b280af015c2ca47d983da07ec7ea47d38876506a3e8c2ab05c51f2e30d82a305421eee45291de8f6b17049e947ad870653623c0d0e70fc21c7c3b9939905f91d3e187830914b508de21982368e7f1894691472f826e04f40bc84f68e5338041fd8dfe8df30f5c79246e78dce1be4507471380e2230478582291e291c3666c83ae8e13006c01280ee8dfb024c64e46fb804a00a49a48d5307311be68c986e706d62802377c04718f51b9e92b91928dcb02ec03e46d18842144c1fa84188d9f0dc49b946cd8a5a15022dbc5b723f60bea35cc29b0d07511c9ce46798ba235c22f1cd41286d177e1848d5921d1163e0e193f08b0f0334a2745778176148e01f807a89db33641d9447588c2117c837442d8d362b0a211c5cb0b8e2a6a20dc02500320722205c3091a2d102628c90c687cb173c82e43e38b8247d21eec3dd1fba3ec40f68e1287bb20746ed81fb1f190ede7c481f51b8d0e3618981891a710d4e2e88d2c8643469c2bb42f586e2491216ac38d24810b4e2a69358859346bca4f42c783120cdc39d850d0cd50a1e0c48f52824f195409386c50f8d099e80a8fef05ee3d8212cc29b293e0ba4a528345068e0b7c0228474846f0d5c1fa422586122c6210fc50b01ce3532107c06f08664582008c0111d1e39d410f8e88841b37d40f98ea9024636620f9c11d022e36320f4c09d03c50766146834483ab094c6da41d39e36235a0d5c4511f7906a618785cb0e9d065e18785cb00e61434971416d87023b3a088c61923bd04062ea857881fb0b0c24690d481f30c7414b80f509663b3207bc207052e0c7418382fa81e7502c18e812d1ac61a5205cc3192689021e1888ffe81070c2c98a4081838203b415940578c36183416f4051884e05ac2ee404384e2459201ec0cd21fd00b64198319063a250a008c0111fc6089c7ce40118452088c7ca400f816e32ea006c261195e5294149400b8086367a002c00d056e004470e80831c2a0014016800b195e386c0d58f38801b002c0088e1d000a020c70a802d00ae38940068e1f0356386c0d08050801b015c71280111c3a003c0418e151ad6))) (q (ReplayFast.packedGroup 6 0x2c823becb291de23f8c28d91f92612470a3bbd1f71a8e1efc3de871f2532495ca5890a71a8e1efc38f94b10f7a495c95581890b5704c44b6457fa3ee489456b8aaf157a15fc25386290c4214542d59411030625a429e8acf0a361c462e3850d231516ae31087330e62413c6c4851b26122b3c2e3850d294515fe6538189126503c63bb8ad5094e47dc91292a1052e03c42bf8b6127aa142c2d585c716be4c2475d851b0f022d922d5c62119a2165c91a8b688aff129c141818312d215fc5d185c70a1a49e22bfc4a70506060c4b4818b030e0a5c31784ab0a1649e42e385c9113e22745d2857f238e1c84393871f23c61c5c3f387330e2252249548d89066a0934217918c8aff04b409892a5174d0a0e14b862f066e3c6c77893af21a63d2443887330b2e1694217848d0f9a04c438f852529b61df48d4917c81e30a5c31784a7176a2d9c255850b177e03c40c1818712d249e45d485cb20a2471c39087250e4e1c7c8f187170db21f9c399828322761c44a4492a91b120cd40a9857f0b5610bc3cd9230a0a304b4952924081e30a5c3178f1b1de24ebc86988710afe146c2ec80f1039641445e652a1a3ee18845948b231622142c7f1818324f2171c4b48b20a4f318843b7907123121f84139851b255214f42ec86710bdd3f8e7788c410a36171c9848b2095ab1ddc25391f7244a2b5c5578ad10956142c7f18ad50f02146c9848acf0b8e334491dc5a513891dde3bb927892d3145c2a147778c5e47dc9128d470d2a3ffc3df87bd0f9210bc38f875d219e1cec94c8297238e536c16182c100c6031c12992a12556198c9588969247605140a08776a54304b49e58131254a2d9294cd1f716224ac44a25279a44a2b5c5578abd15a218a434a850b194e146c20581830b8e49e294ac5c1290d4a461839314a50725bc07c8bbea4f31f94567526581ea0a5c18e92651e89495e18e904f2332495c86a52658e2a1a3c38f92578a36495ca58526381ea147434752619de23d2428d9257825a493a926c1b51a26232c1ea8e849df304c42838ef89fc7129c569850f0a4e33d41ae87c283ab0c7414b86291fc6412c94e87bf0f7a1f2468a815f0e3e433c39d842f29b60b0433180b503a9492e5da84b912dd491e59184b91289491656884b9126549060988bc6a46b18d43b7918b0e2a1f8428d82c1058619f40e580f10bb24142913c50b0a0e2eca912c823157a208c18e8b10a447463c10c51d1836e4742910c27b1935487e2cf8bcca42f12cc592520d8a922daa905c4510aa54826283850d174d47ee2838ad4a3f3141c59351f7861a0c245884d8182de043a6bfc095013e064a394c7291b020fe42008d7ea3eb2f444b784b3177d47c62598ba4a3db2f2c4b684b31779479e95a8720a3874c9c69f51bd8e120aca8dcc1910145410605e807c8de706dc935827b0f221bcc82051b7861a062419c431f863e2812163c30d058d44be186830f14b9207614b912e901b172440645618b8e17045d6455f836a48722aec2cf1ab9156e316844b052e157c2ae855b0ac21ec22afc62d089634ac32787bf0eba20742af91d68bff35942ff8d16a35f173c86551ab8b4a27528d3c29b0e19467666992909aa312e46a8508f80f20074847519b8b92170453b4d5b8262194c6ad94b0a32718bc82b5185860e50e28bfc5a50b2e280a8bdc3db1aa935466698d50a2f301fc426803f090d45d65dd93a517a145ce1b88b60a0ff173c83f437b86f61c6a8b7c1dd277935f6065810a9997332c08547298e5235f26acc4b31ab1459e2258d00a2cb070c2ea8856a2c3174c82e51598b8e51b288dd11b056545461848cf0a25b44b4159514f81de52928a5c44d043d4526314913d8a1a415a89bc0ef056544d622587b0a2670bbc32f51318b36484a896c61d24c143ee28890faa24b42c4266860f24c1447e2e49130a237187424350eb8a3648fa0f5c1f703d6374a348c4ab0d22142c875455d8aba359288ac5c70a8e523a884c5150a7543c628394a2a1d712ac8eb50e78a2a547a2d0d0e70b4230ec2d38bd48b4316842cd8bd0a1cf281c5198599146d437659085a3166928ee1878a3aa083166c8204d578c1a183c2678d56a1b7142c0738776a1af4f9423b8daea1a315440d085749c930fec1104d559d4a35549cf4d699c9235a2270c51709c1396e03592989c93396c0a481411c9143060db87071c7942ee1cc83950ba6486a853c13116c9110e8538442a0b701ac82d8461007942ce098911ca157188c3128c14a14f47b403a4e8380ca01840338e82a13f039c6ed50998ba217d27c5c4cb0a2a1222794d049090d331e2848371198d390e9b08f8a88c3198430f845f88c2117c015436386c6511a37cc5f50ce214fa1ebc3d70df2390c2008f28a12f10ec29850918a1e540a83ac54302e614ea831c5c72131082e0cd825304152c0e08e8b0301f5415e31091e6a0ab10d41f85051a10a4f423edc0630fb5410e2468d98a00305dc67d4bdf97562f7c1b78bf49fc7412c82892a89fbb50648424a89895e12d4544445988b212927eac50b25bd3e961878a4e95d72bac7d28941095624e27d2c4ad09722bfa575c93715d612cc57a4ddd9bba00127ced03d28c53e560bd816f068e44fa7c7c5170bea107405e8f7c9f1b06249d741c58baa07140de88a49f1314241b892d305e904e609c924d09de) (q (ReplayFast.packedGroup 6 0x14c48f2889d09f904e62f98645064a54242a18d9f22d216541738531258a18649b384fc810f021c5938b2308b2146c2ec85e50a2a48fc2538b4102721e6c83a853096472c9c28d80871ac252445914ba98b9e3e3a591cb27010e541c6b0864b09a63cd428d872b0e962a8c78386290d2a3acc59190dd0a123ae468b4b2797523c1c88484a71a8e1f2439d8b27251a1f941398183061a0ce2593cf07010e2ea422c85e52212129c6a387bf0f1217647ff83150622478c28a829b164e4d9ca788eef0cc25132777c5150b12115c229944f0a7d2c9e7838621249e0fcc86e80090e962c9c75cc30b23ee16a44d64da3896612ec592445986521914043845903be041c8d34bb381da2eca5d4c0870c96134c0438d612a121794322872b234d15865d48561179d2c9e551946d14a6277459393a31699358670d8bc70b4a2ed65df84ab17692f1e4fe84ab13f522f62f68095249111667c185950c261c340508107812a4c62043c1070bce17942ec829b010e1164192923f0a3612fc45e4a1d8b46277a083c0870756389c25f8eef1e6a0e5a043ca1d0b220a6c50e84590c8a021c5e382e6810f126c50e85d908b20a6c87585910bca179c2ec8645064a39b40518107010e0b9a50ec4591e6a17b42df8f071a8e192c31087bf0f02428450e88f32a1922f622888bd0756338c0518c6f284911662538b4108b219361d58d6088b3386c7b585e70bca17642538b411e0e18849ec8ba908b2146c2938da30fc2413c3268501061a1dba326cb41064a150c8b191ad18d21d2c8978eb888b3129c5a08f6b1c364f645d4829b0bce17942ec864d1e0e191431083251cda028c0838f2508b218542c88f4905ce140418891f7230d2ea62b085c317513dae2538f6b0a5e17b42f9867122d6150a6b0ce271ac13dae25395089e93129c310853d0e96060c4908aa3225e489c3b786ff0e660c5464a89d49d9b53742414eb98b7e48243e74ea9866e0cd40c182731d4d39b692e80b1816214ea70dc5a90b4612d450c4b41864a1f8e2e787e326112c8e5a085a3164535861cb8eee993736bc2434c7f8bce028a4c5c98b2a1a25da5e3c5d9010d2ef601282a110ab0b7c42a82e29773172c64d4bb381d600aa5d8c27b0cc5087e225821e95bb143c2a14ad58a0e42ca44fc4b30956261a02bc64504c6099402b489da6ce0b9a42ac32302151ae622f86b8901b032c17147cd9c36508a3d5d2a9262e4e1a3c5c50d159d1e061868e6488b7116c2a9477d9c1e3f6463f91ef20151c962868a6c8e47142c2868ba28cf30c3c53a457f8eee26c22adc0f115ba2f44597855b0afe2f2c33c8a790b92114c3308515061219cca5b8bd7040e536c39186b10f464934118457f86120c742838131238e1c9436c857f223a2f122bfcdb3097e3bbc06f857e8ab72eec3be8bcb0a1e19841848297063a156c339874b296e29e45eb82070a92536c2db87230bb21ac4975822e8efb0c2414b86230c6a04c422691c70e421e2c2a48bd68dff3104770918a8ab717045eb42838a1e18843e7918923323ae2105c5cf1cd903c607882830416156c253862f107e145437f877d0f021f343d5866108a6209407583e5264e3a123d5c4a70f5648242e787e398d225a23e6c3090c421f3433c92570f9e16fc865880c8f9b129c3c0831d0f56146c42a870a8f5716ac8f6478186120c7431087810a3a3be428d85c70b564c245d2477d863a1eac5e385070ef91eae28a8ea925051df61849241178e44743c08bbf0e23146c2d546ff8a2a129c59486ff0e2247e4754921712891c4631087110f7e46ac89d47118ede170459646ff8a2a0c3c5258b2d0ba219cc8d5861524e6450a2adcd470f7e1ef438f855b063a345418494b10a36495c098896d01f22ef42d5c5150581156e5948d470f7e156c330867914961ddc1f2850d1641156e6a387bd0ece1efc3c48b27165a17042a48945235637d42b28b2509f70d9c17dc4bf1ddd0b0625f853a84170a0c078820b248e129c92582c1244e14342858ba31d7612c2160c297063a129c317862105f613ec5d9850f0ab61c543df87e101fa0b0496490d50cfa2ec40e58bb70a3617648a287c28ab7528c2e08bb889f70c2418e86210f023be428d85c726122e8a17dc309094e188425c84ab05f6528c6b084fa85f70a5c18e862f0c421c543df87e105860b0489d92c921aa19f42d2851b0bb20bec98492970e4e3dac33544fb86121c7c2d591c684170a0c3888d470f7e1c7c18494db238e04c409682970f7a433c317831d058234547ff842f1d9a05a428d877d0416143c453872d09f5082e184862f0c42489c5d9840b2522156c2e0820b0a4a1e0c37f477d86122ed49208d611cc91c466a387bf0eba2ca4591850b0eee1c445254777861e4c52388c50b128a039c329846f164e0dc47188b208aff52d40a744598a4e1162141cad70c420a0c3df923b22750a0e5578ad70afe0a0ca51457fa3f614348d78ace8507170456d40f181e215fc31791f7244a188428a8777094e1c4414b82832212146c3c0868f16ca3aa49e54283852e129c28a862f0efa0a0c0c1853d0a361c2c33f85970b4a1f843f1871f0e2e536ca5882c1028a49e498a85c10f551df628a877d030614f44b4851b02721e045e3879b88a652ea3becf4924c24902388c51523ee2ca4588877d030614f44b4851b0e22) (ReplayFast.packedGroup 6 0xc2c2848f3724f12a061878a809c37010c32580f10b52386c50e914f060a07528a7c043138a168c4e6511d864a0eac81f50d38196395a854cd7f0a81429e1be950e8b1f468c2c74ff3a7ca03ba7c9c54d06aa4cf2792c4510a9a503215fcf93057e170c5344ec1a58a33d26b1d0a31ac51be62868a0885af153c760410385ae040c665458f83c6098412041c5864a41ba021c043064a17342c785f50df207140de828f047600640e18c3980f638623e5cd7f0a7d1be602185cd0f9617b42fa92070df23ecc14947cb808617342c785f5240e1be414990bd064a1f2ca8e92a71c8219149a8854d06ce0e240df8461074e4e9c736853f094e19bc2808d350892402c86e46f9808617342c782c9293e06fc46b86f922fe462237cd4a50b9a0b24a4f81bf11ae032c6a48645074a3ae41918f248b1f010c2e6832518721454a2f85730df206f45d9858e9fbb145404f843b1937064c29f46f9808617342f685d9240e17d41928c3928be145485390bd0a7e150c28d86f88a5714ac29f457380320e442b98ff2975727e42cf8baa8ae7517c19285730c32184c3068c9a8e471c8c2ce87fe9d0f1dbca8685c5057d30e661c8043038630e4021823b0b9a34162bd857527e6186c02390d88477173479a928d04764b0c146905307c908ee946828d1e6a48b49a885e506fa0f9411d94249873010c3a38043187200742e68d051d0e009c8a791a6990718842d4859d137634cc5084c3980861d1c0218d051d0e3f746418c3921a642a41ca82c9227e042a869c0431a0a3a1c7ee8c830c1a186c2e68325269a41bc86991a6987317342a8911d0c1a186c61c82e70e8e0cec8d3ceaf1dc93f760218d05145e3a1e9168355245a4d44024854d0c8a1734192933d190640f40ee8f35251a3e3c23085e5188a51ea682c0430b9a34142f685f51fba50d2682c3ab26a217342fa8c45245a01242a683ad064a320c7438d051f1d235e19288a511ad46260139144a2ff527c19287cb0b9a191c869839f20dd45f63ae876f08de4d2a8a2cf3f0bd944760f193f9266543ae703874683bf19142f381df0b2943766a392010f7e48e49a550d580f23114a0b50d385d252940658c38990717348ef8c830ae9313e0bb8c4ea16b4b8412150a7a93e5294075906ea11f191c22884829fe70c942bd85750722350243dc38b10f63ef27eec64705d20a6c65a810518713b062a88bb298730b8c61c82e09d6b153c7ee4c39a1a2507211dc5cd0cde32b41958747083a08ec89f4bf5a1ce17cc37e85e8913f227ca7a8c02972f21341e94989972e30142598988972f12e42558992946b0dac2e58d64945f3cd42e792c31f1d100e85a93ee8087010c76084030bb22ef43148a35133e28bc2cf8b971f1a2d52517c62913be27c418a83050cfa3ffc3f384a7145d28d631485970b4a278448889f3062a3ffc9d784b90306439c50d4a2f8e763aa2201c0431d823cd42f685f30b7e174410b82730c4243cc51a8bf5145e167c5cb8b551872100c5504a2f93be27c45178a3113720c5475a4a358c42165c2d28a1113c227cc51a89bb08070c54331830520e2081c3998ff30e06100c1175051972e167c4f8500b861a0c241878a489e9300a400e81c897bb14345ee4ec19d82010c5de8353020e3d24a524c11897230442cf8a18933f243c2cf899e9d830ba40ec8ec09fc7493c2198f0097eb2fd42cf8a0e9d830ba4a4f94a51ed60d1c91586471b6b51dc16e4bbd9b6a45fc6da921f1401287650e89d4808719140218353177a0c8c7b54bbd80860d4c5de4107864a439c083883a977b1914174949f059248ac0e48ec117793dae14d82e9293e48ac16f4f498e12527c16481c89e4b0a6c8f94f0188a61444777ce85019a13f2760c645064a0a6c174949f0592106c915837505c6165424f85e519c642dc8d6479b8f360b8a75cc325216e53cc0514eb38b9e423c7c74e218b8226f263fc3250a825424736818f0bca31fa6cfc3250a1e14ec83a85430a52064405190b728c1041e0c8833f18ee17ca043c64505be0b840ef81031e01010e02180871b3e388414d832501da03ac1ba86451ac20e9c0834e219b3e0a6c02180870c8a38846b0810708a213042414107a1ce0a1405085e5020d388602180870c324842241c61f0cde120a6cfc0431076021a6b0c66108a6187a6a7ce0723591fee09887fa990f4124a024b27870e0f4a591c30d2a1922761348c8690b7006c42d4893808e0aca42dc1c1056604e601f8e188087021c1d381391126010c14d81390bce179404383a70c8a515c173817d0a62042c330850f004a0064065874b237d1be6253923e8087021c1d381391126010a22cc01d1c41010e04383a702720a6c02184a70bca179c2ec864508b21be429f82730a02143c7ff923f1a8e1efc3e4875d0e762c8c44e851d12be216c5bf4b23862a4f9c186878106723b040c485a5129d116614d832518c20b9c7869477250e42648e040438bce17941928e6d0a82136c021889329e104e604383a7065217cc2f686710ba23cd489f8eaf22d614fc22c851b053604e42538b2308922c9c6b085a51a9e2e226b0cd4f13d92c9e6a78b270b4a3acc5a24b279d66276a591c29b0b25116604385ed0ce219141d38f350be6174489f8eaf22d614fc14d8595258a186422c489d93da16945c4479b85360b3c90c810a88b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173434885d90bce028c2fa80bf057e129c7368add0a610afe0218621219a48047ff87bf057e11d434d4691a636065a272c5cd227e17d223ac75d0ede475c9a5413581e2065c1d292a7245a0de41f88325071240fc2e69351037e235c1b3947f1a923ae41d385ed0bb211d427282ab026a1a4418789228d2318a491f866708160c3c9f3869114a1139691685cd26a206fc2f6832507120de481f88d7055e03443598ce288eb065c078947f254e0c949a8922d06ce0e241bc83a507e217346a48eb9008606fc78383a70bda1764314903f11ae18843f982ab026a43ac23a84a712464f3c63f851b19c6112437a87730ede13940988fe088eb188490090dd1a8e4d2c226844b0f7e3a1c60f413588ea04d4a0a84fe8fe706fc2e680f1064a40fc46b82af0d6633922b9c57314c11c8e4b1891b01ee250a2c6c58d14861704522458d8b8a17245834573962a03dc5c24283962603dc5bc4197832e010c32582f105050c7e64e930b17310a0e0788283063e0f8619284cb1c4217d42f98b2701d619b41e9858d1f2e11dc1f0431f8506065c07892fd21cd0a0e1418197201617d42f985bf0bb2188431489c1230d0a0e139819700860c7c1938217201618844e08d3d1fca15cc1418a67156e41c2141c6290c9618842d287231df2345c3f989ef05064f6a391c5c912e115ce2b982070e45270602189c105f10c7e0218197064e402c310831f13a60c648388d3d156f0f9455149d393a6169458d47e9855a1fa415749c18b4a24ba2ffd10d195e0d120cbc197061e0c242ff47e9883632322ffc9ad0b4a29520cbc325032e16fc55181d5a1964a3479a9207052217940ea4563853a46f20eac1d50145065e0cb80f10c420c943b787bf0ac617d42f986710bca179c9d085b98a8641d48dc45638c421dbc3df862f064a158c1d290b7031e0d1c0bf93a118fd158e310876f0fc20d0468b84a718fe150c28d91e12a0d07562e78f8f031e51ec75987e4832f03c40cb81d501e215cc39185c5061e413403986210faa1b642658d1c863f010c4e085a5156d07562e7928d1e6a324428c838120d60a442f28cad0842007403c4197863e2a8c07885730e46413418785b9008618842b18bf703aa065a2b1c30f0fd218840218563035217fc1ed84a70972367c49d45638ac60e9c57c504d80864ca4572431f9e6a15cc39185d9061e1c8c2e285cf008618843e7879d063e3e3a68ed0e71a3a3886412883b0a2a41d487e9210982720ec9a785f2951f2a3c54685c51825320e285850d15bd1be628586f89757142c28689b51366132c5a04a298a1a2dd2508c50d1425273e07880430a1614342dc89c71377132c33c49719c4226e2391c043148616944d54679a0d6212c851431f87aa0c7a2dcc04327122bba2b9c043160e16944e7431f9e5a16e40eac207156d03c633c859f0ae626ec0788bab0e4634cc8c485cd008607549a3945f11ba35c483b831f0d0119e62b991a3137603c43918d332312453c5d587230cf21434317919b0c421c8c33c8bab0a1a1dbc3df8a7500e617344b8904d09722f049a38e2711ba01fc36449bb81e21c8c517457381e215cc391c0430c962ef42d4d16506a60bc22cec50d142115ce8e087230b3a16a40788515231217342b9807f0ce626ec50880730d911c8e07891c10e4647045144aa78b96170c5534a298b3a16a40788621268e26ec5088c83237e0dac2e581a9261e35941ea8a29089633d451051c181e228ba8dfc30f137546ae29385aaa34703c4502859f17a5320e1e383c11905466e31090cd1d0e1efa85ad0b5048146260788bbca29f010c4e2859f15b12b4605081e0848702ec121420b8a1a2eb2078c0f115a2082a79bcf01104934ce6998a6d0b8629da699c5c50b962eb268ec18317b3037c0aa420b841646225e3d19b14e617145e74ba58bae3242571c37f053a2eca105c0f104160d4c02183270ba2388c46e420b81e2082c568c0430a2a1734a2f9351245a0c940df86731e0e2ecc3058db31f252a26286850715c5299e5338b99040e2c6a540c30f14cd26c62838bee841703c42d185a91372453c518890f0b8a18bc18784bb1a2e141c2868a271a3a283a0eac9b1138a24143178a8081e303c49fa8ba501e24d440da922d06ce010c310820b03aa129c88e93d516824d2c5448a6f178e48845d14a898c4212bc54483c71a662f620eacba5041615f431490cd0f921cec0ea912f0b5246420eac04303aa16a45b08ad114de09ec9c341d593d627240ea89d884172e940788043223a3cdc9eb93d5094e12d42558b4104153cde02180f1174a17342f685d91e6e16a49128ffe9e6f18a486687bd209e3cda88ed351037e48b402483250a9a190c88e83ad064e538430f845d1a954646187830d135d3cde17c867c841729c42e2820a9d0b143c7424ba5974a03c49a8922d0092173402181bf1e0e3e4c305905d18d53c1e65794f303c12e961a980f10a9a190c1d69351245a012419281bf223a11845d28e1b87560e525d2c5cd06fa0fd47c74a1d895e12d4601420b894e18842558ad314e23cdc5d240f181e20d4c2be8e1a81e3010c32580f10b52468c8a78a19143a0a5c51889b90c423c1c18e871f2322082c2848a0e9e0f26e451880f71439386e70d8f06a347010c32585a301e14626021917f8c9603c28a7c043139a16a456b4f378632) (ReplayFast.packedGroup 6 0x3de46fc8e990232246c0398958827339dc0e18c79202e0ab457181389a270dfc81f4bfb8b9a192c178885682734fac2b18139191d0cd61868286828b051432582f101e20c9c4979014828b18bc07885c121aa0514825932b20ce1efc3e483670f3e1cec805919317f6344c2e78cd707aa4e7c2ec85f104e60cd2689c6f9036e1e046d28a7a97f703c432582f10c5e4cac1b382fb1a262c4c5fd4d13899640825fdd0d501e20514805904b0f7e1c7c2e0919317f61e248bf8e511a9a251a0a2d0d50b8218bc078864f0f7e1e243cf921d1d4a0d9c8058145219a335c1ea8d131cca4282589c72d19ad0516317864f0f7e1e247528367243a170480582fb0f3e1c7c31094132a1a141c9b790fb1e02037c07683d5273e17640a285cf20fe4cbc2f8414592b2051458950dd87ca148a86ac5d10c5e192c17880f10c9e1efc3c4921d036a4fac1568617053a386401f88dd191d3a3e2e88093051e3a3c12050cda19a06dc530919d14bd43364f5919d13d1432e35988dca157320c7188c8ca153081c2ed937ea14f2dbc1ed8b7ea1432c541038a60a133060c3f2506b873e40fa828c927208e253a326c4bf0c993e467c88f1e927749b449d4d599526411c5a240ab8156107c6ac4eb59fc229626acc2d72465051614b8a5f16e2081c0a28d589a9b0c3495845e39196178c080861b01012ef630a8d4c85ab187416a41d58a1e0752130c54d1d69015e13080568b432ef42d0504d898e4242247c633091d141601085049aa739fc6a94fff8aaa45ba1f6c51307d939fe2a790a69c3f188485540fd8c6603f2367c5c70d9d0e36182838c835314340d44cb5853632d206dc0b301b5353630c8e1e8df709846a6450580361bea05ac0b51cfd003e0af800e89c714142714989931253527f2c5091c2d2fde2848bf68bc739dc2f14fe3808e323a7d2c3091f493e46880946502193e3e187830914b13ade1868eb69e5f3cbc25c84b512ad3cbe4ad84bb16c1250e18689429e0f0c3475c84b31d9f0c3c48d4eb9861e298a556c3091559250e18489429d6f0c2458b45538976154a759c30f14c12cee59d84ab0972252a59dc94909662cea754c30d06122c4a743c30d06122c72736c4bb095e2652733c5d111b939760c492da9c9714344bf4e279e020fc404f88611fc53886023839a9b3f02049734d1d8c3e1f7c23b94669a2f304c7384d038c96129c9ed8aeb0a760c649b54553895e257219cc4511b66389c0758552866b0ce4681833485070a0c52f4d03831200b20a2c145060133c62838c00995b141c4924c918a0e415a646c50b0a0e2bb216ac29d17660b5481f4c7f863a340a63ac5070a1a2fc2609c38706ee2ecc8249210982303c46684bfb9d9e051494e44898902122422a8bb2935b0c2418789ac97eb0c241878a54951b0c3c5464be186120c3458d4bdd8a4e33d485483f09757132c541d26d10962a0c79b837707e12d56227851d19e12c9e86692030f7e09cc36a92fb048d0b4e0e382d287430e8481f49b18a1a26c243dc5d310f52be6285850d156f141c5ed4aa78a1a141c5064aa18a1614345f04a818a1a283a533c50d15c9295e1848ef894872be4259893c943718b43178af8857f14344be40f181e20afc09a85d106a642642f68ee5051e3f724f9c4c11ccd27061c2934c81e3010c0788135057e0d4c2e8947d13820c9c28a89238d121d2a33ecbb327d516a630e86111f223e0a15fc2bf026a0a3c84c42bf826a0d4c15f80430c96274a15fc1350ba203c42d483a50c52027c1a98325124619f425385ed211617642a08183275e0afa33ec13501e216a41d28353124618a486687c90e7642641398663057d16a609a80430c9616a433e49d385e2459233ec9d3026a286c31485d1138217b42ec864b1ffe19f425393db0fce1cec4f94a1b86a604d24f9c30d1d5127869fa8ee493a704d42e88ee5074e03c2252c3d10949273e75b8e4b1cba3cba368c5cd0f5a0e0c63a928d188a153c368499fa16e17ca391c50b17b9167e30d829d053e1eea15fc2bf13be165c4f042bf8b4a167c5aa4135826a0afc348c5cd0bda10e477242bf81e204d434882bf21ce35fc37e90bd17e91a4609a8a2f154603c40218621064a0afc28a883b0996439c83a8c690cda0f4c21b8c6306ee42dc2288db30942304c0758daf292e1f84140871f0d221dbc4e7859d175628442cb80f713bd1a4634889d2857f04d45178629057e1c8c608899e8e47165c2d28a1b0972244215fc64b13e60afc39149f393a6167c348c5970d21274e8df85a5061e2a824b8c30d1501248e82885970b4a27ca46bc30f0612295a391d2010e46167c8cd8a130b9626f23f9c04121a91c8e553919b17f51bd60148027003a072489b4177a00205dc43082ae8d230c244ef452b855e0e1c1bb903e89cb1c8c498447586e21ec21f0caad060e28f2196c50b25b9075e2858936832f142c5604135832e03c409a90e725fa0f8209ac197026a1404078804303ae17341d2922d0bea481c89f832d29c242ba0ebc1350c960afc0cb8b41094e3cd42ec89c11ffd065e07881350a020c940cb83e109960a2c1d285b8832f04d428080f10086192c0cb82bf074a48b4857874703ae538215fc50b0a1a42820eac18f0a55065e19285cf03a904d609a900b032e04d42728043064a4474314922d06ce03c41d292a728fe)) (q (ReplayFast.packedGroup 6 0x4e4078913b0f7e1c7c272414581e20c4c0a242338a364c220a2c0c9097203cc09c862f01e219443df871f0ae503ce09c862f0192129c078862101e60514119830d0ca21efc16a845103560f848c98501071a22c462f848087c317142e1891e85ab18bc07886510f7e0c34253862105aa543443d828685ab18bc07886510f7e0c34253862122060e1493682d50b8a464c2808481212a034422a838d083e41bc7ad42d58c5e03c432887bf061a1884a8683e5123d08ce0a280f3027218bc06480f112363b3c2e284a7046606ac89e89588467129c2a98957070a49b4648895e828b03cc09c862f0192129c07881450ca21efc3c4871f0466114416a871b06ce3a9482842d5861a18bc0788aa307c2464a119c0f3027218bc06480f11e0e0b54235823285ab032409c80f31e0e03c431784a705aa17148c9867907c319443df8621057e450c1b3926d071b5434283897a85ab18bc32887bf0c42249ca8685c1123e464c4258cac84674ae44c8414581e604e448d89612736240a079c1390c5e032425380f1097603cc28a814505f606ac4588d33225e317c9049056828b032411980f1028a368c06480f3094e0442119c0f3019212ec25981390c5e129c0788515046622c452e86510f7e1c7c07b8b1084672d8c088c385022222fa079c0c9097604e431784a701e2188432887bf0f1203cc17d83671d4a45fc4b882fb19160ddc5518bdd13621dba079c0c90c5e03c416a86510f7e05142598139046603cc6d142338e3e356209cc64b13a604e4119862f0192129c078838d0ca21ef43e4904f0e760f84186846f0b7e1eaa237c30d0c5e03c432887bf0c421e0482b925f1d76262a1f0c0f10192227c2e0830d20ae1404681438d81e208cc09c862f12b625842e0850b07c104e606484a70c960e3428a862f0192129c07881390ca21ef43e4904f0e764a1477092da88d7129c32585c12286415c1b3850724da47b4257898e827308cc31780f112c204e411980c90aa6255c079c5490b8218bc078864b01e50f864a19056846703c411983138c5e0cd2119c313019212e43258f2f04664f6a1c6c1c31cee44b42f18ae327650c4e31780f106260cd632887c90e763972079c0f320d20a549dd4313819212ec31780f10c4219443df82d5038602ac1498b5f23ee543216ac0c9097645fc078862f019212cc32887bf0f12188416a950d06260bec64583671d4a2dd2189c0c9096618bc0788b8901e60a5c58b42d581e219443df878906122c5c17d83671d4a2c6a149c1c3070a178a143c979095e259a141c5c10b8625f2119c0f1162a393c1d38ec4832f170c66841458c5e19443de90cf060a0a5c18982c3023634e209cc4fb228503ce32887bf0c4215248a187b306ce0a4a064c0c901e624fc5658ab90312329a079c0c901e218bc32787c90e7603cc4b18913027224ac9a2831312a504e606480f312c603c4317864f0f7e1c7c4a9940f0262266c07cc6610a1e1d2a079c0f10c5e193c3e4873b019204e407980f90626051497b8a5881f303c419a40f3819204e4078862f0c9e1efc3ae871f14d22c7407c8b850a16039c32984691726112428780f281f3065c0648b1d027229a4078862f0c9e1efc38f864b05e20a0c07c4197819204e453489f501e218bc32787bf0eba1e245cc831f107206dc2b383670c06065c17d8b850a1611aa0cbc0c9163a03e607c8b8c8273032409c830d01e22acc143414581e20e344f1413981e218bc32787bf0eba032432582f102722e1428580e70ca611bc5c983670cc2405c5cc8cd307ca2de209cc5d12195049e509946d145503260788621028a032449888ff0caa1efc3e487030e76049c48b830b0b8a09ec64a82d5282624f40eb950d029624d411981b50155049e0788145019224c432582f1061a049c09c893c824f17442e094132196075a064c0f1032e19543e4873b028a032432582f1024e163497b80f101920f840cb458d8b9a03c432a87bf1356171486589c8824f03c432a87c90e76163409392f707c30c344708286824f19543df830d024d065e078814501920f844e18a3d0b8a192c17882d5158e504c2e690cb032d0b562e28f6c8193192c17881390191049e4e494130caa1efc3108811139a152496a950d0a0e06d44e389cb055a0fb416a40c981e20514556830d0caa1f1c36287bf0eba1b5410e8d4d2156504c2e085c315de062414380e71976049c09581550192369c35182209a9b174432582f1219527263c089c8955b0514078864b05e2174409c8ac70b82432c8558aad28250a4e2248e70828b03c4317864f0f921cec3de904f028a0a4c18685cd0f550a4e32582f1028a04e4078862f1ca2402c149891b12b61714a46429381e218bc32787bf0eba1f1c362864b05e2051409c82931a9a394474a85c5201603c4317864f0f7e1c7ca4685729d2b297453080550a16039c32990db08de04ac5328a6306d6060c29387e514bd394632582f1028a36962e690ca850712fc17d81ab109a0a0c0398e949a9b192c178862f0c9e17343df89af232217148658e6513d5210e0e888428527192c178814502721734078862f0c9e1efc31083b9204235342fa84c5203e481c7c890bd05263de405280bd1bf23a6408c8e2f0d421d6459184469a9b192c17880f1028a408409c85cd0bea13149038eaf05263e4485e86d1017a) (q (ReplayFast.packedGroup 6 0xad41488353002a0ab435180ed053a0d5453d46a385221634156861d117e133428a8617293e17fe8578ae48b1b0d4c3cd8015052214542ff804915e62bdc0248515144633ac2c686a295e711f457982af0c2e42ba2ffc79b0bfe0a4458e88bf0c1e186422a933d07652c76148879b099a25c46d2855a90ab4cec2f9479b852214541a994a501d62bf43cd847d0d46288c0e2d0af06fe071435e46a38b9e35c4351479b85225294075829b0a2a1e6c857922d0c162c2c42a4b1b97da14745f9479b86a648ac7a4879b07652c2e883919506892c1e4cb851d13392bf662291ce95ef06fc1bf8a7a95e7012423e8cea94f740fc53d4ae592e2156a571cfc7023a3c42395cf571982029c74942279e123c3c1138e3889df407c80d84011d310a46148874709de527c2b18c4b15ca0a4414084b109a62b8c2ad429189de527c2b1872b15662b941a0829115e3173442b4ae5a3de0794a3081e08efb1df42d3813515492ace7168ed3252d1cae277949f0ac626f462584b109a6387410c872b0ab62acc1488ae38bea173c1c986e715c10a462778c4b293e0a44571472b89de312c26984b10e5617342bd94310c36153c159916128cd2b8e2b182190962134c2ad8ab315c60e4c1aa85cf267617b2571c72d15c21b9c2e784190bda314c03c4ae1a06240a41e58e0295673f642d3813516b230f455289a3040e01546f046f58dea23f24ded1ef21260d224dac04707311bd64dc89bd142626d2277c4ef06a62acc15283410be61d1c37a933a956713bc1a98ab315c219c42e687e9053a072400e88aa95c30d4c2f68ae12676456c1aa922c95c31fa414e8c5303912ace26982ef0cb214e43058611215e1fa2455cab3075d13be57182ef09a63a9c5718c4505de12c42698ae10a86150427788aa95c72b841a58347055e311480086110cb2134c25888aa95c30aac02282a929a21d241a380ef05221fa400f80270b9a2b84571896928d648b41d94ae389a604fc4e18ee495c30d1c9c1832309a6422c2a0425384a6096c6f24adfa7ae30b460c84a917ad26564ca851d13352b2e1848b54884310841f94ac9804e0074077440b88160c3c48c479b8536191416f8323053619143cd4ac799b2426c386418d815e0632562c04700920ad22d8ce091bc616c47094abf8a762ae621b8cc2903f0ba440f476b944a27443b58a2c956f0efc7b98ea102863d92276c2e91a6213b4884864929092ace21b853a92e325c455983cb077a37c2559cdf9077e406a556cc270a3a30ca53dcbb3055d29a607a8a24948703d45844a3d981203d457a4a1d942a0f6c5164a138a16039c1b792d31d5927261038a90938702848cb47b58c461ed24d5c2ad055e011484049918b160b8a2b9c38505a651f49a98671055615ca4c5c3091ab525e6098871c92e3407c6f983c52031257e80b81c3127f3f8c15a455386e2154a49ec5471f1124ee2a1907522d524e66bf87e4926f14349828b76926b19a4a868ab69267143453d49318a2e4c2466b907522ed24a628b89690d4641d463849178a2a22fc41d907521f9238625d84af132122c62e092ee90f714342838a7e902314342838b328f8f14342838b728f67143459a47ab8a162df23c5c7890f3e3a949af939e8e37142c2838c0a8d8b142c60146a387d24c2233cc45301e60d5c27e40db884e036a32ace8f187116368e285428ae706fc79445538f121d742b2860308d9139603680690489135e645846f98be0bea235c5c316e911961b69172871b170c59a43358c360a7c14e857906fa0e3c01543138b8629320ebca1d176906ae0e18e77202e0ab41bc8389207d065e2a494fe828b39fc8378d5282233e2c60981bb225903ce2298f21249d032606480f3022224fc25984bb09722bf456d8af31916145417d83a715ce22c41b38b0b258e2c1a088c0f30192129c078862f0222258c32887bd0f92413c39d92db250a04e60c193b6822303cc06480f1097204441898b848223044406484bb0c5e03c419a80f316d6322c1d3851505f62de45ce88b106ce4b1c5cc4111819212cc079862f01e20cd45c640f3819203c40798139126204440a2893d03ae0c346688937096a24cc3258aeb094e170c0cb8934828b04e407980c9022224dc49880f1061a1192088c0f3027224c406484a701e2051408881ab126a170c18691488223051407981390192129c49c84af022224ca0a2c0f3027224c406484a701e224f418686290b82450c82b83670a0e24ea09cc0f30192129c078864b097612e40a28aeb1582491409c85c10b862bbc56f81979d76358a09cc30d19a20e9c09c8af0828b032425d84b301e6129c0788145071a11ac0d5851511621e2c567830d032d11ae25d84b3094e0444569438d95862af416ac5151161051606484bb096603cc25380f1028a0b5417d8367071a4f7c56b438d85f60d9c3108c8b0c5219448a187bf16462b9216ac4bb0966129c56982d50a1a141c570884b15ed0b561868a430b8233420a2cac3157a2b1c17d8c8b074e0d9c1bb8abf15922f748bd8ac4827344ec3de904f0f7e1e7c2ed92e9262213741ea84d719ea4b02079c14501e604e431780c901e20b5432887bf0f7a1f2438f904f0e760e342359047005a4d14480446b92424aa42ed83a712510e3616a862f01e219443df871f01e604e4064864b279a411c59d42d5828a) (ReplayFast.packedGroup 6 0x9666da8342838b0c9481241819bf23de408c8f1e81bb112c7f240c186a607140608181084203720e2c0c10302185c156866121460ff20c0c0c101ba0604a4f94a505920714323829b20be070c12c8cb513561174145826c84b3367c17d41c5818207141a280dd0302191c14d82c9294a527c12c82e3034209bca0e854d0fee3fca137c181293e037432380c10536096491582e284b30374a4f864705360b244d5845105f63b1c0d3856f0391071606e81810c8e0a6ca4f80c104de0cfc0e2825905f6417c0e18d9e84df060406080dd08b60716323829b05925294a4f8ff313560b8c2c59194830306043a38353018206041a583e5038a0d140c794e901ba3d2451182fb0fd2186c19789c3076209c4a1d41c5818206041a2834b031e53a41dd80dd056a0ab40e289c30c360a7c138826f05f603bc00e943b0761060606080dd051a00541d4818f216e060423c85cd29f511e61f280e914462b920c0c0dd051a00541d4818f216e14b42d580c1030203a4156893f295214e42ff43a9893211e40e380dd01820a3400a83470a5e0ea447a80c1055e071c06e845b01de009c04f83b08a5f030414680150c3609bc8ef4499851a0f9423c8a2301ba03040748ae488f30374060828d002a116c1a380e9056a0ab44e1826f191e00741d8935115c9116e25f94ca884346b430b82ad055e2bf436494bd0842451c0a186e88843185c156860b20f20b7c7b58009020a06848ca949d2459102633786610cda0024a70842087fb1a048d68caf00250f1e6198b5914ae2c221ddd1fd00290a2e14d8ff313562642137cac51f2d060635d8c468183030419d8e2307ca06020ead0d90386186c8ea4181877607540c080dd04de0a942b788ec84df07541dd8181286242bc30d854f08f2519c15941d583020eec40f80dd03aa0a940e381bf04de12644768cd90ada3edc2f641d5a69a0606060828d0182075415280dd0776207c20d8f490932124c24d849511da069c2ab833b06820eb467192c5216e17b40c086710e5d075606e80c107760d04145849b092a075429f85b32a0d0756060833b0682207c06e83ad216e06040ea91c91cb20aca1ddc0c10682207c1dd80dc878706dc53c43c1861e01cc9fd43bb8a820eae297852d216d06664e78d6e81834a3406041919d92047c08c8eb081831d1c060413598d6049e0cc8127079a0f041e38e00818304d4060819125c2063c40f83531e921932060c353026a207c97683490bea19c42f980c118ee14fa1d4c1bf04df1534130ce8d08b600aa0f3c3fd115a3bb209ac13503ce46b48b041e7826a079c159861b2861079e09a80dd03ce12fca35934c83cf04d417480dd03ce1aec13041e781ba04d41a4920f04c10666093819907860eec70641999c0a0f248164135a51a10242b1881f05de0ba406e826f094e156c5598219026a063c37285f30752079c2d0828100221bd209acab304320e4c19889bd026a0a041d586e70b42066209acab304320e4c1988349137a0c4414086e7135a06642d08135075a27444f28915143e0fc46ad8cf5145909be204881f05de0ba406e83310aa20acc30e86170c220a7c2ad858d0322063c35685f52952174429692230dca028c2f9855d04de0a022c6c349225652a4297832f04e217ca2a8c4090ac60bbc174833106a616341a485770ab608642ae85b10aa200441e68d788aa324842a845b19ce61df22aec3930dce16c42ae81999c0a3eb480481991ff119361d494088b63380c8038fab03323fda2c6c33d1d4d15761e681351af226fa2a8ca91096e24b2204c0dd235616ac25f82fb046e10241f28969067a0022204c0dd05f60ba48d582ef0c9a319c2d081e506a60a044268aa304321022276c0270731102600889bf10f6189a148c5cd0af109861309430838b527c197412795c2049c1de83bf1c1d049e70583c5206d03762c68291024e154415582a509da11e423884090b9a0e2c0e290af1ae24ce493f80090aba0372204c291024e1544024835314460d442048e2525191546093858d05d20a44276847d05660a749e2835513c513b61488515157e049e2c68291024e0aac28a848708aa16c2239cdbb1b41049e1488127094e145445f8455094e22aa093c2910b1a207c2a882ef05d2049c2ad43a98be617942f380a303220302093c3a906a6049a1d4c66105221e6c88d8ad108e61634153881f09da16c40ea8ce30752267a093c58d0f36049c2d84627935a33422d8c855075e0d0415dc4370a7d049e2c6879b05222b443969427162613b4465911b005204f410c942701da01fc23982a705d2043440f855105de0dd4a42862719c6164c2f98341067614fc28d8127026a2bdc2d3876a824f0aec093876a85772bcc3ec82bb0e5216c457341278c9e478c55187750d46049a568c2910f36120422a88aa8f371454148476b8ed628522a8c5510f352ade19d80088ed724543b58a38824f18844d68cd1024e450c4d84a69922a29a44e845518b9a15442bc479b8b9a15e430d854f0f35278e30d8611267a276e5688d08939f35a40f689ce824f47ac09344ed8b1a0a4428a911b054e0bbc27647d9956e1f647d647759a2a276c4f189dd0eea275a58ec1b717712bde5198bf9134601543944af39f4e3f440f68dfc938f14343bb42bb9b420aec6ec479b97660aca351c9cd06da271a2c6c58d293e)))) (q (q (ReplayFast.packedGroup 6 0xa7c9f483271eee1d3c08682f11e3234ec7d08a690a5e0f5c0db82c3148e1b24496419797c601cc54840d181ba065c03f80d1064e0bc49f4859f065d065e03f861b07220a4209dc9b90b96283a06ec07f01ba04ec551829f0c5218740cb82c5258a102c9e6930d180d102e2d2840b1d0a1e6a205c5a51f4a467457242c595461be44d680f120ad065e5fa8723113e480209dc07f0192030430e829d1a2d037603f8bfb01a3167c060407f81ba065c0688fd50e9e006403f82b301be032c9d980c108163ddc09d85530589102e013840a876f0edc0fd81ef1bad089e280886081a3065c06e80270566102c06f822701a22be2113c629044d102e9a885cd2289065e46580dd81ba0acc0cb840b1faa1d3c9ee80df021a03bc02393511eee0b1423180c10aa715cc70f866b0aa61a4c2a84573894e0f4a2a9d1670e7e288c6134551931a302463f8af488c7387c19382f127d214bc8078f19295a0dc44c8440b832e0acc06e862901be03bc9d980c105a6089c55086f90e464c341e3c50b1265089e07886510f7e2a8c82b8fa517ea154c5724197832e4ecc5d580c0832f0acc08693dd032e089c3a78f7705860b1655d895516b22d2c52d8b3913ca03d40db80731c6d0b0e57393b1058a188c3e790cf05862bfc5aa8b0485870a5c18e8ef9133e0b0a162c3c7161230cc55685f9063a04c477e42278566065c9d982ad27ba03c455186290ca21ef43b382c514762b94a508226858b19443df871f20ae2a2443d881129b60c741018e6f06760042113c227061e24642598a50844f19a4205830f14a637d4528419781ba4ecc06085730559037632484630cc20acc06f93dd115a22942b1810d1592079410c85570c3e11243138fd5058a154411387cb01ba278c0cb859b16b5089e2a8863b1546387c4c493cd15d6151c113881d0fb1037655187bb0f96037457942c5944a287c4f28915095a0b12313c6270d9e1ffc6418aa10e464e6c6e486f48d9f03c45518cd11f4a2fd47c786cf15c9189e0788aa30df2189a452c64908c60acc45693b3114a0302456c6611159118e1598649169e2e742b18ac903ca118c83b8d4e973b4ecc06084cb126a20ea5a7d3b301822d3c452c563114a4d325a7d3b3138203024fac27b1fbd26be4d785c513e9078e3ef81a6835b06b46a0809903c526f603689bc966b01a470c49bd864a01a44de4a4387c2244a4dec0110502391a43fd0871a1e25a23e1c99d07b626023d8ca1500e626fa116c30b045a4e449a2447596f62e841ed8b94834f069c66e42c593a228545198a25143e28e414b83711379065e0cb8b090b362c320cbc63b052e065c61d887f18561ec460b41978b3607442a582c481bb065c5748af516122c3c06e8afe832f387c31d829708ea30fc61d887f1856065c60b4475852e387c31d81d108ea152c1628a430c73152c31c42c59c3e305461387c308960b1223acbff187a30b423a8c1893c7278c61e4b338836232a591d2d7293518e631c81d10b36522c9354b139c421d4c1594a3b861228ea57bc1d1169d288e5118c0895e72d0c59c8e1716b12b9e286850717e516ce6d5926d0b6620921d0c2d307412b96187830914992b860db82b495a336ac2a683911ac12afe57f885d1281257e178895e95670794933921495170dc488a4a7b81020ab40dd8a7a8c7718ec57f8637161918ee31c863b1855290e5488a87148e2aa454c8aab06e218e42cd81978896065a49eca9900e62fb23ddcc19187e24f45ff41bf837e1eea113cb5b157625541138b4a8aa330ec6138b09134615440e880f51e1d288e1b88bec8fb306dc51187d8947b141c2858a16944749ac43f422781ea074411347bb9a821eea4f1cc3f0b3628e24e7d34b0b9617142338bf08f971f2c4d149c981da482a4e1c30d06122c7a4dec63b0f63112c2a487b0934b0dd4a42499f984203d44ce4991947a2632231cac90e12118a2efc5070bbd24fe13992ca926b10dc69149218a1a2ff2430ceef07e24d5404f886109f10ea61d491748a57188c62444858982114429584848aa3154461e48ad9c4e3d8c78048ab9caa3af400247cb9282255414b87ca8fb315a48948547187d1f2e4a08981134e265c4c6863908eb151c22584748f87290c613479b8c4234ac3278aa10a1624d43df477d9bba3b5a3bac03f01dd1dae2a28d4281a3034428785aa88c7155c231472f862a1f1a394c64b11c247d21a1c343061a12ac75c47138bfa0ad237ac50b149d1ba628585071515105e93b841687af2d6459c85c707ad1b269328a988d47171c335469ba64e3cda340c42317dd14be5fc89a3173614bc163464d8b8e172452f460b8b9e0e04a5345ff97ae2ebc1ed8bca87af255458f82c71671079e0f38729022a0f5a2d9c377176514be5cd8319161111ce38981151af10ff628783fc832306442398d9488f314bc23c45b1a2b617b22d5d4d726aa3bba2c6d0750326150a2b6c7cb07691576752921313490e461c88d12865f134c197455196b2081c552452f860e0c2c58f449992ca0c144aa447994b60c14535445b983227245a1442d885a0c7434d8b168777542c12043a987520eec60a44218a16141c60743fd8a4e1f0a1ddc36b06de2fe21d4c36d06de2f8a1a5d51b10a50d0e1868eb2865f12c480942b58c464af2145c74f160e26744a0898d1e062552137c50b24bd) (ReplayFast.packedGroup 6 0x1fc0088139044a2dd4313804322761f2439d840512fa0624a0887b2880b01fc0088139044a2dd4313804322761f2439d87bf0daa0a6c1868cd10b7e2a8c15980df080a25f2112c22500fe004409c8be0844b143403f80c90086334403f80c9053603c411281390022199c2df86650b862a8c89d82b30f7e1f244d080df0daa1cec202c189236e24fc0aa4225827201fc0088a2901e22e642e18be119a104e603f81391d5204e418681390c4e0a6c159840501da11b4333804300fe402c4a18eb728d21efc3cf8e870a92174406e83bb0052080c71385bb07b6089206ec0dd051111b63138139008601fc20282fb06ce4f7c74344058272189c021807f12863544479432d8a3a10120f2c2fb0ed63b1a0a5c37108d904e619681390c4e0a6c33a804300fe18a489d8cd10f8a1e5c0a580811196141c2ce80f903ca25ec0c48f1a8b3b221c3e38b790cc2114c34189368297010c89d87c90e761efc381878919a218ec32688c1029606242ce8863120d19364eb894725ee293231dc7c714be27a40db926b0ace18ec5bb432d8b82189c33a804300fe2de44bf86cd166d04e633a86270272010c03f913b19a21f2419686f90a0e142c39d8bdb0cf22cc209cc6750c4e01fc021813916de2cc4460818912ed04e631485c90cca16fc14d80430c9a1bd415980df22761ef482787bf0eba18a407c8713094e12e44a388c102723622389cff1164e06244bd46f5808629344608189123d193632686cf81f22dcc87689588d9b06244604231836e08c2364c07310c519d6313850d0ce919e65d880f9078d19d62e386498086334231dc5450c8a3582313c07f019117e603983db1d3d178e1b68bb68b3b143448f45838b36160a2c7cc6d0fc515ee288867881e7144407941b38aaa06ca2b9c1c30bc50dee22a837a8aa7355c87745518cc2428ca2d8009086e19bc0bf86748a5f187482d40878546021a271c3091e7113661828ed088cf02547ee421f895a087a231c625198d110e8e994c8887702dc7c2440b819a3a2a202c44f09c50f8694b85d925290f5e2e885ee80ff0d4c03f43cf8e26415a03fd49f00fd0e861b8856a86f349b448b407f802a192c03f43138a1e5412161c6611b56114ca0242a191a612bc45440dd807e0372143c0a121ed089e79b882524da0d5c71341b3854206ca10dc287097647c210cc43b0a7504ee05684428203143420240118c9604ec14d80111cee186c08083910b3e03044af41ad8b860b1a09dc0110566086405581ad0ac638642ea93510b1e15ec206813a8433004415985d510b606f406e8e18835b03047148d490f5a148a09dc3e520a6381c2f840dd8776148c049821a81a3272c51589b701ee2772008d351269a04ec068949f01ba192c0788383109a06b42e6944b043200441d18ee480234f348d38010835b04ec07880d1293e03741c194310c320de41b3900b0c4218a418980df0c9e1efc3ae81ad044e45f2148ceaf0be104ee9a680d1293e0374517864b027506b63cd89cf2696119c53f85c3153904eea3593ea81bb4d44068829b01ba0acc07680eb293e0a4417d81ac81bb03441c280ab293e0a6c32582c30c8a1534568933901ba04ea161c0d1293e402c1bf8385015603c489d87c90e760f5c1d084a7058633441e78e2710490b0e69982c309760f844b18bb112550e861eb80f122761f2439d80d1293e402c1bf80ab0c960e8466883cf1c4e4faa1d0c3d701e20344a4f838506ce02ac161913b0f7a413c3e2874107423624653851b29890f5e078913b0f921cec3de904f01a2527c805837f015617341eb8cd1135e0b0ca08818914850f5e2ce8a112956176c8b692e50a3634fc0f243cf8f8e07949a2887a87430e842e5891b079e29721d0cb5f079e2562189d49f0c964faa0f2c72f102106b614d860d1a8206b404b95191e6104ee68e93ea81bb002487991ac81a30344325807f01921eb406040d1802a032203fc07f01a203c406480dd018204ec0f28313074e0e82189d13b0f7e0c4c7d2830f149a334c25c89188627199c89d87bf0f12030422883a711ae44c4162c3671ce1079609d913b0f7e1e243148aa320ae07941628a892356320a162c62920ae140489d87bf0e3e1e2418e91c70e1604b426c851b114e142c43d930d10720d9c9388c0c83cb20440f291ab24d60e9c3ff413ba2761ef43148bf502762a8c82b40dd935a0b1407880dc858b030433285010df22a049388367074e3bec2ce41e58a1a293209dc9b10f661c8c92b8a6681bb18a489d90570f7e04ec98a85c71365034603f8bfb01a20c4c06e80f10c5219443df82c503ca0e846688c831b921ffa1d0ca3b1b92235a0f2c3130182188433385bf0cca512c2cf934d03ca215c159836701be45f414084a706821b3477242c58c5203c432887c50f2e1efc03f8bfb01a20c4c06e862105860b143b78a3b1f1e210c46b43138182190c2a6921b07420b4c3368ff305650b167608b3c85873ad47f0831281bb1be44d680f1018218a4310865119a21efc2cf934d26960acc1b380df22fa12e452140d185aa030203fc0dd01a20b1403f874f1c3e3ddc7ea87d50ec60f5c30e874f1c3e3ddc7ea87d50ec619ac393869327620b0c2a88abf063a471c8c5812d0a360cba1ebcb43169621744aa432f8a1e13e2162c07f053a18741628d1701810b1606880dd00fe)) (q (ReplayFast.packedGroup 6 0x19443df87890c562f345018bd3261a3a9453a85d10d7a3cd446e85e28c5706e431980c10b42164432887bf0f1251742ed8a05179e49ac53b862b062a2cb2315c70b0a3a03e45e441b983722f0444389fd03722f04060881d06220c9c3158bbf0b36204c26e87091789207659289fd03722f043158bbf0b36204c0608b63062a4052315c81301822d8c4fe81b9178218ac40e8ab315a6074418c83271f7d18ae0608b6313fa06e45e08a71061609ec3158ad319462c92315c85501822d8c4fe81b917824d1439a938323c618aa42ac0c11155204e0dc881301822d8c03e82eb178a010c32887bd209e2f04453885522d9229e0dc8bc1110f176c5e147c185d601f2315c62b178916de18e86e284070c742db41b9914e1f045df81b90bb22f0c4548bc50c5203c444384dd0ca206d43df879f26fe080c71688ab90aa2d8a453ca710f822efc4fe81b7114e2f14454c63d114b4e0c45248a78f82221c5df47c18f82191406089fd16c64fd4538827b27062f140218011036a07fc0e58f9324591f069fa8ad3037218d45e185d914e22c9407b831d0f81221e5e185490b8216560789292837306e445380c101922f120dccbc301822d8c4fe9383178a03c489d86290f7e1f243c4873b0b2a2efc986921d14e206d42e8896b110e06e22cac64501822d8c4fe854d27ea00442ca8a71036a072c99a48a78c7a229603e8658910f2c9490292d90cc506e60dc91b690ab0c54592476d96da1c3618a8b2e8dcf245447e89070c422ee2372c5cd0bda10d47a191df1abe0fba32ac0c105e102be057805c8bd727dc18a89e48b5302ec970459197aa176c5eb41f1a0063f3c0f88dfa821b126c086456d86164c721e7c043079d14161038e3d1ace4dfa23dc625260d0c860988cce857706dc4e842a7864e0022152c92d040e2552148c205275a0d3a102c42507f208220f3c065040900d601a805929fa02bc7b841219b2223140f38db70242365a0f3c8c51b0e362a03ec0c100fa0c9c3968008833311ec6f481fb1f3101f603e82a501820bc4148863d0e1a336499d8d7f2a0e0aea03ec07d01820bc4153912480fb03041788291054e221c19088a5054e2154443829101820bc4190863d03ce0a7c30e872d1d0a396414e865507ca03040cc853f086e14c49d3809d227e01f40f082810a0906661f286712a0e17d42c890410332141637388aa83cf0a7c30e872d1d0a043414e861b094e030437e85390b52176433980c10dfa078463083e528a61d2c2f586e5050215b40f38a091416283428e876c85770aec38643218c7a0c847c9850513b522961c9927b1272342232ac3e5053a1d2c32a8c532a0d08b613d822c90ab0a9c159447b83f207f46e242a785560a4406082f1054e008400b801f013203bc0f0874508f6342c4de42a785560a9c06082f1052218f44438855119603b44d248559592215406083af2676028445e488781820bc43a282908adb23f448088ff120e243478b89128523221c06082911a6215b2148c6710521221e2e885b091073ba408bcd8f0246045c6cd44ed803213b2430c50b12111d060488cfa8cb7190432d460f8c1e1d0242dc04309b920b6a1e806d105a226c441885306960c544fa434b869623ea3f1ca371472152c3f14857a7c6215a148c3b522b60a420cbcb8717c65004548819704f62ee464490f31901215e5038a15143e28944df844b1469213613d8bb8903b070c662481198b642cc5ac4709853619040f490e301d61c2466244cf899e437a406d03d0056390c93f867484870cfc12190b48fff44fc75785308fc7289450a8a2d065a28e233ac2a30ce91f661c28e708f9b14345bd47cb8c8249d2368c3a30da10e3e85c8ff086fb0df41c7903c8f8f41fc65b928c8f770d9c29547b3922a289410f8a1e8df303ac4e446cd8c8a1b3216fc35324550b7616e9477068d0ac637c90e683d30a6c15890e303d206ec66242b185360b7c158841b0e13508c883910505c2027408542df8e1207a60f4941d101a508a0f4c2e105be07a46be479b800a37741148ede8ed74f2433f47418c3218743e6472fa112052a389c6230a122a2a254c59909511be6634883a8953112c254906c8bc715645ef83710bc51bd68c783ba8dd3141c48646cda602032ca1146b98d7a0f9233cc6610d7119d622e8f0a8c9b50a490282de8c770d9c6aa4627813a027c2f4423f80da08fa2ddc6191c890e062e48ae081a3032407880d082730e0409c446d8a2e0e0441d84cb1ce23e2c2a18dbf238a10621f0c5d90f150a362eb828d07c104e68308e7081a30d4c09c91af0182173c89d87bf0e3e1e24314862320ba11b418485bb21e2528c73280d10c4e18be4dd86e88c4f4c3441c8c0d06ce0de22ddc5c10b9225e454e446d8272145c2e7913b0f7e11b47c7878b0b3b176479a446da2761efc38f862908da141c98a8cd10b822962236ca5316a24c3406844058612294a09cc55902710f1e9c5803a827303c4064835300fe10140608139036a11b41e783c709960de41b3822718ea4efc544446d80fe06d43149069061e152454243c799062a8437c939b078d10161a98aa282730324078813886f3132c1bc4139827218bc06085c700fe06d492186510a921efc3c4856b06ce10141e783531f1d1016550926f18e904e603f8353036a18a492186510a921efc4e38a4480ff) (q (ReplayFast.packedGroup 6 0x1d640ba464d9f92016c6e880331f863f14213870d1f7602fc7b7864d07111c361ae85a904a205d47e6875520aa46941fb8e2b04ea0882326cfc5084e16a40528cab0ad33dbc01785a9012215a471740339f8a109c2d4809107261d548d280331f7602f405f8e791ede37440a4802f1c5e3b6c2b4c3df18a23f1c24d8d7c806716a4127824b1f7e00cc73c8dd1042738cc71540339f6a3f146e88fcb00663e1c11c8212872716a47e280a5087e0fec73c80bd1b9e3eea02dcfc51f92109c02d8e79017605d46e8804b1ede3f1421385a9014a1d4400787db024a31447a58cbf1f8d003e02587550ea24694007800100b105d62d48fc5014a111202dcfc51f92109c2d480a5012a018402d8f11009a05a42ee86b50ea21e0c21f83f708020fec7e08fc3214a1354292848b091a34247e3405b9f8a3f2421385a9014a0254049808f02ea3dbc7868dd11f7600bc1c98fed00b50e4e1c98dd082eb01847e28fc9084e15a424581750c9a003a0bac5a91f8a029404a86970ea210fc2008fc11a123f1c6e8802f02e915a67e4815f00c23f1421385a9014a19342ee93850ea2135421f83f707f615a2326c04b1ba1180676d85fb899e3f0a2d4cfc51f960f2c6e84569a14a3f0a1e6c3cd1f9513be6938fb4899f050c7a580cd2479125e9448f4a88cf19dc01c821d04463e1c21cc26b1f690ffe628811f092e434c76d43939c663eea1c4c1491db50c8e7b78dd118a2047c89c8eda8643434488842e58ea2494a16ad31324d50966021870a84af0bac3594243a0de004211dc63d0c86134a0f4d03d05c906c630981e8823700246a78cef0d6502ae5ad81b104761ccc38180ab17fa28dc08d8b9f060a09ec2e58073045e081c61f423b946e046c5cf8bb1036102ae05581b183622aa2055c23b036a28dc08d8b9f060a2ec40db8733187602ac60b8e650b8a30fa11dca3702362e7c0d88aa9176209ec39987031c7a30fa0f4c1c3286106c60d8811b27ed06c67fa811b21f206c20ecc1c31a0906c60ec8c170a1606c20ecc11b1fea1744233851501f208ec0ec41b1836207a461d423b81f230d482f8b5b24fe0c820f4c62302362e7c18685d10bea09cc83885c1187d06c63a382730ba2357c61a821d02362e7c11d8b5b03622ff20ecd44d0ce506c63318731209e1ccc3b9871f062a0c1409887011b9a17ec3038601033a54347bf90591b81046e1a980c1048630ac0d88c3b05aa305c0ec8b0d0c6a2aa45ad8297063a269c0738313186a262c09881e92816046c8e641e9826243a4697940a83632aa40f481b084872aa40ec8b0d16b60a5c18e89a71e8a1c5438f80f7187d08b614b80f7063a1c8438b8f4483b308b412b82e90ba207643a481a30485095ea4f81b5294a037c174822d12422ff45ad830915524f740398c8500e6172c3358bb90db609cc8728154845b0ba411681a3187e2d6c0ec8aa9040e347c1f2422d8646068c61f8b5b0b9e0d4c5548207045a17c419d8d1f218e144c61a9141106108b67d9941b086a145c7be41a3a40a0a6ca5282e9293e068c8ff864d2852191c12c41b1843a06c45178bfc836328dc0db80c1134e439c60b850d01ce08b461a850f036230fa116cc17089a1cbc61f41e981822aa40c189a7145e2ff40f489a7030628dc0db85c9061e03041fb8073045a305c92a8ca101ce30ac4339091089a30d2116c50d07ee0de461f83670a9215a470a878f07b61b6461a8151025a15ea0f4c4cb098a305c6508c2a8363150c87384a7213e305a0cfc315045904ee17586410182445c09f84cf03d104d62bc866d0c3d02c62ec853b026a02c409d874521c2030491291f70a1e067c5b289e716d22c4455e81310b6e4764a58419f8a82060c18680c1033e489419b419f81821cc482792a915b248948b6413b826a04ec058853b0a1e2f2c8848bbb01822db42a0818312ea039c597870d09c502c629d867122124c242a0819f016209948c1879b07a610e41aa908d05e20a6c5898389038606c41dd419f8a7619c40cf85f48383063c7828344833f4424984925d0f360f4c64f8355158a45941cd4135a2124c240cf83b9026a4d4462c934c826b0ee48849309026904ee884930900fe04ec1dc819f026b071c09a419f87720e4c093413b8a7619c42fa82570a824c2429d807f0b5219bc884925d07fe030464f821d0c5606ec0e0839322fe03043258043053604ec0cf84b122d6421404b8e4282773a6480f8df9204613bc017842702750ffe92e930900fe44241ff879ba21215040c78353068210e485b801f196a005212bc53b261201fc28091090a8202c492e879b04ae0ffc078834120410ffe64f862b07a60d543a9425784ca030464f862b072635fc315807f0182095c72d917f18c247dc0218f67282640c481b83ff16411e6e1dc80c1193e070409a477d981e2fcc1b58bca806f00bc01b8d948857109c215903488e711cc3cd877c90ab019464c481d81e213720f0c02903c219848d690a31c0d078633691ef22ae0782409c0c1157918ae0e180108b03456c0dc86330c5621542d0862b018206e4319865110b620743e287971026160418a8b6713ce2dac9868a5c90ab2cbc4ba80c11f1a2db240ec5a10c5603040dc86330ca2216c94d87c50a3a1e5c4098581062a03e45b24581965a152c2c0481381822da418a8b2a8c5706e431985a10b22) (ReplayFast.packedGroup 6 0x2e6e88183023e04946288edb1f8e032c1258fc90016126c086810b26ce1b3404f8f4b18c649dc7e08fc309be36347e2400b830604947e3811f1db63144065829b021900060488033006a00f40058e791ba202f47dd80011f9200d47b78fc50b5201147da803b0472379c7aa80ae808b012c032805a807700cc049803a807b0a6c191400b808a3b6c01a8f6f001602440a1803c808b00d401fc1491edd00d601980950122024c68780bf1cf23eec0ad8034807706bc10a4035806a1a9c0488093012a343c73c8dd1005e002c7e280a50076392403a8fc11f860fdc1f74035806a3b6c0488093012a343c73c8dd1006616a48d28e2f022a048c78880031f8d00d600580011f9200cc2c38f4b02ca0aa40488093012a343c73c80611ba200bc05f8fbb1f8a00047e484270b5202946f38f871c561cac114869904a21a947e68e4900ea01dc7e1400b800200cc30e8fc500163d2c27c86710a2600d473c8143028e3dbc76d80bf1f7600fc02280471bce3e1c1238fc1045210044d9403f8066002c7a580351cf2051c76d8001249e186c3088d0d1fe500d600080330c3a002c27c85130ce23d2c05d8f6f02823b6c9ee82a9053a0372005c7410065000e06a849b250d000600093a7001639e40448f6f01163d2c0a08edb007e00cc0018fc1016a16a46e880350d2e1cf47e2808f09aa0d3c7e1835d207d022e0018fc10b52022405a8dd1006a1a5c39e80331f8a024406c90ff2512031a005c03301123dbc04881430115000e0448f6f0066184404880b524f6197400186a10eb205d47e182051cf202f4005840d106e069448a8225120d08160a4838882eb3f142128392801700cc00580cf01b23b6c0aec1411e9502d604480010066186c30880911a1a332c6284089800200cc30d8611012234346e880b501123f0404780950126458c7dd80911a1e39e46e88fc502ba0fdc1fd91191f85056e10e822902b505762d48e2f0d321a9401980930cee00e410e815b84463e1c7da81a50429022604780950126458c7dd80911a1e39e46e880330c2218742d48fc5014a343420080891e96056c33b8147043a08a476d8f87019e01146d78c65069a15648ee415b8122374400080330c36184468680b5999614dc57140898122024c04a8d0f1cf23f14200808f22c63eec6e885a9011219dc29b80b4818f13540ad40b582ea3f1a044c0330c221874049821d044602d2000c0331f8a122c0008fc101123744a7e86970d4245743ac84a31e2236647a580d9018d056e1a78fc2818f08149448fc2811733ec7a540899ba201c624a84a315c500062458fc50002022c04484251f8649ec2518fc71e22374457180330c2218742d480a5012a0244049808f1ba201c47b78d0f22c639e47dd8837005e2c0c53e80c7043a088c7a580b588863ed2038cdd100061a5c8ae86851b32030c24b40039ba216a471780af1cf202f441b4001800212547e34001800200cc2538dd10006049457181231ede0b6435d8eda800700040198dd100063c4416c910e80073f1400184cf0d81000e05a8f6f02b6122c2d480a5112e1a1415b8003064e0cc403840b5891600cc2d480950122024c6878e791c5e1a5c8ae80b51e2236648008f4a816b00cc16c80d51949000604a8093011e3efc0008e79016a3dbc8b18fbb049e12547e3815d02ce128c7884175824633cc76d415d9ba200bc0258061006616a405285dd19821a5c6f38e2f02460aa476d40b59f7e37440ae80011cf2018424585a9014a012c01784951f8e01c41ef869722ba177418b814322e23d2c67e8f10800316a47e280a5017a02ec6e88fbb1ede0ccc0ae84951f8e01c400080b480e3049466a83de80673f14019825f1cf205d47e082e500e2343421484251f9a3f0c24e84a1081a3d32038c25f1cf201c47e38dd101763dbc0928fc510de000c172848b04be39e405d8f6f017a37440388fc7006616a405284a31e2220dc0ad8b0285cb097c73c8071017600cc56e93a6816b012c05a82e4899f1d64929417580e23f1c6e8825f1cf202ec7b781251f8a02f47dd80330b520d9c01a869d0d421b843ac82051f8605d4044818d06620ccc7df93c724b20f4c396425f899e023c04a80330126097c7b791631f7637442d485690cee0874114822309de3e1a2b4c0331ba201c47e3809115c6048c76d84a31af9133e0198fc507ee0fec2008fc322323f021ffcd0d0ce5097e6e8802f00e23f1c01985a91f8a0f7c350875902863d2c1ff8fc1099e0fdc1fd825e899f16a47e280a50122052421f8edb084a17ea1ffcdd100e23f1c01785a907be1a843ac8fc50066024410283fe888f1d64223403d807a3d2a1ffc1490c010e262678eda84bf531c7e1424b9ede0ffc6e84071894e00cc28d85a91f8a49ec24a8fc11f9601c473c80bd0176374441b8fbb1ede33fc34f825f0d1a1e647e187af24ee15f434a85ac80e300cc93d8fc1092a16a47e280a5080201c47dd80bf1ba2092c3eb8fcd071249dc43c8fc287133f047e28401006616a40528d0d19c636fc135ca411f85092e7b78755234a15a41c44071806601c41398f4683b74694109407787ee10047e0835720a9016e125843a80673f147e4842700b600cc7e1835d0c9a39e405e8dd11f76094412581751f9a3ed43aa9055234a01dc206826b1f82379c0ed464d9f923f14213864d0d52))))) (q (q (q (ReplayFast.packedGroup 6 0x1734984944b01b9022e04c809b0bd1022628685cb0f6d021e0a28398810b173c20e8f7d017a512203dc2bb161101dea8e80c080e303c48a1405783a20002028c5cd23be0d848a2404d82364d42022d519105900fe55980008077390490d804918d500e618a885a806b152c2ed802e80670c2c13d83191efd00c628b807e805f171410382970405003e9a8869080170a04419800b001e384c0fb8fb0801f07f40fc8dca801740346f681fb1f3d000e4d480e7183100067e28fcb00163b6c6e8803100023f0c001842501660112000c431007e003c24a800f00023dbc0058edb007605040428f4a801f00047b78fc500723f047e48dd1077e003a000c0391f8200fc037800300023f140268dd1009602cca7e8697011a00d4218835d24ee1cb47e5802f1e2200cc051820f1cb6055c0b88fc91e96467c7df84270fb60c6c09984d507e900ce000800300de00fc7e2804d086249dc3968fcb005e3c4401c8fc11ba253f48d2809d1f8a3744059804b000201447df816728c200cc6498e631f6901461388050805f05bc08784db09a200ba01ac00b1db6030c0628034809b00e47e08003009a1a5ca7e8dd0809b00fc8ae849500ae3f2201cc03f009a39e401c805880bb034c943403f807e01747e4403f80e200fc73c8411081e0ffa038c071003a4d52038c03f1cf2000403d403f80163b6c01f805d1f9205cc0388f4b09ea4502038c00b028e3b6a02ecfc700163b6c6e8803100063ebc7e2405987a21cb202bc00b1db6000c245849b2a023c42026c001081a341a01cc3d10916002c76d8003009a539424d8fc91e2205a4a17909d0d3a00e2026c057009a374202bcfc900ae4b141dc872d091610c42068fc51cf202b4213805900e23c4202cc06100163b6c0018001018a05a467082491cb600fa02bcdd1009a0ee41ab843123021cb2026c3b929ca0f347e34045879632ca01dc00b1db605cc0bc815d1edd00be02b8043106e2452005c02f00163f040268f1101963f1401d80591ba201143ba8e7880b3145417d848124da51dc2a0817d21f901367e28dd1009a03347a5800b1f82000c686808729fa10a434b8fcd22ba33942458d98809b002c7e080011a1a3f1401d8dd1008a437473c40399c5e3742005cdd11f8a00e473c800b008a0fdc1fd92c51f850116001802f1f8e0f2471786a10eb21a6435280a7087e109c21484251f923f347e1928900de119c7a58fbb028600cc7b74039805e3f1c0018fc51ba202cc1e4804d0eaa46948e5805d1f0e311441b400b86aa00bc7e380030002030c06580cd1e223d2c0b080391cf2148c7e28045001603ec36087591ba201367e280010a4600bc7e380b3079201da022c003077237447e580b300ee1d548d2805d008a4f8201cc0cb1e2203347a5816100c6013400f8355005e3f1c00180011a1a00e41dc8dd11f8a029c7178697028645747b790431b323f242458173086e33940518fcd0492325a01cc0cb1e2203347a58161018600bc7e38003001603ec84e869d1ba20f34717402f9a1a022401780591f82011c23e83550072310ca3380cf0a2e174c6d895110a9a3a3202ccfc5005e37440438427084a3f24a728fc2805f37440448e79005e029c00183b907a201647e28fc10d4200ec22340898002148c28b915f1a1a41ea043c003007653f42f0820880ef0fdc206826a80e33f146e883c909363f1a02dcb8b0b362e22007d28b02be02dc00187550eae003c8d286e11c5e01748e5818d1cf209e47c38c451f7501166228848807700041fb84010a4639e201ccf33008e310c1aa903f20e5002e245848d075e10dc7e440039f8a00e40058f6f00063b6c2bb91c50bae374401d8d0d008a103c3394045a38a13842bb40039ba200ec7e083bf0166002c7b7811502463c447e3849b250e4d9c0138f4b000632f493b8f3f1f923f0c7e684df07f20d3c9d687d68007002c7b78dd1022a3c440b781231f8e126c087803b1f82000c94380451a1a183c01c806900020e940438ce300a345a42f94045a6ce3d2c3968c7d1f8610dc7e484df052100ee01c800b1ede34341aa803b1db604540918f111f8e05bc24d83d124f6043c9b3860f0e5a496c7e48f4b09fe3f0c26f8fcb00860f2c32c8bca807715dc20984150ce500e6022803915c6374201cc00b1ede00e47e0803b008a3c446e881151db611f40238d0d0a7219cc0778c8f0ae208f420d404580163dbc02294771db639e49b38050808b39e40058f6f02de011489c8edb19f201460a38f4a808b01140058f6f02de0004a528192808b00e47e0803b00163dbc6868fcb064a01141ac835b28190116023914703d100ee7e58dd11f7639e40058f6f27c200ec1e582130d421d6402285371f92109c6e740458cbe00f60788a06807700e47e08e791ba24f8401783d11ba2002c7b78fc715c6048c06d8edb1f9201c4a3b403980720efc6e840399cf210041b3800b1ede00e401e9147007500f60058f6f00661004056803d043a0f1a01ec00b1ede451c7df80331ba2012c20080ad25fa11043a8818f006602b40308d0d216e00f47e6825d0bba01440b381631f923c447a58529224500f66f58ce90a7202c201dcfbf00d601b40378f4b1f6a106417b886c807337447dd8e7903b610043538755044200e471a821d04463e1c21c8fcc806b4a1c78840338852109c7e68deb1f91) (ReplayFast.packedGroup 6 0xc34311810d120e171c66487cf007a413c26893b501624f0447f410d86621fbc31b857d021a043c94f8d6b007a24242548912821f1bf46bf85cf0a2e14dc8b194490b19043628b93a90a861f9401e84a7099a146c6a2890882070bac38440fb8996044206dc5d3066900ce31a803281b314240a540b181625422069c50328b1033e01385aa8197173c49440c7860a4982062c1c7037d030e25b8a12817f13440604035860e00d205ec2eb275602d205dc66103c2515201ec905017627ec28a803d099a03044f38189061a14ec28d8ef121c2271205dc0c113ce00f407380bb037241344ff80bd138a2d244ea40bd807a02f487040bb8182279c0c480ba817b03044f38189007a131c0dc80bb90ba1d9439d941113a902de17580b5a22601f2059c8db015b0bac451807c807b281c01e89f90182279c50285c3061a143460840a7836a01fa01ec0c1140e279c056803d22761efc00280a30afe141c28589ff13f6135c4ea80a7037102be00280a2815b281c056804301a218ac05140ad940e188489d87bf0c56028c07c89d513fe28142e090f0814f32a448240a5808644ea051cb29018228045b3831501462f442ad86290086194401c87c90bb21cec331934504e60f5c53940a38146444c45440a381822d9c18a80a327062b5c2e8830514022f348568ca30d2609cc3f3933722d9028e0608b67140229cc5d887330e3e028c9c18ad68147411c5e7409da2761efc3b982f319a102364b781b712390226187808880af2acc02b408ba19e1e1a03dc07b148d021607580ed037e270203bc5490a5500ee2c187932425005e6c08d5d069100162e68d5f0b9a005c042800500ee1d14266803a80ef005c2e69113000a16c2026c96d12e60f6c4b3404b8f8626a200bc085002e173407886bd000a0304064829b0c5601348418d350b9a19cc02585f4809b1af44274017800a005c042808d0b9a530c57380c103b211e49a08541094e013403b899d181e1df4073873e80ef4d0423c807712ea26341b5930e80ef4d0423c8077170e2eec5488a1f04f6062402a91b718ae315203bd34108f2452a026c98117e6452c5f1404ba86a541a01bd4330ae900160468085002e0ee43a385cd0bda0994002809d09a206ac82080370a7e19bc262804b009a37dc74b87b1296607ec0fa8f1d1f4600047ca810b01aa035c2c49194809b023404280170b9a027426884c5000a1d1c0d59041077217b41328037009601340458d7a809b0c940468085002e0ee43a385cd0bda099400290e7013a13440d59041006e13140268e610b3e2c1c4d581191c7d01360468085002e0ee43a385cd0bda0994002809d09a206ac8208037098a022a025ce990116408a01bc01101e247fc80f8df91fde3de474c9023016e4a2c0258065084e057c3aa87510bba46940f382551c5e000480a818105b6442a002c0170b9a02742688747010a00141a9828f037a31e40e185230511001600b808d0a7e140433785cd013a131426884a70e8e09cc87385ed010a410400282f1287a44fca1a829b26a2153491682d31a6a06d415581bf020602941b38449246e072c01b80f1032207fc3734037a0164d043d98d65032d00162e68017013a1344046808521ce1d1c26290410bda0cec174881f0dca0c842cf800501be0acc8ff8037009a1ec404581491b710136001804d01462c1c03b80e708b6397a051ce9d1cf6360c0fa8a1c80ef2c1c073811f08b635da026cea31cd6361408f8b06806f0ee407880371d463a8474d8e6b1d1239f4215928b016e05ac02781e70ea100de078803707a248b201bc62722823cf2002c0850e8e0cec372808d002e0ee48208005002247fc1558e83009900160468085002e0ee43a385cd013a134426285ed05d20c8437290410bb20014155910126a247243f180371ada01dc58380a3103204646b981ef1ae9028e73a8e7d03da361203bc3b71d4500de04583b71ed2050c7c04005a082001401b80770116364c0fa8edc811746ec0398b1a80ef3bdc77a8ef307f62c6a026c01101e247fc76a8d951dee3bd47718eeb0096095421d4037a08200143d880f11b2a3bdc77a8ef3006e10ac7dc4017809a005c2e6808b00ee173404f89e080ef013403b87ff0e8d01de98d804d0146425c313808526c6005c9d38c77001201dc9a8817d011a42bc29983470e8a0ba4155812112aa0a2c18e894080ef173403b40a381e2029c9f6408ba74e422a026c08526c6005c026852d1d850136321922d0a9a4d4404285cd009a0e9c0458db328be435a045c0491c35005e73b808526c602b488980af01821734a1e8017011617ba00bc0690046005c916804d01460e5479280c8815f17342f683a7011502b604d80970a61029e2ec931a810b02343f285170b9a029c9a88d5f0ce6233430a86130c2e06c409a82370109029e04687e50b9a357c1f48c450be902962e6832a8127081c0cf408d8b9a029429c9207011a029c3398c610125029e04685cd014a17d429c833f0ce6024e3728008811b173405285ed0bea14e40468673188a024c9c940a58b9a029429a8c690bea17b4037945b19d102962e6809c81470c9442988fb117217e4473409d816217b2049d147001210d4a70408d811a50c42e68d252226134430688a48123153c2bc408d8e8e2bc41a080bf0b9a4fac0c992fd02e602340d882bc811b)) (q (ReplayFast.packedGroup 6 0x5be0b782fb09ca059c14d845108fa22dc1aa851b086e50641cb806d0aa250943d4824104d205fc43f406d88a201b4341416f89ca0a6c3238451020a0bec23e804702d61f7c341802b231e091435794190a8105ae33090a302d505860b080dc82d71acc895800882cf0a6c86c829b03623b1c2ea81c309ca0b5a0b2c4c30c8e195a0b1c557034e058600d86f481d70ddc4f9400f874e01b433a927f0806003c03680270032007c012856f101901b603681050c8e1174252801f004a0e8c1d382a3004e2ecc075800f162605843e98f3482c3009ca1283e481d70aac359826c80db009c00280eb136901ae192806f00da01ac13388752039057e2a3859b07010576a1092690481056e17a860301b105161b8936d01b104365a283151711033661388111865027630a94e1117d01c60028145013a033408680f100e23344470815f1376056a038c09d17c20274470815f019a01c40ae818f17ea20ec84b929682bb2384873815e82b70a0c2e184b317cd051606684a71cda057c04e8163070a22fc22b84550022056c259814482b7201c837414591a641ba04ec0cd021a03c40ad8e6d02be02740a284b319a2171c4dd8bea828b03c466885c7137625fa04ec15b1cda057c038815d019a04340788667028a12cc22789950e1602744a94145828a0c345c6414591a60344253949f028a06ec1878a9682b703340388161094e0d9c1bc893102be0db410d40cd821a03c46038005113e17046688c07000a227c2a485c101a2192c2ca81b5293e4f6c1828b3a80e301c40b2815b01e244ec3df8789000a227c053c0a7243901c60b2815b094e36ac412926d06ce15ec066816702be18a403888e100220dfc8374167894e2a0a0b2c4a7180e39b4541815e82c7309425989a082b7129c0b180f102ca144c32584b102ce056c44f41678c52043425380f101a217042a4913b182241a43e281b502ce4a34146893a82cf527c1a14165894e114c936884b1f7a0d9c0af93df11c1058e6038e6d1096057a0b0c62900e1057e02684b30371057660f84b31335056e2e98383254e105a086c4a702b605740868161095618b40af807106ce24c457c415f8a0e3032086c15d02b6043425985071336141c078862d0ca21efc3c484af096648740da807f137625b2086c15b0a1a141c5f2815f097604320afc9bb037105760ad84a702be0584286850717ca057460d41618a1633c20afc15b094e12cc2578507279e057c0ae89bb0145057e283850d12f505761bd841f1f7a115c121415b894e192c0ae815f15be49b40ad8161095e30941c5850d17d50586051838b0415056e06884a70c9605740af8adf24da0d9c412804708a60a84330866501e218a405287bf0f1215942b58545036a01fc1bd815b280a12cc2ae415f82ba129c0af862900e20d9c936898282bf05740af800503ad057e253926d0a1a086c1c5872882bb129c0af84b30c5a0574936884b06ce0e147258071057d05760ae8161000a1c8a0aec15d02c3129c2c7415f894e2a0c00286c50b1e0576332807f154206d42a4859482b71994068807105863bec61441578a2a36cc873883b2422132c10c8453050902d617592f10169052e0e182ac82930bac87784c300f904d618585c90e06205ca374133826a250c09980bf226604ca09ac133026a4eac0a3c4d1099224d40584135809a00144a78147128e0db409a850d1ea6254a0a3c6b9026b04d401c81330b4e166c02693ab12a1051628a8c13091104ce002813282870a6c174949f0c8a106c16f94228267253c0a281430f7e1e244a981331232539c01c413392aa05140a187bf0f7a413c3b98133129603e44a6851d267e38ec2ec8f35128d05160788954828744ec4aa4133826604d6002894e82672554078913b0f7e1e24099813500fd04ce4aa80d101e244ec3df87890266250ca4f8135836a48744a9413392aa03c489d87bf026a25240998e64826b255407886290266415c28384d7129904ce2e08952824b010c328410f85aa4d12086c507131d013602689728127070c626404d809a17647fa8092815b19848aa9152812701342ec80932636028a049c0c1123a00e40db8957128a02362e28092809b00140608957128a0c1404685d10146357c4b6850702623cb4a5e83e5009902360608039000a023448e80a312ae09ec2828944807302b401c80bd817a04fa01cc03910c2043c002890f122a0344021810c815b00e4430810f000a243c48880ad122a165c086ccd10b82244a056c911015a00f4002890f0b3200e4484836f10c2043c7a98912815b244401c80050992242c0928903000a04344874039800a243c099803d015a168c89d87c90e761ef482787bf0182240c068810f0fda1fac48080391b122304331851b085e060c0c3818b04a21f948c689c7120d02b648a80ad026603044818005121e2ac44548142815b02b4099c133026a245417789030996001448784c90e8a050e485810d122104d609a810f000a243c068804319a2171c4dd8906826700144878143122a034402181328287132c32f4133826a132c002890f01a20a6c099413589961434374884b120d04ce89d87bf0c52043c002890f0fde415c98a85c711fa241c1bd8a7a824b0bbc32c861106a61fa2088c04301a1043e1848900821b1fbc2be8331021a14344308907099a44240878968821b) (q (ReplayFast.packedGroup 6 0x45443fd851b0fca2602037c0650a12140c4c08e3113390196032806d800a268a032c04b12ca00e4099892d036e02344d4404b807201944c0800513460d4c496804b036e2634a5989a9026624b418385c7054a4dec7344067898a4c22032d1af133a04cc09894bd07c9014636892a707060142031c30b02bd01862cd87128097268c01c892d036e260431189a90a920c3ca59850d109a259406084cb06f2439c1b38183225238543c7804b0db22f64412405f80de025a01bc03700c201b419880c9029a018c032806d00c20cc402f80c8806f01840368331019200dc031806500bf02943df871f02f100de030806d0662032401b87a123c6029201bc06100da0cc4064815b073a018c032803700ce029402f87be80cf01840368331019215349a881df00c203c40338065229a1b947fd403780c201b419880c9006e17f430281250f7e1c7c002806d00ca411443b403780c201b419880c902b60e7403380650b7a176401b81510f7e02920a8c06d00c6019402fc71f0e0221da01bc5cf00c201b419880c90c8a017c2a69351245a00dc7ff837d08c205448ff85f282b7019c03292a282a30184078806700ca428c7fd406d80c201b400280f102a2056c93e885e82b701b4052806082a301b403080a501a101b603687bf0f121d743cf800502ca46bc0b18d2100c20344a5280df293e06d416480430cc222d42e3815b02a223a446181c9073a114c6de41638e3e0184032887702c6217c02182e903463fba0b2c7bf0e3e01840b280d110be058c43b416580c6019417494a5034647247a8416380c60194181415182ca0184021805f00c6019c16482e90536527ca5281bb036a23a42b3839d0a8a191430f81510a5e3d620a8c64527ca0d8c015414d814a346c690406d80da05941f2406d80c22214002889101a2171c02194a110d101860ba814d02c6018444484cd102a01b441a800502a21d14448839d02ce4de49354151829a058c03688350b8a2252030c14d02c601b441a830f00c601843fc80e70a16054c36986d70ebe05d403390bf1a22223c42e904d111505360b9806d061a05d403180610fe206240c0882f25b61ccc36a8151029a141c28580df108a201441e418180da05cc3f88189061a05d4031806105d61f2c32d80e9107a129c420850b01ce112c23490c502a105ce0c0817303121fb20b9c181061a05d4031806102e605440a685070a16037c4108805103505ce36c8739030205cc96d880e83030c34031806100ca09ec0c0818d045e19940a886d90e7232520c0c181031206dc0028800830309ec186806100ca08ac0c681890301063635887371929060613d830d00c2019411586b10e6e05cc05c87f482e74e0c0ba406d81f2018c033806100ca06043d387a50db61c9c3bc8191000a05cc2838d1109d6139c28d806d061a17dc94781510b864264457406d82ea05940b1888900da222a0b9c0f902c6018c0328172830305d407c8181032200140c6419180c6019c46f85071a2213ac27388c30e2223420c6c06300ce019469092a311b20e74688863d216222ea0c0c17500ce01943bc800503024a8c05e839c830303e40b28163112a237c475830d0a0e188c3ea85c707ca22d2036c51500d905f631186a282f31c0443e417582c622640ba88e5000a23bc03280f91056214444081b70b92067a0bac16311320c3403180610a0e05d43bd86db02a2062440441758a0e018c0338d1109ce13a4463851b089e145416088d482e7223c380887282df13442a18c690161058e0b180bf817e44ca0b2d27f2501058e0b1816f11f234843d3872702e6059442841739a421e9c38385c102ce20aa0b7c163105616fc47c8d210f4e1c1c0b385d110a1059e0308065061e08c20b2c88100c60184032830905fe0c04188829710ca357c1748cc5294a47241a28c45046a39320b1c00511dd05869c180aa829f17246684135826a3252075c14f0ee2545a04cc5cf0be1023e00282fb097e025c26b9309046e023a04bcdb300d20bec992808f801e0a9c733406f80d20302036cba500d2476c450406b9fae3f4c1e28dd480d30bec1c284c1001e01a441f9113011e025c0c9801f02120bc40e9880b01a2200a034c069001e06ec17d8377176612141a9806b05e101a617d838706ee003c03693f1001e01b417d837700d22eca036c08f013208fc272883f249101a6645800f004201a4036852322420e9c7d9929680db0084034800f09821aac71482f080d718fc877406981da41ac156400f88a2191c14d800f00d2322c26082fb06ee01ac3098661090641dc00483a70c8e441c3e8810502d501ae007829b02ce01a417d864708a20e9c0f1406980d2003c0b381650536191c228806b03c60bea035c5a10d7901a628a829b00da003c22880c101d6121c37c82ab00d201bc6d5951909e601aa075c06d001e11440b3932101820a6c69b83971b6611f437c8dab019501b600786b3055636ca007c16f001e527c2608c8b0536114407584811d9a0ddc66281631d8e058403685551669058e323866d0cc203741dd933904220024a2b82cf0949058664581670536191c2288ec70ba2058a075c16f001e322c32384510ce219bc0b0400f8982322c0b3829b0c8e11449cb80eb13e6423c338866f070e003c272920b02c505be14d82b30ba20a6c040816e82e340cc81c83bf1c21) (ReplayFast.packedGroup 6 0x3d47ed922f1e2500a60028a61170200945c189eb24d61e1c867802900122b042db8b14805300140148b87004a051a014cb8114c217240128b8323a227aa012c005170202f45c389eb0c520094530930d1709009605e8b87000a2e04012800901a1009607c8b7f0ba202f45c38005170227ac2d2913b0f7a413c2f685d9267e0e9c5be402386fe024200fc0c1157a06dc51f81b50afa208c5578689060a17443a5815d03d614040608abd0c4641c42e38517159d007601b827e803700dc35a4019806e1a1a006cbff150e081c59c4009801a06d400480c1270600640e180a301f2006c35e86b91cce482400e8b6d175e0ea41869062803b006400d86bd1cce1ae407c8009009a00745d388b317450076004804d001a00640e180a300361ae435e8e67018203e490481b51aa2171c5b0830d079d006e00c80f9001200340e180a30c464e0c02680c100862db45eb8bcb03120c342e085070eda310200cc005270600340da80090182028c5e380190b2a4834004803d014a16543df87c90a921cec09a8a768033030400e803c801b003400c801b189a002406080051cce0f9405185a100fe2db40558baf17760c3438940198032006e6268cc5001200f40608c5d0d7a455434480430ed9006600680f927ea0a6c1598c4d001200f422c8e6707ca26d403f90770bfe0ea46ff902703f63ea2006cc4d0012003430686470c8a50c42c0400d80460304004803d05360acc140913f21e60b9c6be804718ba313410b801926a206cc051800d003e1f1c03f4019801200f414d8c5d05023134060943507ba164402180112276028c5e387bf0f120f940f280190035008e6268cc5001200f406082cd004a2db453c827b0eda008c00f80a30b9a4d4437d402580861af41f2807e80470664802401f878600765b68bd714f20234597401b9072484c53a40198bc649ac2ed8a7680274e54159400d8fbe2ecc37740098012006c00e835524b60a6c0608013001a0064a8c8d4b112600aa00cc01d06aa030414d925b0036002400c80290762003400982e705c2056c2c594750b260bac3fb849d003e0d9489381c527ea011425d84b50ff9007e1aa83b1018253ac85d4019801a0d54009925b053603045638049004500361aa801324b60a6c060801f0032009466193c52676025414382e70b164f94643839921764fd400685f2804b0d5492d829b01820094014c0a1050e0eb4413402586aa004c9f78019003e0a6c1d8854d09da003c0a888ca8027496c14d80c10d6602b4173828707620ebc2458012801300741aa925b053603040128029020a035c661872d0c3e0a1c004402980a6127c0b5940c804b00741aa8025278a4cec029854d1e6a520a012c49b003a006c082802506aa0ec42a6829b0c32184c2c9925b018200a4870854d0c26186400793950cfa011ea1e89bc80534384309829b018226d489393ea804b184c1aa925b0536030404d80292135006e00e835524b60a6c00d8021004a011c30985551a820ecc23f83b118f6319c04a800f0a32173c7be4047804a0d5492d829b008e014c24f816b0c3d014e661809f0215011e012802100360d5492d829b0182011c035839920de331417584d31b8e23b4851805280d73584238847d2146187c1578053815a353a023c02106aa0a6c0298047018235fc37e83b1075e318404e8338808f0d54010804680a7014c1aa925b0536074c65c81210c3e0aac23b856280a7008400d835524b60a6c060806b07620ebc0ee848b05c60b9c00980531f3901ae012802100360d5492d829b018210c4143800905ce0b840ac81dd05d60ecc0258ec700220e62029c0250042006c1aa925b05360ec41d781dd24160b8c1cc82eb00962ef40084047804a006c04393488053352c011c047189a4faa00ec0530052009c14d802306be00741ae806b00121a0c1b08e43076a027c04a8d3119b21904060812709a6145464d406b80a625c41ae829b05a20b346a78cd880a702040608c6f024e25c404082cf059a0bac14d80c1056e0a1c1d883af0afa122c249849502c6004ca068ce300d622740b280531e560f146ce405381fe0f14029816902e103fe06082531bbe066c2f98ecb23d236b2029c04f078a05c481d8ffd085e3cec37591a9213a215402980fe82cb00dc15b902d205e38048158f270086096c21781f502d2012c02982b882c7049c0608081050e0ebc24983b10536058c67185f304c649242f641638e1e0ef435e4081824e058c1d7809f0e5a00244b882eb24b6134c0408ccb1afa16ea040c97105d6058c26983af01361cb400483b32676496c14d80c105ce164c0ee80811f35058e92d829b024e126c24982e702c60eb4a12815a82c711fc1d88009014213c20adc29b093623b42c594f082a309842a681c8802715f415b87dd015a509400986f7059e1c1436f824d02a21b2c76591a1032a066ca2881cc82a3313c8d0414da4ce0572092c3f5235e0fc201dc5c10bb600ea06ac4cd226502060409048807f0bbc76c803e812f0b2c06a86ac810b181c248406f800a2c8a036c1310d96399a032c29300ca36ac20f885311ce22e41a5884680cb02141c28f8a8097012c099806500da263404789970ba226a40028d5f1346267431185c1159501b64d4806f0b8201b2037c06f0c4a0194099804b12ca0c5424c8c41030617446af899d089a)))) (q (q (ReplayFast.packedGroup 6 0x2e52046c011007a2e541a98011000a30cc5168a9f036e188c01f906516a6081c61b403d802228b40028c330c4600dc0498a9f036e21345f9846d0842023401e4093802202340088005186600dc61b85c10ba2188c473803f0bea0ac4139842120e1023618a8b52806f004400480c1011a28b432a8036811b02cc0608009003e001404a808d16022e444cc8c0b0312015425b80e702564dc496d408d81660254049801f007e023413789850f6a266a046c0b3012a024c060801f011a00940618b92811b007c059809500aa00240468c8d15da06241b784b71a5902360c4803f06320cdc39d8ef10a3602cc00f809b094e12dc046817d26122f6a046d3090119026e01f8319066e1cd4361801f0166025402a812b0252039c07a9113180102560608009003e001451389ef142e28f44e5803903120dbc25b80e726d24b6a049c0c10012007c002803f0b4e2c045c8899918160c640c484b701ce015497f8336811b142c2868bda80230254046809b0012024c00892a707061fcc85184188127026c05287c90e761efc004808d012a00fc04e80a101464c5423680931479028e5298a6519b62492050ca27169a2a6c5d88b90813b026c14d8009011a025417494a5293e2bf430587e8813702340688005169a167404d40938cca023404a862901a2029400487bf01264c3423680a0811b0254314808d10f62a9c00289b1261a31d2046c08d007e3042046c095000a023204ac09501460d4c04e85c1014a1f2439d8b511726336c4cd40a3812a00fc3248501013a02943df87890012010c2e8874b014626ec05083e10651028e03f855f18e9028601f8e65181902763158b4d012a02943e4873b06a62e4466d8998812b18ac01f80d116022d3451380871b920304617809b013a536c04a8c11136204e438d409d863a0a5c390872723c61c5c3f38d4701fa0e9c60d409b96020c7440e40958b5e30c2049c62f10f500fe04a830d0612277458c809316a604ec01f8ed915ee2ad2049c309012a2d341868b19061e0344a4f809316a1025618680950c56070c1848b1918962d4a04ac30f0809024e05287bf0f1203c40da921d169a18ac529409181ce3052046c6810846172453f4087856e0322040c065001101b618580c113ed01363ac801a80930c1491440479136132c023804914d603ec205806d01f22e52024c06517362dec26589f7036e01cc1bc83670f9a2dec5d0822708ea152470a4047899605b4425846d081601b45ca40378096007c004805527d20c9c6f7401f810200dc09f8037008e020435986730a2a03a40dc804d0012030400f8b6915b201245db4081816e00da035c1b71099018e319831d219101260c4885d1e9e4b6a01ec6230b9215b200fc0c10012018c3ca8005014600f42cd80491086007c1868abc8093018c399800915b62dac96d81890099007e00280a300c61f8401e859b0f2a002402485db257e210c8b68311003d018e8fb80050146188c0048063009215f4023876f0ac2170456d803d029a074437b905e80c70014026803d0092028c0358063001228fc0e88631001228fc18c8331225e06244388297149501ae060800501462974024803d225e057a024c501009201ac0608009147e4894193892280d70adc2808047018219cc91283270d11014e2a3863103a2166c2db87190f2e1612024c049007a00140518053021e002441140538012204a024c03d015e49ac3798787219e16dc0608b10808f011c33686710e95011e01e80490146030489786710cda00dc863805314ba2d7c5b58b11270606dc0238207157a44a442c94da80a719c433690c7007a01240518623018244bc2df806b14da29dc5258315010229bc284847b06e22fdc029878d03f23a92040c037270628fc31a86710cda431c2df84cd0e4a1bfa035c6710cda431c01e80490146188c0db806b109a2eb2035c03d0092028c0db86710cda431c311806b109a2c82035c1b70119014e02480a30c46030489785bf20e219ac52e8b6b21822c42024c6710cda42ba023c0c116d615241fb85590ce200dc1b38465114213340dc874524da51741968b64806f0024002855a806711ac5cc4031924e17144d040298a0e1dba011c0310066308c2ea88cf038618ac05580290ae60a4c01183910f8229ea014cc050c4a264c0148b8b0066308c018862b0156024c57d8319006e2fa40d68c28806f00cc6118031119e070c31580db0156052c3d687c0806700cc2e08c28806700a45c58623006e4e0c01980ab10d62d1c3de91e3060a0c54460904f0f6e1dac022c1830a0246ca01bcafb006217443118d5f183a295c5a34033814a0582018c031152a001461185c90c4600a45c5830b2706288457d827b017243d4019931f0e66146c2ec80370b4e06e479a8be90a1220ec60240378f122a540028c2329ce30a2018c0ab000a308c54a803110d63c52018ca2100522e2c5d88b46805302fc014402b89a244ca014c0ab000a308c06880a500861efc3c4949f036a48746144025800a2e040128b8300562e1c2cb80290ba200dc56080a50f7e1e7c02281b5006203e45c28ec50b824ba43c590a6808b00ac5c38037158202943df8789000a2e040128b830b2e48745c2403780562e1c0028b81056e0342015c95b000a2e040128b8313d6166c01485d122262df407c810316fe2b04a77851d03a2) (q (ReplayFast.packedGroup 6 0xe9c61680630e2a1c7c3ae91c710ba04c460c8bab0021010e28d80b08073001c51c403388a60042013c027018a3d22018d49f294a48ac16e4007800a001a010c4cb0b65001e04680310042001c4dd807f1e9200e401980f28073020c07889bb154626c46684033800e00844dd807f083652bc0038021137601fc20d80331a7e04f2019c007004226ec03f8f4908360fc404f81368063001c0418bf48043001c0418bf500620084078808319a200cc38d40318042001c0788a8f22761efc3ae8083006212e4329801100670c4c0464021800e020c0198bf5007201140108088807301c40789413010600e438d4033800e03c403880831436193c3de87670066261c5468a8f18062bbc6fa8cd1002200e68d78722806703c404180711436193c3df875d01e2020c2858033061e334401885c510ba3092019ca9310ba249a003c00706a60322003c3530ba2357c003808d00fe357c0088629010626ec01980b3167d00ce6af80110c52020c026802521da2582003c08317c200440788039036a023400389b119a200cc0434007a2761ef482787c50de2020c1f28007040209cc04c85d92536137499f851b00ce0432019c083008600ca044c043063d021e1c68b56808b2d5c2e28a5480730224002803880870c1402685bf008900e604189f100720c340c48087139a010c46089de81130014041808d01e228c489d87bf23c602241a989b8811317140418621061e02247328a0f13762862041c0a301a2010c05287bf0f1202b403f81b5243a478c04880a708a6004404186211d0e4562053c0d10122020c2e38043014a1efc3c4808d015a01fc0da82c50ad5020e0688043015a01fc0da80a50f7e1e2490e8083014e0d4c5bc40a7866203240568083014e2cdc2e8804c814f044489d87bf0f1202b4053409181a2020c0518091015e171c05291e30c4203e400888f328d902be0518091004a020c2e880ad009a2cc2048c083015a028c0578043014a1efc3c481b5012218a436786290106174407c8011009a02ce8768132815f01fc056c0d100861ae2051c3530107020c068855900430234a4f94a505920ba49158f490836072404d80210a36096418881e905b902860da949e813b13dc008409b85d220ec65a4093a49e0042041c0d12016023404189bb099601fc0da8093014a1efc3c480430c4215ac1b3926d00520042049c5591545020e06880a50f921cec3df900b0136024c2e481350106142c4ec804580860112049c0d10136010c80580930cca142c5278045862a0112049c09b014a1efc805862101261dba04dc0a50f7e1884012850b0136292464e94a28137010c805814e812716fc2e0804d14b1011678d8cd1008a1c2a048c5c70741016e04d8091002228cc02d8b9b01822d640258309026213140498b09063a52c439087170b6e0e9c05540938182191c14d94a505d2527c16491c91eba33346d48093023a26ac77f409b81222d6402d8b9b184e2ab404d8b09294a0ba402580df0022141c184813123923d7c07590d31dfe04646d4409b96b20a5c18e8091184e0044931804a81230244613809b1612357c2df89a316b20c24932821f1829026e330805b17365294174949f01362c2c16e81770c1e49dca89409b80b62e6c164949f05d2529414d866111e2143c36681a12456117c33c905f019d024602d8b9b0626030202bc2b700ae02aa02dc05b00220cc4025818916b2316c04d809109c5026e02d80110a0e0cc45ac8c5b019a3aac27140958e4e461202dcb59012a309c07c805b14662a94399827b19ee146c04d8453182a3dd43c0409b80b61ccc38f8aa5065e04b4a228c3c812b2d6407c8aa5254a04b402d87330e3e0c4ca0580091611016e5198bb101f22a92011ceb7012a028404a805b017a008a02dc9ed013600145c485470b36016c53185c90139016e4f681d1000a2e242cd857d056e016c2e7814d1a32417a02dc00517122dc42e3809b0c4602549c189ed15861ee43db87970ebe2e3402d863d027e1d1405184a702922574176802480b7008c02d884281470dc41b6802521de007a050d3831585027657089ec8137026c2868b7081370254446809d0136007a04ec5cf0a0205ba04dc501012a00145c483b9270622a43e089ed085a0c9c5618023162e34f4371907b0e2a026c5314095971e02544ae409b8f1206dc93580230f12026c2d280bd171d025604e86290129027604e808d8012023204ec9bb00fe2dc406480a50f7e1e248f18043036a18840448a630c562e2404dd21d1719025632580250f564f6c8768d4700221efc04a8005171102563bb80f914c5024e034845118c9023606080c880fb188c88f404d814a1f2439d93030cc500fe1b3836d06f2007a01ec00900f900de1b7801e802300f40088147006d00f600893ab006d00460088037007e00f457389bb084100fe00880051866170461b403d802200f45ca8a2d000a30cc01b803f011a09cc0498a9f04ea09f4026928d17e5013651681b70096239c026859b0bea17cc05586710bce179461b85b9094e132c84f8c0e809b01cc51681b711c60ee404a8c0f06e2039c41c8407028a1e3c30186d91c2a05542128185009a111204ac073145a06dc47188e70772439c1bc818306ce304c61b8839080e22c40ca878f084a0f6436c844502aa1d5407280e10031024e008803d06a6) (ReplayFast.packedGroup 6 0x529401c8007018200ac04e80a7002e131407884a7017a037ca5280b70096008429f80a50a3a3dec0a09376800f0304015809d014e037ca5280b7002e02f40268311000e012c26280f101ea129c29f80a50a3a0212003d4a500560cf48a382af000e0704a748f82802f02f4060802b013a012c05380df002e032404b80f101aa0cf410640d5862200ac29e80a515aa024204bd4a9012d032600b80bd01be52940bd8109053e025e157833d0a81005e060802b013a029c06f94a5016e012c02680c9031e03541a080170072220c04b82b3074e02ac93381d103e2048c6e940178192037c04e80c10056029c0c780d5068202f4a5280b7009603c400b80f500723c8c28e80a50a750356a5280b7009601341578007053e0e9c01c810b202607cc78c40c98a8202f605e8535018200ac04e80c9069209cc053851701ca0134002835300b6387c58e80ae819302f4299853501be05fc06a8ea6817b146c053809d018200ac06f94a5016e012c01080410ce616fc064831101220c2407380f1017a04c48e38efd0e4e34a2073c091052e03d43474085810a1a3a06ad4a511e90326060802b013a029c06a80c90612024206ac0c1005602741a4853701be529402580a70072220c060802b013a029c06f94a5016e024414b80391d7d032602080c10056027405380df294a02dc025804d007203240c7853706820abc00390130c22186c1d38ccb022d032605380df018200ac04e94a5008219cc2df851b0096008405b80910072032414b868f0226339a064c0392701029e060802b008901e68f380f68083010430b866d01be0abc8da8079067a0d0408d92cf081101e693f91b08083037c1a994a5236a010462283e700f2443c1a4409d81aa037c6d9804b013a030426592111076115c72b820c813b037c06090e702ae0d042f9405d814e027202cd01f1bf2032481084bf278a2ae46fc805900ba3de407388db08fa012c08f8ee680bb408c80e853901ce236c238847d0096027477384df022a3d8402e8f1e81cf134c11d865881a30ee421e40cd877203ca00fc3cb003d015602a801e8197169c00f40c98792007a063c4d507e5004627e8010818b14a400840bd8a4e0042053c51100210296287801081371984008408f8136030201dc59b007501962a98064805f0c1c017406f8a121cba029c00901fd0116073804a80430294047850d01ae049c02280530cd2008402580e124ca01ba010c4530cc200246de8020814b01144dd850700220fb4047845307d60eba047c045014a135c04740a5814a014c02284bf024e0e9c34d40a5808a0bec22884bf07161f641bf83fd024d014e002850d014a01bc02d8045024e02ac043805301c22eac00440a5808a02ac2808631000a016c04785cf0156029428d92f31376007c2cc867b0fc21e2c00140a588a626ec00f85990a7e34fc92783d519e6000c72285db0c75023e283801080df14340514045820a46bc08c4039816e0c74048402999ae0c4c85140038072004402280cd014a0c5401480030a0e42cc04780bc807303e4014c0a70052129c037800313760114066800900720314119935680df01bc0534029814e00a4037c0d10a1a0114066830b000a016c0be87070d9200e2014c06f000601144dd8969030600a405e846f019501be02280cd0006132c25f804b017a0624014c00500b6188c0888045019a029c18580030052004405280c7019100a60148769091d000e0378003026d032600480c480df01bc00180a680df032402280cd0f021ccc022806f019904e613d91b70095000e00180c381f20042001c003018604de0028110818701140668003014e0c2c06485030c4a1dbc399806f80722ec405240038006029202bc1890095000e10e80c90262015c03780030e3a0f92001c0c9043a015c03785170a0601140668315216602f400493b9008a033418a81830006138a02bc131008a033418a83050a06189406184d90f021f3c290851f0e66466438082fd033a41c435f9410800f001c02b405b800e016a036c00700d902060038080808f001c023406f800e01ba006c0070019019600380648097001c025407b800e01ea09ac0071279000e00380028157001c0554133800e17aa096c0070f6104ae00388568253001c15d4127800e2b9a090c00713850476003845a8233001c2104111800e3dd2087c00708f10436003874e820b001c7ea4103800e3dda07fc00727d103f6003940081f7001c46440f3800e12f2078c007181103be0038afe81d7001c5a540e9800e2c7a072c00717c503860038ae881b7001c54340d7800e2fb2068c00717fd033e0038b7a819b001c5d040c9800e3062062c007161d030e00388f6817b001c61640b9800e2b3205bc00715e902ce0038828815f001c54840ad800e29aa053c007155502960038b5c8147001c59c409f800e296a04cc007157502460038b42811b001c5234089800e2792043c0071429020e0038a9880ff001c5124071800e26fa033c00713ed018e00389d0809b001c50f404586a600140038a3901822d74555833100b606dc02280ab24d61e1c3c890cf0e0e16dc587949f0592529417481a306a2106c0778afd000226ec5ff807307823a0435b8d7a808b001c47d8045293e0b24a5282e9053619141a8841b06ea03bc3599492808b001c5ae8b0f052e012c0608aab060e))) (q (ReplayFast.packedGroup 6 0x2c22a8c72801700240008515001e45e4025803d245e3a4478c800b0269004e00080070022004c00d80070002011c0744013800e02b402d8011019e171c0008021021e019c01f8012803b0004007831501d5006e00483270176399a00cc0190206001c087802100b6188c000800f0f721d3400d8023019e18cc95980732316146c01f800d07aa040200dc02100b6015c03e40198206001c02d8623015a010406d4017800e014a008c0011376016c0038011019604cc00089bb00b6032c00b8001001e01fa00bc007024218cc003928d1e6a09cc2ec8f7f00cd0056000800f15aa01fa008c007000226ec007800901fe0c9c01e9014801b00cc02e40078002003c06089bb00ca016c003949f05d206d41a98143020602ac2a38031020e043401082b4800f0d4c0608001000e019402d80ab001a0d9c00180110a8e176c0128207005e370c2cd8062802301c401d808c801b00041bc80c0801703d401c400780020d4c06084cb0a2a01944dd800f1666439c41d818f19da00441d28cde8003005400b83530002030426280050fd20a7c14d800b0a8252a40c7810880030054002805b002e0d4c00e8001009600843f48617052a0f94003837100060adc9d88549008612b489a400781ae036c01480a28003005400e800500b6005c0038353000203bc02580210fd23d0414a875b0056006a000c01500021acc1f24001802e0d4c002949f1e920b2492894a52186000c00a922b0002013c0ca841b011e00c418880a1003a016c1cd800d010603ac06b820706e23f9a006c003000a016c00b8007089601bc225800500b6000c2a48e1f002e030400a835307364d5406d800d01463f9c7f486331fd60dcc1b4842501a21d5400c8299012a182200ec017018200141a980fb01e2007405b949f0592009c928841b011e04747f58d1f07ca03941cd93551fce0fe47f4401d802e0d4c0578003012208b40254015802e03041a982e900960054057804d016e00740788091005308b4001401d800a016c05b801706a602bc1d38091015649ac04585b6802b00a400b804b06a6001c001801d008a005401b86710092035c06d822d01450126002805b0a120dc402180f5095a3d0407187650a361b1c966853e808701fc04180eb036e01e201bc00500b6005c00380430ce617b405285d900920dc401b404980b6152406987610f4616d41ed8037806e035a00ac66d01360ca42fa8015156d011600b83e50a2e4a341a085510a7d007600b8003000a016c00382e906a602340948aeb1bb6038400e83e4806f12b41c78df48053005c1a980c105d21314002800b0161009604c809f0c72022200ec6ed283e1b7200dc625089618cc34540178086005c00d805b1c3e0074048802102421f543b1802506ce00dc1b880a3008a030c7f884a719ae145c9849075086600a466f402580861f543b18091008a034c061401d802e006c70f801d0092048402180210ede1ccc02880610049014656581310faa1d8c36c80090036016c10e844d008a177c06980d902a634040c180a906e601d425386a70e8603340c48969019d012600b801b003a048470f804300421dbc3998a5700c202e200ec0c3002d006e4e9801b00a2002200dc5d100b1005e00d80051c3e005c0878043000a016c01093150e66007409c8132803b008402b8c408037005c04f80051c3e010c01080570091005e00e80ad002e043c0748003040e00842ce83e2802f010c00d8021021e001402d8e1f00be005c06780ad06e2004e0db8012802f010c0878021000a387c3b787330036016c00b809f00c3336c02540178cd61c1c3b787331762005c431405f81ca02bc0358024803b001402d401b809a1894021806700e20c2c04385090ede1f84059812d011204cc02494ed0316061c13b800500b60dc423181a9084a007400d877f0eb204bc004812b00c6122c7298a570a4901660de81c301ba0752021c005006b016c2e0800280571524001400f897e003a009c0770005003e00988a3000a016c01580cb00b2021c00780630c6a000c01a807100da188c06080672a1a0c643f080430cfd01665a0802a806b00140158b4100bd00ae00988a3001e0bec06082f100b1004e03283a7114601a408688a3015601a4007801300f613ec02d8003007601c401a80888027228c010805b0156151c4dd806902061eec17d400f801e004c2a9800880270204007c647001e114400980ed00c20214a4f805b001e1144323801301da01840878451001e191c009800901da01844dd810300060e9c055862300421f3c3ce87b70f0a00ac9388367226201c48548088810b507c632406184ae319462640138c8e003c228829b00124e5c4f9866f002500ae05586230a0219c4090802b0b8e021403081330c624bcc8c3402b814a00ac28a851701ca033c18a80450096062427140858b8e188c28a802501fa0106163804a805702ac28b80890b36048405187130a2a0242008c0330126004445f80c52685005621a80c680170304015804b002a0eac060839f074e127425084a3086e00ac09285f50be62ea45cb83d30cda17640e78e210ea6002c23980708073023403980e0802f027c03980a2800f027406f8041018200ac01080a70096529405b8017098a03c407a8007010a14e46c086730b7e024401c830918fe32c4a7c4085818200ac04e80a701be) (q (ReplayFast.packedGroup 3 0x1600084c91269000e000907d000e002400182f9005a0154002892f019637e2003c007001302fc000400780060c9c6f780072022007c80a4007a0fa0002001d3830003001401a80130012016c31180070002008409080031882060c873400380b6188c0098007024200d401087cf217e003400e800b0a3a38ec001400d801a00440618102801b030c000803300260024008805b0c46001c010810f0cd61cec36d921121ce037c00c8183062a027c64a812d02a9002e0098011062a028a004c001000e003c0048017064e002c025803d0e5a00346f78055002a0222005c011000214540038009064e02ec3a5800f002e) (ReplayFast.packedGroup 1 0x400480010016001405840018002001c00140018002000a003c0070079000605a800080171d14000400989a20002003c63f0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37016 : (runProg 6 (evenMask 217) (s37016,get4 s37016 0) p37016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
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
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h68 h76 h84 h90 h93 h94 h99 h104 h112 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37016 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4027 u76 76),(R (R Z7695 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R Z996 u28 28),(R Z5132 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1937,Z5753,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R (R Z6858 u68 68) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4415 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1203,Z5262,Z1203,Z1203⟩,⟨(R Z2183 u122 122),Z6057,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3317,(R Z6972 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z519,(R (R (R Z4754 u76 76) u84 84) u93 93),Z519,Z519⟩,⟨(R Z1472 u61 61),Z5482,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2348,Z6380,Z2348,Z2348⟩,⟨Z3527,Z7179,Z3527,Z3527⟩⟩,⟨⟨Z754,(R Z4857 u76 76),Z754,Z754⟩,⟨Z1749,Z5611,Z1749,Z1749⟩,⟨(R Z2634 u35 35),(R (R Z6726 u68 68) u104 104),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3756,(R Z7486 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4159 u84 84),(R (R Z7764 u28 28) u116 116),(R u65 Z29 65)⟩,⟨Z1078,(R Z5160 u84 84),Z1078,Z1078⟩,⟨(R Z1976 u104 104),Z5794,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6890,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4472,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5298,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u99 Z2232 99),Z6156,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3359,(R (R Z7029 u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z559,(R Z4774 u76 76),Z559,Z559⟩,⟨Z1574,(R Z5521 u93 93),Z1574,Z1574⟩,⟨(R u63 Z2417 63),Z6460,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3593,Z7261,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4890 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1794 99),(R Z5648 u117 117),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2676,(R (R Z6762 u68 68) u116 116),Z2676,Z2676⟩,⟨Z3805,(R Z7522 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4219,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),Z5211,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2053 u56 56),Z5878,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),Z6909,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4572,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1363 u28 28),Z5433,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2270,Z6236,Z2270,Z2270⟩,⟨Z3430,Z7064,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z653 14),(R Z4811 u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1649,(R (R Z5547 u93 93) u117 117),Z1649,Z1649⟩,⟨(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z6560 u28 28),(R (R u112 (R Z2505 u104 104) 112) u128 128),(R (R u112 (R Z2505 u104 104) 112) u128 128)⟩,⟨Z3656,Z7309,Z3656,Z3656⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5088 u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1832,Z5675,Z1832,Z1832⟩,⟨(R u62 Z2777 62),(R Z6795 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3860,(R Z7589 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4351,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1161 71),Z5237,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R Z5988 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z441 14),(R Z4636 u117 117),(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1390,Z5455,Z1390,Z1390⟩,⟨Z2313,Z6304,Z2313,Z2313⟩,⟨Z3472,(R Z7108 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z716 7),(R Z4832 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5588,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2572,(R (R Z6684 u104 104) u116 116),Z2572,Z2572⟩,⟨Z3712,(R (R Z7360 u28 28) u116 116),Z3712,Z3712⟩⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R Z5110 u84 84) u93 93),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1893,(R Z5713 u117 117),Z1893,Z1893⟩,⟨(R u63 Z2842 63),(R Z6825 u68 68),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3882,Z7639,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4043 u76 76),(R Z7710 u116 116),(R u1 Z10 1)⟩,⟨Z1044,(R Z5138 u84 84),Z1044,Z1044⟩,⟨Z1955,Z5759,Z1955,Z1955⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6872 u68 68) u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4431,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1212 120),Z5268,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2188 u122 122),Z6065,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3322,(R Z6980 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4758 u76 76) u84 84),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5497,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u62 Z2365 62),Z6404,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3545,Z7202,Z3545,Z3545⟩⟩,⟨⟨(R u14 Z770 14),(R Z4863 u76 76),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1754,Z5619,Z1754,Z1754⟩,⟨Z2652,(R Z6732 u68 68),Z2652,Z2652⟩,⟨Z3776,Z7498,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4181 u84 84),(R Z7808 u104 104),(R u65 Z33 65)⟩,⟨Z1088,(R Z5167 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z5807 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6895,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4500 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u90 Z1322 90),Z5305,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2244,Z6184,Z2244,Z2244⟩,⟨Z3380,(R Z7043 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R Z571 u28 28),(R Z4779 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5526 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u112 Z2429 112),Z6484,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3609,(R Z7278 u104 104),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4899 u76 76) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1803 99),Z5657,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2686,(R (R Z6769 u28 28) u68 68),Z2686,Z2686⟩,⟨Z3823,Z7540,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4232,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5222 u93 93),Z1129,Z1129⟩,⟨Z2083,Z5918,Z2083,Z2083⟩,⟨(R Z3069 u127 127),Z6918,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z402 1),Z4584,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨Z2276,Z6248,Z2276,Z2276⟩,⟨Z3441,Z7071,Z3441,Z3441⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4816 u76 76) u93 93),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5555 u93 93) u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2512 57),Z6588,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,Z7320,Z3672,Z3672⟩⟩,⟨⟨(R Z913 u84 84),(R Z5092 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,(R Z5683 u117 117),Z1836,Z1836⟩,⟨(R u62 Z2790 62),(R (R Z6804 u68 68) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3864,(R Z7594 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4371 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5243 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2159,(R Z6008 u68 68),Z2159,Z2159⟩,⟨(R u62 Z3193 62),Z6942,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u14 Z458 14),Z4675,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u90 Z1421 90),Z5462,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2320 u61 61),Z6316,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3501,Z7141,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4839 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,Z5593,Z1720,Z1720⟩,⟨Z2585,Z6708,Z2585,Z2585⟩,⟨Z3718,(R Z7395 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R Z969 u67 67),(R Z5116 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1898,Z5720,Z1898,Z1898⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6830 u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3914,(R Z7646 u28 28),Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4132 u84 84),(R (R Z7736 u28 28) u104 104),(R u1 Z16 1)⟩,⟨Z1050,(R Z5143 u84 84),Z1050,Z1050⟩,⟨Z1960,Z5774,Z1960,Z1960⟩,⟨(R u121 Z2957 121),(R (R Z6881 u68 68) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4447,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1228 120),Z5275,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2212,Z6092,Z2212,Z2212⟩,⟨Z3337,(R Z6992 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4763 u76 76) u84 84),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1553,(R Z5509 u93 93),Z1553,Z1553⟩,⟨(R u126 Z2380 126),Z6428,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u112 Z804 112),(R Z4870 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1758,Z5626,Z1758,Z1758⟩,⟨(R u99 Z2658 99),(R Z6744 u68 68),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3783,Z7503,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,(R Z7813 u116 116),(R u1 Z37 1)⟩,⟨Z1101,(R (R Z5179 u84 84) u117 117),Z1101,Z1101⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5824 u117 117),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6899 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4532,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5420 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2251,Z6197,Z2251,Z2251⟩,⟨Z3386,(R Z7051 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z609 14),(R Z4800 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1606,(R Z5532 u93 93),Z1606,Z1606⟩,⟨(R Z2453 u127 127),Z6512,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3614,Z7295,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R Z5061 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5663,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2735,(R Z6780 u68 68),Z2735,Z2735⟩,⟨Z3833,(R Z7566 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z158,Z4247,Z158,Z158⟩,⟨(R u7 Z1139 7),(R Z5226 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z5960 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6922 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4607 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1374,Z5444,Z1374,Z1374⟩,⟨(R u112 Z2285 112),Z6272,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3447,Z7076,Z3447,Z3447⟩⟩,⟨⟨(R u14 Z676 14),(R (R Z4821 u76 76) u93 93),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u1 Z1677 1),(R (R Z5562 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2542 121),Z6608,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R Z7333 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z926,(R Z5100 u84 84),Z926,Z926⟩,⟨(R u99 Z1846 99),Z5696,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6808 u28 28) u68 68),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3874,(R Z7603 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z247,(R Z4388 u93 93),Z247,Z247⟩,⟨(R u71 Z1175 71),Z5249,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R (R Z6024 u68 68) u116 116),Z2164,Z2164⟩,⟨(R u126 Z3207 126),Z6953,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨(R (R Z1445 u76 76) u84 84),Z5468,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2332,Z6340,Z2332,Z2332⟩,⟨Z3512,(R Z7158 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z739 71),(R Z4844 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1729,Z5599,Z1729,Z1729⟩,⟨Z2605,(R Z6716 u68 68),Z2605,Z2605⟩,⟨Z3733,(R Z7418 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z976,(R Z5121 u84 84),Z976,Z976⟩,⟨(R Z1920 u117 117),(R Z5728 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z6840 u28 28) u68 68),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R Z3983 u76 76),Z7654,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4148 u84 84),(R (R Z7743 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5151 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1972 u104 104),(R Z5784 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2961 121),Z6886,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4463,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1254 57),Z5283,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u99 Z2223 99),Z6112,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3352,(R (R Z6999 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R Z4770 u76 76) u93 93),Z551,Z551⟩,⟨(R u63 Z1560 63),(R Z5513 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2391 126),(R Z6444 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3577,(R Z7248 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z817 1),(R Z4877 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R Z5639 u117 117),Z1762,Z1762⟩,⟨Z2669,(R (R Z6754 u28 28) u68 68),Z2669,Z2669⟩,⟨Z3799,Z7513,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4208,(R (R Z7846 u104 104) u116 116),(R u1 Z41 1)⟩,⟨Z1108,(R (R Z5188 u84 84) u117 117),Z1108,Z1108⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5853 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3033 57),Z6904,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4548,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,(R (R Z5427 u93 93) u117 117),Z1352,Z1352⟩,⟨Z2258,Z6220,Z2258,Z2258⟩,⟨Z3424,Z7056,Z3424,Z3424⟩⟩,⟨⟨(R Z647 u78 78),(R Z4804 u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5540 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u112 Z2493 112),Z6532,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3618,Z7301,Z3618,Z3618⟩⟩,⟨⟨(R Z885 u26 26),(R Z5067 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1818,(R Z5668 u117 117),Z1818,Z1818⟩,⟨(R Z2743 u61 61),(R Z6790 u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3841,(R Z7576 u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z163,Z4332,Z163,Z163⟩,⟨(R u7 Z1146 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),(R Z5972 u68 68),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6928,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4627,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,Z5449,Z1379,Z1379⟩,⟨Z2299,(R Z6288 u116 116),Z2299,Z2299⟩,⟨Z3456,Z7084,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z707 7),(R Z4827 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R Z5575 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6668 u116 116),Z2560,Z2560⟩,⟨Z3696,(R Z7356 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z942,(R (R Z5105 u84 84) u93 93),Z942,Z942⟩,⟨Z1877,Z5708,Z1877,Z1877⟩,⟨Z2825,(R (R Z6816 u68 68) u116 116),Z2825,Z2825⟩,⟨Z3878,(R Z7628 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z294 u78 78),(R Z4400 u93 93),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1187,Z5256,Z1187,Z1187⟩,⟨Z2173,Z6040,Z2173,Z2173⟩,⟨(R u63 Z3231 63),(R Z6961 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z514,(R Z4715 u117 117),Z514,Z514⟩,⟨Z1464,Z5475,Z1464,Z1464⟩,⟨Z2344,Z6356,Z2344,Z2344⟩,⟨Z3521,Z7173,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),(R Z4850 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1741,(R Z5604 u117 117),Z1741,Z1741⟩,⟨(R Z2611 u122 122),(R Z6720 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3739,(R (R Z7451 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨Z983,(R Z5127 u84 84),Z983,Z983⟩,⟨Z1925,Z5741,Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3999 u76 76),(R Z7665 u116 116),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4028 u76 76),Z7701,(R u1 Z5 1)⟩,⟨Z1023,(R Z5133 u84 84),Z1023,Z1023⟩,⟨Z1939,Z5755,Z1939,Z1939⟩,⟨(R u57 Z2945 57),(R Z6859 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4416 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1205 u56 56),Z5263,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2185 u122 122),Z6060,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3318,Z6976,Z3318,Z3318⟩⟩,⟨⟨Z531,(R (R Z4755 u76 76) u84 84),Z531,Z531⟩,⟨(R Z1473 u61 61),(R Z5484 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2354 62),Z6392,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3528,(R Z7192 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z758,(R Z4859 u76 76),Z758,Z758⟩,⟨Z1750,Z5612,Z1750,Z1750⟩,⟨Z2635,(R Z6728 u68 68),Z2635,Z2635⟩,⟨Z3757,Z7489,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4160 u84 84),(R (R Z7766 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z1079,(R (R Z5161 u84 84) u117 117),Z1079,Z1079⟩,⟨Z1977,Z5802,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4476,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u121 Z1277 121),(R Z5299 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2233 99),Z6172,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3372,(R Z7034 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z561,(R Z4775 u76 76),Z561,Z561⟩,⟨Z1585,(R Z5522 u93 93),Z1585,Z1585⟩,⟨(R u63 Z2418 63),Z6472,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3594,Z7262,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z843 65),(R Z4892 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1796 99),Z5653,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨Z2680,(R Z6764 u68 68),Z2680,Z2680⟩,⟨Z3806,(R Z7528 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4220,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),Z5216,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5886,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u121 Z3058 121),Z6911,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z387,(R Z4575 u117 117),Z387,Z387⟩,⟨(R Z1364 u28 28),Z5434,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2271,Z6240,Z2271,Z2271⟩,⟨Z3434,Z7068,Z3434,Z3434⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4813 u76 76) u93 93),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R Z1653 u94 94),(R Z5549 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R u112 (R Z2506 u104 104) 112) u128 128),Z6572,(R (R u112 (R Z2506 u104 104) 112) u128 128),(R (R u112 (R Z2506 u104 104) 112) u128 128)⟩,⟨Z3661,(R Z7310 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u90 Z908 90),(R Z5089 u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1833,(R Z5676 u117 117),Z1833,Z1833⟩,⟨(R u62 Z2780 62),(R (R Z6796 u28 28) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3861,(R Z7591 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1163 71),Z5238,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,(R (R Z5992 u28 28) u68 68),Z2131,Z2131⟩,⟨(R u62 Z3190 62),Z6937,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u14 Z447 14),Z4641,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1391,Z5456,Z1391,Z1391⟩,⟨(R Z2316 u61 61),Z6308,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3489,(R Z7116 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4834 u76 76) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5589,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2576,(R Z6688 u104 104),Z2576,Z2576⟩,⟨Z3713,(R Z7386 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1894,Z5715,Z1894,Z1894⟩,⟨(R Z2848 u56 56),(R (R Z6827 u68 68) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3883,(R Z7641 u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4044 u76 76),(R Z7728 u116 116),(R u1 Z12 1)⟩,⟨Z1046,(R Z5139 u84 84),Z1046,Z1046⟩,⟨Z1956,Z5762,Z1956,Z1956⟩,⟨(R u121 Z2954 121),(R (R Z6874 u68 68) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4435,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1217 120),Z5269,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2189,Z6068,Z2189,Z2189⟩,⟨Z3323,Z6983,Z3323,Z3323⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4759 u76 76) u84 84),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨(R u62 Z1515 62),(R Z5499 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6408,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3546,Z7203,Z3546,Z3546⟩⟩,⟨⟨(R u14 Z772 14),(R (R Z4864 u76 76) u117 117),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1755,Z5620,Z1755,Z1755⟩,⟨(R u99 Z2655 99),(R Z6733 u68 68),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3778,(R Z7499 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4183 u84 84),(R Z7809 u104 104),(R (R u65 Z34 65) u67 67)⟩,⟨Z1097,(R (R Z5168 u84 84) u117 117),Z1097,Z1097⟩,⟨(R u7 Z1992 7),Z5809,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6896 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4516,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u90 Z1328 90),(R Z5308 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2245,Z6188,Z2245,Z2245⟩,⟨Z3382,Z7044,Z3382,Z3382⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4780 u76 76) u117 117),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5527 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u112 Z2431 112),(R Z6488 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3610,(R (R Z7285 u104 104) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z851 65),(R Z5058 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1805 99),Z5658,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R Z2689 u56 56),(R Z6770 u68 68),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3824,Z7542,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4235,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5223 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2086 57),Z5930,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z415 65),Z4592,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1370,(R Z5439 u117 117),Z1370,Z1370⟩,⟨(R u112 Z2279 112),Z6252,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3443,(R Z7072 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4817 u76 76) u93 93),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5557 u93 93),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2518 57),Z6592,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3674,(R Z7322 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z917,(R Z5094 u84 84),Z917,Z917⟩,⟨Z1837,Z5685,Z1837,Z1837⟩,⟨(R u62 Z2792 62),(R Z6805 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3866,(R (R Z7595 u28 28) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4372 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1171 71),Z5245,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2160,(R (R Z6012 u68 68) u104 104),Z2160,Z2160⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6944 u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4679 u117 117),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u90 Z1424 90),Z5464,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2321 u61 61),Z6328,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3503,(R Z7143 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z725 7),(R Z4840 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1723,(R Z5594 u117 117),Z1723,Z1723⟩,⟨Z2586,(R Z6713 u68 68),Z2586,Z2586⟩,⟨Z3719,Z7398,Z3719,Z3719⟩⟩,⟨⟨Z971,(R Z5117 u84 84),Z971,Z971⟩,⟨Z1899,(R Z5721 u117 117),Z1899,Z1899⟩,⟨(R u120 Z2908 120),(R (R Z6837 u68 68) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R (R Z3977 u76 76) u84 84),(R (R Z7647 u28 28) u104 104),(R (R Z3977 u76 76) u84 84),(R (R Z3977 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4136 u84 84) u93 93),(R Z7737 u28 28),(R u1 Z17 1)⟩,⟨(R Z1070 u93 93),(R (R Z5144 u84 84) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,(R Z5775 u117 117),Z1968,Z1968⟩,⟨(R u121 Z2958 121),(R (R Z6883 u68 68) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4448,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1229 u84 84),Z5279,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u99 Z2217 99),(R Z6096 u116 116),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3339,(R (R Z6996 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z547,(R (R (R Z4764 u76 76) u84 84) u117 117),Z547,Z547⟩,⟨Z1554,(R Z5510 u93 93),Z1554,Z1554⟩,⟨(R u126 Z2382 126),(R Z6432 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3572,(R Z7225 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4871 u76 76),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1759,(R Z5628 u117 117),Z1759,Z1759⟩,⟨(R u99 Z2659 99),(R Z6745 u68 68),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3784,Z7508,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4200 u93 93),(R Z7815 u116 116),(R u1 Z38 1)⟩,⟨Z1102,(R Z5181 u84 84),Z1102,Z1102⟩,⟨(R u71 Z2018 71),Z5826,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6900,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4535,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5422 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2252,Z6200,Z2252,Z2252⟩,⟨Z3388,Z7053,Z3388,Z3388⟩⟩,⟨⟨Z625,(R Z4801 u76 76),Z625,Z625⟩,⟨Z1614,(R Z5534 u93 93),Z1614,Z1614⟩,⟨(R u112 Z2481 112),(R Z6516 u104 104),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3615,Z7296,Z3615,Z3615⟩⟩,⟨⟨Z859,(R Z5062 u84 84),Z859,Z859⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5664,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2738,(R Z6781 u68 68),Z2738,Z2738⟩,⟨Z3835,Z7567,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z159,Z4248,Z159,Z159⟩,⟨(R u7 Z1141 7),(R Z5227 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R Z5964 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6923,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4608 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,Z5445,Z1375,Z1375⟩,⟨(R Z2292 u76 76),(R Z6276 u104 104),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3451,Z7078,Z3451,Z3451⟩⟩,⟨⟨(R u14 Z677 14),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u1 Z1678 1),(R Z5564 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2547 121),(R Z6656 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,Z7334,Z3690,Z3690⟩⟩,⟨⟨Z938,(R (R Z5102 u84 84) u93 93),Z938,Z938⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5698 u117 117),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u126 Z2815 126),(R Z6809 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3875,(R Z7607 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4391 u93 93),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1182,Z5252,Z1182,Z1182⟩,⟨Z2166,(R Z6028 u68 68),Z2166,Z2166⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6955,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z499,(R Z4695 u117 117),Z499,Z499⟩,⟨Z1450,(R Z5469 u117 117),Z1450,Z1450⟩,⟨Z2334,(R Z6344 u116 116),Z2334,Z2334⟩,⟨Z3515,(R Z7161 u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4845 u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1732,Z5600,Z1732,Z1732⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6717 u68 68),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3735,Z7420,Z3735,Z3735⟩⟩,⟨⟨Z977,(R Z5122 u84 84),Z977,Z977⟩,⟨(R Z1921 u117 117),Z5730,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z3984 u76 76),(R Z7655 u104 104),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4151 u84 84),(R (R Z7746 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5152 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1973 u104 104),Z5790,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2962 121),Z6887,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4464,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5286,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u99 Z2224 99),Z6120,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3353,(R Z7007 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z553,(R Z4771 u76 76),Z553,Z553⟩,⟨Z1564,(R Z5515 u93 93),Z1564,Z1564⟩,⟨Z2401,Z6448,Z2401,Z2401⟩,⟨Z3579,(R Z7253 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4879 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z5641,Z1763,Z1763⟩,⟨Z2670,(R Z6755 u68 68),Z2670,Z2670⟩,⟨Z3800,Z7518,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4212,(R (R Z7848 u104 104) u116 116),(R u1 Z42 1)⟩,⟨Z1114,(R Z5208 u93 93),Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z5855,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),Z6905,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4567,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R Z5429 u93 93),Z1358,Z1358⟩,⟨Z2262,Z6224,Z2262,Z2262⟩,⟨Z3425,Z7059,Z3425,Z3425⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4805 u76 76),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1637,(R Z5542 u93 93),Z1637,Z1637⟩,⟨(R (R u112 (R Z2501 u104 104) 112) u128 128),(R Z6533 u28 28),(R (R u112 (R Z2501 u104 104) 112) u128 128),(R (R u112 (R Z2501 u104 104) 112) u128 128)⟩,⟨Z3619,Z7303,Z3619,Z3619⟩⟩,⟨⟨(R u90 Z895 90),(R Z5068 u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1829,Z5670,Z1829,Z1829⟩,⟨(R Z2744 u61 61),(R (R Z6791 u68 68) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3854,(R Z7578 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z164,Z4336,Z164,Z164⟩,⟨(R u7 Z1148 7),(R Z5233 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z5976 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6932,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4628,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z5450 u117 117),Z1384,Z1384⟩,⟨Z2304,Z6292,Z2304,Z2304⟩,⟨Z3458,(R Z7097 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z710 7),(R Z4828 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R Z5579 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2561,Z6672,Z2561,Z2561⟩,⟨Z3707,(R (R Z7357 u28 28) u104 104),Z3707,Z3707⟩⟩,⟨⟨Z943,(R (R Z5106 u84 84) u93 93),Z943,Z943⟩,⟨Z1879,Z5709,Z1879,Z1879⟩,⟨(R u63 Z2836 63),(R Z6817 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3879,(R Z7630 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z4403 u93 93),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,Z5258,Z1193,Z1193⟩,⟨Z2175,Z6044,Z2175,Z2175⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6968,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z515,(R Z4716 u117 117),Z515,Z515⟩,⟨(R Z1469 u61 61),Z5476,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2345,Z6360,Z2345,Z2345⟩,⟨Z3522,Z7174,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),(R Z4851 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1743,Z5606,Z1743,Z1743⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z6721 u28 28) u68 68),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3741,Z7458,Z3741,Z3741⟩⟩,⟨⟨Z986,(R Z5128 u84 84),Z986,Z986⟩,⟨Z1928,(R Z5743 u117 117),Z1928,Z1928⟩,⟨(R u57 Z2937 57),(R Z6852 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨(R Z4008 u76 76),(R Z7676 u116 116),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4031 u76 76),(R Z7703 u116 116),(R u1 Z6 1)⟩,⟨Z1028,(R (R Z5134 u84 84) u117 117),Z1028,Z1028⟩,⟨Z1949,Z5756,Z1949,Z1949⟩,⟨(R u57 Z2946 57),(R (R Z6861 u68 68) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4427,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1206 u56 56),(R Z5264 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2186 u122 122),(R Z6061 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3319,(R Z6977 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z535,(R (R Z4756 u76 76) u84 84),Z535,Z535⟩,⟨(R u62 Z1504 62),Z5486,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u62 Z2356 62),(R Z6396 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3531,Z7198,Z3531,Z3531⟩⟩,⟨⟨(R u14 Z759 14),(R Z4860 u76 76),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1752,(R Z5613 u117 117),Z1752,Z1752⟩,⟨(R Z2637 u35 35),(R (R Z6729 u68 68) u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3763,Z7490,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4171 u84 84),(R Z7792 u116 116),(R u65 Z31 65)⟩,⟨Z1080,(R Z5163 u84 84),Z1080,Z1080⟩,⟨(R u7 Z1981 7),(R Z5803 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6892,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z334,Z4484,Z334,Z334⟩,⟨(R u90 Z1316 90),Z5301,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2238,Z6176,Z2238,Z2238⟩,⟨Z3373,Z7037,Z3373,Z3373⟩⟩,⟨⟨Z564,(R Z4776 u76 76),Z564,Z564⟩,⟨(R Z1600 u93 93),(R Z5523 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2423 u48 48),(R Z6476 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3595,Z7266,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4894 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1797 99),Z5654,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨Z2681,(R Z6765 u68 68),Z2681,Z2681⟩,⟨Z3808,(R (R Z7529 u28 28) u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4223,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),(R Z5218 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5890,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3059 121),(R Z6912 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4576 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z5435,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u112 Z2273 112),Z6244,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3437,Z7069,Z3437,Z3437⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4814 u76 76) u93 93),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5553 u93 93),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,Z6580,Z2507,Z2507⟩,⟨Z3663,Z7311,Z3663,Z3663⟩⟩,⟨⟨Z909,(R Z5090 u84 84),Z909,Z909⟩,⟨Z1834,Z5678,Z1834,Z1834⟩,⟨(R u62 Z2781 62),(R Z6797 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3862,(R (R Z7592 u28 28) u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4363,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1165 71),Z5239,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2147,(R Z5996 u68 68),Z2147,Z2147⟩,⟨(R u62 Z3191 62),Z6938,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z451 14),Z4643,(R u14 Z451 14),(R u14 Z451 14)⟩,⟨Z1392,Z5458,Z1392,Z1392⟩,⟨(R Z2318 u61 61),(R Z6312 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3498,(R Z7133 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z720 7),(R Z4836 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5590,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2581,Z6700,Z2581,Z2581⟩,⟨Z3715,(R (R Z7390 u104 104) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5113 u84 84) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1895,Z5717,Z1895,Z1895⟩,⟨(R u120 Z2857 120),(R Z6828 u68 68),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3885,(R Z7643 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4124 u84 84),(R Z7732 u116 116),(R u1 Z13 1)⟩,⟨Z1047,(R Z5140 u84 84),Z1047,Z1047⟩,⟨Z1957,(R Z5764 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R (R (R Z6876 u68 68) u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4436,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),Z5271,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2196,Z6080,Z2196,Z2196⟩,⟨Z3326,Z6988,Z3326,Z3326⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4760 u76 76) u84 84),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5501,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6412 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3547,Z7204,Z3547,Z3547⟩⟩,⟨⟨(R Z783 u48 48),(R Z4866 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1756,(R Z5621 u117 117),Z1756,Z1756⟩,⟨(R u99 Z2656 99),(R (R Z6738 u28 28) u68 68),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3780,Z7500,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4184 u84 84),(R (R Z7810 u104 104) u116 116),Z35⟩,⟨Z1098,(R Z5170 u84 84),Z1098,Z1098⟩,⟨(R u7 Z1993 7),(R Z5812 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),Z6897,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4524,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5418 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2246,Z6192,Z2246,Z2246⟩,⟨Z3384,Z7047,Z3384,Z3384⟩⟩,⟨⟨Z599,(R Z4782 u76 76),Z599,Z599⟩,⟨(R Z1604 u127 127),(R (R Z5528 u93 93) u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u112 Z2432 112),Z6492,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3611,Z7293,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5059 u84 84) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1808 99),(R Z5659 u117 117),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2691 u56 56),(R (R Z6774 u68 68) u104 104),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3825,(R Z7544 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4236,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5224 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z5942,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3079,Z6920,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z418 65),Z4603,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,Z5441,Z1372,Z1372⟩,⟨(R u112 Z2280 112),(R Z6256 u28 28),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3445,Z7073,Z3445,Z3445⟩⟩,⟨⟨(R u14 Z673 14),(R (R Z4818 u76 76) u93 93),(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1659,(R Z5560 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z6596 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3675,Z7326,Z3675,Z3675⟩⟩,⟨⟨Z919,(R Z5096 u84 84),Z919,Z919⟩,⟨Z1838,Z5693,Z1838,Z1838⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6806 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3868,(R Z7596 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z5247,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2161,(R Z6016 u68 68),Z2161,Z2161⟩,⟨(R u126 Z3197 126),Z6947,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4680 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1427,Z5465,Z1427,Z1427⟩,⟨Z2323,(R Z6332 u104 104),Z2323,Z2323⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z733 71),(R Z4841 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1724,Z5596,Z1724,Z1724⟩,⟨Z2593,(R Z6714 u68 68),Z2593,Z2593⟩,⟨Z3722,Z7399,Z3722,Z3722⟩⟩,⟨⟨Z973,(R Z5118 u84 84),Z973,Z973⟩,⟨Z1902,Z5723,Z1902,Z1902⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6838 u68 68),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨(R (R Z3979 u76 76) u84 84),(R Z7648 u28 28),(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4139 u84 84),(R (R Z7739 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R Z1072 u117 117),(R Z5146 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1969,Z5777,Z1969,Z1969⟩,⟨(R u121 Z2959 121),Z6884,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4455 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z5280,Z1235,Z1235⟩,⟨(R u99 Z2220 99),Z6104,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3341,(R Z6997 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z548,(R (R Z4766 u76 76) u84 84),Z548,Z548⟩,⟨(R u63 Z1557 63),(R Z5511 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6436,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3574,Z7227,Z3574,Z3574⟩⟩,⟨⟨Z811,(R (R Z4872 u76 76) u117 117),Z811,Z811⟩,⟨Z1760,Z5630,Z1760,Z1760⟩,⟨(R Z2661 u116 116),(R (R Z6746 u68 68) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3786,(R Z7510 u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4203,(R (R Z7835 u104 104) u116 116),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5183 u84 84) u117 117),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z5830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6901,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4539 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5423 u93 93),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2256,Z6212,Z2256,Z2256⟩,⟨Z3390,Z7054,Z3390,Z3390⟩⟩,⟨⟨Z638,(R Z4802 u76 76),Z638,Z638⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5536 u93 93),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u112 Z2484 112),Z6520,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3616,Z7298,Z3616,Z3616⟩⟩,⟨⟨Z864,(R Z5063 u84 84),Z864,Z864⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5666,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R Z2740 u61 61),(R (R Z6783 u28 28) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3837,(R Z7568 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z161,(R Z4316 u93 93),Z161,Z161⟩,⟨(R u7 Z1143 7),(R Z5229 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R Z5968 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6924,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4615,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5446,Z1376,Z1376⟩,⟨Z2295,Z6280,Z2295,Z2295⟩,⟨Z3452,(R Z7080 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4824 u76 76) u93 93),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5572 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u121 Z2548 121),Z6660,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7343 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z940,(R (R Z5103 u84 84) u93 93),Z940,Z940⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u126 Z2816 126),(R (R Z6813 u68 68) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3876,(R Z7610 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z270,(R Z4392 u93 93),Z270,Z270⟩,⟨Z1183,Z5253,Z1183,Z1183⟩,⟨Z2167,Z6032,Z2167,Z2167⟩,⟨(R u63 Z3228 63),(R Z6957 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z503,Z4703,Z503,Z503⟩,⟨Z1455,Z5471,Z1455,Z1455⟩,⟨Z2336,Z6348,Z2336,Z2336⟩,⟨Z3517,(R (R Z7165 u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z742 71),(R Z4847 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,Z5602,Z1735,Z1735⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6718 u68 68),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3737,(R Z7449 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z980,(R (R Z5123 u84 84) u117 117),Z980,Z980⟩,⟨(R Z1923 u117 117),Z5738,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z6844 u28 28) u68 68),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,⟨(R Z3991 u76 76),Z7659,(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4152 u84 84),(R (R Z7757 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5153 u84 84) u117 117),Z1076,Z1076⟩,⟨(R Z1974 u104 104),Z5791,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4469,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5288 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u99 Z2226 99),(R Z6132 u28 28),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3355,Z7024,Z3355,Z3355⟩⟩,⟨⟨Z555,(R Z4772 u76 76),Z555,Z555⟩,⟨(R u63 Z1566 63),(R (R Z5517 u93 93) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2413 63),Z6452,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3589,(R Z7254 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z828 1),(R Z4881 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1764,(R Z5643 u117 117),Z1764,Z1764⟩,⟨Z2674,(R (R Z6759 u68 68) u104 104),Z2674,Z2674⟩,⟨Z3801,(R Z7520 u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4215,(R Z7849 u116 116),(R u1 Z45 1)⟩,⟨Z1115,Z5209,Z1115,Z1115⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5858 u117 117),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 Z3046 121),Z6906,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4568,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,Z5431,Z1359,Z1359⟩,⟨(R Z2267 u48 48),(R Z6228 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3427,Z7060,Z3427,Z3427⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4807 u76 76),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1638,(R Z5543 u93 93),Z1638,Z1638⟩,⟨(R (R u112 Z2503 112) u128 128),(R Z6536 u28 28),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3620,(R Z7305 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z897,(R (R Z5069 u84 84) u117 117),Z897,Z897⟩,⟨Z1830,Z5672,Z1830,Z1830⟩,⟨(R Z2745 u61 61),(R Z6793 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3858,(R Z7586 u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z166,Z4340,Z166,Z166⟩,⟨(R u7 Z1149 7),Z5235,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R Z5980 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6933,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z436,Z4631,Z436,Z436⟩,⟨Z1388,Z5452,Z1388,Z1388⟩,⟨Z2308,Z6296,Z2308,Z2308⟩,⟨Z3469,Z7104,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z713 7),(R Z4829 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5582 u93 93) u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2563,(R Z6676 u104 104),Z2563,Z2563⟩,⟨Z3708,(R Z7358 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z958,(R (R Z5107 u84 84) u93 93),Z958,Z958⟩,⟨Z1885,Z5711,Z1885,Z1885⟩,⟨Z2837,(R Z6818 u68 68),Z2837,Z2837⟩,⟨Z3880,(R Z7632 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R Z4407 u93 93) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1194,Z5259,Z1194,Z1194⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6969 u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4751 u76 76) u84 84),Z517,Z517⟩,⟨(R Z1470 u61 61),(R Z5477 u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2346,(R Z6364 u28 28),Z2346,Z2346⟩,⟨Z3524,Z7176,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),(R Z4853 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,Z5608,Z1744,Z1744⟩,⟨Z2613,(R Z6723 u68 68),Z2613,Z2613⟩,⟨Z3753,(R Z7463 u104 104),Z3753,Z3753⟩⟩,⟨⟨Z989,(R Z5129 u84 84),Z989,Z989⟩,⟨Z1931,Z5745,Z1931,Z1931⟩,⟨(R u57 Z2939 57),(R (R Z6854 u68 68) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4012 u76 76),(R (R Z7680 u104 104) u116 116),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4036 u76 76) u117 117),Z7708,(R u1 Z7 1)⟩,⟨Z1032,(R Z5136 u84 84),Z1032,Z1032⟩,⟨Z1950,(R Z5757 u117 117),Z1950,Z1950⟩,⟨(R u57 Z2947 57),(R (R Z6869 u68 68) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4428,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1207 u56 56),Z5266,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2187 u122 122),(R Z6064 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3321,Z6978,Z3321,Z3321⟩⟩,⟨⟨Z538,(R (R Z4757 u76 76) u84 84),Z538,Z538⟩,⟨(R u62 Z1509 62),(R Z5495 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6400,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3534,(R Z7200 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u14 Z761 14),(R Z4862 u76 76),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1753,Z5615,Z1753,Z1753⟩,⟨(R u99 Z2651 99),(R Z6731 u68 68),(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3775,(R Z7491 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4176 u84 84) u117 117),(R Z7806 u116 116),(R u65 Z32 65)⟩,⟨Z1082,(R Z5166 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1986 7),Z5805,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),Z4495,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u90 Z1317 90),(R Z5303 u117 117),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨Z3375,Z7038,Z3375,Z3375⟩⟩,⟨⟨(R Z569 u28 28),(R Z4778 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5524 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u112 Z2428 112),Z6480,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3596,(R Z7267 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z847 65),(R Z4896 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1799 99),Z5655,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨Z2682,(R Z6767 u68 68),Z2682,Z2682⟩,⟨Z3809,(R Z7537 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4224,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),Z5220,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5898,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u121 Z3060 121),(R Z6915 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4583,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),Z5437,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u112 Z2274 112),Z6245,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3439,Z7070,Z3439,Z3439⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4815 u76 76) u93 93),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5554 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6584 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,Z7314,Z3671,Z3671⟩⟩,⟨⟨(R u90 Z910 90),(R Z5091 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1835,Z5681,Z1835,Z1835⟩,⟨(R u62 Z2789 62),(R Z6803 u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3863,(R Z7593 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4364,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1167 71),Z5241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2157,(R Z6000 u68 68),Z2157,Z2157⟩,⟨(R u62 Z3192 62),Z6940,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u14 Z453 14),Z4644,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1393,(R Z5460 u117 117),Z1393,Z1393⟩,⟨(R Z2319 u61 61),Z6313,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3500,(R (R Z7135 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z722 7),(R Z4838 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5592,Z1712,Z1712⟩,⟨Z2582,(R Z6704 u116 116),Z2582,Z2582⟩,⟨Z3716,(R Z7393 u116 116),Z3716,Z3716⟩⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5115 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1897,Z5719,Z1897,Z1897⟩,⟨(R u120 Z2858 120),(R (R Z6829 u28 28) u68 68),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3886,(R Z7644 u28 28),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4131 u84 84),(R Z7733 u28 28),(R u1 Z15 1)⟩,⟨Z1049,(R Z5142 u84 84),Z1049,Z1049⟩,⟨Z1959,Z5766,Z1959,Z1959⟩,⟨(R u121 Z2956 121),(R (R Z6879 u68 68) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4439,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5273 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2210 u35 35),(R Z6084 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3333,(R Z6990 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4762 u76 76) u84 84),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R Z5504 u117 117),(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6416,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3548,Z7215,Z3548,Z3548⟩⟩,⟨⟨(R u112 Z794 112),(R Z4868 u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1757,Z5623,Z1757,Z1757⟩,⟨Z2657,(R Z6739 u68 68),Z2657,Z2657⟩,⟨Z3782,Z7501,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4195,(R Z7811 u104 104),(R u1 Z36 1)⟩,⟨Z1100,(R Z5178 u84 84),Z1100,Z1100⟩,⟨(R u7 Z1997 7),Z5823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6898,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4531,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5419 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2250,(R Z6196 u28 28),Z2250,Z2250⟩,⟨Z3385,Z7049,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z4799 u76 76) u93 93),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5530 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u112 Z2434 112),Z6500,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3613,Z7294,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R Z5060 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5661,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2723,(R Z6779 u68 68),Z2723,Z2723⟩,⟨Z3830,(R Z7562 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5225 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z5956 u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3092 u64 64),Z6921,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4604,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z5443,Z1373,Z1373⟩,⟨Z2282,Z6260,Z2282,Z2282⟩,⟨Z3446,Z7074,Z3446,Z3446⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4820 u76 76) u93 93),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u1 Z1666 1),(R Z5561 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6600,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,Z7332,Z3677,Z3677⟩⟩,⟨⟨Z922,(R (R Z5098 u84 84) u117 117),Z922,Z922⟩,⟨(R Z1842 u35 35),(R Z5694 u117 117),(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6807 u68 68),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3873,Z7601,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),Z5248,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2162,(R Z6020 u68 68),Z2162,Z2162⟩,⟨(R u126 Z3198 126),Z6950,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4687,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u90 Z1433 90),Z5467,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2325,Z6336,Z2325,Z2325⟩,⟨Z3506,(R Z7147 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z736 71),(R Z4843 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1726,Z5598,Z1726,Z1726⟩,⟨Z2596,(R Z6715 u68 68),Z2596,Z2596⟩,⟨Z3727,(R Z7413 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z974,(R Z5119 u84 84),Z974,Z974⟩,⟨Z1919,Z5726,Z1919,Z1919⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z6839 u28 28) u68 68),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R (R Z3980 u76 76) u84 84),(R (R Z7650 u28 28) u116 116),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4140 u84 84),(R Z7740 u28 28),(R u65 Z20 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5149 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1971 u104 104),Z5781,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2960 121),Z6885,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4456 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1248 57),(R Z5281 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,Z6108,Z2222,Z2222⟩,⟨Z3351,(R Z6998 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z550,(R Z4769 u76 76),Z550,Z550⟩,⟨Z1558,(R Z5512 u93 93),Z1558,Z1558⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6440,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3575,Z7232,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z814 1),(R Z4874 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z5638,Z1761,Z1761⟩,⟨Z2668,(R Z6749 u68 68),Z2668,Z2668⟩,⟨Z3789,(R Z7512 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4204,(R (R Z7844 u104 104) u116 116),(R u1 Z40 1)⟩,⟨Z1105,(R Z5185 u84 84),Z1105,Z1105⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5833 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3032 57),Z6903,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4540 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,(R Z5425 u93 93),Z1341,Z1341⟩,⟨Z2257,(R Z6216 u104 104),Z2257,Z2257⟩,⟨Z3422,Z7055,Z3422,Z3422⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4803 u76 76),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5538 u93 93) u117 117),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u112 Z2487 112),Z6524,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3617,Z7299,Z3617,Z3617⟩⟩,⟨⟨Z877,(R Z5065 u84 84),Z877,Z877⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5667,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R Z2741 u61 61),(R Z6789 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3840,Z7572,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z162,Z4328,Z162,Z162⟩,⟨(R u7 Z1145 7),(R Z5230 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5969 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6926,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4616,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5448,Z1377,Z1377⟩,⟨Z2297,Z6284,Z2297,Z2297⟩,⟨Z3454,Z7083,Z3454,Z3454⟩⟩,⟨⟨Z705,(R Z4826 u76 76),Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2556 u117 117),Z6664,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3692,Z7347,Z3692,Z3692⟩⟩,⟨⟨Z941,(R (R Z5104 u84 84) u93 93),Z941,Z941⟩,⟨Z1876,(R Z5703 u117 117),Z1876,Z1876⟩,⟨(R u126 Z2818 126),(R Z6815 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3877,(R (R Z7625 u104 104) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z289,(R Z4399 u93 93),Z289,Z289⟩,⟨Z1184,(R Z5254 u117 117),Z1184,Z1184⟩,⟨Z2171,Z6036,Z2171,Z2171⟩,⟨(R u63 Z3229 63),Z6959,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z512,(R Z4713 u117 117),Z512,Z512⟩,⟨Z1461,Z5473,Z1461,Z1461⟩,⟨Z2342,Z6352,Z2342,Z2342⟩,⟨Z3519,(R Z7170 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),(R Z4849 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1740,Z5603,Z1740,Z1740⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6719 u68 68),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3738,(R Z7450 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z982,(R Z5125 u84 84),Z982,Z982⟩,⟨Z1924,(R Z5739 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2935 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R (R Z3996 u76 76) u93 93),Z7663,(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4156 u84 84),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u65 Z28 65)⟩,⟨Z1077,(R Z5155 u84 84),Z1077,Z1077⟩,⟨Z1975,(R Z5792 u117 117),Z1975,Z1975⟩,⟨(R (R u121 Z2964 121) u122 122),Z6889,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z4471,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5290,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u99 Z2230 99),Z6136,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3357,(R Z7025 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z557,(R Z4773 u76 76),Z557,Z557⟩,⟨(R u63 Z1569 63),(R Z5519 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2415 63),(R Z6456 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3591,(R (R Z7255 u28 28) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z830 1),(R Z4889 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1793 99),Z5645,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2675,(R Z6760 u68 68),Z2675,Z2675⟩,⟨Z3803,Z7521,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4216,(R Z7851 u116 116),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),Z5210,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2052 u48 48),(R Z5864 u117 117),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z3047 121),(R Z6907 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4571,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1362 u28 28),Z5432,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u112 Z2269 112),Z6232,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3428,Z7062,Z3428,Z3428⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4809 u76 76) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1640,(R Z5545 u93 93),Z1640,Z1640⟩,⟨(R (R u112 (R Z2504 u104 104) 112) u128 128),(R Z6548 u28 28),(R (R u112 (R Z2504 u104 104) 112) u128 128),(R (R u112 (R Z2504 u104 104) 112) u128 128)⟩,⟨Z3633,Z7308,Z3633,Z3633⟩⟩,⟨⟨(R u90 Z899 90),(R Z5071 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1831,Z5674,Z1831,Z1831⟩,⟨Z2772,(R Z6794 u68 68),Z2772,Z2772⟩,⟨Z3859,(R Z7588 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z194,Z4347,Z194,Z194⟩,⟨(R u71 Z1158 71),Z5236,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R Z5984 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6934,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z440,(R Z4635 u117 117),Z440,Z440⟩,⟨Z1389,Z5454,Z1389,Z1389⟩,⟨Z2310,Z6300,Z2310,Z2310⟩,⟨Z3471,Z7107,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z714 7),(R Z4830 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5587,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2566,(R Z6680 u104 104),Z2566,Z2566⟩,⟨Z3710,(R Z7359 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z961,(R (R Z5109 u84 84) u93 93),Z961,Z961⟩,⟨Z1888,Z5712,Z1888,Z1888⟩,⟨(R u63 Z2839 63),(R (R Z6824 u68 68) u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3881,Z7634,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z4408 u93 93) u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1196,Z5260,Z1196,Z1196⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6971,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4753 u76 76) u84 84),Z518,Z518⟩,⟨(R Z1471 u61 61),Z5479,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2347,Z6368,Z2347,Z2347⟩,⟨Z3525,(R Z7178 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4855 u76 76) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1746,Z5609,Z1746,Z1746⟩,⟨Z2620,(R Z6725 u68 68),Z2620,Z2620⟩,⟨Z3754,(R (R Z7481 u104 104) u116 116),Z3754,Z3754⟩⟩,⟨⟨(R Z992 u28 28),(R Z5130 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1936,(R Z5748 u117 117),Z1936,Z1936⟩,⟨(R u57 Z2940 57),(R Z6857 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4020 u76 76),(R Z7683 u116 116),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37016 ok37016)
