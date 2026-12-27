import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s37590 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473789) (lf 7010528444612839030810) (lf 90117)) (node (lf 125905692565667) (lf 963856089278496796) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947084) (lf 9150611991234194735176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693613) (lf 6124985639985762959368) (lf 7315693613) (lf 7315693613))) (node (node (lf 900799099506311300) (lf 1008900883859898412) (lf 7969876236634862157862) (lf 900799099506311300)) (node (lf 1433647) (lf 116554273030184) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 123152416637018) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 855785093397463048) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 1008918475777507404) (lf 972881979022819390) (lf 1204243)) (node (lf 101717107859607) (lf 8412679162496524402732) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189211) (lf 1130485979774369812) (lf 52233044189211) (lf 52233044189211)) (node (lf 3375389) (lf 7969741114352389636108) (lf 3375389) (lf 3375389))) (node (node (lf 86871821664394) (lf 963856087935942684) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840311491) (lf 954873077803057210) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181492323) (lf 1130511270018580522) (lf 7181492323) (lf 7181492323)) (node (lf 3391829) (lf 7969903248337021779988) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138823) (lf 774704907143184412) (lf 828753601907441700) (lf 1138823)) (node (lf 1035927981061849222) (lf 1116978477548781596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1026932871938129996) (lf 5436465223) (lf 5436465223)) (node (lf 16040960177) (lf 828744803935240200) (lf 16040960177) (lf 16040960177))) (node (node (lf 81000833945388945089052676) (lf 963870385144250422) (lf 7453340383171314171946) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 125351439925288) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748119) (lf 1117019159479009382) (lf 119311441748119) (lf 119311441748119)) (node (lf 7449862207) (lf 8191237149027105013768) (lf 7449862207) (lf 7449862207))) (node (node (lf 1220629) (lf 1117009264881107028) (lf 1071967769371213898) (lf 1220629)) (node (lf 33539064422427) (lf 9150620983040286703660) (lf 33539064422427) (lf 33539064422427)) (node (lf 6510321741) (lf 1130500273559961622) (lf 6510321741) (lf 6510321741)) (node (lf 3162411) (lf 7969849200743446724620) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 8486276978811053899804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670172896167501956) (lf 1026937269984591930) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676963) (lf 138001461477438) (lf 15906676963) (lf 15906676963)) (node (lf 3342687) (lf 828753600967917590) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 100059182333963) (lf 855785095276511268) (lf 1409392645)) (node (lf 95669055742090) (lf 963870381587218472) (lf 95669055742090) (lf 95669055742090)) (node (lf 12396644407632502292552) (lf 8486466160781729382484) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023603) (lf 6272631650169745866760) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 109960223064122) (lf 7969876242132420296752) (lf 385055)) (node (lf 11879686289) (lf 963864884029112364) (lf 11879686289) (lf 11879686289)) (node (lf 5973401685) (lf 1130485978969063432) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 6124985642184786214924) (lf 3383707) (lf 3383707))) (node (node (lf 5838725143) (lf 126452897726554) (lf 5838725143) (lf 5838725143)) (node (lf 12819292335) (lf 900819988146356278) (lf 12819292335) (lf 12819292335)) (node (lf 53332690001951) (lf 1130511268944838682) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522871) (lf 7453160227091591118868) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 85767947239452) (lf 14966579351) (lf 14966579351)) (node (lf 48933703852101) (lf 123152416636986) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911075) (lf 1130534361105285182) (lf 16040911075) (lf 16040911075)) (node (lf 3539303) (lf 101165136658454) (lf 3539303) (lf 3539303)))) (node (node (node (lf 73735) (lf 126450682626059) (lf 828759099599880230) (lf 73735)) (node (lf 90673421238057828838834188) (lf 954873077803057192) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134419) (lf 1008923970718351446) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 7969741112153366380552) (lf 974951) (lf 974951))) (node (node (lf 1695903) (lf 918844284206678088) (lf 999906881764573252) (lf 1695903)) (node (lf 101167016476820) (lf 7822338316140471222316) (lf 101167016476820) (lf 101167016476820)) (node (lf 8120901705) (lf 666609718516678668) (lf 8120901705) (lf 8120901705)) (node (lf 3293455) (lf 7231799293808627335180) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 1035953267681312868) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 9150548930943806783542) (lf 14161584323) (lf 14161584323)) (node (lf 53332690051161) (lf 1130525563267301412) (lf 53332690051161) (lf 53332690051161)) (node (lf 3227975) (lf 792714903646765076) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 8265060165114212745244) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 8265096218100487585864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030211084363) (lf 138004682096720) (lf 61030211084363) (lf 61030211084363)) (node (lf 3506547) (lf 999881586957139990) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 155659) (lf 3383707) (lf 828759098794573850) (lf 155659)) (node (lf 125905692565637) (lf 1035913683048022044) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 954875277229064268) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941677) (lf 7231790284410349322248) (lf 1941677) (lf 1941677))) (node (node (lf 106507) (lf 94567060553772) (lf 7969903258232626429990) (lf 106507)) (node (lf 7449485359) (lf 117653784674344) (lf 7449485359) (lf 7449485359)) (node (lf 972894631594852500) (lf 1117018059967332442) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16711884985) (lf 101164197216264) (lf 16711884985) (lf 16711884985))) (node (node (lf 3422773267) (lf 112159515033676) (lf 972885277557702724) (lf 3422773267)) (node (lf 135802505322647) (lf 1026915279752085548) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 1130500273425743892) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522845) (lf 7969759128750899150860) (lf 3522845) (lf 3522845))) (node (node (lf 51129237069837) (lf 1035913683047612444) (lf 51129237069837) (lf 51129237069837)) (node (lf 112713432342661) (lf 1026930672914726970) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 1130522265135022122) (lf 15369789635) (lf 15369789635)) (node (lf 3539285) (lf 6051225692985136201750) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1204363) (lf 918820095219302428) (lf 7453232293481722200100) (lf 1204363)) (node (lf 22542605918217) (lf 918828887084204072) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 8412724216084984234060) (lf 6375989323) (lf 6375989323)) (node (lf 974965) (lf 7453160220494521352200) (lf 974965) (lf 974965))) (node (node (lf 95118293049477) (lf 1008906381418037302) (lf 93463857643562) (lf 95118293049477)) (node (lf 16040583343) (lf 819749694074175532) (lf 16040583343) (lf 16040583343)) (node (lf 122609976631447) (lf 137999716098084) (lf 122609976631447) (lf 122609976631447)) (node (lf 1720439936224313406) (lf 999873890375745544) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 5704491029) (lf 117657073041494) (lf 5704491029) (lf 5704491029)) (node (lf 11584834534455804051482) (lf 963870381587251254) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241755165) (lf 137998776188950) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 76971183226892) (lf 3309867) (lf 3309867))) (node (node (lf 6375596059) (lf 7379517370382741323804) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 117653784674362) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676901) (lf 12348989520) (lf 15906676901) (lf 15906676901)) (node (lf 3514795) (lf 7969741119849947774998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 109960223064104) (lf 7969876235535350530084) (lf 4630814725)) (node (lf 26941055131685) (lf 100062672109608) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1026937269984641108) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 9328869434) (lf 972874282441506864) (lf 1187979)) (node (lf 3959840787) (lf 1035922479140782124) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882121) (lf 1130496974085505032) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293449) (lf 7010429357724455305228) (lf 3293449) (lf 3293449))) (node (node (lf 118209782210711) (lf 136347495645191) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564857) (lf 8265060179407863906358) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 1130522264061280282) (lf 6376087631) (lf 6376087631)) (node (lf 3473723) (lf 6493992585651732906004) (lf 3473723) (lf 3473723))) (node (node (lf 1286289) (lf 1116978477548388380) (lf 1286289) (lf 1286289)) (node (lf 14564270277) (lf 1117018059967332410) (lf 14564270277) (lf 14564270277)) (node (lf 16577781927) (lf 1130525565414785092) (lf 16577781927) (lf 16577781927)) (node (lf 3457387) (lf 999900282413105174) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122439) (lf 136347495235595) (lf 855785095410728998) (lf 1122439)) (node (lf 130304007577771) (lf 1026930672914726952) (lf 130304007577771) (lf 130304007577771)) (node (lf 51133264076869) (lf 1117010363385856086) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 7231889363602151653384) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 109960223211592) (lf 111063023091786) (lf 1140957193)) (node (lf 34638307680295) (lf 8486421102795223040044) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622509769) (lf 1130493675819008012) (lf 123709622509769) (lf 123709622509769)) (node (lf 3277079) (lf 6051225687487578062860) (lf 3277079) (lf 3277079))) (node (node (lf 50031738724379) (lf 126450951569419) (lf 50031738724379) (lf 50031738724379)) (node (lf 1017928978064244931) (lf 100062672404534) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1585320401457348688) (lf 138001058676774) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195211) (lf 101165002522644) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 9150503880653881835548) (lf 12013854883) (lf 12013854883)) (node (lf 927853687049044106) (lf 963880277460566088) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 59930564976683) (lf 5534653800828964536328) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408249) (lf 8191327228716233981974) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548883) (lf 3506559) (lf 101165405175834) (lf 548883)) (node (lf 30239321546787) (lf 8486511165991677591580) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472097464516) (lf 954875278302806092) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 1116987274916986924) (lf 7231916403891613597738) (lf 1155211)) (node (lf 4228243495) (lf 1117010363385823272) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 8486529217773582450784) (lf 52232775721031) (lf 52232775721031)) (node (lf 761917) (lf 7231979435594699227144) (lf 761917) (lf 761917))) (node (node (lf 12013707411) (lf 116557292978260) (lf 999906875724660804) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8412724198492798189612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 1130514567077117972) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3162407) (lf 792710505600253964) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020038557708) (lf 774704901707366428) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 117111747289221) (lf 112156226453562) (lf 117111747289221) (lf 117111747289221)) (node (lf 1035953273856082082) (lf 1130507971886301232) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359067) (lf 693636810684973078) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 1026906486276390940) (lf 7453250307880231714852) (lf 1597587)) (node (lf 1400875) (lf 1008900880973791272) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1026932872340865100) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 8781325793804024987656) (lf 974931) (lf 974931))) (node (node (lf 6346382602072256233604) (lf 1035927978913873974) (lf 101166881570864) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 819749696221659180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061571222) (lf 16845283398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 972852292208951304) (lf 3227907) (lf 3227907))) (node (node (lf 10537312389) (lf 1035945571099918422) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 1035927976698921014) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 1130534358420930582) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 972854491232206860) (lf 3178801) (lf 3178801))) (node (node (lf 1302683) (lf 8264961085922410414108) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768159698950) (lf 1117010363385823290) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 138004682702958) (lf 1892455) (lf 1892455)) (node (lf 3424613) (lf 7453250300183650320406) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 117656804573224) (lf 972867685371740196) (lf 13221568645)) (node (lf 33538124898341) (lf 116553870164008) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 991349) (lf 8781388844198808289288) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 126452897726522) (lf 909831590682116158) (lf 1695889)) (node (lf 12282388643) (lf 7822320301741961707564) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1130511267736879112) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244301) (lf 666609716033650700) (lf 3244301) (lf 3244301))) (node (node (lf 963870386419851398) (lf 1026943869403299936) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1597507) (lf 7896161326730020814902) (lf 1597507) (lf 1597507)) (node (lf 123710025162911) (lf 1130496975964553252) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309887) (lf 828753600833699860) (lf 3309887) (lf 3309887))) (node (node (lf 123155906789520) (lf 900805693421453340) (lf 123155906789520) (lf 123155906789520)) (node (lf 118760746287240) (lf 7822338331533634011208) (lf 118760746287240) (lf 118760746287240)) (node (lf 2040039) (lf 138003205521478) (lf 2040039) (lf 2040039)) (node (lf 3285391) (lf 882787995034877974) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2751537157) (lf 900814492534374444) (lf 101166210482214) (lf 2751537157)) (node (lf 130304007577765) (lf 963882476215304232) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726246480931749908) (lf 9150593984532266614870) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130743) (lf 8781415865796572561416) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957257) (lf 1026930675263766600) (lf 130854232637520) (lf 5435957257)) (node (lf 65424633159703) (lf 954857685043019820) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930389) (lf 101164465954828) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490073) (lf 7453178237092054122508) (lf 3490073) (lf 3490073))) (node (node (lf 85231410240267290920763402) (lf 136347495776267) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 1008906379203444790) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321437) (lf 1130514568285077542) (lf 15101321437) (lf 15101321437)) (node (lf 3391821) (lf 7453367392674450538516) (lf 3391821) (lf 3391821))) (node (node (lf 8338730055520019054755) (lf 8412670146501176623132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1008916274136957000) (lf 1679437) (lf 1679437)) (node (lf 13355938164705535475786) (lf 828739306377019400) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3506553) (lf 828752501724708890) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1138821) (lf 117656804573195) (lf 8191210137324945391642) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1026906484061798428) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 8412679180088710447180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 6051207670890045292552) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 918834388870463542) (lf 909828291207708714) (lf 1155085)) (node (lf 11879702695) (lf 136347495645224) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 9150621011627589025888) (lf 52232641372183) (lf 52232641372183)) (node (lf 1941725) (lf 882780298453483528) (lf 1941725) (lf 1941725))) (node (node (lf 14161207443) (lf 1026937272601968724) (lf 122052099571782) (lf 14161207443)) (node (lf 16711622839) (lf 8486529189186280128556) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 1130488178931875862) (lf 6241869909) (lf 6241869909)) (node (lf 3309863) (lf 909828289194442764) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 7895981168451274506268) (lf 86322065875085) (lf 86322065875085)) (node (lf 7822338331541218279556) (lf 112157300195386) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13134604257418382426148) (lf 138000521101360) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490139) (lf 828752501456273430) (lf 3490139) (lf 3490139)))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 7010555471708161441828) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1116987273641295912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130856783569098) (lf 1117004865827848268) (lf 130856783569098) (lf 130856783569098)) (node (lf 13651122103079349665842) (lf 693629114103578632) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046286980775231620) (lf 100064887128118) (lf 7231979457584931782704) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 9150404810258172526636) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 138004682154094) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 8781623031379431981064) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 1117010364392734806) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341815) (lf 7822320307239519846454) (lf 4228341815) (lf 4228341815)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 6272568606372032331796) (lf 3326257) (lf 3326257))) (node (node (lf 10671579287) (lf 9150404801462079504412) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 7114276922) (lf 40136939708425) (lf 40136939708425)) (node (lf 65427854647335) (lf 138001460625470) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359079) (lf 792716003158392854) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 123154631229480) (lf 6494019617145101828134) (lf 11074183301)) (node (lf 33538393350157) (lf 125351036928040) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 9150611997831264501844) (lf 14430150867) (lf 14430150867)) (node (lf 991351) (lf 7231871349203642138632) (lf 991351) (lf 991351))) (node (node (lf 1302663) (lf 9329000506) (lf 107764488126532) (lf 1302663)) (node (lf 12013838485) (lf 8412616112101741101100) (lf 12013838485) (lf 12013838485)) (node (lf 8120901717) (lf 137997836746760) (lf 8120901717) (lf 8120901717)) (node (lf 3162383) (lf 6051207673089068548108) (lf 3162383) (lf 3162383))) (node (node (lf 5972877321) (lf 123154631311456) (lf 5972877321) (lf 5972877321)) (node (lf 5033746499) (lf 963870381855916086) (lf 5033746499) (lf 5033746499)) (node (lf 123160269275294) (lf 1130511269615927332) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195205) (lf 6494019607249497178132) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 9150485866255372320796) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 918844282260521032) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876169) (lf 1130525565817438282) (lf 1876169) (lf 1876169)) (node (lf 3359091) (lf 8781532967083465801750) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4899282953) (lf 954857688331354156) (lf 7231979452087373643814) (lf 4899282953)) (node (lf 1062946280693907620) (lf 1035940071326973992) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330785989) (lf 9150621006130030886998) (lf 121510330785989) (lf 121510330785989)) (node (lf 1117028512710705334) (lf 7453277314084833198088) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 11879456909) (lf 1117002667811340360) (lf 882809985938522174) (lf 11879456909)) (node (lf 101717107957927) (lf 954857686116761644) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454570708) (lf 137998105182220) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244315) (lf 6272640659568023879692) (lf 3244315) (lf 3244315))) (node (node (lf 711654513434574986) (lf 85765799608348) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926090784102505085681668) (lf 1035927976967716918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859683) (lf 1130534359494672422) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 972858889278636052) (lf 3211601) (lf 3211601))) (node (node (lf 55528357404677) (lf 963856088204754972) (lf 55528357404677) (lf 55528357404677)) (node (lf 59928551710789) (lf 8412724213885960978504) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742821) (lf 630578719991365640) (lf 7315742821) (lf 7315742821)) (node (lf 3375485) (lf 828753601236353050) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 7453250302382673575962) (lf 155653)) (node (lf 15369281699) (lf 9150548916650155622428) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939107644646129676) (lf 1035937872572366920) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315497005) (lf 6493920521460625080328) (lf 7315497005) (lf 7315497005))) (node (node (lf 109960357789828) (lf 1026915282100977708) (lf 8781532975879558823974) (lf 109960357789828)) (node (lf 3288719403) (lf 1008922871206674472) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 1117015860944044122) (lf 121510330671253) (lf 121510330671253)) (node (lf 206716307144792) (lf 882806691161735176) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1543675923) (lf 1008918476045942860) (lf 8781623061066245931070) (lf 1543675923)) (node (lf 135802102669479) (lf 963864885371519020) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 1130488178797658132) (lf 51133398212635) (lf 51133398212635)) (node (lf 3391773) (lf 6494019602851450667020) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 85767947091996) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 963880277192015930) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913024067) (lf 138000118366250) (lf 6913024067) (lf 6913024067)) (node (lf 3424597) (lf 972858889278717972) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 819740903416971292) (lf 7010510435711887654948) (lf 1204359)) (node (lf 1035927981531652230) (lf 819749693805658152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6376005711) (lf 1035940071327088716) (lf 6376005711) (lf 6376005711)) (node (lf 1958065) (lf 7010438362724686807048) (lf 1958065) (lf 1958065))) (node (node (lf 81000834017446539126980612) (lf 100064618561590) (lf 7969849217236121141290) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1117018059967332392) (lf 16040452267) (lf 16040452267)) (node (lf 135804653084887) (lf 137998105485324) (lf 135804653084887) (lf 135804653084887)) (node (lf 210014640652382) (lf 8781532959386884407304) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1946329107) (lf 1117009263874179083) (lf 8781650089261079969866) (lf 1946329107)) (node (lf 34638576115739) (lf 1116987273641803820) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321693) (lf 138001058545686) (lf 6510321693) (lf 6510321693)) (node (lf 3195179) (lf 882782497476739084) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 774704904928591900) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 1035944469373550650) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789605) (lf 138001864130628) (lf 15369789605) (lf 15369789605)) (node (lf 3408225) (lf 7231871356900223533078) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483134469) (lf 100064886702120) (lf 972878685588357156) (lf 2483134469)) (node (lf 94569476931722) (lf 100061598367784) (lf 94569476931722) (lf 94569476931722)) (node (lf 101553310987325458780586000) (lf 963886875604074580) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056419) (lf 6493992579054663139336) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 112159514787898) (lf 96762392526896) (lf 647199)) (node (lf 1450129) (lf 94564040261676) (lf 1450129) (lf 1450129)) (node (lf 53332287348809) (lf 1130488177992351752) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 6272559594774731063308) (lf 3178761) (lf 3178761))) (node (node (lf 5838921751) (lf 126450683035659) (lf 5838921751) (lf 5838921751)) (node (lf 12819292319) (lf 9150485880549023481910) (lf 12819292319) (lf 12819292319)) (node (lf 6510338127) (lf 137999044624410) (lf 6510338127) (lf 6510338127)) (node (lf 3359035) (lf 675621313334919188) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 1026906483658801180) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 1117015860944044090) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007335) (lf 138001863196740) (lf 15504007335) (lf 15504007335)) (node (lf 3359083) (lf 909828289865531414) (lf 3359083) (lf 3359083)))) (node (node (node (lf 188423) (lf 9060565032) (lf 7231916401692590342182) (lf 188423)) (node (lf 90673421238059478307602444) (lf 963880277192015912) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 963886882651390098) (lf 1026938369496268886) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 974935) (lf 8781397851398063046664) (lf 974935) (lf 974935))) (node (node (lf 1695919) (lf 954873081225707592) (lf 12348686406) (lf 1695919)) (node (lf 11946721428) (lf 918828888023990316) (lf 11946721428) (lf 11946721428)) (node (lf 123709622509781) (lf 1130484879725854732) (lf 123709622509781) (lf 123709622509781)) (node (lf 3326223) (lf 675616914617319436) (lf 3326223) (lf 3326223))) (node (node (lf 32437673631771) (lf 1035953265466703883) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 1008906378532306998) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1130534359360454692) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293511) (lf 7969786154746709934100) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 8412634117704157593628) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 8412670170690432434248) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030211084331) (lf 1130534362850115672) (lf 61030211084331) (lf 61030211084331)) (node (lf 3539315) (lf 909809593470238742) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286731) (lf 3408255) (lf 7453277323980437848090) (lf 286731)) (node (lf 15369281669) (lf 85769021243420) (lf 15369281669) (lf 15369281669)) (node (lf 130305886871693) (lf 8265096220299510841420) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 666607516339306504) (lf 15906676941) (lf 15906676941))) (node (node (lf 221195) (lf 94567328989228) (lf 972868784883367974) (lf 221195)) (node (lf 3154468903) (lf 1008923970718318632) (lf 3154468903) (lf 3154468903)) (node (lf 990909030104334484) (lf 126450951569498) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708208312) (lf 972878683709308936) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5570256915) (lf 1117004867103031372) (lf 999906875724578884) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 1035922479141044268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625001034) (lf 138001058529300) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178789) (lf 828759097855049740) (lf 3178789) (lf 3178789))) (node (node (lf 10478164998020038606868) (lf 85769020833820) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125908377215173) (lf 1035937872303685690) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 1130525563669954602) (lf 15369789603) (lf 15369789603)) (node (lf 3359063) (lf 6272586621870053474326) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 954848892238331932) (lf 7969741127546529169444) (lf 1335435)) (node (lf 26940786663433) (lf 954857684640038952) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 8486511192379956658252) (lf 7449731147) (lf 7449731147)) (node (lf 958547) (lf 675614716265152520) (lf 958547) (lf 958547))) (node (node (lf 112710479093893) (lf 1026920779659116598) (lf 8781650071668893925418) (lf 112710479093893)) (node (lf 1450033) (lf 7379517379178834346028) (lf 1450033) (lf 1450033)) (node (lf 135804653068439) (lf 137999850315814) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162371) (lf 1071931485487415304) (lf 3162371) (lf 3162371))) (node (node (lf 5704425477) (lf 1008923973335646294) (lf 5704425477) (lf 5704425477)) (node (lf 11584834534455803985946) (lf 100061598400566) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 15101305045) (lf 1130514567211335702) (lf 15101305045) (lf 15101305045)) (node (lf 3326251) (lf 972854491232124940) (lf 3326251) (lf 3326251))) (node (node (lf 4228112407) (lf 7527091322972686172188) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1008923970718318650) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 16845832272) (lf 15369543845) (lf 15369543845)) (node (lf 3539297) (lf 8191102048734865047574) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 112159246352424) (lf 90165322760228) (lf 9463472261)) (node (lf 33538393350187) (lf 1116992771199516712) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396644407632368042000) (lf 116555346821204) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1859763) (lf 738665110377365512) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 123154631229498) (lf 8191327243009885143088) (lf 1187975)) (node (lf 1499315) (lf 94565114003500) (lf 1499315) (lf 1499315)) (node (lf 5973401673) (lf 1130500272620437512) (lf 5973401673) (lf 5973401673)) (node (lf 3326217) (lf 7231790286609372577804) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 136348502523994) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564849) (lf 8486421108292781178934) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 1130525562596212762) (lf 6376087583) (lf 6376087583)) (node (lf 3506491) (lf 738671707447132180) (lf 3506491) (lf 3506491))) (node (node (lf 15100780689) (lf 7527172387765978988572) (lf 15100780689) (lf 15100780689)) (node (lf 119310502109321) (lf 126450951569466) (lf 119310502109321) (lf 119310502109321)) (node (lf 1108016365720846502) (lf 1130534361507938372) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539307) (lf 855766397270605846) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1237127) (lf 136348770959400) (lf 882806693175001126) (lf 1237127)) (node (lf 95119232770189) (lf 109958276907048) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400632900) (lf 8412724221582542372950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 765686708141637640) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473613) (lf 109960491647048) (lf 999910180299456586) (lf 3288473613)) (node (lf 30239992635415) (lf 918828889097732140) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930391) (lf 1130494775330652172) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293463) (lf 6272586616372495335436) (lf 3293463) (lf 3293463))) (node (node (lf 50029859659795) (lf 1117019160485757030) (lf 50029859659795) (lf 50029859659795)) (node (lf 1613893) (lf 1116992771199811638) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 1130507971215212582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244363) (lf 972878684514615316) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 7896161312436369653788) (lf 15235080355) (lf 15235080355)) (node (lf 113263389532298) (lf 8265105225299742343240) (lf 113263389532298) (lf 113263389532298)) (node (lf 61030076801099) (lf 6051162634893771505672) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424633) (lf 8781623039076013375510) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 972878684917268506) (lf 548899)) (node (lf 56628540153895) (lf 1008892085552283676) (lf 56628540153895) (lf 56628540153895)) (node (lf 990904631520952460) (lf 9150539935839179931724) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960551) (lf 8191020976244990836744) (lf 7449960551) (lf 7449960551))) (node (node (lf 1269899) (lf 100064886734902) (lf 7969786166841337839658) (lf 1269899)) (node (lf 7449468967) (lf 123151745499176) (lf 7449468967) (lf 7449468967)) (node (lf 52232775720983) (lf 1026943867457142880) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711431637323710524) (lf 855758700689211400) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 14161191059) (lf 116557561413716) (lf 111056043720774) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8486511174787770613804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287405265141786) (lf 137998642053140) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211559) (lf 7969786150348663422988) (lf 3211559) (lf 3211559))) (node (node (lf 10537361557) (lf 7379472334386467536924) (lf 10537361557) (lf 10537361557)) (node (lf 125907840311429) (lf 1008918473160097850) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876069) (lf 1130511270421233712) (lf 1876069) (lf 1876069)) (node (lf 3391835) (lf 8191048005539336503318) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 1035913683047514123) (lf 7969759141945038684196) (lf 1597603)) (node (lf 58827831877675) (lf 1026915279751708712) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 9150611993433217990732) (lf 14966972619) (lf 14966972619)) (node (lf 974899) (lf 6272586614173472079880) (lf 974899) (lf 974899))) (node (node (lf 7526974222789667537028) (lf 1035927976698888203) (lf 972878686393663536) (lf 7526974222789667537028)) (node (lf 1369121227842879504) (lf 8264961094718503436332) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1108004270019068054) (lf 138002266234954) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3252619) (lf 999873890375827464) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670533) (lf 1035945568885194763) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094124061) (lf 100062672142390) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 1130493676758532122) (lf 14832803997) (lf 14832803997)) (node (lf 3211569) (lf 1071933684510752780) (lf 3211569) (lf 3211569))) (node (node (lf 1302679) (lf 8412535038512355262492) (lf 1302679) (lf 1302679)) (node (lf 1646665) (lf 123151745499194) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 1130511271360757822) (lf 56631493189671) (lf 56631493189671)) (node (lf 3457381) (lf 7969759134248457289750) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 9060433960) (lf 1071946878650286116) (lf 10000375941)) (node (lf 24741897609229) (lf 117653516009512) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1008922871877861460) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 6272640657369000624136) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 126450682773515) (lf 972881985465417790) (lf 1302667)) (node (lf 12282388627) (lf 7896107278036934131756) (lf 12282388627) (lf 12282388627)) (node (lf 6510288981) (lf 137997836664840) (lf 6510288981) (lf 6510288981)) (node (lf 3260685) (lf 7969660049559096819724) (lf 3260685) (lf 3260685))) (node (node (lf 7896026205551422750854) (lf 1026943869671735392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4765294659) (lf 8265096208204882935862) (lf 4765294659) (lf 4765294659)) (node (lf 123160269340878) (lf 1130500274499485732) (lf 123160269340878) (lf 123160269340878)) (node (lf 3350935) (lf 747678906701889556) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 8265042150715703230492) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 7896125307828606435400) (lf 1663051) (lf 1663051)) (node (lf 1892553) (lf 138003608223814) (lf 1892553) (lf 1892553)) (node (lf 3309935) (lf 7453367393773962166294) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4899020805) (lf 900814492802809900) (lf 972878685722574886) (lf 4899020805)) (node (lf 130304007577741) (lf 112156226453544) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 8486529212276024311894) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781975) (lf 828759097586614280) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 1035937874518523976) (lf 999917876880851032) (lf 5436219409)) (node (lf 11437512784544503578662) (lf 8265096202707324796972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 1130507969470382092) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522841) (lf 7010501415318493364236) (lf 3522841) (lf 3522841))) (node (node (lf 85232590831888008332066826) (lf 136348770959466) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 9150593966940080570422) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321433) (lf 137999850012710) (lf 15101321433) (lf 15101321433)) (node (lf 3457357) (lf 882786896194338836) (lf 3457357) (lf 3457357))) (node (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 1026930672914874440) (lf 44535388921925) (lf 44535388921925)) (node (lf 13355938164705535475754) (lf 7231754255613330292744) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539321) (lf 7453223280784909303834) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1204357) (lf 123154362793995) (lf 882790194058133530) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 9150611967044938924060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097415308) (lf 963882477557563468) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911023) (lf 6124994647185017716744) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 954863185621057590) (lf 101166478917674) (lf 24740957921293)) (node (lf 12819243183) (lf 1026943867054456872) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151174) (lf 1117015860944126048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16779149532) (lf 7453367386077380771848) (lf 16779149532) (lf 16779149532))) (node (node (lf 12013756563) (lf 1035944471588290644) (lf 130849266335814) (lf 12013756563)) (node (lf 16711622839) (lf 1026915280154820652) (lf 16711622839) (lf 16711622839)) (node (lf 6241869901) (lf 1130493676490096662) (lf 6241869901) (lf 6241869901)) (node (lf 3326247) (lf 101164465651724) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 774704903854850076) (lf 10537312397) (lf 10537312397)) (node (lf 8412634141899923931268) (lf 1117004865827602490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13134568224772871192612) (lf 1130522265537675312) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3539291) (lf 738672806958759958) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409359877) (lf 94560953106439) (lf 7231916400593078714404) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 100059450884136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750412361) (lf 963886874530332756) (lf 53331750412361) (lf 53331750412361)) (node (lf 2056439) (lf 693629114774667272) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 1116992772206690358) (lf 7969849220534656024624) (lf 253969)) (node (lf 1450159) (lf 900814488306401324) (lf 1450159) (lf 1450159)) (node (lf 53332287348821) (lf 1130480481410842632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 5534689831825006821388) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1117010363385823243) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 900819987072614454) (lf 4228341807) (lf 4228341807)) (node (lf 53332690034775) (lf 1130500273828397082) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 828744804740546580) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 900805692213379100) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 136347495645242) (lf 48933703852103) (lf 48933703852103)) (node (lf 13208400242012121219142) (lf 972881980969123902) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408231) (lf 7969786155846221561878) (lf 3408231) (lf 3408231)))) (node (node (node (lf 13221666949) (lf 125353386082344) (lf 828755801064947750) (lf 13221666949)) (node (lf 59926672416781) (lf 7114014760) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916739) (lf 1035944469642133588) (lf 14295916739) (lf 14295916739)) (node (lf 8121147495) (lf 747672309632122888) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 136348502523962) (lf 909834889216999492) (lf 1433735)) (node (lf 12416491669) (lf 8486403088396713525292) (lf 12416491669) (lf 12416491669)) (node (lf 66526963769417) (lf 1130522262853320712) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 6272568601973985820684) (lf 3211535) (lf 3211535))) (node (node (lf 5972860937) (lf 1117015861950873696) (lf 5972860937) (lf 5972860937)) (node (lf 5570617411) (lf 8265105215404137693238) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926440472734) (lf 137999715713060) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227973) (lf 828755799856988180) (lf 3227973) (lf 3227973))) (node (node (lf 3422904355) (lf 7822338307344378200092) (lf 3422904355) (lf 3422904355)) (node (lf 58829174300739) (lf 9150503904843137646664) (lf 58829174300739) (lf 58829174300739)) (node (lf 16711983305) (lf 1130534361910591562) (lf 16711983305) (lf 16711983305)) (node (lf 3391859) (lf 909809593067552790) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760605864921497911300) (lf 963864887586111532) (lf 7969849215037097885734) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 112157300195368) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 1117010363385987158) (lf 117112149942421) (lf 117112149942421)) (node (lf 2039929) (lf 792708306576998408) (lf 2039929) (lf 2039929))) (node (node (lf 1187977) (lf 954875280517398604) (lf 7969876249829001691198) (lf 1187977)) (node (lf 101717107957911) (lf 9150539918246993887276) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117012018962530504) (lf 1130522263121756172) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3277083) (lf 828753600296828940) (lf 3277083) (lf 3277083))) (node (node (lf 711654513434574986) (lf 900805692213231644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 97926681079912863791333380) (lf 9150620988537844842550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040483) (lf 1130500274902138922) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 999880487445512212) (lf 3244369) (lf 3244369))) (node (node (lf 10773096719422698307588) (lf 8265105201110486532124) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 42336231399437) (lf 8486511190180933402696) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 7969624018563054534664) (lf 7315742797) (lf 7315742797)) (node (lf 3391869) (lf 7453232287984164061210) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 8191120065332397817882) (lf 286725)) (node (lf 11611185285) (lf 1008892084881145884) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114897932) (lf 1117002666804592712) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941733) (lf 828743704423596040) (lf 1941733) (lf 1941733))) (node (node (lf 109960827576454) (lf 1035922479140667403) (lf 91264834388006) (lf 109960827576454)) (node (lf 3288719399) (lf 1026937269984591912) (lf 3288719399) (lf 3288719399)) (node (lf 990910679573217476) (lf 1035953265466703962) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16712130777) (lf 101164197134344) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812111379) (lf 1026932874287022156) (lf 909834881834991684) (lf 1812111379)) (node (lf 105015642841239) (lf 9150548925446248644652) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909905947) (lf 1130494775867523092) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440925) (lf 828755799320117260) (lf 3440925) (lf 3440925))) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 109957203165242) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913024035) (lf 1130514568553513002) (lf 6913024035) (lf 6913024035)) (node (lf 3473749) (lf 999880487445594132) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1335431) (lf 85771235573788) (lf 7231871364596804927524) (lf 1335431)) (node (lf 8486322024707295297670) (lf 94561892663336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449747535) (lf 112157300310092) (lf 7449747535) (lf 7449747535)) (node (lf 1941681) (lf 7231799291609604079624) (lf 1941681) (lf 1941681))) (node (node (lf 95118293082253) (lf 100064886997046) (lf 8781505956480817807402) (lf 95118293082253)) (node (lf 12819226791) (lf 1117019159478976552) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881943) (lf 137998776573974) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640652350) (lf 74772159971336) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5704425491) (lf 1117009265149542484) (lf 1071978764487606352) (lf 5704425491)) (node (lf 34638576050203) (lf 900819985864540214) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241820749) (lf 855766400424722454) (lf 6241820749) (lf 6241820749)) (node (lf 3244331) (lf 882782498147827724) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 9150359765465805717532) (lf 2080595991) (lf 2080595991)) (node (lf 56630151028807) (lf 116555346772026) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 16845832262) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440993) (lf 747680006213517334) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630618117) (lf 9060171816) (lf 7969849213937586257956) (lf 4630618117)) (node (lf 95668988559498) (lf 1008906378532012072) (lf 95668988559498) (lf 95668988559498)) (node (lf 12396576851988690042896) (lf 9150548947436481200212) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056403) (lf 828752500516749320) (lf 2056403) (lf 2056403))) (node (node (lf 647215) (lf 116557561364538) (lf 972874282441424944) (lf 647215)) (node (lf 1466419) (lf 1008900880973905964) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1130493675550572552) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 6493920523659648335884) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 126453166162010) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 7822338321638029361206) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338079) (lf 1130514567479771162) (lf 6510338079) (lf 6510338079)) (node (lf 3391803) (lf 8781325800401094754324) (lf 3391803) (lf 3391803))) (node (node (lf 1302685) (lf 1035913683047759900) (lf 1302685) (lf 1302685)) (node (lf 48933166948361) (lf 1035953265466703930) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 138001863278660) (lf 16577847527) (lf 16577847527)) (node (lf 3391851) (lf 101165136740374) (lf 3391851) (lf 3391851)))) (node (node (node (lf 319495) (lf 9329000488) (lf 792724798580326438) (lf 319495)) (node (lf 97318390292645) (lf 109957203165224) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1035945568885227606) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 6494019600652427411464) (lf 974903) (lf 974903))) (node (node (lf 7600842271574581133446) (lf 954873081494143048) (lf 118759604551750) (lf 7600842271574581133446)) (node (lf 12349374612) (lf 8265060173910305767468) (lf 12349374612) (lf 12349374612)) (node (lf 119311441764553) (lf 1130485979237498892) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162391) (lf 7453160222693544607756) (lf 3162391) (lf 3162391))) (node (node (lf 50029859676187) (lf 1117018059967332363) (lf 50029859676187) (lf 50029859676187)) (node (lf 14161633475) (lf 1026920777310224438) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517712) (lf 1130496976098770982) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342663) (lf 855785094202769428) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 8486421093999130017820) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 954873079279550536) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 59930565173323) (lf 1130534363252768862) (lf 59930565173323) (lf 59930565173323)) (node (lf 3252619) (lf 7969903249436533407766) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548875) (lf 3441023) (lf 882806692369694746) (lf 548875)) (node (lf 1026915284114751620) (lf 1116978477548650524) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 8412670172889455689804) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676909) (lf 7453151213295266594824) (lf 15906676909) (lf 15906676909))) (node (node (lf 352267) (lf 1116987274648551468) (lf 8191327237512327004198) (lf 352267)) (node (lf 4228243499) (lf 1026938369496236072) (lf 4228243499) (lf 4228243499)) (node (lf 990910679573102740) (lf 1117019159478976602) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 893021) (lf 999900281473581064) (lf 893021) (lf 893021))) (node (node (lf 10134659219) (lf 963886877550231636) (lf 1071964470836248644) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 94565114265644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 1130507970007253012) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195173) (lf 7010555458514021908492) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020038606860) (lf 1116978477548240924) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117111478853765) (lf 109958276907066) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007363) (lf 1130534359763107882) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 828747003898052630) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597579) (lf 85771235835932) (lf 6494019616045590200356) (lf 1597579)) (node (lf 26940786647049) (lf 963864884028997672) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 1008918473831350348) (lf 6375989319) (lf 6375989319)) (node (lf 958515) (lf 7969669054559328321544) (lf 958515) (lf 958515))) (node (node (lf 112711552835717) (lf 1026920777309929483) (lf 882806693846089776) (lf 112711552835717)) (node (lf 26941055115281) (lf 7527091331768779194412) (lf 26941055115281) (lf 26941055115281)) (node (lf 1108007568621101266) (lf 138000118751274) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3187075) (lf 909801896888844296) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 1008923973604081750) (lf 10537312403) (lf 10537312403)) (node (lf 11584825526706189451290) (lf 1008906378532044854) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305037) (lf 137998776270870) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 909804095912099852) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821732469624815622) (lf 1026938369496236090) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130307497435301) (lf 138003206307928) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375461) (lf 6494019608349008805910) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 116557292929064) (lf 972867685371658276) (lf 10000343173)) (node (lf 26941055131661) (lf 109955995090984) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1117009263874228308) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 738665111048454152) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 125351036928011) (lf 8781623053369664536624) (lf 1302673)) (node (lf 1466531) (lf 1116987273641410604) (lf 1466531) (lf 1466531)) (node (lf 8120901719) (lf 138001058430984) (lf 8120901719) (lf 8120901719)) (node (lf 3178765) (lf 666609715362562060) (lf 3178765) (lf 3178765))) (node (node (lf 963857191810515078) (lf 136347495645195) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1515697) (lf 918834386655871030) (lf 1515697) (lf 1515697)) (node (lf 105784551419033653416149022) (lf 1130534358689366042) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522875) (lf 738671708118220820) (lf 3522875) (lf 3522875))) (node (node (lf 1843357) (lf 7822320292945868685340) (lf 1843357) (lf 1843357)) (node (lf 13490495625) (lf 1117019159478976570) (lf 13490495625) (lf 13490495625)) (node (lf 1892581) (lf 138002265882694) (lf 1892581) (lf 1892581)) (node (lf 3162479) (lf 7969849206241004863510) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1368199) (lf 819749699509993516) (lf 101166210400294) (lf 1368199)) (node (lf 130303739125901) (lf 1117002666804314152) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762974726248130400632852) (lf 8486511197877514797142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 765686708812726280) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 1008916276754251848) (lf 118759604551760) (lf 5435957261)) (node (lf 34638307581975) (lf 9150503889449974857772) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 1130496974353940492) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326231) (lf 6493947545257412608012) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 1117019159478976523) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021443) (lf 8412724203990356328502) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401323098192) (lf 1130511269750145062) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3342667) (lf 7969849205141493235732) (lf 3342667) (lf 3342667))) (node (node (lf 12013887651) (lf 954848888949997596) (lf 12013887651) (lf 12013887651)) (node (lf 112163810721930) (lf 8412679177889687191624) (lf 112163810721930) (lf 112163810721930)) (node (lf 61030076604459) (lf 6272523563778688778248) (lf 61030076604459) (lf 61030076604459)) (node (lf 3449251) (lf 6272631660065350516762) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328459783) (lf 999900282681540634) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 9150593952646429409308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 963882476483821644) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449960527) (lf 8781316786604770230280) (lf 7449960527) (lf 7449960527))) (node (node (lf 1400971) (lf 900819990092513334) (lf 855785095679164458) (lf 1400971)) (node (lf 7449600047) (lf 125351037190184) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 9150612004428334268512) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 855758701360300040) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 999910174259494982) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 1008900881645305900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1130525562193559572) (lf 1810525) (lf 1810525)) (node (lf 3227943) (lf 855785093665898508) (lf 3227943) (lf 3227943))) (node (node (lf 10537361549) (lf 7527046286976412385308) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182341) (lf 1026932871938015290) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520133) (lf 138000521019440) (lf 59930162520133) (lf 59930162520133)) (node (lf 3440987) (lf 6272631657866327261206) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 85771235967004) (lf 8781415881189735350308) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1035922479140667432) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040714443) (lf 1035940071595622476) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 828747002958528520) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 100064618692662) (lf 999900284157935664) (lf 7527046280383705464964)) (node (lf 1369121227842846736) (lf 8412535047308448284716) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1108007568621101206) (lf 16845283408) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3293443) (lf 1071931485487497224) (lf 3293443) (lf 3293443))) (node (node (lf 14295474325) (lf 117656804737110) (lf 14295474325) (lf 14295474325)) (node (lf 4094009373) (lf 1116992771199549494) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 1130494776270176282) (lf 14832738461) (lf 14832738461)) (node (lf 3244337) (lf 8781623033578455236620) (lf 3244337) (lf 3244337))) (node (node (lf 1564831) (lf 8486322014807327686684) (lf 1564831) (lf 1564831)) (node (lf 44535120453701) (lf 125351037190202) (lf 44535120453701) (lf 44535120453701)) (node (lf 65428391780423) (lf 138001460543550) (lf 65428391780423) (lf 65428391780423)) (node (lf 3506533) (lf 7231916392896497319958) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 9328869416) (lf 8191327236412815376420) (lf 11074117765)) (node (lf 59926403964941) (lf 6040272936) (lf 59926403964941) (lf 59926403964941)) (node (lf 6107619411) (lf 9150593983432754987092) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 828753600028393480) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 126453166161978) (lf 999903583229689918) (lf 1433739)) (node (lf 12416606373) (lf 900814489514475564) (lf 12416606373) (lf 12416606373)) (node (lf 66526426865737) (lf 909801899371872264) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293453) (lf 8191020978444014092300) (lf 3293453) (lf 3293453))) (node (node (lf 1543675913) (lf 1035951068658057312) (lf 1543675913) (lf 1543675913)) (node (lf 5033730115) (lf 8486457137089800208438) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926440472734) (lf 138001058660388) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3547567) (lf 747678907372978196) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 8412616103305648078876) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 918844281186779208) (lf 50032947060803) (lf 50032947060803)) (node (lf 16711999689) (lf 138004682096710) (lf 16711999689) (lf 16711999689)) (node (lf 3342703) (lf 882787995705966614) (lf 3342703) (lf 3342703)))) (node (node (node (lf 2751602697) (lf 918828891312324652) (lf 999900283486847014) (lf 2751602697)) (node (lf 130303739076749) (lf 1008918473160097832) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 1026938369899003990) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 7231916385199915925512) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 1035937872303685643) (lf 1071978769453793374) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 8412670155297269645356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 137998105100300) (lf 136904298930377) (lf 136904298930377)) (node (lf 3162395) (lf 7453223273088327909388) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 774704900767809564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 1026920777712959542) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 1130522264866586662) (lf 15101305049) (lf 15101305049)) (node (lf 3490125) (lf 909808493555925012) (lf 3490125) (lf 3490125))) (node (node (lf 55528357404707) (lf 954848890023739420) (lf 55528357404707) (lf 55528357404707)) (node (lf 51132727140427) (lf 109958277054536) (lf 51132727140427) (lf 51132727140427)) (node (lf 13355929156955920744490) (lf 630578719320277000) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3187075) (lf 7969732114849716273178) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 85771235426332) (lf 882790194729222170) (lf 1335429)) (node (lf 819750800901554310) (lf 1035913683316555804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695823) (lf 9150548943038434689100) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 6272568599774962565128) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 42334217805837) (lf 954863185889493046) (lf 972878685991010346) (lf 42334217805837)) (node (lf 16040468655) (lf 123152416636968) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 9150621013826612281444) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986864191) (lf 882780299124572168) (lf 7986864191) (lf 7986864191))) (node (node (lf 14161240211) (lf 1035944469373550603) (lf 999917870841004102) (lf 14161240211)) (node (lf 2039993) (lf 9150611975841031946284) (lf 2039993) (lf 2039993)) (node (lf 6241869853) (lf 1130494776001740822) (lf 6241869853) (lf 6241869853)) (node (lf 3408169) (lf 999900281742016524) (lf 3408169) (lf 3408169))) (node (node (lf 14832345237) (lf 8264916049926136627228) (lf 14832345237) (lf 14832345237)) (node (lf 8412670170696942895236) (lf 963886874261880890) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678076771388835266596) (lf 1130525564072607792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211615) (lf 738672807629848598) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483101701) (lf 94567328481320) (lf 792723699068698660) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 900819985864507432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 8265105231896812109908) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023651) (lf 7969687068957837836296) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 1116992771199516683) (lf 882802288686039088) (lf 647185)) (node (lf 11879686289) (lf 918828887084318764) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 666607519493423112) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 5682263784414951669772) (lf 3514795) (lf 3514795))) (node (node (lf 3691175955) (lf 123154631229530) (lf 3691175955) (lf 3691175955)) (node (lf 4228341791) (lf 8265042165009354391606) (lf 4228341791) (lf 4228341791)) (node (lf 6510338139) (lf 138001058578458) (lf 6510338139) (lf 6510338139)) (node (lf 3408183) (lf 7010438369321756573716) (lf 3408183) (lf 3408183))) (node (node (lf 14966579355) (lf 918820090991296540) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 1026943867054456890) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219110) (lf 1130522266477199422) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424615) (lf 8191147084731138834454) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221798021) (lf 125353654517800) (lf 7453250308979743342630) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 136347495383080) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14295916691) (lf 9150621005030519259220) (lf 14295916691) (lf 14295916691)) (node (lf 8121147479) (lf 7453232278088559411208) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 136347495383051) (lf 107764488208452) (lf 1695879)) (node (lf 12349489316) (lf 900814490588217388) (lf 12349489316) (lf 12349489316)) (node (lf 6510288969) (lf 1130525561388253192) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 6493929530858903093260) (lf 3244303) (lf 3244303))) (node (node (lf 153937533648916) (lf 1117015860944044043) (lf 153937533648916) (lf 153937533648916)) (node (lf 6644359235) (lf 8412679167994082541622) (lf 6644359235) (lf 6644359235)) (node (lf 122609909481630) (lf 1130514568150859812) (lf 122609909481630) (lf 122609909481630)) (node (lf 3162439) (lf 7969759133148945661972) (lf 3162439) (lf 3162439))) (node (node (lf 6644129827) (lf 7896125283639350624284) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 7896161336625625464904) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040009) (lf 138003205521488) (lf 2040009) (lf 2040009)) (node (lf 3424627) (lf 82468741365782) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79174032212100) (lf 94567328858156) (lf 882796791127900198) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 1117004865827602472) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 1026943867054456922) (lf 121510599237829) (lf 121510599237829)) (node (lf 1693419988264583256) (lf 7969786148149640167432) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 963882479503720524) (lf 8191237178713918963774) (lf 11879456905)) (node (lf 105015777091751) (lf 963864884297777196) (lf 105015777091751) (lf 105015777091751)) (node (lf 1117015867454570696) (lf 1130525561656688652) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293467) (lf 7231871351402665394188) (lf 3293467) (lf 3293467))) (node (node (lf 86871888846986) (lf 918820090991149084) (lf 86871888846986) (lf 86871888846986)) (node (lf 117111478853827) (lf 1116992771199942710) (lf 117111478853827) (lf 117111478853827)) (node (lf 7181475939) (lf 138001058709546) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 1071938082557181972) (lf 3342673) (lf 3342673))) (node (node (lf 10773348921001831055364) (lf 8412679153700431380508) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928820162629) (lf 1008916274808094792) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742765) (lf 5534689829625983565832) (lf 7315742765) (lf 7315742765)) (node (lf 3416479) (lf 6494019610548032061466) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 8781415875692177211418) (lf 548869)) (node (lf 15369347237) (lf 1026906483659063324) (lf 15369347237) (lf 15369347237)) (node (lf 121509793849541) (lf 7896161338824648720460) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941709) (lf 7010429355525432049672) (lf 1941709) (lf 1941709))) (node (node (lf 1138699) (lf 1035922481624170540) (lf 972868784883286054) (lf 1138699)) (node (lf 4228259887) (lf 1117009263874179112) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217428) (lf 125351439925338) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16712130745) (lf 909828288926007304) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 1035940071326973963) (lf 107757508804676) (lf 1812127763)) (node (lf 105015642742935) (lf 1008900880974168108) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 1130496974890811412) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 7453250294686092181516) (lf 3490077) (lf 3490077))) (node (node (lf 33537051025421) (lf 1026906483658653724) (lf 33537051025421) (lf 33537051025421)) (node (lf 125907840344261) (lf 1008916274136809530) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 138000118448170) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 8781623037976501747732) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597575) (lf 900805696441352220) (lf 747687702794911780) (lf 1597575)) (node (lf 26940786663461) (lf 900814488306286632) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302214727) (lf 1117004865827717196) (lf 5302214727) (lf 5302214727)) (node (lf 15973843120) (lf 675614715594063880) (lf 15973843120) (lf 15973843120))) (node (node (lf 112711552868493) (lf 1008906381149601846) (lf 882798990151155754) (lf 112711552868493)) (node (lf 16040452263) (lf 136347495776296) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415255) (lf 137999045009434) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640521278) (lf 972852292208869384) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1946329093) (lf 117656804606038) (lf 1946329093) (lf 1946329093)) (node (lf 11584834534455804051498) (lf 918834384642457654) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6241820701) (lf 1130507970141470742) (lf 6241820701) (lf 6241820701)) (node (lf 3260715) (lf 7969876222341210996748) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 819740897981153308) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 1117009263874179130) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906676933) (lf 138002266783818) (lf 15906676933) (lf 15906676933)) (node (lf 3490145) (lf 747680006884605974) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 9328607272) (lf 882795692287361060) (lf 4630683653)) (node (lf 1417261) (lf 1026920777309929512) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 1008922871206723668) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056371) (lf 7010501413119470108680) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590002182) (lf 9060433978) (lf 7969903263730184568880) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 1026915279751823404) (lf 3959873587) (lf 3959873587)) (node (lf 6510288983) (lf 1130494775062216712) (lf 6510288983) (lf 6510288983)) (node (lf 3227913) (lf 828743704692031500) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 9329000538) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819308721) (lf 918834385582129206) (lf 12819308721) (lf 12819308721)) (node (lf 6376087639) (lf 137999044706330) (lf 6376087639) (lf 6376087639)) (node (lf 3440955) (lf 6125057704176870785044) (lf 3440955) (lf 3440955))) (node (node (lf 1843359) (lf 85769020981276) (lf 1843359) (lf 1843359)) (node (lf 48933703852041) (lf 125351439925306) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 1130522266879852612) (lf 16040911015) (lf 16040911015)) (node (lf 3441003) (lf 972878684648833046) (lf 3441003) (lf 3441003)))) (node (node (node (lf 581639) (lf 136348502523944) (lf 7969786164642314584102) (lf 581639)) (node (lf 97318390292621) (lf 1008916274136809512) (lf 97318390292621) (lf 97318390292621)) (node (lf 46734814781461) (lf 117654858448982) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 828755799051681800) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 963880280480464968) (lf 122058139484230) (lf 1187857)) (node (lf 1499191) (lf 8412634126500250615852) (lf 1499191) (lf 1499191)) (node (lf 136903762043093) (lf 1130488178260787212) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227927) (lf 675616915288408076) (lf 3227927) (lf 3227927))) (node (node (lf 50029725442067) (lf 1117018061242564708) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235375299) (lf 1035927976699183158) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457348696) (lf 1130500274633703462) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162443) (lf 101165002440724) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 918820093004709916) (lf 11476983971) (lf 11476983971)) (node (lf 113813212455107) (lf 9150539933640156676168) (lf 113813212455107) (lf 113813212455107)) (node (lf 59930565173291) (lf 5460866824533992112136) (lf 59930565173291) (lf 59930565173291)) (node (lf 3375481) (lf 972859988790345750) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286739) (lf 3473791) (lf 909828290133966874) (lf 286739)) (node (lf 1368103) (lf 8412724189696705167388) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 8486457149184428113996) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906480301) (lf 666607517010395144) (lf 15906480301) (lf 15906480301))) (node (node (lf 614411) (lf 1116987273641295883) (lf 828759099868315690) (lf 614411)) (node (lf 7449468971) (lf 117654858416168) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 136347495776346) (lf 1761367) (lf 1761367)) (node (lf 892989) (lf 1071957875511640072) (lf 892989) (lf 892989))) (node (node (lf 10403094675) (lf 963886877818667092) (lf 972885277557784644) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 1116987273641672748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955624935450) (lf 137998641971220) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227941) (lf 7231916387398939181068) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663780156267462668) (lf 6715389547731715719196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377247941) (lf 1117002666804314170) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 138001058758704) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 7010456384819777716246) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1335443) (lf 1008892087766876188) (lf 7010528450110397169700) (lf 1335443)) (node (lf 1333088032240467976) (lf 94564040146984) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 9150593979034708475980) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 112711552966797) (lf 1026920779927552054) (lf 909828291610361904) (lf 112711552966797)) (node (lf 11215841098488869093392) (lf 7822239236948668891180) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999917878962176150) (lf 138001863581764) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3195139) (lf 7969903241739952013320) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 1026938369496236039) (lf 14295408787) (lf 14295408787)) (node (lf 11584834533905444192282) (lf 1026920777309962294) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101304989) (lf 1130525562327777302) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 8781559983183671934988) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 819740900128636956) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768226848774) (lf 117654858416186) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1062975421309026468) (lf 138003608961118) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3391845) (lf 765694404723032086) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 116557561364520) (lf 1071946878650204196) (lf 11074084997)) (node (lf 59926672416811) (lf 112155286781992) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 8412724220483030745172) (lf 5839167571) (lf 5839167571)) (node (lf 1126035161941164210) (lf 7969732104954111623176) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433745) (lf 125353654517818) (lf 8781650074967428808752) (lf 1433745)) (node (lf 1466515) (lf 7527172396562072010796) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 1130507969201946632) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195149) (lf 7453151215494289850380) (lf 3195149) (lf 3195149))) (node (node (lf 963870385950048390) (lf 136348770959450) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12752191664) (lf 9150503894947532996662) (lf 12752191664) (lf 12752191664)) (node (lf 123710025162959) (lf 1130494776941264932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277119) (lf 6494001592850987663380) (lf 3277119) (lf 3277119))) (node (node (lf 1843345) (lf 7896107269240841109532) (lf 1843345) (lf 1843345)) (node (lf 14564270217) (lf 136347495776314) (lf 14564270217) (lf 14564270217)) (node (lf 15504023753) (lf 16844980294) (lf 15504023753) (lf 15504023753)) (node (lf 3244399) (lf 8191210135125922136086) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1122313) (lf 94567328596012) (lf 909828290939273254) (lf 1122313)) (node (lf 97318390243469) (lf 954875276826345512) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974708232082422267924) (lf 1008923971389489238) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712130775) (lf 7969759126551875895304) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473609) (lf 1008916277022687304) (lf 122058139484240) (lf 3288473609)) (node (lf 65425170161703) (lf 7896161321232462676012) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 1130500272888872972) (lf 123709622493385) (lf 123709622493385)) (node (lf 3424537) (lf 828747003226963980) (lf 3424537) (lf 3424537))) (node (node (lf 50031738707987) (lf 1117019160754192486) (lf 50031738707987) (lf 50031738707987)) (node (lf 46734412161093) (lf 8486511180285328752694) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212121) (lf 137999849930790) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375437) (lf 882786895523250196) (lf 3375437) (lf 3375437))) (node (node (lf 15235113123) (lf 8265096193911231774748) (lf 15235113123) (lf 15235113123)) (node (lf 113263322349706) (lf 9150548940839411433544) (lf 113263322349706) (lf 113263322349706)) (node (lf 58830516477995) (lf 6493884492663606050824) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473785) (lf 6493992588950267789338) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1106053) (lf 9060024331) (lf 7969849208440028119066) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 8486529180390187106332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464460) (lf 8265105227498765598796) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503516619794991923246) (lf 5682272789415183171592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 900819990360948790) (lf 882806693443436586) (lf 1663115)) (node (lf 11879702699) (lf 7114276904) (lf 11879702699) (lf 11879702699)) (node (lf 47834326425623) (lf 1035951066711900256) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056413) (lf 7969849198544423469064) (lf 2056413) (lf 2056413))) (node (node (lf 12013723795) (lf 1008922874092453972) (lf 118753162035270) (lf 12013723795)) (node (lf 1515703) (lf 9150593961442522431532) (lf 1515703) (lf 1515703)) (node (lf 6510321755) (lf 1130534358286712852) (lf 6510321755) (lf 6510321755)) (node (lf 3260711) (lf 882806691430170636) (lf 3260711) (lf 3260711))) (node (node (lf 14832345243) (lf 7822194192156302082076) (lf 14832345243) (lf 14832345243)) (node (lf 8412670172896167502018) (lf 1035940071326974010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13134604257418382426180) (lf 1130514568956166192) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3473755) (lf 6493992586751244533782) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1089541) (lf 1116978477548142603) (lf 828759099465662500) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 94565113888808) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040845519) (lf 9150621000632472748108) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 7231817306008113594376) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 100062672109579) (lf 1071957878195994672) (lf 7527046286980976582794)) (node (lf 1369121227708629008) (lf 819749697295401004) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1108007568553951382) (lf 138003608412254) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3318163) (lf 8191327221019652587528) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 117657073172566) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 1008927826794610844) (lf 765696606900404250) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309873) (lf 5682272796012252938260) (lf 3309873) (lf 3309873))) (node (node (lf 1826975) (lf 819740901202378780) (lf 1826975) (lf 1826975)) (node (lf 48933166964805) (lf 126450683035706) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808136231) (lf 1130514569895690302) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539301) (lf 792716002487304214) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 123154362794024) (lf 8781650068370359042084) (lf 13221601413)) (node (lf 26941055082509) (lf 123151745237032) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 1026937270387376212) (lf 5839151123) (lf 5839151123)) (node (lf 2023543) (lf 7010510420318724866056) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 9060565050) (lf 1071961177267748926) (lf 1695883)) (node (lf 12416606357) (lf 8265042159511796252716) (lf 12416606357) (lf 12416606357)) (node (lf 5973385289) (lf 1130514566271811592) (lf 5973385289) (lf 5973385289)) (node (lf 3326221) (lf 8781316788803793485836) (lf 3326221) (lf 3326221))) (node (node (lf 5972877333) (lf 1035951066443415563) (lf 5972877333) (lf 5972877333)) (node (lf 6644342851) (lf 9150539923744552026166) (lf 6644342851) (lf 6644342851)) (node (lf 123160269340830) (lf 1130507971080994852) (lf 123160269340830) (lf 123160269340830)) (node (lf 3178821) (lf 7969741118750436147220) (lf 3178821) (lf 3178821))) (node (node (lf 2885984291) (lf 8486403079600620503068) (lf 2885984291) (lf 2885984291)) (node (lf 58829040083011) (lf 8265060189303468556360) (lf 58829040083011) (lf 58829040083011)) (node (lf 2040037) (lf 138002265931850) (lf 2040037) (lf 2040037)) (node (lf 3482023) (lf 7969876227838769135638) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899086345) (lf 954857688062918700) (lf 1071957877524906022) (lf 4899086345)) (node (lf 792728653582860428) (lf 1026932871938015272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 9150611998930776129622) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577650871) (lf 792708305905909768) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187981) (lf 109960223342664) (lf 882809985267433534) (lf 1187981)) (node (lf 11437512780695877238806) (lf 8486457131592242069548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008925627905638600) (lf 1130514566540247052) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3195163) (lf 7969732107153134878732) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 819740897712603164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042021381) (lf 9150611981338590085174) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958095064) (lf 1130525563401519142) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178833) (lf 81369229738004) (lf 3178833) (lf 3178833))) (node (node (lf 55528357437477) (lf 9150539909450900865052) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 1117002666804461640) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 7453115184498247565320) (lf 1941613) (lf 1941613)) (node (lf 3219847) (lf 6272640667264605274138) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 774704906874748956) (lf 6272640672762163413028) (lf 1597573)) (node (lf 1035923583015338118) (lf 9150620974244193681436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 1008918473160212556) (lf 5436465227) (lf 5436465227)) (node (lf 1958125) (lf 6493929528659879837704) (lf 1958125) (lf 1958125))) (node (node (lf 80999653353768227677749252) (lf 963870384875814966) (lf 999900283755282474) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1117015860944044072) (lf 11745452199) (lf 11745452199)) (node (lf 122610110882003) (lf 1117018059967381604) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986733119) (lf 7969876220142187741192) (lf 7986733119) (lf 7986733119))) (node (node (lf 7748434236364146507923) (lf 116557561544788) (lf 999910174259544138) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 1035922479409578028) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321749) (lf 1130496975025029142) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 7453340366678639755276) (lf 3457321) (lf 3457321))) (node (node (lf 14832345229) (lf 8412490002516081475612) (lf 14832345229) (lf 14832345229)) (node (lf 8412670172895966150788) (lf 1008922871206674490) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604257418382180388) (lf 1130534360165761072) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 100064618266664) (lf 7969786163542802956324) (lf 4630585349)) (node (lf 783720904639398026) (lf 918834384642424872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 8412679184486756958292) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023635) (lf 6125057697579801018376) (lf 2023635) (lf 2023635))) (node (node (lf 647175) (lf 1116992772475125814) (lf 882802289357127728) (lf 647175)) (node (lf 1450157) (lf 954857684640153644) (lf 1450157) (lf 1450157)) (node (lf 66526426882133) (lf 1130484879457419272) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 6051198665889813790732) (lf 3547567) (lf 3547567))) (node (node (lf 3691241495) (lf 125353654517850) (lf 3691241495) (lf 3691241495)) (node (lf 11732412989545260630046) (lf 8412616117599299239990) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338135) (lf 1130507970409906202) (lf 6510338135) (lf 6510338135)) (node (lf 3424567) (lf 675621312663830548) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 954848888547131420) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 1035951066443415610) (lf 48933166964745) (lf 48933166964745)) (node (lf 13208400238163494748198) (lf 1130525565012131902) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457383) (lf 855785094336987158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1105927) (lf 126452897726504) (lf 7969759143044550311974) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 918844280247222312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134467) (lf 1117009263874359380) (lf 14430134467) (lf 14430134467)) (node (lf 8121147447) (lf 747672310303211528) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 136348770959418) (lf 972885284000301124) (lf 1433759)) (node (lf 12349489300) (lf 9150485875051465343020) (lf 12349489300) (lf 12349489300)) (node (lf 8120967257) (lf 1130534357481406472) (lf 8120967257) (lf 8120967257)) (node (lf 3260687) (lf 7010438364923710062604) (lf 3260687) (lf 3260687))) (node (node (lf 153937533632520) (lf 1117015862219309152) (lf 153937533632520) (lf 153937533632520)) (node (lf 13624713411) (lf 8486466144289054965814) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 137999715794980) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 792714902975676436) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 918820091930968092) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 954873078205808712) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136354878750920) (lf 138003608223824) (lf 136354878750920) (lf 136354878750920)) (node (lf 3473779) (lf 972859988790263830) (lf 3473779) (lf 3473779)))) (node (node (node (lf 900799099506311300) (lf 1008900883591462956) (lf 882796791798988838) (lf 900799099506311300)) (node (lf 1062946280693858444) (lf 963886874261880872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 1035951066443415642) (lf 121510599237781) (lf 121510599237781)) (node (lf 206716307161204) (lf 8781442887394336833544) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1450129) (lf 112159514902604) (lf 8781532989073698357310) (lf 1450129)) (node (lf 105015777091735) (lf 8265105209906579554348) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 1130534357749841932) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326235) (lf 7453232280287582666764) (lf 3326235) (lf 3326235))) (node (node (lf 85772310036618) (lf 954848888546983964) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289283) (lf 918844280247222330) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778806339) (lf 1130507971483648042) (lf 6778806339) (lf 6778806339)) (node (lf 3375445) (lf 909808493958610964) (lf 3375445) (lf 3375445))) (node (node (lf 11611185315) (lf 8486466129995403804700) (lf 11611185315) (lf 11611185315)) (node (lf 44535388872717) (lf 9150593976835685220424) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 6051198663690790535176) (lf 7315693645) (lf 7315693645)) (node (lf 3441021) (lf 828755800259641370) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p37590 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x152c8fc80f31bbe375c2838d468a9705b42a58d4aa4230aa40da8345069247bc8ff83070b8e187410f841d086e00bc908923924820d141838d2300c635f46d5828301e60aca95bcb0f0a8e2c1295ac283050a3592928c4370ab148d60318d8b1b0649440d69234a5670d6400a52b1885a35ba957c5471a5d4ab60df82ff068949de07a9276a49f043c908408380d201f404180d10ba61872901c06b037e480a916d24f0c39463e154828500ca48b420e861d0b62463c92d5291803647826a8cd51252233b2955c06505121ab606386d90d5a1cc415a52a9812a0a84120824724594a9e0ec85b704354a9606392a3a48647f2950c7e50e294a7e07780eb19754a76113822b1989354612b824d1aa14a6e3f286c6a53317b46b8529781ea01f2922c063018e49140a2529581e6031a3a1c8090e854a4e07083448e671c8c39982b0a5230924674528f8c8e18ec0da834906220d12946cd710b6e3732945c7f70d9d4a2617391fca50f34d42db8d42a29318e434991490fb11c8636c8721018e05b411e52858d4e1a4c8a48806a41b166431c920d0f594a0e02a80b0a5031fdc3915243a4861c5293fc06524b549f606380a124f71b643fa86cca4f3015c05a52778122012c05852758d2e012c02681a0a4e700e435b807b042e1b0c00986ad0eba0eaa91ec42b085e373235cc765018e1ae437146b78e221c6435686b70d861d8c91e46b38d6649c636e80c6a4df031c36c86dd0d5a1acc3618761247b48f403d526d86a6031c1d586dd24d71f943b05263837e47ec1a282e7056a1cc435686d90e22031c10c9262a4d309ac12052678e321e7c3b1526580ca019c6b7526382da34d2930c4330ab9497e0e98244a4bb0d246d7525b83b2085a92cc35909320ec292bc065042a47f40e98d7b24ab0a8412252538bda0d6428383e4a477023412680eb247549460808107242234e2927c41d0565493634a8626a497027c15786cf0e671fdc39952498fca1b9a923c06d00f9491637392438fca1b72159c0c70dc20acc39bc6b70e6d490691f8d4b035a346291fc1a5035234ba91ec007075548ee14491f900c6019c69452398116023469c523781e603bc66c51f38122066c8f946e58fea1b9291ac499028948ce152806d05fa0872918c7d10df535666ac8cc50772356a917c2e7245148b6142806523f1483e9078710a3eb47d46f0522b832a484a914c2af231a0852913c7f50e2148961a59220a4471fdc37b52218d2a487e13d827f012a0a8490ec1e1048945761f884091baa372c6f0806708420d4c1da92191bca10cc2ac855d0abe123c8ae521b8fea1d7290cc42100ce06a406386d90dba1ab435987770ec2110c29d83a8a42f1bdc90ac7f70db5482e90586e0a427024c0be51ef8c8e18ec035806d062247ba908c1bb23bd1c5e086814a8dd31ba43e88716a41f1fd4361520d90121f628ffc09523fd45f604b917ca4170854904c6b70e31481e40592058ffa1f12901c2ff0295480638c80c70d6e1b828ffc2a1048136c61a48db0a3f7024c8fd51fd83b208528fdc115030147e615791f7818e1cc43fa86d8a3eb03cc15787310d5a1b6406384211ba947ce02980b0a3e310b46ea51ef81b2036c1a251ed819a47ae0678344a3d301b415291e783be08728f2c06d054a077c10f51e38cb21a948999126a3c303ec03e51df8126060289ac65922691d061c2853109091afe35f8740a3bb139c34541eb83d207ac32751db8286084c7d451d988da1e1c34086bd8d7a1fc28ebc5230acd47560b4818a8d831f9c360880723a7196435351d185960b7a18dc67106361a2a8e7c6310d4d47368c08034a397159c32a844f0f4a1e0c23651c588b2139c8e251c98cca1a9a8e3c4590a66471609a8486a387202439d51c18aca46fe3c087fd0f4546f63289152a377050c17a51b98a6a46de303869a8fbb1f7431c51b58e0a1e0e3f687828f231e4440487008de31af437851b380f2132c71651b180b208328d7c7990f521d2a8d6c8090f2146ae3c888090fcd1aee35d873f05e946a63bf91a790121e2a8d2c2c3057603928d1c02f006216428d0c66b098e467e0a1849ca33b449c8cdc56523331fac3f687a4a32f006c0188398a32b3c9c12b90c0a32701a407e807ca32314ac0e881b5069d463e158918d8e221fd4398518b819a03442ac518981a203840e8518780d203ec03f518581ae037401a51838d261ec43f687fea303078c0f2864ea2ff025c66e917d88660fba8bdc66f0aa545e634484fea2ef10dc07251758226118a8b9c52d082d45c60db8554a2df107c22345698a7a15a28b6c0fb22d701a403e43cb81f601a41e5807ea2d3043409c51678a5a106a8b2c60f0d35458e03480fd01014586034915f879a02028aec3a90886456e3ae91598fea1dda25ac4b50c7e12ba8abccd70a0e33722abc1b703a215c434d45538aae03842a951558416080c01a51538cbe137c34051518c8a453e29a869aa29b146c1ec85fb2297142c3498791229320243fc51478ca219fc2cc91458fd21ebe3fe87aea2870974349872d0fae20028a0c645227f183c89ec52d0d3544ee28d83d90a2144e628b850ca26f194432c85cb0c2244d633f86a522671f9c898c809100d44be328865d099a1a020bdc11d02f544b6328865f0d0144ae22d845d006944a628b853b08aa142a893c6510cf9) (ReplayFast.packedGroup 6 0x1aba97cc64700d606cc0a592f7821a0b7a394c79f0e510f6e19d822904560f6c14082910516487497b834b1aad4bde6c992f1869635fa90ecd531af6366e04a921c87b70f6c19d46fb8df635326c9c1e125e11cee3fa877708911c9e3b083a887b708a4115807100ea01e41a683da8df70c946c643db9aa60f6c1a48d9087b7018434b833705b634240ad81551b36348403591fb036634ec0d383db012a0784121824504d6033c67781a103a2061497c831709d205421edd1fb1a76342434b86951af64bd40ec83db19de06840c289bb0792364c20d8d9907fe26f21edcd0923f634ec082808b012203dc39d81710df21bdc37d87e50fee1f4435886db0e4e0054063823d06a210741ed83ef1b2d1cee0d9806b030604a40e8831702a213a439d8b809aeb069c0458d748eb71f943ad433b9ad24bdc19d52fb8ea61d9297bc2db069a353c1168d66a4fb0244133824086770cec6b44d75867e05c43a8879f0df90cee68281551a3a47ec69a83491ad6069c045815b1aea01c403a807900c21a5c34a92f719d606840c292f9079235b420d8d7307fe49f419d89bca5f326ec19c8317135149f61e48d6d1ade0ffc210927ca4f749ec06352f79a0a055468e815b1aea4bdc03a8061069a359c1168d4f00aa0d246b5828723f634d40d381b325f2091c97d52fd8db6031a97dd1fb1a6a022c035831702a212946b78d77085a0aca97cc0f7012247ec69a83491ad6069c04581b300d602c40c183170296054401784a5048635bc6bb8d65085a485e19280c7242e05c297bc105020634d48fd8d1ca5eb35ec1928d90a5e7025465252f1812a0994121523383be48ca977c1551a154bb694d86d0a5d70c9411b52e98a2e115429d850ca5cf01b48f352e5811a08da971c34d04f54b2e32892ca82fb235c049833d036205f40c98a9ca55f1a5413f827d1a070a5c12247458ffa1d1246bd2af11ae340a36bc77d0ea61b5a36ac7290f3e1b5296ec09101f209bc94152c9869634ea962c04f22d94abe0908a9d067932960f3829f04892a76323831705bd1ad63cf86b4916f34bc3508d30916b0a6410e48638cfe1c7e34987e90ffa1fea340c7d70e3d0cf619e868106722a7219ec33d11722da46528a9d0d0222d443188b71a0606c48ef817d005e07346858b71069a14f46848d150456156468280e3043922de54e8681067a22d4431815502b64b441a688b71a32352469d81b30456052c0a88d35005e129411085c7258522de45c8b6923f606c48ef8d2102fa00bc11581cd1a3a2dc410e853d01c61564697433da55e2a74340833d067622e45b488b7198647ec0d891df245633040be8101197607345b8853d199a33741a685590aa6332c20e848f01d64912957cca50d022a7407d88b50c8e01f402782e2994b235c5d7c093259122d619c88b491af218c46b8cc3174b01a402691e091af34f41a68d3b045a0b6c699478b80d62e92340c8d725ba1a0468c878b174b04343c9c1b302951e2e96e86811a321a5c3228d030f26352c0e0878b1782154c25284871a92134c5d2478b91ae1e2c5d2873b02a11e2e0e6878a8f271a046818bb90a8e14f45d78bc10e7607345d2878b8252271a39dc6970c8a4b12340c8d90d0206c40be468183264b748fd8ca5166619945dc88630d2e1914971848709724abc5e7878b0d021fa43f387fd10121e4c39d82f7039a18dc5e0853d22711e2e9578bcf097232943328bb9041e084c5e586810fce20243c5880725ca138c5d784550a8e1272972cbb90c8618ec5e0853d0d4618442e552af9772139c2788baf0aa64aba971d1fb174a4b749688bb90a3211446528b330cca18ec322831d179e136434087e90ffa1e4c28685390a8e12dc5d751d98ca2114426c851923b11af635e8786a3cf0a648f352dd966623645dc864725ba06c40c0817d021e073416f8bc1063a14f428b8bcf0ca2137c8a992e1a332159a96eca9d16660bb446b8d3d1a6a0d3492682a725b94b7e32382e2a597196433f4a9d953a473a8abc64722ad2a7696582db06924b5454e8d0ca597191c16e834925954b762e38222a597191c16e82e31a7e024c96552db90164b5e3fe8792953b2a740aa804f199d4b2e96483491a7d4b26087819302fd473e32392cb1b412a760aa916d199d218e96488631a7e0d2469e4863a5924b5c54b886310ca06c40c0817d0036043c0e681c9153a01f429e8517239e159c0ac8157197d473e29e87a30f4e1ff43d487931022473c89c52c9a5ae04ec52d86470c760cdc19c8a4925920c3a3f5c7ed0fd54b5e96b92d0a5b31b8406352d794b64b241a492d59a7e47ec69352c986724b22969c12105bd4b4669192cfa3f634f2966c78f0f5220423c0c7fd0f014b2e16f924f1a794b2618b8a48a58f09146bf52c589c6121a961cd4d25831a846a552bf80ca47f410a925f1a714af6331853f0d4d4ae604992b8a57706ec1a252b98486090401780df23bd47ee0dc91fa8333024c087819902fd498e16383390651484607b91f2a3df341c0aa8d1ea2af493c16f454b9a7217b46a2408381060aac926408386920aa4908854b1ad2089c1158d55199a013c041483ba2ae330a2a5d1ff036a18ec32382a9068a0d24908831123f648e495a91ef144a28bc41e883b0a96187407285b101ce07240e7926312ea15642a481691a95152e20e8435086e)) (q (ReplayFast.packedGroup 6 0x479c685931707b64bcc31d8645036a06dc9998d7f1b82356469384b7093236dc2f6850718cd494e6bf828f1b81479e6859337262e06c41ed92f32472068c030813b037e4c6c6bf8dc1051e031c36d87f70ed235649298db69ab306c41ed92f324724cdc0d180611a164c5c6e08d7f051e031c07080df01b2034c68ac3ef26720d7c6d94d0ba66e4c5c97c81b107b64bcc91c81a301b2018419b9303018e1b6c3fb86f70e464cfc0d981b7116e342c68a8171269e003c0828107046e340412391e72422346c1298ce49a2b0f6c97981b10df60c9499448b7a47234540bb8107116d345637d8325264d342e0c181b107b64bcc91c93370346018498b9303018e4cfc0db81b30dba1f943b086db0fee1c8c37b92f902d24d3c685934726a234549a98247046e35640eb8d1aa6a7038406680d30d2e1a5405880b7003e015c1f78410a6a34b7468acd150d4233fa9a3c099030a34543508d169ab306c41ed92f3247208dc11d81d71ac635842f68d589a17071c06c80df07b64c5c0d892f324724cdc0d19303036606dc9a586450c7612dc68583b3077e0ef46ee8dc5090213da685c1b107b64bcc91c93370346018498b9303018e1b7c3e8874f0dba1f943b080df01b24d1c2d883af0a8e342a9a7d3271b19479e323863b23ce0b6c187533fa66e4c5c1ed81b101c2037c06c80d3267e0fbc99c835f1a814d3624084fea697018406386df0fa21d3c36e87e50ec20ee41a983ab269316c49a3c22305ce0cfa9a2c01d043d34566978d1519fa041c0c28170a68707740ed860322914d0624c8d2aa67f0f6c97981b1267b05f42a58d4ca67717b41f25303851a4c0a99cc6dd0fca1d841a8803300c20ee497f83aaa66f4c5c217842d036e3792685c061075e0eac24783590aa6342a99ac3ef1b094cce0db81b51b7d4cc61a38daea65f0cd48a4532d851a0c94008801302ee0f7411e52f987b64be4926526f80c249ba995c249055d342e07080d300c237641f78dd306a20d7c6855329836e4c9e3508d8aa64b12649225323a47a37542138ddaa63736fc0e08d26a6331b640635317a5f20f6a980d307050e35fa1edc1b307b54ac691c8d3903b247d2941c42d1a8548ee3118d3aa4030ef42244da39b460a4c14a8d6a9b4735e41488dc09aab00f40fd4d0ba6023722594c24705611b8617782e922910f6e0db83db0362068c06f80d300c2346468e8d2f01162ca468586e11a3e09140f08d1b045235546988293240247d407780e91b463482900c5b71a5135561ed81b11a3206dc69780d301c2037c3708d1f048a34740f08d1b0452342c594808b0346018430e85b1250647d41488d54a3eb480410b46e187b606dc6978d0b1a3a2ca40d88d190116068c07080df00c20a2c8fa8d310c3a16c491d82170e321e7c37080c7250703c4696523b8456188c69051f587b606dc69780df0d4235569478d269653037c06981d303b2091468f43db8c8e18ec09d92b107b60cdc17683151aaa4a0c8fa81b72476041c176829101c2037c069806116520c9498b8219042a16c40e9861d048a36b298bc1a30e321e7c37581450a7e151c0e38b62a3eb4ac41ed82ed0276191c31d8337062a3554941829100c203bc98b91f5036e379404582912632362c1928a3aa633068c07080df01a609141208033048e0fbc8fc842b1bb147d6030829105da355407793172506022c0d881a301be034c59486a123ea1bec1238240a62f038406f861d0b624afe9908218a5070a440d880df01a62cb495f87110fea1cc43508d4d0c4634ec07782b49aab06c41158d551a7a0d3469d4d55845208ac1768291036e355491dcdaf069a36726aac0df16520c9490e834d1afa364c6aa4b2996522caa1edd2b126320f6c1158da1069a36421edc1b1263234fc958813b0c8e18ec18a80df036e4c5c98d8da1036234fc04592c70346033406f80d300c207141a683db01de0a149918dc1086247e412382411afe48ec1248cf32506355a991c28501c2037c30e85b1042e4c868c682b4a63f04d4245531d8ffa1f6c31c531ba58e041c0d180612636085438c879f0dd6051424c8db4a637038406f80d30d2e1a54142828b1b2235fc122927d006633cc1f78db9082e36dc1fb8a3ea63304ec06f928ea62f4a3c6df531583b20c941238236a623157c2244b2d836e352a594c107011614e409d81a30c7619142a4853d0a8e49145968b29096213a403b8b24a56306dc6bb92b101be04ec9478d6b036234d404581a301a601849888d650482091c15f8d6701de0a1c159531181be04ec9478d6b051a06dc6bb92b1038a4c446b39313869a35a2988c1b11a6a022c0d180cd01a6018407782b3048e09341248ceb2506353a987d29b0e694b1e06f80d303a60764963530d891e157c2a9530b8b621872984cd8d1b26358a983c28d05063642982c5ed1bb14c0e14a8d8c9ab30384069806100de35741f78d5b06a20d7c24c8d5907514c061dc83aaa5ff16c410f52f981c2037c95dc5c70c3947c621891f0a487490c10c4dad8d4236326d1d27d19c9342e2168d2887b736441768d2086770a6c95d407180f201d4038833b045608a41ed8d551b1e364c6be828b03b20184323863b0696368418692f91a460bb40aa81591a1636b46d18baf1a79368e0d5808d020e0c9459283c91b4636ac6d283530842485600a80c7242a) (q (ReplayFast.packedGroup 6 0x846d64dc980424aac6e492f31b594aae07780e901e2361c6cc927d19f1372601083371b4602948f881a90116018406386d90fea1b343508dc8a2bb00e4051515b99f233ac67a8ce9077a16dc114926e9b93025c04583db1b1a09041228247006607841f68d6307e2457401e80a319fd32de2478150814b008428380a51b6e1b861a5924c82df08ac955416b80c247f41159334814b1a846ed402182de008404b843507d60fbc6e983f106a20d7c6e4803f0772377c045806101e210840528281053a0a9c1548d9d1aee36fc11581a72685029621080f10c3a16c4222915b254900860b78dd90a06142465b8021011601846ef80f1083e0294140829d054e0aa41518d9d1aee36fc6c5822b03b2069c06386db0dba1fdc3f287230e2a47e411e91fd049e092c2f786e0814b05bc6ec8ddf083e03c41ed806102d602946c593470182069c91f8dbf068a0d2c17383071b3a35dc9b4c22b26414d1e30e85b102de37649a38dbf26de374c0b2c41f00c20d640b253478c3a16c420f80f10116018414680c70db61b743fb87e50dee1c8c3b0932d1ba64a960308165877a0eaa052c16f1bbe03c4010808b07b6018434a8095194a09041228d77048e00940f080e51ac20b041148d9d04fe0a148fc80a502ca25e20b5c16f1bb2377c06b80d11ba60d641de936d1b7e05ac6c592a526d248fa990d32123f94a961de816f1bb203c4010808b00c24a9420f9346a6df376420f80f1011601843b087e50dba031c952c28326cd05ae1ed834505ce377c078808b00c232941228d7703a607846b08229007a01ec36187f50d5600540b592a4a6db05bc6e983bd01a2035c20f80f10042022c03081a725f2362c1469347818e1b6436d87f50fee1ddc391844507e20f641f983f70476372467e9279848e49e297cc061194a09146bb81e105224d1c6b052b381de03a46774505849645220b7c16f05520a0407180d50a0e14146da8db71b720fac1f783f106a24d52282c16f054e0a7414080e301aa1404282850703520084045806125664be41f583ef07e20d441af936d1ae636646e78dc5045603bc216803f07724d0e9a180c6a6db06a4045806101e2108c9aa80c71b861b641e193658fea1ddc2225363877249ba9aec1d925ff08ac8fa52f980c232cc6eb8d971ae203c421181d90456031c8fa86d90db61b743fa87f70fca1cc43918715056208f410a85fd0496160437052b382de0a8c06d81a9256505be1ed86970d2a4be40b7809725fd05be97c861d02de141c6db935d26a7171c94752f982de4d4c28381a901160f6c20e84351b9a36dc9ae8dd7068a4be407882e7020e1264922828326694d4e28381a901160f6c9b1861d26a6025c1f5935b07de0fc46c38d83004e0d448d293551af6171c95a53539b6e375c6c280f1084602549a953638116035c20e84351b6e375c6c280f126a732941228d7103c2357411492a9266b0d2c6cb416f87b61a5c34a816f012e10d497fc3eb07de009c9b1416f82de0a349b2850703520084045806125f2375c08380f10846031c36c86db0dba1fd43fb87e50eee1bdc391876102e24dbc6eb842301e2035c06e80d11b9a0ef497f9353046d05be28381a9011605bc99a8097086a009c1f7536580d600841ed86970d2a4cd414693650a0e06a404580611bae03c421180c70db21b743fa87e50eee1d849b6936f8c3a16c46e6842301e201841de84490a760eba9b6c08b0a0e375c07881a900c2108c06386dd0fca1d8436d87f70e461bdc36c87f50eee01ac1ed80d701a237341de92ff046e4d4c0b8810100224dae1d49361891e053297fc06103a6004c0ec83ab25fe35c29a9c1830d2e1a541239353016202dc02b8410a6a7375c2118cf7013a14f422153358a0e06a4045816f26b64ace9a98d8282df375c21193511b9900860b6816f00424acc92ed25d1b7d486601380e4804300840459335012e10d41f583ef07e20d449b08281055236e490c8db4a6c31a5499a8097086a0fac34b83ef06be106c0139360a6b3092404153358042141c6db83491b4d0086283832526b20094010802701b603741229334a6d34ab46d752a59bbe022c20f93691b160a2c95253699bbe107c04592a926cf0d2c6ce52b381160c946c58095194a0a8c9ad82451aee37640e981e10522358401e8ddf00c203c420f80c70db61fdc35792b31ba54d9604b843507d60fbc9b1c0e506be03dc20d536187b64d7a9aecdb705524d72905d20b018d4d7e07b80e4a6bb4ab46d353598a0e0c949ac8d831b9a4d6e04a82a3048a00cc21a83eea6b30c940b69353885a141c04583db0d2e1a549a88097086a0fac1f783f100660d441af841b26a603dc9aa80e526af0a8c6c3535180c236146eb8095194a0a8c0789350a6ab022c90cc0f1077a48629a9c281050e039412280f91af54d4612283bd1ae207841488d5d268f031c114803d26871b7494d807aa62f379424c8d3087b74c5c0db81b507b603c46dc933f9bc21a846ef5339a64e376a99bc32502ed4c163509304a6534d3c6bf46e38dc6031a1edc3db036a06dc6da931724a54c9e3508dd8a637147419285ed0a0e1424996823b047a0f8465b869d066a4d0a97ccd2f0a0e34aa929cdd523cf1a846e94d598fca1ac2685d30324a50f6e0d883db25e648e40d18061262e4cdc6858d4d1a724cfc14780c69a17) (ReplayFast.packedGroup 6 0x4c3497f829d1bc14c361ed8061077a32dc1d483d9091e08f42ae81d9086e35e297fc3db00c235b42ae848f076216c430e8de09adb10dc6f04cb780c20ef41d4930d08850f560d3802101160f5465b8d6326b635b491ecdd5084a373a6b6c42f084237826b1cd830842361a65bc3db08661574247809707de0d7c1a8802700660cdc0308d63194a4d6c1228da3052e031c36c86dd0fea1f943618761266a35b465b8d6e9adb01841d483b1077216dc6b64d6387b610cc2ac855f012e0fbc1af835107d60fc46c18d8125fe0ee43ae87f50eee110c6c343d59ac648f46b18295034e00840458061018e1b6436e87f50fca1ddc3b083d525e636146aa8d82a5ff0f6c030855d091e0ea41de8d869aab0d6497980611b0e0ef4385c3a9091e4c442a943d59ac60a540d380212662059c1ea81a7011635bc14a8061018e1c2c06d8cb7812a1b743f287150db21fd4398829507b601846ca822b196e091c121802f03a6085417382ed029634a265bc29505611c2e04a8241048a091c0e981e10db21fd43858d951ab608ac6aa43d5812a0a5404581a700c2031c36e87e50e2a1d841ed83d51ae24a346cb822b042e08640e9801305ce0bb412283b11a56036c65b43d58116018406386dd0fca1d841ed835907aa359c97f80e30aba123c1d483bd1ae54bfe04a86d90fea1c2c1208245048e074c0f08d4f007a08b40fd43d586b2025403080c70dba1f943b083db0b6e05941d8848f0aba038c1228d9903a64bfa0b3c0950116018406382971b261b841208245048e074c0b383d51b9933a607f80e487ab1b6c3fb86af0db21fd4366808b00c2356c67a803d07a9059e0458061018e1b6c3fb86af0db21fd43668ce9007a4d5c6b88ceb06b2059a9abc0610b6e08a48fa4ce98db61fdc35786d90fea1b3404580611aba33a41ac803902cf059c04f5331852a022c0d38061018e1b743f287611b0a35946c185b702ca361a6b1c021055e376c6b1841f1bc1358e6c68095194a35e419b8da3034e022c03080c70db21b743fa87e50d861d8498d8d9f045637541ac8d6324d30ef46f04d63812a0f6c03083a900f6123c01c803d0aba33fc6b180e324d14c6e36e87e50e2a363404a8ca51af20cdc6d183db00c24c2414b822903aa091410a8025005e0b9c176814b1a610abe21b82af25770a9c95d42af8c46486415792aba4ba373493ec41f1b9d497621384211bad486614382911acd0abe3118437034e022c03080c70dba1f943b08715055e360c359c6b305464c2a359c0611ade360c6ca80950546091411581d3042d0abe1ed84370aba123c030935106b20ec41d485b1077a4d5c30e40a5820e0bb492240218042029435982af24ba234690c808b034e0c94926927d1bca374c217828f00c2031c36c87f50dba1f943b0871511a201b436d87f70e461ddc14c8ddf25564a942d8821f03a6184c11e52ab812e0d441f683f1088923466f2828f1ba610bc1ed80610c8618ec6bb85cb03b216dc10d88d1075e0b9c176848f02a234ba157c021014a37943598dd3085e025c0458d8b194a35dc14985b725560abc6df81a726354aae0528d8b01de4aac14b8d9ca637025c6528d7724fa374c98d926f0456367293ed27d1ba54c6e6e98097052e4be493ec3bd1bbd1ace05286b3243303c46ef51f19aee3794321863b1ba636b62e58d618b6e2f2a370c29724f91ace01080a51bb21acc6df933124990abe1ed8061012a329415091ff1aee09141a282470526074c0f082e71ac208a410a87110fea1cc415793668d6700840528de50856022c03081a7052a031c36d87f70dee1c8c3b486b325e6362c2f68325263608f400781708d6700840528de50856022c0d38061052a031c36d87f70e4635dc3598d8b0bda0c940ec823c8d6702946bb80211bca10ac04581a700c20a5406386b31b3a08ac14a86ac8d67025436d87f70d5e1b643fa86cd014a022c030829724fa09041228cfd048e074c01c83d5a2ba027c1ea816782ce0052052c021014a1acc90c8dad01e21b846dc4dad8042493401091f1011606a435980a5243237041478061018e1b743f287610db21fd43bb8dad1b5736e41a38daaa6df1a846f0536d81de03c46dc834b1b3136b66d693639b6a0d1c6d2515ba2b635aa9aac2e7068948660d4808b0d4248629a3c35f01f2106a90cd21901e2378290cc28d23e2018406386d90dba1fd43f287770ec237548f88dad1bc1372690c83ee9b5b01841de80970a8e14f41d4844306a20fc41f646b3804236b435992f30dc235fa359c0211b5a3704052809723e206a404586b31b92038c14082a1052e0fbc6da8d6b1b220d7c2db80ef04564d8c6d94dc98d6600846d68dc1014a4aac6e48da305120a4c6b3915b868e35a26e4c097048a00cc1f683f103c2090412391f10352022c0308695018e1b643fa86cd22ba456c93e86269b8336c46e046b39b5a00848f881a9011601846c68d651afe0a4c9a392ab0d6637229a3c0211b1a35941498d83014a025c07183eb07de0fc41a893469b931b9c1ed834505ce48d468f92ad1af936b605280971b92038c14083eb07de0fc41a88dad25e6360c9a3d3551b0d36b66e480e3050236b414b934701de03c46cc53478042029404b83ef06be47c40d4808b00c2031c36c87f50d861a8499ac0611af237546cf8dcb045600fc1dc807a9b5b)))) (q (q (ReplayFast.packedGroup 6 0x35cc6cc927d04561d941d653119ae60a146cc52f1a2b61c2c01083db02ce157424781db00c236e4154861d0b6249f46b98d99076208ac3b2c765056a1d4c39c527d86a20d644038dd6a4bb0aa46dc515b8e1600841ed81670ab2157c2ae848f03b64934390c3bd0842018439082a90b6a0ea41a88359100e36da385c1db0e1636aa392c30706891c2e39283db0042059c2ac8cb303b64bc4030816700420f6c2ae848f0ab2157c1de84210e151c86210861d0b621c82392c1db0e4a36aa39dc42f07b6157424780610e760d441ac8807251a32ac1d74807812e0fba39dc42f07b615742478061076216dc6b9472583b6188c6e0915b00c2059c01083db0aba123c2ac855f03b6188c6e083bd085e1c862da83ae8e170d6433ec3a90b6b1cec3ae416780421a5421b862703b64d8c01084370d2a189c0ed8dab004210dc34a862703b6008421992f10e1649740ed8021086e37040b3828f077a107407180dd0a72022c03083590bda2e3493e8bcb0b6a17642ee8bc7043e2f3c32981d323a608f439088070e4a1fd440487e50eee1f9c3b084490cfa13141d4527d877a174c5c6470b804210cc0ed92f1083a022c0ed8021086e37040b3828f00c205b406386dd0fca1d8436c87f50eee0ef41ac870aa4bb076c01081670866497493e92f19b6e0d1c6d3527d804210dc31d86430b96076c6e085ed1796456e2db915aa4bb076c01084371b82059c1478433083a038c04583db00c205b406386dd0fca1d8438a915b03b216dc0b2821b26aa36da0b3c021086e1a5431381db02ce4bcc978416783b6008421b8dc10866038c06b86430c76172c0b39269171649740ed834b19e52e2e34b869501320fdc20b8b8aa4d336145ccc2bf04812e2e5cc8613172d059e0ed8021083a022c0b68169171607740b3925d8dc24bc20b3c1db004210dc6e08433083a33b40b38cea9717076c01084371b8210cc20e8d851ae2059e149816683bb00e41ac83f701421b4436787e50fee1d843bc8cb683b7076c07881dd1b9d0f5617685ed1665077601081db01d203c467c809101de36646d6832501ce0f6c03786430c760f542ac923d0c4607746f085cb07d635cc20485730b6e371c1e88b8aa47b01b414c80e487ab008421983d483bb188c6eb8de10bda07726d6ccf90dc2361a225cd8d0dc233fa1eac1db01e203a407780211ada375c6cc8cf90dc2361c19285ed00ea296a0eec6430c7636b46b941db8042076c21981dd07aa112c6e7916f884a4aec6ea444b812e008421983ef06be370c1ed85590abe0fac1f88d6f247a188c6ca8dcf045600fc03083c300f61b1c3f2877b08950f560ee802103b610cc1ea842f0842378495d8711812e10cc1f7835f06a200c401386230e21371e1df83b91b8d1c46146808b07b601846b98d991b8a0764115803f077201ec36187f50d561c4400a91fd020e0b9c0a58d2c83bb00841ed81db086615642af855d091e025c1f7835f06a20fac1f883d5051a069c0458061018e1b6436e87f50fca1ddc3b081dd1b86373c6eec3c3088532ce04b83ef06be009c1f586950532039407c916683bb018465b83a9077237120edc1db24ba37340ed925d24f9076e1ea828d034e022c03080c70db61fdc37b87230ed2077465981db1b9932ce0ee80210f8a375495d8dcd00420f6c3e285590abe0f54146808b034e018406386db0fee1c8c36c87f50eee0c946b781d9047a0f648b78dce994701842d891f504563652052c1a7011602923e2c4371ba907761ea828d0116069c03080c70dba1f943b086db0fee1da439186f7064a008429c83db0f8a076c65981dd0aba123c6558ca3075132ae1de8dd699471c8c37b808b0022004c1ad8171047a08dc28e83350bc6452a0eec3d5051a022c0d38061018e1b6c3fb86f70e461da43e281db19560c946eb83bd01c601b404581a700c2031c36f87d10e9e1b743f287610db61fdc37b86d90fea1ddc0ee823ba6924a920eec08b002205c40c193112311076e192828d034e022c2848503265a17b41f0823d11b208ec1f88603001e075c0ee81db048e1a740b88183066a02748a48ca31952015405c4cab8f8a0f54146808b034e018406386db0fee1da439186f7195635c494681d923ea08ac6cb834d1b4d32ae308863b0c86172c192828d034e022c2848503265a17b41f0823d179608ec301800f03b207740ed85b502e232ac99747c580421f146ee8ddb240310dc95d4ddd87aa0a3404581a700c2031c36e87e50ec21b6c3fb87230dee00841ed932d26ce038c153855d091e49a41d447c5a4020f54146808b034e018406386dd0fca1c5436d87f70e460c9401085391bba35c46cb81d9045608f411b925b0bfa16042f885b90f8a1ff4986c80b0d4537761ea828d0116069c03080c70dba1f943b086db0fee1c8c37b86d90fea1ddc192802107b64cb49868d6d0aba156424783a9077e15cc6ee520187aa0a3404581a700c2031c36c87f50eee00841ed933505324d9c6ed84370ab2375c2af9200a6cf01b41ea828d0116069c03080c70dba1f943b086db0fee1c8c37b86d90fea1ddc192802107b64cb497f83bd02ca32dc1d485b107e20f641fb848f268a236411d855d048e034421b80b519fd4cd699a86231bb54cd61ea828d0116069c03080c70dba1f943b086db0fee1c8c37b86d90fea1ddc1928021265a) (ReplayFast.packedGroup 6 0x37046df8da10ab232cc6db4dc38dba1f943b086db0fee1da437b818925e6008404583db00c223442ae8559091e32cc1d48d5500224cda468c021011637946c588d11b42376268ac23b03120a64979806d0042022c03086231a16031c36d87f70ed21bec6bf8dc11b4236dc04b8d148df708ec0c4829925e601b4010816107b603fc07288c90d421bea11dc34b047536861ac933a99730ea40088359028a34aa5cccbb30fa314fc5d4474f834e36d211dc23b1b6a06249798623047600846ea86a11b060c945dc85ed1ba610cc6e6423b8c460624010808b07b601841de823b034e06943e28dc11a4e10cc6db835922b61dac3f28761173108ee0c492f30c46342c010808b00c2031c65c86db0fee1da411d8dbf1b8210cc6db835922b508ee0c492f30c46342c0458061018e1b7c3e8874f0dba1f943b086db0fee1bdc65c829900da00846ae832502ee004411d4d5da5e6362c2198d558dba1f943b086d90fea1ddc9798d551b0932e61de86230312008404583db00c2031c36e87e50ec232e46e08d5d17332e646d04d5d8a7218ec32284b71a4e12646338613075d32e60458061018e1b6c3fb86f70a7210e41de80d703120a64036802119720c949a58b8502ea05dc3508dcb03060404082835f1a2e0fb402d8385027132e6350931a97330a640368301116a088c01785b102a6123c1d748b787be14a4007810b02124cbc11b47c5834e06a46df473b8a7e076a0b3c6dd0fca1d8436d87f70dee059495281671b6d16ce328913483130d2c0c443e3a486031a1d6c28b23f906261d68db9075a06243118dcf085e37820c4c189075a0f8c0d3808b00c2188c6d180c70dba1f943b08de10e76373a1f1c0210c8618ec06b80e3086e10cc6b68dcf1ae6375c2e585b7191617b45cc93308313188c6f181a7011601841f186231b46031c6d1802107b6190c31d85cb24a606242db8941176e0c9435092f11b15062636d87f70e461bdc0d380210116379465c931b064a07645dc817502ee08dc5db869f020a042c0848247066a17f42d991491a2e06249088cfe87c70eb43118da324a6190c31d85cb1bc6069c0458061018e1b743f2871501c6035c0108de10b6e2edc19283390d42362c92f821a875b22dc1f18d6b075a0f6c6ae855d0ab2188c247855f1b6a0ef42da87c49abb00840458437086636d46e08db70b6e0d640b2915b1ab71d7c68dc7f70ed10f8e1f188b7884210943118dd487c70eb41f186231b460f6c2ae848f0c46022c0d38061018e1b743f287610f8a1b6c3fb87690e461bdc36c87f50eee1b0c2ac855f1ade37540528d29094a37441e3844307e222dc6e68cb7812e0faa45bc021011622dc1fb933b19ea1b846c147c580c20ef468d43e3834e0eb4010808b00c210dc2198da3018e1b6436d86dd0fea1fdc3f287770ed21d841f18d6f1ae235e41ac927d196d0f8e04581a700c2031c36d87f70ed21c8c36c87f50d9a10cc07180d7004235741de87c51b9a356c1f183df0bda001c6e14d5d8116069c03080c70db61fdc3b487230dee1b643fa86c30c7610dc32185cb086603740108d5d1b9a356c45b83de9abb022c0d38061018e1b743f287610db61fdc37b802107b635741928177176e040400881070b6e0ea49b08d309abb022c0d38061018e1b743f2876126364cc42db8d9324de05941148d5c875b0eb499a8db4a673108c6e95335875a188c92952f1852e4bc298ac7770a7e1122988c061018e1b643fa86c300f600148fa52f1812a090416080e4a57f03fc0e8515ba6760f7c6bf83f70dc233ca6f1cd770d4235e26e1cd830dc2090467a82470145356e14880d101ae022c1f883f307ee370c67a86e100ae360c98a80b4916f069c0458061000e4cb403d8d830452364c6ad43ad8116018421083bd075a188c6d188b71b7e06a406386d90dba1fd43f287770ec2112429f8d1a916f0eb43118da3077a1084010808b02c20f6c03081a7018e1b6c36e87f70fca1bdc3b08d1b091e03fc6f1809707de009c01880e5052e053445b4de38dba1f943b086db0fee1da421080210116456c9528de3251a16dc1ef927da6760fdc92ecd650dc233aa6f1c4210042456c36d87f70ed20ef40458de51bb64c6c24883df064a378c1f98b850792372a8adc3592671346e1d483af06a20d64403928d1bb50eb61de8421011601841d68dbf1ad606a43118dc11b4616dc06386d90dba1fd43f287770ec2112429f83ae8ecb33cc3708d7e875b0ef4210808b07b601840d386231b4610e40638765091e0eb404581a700c2031c36d87f70dee038c06b802102c222dc98b92f91b26091424c8d1b03a64d5c68e47658dba1f943b086db0fee1bdc36c87f50eee069c06880d7077a1084010808b07b601841d4835100220fb40b983f10306110c2af81d0875b0374323863b02a20d3418641db80c21b6c36e87f70fca1bdc3b083a902cf069c010808b00220d640bb832526a100860ed936d02ce008495d924d06960eb2010c69500420eb41a586268043008431187651b2a37161428d6e8ecb059c3118021075a1c2e1ed806105520d1430e82e70b6236546b7822b257d0eb601081db1b6900860b3870b00424aec92640218e1649348ad870b02ce4c44978842700420ee4655809707de0d7c6e2402182ce1c2c8ad802107b6157424781db24ba4c44030861d0b62)) (q (ReplayFast.packedGroup 6 0x184062816302124bcc98080c70db61fdc39186f703ba36e4038802101160c94464817702ea003c0828183046e091c12682491a2633e46af92bb00b2034405841dda5e6361a0edd2991af10426084816b82c64932085c1a71b71042608480c500e200846b9810b1b71042606280711ae6361c6dc8291012a0a8c12081a7048e0422062c07102c63662038c16300e210740628421084a37548b7870b1b2a1094210841f1baa00846b78db51b9a08ac9ad81dd1ac5059e19282ed1655042e11581dc80e3058c34a80710c4d04260458061045647e2038c16707b601c4154834502120bf46d2410982c636540848dc50e1504261ed82a9068a0b9c0458061086e35bc6e9822b050a06a495480c72546360a038c16702c60084045806102d601c497992bb260210dc21a87c5196237346e98db51b06031c19286db17721fdc2f485ef0d3e1bdc3918769265a05dc1ef800f021604241fa8505046d01c60b3874f02ce36d40b3816b0c22058c010808b00c20a1c06386d90db61fd43fb86c30dee1c8c0ed8325177201c40bb83c3001e042c0848237049e092411a8bb70b0219842dd87b90f7620243fe87ad0fb6166c31c8bb5195216ac6574235994635ba0edc163011601840b3816b050e031c36e87e50e2a076c359823483b7022c03084370f8a35bc6da829111a105ae0b18d9482cf058c34a862702d60ef4010861102ce0cdc154861d0ba617342e88bf317ee194c89a416782d64aec1ed8167034e1f142ae8559091e157c390416782d60ef40b1808b07b601840b39307018e1b6436d86dd0fea1fdc3f286c30dee1d8438a81db00e20c946b5822b262247f403d85b105ce001c30e83a901b6123c0a181511a4d01c6010808b00c205dc001807100f5076e045806102c64c1c06386dd0fca1d8436d87f70dee08c401083db25ea231c0bb81010022041c1d493611a41059e0b181db02ce48641428d6a82cf076c0b5808b00c2031c11a935b05464c2c0b342358116018406386d90fea1cc46b2822b0569076e0b18d911af64d6c15788b71b3905ae0b186950c4e05ac07183db086e076c3e28725247d076e21a843702d64bcc07183bd02c600841ed80610c7619140ed834505ce0bf418384b7056e0f9414186c718ce08d45d443e5877a058c0458061018e1b743f287610dce32e43638daf07ca4d02363cd9d0932348215bcd8b1b0a347c1ac923509321bb497d83a883b710d421b816b01a2038c06e80d7077a058c010808b00c2076c98380c70db21b6c0b387f50fee16c43bb86f7268a112422283f1056e37646df83f7064a33f40ba818301650ade36e87e50ec20ef4030873b1b6e0d6429f83a883b710d421b816b25e60ef40b1808b00c235fc6c58d7b050e076a0b5c1630d2a189c071816307b6018421b816b018206a43e28d771b3a0d1411582e703124c846c5418981c6035c122824103a6091c914416b886e038c0b1808b07b601840c4834505ce05ac6bb8d9d04560a1406392a3196505ae0b182b7046205ac95a828b1acd05ae15b83db01c606241a282e7086a0ef40b1808b00c2031c36e87e50ec21c5436383e502d635c21f2c08b00c2031c36e87e50ec21b6c3fb87690db21fd43bb83bd00420d640b283e5075216c4247922d04661f4422446c781c601846cb83590752363c24c92ad1a410ade0718189086a035c1de8163011601846558245048200bc0f08247196632d41428d4f007a08b403d86c70fca1cd415b4cb581c603740b183db00c2359c6cb921d06b200f4114807b0d861fd43ae83a9091e12640a68d209967038c06b8cab0482091c21a8061018e1b743f287610e2a32cc91691f90b6208ac0b28d7099670f6c071834505ce035c6b3921d0452495a655c0611af6359414288d184561ab20c4c43701c6035c1de81630042022c0c48d771b3a36fc11592f91b1607761928a54831310d407180d7077a058c045806103ba062412281e1116e35ac6c88d57050a08ac01e9342916f0ef40b1808b00c248640edc0c70db2076c3fa931483bb10d406880d7077a058c0458061260e031c36c87f50eee1124222873b07e235ac6db8d9107ee0fcc11591f919e649e46d9418981a2058c04580611af635fc6b282870456031c36c87f50d861cc403d82b1007200ec1238ced23e6341a0b1c3db0312058c0ee8dcf03ba1074213842d1bbe375c659855883bb1074210841f267215646598dcc82c7058c0ee81a71b5507760ee81631b9d07761a581dc8df7031c68d86da83bb058c0c4829925e6008404583db00c207743118d0b018e1b6c36e87f70fca1da43b08db90df6370c46885591966355465583591b424bfa37dc1630c464dba0eec16303124bcc045806103ba08ec68580c71b721b6c3fb876902c608ec0c492f30042022c6ae88d1086635b46d08dd6847710dc6ef41dd82c60624979802100c207746dc816326dd077604584351bae36e465a8d8706b20a3419280c717721b6c2f485ef0d3e1fdc37b87230ed205dc45b817482c7062414c806d0042022c1ed823b0df6069c1a580ff0f8a03940488097119236d46798db702c6077237dc34b0476062468a86fb257636d4979802107b6374c2ac8dd51966360c1928bb90bda373237dcd150c461bec6da4d1584760624979802101160f6c03083bd1a2a188c68580c70db61fdc3b48dc31afe) (q (ReplayFast.packedGroup 6 0x346491c8d4d01de10bc06386dd0fca1d842f4880706a20d7c6a083b90752123c24c855d1a951ace01083db00c247ec69d92391a9a03bc21780c70dba1f943b085e9100e00c41a8835f1a820ee49b542af886a4aea0edc16305d200841ed806103b602ec061816b0866157440386ad091e0d441af91fb094a350469d8d431a6a371c01f822b055e01ea0edc163012e00841ed81db0e76350a0edc2e902c648642da809707b61acc0c0803107de076c219933e8d6748642da802100c2353469d8d35250e10bc077822b0bd2201c1af8d4107724c4435b800b042d17a621985e88b6b00841ed8061086a4d6c403803106be477c6a08d3b1a8634d491c803f077203bc115807b0d861fd436c80c70842351a282c7111a61072e6cb8d7b0bda367a0b1c16305d249320b1c1630d66024c8fd83db0e61058e0b192bb02c614148fd86ad05d21a7c04983db0302043c323863b062a072c15185b50d711ab601083db0c7619140b5855d0fb6156234fc3db24564aca2dac359084e023c90c809307b6060408791fb00c2031c36d86dd0fee1f943578715056e16d468e81551a0916d604983db0302043c08091fb00c2076400a803b1a12340411582ed23f9072e04983db0302008c017921323f6187407282450b62039c2da81cb0ab116d690c80210c7619140b584b70b6a365c6b88d2b1bb208ac24c82ed148116d6030808f084e01c46c38d7326ba3662282c1630042351495d8359084e0ba40108d3b01de0f6c28285590b6a15cc6a445b587b615642af855d091e008403083bf075216d46a34505804234d41158427011e0a1c077806102d61ab20b1c2e907b6035c28291fb0302043c39282e901c6035c1ed8505030200bc06e81630a97171c10f43e5a60e4c046bd416381ae0f6c17485050302043c8fd81dd02c61ae20eec3e51a59058e1ac841d05d24864010843702d60fd403080e301ae0f6c2828181005e09148fd810f23de023406386dd0fca1d8431d8645096e484c0be83bd0dce07740b183a90b620fdc363922d046648ac0e68b9919f91416010843702d60fd420e80d101c6035c0308d3b1a8a351c6a18287011e058c03883f107e60fdc2d88d4119ce015c05a824724590ba601083db05d234fc96a809305df060408781551a190ba631183db0d2e1a542a582e925e60a642828769012e0fac1f7934724790ba62a5802107b60ba4177809707de350c018818085df0ba4311854b004205f41ed86b3012647ec0c08505021e0a5c38587211b0a024c1ed8181021e47ec010817d0bda47ba174c6231b46152c01083db00c21a7c2ae848f0fa2025c1f583ef07e200cc018835106be477c6a08d4d1a6a4a1c01f83b9085e0ec43ae875f0ec61fd43fb879f0eae1abc38c837b06f2340c010817d0bf215f46538061247234e40ec925b254e005411482ef05d2114c90647d18a960f6c34f855d091e15643118da30c7619143e891fb0fb715cc25947d1a64600840308d4d1a6a35143b485b706b2364c1d88d330ec60754114879f0e32085a34fc6230a9600841ed869f012e0fbc01891df25851a7e3118da30a9600840be83db264617a42828297269e0234982809307b6060408091fb004205ac69893171af20bb492280e90d3d1da6010933c8e9f0234922454b8a961d3c07180d7004205f41ed8d6d0866351c6eb81810bda00bc1228d868e9f188c99f854b8a96035c1ed86b30e7747ec398c181021e1c9669481551a1d1c862f686b88d6700846a1454b81c6037406b8623004205f41ed854b23f60604017810f048a4c0c0ed821f0b621acc21987210dcd1ace31186b30a95076e07180d707b606040178245021e47ec010817d0d6610cc0ed8721835634c469587118bda347a0edd303004205f437385ef03b616dc385cd3102aa345a373c0f1083a01c435ccd2b02aa3442359c0e301ae0f6c0c0802f048a4c0c01883bd01e21074010806102d610e41f683f126520234084469fa45633fa2f7cd8d0b6e35922a5c02102fa35342f792f30a9517be0108d4d052a0ef4078841d02fa34d42db85ef0a97152c21992c08bdf00840308d930dc234cc673822924e517a601092c28b370a446b24505812606040118ce887eb00841ed80e901e233e49158d4687cb055468941dd804210dc0b58435083a035c1ed81dd1a8a37646b891fb030234ac08082ed26490ade8fd8d1f01260f6c0c0810f02aa341a157c3a90477486c36141dd804205f41ec816282d706ac0d78d2f23f6352a0b1c08f077a0184084c0c726ca1b62038c061011e1ae40b2402180e203bc0788d9906960082062cd6b1b82190c31d85cb1b6a16dc645402180e203c407480ef004236646dc8dad064a295403a807182c649340b18071018a05ac084841d018600840458d99257635cc115918f14aa08cc54b4109821236620b5c16b03ba01c46dc8dcf018a107495d8071084e10b46eb87111bbd07760b580c51ac606269ad92aa818b058c062924c82eb018411581888213361c1508174818b0424062807107b60aa41a281dd05060abc173808b1ae60c1c95d8d2d1b9e08ec08381a526490abe06281dd05060f6c084824f85520d14173823580c24da20eec10905520314038817587b60d1417380611b0e025465291ff048a35cc12381d304560a149144109821205aa085c48f0ab90426038810b0116) (ReplayFast.packedGroup 6 0x33d203fc41f064a03ec0328069034e022c07683f7018e2af436c824d04a61fd46a98777009e110c1d9807e85df10dc2ae848f2432069c0458d7b19da361c6c480eb083e031c36e8d830fca0ba61ac83bb0e4d0ade12782af809601a494b424f8d2e1a5413d8417049e0c9415b82af1b32377c126850715850ade34a827b19de33f428381dd15850abe1fb8abd172209342838d9c849f1a5413d8d7b19da362c6c3850707ee2b8c0eed2c51aa1058e90c81a7011600846638cd91992332c03280f3083e0c940ec80c70db61fdc37b8723046e091c1268249197633140488055242203dc65f80b1020a060c0b840c582c6031469f81dd1a9a1a8459641dd855648ea0edc04f2325072e17681070522019419281d91656086c2a381db0e310316045816324ca188c99181cb1b6e35ac6e08db5258e0d642db81b31a4e041c06285ed1afe1d946c98d570086005435787f70ebe496499940c58c46031428381b71b7d072e31d81630c46190c2e580df01a6191c0e58d711bb64a340ee83151a560bb4598832524d107760e093268397058c0db86470c76077418a81630c46190c2e5926501be034c34b869503964ca43708241048a105c12381d3049e0adc174931283bb06cc0b1c1dd0042058c66141dd83ba0084667816382c6025414b82af04890ba61768d2d19ca0ce45c542b78dc208c415b82ef24ba0ba46b942b7856e2d9a177c5b71b9e33d4174c3f70c262d3215bcb7907b22d2a127c08b1a62378422593091baa041c15b41dd82c6025414b8245004a364c3708241048e188c04581a703ba03f412741dda646499401081dd19ad0abe07e82ae856f0d6402183f701da028c00a8d590da10abe012824f803a01f20eec021198e33646628cbb0522010c1fb80ed02db49ec05141638c8618ec0b18623267a069c6db8d6b1afe37042f685cb1b6a03142db816d1795076e3cf86eb0289058e0ed8623267a18ec01086430b96058c6678db71ad636d46e0806901fa16dc2f6824f0189058e31d86230c86172c0ed933d0c8e058c18a832503ba35c46958ddb251a0bb459841dd83b6188c99e83250c8e18ec0b183150396077415780fd00d218ec32285590aba12cc2748084855f0c940ee82b7055e2caa15bc63b0c86172c98982ed1a5234c42828d60855f034406e86970d2a2ccc1ec8b27082e1044025915e83bb00846638cc107aa337a0e5c3250c8e18ec18a8645096e072c28381dd1bc9076e311933d0c8e18ec0b183151afe36146b28d1f05da363465686430c76360c2e585ef16622d9c5bc8323063e1424281869d0bd617848a441cb96562ea41a681431a45059e323863b062a00846638cc1199e20ec0b3416382c6188c99e81db00d6191c31d81ca849f2f2c0b48a1d24ea01f20eec5ed23e1076e01086430c76331c6678cd719be0c942f685cb1ac2334a0e5c34d061a05f6948814a82eb01ac948814c82c748e43118021199236146c6842b1aca0194035816302fa031c0ba8d8682fb00846648d8d0856359403280fd00d61b743f287611b060d642f783ab07620ecc247807f003605320bac0ed19da05be025929682c7058c146828b1ad5058e2cd8d7e8043058c1a5816f055e00820b7c16300420f6c152834505fa455c0b1802107b60a941a2830725e605bc92092010ed100860b183db02fa025c01091fb030200c41f780e3251d00860be809703b605bc05d80c102c600841ed8d351a76072c69c82a1068a0914173803302ea0fba0e5c1db004234ec69a822b1a8605bc06180bb0182058c03081cb1b624a1c92d86b7077a351a0e5c16f017603040b183db049d05f60b183db03ba024c0c0802f24aa07741ed81db02c600840be82e91b62072c915922101060adc2f6824d19ed0ba60b191fb05524a3a0eec1db02de02ec060816300420f6c0308d351a7608ac0ee809523fe0a841228247068a074c91741dd804205bc05d80c102c60f6c3b4824f1a7105be0b783f503ba0bbc157c2af249907760b7809707b607740c0803107de038c17441dd82de076c0b1802100c2190c31d8d351a8634ec11582850b6a36c42e5842f0b6e4ac443092a882df058c0b781dd249e058c1ed82a5068a0bf4977816307b60a941a282fd00424b42177c34b02c507760b1816f07b60a941a282fd004234f20b7c1630c8e18ec0b781dd23f61a7c19d834706210776077816300424b220b7c16302de0a040ee91fb251d07760b180211a6a0a14964416f82de058c010817d03ba18546d841dd82de10740ee816323f60aa49a9861c82df07740b182e9054205bc046808f1b0905be010817d03b6058c0ee82e905420aa40e58db1056e17b40b78d7085d347ec947816283bb076c0108d3b1a8a34d40ee841f1a8d077611580211a8a023c0b183db00c2031c95486dd0ed234e43f282a90e2a4a241a241db82c600841ed86470c760a6c1a28347259e0c420b1c02102c64b5469f809307b60bba0b1c2e900420f6c0308163012e076c03692f307ca0abc0ee80bb018605ac219855d100e0fac356848f06a20d7c1f891fb094a350c6e383a91a8e1d748ac86b883bb025c01083db03ba37546a1818100620fbc21991e683bb025c1ed80610d6617a40c0869f0062043c1f783ed083a0fc40ee80c7011a02249158cec83bb1b643fa877703ba1ae61de84448bd300841ed80611a76))))) (q (q (q (ReplayFast.packedGroup 6 0x16720b8c08b02e108560328214814702240514239811a08e20b9c08b02e505de04581768757019c1d5409f8112027a1f0c08f07c10ea603383a88763019c1d843af80ce0eba10dc0650435085e03282168433019410c414580c605121efc08f07bd028604480a088df195423744738caa11ca238c65508e111b632a846c847b023411e467f8ca219fa341c6510d0511ae32a846a8b3f194c2cf45978ca6165a2ccc6530b311e663f687dc8f271fb43de478d8fda1e3239fc7ed0e7d1bbe3f686ee8f1f1fb43d847218ffa1c823b8c7fd0ee11c0e3fe8702802b1f9400a470f8fca1c3a3c3c7f526311aae3fa86aa8ecf1fd43e647558fea1d9a3a6c7550e991cbe3aa872e8e131d5438446f38eaa1bca3bec7a90f4d1dd63d487988ee71ea43c7476d8f521e1a3b4c7a90ee91c1e3d487068ecb1f5c3e447618fae1efa3aec7d70ee51d663eb87b28d632024358475390121f0a3a8c8090f711cee3a987d48e631d4c3d0472d8ea61df2393c79f0fa51c963fb87588e1b1fdc3864693900a1a4a391c8030d251c863fd86928e331fe4349471790021a4a38ac7ff0d2518e63f186388e231f8431c470b8fbe18e2358c7d90c71005635880148d571aac00a433f864a069c146833e875b01941d646f780da22d237ac53323891bae33791dc8173024405c40b5812202d210ec06d04390fa604b83e887db025c1f6422580da0892110c06d0441087e036821e844701b41114245812a091211fc095047d090604a824084870254121414b80d6052a0a8c06b02a1054e0358152810b01a404240b3812202ca058c091016102de04880b6829f01ac0a7414d80d60532040c069010105ee049817a82f3024c0bc417f812605fa373c3d3056d05ae0d3816a8dc3013c8b143cb80a20f2a36fc02119bd1b760108cdc8db7008466d46d980423362367c02119ad1b1e0108cd28d73008466846b58042332a359c02119911abe0108cc68d5b0084662469f8042330234ec021197d19f60108cba8bdf008466145e98042333a2f0c06b0e2d16d63eb872c8b3703dc04880b30162152e89f81d08a1301ac3c945058c1e09e2281c04b00d64a5a0bec06b036605f2225c22705610fd63bb844687df056c7f243eb836e15cc0e843e5836e15721edc79f0ea10f5683782ed1f850cee29f8afc85df1d4c3b642b7869601f2127c7f50de9077604480eb04ae010c04f4181802a1ad438c407d83ba01f4049802103620604011801b23c2335c667808f0362484c0c98183245647ec0108ccb19824a7c65d8cbf050e018c0d58041049e027c36787f70db60bbc66c424f8042091c12692b9199108de018839e83bb01f40d892130326191c1a682de818f0084666407f80c6019468e407d80fe031c6a28d4300ce109c0ee8d3b1a7e34f40108cc301f64bcc69c828d247201b4962807d1a66006c01b804b00a2092415b8ce71a82346407583fb035605b2063c24f00fe031c6c88021199e03ec9798d7f1b6e01b434b8695258a01f46ab8279009a012c93a80510492343467982371b65031e01080c7199d093e12780fb00fe01b432392c500fa0c8e02682e2856f01b40d983010295093e127832503ba0adc926431583be0c5215bc07f062a007497982b701ee02440108ccb00da1a54153831503be331413c824901622b0c0e2917710750c5615382e980da152a15bc0211996335c34b869504f632ec1268acb1586105c174424f80fe4bcc0ee806d0042332407d8d851af61a5c34a92c500fa09e4026804b24ea01446838ced1aa2360411bc419030a0fec4ca41dd80fe059c063c0ff053201b4063801d043e174c042416f836603920b3c021069a3332063c0ff248d03160ef820c80ff031403f8d4502ce05bc99e8021018e330a0b7cd35036e10dc2ac85731a921574247855f1a76351c079841f00ca08dc6a1416780fe351404780c51a7e34d490c8d3f02d634ec0328d4b250600846618069258a34cc113816702de339a03fc0c50d2a01fc6db86271ad636440ee81b7086e36e42ac85731b7a10dc2ae848f0ab2157c079841f00ca36d411bc359077619f20eecd6b1b7e141c6c88021199e4b146ab8227018e36446ab86951afe09e41248a2e83970a8c30e418980d2013c040407f818a01fc92640c781f601a404a92c5018e01f20b3c25701d647e2063c01d00964abc121407f8d2a031403f80950546090412281e104fe009400e9219034e022c0c49265018e4a5c1518095048a078412082470042331c91b929d23f1031e0109297199501fe0d386470c7601fc06f80e10c3a16c40638d711b0a06cc0db83151a56072c6ec40c780fe038406f861d019a03640d981b703ba08dc0638166846f033406c8021018e33220eec0c503ba093c0b341dd8d2a09ec323863b062a00846648d7b1aca362c68f850705da077455840c78096174c040407f818a48640d3808b004201fc66b8d711b0a01940ec8325055e36146cb8cf7049a03ac11b87230fee1b6c0638dd7084237320b1c6df018d01fe062816300fe359419282af1ace35946b986970d2a09ec20b8ceb07ee093455e407f818a058c15b82af00fd0bbe20f929480ff10dc2ae848f0ab215cc2af806524321a5c34a827b082e0bbc192807f1b3233e41268acb15860ba61ec8abc80ff01940d3808b083e01fc6778cfb01e6031c36e87e505d2) (ReplayFast.packedGroup 6 0x2242da89570742145467c891d0a6214cc4838833128610f428787970f361d7438484010d1e063a1d0c3a10a26221468e891d090a1914430451399ba0e8468e891d090a144c322869b0c0a258a66ec8b311ea349c66e891c8b6b33ac44285b5066a07344194ceb91ea35041d08ceb12c6183434d8cdd0c8a121448e4ceb91ea350467588618c121a6a2dac8f51a820e8445981211aa2258c67585131a922472289c4850a261e5c2da88609a9318043298d4906e6352c26b847299d70e8447a864519d612141b9891c9a8314ac67c891c87430e8468e891d071e258c1b58ceb92d217e42be8ceb0b2e34be3c787c69a3b23d466ec9430116023c6a08cdc99db352c23948618c0202240468860874322cc48383a119da14a468e4ced920e0e84697836b011e0224201876f0ea6354c1c18cec9aa722cc02d8d510735349e19a8d1c8743241c1b5808f0112247429283a11a5e100a1d0c08b011e1dbc8d68d26872f0e5c00f83a09aa31c042eb896c9a8f015c204835f073122ce47a88b3123a022c0478d471a4d353e32585ae9a971db43914d498a4a46dc4834d47916624744a18d418e0225b46a0851908a21e543c184d708d533e628a8d4712ae33e4296852f0f2a241c4a188330f060dbc228812908e1351e045808f1a4e250c3ca8783099e1454380896d08a211ac6a0c3731a8122ce380896d0116023c044894311661454298852b120e255c21e850f0f2e1d7420085ff1a83175c4b148b39286121c22684590a2624cc3ca86630a8e1e34265849d0c7e1c044b6868b0e0225b40a18319116534fe29e8d318a2e159a380c7011a331fa496547018e02258c90289691a0317e467547718f021ebc2cb863508d5144e045808f089a11644a189330a8e144a380c7011a021fa496b8d1912ae33e43b889071a6234ce302869a9a63022c0478d3112860e3c69947718c0a1dc428d89428ee334043f492d71a32255c67c87710e02023c0448d2f08060dac698869a9a77081c1714d318116023c322848b1a6134ce66e891c9a3334043f492d71a3134c648e8d2799ba250a68cc08b011e346428b89429a03340447a86591a4e255c26d91269a5b19dc25b4d018cb2340469389570e02196489384d1098a2474499838b1a5311642444d278e02349c6968d311a520e2c2464d318cb23402697c5fb12d134b62958d29923a13643414d278cb223d4893870109721354264891d126614ac691c459090d1c0638089429a270e3c2d747018e02147428c8d228e03048404580891a261a3c380818f1a4d1c0638087431a261a3c045808d1286023c8d685110c6e234e19688d29a2734a46898d2b90660ccc4694d2992860484328808b011e022438c8723235a1c1c66e818f1a45349e4198d139286048409a891d09b2344a691c833026a2472690c7830e8d347e38387229a3b04d44194d199286143e29e850e99cf339c3d24d178eda34563f891269a27022c0478cdd08a21e54688c78308d9343e39287789a1b1fa48934d0b8f461e943c08d098fd611b431891269a0f0e3c98f41338266122a682c58b0b1200d266ec51919b9340e3f5912c9a0312e48934cff83e633f609a82e299f717dc34d4cf98116023c28a852b1286337448e4cf78e861c0267ac71f224d33ce315869299df078411f4ced92d2258c675c08f011a3392430c26103ee2182673c7eb224d33962be85f499bf0b1c19c832e99bb11442884cdb80ca1d8c935920924e2002c10b4cd981224d7a66bc0570165334e65b880706be459a668ccd3034a3342669ccd31f1e06b480c4cd38356069c0d78f9299a306a40d38fce999f4a2c3af4ccd81e203a40778f1084770eac11d807a9997012c0594cc9822a1422663c1b9022a05e2662c60f0831330e02e820d006604d41cf4cc1823605e265fc0fd197701448b04cb9841a0b3416f4cb581da01141ff80a29967013c1e780809963188434d4caf8116019414881a7241532b66568423085a444a656d11f08424452655c5910c9d09be1a680ff2422066c029827304de02cc5938a4087df32ac0aa83ee99573d040ac8f80995314cc34d4ca7a5f60ea2652c08d051a485a651c52d08210f561ea90d09733483c10a4b8b85960b725b3c4251e5d2d2e365872d08912cc60e0814a965b00648b5416f80d605ba593c5310d352ac619281a702e120160e18804948304e408882dc91a3139422c8740916f0d4c1d448b5891e053241dc6170e761c6a404c3610739201615491769007070c2ae48018b46193a3ffc3ff014109d613a869a8ffb1d0c38c47fb80660e6a3fac7870dc61b0c97d87f48ff3168c10647f7a30208323fac07b000e0ea23f6c49902891f9625281508e6703bc39947e3a53601ea3eec7dd02951f86027916a87eb1e1c1fa47df86a60eaa399c24d05061ccc11c47dd822e0b7a3ecc5ab07390d861b183610c9d1f5e02a8275081e02d23eac1a90f0d1f4e30380b48fa301348b547cd8e461df42b247bf850a089c075804304ae1efa3e4c3130299166e029819b0b350c4e33b830c86170c2c32083128f87499c1d547bf8112492a0b6c08902d91ef603291f487c701941f14071884e01c211ac28504691ade03386b68f73023497547b381e23772052c29101491ec603392a68f5314cc8c847a788424a923d0c08922b91e7e010883a80f7018403d459d8ca6)) (q (ReplayFast.packedGroup 6 0xcb23fec5150ca21ff26efc651067244d26eec34d1b8236b418e88df109e08cc42c80d3019202440498ddd1bbe0b6c41a81d10a5614b448f89090252027475e4dc19b5a0c7446f8247123200641a6834922da37047198ddd1dda377a719c0d50056087404a80931f163fdc7fe90011c660bb47814dc1803245b41a4834d109e0354015821d012a37047238f0d1e5e3c7c729822d20b13cbe40e8f2182d2215278fc229044e3992786c0d50056087404a901f205a3ba47208f038456210a723c69b003200ac1238e469de7024404a8f03030a3d626e0c349069a091c04883251de63bb46e04ef384a609247864eed8d3600640158e478c0a083247fc82902d223fa6eec0910126094c1248eec9b833bcc12690389a1308cc69b4d03812e024420b49538afa166248cc0d501a6025c1a2807c90b3370441a484f839a032400c916b01aa00ac10e8331012e02440498d031e3e14d40d08ddd069a0d24090813500fa1a6c2fb860b109e342445488591c8e254a427c0d500560874427889d1232391e0fb8e469a13147c6844d0381aa00ac10e83310ca2180c7908d030a663cb41a48f2f09a23ce638a8f338fd61a0a797c097012a22a449e8da512b1340e79086030662194404880930342048409a8f2d1a1222a426c8d030e29342632884d10e461c543b68d089e5b194444e89170e3e454a790c091012614542928521034204d448b4f1f8662194404880931132240c8a987eb1e221c5428a851f034204d447d4f118bfa2422723c0951bbe3ba419290231c8e08ac81c4ee9a05e3e54176901e9c630f642854e2988a211b26f2cde502b20bb47ab4de59c0e05647b64dd18cd646ea4b3c44f098211b246fcdad11be37444b3883902d2253a6f1c5270cd6050c2608129093a46a42364dd78052006409c4967917e03540158967043a377404880950d32375c97188909baf253c29a890b012e02541a489731b4b08cc1ec8de32141259e6eb88911b4a1a6428a85330a6a14bc492890b129e257c32a84511bca385c09084d305c611ac325836b06ea16bc4b34e1788a2134c2364de58c060cc46a54de39f620bb482e4da59bae224419880970122024c0d08349039a048403e895f026a1a6c49285f70caa147c2698da5129d37862be823307b217d26efc091012a024c7748fed049a3fba6eec09101260b6c0d04dd7812202541a682769ba302540498dd71ba225cc11983492001376e71982291fed375e6eb88909bb30bb470b82291f11375e0488095069a374a6eac5c10c9d34de04a8093065a34dc3fe4dd38c1209ea3a4c7650e91374619c88be9b9f027447f4dcd8e2e1d642cb4dcb867222926e3c20704f9371617a87f30cfd370e19887429b8305a44a34dbd8cbe36f26dfcf6d030a3c8235dc6bb101936f617a91270fe71afc3f94db98bfa22e26dbc53d0a1936d644e84d1115136ce04a80932026427419290d29b631af42364daf8cde1a2a6d6c02901a6052a6d5c799101936962288d119a221c526d1cd4b08d536863288cf49b3f0a7c0f3821e9b3b36640ef85cd0419366614c8d8c9b2f015c05a4d95950a29bc1b88a609b2317f43098721101635ea3a1c5fd04661c643a1832683df07b40f7864e9b1f023414192d89b1b077c10f4d8b8ae6156a6c4c42b06b216dc1d84d87811e10a43c34d85852206bc9384d83845207540fd4d8187e60ffc78f4d7f837605e26bdc6610d4935e607f8d77836a03926b9c0ff1ae306dc0724d6fa1be0f0c8764d6da28a19fa6b5c06b0969359e2be859c920b359c47083731209359e1ba836f11e135961fb83f31d950fbe1f78d6502aa056c7f585ed1f6535966b281591e7217b47a24d659eba17b47c34d639da6056475d4d61a58a0b8a6afd2db0a19357607b8ed096cf2d9c799842b1e59356601c83f70141355e28383de8dab093436a4d55878e0f0c7eb4b67883e2d9a36ac09f0daa4b926a9c3d91de135460d2810702e135263be87229a83025415080e49a570a9410e4d278206041c75e4d1d8c1202d2685ce310bda38a267cc05d006933ae2c686750c9d337615e860f014e09ea4b6c5af0c16183405c4969837204540a949638a3e342c2b2495784e603e405a4615833a1a6a2a4c5490c2a1a8a4a1c339225a24ce89986a6923b44c435148f58a7e1a4425d91ca91a715ec2cc4885889e12ec23647518ea21eb2316c44f0c5920ce2bd920c8f571a4425d853f257a1c062b3877d102118b625d92bd08da16d63c1880c8a2714ac34d43a18a5612120c7c969031e234c38380890a2620cc045818c831f234c2da891d0caa063c4b48722831f16d448e83a10d1e234c28988330e0225b40458089097218b44ab84eb126604a4227818f236a11b2316c68f11a6144c419808b011218b4094818e8c5b1c243d587050f061bbc25c88d30a2620cc380896d0ace15b429f893309da23d409484730786057a2dac8d30a2620cc380896d01160224316868f0b6a12e427884e712ae24cc29f91d7031a1c0c3d145b58c5a22142da89628c5b234c4b487230e9618b2469c513106614744a1462d92d2022c046862d11a525a62898d2a920f043c0bc45138a260e861d087010bba25b2459c63b0d3522161d087010bb625b22dac5f912d1144e4a1808b011e12e40e689570a2e14f42878401a5ae1e8c2b343a19166048447a808b011e) (q (ReplayFast.packedGroup 6 0x385a275c0d30192060c0e8425f810e22940e6882302d2097c436431f89d636ba12ac087063e15b42f382551052208a1eec65d07b920b62968864905322940b4825f812a024c7ff8233117109566d68919010e0c7c2b685e704be20a441682550a2624f212ac65101aa024404a802b012614740b482c706623ffc7778f8d04aa1a4c3a6832905da08747fc482d863e15b46d680870bce097c41482c7066219440488019012617dc416851d02d21a4c69b8eef1f1a1d341268253065240247f882ed1b3a3fe2416cdad010e0c7c2b6825f0bce20a400c893d105a138c277892911d6461c0a18fc11c420ef47e2482d812220b46d984e1099a23ac49484591b961d046e78f14905b03540698344905320bc416852b109e197c198865110ca20a428d886290571fa433f425f863e15b404385e704be20ac3288859118a20f4294886511f520f6163883c918b08cc2fe82c7066202440148019012a149c69b8f05030a04e47ad4859863e15b404385e704be20ac048809310ca242404e88591ddd22be09c82de905720ac4578865105122be16386510a4a20d441ec3391b85097e043831f0ada179c04b8095118a14b441e823304be20b4457882884bf0b1c32882330bfa14541988dc30d2634dc19b872f04be23fa41ec31f0ada021c2f388c50a5a242442c883c918b1454417893d02d2256416383310bfa34222f3c81d039a025c04a85e70a6a240c49e8959046622be1ec909891031c44421c76d08d5179e0e689171152197c0488093034204848ec893c8adb0c7c04385e7108615b41988651103a20b428b91530fd21c84427c5fd106915b604388430ada213c28f85171225213e2af83311102134442748819e5a17f448f484f8662194404b8091225a1fa439085f70c063c442f2c535082d15b6043882b0a3e13442f2876d0efa2204268851f012e02442b6882d08a211ac1b58413109e20a2440c82b0a3e13442f2876d0d3220ac28f855f012e0244416853708a211ac1b5841490ab180c78848438abe0cc43288db9104620746da889d0a3e1c8c3b6877d0a3e025c048856d108614d444c88a508a2213c23548438a3e024404981a10242385c45245e78306157c3fe425f869e0274155825e8bcb0cc432887f10e4644b46dc431f810e2464436831f10f22324410852706660b1c32f85e50bce21e443a8843118920f604b809101263bbc41e900e8bcf220429383330a5a33ec45745e58ca2025c04a84d1224e1fa43908855263a222c2f285e72131232632f81cd11022154268851f012e024404991270fd21fc43c0877d08da11ac090856d034214d443a884f87fe0fcc78c431f90da021c6d6831f0a6614ac3fe431f90fa025c0488093063e20840b48eef201e3e340a1887b08b21ff4271901309c221cc3a08875107b0fdc80847fd81a603240e8431f8122024c38f408792320c7446f80870ffa097443680d5005608741a6831f1042213c41e8097003200ac049869b10fa05a4432860510ea222c10683d91ff63fcc113900a918b0ccc29388af90fa05a4328885c90cb181c681484f90420ccc32f86510a2a213c43c853110fa21d40b4884310bb1a4c3a69262909f208426c85151a2e04a4427485588a221f218fc86d0cbe19440e6881d110221e428f84d1224e1fa43f8878125ae1df41a4856d10ba0c7c42a872090bb147c04880930342048470b887c863f025c048853510ea21f44458451227611ac18f8d8090ab17dc34d8535108621d2427ce2910f9210e2fd888a9063024404a860d1b8d209627784848ffb021c437825d8122025415f8dd283f31a6413d4087863a237c48c8dad01aa00ac0438893043a07e40e688cb0ffa20743f4825d118920760488093102b14cc38fc135034109763c0865f012e024404987fd0a3e13443f8877d119211448ec846b024206841a485350ada230c1f983ff1b023b941768efe83f309743288825066a07e446585230e3e1ff632f867e8bd719cc259425d8bfa23620fcc82504ba375c46281f911910f7625f8cf483f307e434d852d1186027404b809111b204a41ec8ece84bb14ac464869b03f3211c12380970122006401586050c0e2364467820d118607dc04e83d91de907d629584e31a45026e39392d8810f0c7446f8dad109e37046ee80870136207400c834d069245b47908e328137025406a802b043a034c064809101360b6c0fa834d06920744719852d10b223fc0fc809d1de637b41158ef883f3025c04a88231b4a20b204dc1f901aa00ac10e80c90032025480f834d205a08ac04d8e4083f30354015821d012a07d40fc8e53045a0d3482c41f9812a0d3478f41f581922cb204dc5d90101021e6ee8dc11b5a0c7446f884f01aa00ac10e82470192006404a8093041a1ff4043885d106222bc2f5916b127e05a46ed4087812a025c123802b0032083406a821d0122021c049825d103a210c40a88650bd607e40fa885502d23bac7c58ff72006026c09f813d07ba00548038293085649c22f5c09506923ba212ec601012a025c34c8331012607dc7f69031206a21642f585990f6e1cbc12e82ab0c4d1ff66ee8dc11b5a0c7446f884f0ca218443fe9135048e00ac00c820d01aa0874064809501260cdc72381f7106222bc8b5893f02d237647fb4e478032188c8b68f0c8ffb0cc440e884310ba0b1c30087fd1e42) (ReplayFast.packedGroup 6 0x236437484f309ce0e9c44a882911cd0e9e46c86e909ce1a24034889f1052174445883a71d0920a60a188d90d1201ac0348e208dd3237c41488d90bba009c00b86e90bae0e74344889b109201a4426895910b5226e2eb85d1004e005c1ce8069113622ac4af82131d063a141da88f292bf01a444a895986e63a0a414c8d912b220a244dc89b1099256637488df0bae23643448027002e13b41ce893f112a212410985d111e5251e09f813d242924fe1de83c321b1237e46c86890dd2237c24784ed127e251c0368027002e41ac2eb839c928f03c406c80cb00da01ac1e1803f1f4241b40aa842106a63d441d481d103361d7c0c18efb25161ffa4a2c6c324360ea249fc06d00d2395249ecccf014124b601380170b4e0e7246fc8df01ba03642aa492991d624960348eb7077a447248fc44f08d5236618e88d8923719c418c88be923301b40348e5b1227409c1169064921f01b403483bb078e396a455c8ab04262582485c227045239f2484d30f0561240e481892b09ba239a481c4c7099623b247fc06b08b212ca44dc91b0426226a374c31d0dd123ee45389550426215a44fc851113e084c2e889308dd301a44758e8d0dd223ac03584b521e6439c7e483bf092a177447348ef9262227c109885091b3037406c806b11b223ec0ac88ef1f9123ee06e80d921e623be6d7855a91b3037406c80691b5e156c74646e991d623620a2c21b0dd20512475c0dd01b21562472c1551f89237e036831d20e9236634490ee91ab1a6c29985350731233e06c80cb004e005c0e88533026a1a6c17282df0b52193465c848b0c1e0e6a464c22b045240da462cd4f05b922fe036806b05960c4245cc3cf010922a614287bc8d6f1adc10b48a186a60edc1d4489d83aa1f8e14982168103110c3f1877a8097012c040476b8eb61daa449c0d1019e1872448c4090dab0d7c1f4417183d60872001c325049a22440b88003001e1b52448c6fd24621ca436987b9000a027a445c50702ed1b5614186d4910f0694083814490fb018c0d692d890f7117c1b3c3670c9d20ee0d58144810303d4040409b80ce16dc04785ed03b2026c41d82168137026c11c872b0e76185a04dc2ad0136185a3cbc7650f2d21e6036821f0056039243ac7e90f5e165a437c45910db19dc32748398bfe20e242ac04d230d213e1b988478afa165a41cc3710b2d20d60da8d4088cf18d4233859c8c5b147c31647698ed21ed2416c67709592086167812f05c5205628b853d0a151ff630780af04f51c7e0c891b508e108de00d82368bcf015c05c425f82420b9212ac6130b79035e82d906f0bda41da069c25d005b021c016886f112636b406a80190056087442380d7042623542e688cf041a07dc7cc889301aa034c17683452081035e43780970122006404a802b20b63bec837824d04a641848108625041a16ac20a907120d60fcc461402d810e36b412f802d039a095418f85e710f61c7c34580d711151c7e41080970052006404984f1027221e422781290286378c79b8f410a0e21f206bc0d701aa034c33688870c3a0d14309833921ad179e04381cd01aa034c04a85e7106a08cc1a283392129179e043831f01ae034c04985e702d2157480a871f0466151c49b471f812a024c7ff45e7810e0ce42f38233128d179e06a80d3012a0d1484a44eb8a4e04a44b34255805a073412a8087112220e441680910126242c04e871f129d00b612a802d010e097c16384eb0bce253c448809101261ff440a88388ffb242c0488093013a1c7e0b48eee8bcf257c4b9894f0a2e22442fe82330a62253c1988091012634dc0b4871f107113ae12a802d12be097c492889112e60f5628f8655107900b60438091005a006442783d50ffa21b44508daf10ca12e427583990bce245c477893d12061464228836f08d63c5c3bf91ad0a160fdc86e45e7810e2284432884f07aa1ff4436802d003236bc275839910aa0cc443c88730bce21d242ac0871142219442783d50ffa21b401680191b5e13ac1cc84b9123222a442a85e710ea3c4444e485590e6215444e48a990f2239448988fb10aa10f428b85650f4636a439048a583ee167a450c087109e0f543fe886d123221ec496890f06622154269889c90ab17dc8a78854913b147c32a882e90db035c0698091012a024c375887b0aaa3c7480a909f064a093486a834b21690f5606980c907aa0742411c1691ffd0f5643685350a661454043882304be17441ea48998bf637821eacdad01aa034c04b834507aa226444e887d1b96244c4a283310caa364244ec3d90a7a240a44cc9590a7a251a436c91910da1a6a44bc57b0ca64522436c08701aa034c3128345069d21962768dae90b3216477383f31dc121661fb83fb1fa913ae29a84ea909f123c12f808701ae03540698555068a213c19c90d4909f14fc2a3893c90470354015821c89d7025c04884eb0792104a275c097012200b400c85d7073a104a12fc255010e22fc12f84eb114915b632682de89d7024404984eb104620542b6482f9a92159a2b6c4eb104622a428b886d1b720cc40488093113a19542b688a1105e06840908d4b110920be45488a10a76227422886550a6a22648a688b89053177427b456d913a22a401680191b5e13b444b856d0a6a22641cc85e7887a0dbc86e456d8caa145c6dc83310122024c0d081211a96)))) (q (q (ReplayFast.packedGroup 6 0xed47508b2d890225864758398920b15cc21d48eb920a23aa496d3590d65026e2108069125a39a4145861f11e618947518e9b013639d2496c0db004a182411f4905890224b22dcc0dd00d2009c40385a18dce1b3a251cead07f637e224fc06908de3aa41ad80270046128c23b849f08c5128e237806908763aa41ad83b3094515be28c8e28894701a4742856f0d8e037406c855d09c6128c34d82db05ae392c32785a100d224b474c806d1cb6189473b8607044e24146ca446f887611bc1dc83c30ae64462237c35b087600841d980270046005c2378481073a0e6409c860b229d11be23783bd0ae6442a237c573222110ee21d8db908760e9c4ad85b912aa11bc25c865b224e1fc4378815e8b7311bc1d3835b07664d3421d8b2d1b7201a42dc891d9d0624061da8e888b7310ec1ad846f1b720e9c4b083b309fe11fc2dc80690b9a254442b82db1c9207dc430887e8b7311bc1d3835b087625841d984ff08fe1734480446f965a10ec1ad80dd01b211bc48e83bd077e16e44aa88ff0ab601b46e390f28b7301b42dc908a923b11bc596843b01ba03640368069197a3adc73085b912aa23fc2ad45b9874e256c2dc85b7114f449c48e87e688df2cb421d83a712b601a448a84d51a9611bc24bce9f076a3ac2237c06d08760e9c4ad891509aa01a46a58e6100d638b4596836b0d061fa43f38781226211bc2268631092e24ac2598677114e1a9a6a5c43b074e256c48a84d5165a0ecc1de8dc10fb201b46a54dc1877236ce1de910e965b10ec1d3895b00d236cc6e0891509aa2cb46e5cdcb1d4d37066e0835b1bae11fc6d9843b12c201a474c8dd9120325441b891b71201376623f8d329baf01a46eb8cbd1d4d375e6d98cbd1b9744241e191169b6710ec1ad80691b9612044878cbd1b65373e06c80cb03a2060c0cd87bf1e55372e1d3895b00d2245426a8dcb1b66243a6e5c3b32699371e16d8d4b9a96215a65ec43b074e32f26d9cea721ca0b6c6d9881a921f01b4843890f2109206e82683c720950d6e40d835b00d2382c6e0c43b1b71206e1ad80691c163ddc1e38f790ae63dea1adc35b0876206c6dcc07910ad229e17688a69b6708a442b481b86b60efc1de881a9b4b037406c855c90373e142b98f8286b701a4709881b06b60e9a40dcdb300d2384c21d881b06b632f6270895a9037123c034869d0766384424f84a3103607d42b78da4903701a40368e0100d637f465e8e050766017c40d895b1c1e226c2108dc71b9636e470a8dc10b62188c701806900da380442b85df044e16ac6ff4dc1903637044aa4dcb80d203cc1a68e029b8f01ac0348dfd03560d247034dc180d20bc40368e0100d637f465e869d00be36e40088e15058a37526d9c0691c260ecc1ad83a7120613f4708435b80d236ca178c06900da380414982851c2a188c7014011a4e249ac1d8801106ba0d6c92282f11b6936e62db829324e249ac1d8801106ba0d6c92282f105d636d689386b10fcd36ce2b98dad9c220eec7074da59c1e226c496869a8877157c21d4d378ab212d2681c57d0bf216622b5c6490c7a12ca21dc56b087523ae0118017229e04e221dc069087623ac75949478c4a1a6a492c28500be4b649048947042915ae21d83b31a0624942b58d371b4a0ee41d3934d1b530364065806d20fe07441a6819b030642fc3df8f249b4b037406c8559223134de4928d03087634dc1dc8d8185b6412a69bc9250ad60ecc1d3934d0876411c49282db1a0515ae21d8d37077e15ac6c04d918af6165a6c0cd37077e2494681843b074e01b416d88671a974144114908a9a6f137421d911691ff19cc47f492588763ddc21d83b312c2009c00b802507720efc7b98f83124a11f469b839b1a963d348b2820c9a9701b47aa8229074e219c2b5c6830fe21df42b54d3780da3d541d3838f0b563d34114886710961a0c290919a924b0efc1d983b91ee601b47aa83a70fb23d3411489249a0710ec7b4843b1a0610ec87680dd01b20efc2ac90e69a070ecc1d384ff0902258e8718929877243723ecc027002e1f62492c86712c6213221dc3b3074e01a4494843b1d0a0f1c49f90e5124a4d347b34925925201a421d8e8500d610fe0aa8fc0887710ec68183c707660e9c06e80d909fa156c492443b9a060f0c494843b087e0ecc2478d3712c20364065806d00d6009c00b81d1032606741a48d330d36181c1cd8fd120fa352687b80a5203534de68183c3078e24a41d98961074e0364065806b03a235240aa8fdf1fa213fc23a8d369a9324a468183c701b2032c0e883b312c20e9c44d8f7b1ef2127c27f8d379a6e14cc6a0c5a70d3534de4b080d90196009c00b81d10a66122c68bc69b0c0e0e6a684c6590d45340e494806911d63aa267dc60f015e106a596c3b3165924a61da83bd01ba036403489290ab23a8267ac533263d23ce06e802711e5257e1ac83de92530ecc4af8929165b0e9c27f4929877624a24afc3bb12c2257c494496181ba036403485590db9257e1d988df12b3009c00b86070b4e0e6a479c60707d1237e23e869a91b324fc74248cf84263e8211dc013000a08ea452c601114922c61e18fd0874f246c1d348ab80d23a0a44dc89b113f0ef41e18f6e913701a470583b51c111ba628b9284874f0e9c46c86e909e61a2401088ce905304d40e843a791b21a2403680691caa) (q (ReplayFast.packedGroup 6 0x1f4c752806900d6389c1a48e93035601b472d834d1cee0a14176862101e6226c92280a5011238e40ca8df4913701a406e80d90846156475447d380d2124c75381cd0c4301b40348e5b00d6389c06c80cb00460fac754834d069239dc7498ea501e6108c05281791c71124e034806b02ae389a0a0c06900d6389c24781411d4e124c6d28ea88747009c00b852b1a9505060348ea5074601ac7138e850d8e050c0a085750ae63aa4344869b0c12108c03680691cb61f4c44d8285052639dc3108eaa9137247403680691cb6036c02f802524e24a8444d8902923b036c0348025011a240e11f8e6a8fa7032c034801701da1f4c6fa489b83b20a2c1d9821b0b6218142ef43a58c92122a1d1c0691d0a123c03483b312063a9c18e84fc83fb13fc27e853108b2122a04dc3a503fa01a404d891d1d09026e1d281fd11360e8c06c809b019607441d9813522f11e7e6fc83b51be50d6e73a83b51cf5026e1d281fd06b60364035806900be157c4928b2d01361b1c74c8e271c161a6c0d68ea50b36108c6fa808901da0ffc3128e77050a0fd204dcb2d00d601a43cf8d811c4a06b434d809b1d3936061a983b50f3e10b459680d900d2017c44d8963035a126434d859b1bf2189473d8d4925f60ec42db861f1d693526044828501d61b8a596c023002e14ac29781391135258e03580691c4a25861da8e2a913701a444d8e0e8f3f14e406e80d900d601a401380230c8a18ec34f880723be12dc24c879f124d24961d281fd00da01a424fce5b08df39641da8e5e874b01b41d2849f078611bc8424733a2a214d4245446f8e66127c1e183a507463ddc010869b0aea11ba454c673096d1cce24f83c3074a22a47bb873303aa3602454c49f078607f44b14733893e0f0c1d28625218608ac399481984ae028a399c0db0196005c01286070c12187c479823f016a444c88d90a90e663ca224fc3a5004207f41d1835b21b23dbc24f85750d3601b483e8625217a08ac036907d01b6032c00b80250c4a181c304861f11e642f411f80b5221a44148538f2303b21cce2f68732893f441c344842301e20ecc27e848f00da41f40358fd101b2032c0e88349032635221d2c49f00f20ef41dc835b03fa01ac7ea8f7309320e94428449f877a0ee40fe89631ee636a416d9046874b0d6c1de83b903fa01ac7ea81ad00da41fc86e842d0746017c011801709c604e416d9047045214bc010869b0326066c312901d1e4a333485f808b04ae0a148fc41fd87460ecc00b802703fa0e6c2d380690732120434e88de85e316ac17141fd90320e8c1ad8539076601ac0fe84810d1213ec17886450c7612da178c3b30746127c0fec1fd0a5a01a434e83b31b8107f617880690d3a0d6c0fe842d10320e8c03588a91e8606b41d28ed1081a243e207869a874b01a434e83b307e20e947b086250d3611f48bc43a581d200e40368f5500be005c012822b050a0e940b68f4d048e16ac10648a980d2383a178c35b03fa10b440c83a307660ef4454838f05e2157c8bc42f180d2243c178806b1bfa06b434e83f100be0fd40768de7081a34ca487c089011e379c2048e0c91530e8c1d98027002e0e7423e80690d3a37020fec81907660e8c1ad8069004e005c36388a91eee07f42af917908fa34cc68b41fd80d2382c492806b1e7e06b421180f100da3d4c1d9805f004e005c48792710dc61c3c39681fd07360fc422341fd8b2616ac7a5803d045207540fe492580da3d4c14282931ebe188c7be490f81ba02240478ecd11223dd2454c0690d8e0e8c1d98027002e2cb243ec06b1037192431e84b690330e8c0348819090238147b383bd1ed1206603480c707460ecc40d88191ed1206e40d83b300d2031c1d183bd1032381240dc069018e0e8c1d98f671033009c00b89608b73193432084b68877197489343a3874616e421d846f81b2032c0ce81d08877008c00b852f0a5604e21d1c35b0a7235ac036806b00d210ec23785b90746206c21688a91cfa3ac47168e6101e60a1424c881905b621f4727920903aa089c10a82ed06923a5a454c5391ad60ecc2bb8902903701a429c8d6b00d63a947538e270ac6124c2bb892a874711bc29c8d6b00d60e8c487881b078e3f7486184931b71206e4878539218a0b6c40d85771b9d0e8e23785391ad601b4035842d077e0ef48458fe721920b6c0d6849901de08ac828881900e6075445483a3124936e611588509b5b03740138807197b0d2403e48eb8766240a2dcc5b911d63de41e38f7691d70efc1de8f828b7301a46d68e0a88df32f423783bf077a43b2237d0e5078e438a21dc5b9128d0d6e1d9835b087611bc4758dc7077a0ee41df8ddb1b72443a6edc8eb1b8e11bc1df83b9077a00841d98dc1221d371e1ad843b08de23ac0358dc7078e05647ee4dc780420ecc88b83c31b8e44226ecc28b24fd2416155822b123123ae237843b06b60ecc03488eb120a37647538ea50782371c74c4dd980d223ac48283b31bb23ac41da8dc71d3d376603488eb120a0ecc1dd83b71b8e3a726ebc6c12595371e6dc8dc192b21a6a6dcc027002e120c6a5c52d073132f60348e851d160eec74443a5850a075412b816d01460e9436892a1042d241606e80d900d6191431d84b30ab923ae0348eb71d520eec759449f890223aa237c46f06b60ecc0348027002e127c48286dd1d66) (ReplayFast.packedGroup 6 0x91407188069b73037c0708db89bb7184c6424dcf870e2cb2672c5f919c9371e31791269b8311c46dfc76d0f6936e61228033100d36b66a0880c9b53050c8d94da58a7a14fc61d4d9b898a136c5ee481588a220526bcc451102a19646bc4d8ba2ea193a6c4c4610c9d31b62a38c6c9b0b326c29e8c8e9b0703cc0844d6f9ade3a2a6c0c12923b135e68d5867e9acf10d43134d4da3321a0a360c6c1224d352e29f85669a930e2420d4d458726350e10485ae9a831fac9654d39857e189a69bc7211a3134d62be8d1d8cb2451a68bcd9b04fd345600888269a1f00444714cfb899e134425d8bee8e3f149c38f408181e20202001c2870005250e3328942994b069c6524cd5886a201a665c0fb0109166e34a859a91fb03cc15a407181e201c211ac0ef046923ae2fc88ea90eb0ccc43a481980862062445c1a91115213e2fc884e904b00f46c147ff81da1ffa3dcc29b1af11ec60db8d8a8a1f145c287428d851a1ee2147c28f0f6115a628b85688f3f14ac41241e983d223f20dec41f0f3d065e0de8196965b14d467d4ab1836605324b1c5f91acd221628f88848f4303a43d04021804245fa0c7c08b011e35146a1808d1a724bcc69a935b1a9a190c31d818e837705fc018921301c2201c0dd807c9257036c035802701ba201c036928f00f92476205826d123a02d400e801f047e038c1f449258b6e08ea48ec0cf01a208fc01983e8923310dc15180e4831f16dc2e5818e8d7b1af4897491589de15da489c1df0439243e278868a920b0dac1d0490389ca1212480c1f70c02234a38ec1f70c0208bc46987af0e3923f617c822091e7077c11046b78c9a0c4211dc23b0d6d070e21b81c30ab1239628c88e491d70dd46b348e58a4e14944ef48d59b7e405a45cc52b090d22ae1ba837314bd229e62e8375186d226e0ea8291042903d607a8cca91230784106487b81da10940b648758a3a47523f1c58f00691efe32c88a68f3f0d541f983de8927244c11584928ee703ec45c4197886615620bcc19702f11c3e165887a8c43043417d814a892f0a6410f446f80ae02c221fc3c107fe0114076842106a610fc450875f24d61c943bd837909a6110a21fc3c107fe011407684c1098e0de4687844287d7130426384cd18a90e8e2ff85968733196c2bd88750cfd0bae1758915098a2432175c4d1097e24aa12fc5ff228d01de2db87e2802301ac03b801104be0bac1df83bd1fcd0bae03580690d3e0ecc71683b71c4a256421f83a30d35097e035806900221a7c12f807707660364065806d004e005c1f583991c360744175834d0306387c8bc889b08fa386434d87bf0b4e240c6f4439980d601a434f83b3004e005c237839905d511be24b846f00d601a434f890f05d5125e06c80cb0ee511be1d983bd00d601a434f80d9019601b41758fa71dce226c0e889471f3a060c3df8fb887d7004403b83b30c420bae035896307720ef47ea409b8a62122a008c09b02aa01a403b870f07d6026c12f88910ae60bac2ba8dad0d3623cc00842eb9d42017e1da8eb28023026c03b825f07d61c3c46a88910aea048445586891b5a0ecc34d80110c8219cc17185a90bbd004603b842d035a1c3c237806900be18941ad828511ca1e7c04480eb1a924bec30f80770e1e11bc0d6809b020610b412f83eb112222ac247924505d615cc43e80690d1212e4036805f092e172c2db8d8912d6335400848e58196005c68e48d5912215d46d691b691571a246d683b300d213ec295857311560ed47508499236e249c1da80dd019601a4013801711fa0fa474d83f70a0e1e7c71b88b1832a02ca455c57301ba0364034802700463acc74e8499124e46dc47e83e91d5a141c1fd8e3b0f3e06540bc48918d120ecc27e812107660364065868909fe116424587d98a6607423e9c51908a211aa387c3b307d6097c38780d90196009c00b8dad03a21f4c1ccc399073611f46a047d39b5a14d46e0470f8766188612f83a312b236b434d44979d6a0ed4751446f80da01a423743eb813605541f5443f91d6037406c806b1a6d0fae04d815700d201dc24b80690db60ecc06c80cb004e005c1f581d111aa0ecc4ac43eb87660e8c4ac80690db61a6a12fc09b00d2097c1f5815502ae3a2a1f5c25f00ee01ac0348e21077e3f1a12fc09b00d201dc035825f1c420ef4472425f8136055412f806900ee2404455425f8136097c00b83b3004e16ac1cd87d908fa00941f5860f04190fae03480c70d35050687a90eb0bda427a03bc09b00d6050421f8077013605040aa806b02b63f7a03bc3b30fa6026c0a0834d00d21b1c035889b0c42055403b8fdd1f6e3e6c1a48fcb07d63b8c4828891032a04147c843eb80d601b40aa8fa50076032c02f808904ae22c40c183eb1b063f8438784231b0922c612b88b10da21c3c6c1489180d601b47d2828500d21b1c7ee80cb00be005c482819511223e4437e92310116069c39b8163083e0ac47ed8247081202d2482c0d90196005c0e880b30aea243a448c06b00da3e9414280dd01b6017c0128183032a3e4404581a715623ebc448823f1fb6091c20f91f89207103c1cd48b184ae027a44dc027002e1f642d5847d1a2d1f4e0a0809b02aa01ac4588fdc8ee714d40e8449b8cba126c3b98d148c43241448c8493845240f20a0c06901363a140a0806909263a9c0358e270206))) (q (ReplayFast.packedGroup 6 0x454e25384a10c9d45365128a231bbe28e2876d0ed1b3544d658b853d161d445689a9114a2930b4c01a4849802221228a2c4d909be2f8288cc13522753f6e29f8c689b4b369488c4d9b9b363f6c62a513b90420b8c1668034a26b08b41138e54a26704d4172511d840e09fa88bc0af0bc93f3688b8fcca23330f42a38c46a22f055474b4fe589a63f9288ad061119239ca889c19f0d3544465d38bbb17362f0c7dc8b8ea21b2dac5a78b5716863ee45b9510b8ce24422089c1110226193a854c65921514426169830c998b14d466244cf822e12ca21ec43d099d441654f82131931382e28d8e0a899f0dbc267910e9b5b36b468450e789b2439a87ac017004e01a41cf83d0a1df19647864c4389b2310a873c4cd1875135e87384d709822fba1f3d17319a60f9c8be50ed89b213845684be589b213845f250eb89b213345774c43899a310a873cc4509962f9a872cafb09822c12870cfd51c4a0ef47e84f5b8cd611541ec851b0a8e42d47ad850a966312cc59884ac8e8314bc1c28741091a116c2978577033645f420950df802221c286ccba507a1435e3308c788be315f42f850d5886a372285ac547216943460a18fc6a17b197c78650b588aa467a4b1c9630fa541268ca90489f833f0438c50a98cc619945b04d1b9a361de26dfc4551b7d429e068855ca143114422a8c449c13133463588d11c11427e28c8c7ca13b133463547978f2e44ea84ac4c5187d41965a9851916c53e067e58f80a0bb146c61650598ce6193c3f1c58d0fc5411e30383850821410626c8af2a07b151c57f4f7986d63de281cc65f204540de1bf848aa06b1164691848b09ca40c602e839b205f00cc106502da59a1272813c6370a19408e2be85f91dcd1b0632c86c09c3f387c2cc4a818a3e2a02799d2bd1e66203280fc48b06d6167a4a9c5f912a540762728d229fe711547f9501b80ba1fda80cc6070835405e30085f9164536c66d886829bd337a4800500f98e22dcc54f8c99201e476a808c6010bf22be24a9d127228a254a7f9c66b02863fca6dfc66b1b7d3fce29d8ff2a01f13642608c709b7f050c7f948eb9b7e23aa7f9cff30a1936a627b8c3d17c22a0c6d48b5292c736fc4b14d5f8cc611542a38d5f0d4d402e53a851b1525372604b8dc88e031c0435344018a2e131c2009128a01305547dd459d86d61672803c51f1e210cee29e833aa00315f42f94ffd8a3e145c6244ffb8a3e145c5ef471d84261c727fbc2130b793fce7ad849c86cf10d41b388069fe31e5c2f84fef88e236fc4234fed86c20e6a618ce3918613d7e22a853b1ebe4ba27f5c3750fa636fc2cf4fe589ba131c5ee4fe18a72375a7efc4d709822faa7edc4dd17cd3f2e2198cb69f8b117c3274fc387a60dac2084fc1a35a14327dcc36f087a133c8e087d29f6f1e543c187d29f673e6c02b81a09f63115429d91a09f5f0dac3e94fa78e424c327ccc43307d11aae355875706f535d614a8d749dc73b8c7cc4fa586de1f4a7cecf9d0c0617ec57c4f9d982217f45704f9b834203dc05a4f999f32148428b8c089f33302c28d8c469f232f442908be09ef73dec2fd85fd15c536de2288db69f133e242fd85fd15c93e2661686031629366e26984d717fd33ee3398559086e172a257c78b095d130e28f8519190512f625e8cfb1b36130a25ecf911f1212f27c9c51718993e4661e8c5509922f827c4c4bf09aa2faa25ecbff097a31c2261cc4509862f9a657c2ed195d3e1e0a6830a9f0b131c6344f83899a13845f54f81996e37866f084b69efb3df42fd85fd15d93df6591860318713c7687590e107f63c727bdcb0d0c0630927bcc44d09093dd62a38d089edf14fc26287be9ed3147c28b8c4a9ecf14fc8eb4f618a4614844f34f5f8f2a1e348d04f5d86be0fb27adc78d0f293d6602980b09eab148428b8c249ea7148c28b8a0a9e9b286430089a29bfb14f46fe4f4b8a8e14f46384f459e8a320c28e8a149e8b145c2918a0c9e8710f42b24f418a2e260a79fc54718d53cde8a291269e5f194479c4f2d8ce6193a792c5f90bfa267a791cf2313d2148450a4f238a52148c6174f1f9e3e148429189e29e4314a44c24f1f985214a45074f158f8e1e4c2de4f1195e2145c57942518bf2094479c4d398c1234e24f7cf110a2e14744f74f11988e148c4f64f0d8bf235b44234f039c76481c3514ef98c021c82421c373109e210c3da4ef5889e31a2776c5271dd93bce28c852518413bbe28c851f19013bb628c851f14091a8e30986610d453ba6228878899cb0dd43b842518afa1a0c3f487af240a16641288ce49dcf07dc8a34ee38a32149428f8c1e9dc303dc0584eb38a5a15da70dce1b0f693aae2bd865b228d368e33a83108f1319546d146f38f121bcc0ae4e8d8ce612b2742c4030ed21672735c4030ed2211a72fc6110c4d396e02a80b886cf0d941b34e47897e13446354e398bf238e271dc5810c2617c2618cc310c0217fc5754c319636180c6184e398bfa17ec5734e3780aa02ca719c9f70a52304a715c3a31c3f45143414e1b8eda11ca70cc5ff0731385e64a84bb18ed385629f882e9c27460c2cc4e0f82d22752706c5470a15382e3318547250938262708bf899cf339c2b34dfd8a7e318a099c531072204ca6f4c7c70f1e211a47cc01111f123de00888f69bc746bc1964de181c2052a6eec02f0062) (q (ReplayFast.packedGroup 6 0x47426d5cdab0d4d46d63268641096143ae57d84d3162d410626f9040a1cb43ac87251b38a9a05cc911879ca35f2ef419c8b6ca35714c420d519b8c2234e28ccc31723a1465e1998720a32b194419985291a6d464e18b8b8a9dcf03cc21191f88ecb15f43ac87651dce16628c8d17d0959456e02e8b58a24346bc28651198852108c21891208d77199435d91c8a1db03cc22250d780c24d0a86ac1eb04411ce63968738a18f108424a88a0a147109c1ac83a88fdb06b43f6504781de01ea800c6630d764af224ed2090435115e29087208207040c22b849c99cf0044473495b82d24ba24aac2c705e5249e42b853f0a7a249a4a8c01111f714fc47348ed8a3e1344673487f80da01ac325863d0621215e43f885689db13b46b5487f90fe256c00885dd11d921fe43f900112aa004447685d912a215ec32d82bf208e184433f85b30fde0cdc3b0834f0b7a0c5c47d50898bf21ebc90288d31dcf3b9c77c50479a7221fa773c1f3046209e243fd00112aa004447685d912a215ec32d887f0c023b9a819c64f08ee0b8a800c0110ba623b245fc675117d334e18b830a85d7123c17589210976256a44dccb70c0e334a0c0c1d50302226a47ec28911f91d0e29c8742998b02bc66245f18bf217c277cc5f920013bb6298904693df3bb44f74d458c1e3512423c5f9108d344e3058d12903303ac40c4de5821a2ac220ac1551bc9104e20a869908250af63298ef885730af415c80e4a01f146c38a4fdb80b6465c09c4fc5859e0b7a599c16916653ee60f9859e9f6f1474228812908da46d443a4fa5853a35ca7cec53d23911066048809708313e460a383109f130b448ad400381d6000a774c5191dd13df6325863d061d3dee32c90d69ed73e4428f852517ad3ce61ca91188c37186c1224f099e963f6c6414ef7996e01f2722c45f06d136ee33b8fc49b73082c72248159f6e2052605c4df1815020e35a80830cf9364e8b1807c9b130e0c22d848a9a0f19cc6c44cad83422f060d891de96b3025c5ac492d925a424c7898253207d24b6496824904ae3c22496cef7049a40ca319c6b500fa24b435642f184660c9a104c051230d06e60dc814c840317346cc41e9839a0bc430281e90a661a6c3198247057e2a74910827b0412080403e92f3048a4d6c6ee91871b72359c93282810dbe477c35a85e90d8e1564217818f253e05ac15946338c0a14cc34d8645030607240e280850cfa18cc5e086b5010601f46839162810747fc041824d0d652f0604482bb1b260d2c03e85e921aa372498186c7083a10cc36c806702d603b42d592fd0d724a2c3ffc0450ffd18ce32186ad1a26444403e834b125a1ad20f4c2f10c0a07a4319869b040e071427f8bc1258a1b6c35a867d21da09343598be583c2090a5e0c63b0c8a1b8416182bb069601f436d8dc9097a10cc256463383d20bc43028633057e080413d8ba9848a0a8c69c463383d206740e285350a2a18145f28633069e474484483448c6718142d585cd09fe4b141a4831711e618cc8768d9b0ca213647d28f9d066234da319cba90c6632b45b98bc3067243ea319cf7d1f7246446dd86329753458c34187ef0ec2189c30887bf17523e2479c8a5717822e4c8078bb297531964328853d1ef62ea469b833116562edc52a8bb90b023fda5f2c4ff03d24b140ce81c50a6a14541a68be505be47441678f6a97cb43b46cd84d917ca3e927b5c14b1d173a2c7b581551f8d4226154862697cb0cc432881f305562f947ce823322853e967d28b9ea08b1564416500f87b236a68448eaf0456431a5d4caf115aa10f457141e985e2181454e81e90d36072427f80850db619f435690ed04ae094c35a86b3057609025acc35f006907a630282f1153a173428a85350392067427f808505c60b9432686410c960b3416782cb03d20d241a685af0a120dac2598243097a13fc5ac8ba9201e36a25d4cf7d208a3ee25acc6830fd21e0431386110f7e369423587d3089e2ea46ef8b589f4b13448514f398ca21a0c79c87e90f020cc45798ae515ae3e9458351919776323c62683d516d544461f6858906be16ba886d17505524a4a7becf7d0a7a444419c910c9efb2eec19c8b6a953b0afc13f42f185e2073454e4d4785520d12178c6050a6604d434d86450c8e0bc42454a9d809618146a38055040e07240cd819f09fe02d434d86db22a218ec3238a9d097a0b7c2598349069a142403e80311ace201a6a3c19f1a8d32b662a8c2f06de2ffa3a1c429195918ce7be8fb90a7a444419892850c6619843a18ca0a31f224c3135135854209127dccaed161e2bec89a8fb89a8f1814025869b0c86031c2d78d47197924b68ff892ca307201c03e517f86ca0fa28bcc311061a06fc0a64fb99f722b7a859ce8b216608ac83950a7819a429a86bc66321ad45de152821ea2eb0aa430e517385961f22436c2cb10d945be19892628f931f2418550c389fe12d2850ce7b217e0ee48614ef5a1423bd462651639ace32da8b0ca610c5a299a7e6cb39167a13445a14f6d9f9a3db2722d1552292391288ac67505a2193a722c12d05bd098e30182629193445472288c920413e0e26f8f82a147136c5c05045a176411412490a2a2bf0c448aec1190c9d456e33b8d88a2b304b401a5149859a0b3c01a511987064462499c6590d060cdc49942d185a245228abc2fb0c9d) (ReplayFast.packedGroup 6 0x4a1c9428ed6a513037c17452859d7e08b49425287836a3b240db9144a31b47cc0468ec2a18f0b9c10e48a181e2435a3b9d16b1bcd158e3508ed682eb3b340ba8ed7250a1dcc76985630f871084768456381f632ec76585631d8205d476b8d870f86228486387631d7648240be82e7231a075410a8227250b188c762518da58a3afa6ecc2a71dae038c06f86a10aba3b52007c1ab00c60bb40a29271248a4a84007821a828b00240058144889703cc14082a505423b04761873b0eba3afc6ec918d08950c1e75d83071d9149ce141932aa2bb045c8ae5255891e12640a94969835a06a44b44cf986c233e290bc1ab1d8e0c0475d4d8785020a0c14282891d863b0490b8ed699c3089c0ea828501e610dc21a8ed51d9e023c21080670ece33843b1926b241249c410a81ad03520b9c4b4cebb19923af20b2c76700ce3b14079822d007a01ec361921b244e0594760828503aa100c10a8ed705ce10dc21a8ed51d9e361c85181ad0352123c75d89691d7905963b38ec501e608b401e807b0d961cb436487370d86486c20e81650b620ac476b8437086a3b54767808f2146123c24c8ebb24aa06e41838ebd1d92069c93942b19d8a08b407982891b3e0ac41248ec282cb107407981651d9e10d476b800d801a1122941c0fb1aba379c3b3822d007a1dba0a9c1531d75431e2b18ec1050a03ec3b98cbb1da63b2c76392c51d7e07541138ed1218e1d8c9048215051f0bb4147456382ea3b5c15385c7043e00748b641759b1e3b1407d916b01f632ec7658175085e007c3b980851da60ecc4508ed124d603cc3bd844508920fc47bf85631f323b52903cec51b1f0d347634ce1a14605d624787731da612540ba47c3891e1f0c67081759d7606cc0ba4ce1891e125424c8ed30f9f1ec476a47c3891e038421b8ed5092212647698ebb079e053400d91868edf03c403d4767877a0eec1da8de71da60f2c765444b8492112a393c73b1d82077c07987670eee1f3c9358727085e019c1de8449001a16c46cf8d8d1d860a946c78ec903563aec110854186023b1a006c3bd085e1e9c0b283af001a3b3c2a081971da90d96219836485fb0bf4763475d844e3afc768873b88064b146f345f58b6e10bc93592a10756004c03b440381e60a4c11583bd12490d76671869a832f068c079842106ba0eac935877b21da11241f8855f1f32065c0188ebd034e06947648ebb060e052a1aec35122f9092e3e18ec6801b0d6476783531d96001c006828901e6108403386e302121cb439d83f10892092c30b85b10b6e3b041ae91e71da90d7607984490512158c3508ed31d920f2c1528de71b1a435c1168ebe849714841ac835306ba0034079842100ce33842fd84030ede1d743a987170bea092c15947c399923af40d3828f86923b2207ec0fd076632fc7658ecd240e16dc1a987c3051e0b9c0be51458d423b523edc7db096d37562e28dd49b6745146d98e9ea28b0ed41dc8eb09b37366c2709144a4ff0b748e890eb80b204e27cbc4d909be313a2dfc57b0b7d3b767cb825304923b727cbced9049a3e5a820d04121d549f60a48677096149e629a84109acb35947b94f7fa4f23dfc1fd8ed0a4f30ffc1f98ecea4eb326c2698c5ea4e70a1c86b526f8b96177a934c05d073d499e36b84448b6b16d43e940fd81fa0212932c53d11d1497e2938529181d3cb622c8f2ca4bb113c25f846ca0bb182c82e525b88a204a4236505d8a620e3c20c4ff18716240a7b2c4ef1171398e1ec85fb1fe2142a721c60f229d38760aa8f649ba7024404a8dd29bdf11542864ded9bda38746f582491bdd387612682531c85342e6858e1c9ca7394c2f68e629c83116427184b29bdb37b472082571cc9167622686350b3a48e21d2c531071e0e946894f558bf614a43904f379e6e211a640cf5520ba32026a1c60d072a350a7a9cf53142614746404769866a148c390418981f60622202c5ff080a1da42cf47c18d7e1f0292cc0a704fd1d5e90d8756927b03b485183f71279495e26f8c50a4ab052c0178224a4a7470c38c51f781e647da7fbc6691fed133e2678b3082e30a940b8436586ca201a3b8c7711a191fee00e87faa49f014c05c524b8dee4b9c923c2cd05b9490e1e190c09f133e2401a4fa5886e3e923f9c3390cbe25543f992ca92ab084c4aa504f80c2413a829c69504f218ca827c06300ce389a816d02d209e1094825502d884210bc829476b8a7a34221f0c663205a1a9a1aac35507c21dac1bd5241a3060d7c03e44d5909e135479b523f80b6121291ec339058e0c9a91dc4551c6107ee389870d03f548e6299848a92071164481523598f2130462e421985220862492c42f124948be1198b7f07b22e12916c0e900f548ae1518244a45319542938720a43b07042ae521984563ea290bc1e705d148562e1864ea41f06ec2f7520180364802906c2c70651482e046808b1dd5481e212842f1e5147de14491f711f94806018839aa3fb023414191fb849247e28fac9d30a7a27428f9c1e7053e08720dcc115037147c606291ef85960c5c02c82de8f7b003400987bca3cf0d7c7cc4565886210942b251e180c6019417b51dd8c1209e28edc10d029d47561538222a39706fc0a851c581de242403d4d318a7634c28e0c523105d3cce2628f32922b14ac48a44738a4e04a42394db1889e12fc6d851bb826a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3af408e80310036008c014802f19c6087410f85c32229089621b87b0828b10cc8b840fd805e03f47608145054a431c07e8ec100ea3aec0d68ecd09320ba4080929f248a02349798ec2828b4a7c7648ecd020201d475d8145035a12641749245047a158a0a2c0fd1d820b9c03a853900ee3af408e802f044208744548dd881fb01d475d814505da03f476441459d9a089476b85b700ea3aec0d6849905d2040494f8145248903f607e821b84363b12112c0fd1d8a01d475d81ad1d9a12641748101253e08f41129244847b00c412240fd9a4e03bc03a8ebb035a3b3424c82e9006208ac07e85b71dae08f4122c08f19a908f603a8ebb05d206b47638ecd09320404147924481fb336c3de83b080ef03f403b8ed7004600a4052829d253e33a403b8ed700ea3aec0d2808b1d9a018c174841d086a10dc3718ecf1daa3b4497d835909321d9c1d440fd80ea3aec07e8ec1048a0bb476482e71d8a08f40528344848b3b1411e8ecd004600a405282fd1d8a091476480ef00ee3b5c03a8ebb034a022c76682e90202491424784991daa10dc4014245847a03bc1ed833f048a3b0a217d0a701c90f6e76680230052029417ec41d08424a8a11ec0ef00ee3b5c07e8ec100ea3aec76682a905463b2476182ed0f860cfa03bd29f00ed086e1a38ec680ef3b3421780fd1d8216dc03a8ebb034a022c03182e925b21b8c90492fb043608f4762875d00ee004c0a183b0847b01d475d80fd1d82086c112cec705da0d1c764421b9d9a10bc03a8ebb034a0ba404580630dc64bec96c920901fa3b042db83e302c3086c3ae801303aa3b141d58ebf076601e43708de681fb00bc11e80fd01de125c76240fd82c208f4112802f05fa0a7c1528ec31d9203f419f42fd847a4a42112cecd00ea008c014802f014a1074217842d1dae3b54153822501ca0b4c08f8461214d08f6017823d054a0bf410e423da53e481c03a8ebb0b623b242e38ed7047a3b3421781a505d2022c0809245091e3764017833f1d8608fc1238ecd085e01d475d81a50116018c17482b2867f01d475d808b034a0ba403192d907b60cfa11ececd1dae10bc03a8ebb034a022c03182e9020200c401780a505ce08f476280ef043a47cc97e86e301c63b0c91192fb064a201c767835911160ec40858ed4875b0d24763427784ee01ea146c22b208e09de0028214847b0a6401790c682c7491407ec2e7044101d676686ed00ea3b5c1538ec101fa0a8c761801b019e0a7476285f5075a0b9c05281510dda01d476b82a71d820a8c76181d905d2006c067829d1d8a17d403281151d7a0aa4764832501de045c3dc808b023204040178ce304ee08f40bb86fd24621ca40b1828d085a091c76a820d0956200211ec6ed00ea3b5c1538ec1053a3b14174806501de1ee408a8ebd011608f43e192fc847b1bb403a8ed7053a0aa408a82a31d7a3b2476183250036033c76282a71d8217d413b81d905d245ac6f380e3006200bc9408725051a08f4123820d100e164c2d58ecf1d960d641ec83b9007e0dea2fac22b0ee503f637680751dae0a9c7608065022a3af414e8ec501de1ee4071808b05d200c49509271084e1f9203ad1450e261bb42fa8ec505323b0403281151d7a0a5c76181d90f72022c174929725fa3b3403b80fd00ea379a8a2c1151d7a1bb42fa8ec505363b2414b8ec3064a0a6476081d901c60ba40189281047a17b43f2c8071d9d17d62fa8ec11d8e045c08c802f06024a5411045f58bea1d7476645f581de17d476a84310f72019408a8ebd01160ba4938926b25b248240528ecd0b6e01dc1f1801305ce0ec424781508beb4a5c0778d270f72019408a8ebd01160ba493880a51d9a16dc2fa83e3077e0b9c3f28ed28f731bb407180cf022a3af41748023005202ec0d481a71daa3b2440281750f720a9476b8de71d8a3b041158ecd124a0efc76984a524391bb63768ec9014a0d1417f8ec6848b00bc12246ed822a3af4080802f228a1bb491892a5086e10d494c8ed4a54b451408c811719c6375430e9144a5333b3c44583252531335666a8ece8ddb4a7c08a8ebd034e1bb4760806501160ba40b192a508423b32952c1151d7a069c04582e90dda3b04032929f02c600a401180a5083a4a8e6ae80e4a28b451494fc8b71da14a661228ec2a28b3b5c08a8ebd034e1bb4760806505d200c401782451d8607641929299047a17b4767917d22894a6604582e925024bf494bc42f1d991bb62a086eca52b338c0528151242b19cc90a5291805e087a376c02f04390ba69488281005e087494882e91dae0a5437642e9a5220a0401782e8a5233b041428ec505224a3e1a58ec8a51b02940a65289884a0a549385287885e16dc1d550478456411a936c3b524d947ee04691fa916f03c469340a59d9a02940d98eba875f0ed445b40a59da210841d78ec102ea06c40db81b51bce3af476a8ec901e21264052528583de0912077c0ef1a4f05d46f346ed85fa3b221d7c3af250e3b5a1d7d28903be079c76183af036206d475e8ec9064a188c13bcec31d7e3b1413b824914490ebe1d78ebb019a037c3768de722d600742a0821c8ddb0ebc75d80df250e3b5c76392850602244a1d7c0df251a0b9c0ba8de7250e01e476b9285036206dc6c68d271daa16c476687ed093210b437692fb075d4a3606680df043a00740ef916b1bce) (ReplayFast.packedGroup 6 0x8b40028ec105da2102002d18d00033b240008ec1000a00fc765800f011a3b0c0f3808f1d9e0034065915b1d7e002417380131d7605d46f38d8f1d8a358c01b86c30dca20ec2478ecd0fda3b542b98144806f00dc006403f801a0584002808f1d9e0234761800d1aba01d490d803f1b3d01d60ba8de7078600340688ce30eee367c76385c30cea0be432790ed07e245fa002c0131d7606ac00680e7019e05d46f380610f0e49c4361926b1da2363c0028ec51d9601c41168ebf1b1a00fe76685b1023900160098ebb035605d46f38061001a039c3c386c3019603240078ce31b1e3b1476382f90606001475f8037a5063b32002c1df19f1000617380131d763b240d5800d01ce05d46f38d5d01fe3b141158ecd077a0014000800b1732411a009c00d01fe3b340b2848f006e1b0c90d803f1d8a01d4760828502ea379c1159227001e3b4421083a9002608541738508807f05d46f383bd1da100de00780a5029605d46f38ec500ea3b041158165091e003407380cb0192003c67182e70cee01dc76a84a9094a3b4c1df816300f63afc01f8037230233e47654077850a05d46f3822b001a10b46ae8767048a0a340038ca70e3501d600780a50a82052a006c00d1d9901c601f83c30edd00de00780a502960bec763400d9da2481c0068ec1050a05d46f3822b01de02942018075077a108476b80371d86025415180e500d63aec0388817000b018493890d70fea4a840028143042900de0068ec102ea379c903822b050a108407783bd047616c42018ed700ea00dc8ba8ec880e3003c0528ce3034a3af430f81790d3500de0068ec103b2023421081751bce0ef49038285045603bc030800f014a00dc93887f52542123c0a98214806f10840ba8de7077a481c0068ec1050a08ac00780a503563aec01b82150e36489c3619047000e05342478ca6806f06ac125400da40e03bc0ba8de700c2003c671806d00e2035414082a7053e0a9476b8ec31d92023476884251d9a0ef414d8ebf03be1c9c00685b10b92185c35085ed1d8e3b547678225032e49b4765400d82ea379c90380ef00e20a9c14f8ec31da23b341de829b1d7e0aac0068ec701fa1a242ef86050c4d003603882a71dae481c768829f1d8602341528ec9050203bc0ba8de707660a6c75f80771d9a0ecc21280ef02ea379c00685b111e60a3c47981751bce00fc76583c902164742006c00d006d01de0ba8de7240e03bc038829f1d860ecc14d8ebf03be0354036800f19c63b1c76680770532172411240779d9605d46f392071d8e03bc03882a71dae0a7c76183b305363afc768842501c601841a983d100ee23cc1808ebb043649ac1d4848f09321f3a03bc1751bce018400780a519c616c42e187a700ee49ac10d8eba853700f4116807b0d921cdc939429980da05d46f3800f19c608b475f8ec703be23cc1818224851f485c86b422585aa33e2038ced1240e05d46f380a51d9a08942d885c71dae0a240068037045a3afc763923312260c047648ebb0d4206ac76a80711d9e10cc6e4403781de05d46f38245006e001c01f803d0f4e3b2c75f87630b56077c39b8b290419003621081751bce0ef407786c30d96486c396800c844b3b3490382ab02ea379c0528d8d1d7e00f411682450d921cdc158821f044a21e2125c2e704963aea0a9c2e705da054a13bcd9925ce17348f84245877a1dba11ecb4b0edd07ae0f5821e82cb003c946411d88420ed43ef40759d9a3b0403a8ebf02ca3b5c2018d2680eb0a1403388b7083a034400780a50e763b5c21a84371d9e3b5404783590ece01d496c878724e24824361926b0752495424882e71da609dc6598de680eb003c05281ad1d7605d403a8de721461d8c97d92090d96047413b41658556038c0528ce102ca379a112ced7086e3b5403388b7083a077c0f38ebf1d860a0c8fd8969035a06bc183421b916e0a9414f82a71d923b0c76b81ab011a4a220b1c03d01ce01ec116816181fe3b1208ec2e70295042e769828901de0efc07e8ec10eba249207ec8f30602358a03bc14d02961284253915680eb003c05288b4801f3b343e180230052029407e8ed5023a003c76b843701ca35740b0800f1dae08f407e8ed5253e042c03b8ec11d9a01d475d806305d2008c01481751f4a1d9c6f38ec50fea058c3b192fb24121b2c09f828c82c73b343b3800f1dae03f476a810b0c3e10dc01890a307523b3c1a983e91d96101c1ae4161801e3b5c03b8ec101fa3b54011802902ea3e946f3822b1d89003e0b08ec5021601d475d80771d824a7c1748ecd0b6e003c94741619d9a01dc76081751bce100c768411d821601dc7608ecd00ea3aec174929f023a3b5c2db800f1d920a6c762844b1da1047608580771d8201d475d82e902020aa41518ec91d8606ac176874e82174a7c76680751d761254769848f00ee3b0407e8ed5021606ac7648175044a379c76b8ed10806086a085c0751d76050c76680751d761254769848f01fa3b5408582251dad042e08580771d823b3403a8ebb00c60ba42db811d24e20f8c93592a102c1047607e8ed5004600a4052808f1d9e10cc217410b81fa3b5405280e30ab901de0858245054a3b2403b8ebd023a046c67192151bb1042e07e8ed5048a0a7c761808d05d20a6476280ef00ea3aec1528ec90356038c080802f014a042c0b1424580ee)) (q (ReplayFast.packedGroup 6 0xdd4268877089b7137c6a691d6892b136c24a87a30f4a1ebc3f58dc710710eb63918ee90eea0eb4285474f8a161d261e992788e77182465447298e7e0bca2c2c57b0b0a1aaa393c66912a91c2e0a1870a8e4b4b8421d471b83c248aa388c53312051c2e19c82c720011bfe1638dd08dfb195468846ed8a3a05a47e046e58a4a33920cbc655032d1b86339845909591b4e3288d368d9715ec7fb46c9899a4342361c1f71bd516663d787810b321a344b341fb844e075412b804303f51a263e4814a84ab160412a46878ca619545f146218c061da230bc5d903d117d627084cd09b22f722e7cfe51fbe2f842658c3c8803100476e8eda8b8f12cc0868b308a83084c0a182f68607173c18141eb861e0c4415281ea86070c7416e8a2706062b4c42a80c70cde175c56c831f15ae174432690d5119218942a0869a86072aac55d82c706062b4409085c7089e19ac16e86470c821a2c25c85d70ba22b6456d857b0e161c443ac876d049611b45678515236d173e18c8b8a86070c0c34a831d232617cc16e86eb1556476c23b864115a6050c55585d1144e2b6c86a88ce86070c0c27885f28607173c56c81351326048456b85230b8e2b5456e85f9060517ce18e82dd0c821a2a2e7c135132604bc09b887310e234142d7838308f621548a485cf0c9e2aec907816915a9173e34382dc8b8f194c56c86510bae2b7a2b1c57b0495150618e868b09721bac56a8ad10a2a15042ff8acf0a6a158c4c9454195a21a5c34c8541132614d45678feb03e6185417245418a2a150456f866f063a1bac3458ad10972158e0948e290f021e8c1b145418a2a194c24b87e9232e2aea1b1c53d23ad0c0e1818aba83831164691848500b60e6c018836306be12b425981c12406052c310807d10dd143619c8acc89ab0b1c98e44c3863a219225ec4210889125e26f8682892b14847a1444b85b60c42217c5c723a910b68e9880b0e8a4b5c813832888530cd41998acc843710cc10d44098caa33b2203ce9d07ee3a6a1edc8591fa50dbe1ed836f14ed100604c8edd1f2a095c7d643f98072010c0228e4887c70074017813886df36541ed836f14d10f6e4558d94816f03dc05b43b1885a12641d843ad87e60fe43e643a38852355a1c8c245084225121aec05900aa068219fc9550f823fda193c5f30e920c9a183cd05040e00fa181c3331a3e21d2180c0f700a7014c05940738d3201cc6a782e285fb45248c1864e85f3180c2ff8b0885df18ec8b242e99ce642c41e190ac856300bc00d820c854f0ccc6d0429f8a6246da14dc60722790a662ff85f918490a3e6ed8c86851b4524171424b86ea0e8a04dc391013508ee8f79192844b18c42938d10843f0b2c8c9831723320d3c18680591b39086e1af8806832f149c0cb421589d212d20f3c52713a1065e0948d1082c70fac0b184d909be30f20bcc4d924ad05d604b84331ae1059629d840082c70fac63883eb09a631120b0cc650a7e31fa0a9ce8b028a3cec0ad8e20828b05640ab8e04827f38ec2c08f14827b037c10f4103857e0d3a06ac36b1e6d01ce1c18395090644ea01fc60d0b5d00de01b86730cda18fc01f81350a6618fc24383c9247100fe299813500e900de01b80d5007e04f40398102827b19cc33684bd097e173c6274103807e173463e40d5807e19cc2e68c6a807f195c4158037020603f401b81030ce600fc06a87450cae0514339803706720b1c0c1865709b21a0c6de86c123c61f9c09f813d086215348e191b30f3a0bcc197928103b20a2c11c84d50ba62faa0a2c2c70ca2114498e857d18dd040e339803701aa19cc5d584d90d0600dc081810b8a8e2eca081c44f0fce469c32b919e81fb0ce41638143099a36f201fc0370ce600fc06a40ef84660b1c19c8331064d035661e8c47099a01ce32b86830fce469c85a403f807e01cc15e8745006e14645d9923d04663bba039c4bf0d0600dc1988bb30fce469c32b90b4807f19cc01f8331175500fe33982bd0a32318201bc67525961fa43d7803f16da00dc559860100e60296320863f026a48e403bc2e306d63ee2039c675007e2db401b8ab325961f9c8d391310fd219cc5ad81830cae2d4c22784bf25ae1e045b190650a8e38a415e850d1a12474c08183311ae900de33a803f16da4b2c3f492d70f0219cc5ad807716a612fc01b8b490cea2d4c0398faf16c501ce33a867316b62d4c2278073198901de31f807706d633d203bc675007e2db432b8f0d16e100fe336803e80eb13f4243407396c641941e98e0c807f173c0f44037889e0dd4292846a8027081409b82e2801f130c7c98c54801b183c88b400b884606bc3c34009855235da003c4091eb9001621180ed07ee141c0b986ff24620bbc36983df000e0282000c001001a03fc6c38ec4800300043e18ecc80030eb40068161000205d46f38005045a08ac01f8ebf03be3b02002c00d01ce05d46f3806100263aec76481ab000a49c495087870d86002476082ed051a3b4403982451d99002600080131d763b240d581751bce018400680e7000a1e1c36180cf122600dc75f400580023b240098ebb001a033c065800f011a023c0058ec31d9e001475f81e122b63b2c01f80090d86489c03a89131d8101d61768214807f003406781751bce08ac10e8ec0801300340ba8de700e23572002c00100263aec76481751bce) (q (ReplayFast.packedGroup 6 0x225442b91bd0fe21df426f892b195223a41b18d14892f24ac295869b10c210ee00880270776225486f80110c0a23c481c88f68777009c1dd801111ce1334036806b19a6004419b86c10a8e23a21ddc027077601ac22c8677096634b425c8539126601ac0368cd2877701b40358d0f0776334c26c83370d8214e418b8d2e8777343c26c801111ce10ec3f4878119ae34540e6885710ee2212013c497004d036e03581431f8e0d346b1402781b6123c1dd802710ae037406c806d00d601a445d81431296155429d8e2f1f923eac115834d1f79036e24b894b0776125c45d86651272036c28a802710ae037406c853d0ab235ac25c881f0e01125e1dd80db004e215c31684970a7214f443e88891145125e06d8515004e215c26f92e1092d18b628a885709be125c3f8877d124e159a1ddc02710ae24ac036806b062e0eec185887f117e21b419b862d1272137c463462d81b2009c18b887f125601ac03683bb10da0c2c19b91990242036c42b80cb11b61f6431648db80d60c5c036830b066e009c7998856918f24c48f18613126918b6490862d127122366ad82e2905304d467e864d2471068609a8cfd0c9a121a06dc0db004e24ac34d88610c0e005c06580b501b2032c41480d90196008c8ef81a103a100964958017004a2184106488380d616e2440c3331101156e495806d00d60c5c1dd886c81b7156c013885701b6137c24b87f10efa34fc488455b804e215c06d855b0cb223b429e88a30a720c5c697892690ef04848cc455b804e215c06d865f11da009c42b853d118e036c01388570a7a14e4495869b0ab613e46bb455b90fa220a06dc02710ae248446d84d30a3e036c18b88bb0cca0ce443b870081b7009c495806d00d6156c06d88bb077621fc43640db91b6036c06c806d05ce0ce41a290690426174c4b5455b9242215c26980dd01b213e42ad89390a7e43ca444c53d118e220e03687f306722504339913690ef14f44a5481f8672236a013c92b004e2184304892b0a2614b440f4027804e14b4295881f8aea34da013c92b01b6032c0358069004e005c012869b053634cc05a823f041a174c31285911a22207c87a83d106d621dc16b847b0c9e195c6ae888d11063c3444448779aea0b8a40fc92b0d360a6c6998625002e009410680db047e032c05a84ef1b0e07346c7881f025221da6c7c06b00d237b40aa84009b0f005c012820d00461e3c03680691b0e363c70082271c05363e114822d1e9d361e03680691e8e37fc1158f489b0704e41714d7b9c5a0bb474b4d6380d601a46b18e2c8f1f073409c47058f1e1c12175c2eb123d35de3038d369aeb193445c4d71a0123d8a6b1c06d00d648647dd4d5d9bda24b40ac8400847b03c4210823c9ab719342454d578bb2216a66dc13519b53536057860f04fd142e2ff850a9a6f176487a4d2f80da01ac693c3bb1a59347e09a856d24713446036806911913426295857699db13d41d345858a3a465a2c1c5830b0933a61168e6099cb0cc419989a499c7017465c4ce186620ccc4c94aa9854220e24d3caa9066a269a66dc5330919335e293812924b933560a584b6999f18649204cc587ee1e82659cd2f0be1329e502854713f5328e2f690ae98d710948fb4c6598ca3c6c0798f0a98cb03ac07690b0988f322429e8c9488571094218842b223d04761ff8045076a0d4c08e875706f530f6044808f1de110ce219917e981705a46af48598cee12cc2b586450c9a21625d9c6530caa316236bc41f07ee110c36b80a297330234044808f1e0d2dc6277852b09192d46895848a90b336ec7c443db90b20f6c77283ff1fc5276e307916687bb276c4f489dd11ca0f725a5c4bf09a22a2a594c4370ab92b66212844895af06dc2bb4ad3881a335a11cc5211e4107660ec828b047101ee70e8e80800301ec3ef803b0001218e328886295a310d41f44a9d875e333c65a4919812a24623eac08b0fa929a671985270a4a27a24e8c335157d25a64b484c109b22d824b4cb51099a2d5a4afc4251b0525561678508928b01547704283811a0a0c93848d9891e3e0c2638bfe884f109c6ad90a288df14941ba8e1b0495105e7c18bef09ba31c2208c41708de1042467c8cf1866180c58e48cf8c0217fc57648b7a02e2c742fe8c9e86531d1496b83290c6e44e245ac9ab0bfe26ca458c9d30a3a2fc2455c53d085922a62a8927c9117381c0ac8f3c9103149c0b4845110f34484906442d82d21474216416d87ee05b2439c459074105b620f816c90e344c46bd484189b2302a41dc53902761aea41cc6410c8e1934942411b823605fa415c33923911b962ff86e4902f146492d42558cc20952401c51b2475200621290ec8e8313bc3a04003834e000a213c42712bd0bbe29682ee875f10841d747f58a6240da041d22101051fb63038ca28fcb0afc8ee47df807248b23e7c60915390c060cd83008f9b0224905470f8cee1c3a1eec65507b91f2632a888084a3194412847c385a6457a3e0c5f91fdd1ef62ff8e84882b01bc20a47b98cc642d22fac4df1f09135e2fa84d68f4f157c803479d8bf237a23b9c5191b6d1dc63038d668ecf2fa429f8bf08d6f03dc66b43c581ee22c21e0c05923990efe1518cee877718fc35b43b7878236cc1df83bb076e3a721e0cdcb0ece0f141e08ea48ecf441c1e38e988ebb2364871450b8a42) (ReplayFast.packedGroup 6 0x22fc07e8be903b2238c29184b08e571a0c3f8877d17121cac4748b868e571a0c3f391a70fd21ebc5c28b8d0bf215f43dc859717060dac2a6c4e310e512be4dd89430a7247d4178c0fd139e076622c81f509c612ba06ec867006e037446388c103b20ce41788be117be10c619988aa85e313445f8833302d2228a0ecc8c71182236425c84d917be0ccc19c8651085a217429c85ff1d662f4206ec867006e1a0c3f488ef102e03740ec86830fce0ce43f487450666498c0b491e30c2244c447f8bf083b31d1419988bf24c5037634187e90e8a0ccc91e926302d20b1c3f391c30cbe0ce4179894323c610c46de81ad0abe22fc199865f0ca203745ef82a711ce0bc42fc81d90a9a1cc43954817806e219c47786830fd21e0440b8b8091e30cd415e4817902e2e12477c6830fd227544dd833923c6184469c8ce11326037415e4867806e194468c89a9164a2cfc43391970bf22d02471c16917e1228e93180d59a821d1a01bc1cd006e035425c88a309be2e1c29981351a4623ea451c4df1679035645188ef11ee238c19c86830fce44c47ce87e90cb2194406a8bf491c71a0c32c87e90ca22ff406ac57d09aa1134299813501aa122a451cb3f164a2cf434187e722621fa459d88a30ed6239c3088d39155500de0e68d9b039a238c01b88f091ef0ce434187e7226223da01bc6830fce44c447c84ff0672478c30882c71b7a04ec4a185390d061f9c89887e90ece00dc47fc3391f3a3fec258c8e71a722b5201bc65f0ca22ff42be861309aa2fec2268037096123ee07e8bea91f30ce447bcbf91f3a2fca478c1cd11df2e1c34187f10efa23a669f8b848ecb17e43b248e3839a238a473c3310579238e7e686830fe21df459e8d3f16751d9e3b3853d0a8e2faa470c14320011ba629e86e891b7050c2a386ba90bb05a428e885c91b313645f148c789b22732460c4d9170122fe7078bf281bb03744e685270a3a2f7a288c2330a2122ee0f78242915f194c6e6479782d211543cb451187b211540b48de30a21101e26284068f2f1e5c44c48a3967a145c59d4895880205646f6488982d23fca441c7ad0ea63be243fc459107d21f64ec84df13a521b660084df17f1047e08f809b0069219e4d4851d167521964dd851d1709217e245888d08ba116c10281ff0069216e0d9815090b314cc243845d1959109e283842687f70fec251c4a307ee0fcc78b44a3a1b60ffc78c4017802e128c1f983ff1bed0fee78d90e907f6437242bcc01099a2fb2429cbf7099a2fa2428c2d519c5213612b8a2690970f8c171401180222d42424c011123121160088858878300441e0428d80220a32183c011060d05d600881748fc700443f1483f80224162039c01100e50bf600882fc906b004467c48278022456a004c0110011207e0089114900b004468242b980220ae23ecc0111f491e3e0088b588e4b00446dc46bd80224522316c0111e711886008913a85a300441684595802220d22adc0111ae515560088cd889eb004440244ed8022469224bc01122a9039600880e4806b004401a443b802244aa20bc7bb1fed101e29d8724874f0cc46d0437983e6340a1b1c2ff23950bc632e844f1b42449c3f4878109aa165448f41e78dca343206ec51903cd03660b488171a424832065c33105e101b646c841680d7181c8b3406989322a72013c01102624562012c10d0299008e8ae814c802f101c6f94011804e005c008831d05ca17cc27883628023009c1d38539002213b449340118022009c18e801705ba0e9c29c888311f6215a00bc027063a009c00b8023004a0c7c67340258022009c1d3885724ca008e013891b002e009c012802309ea33b40138865124d008e01388650baa01b44779072802f009c2ee892b004e005c06580d900d601a40118153026a0744295869b0d1618fc4ac83a08047005c247802709e213cc06e401786f2005c42b80270a7e0e9a00bc0270046005c27a868b0c8207344574379804a0de400888e3089e10ec471892b039a15d4413869b0bee23041998196887701ac0348023002e1e3c0a94379891e0de21ddc3b920fd0de601380dd874e254442b4025804a12e401383a70a7235ac06e868b0c820b7c42b80d90196134c26381d1026a243206ec31d004d0096013831d0972009c01180170d1618fc32081cd05be04e429583a10b56009206dc35306f1009e06d802701ba355a175c60b2279037606d83bb01ba174c013892b10be0a6c4258e1900d20dac1ba83d109de213206ec857004e036c1dd843b00d20f4424b884d0a3e0dac06e88510d7a0baa06ec857109a134406e449786d6215c1c5838510b6212c2ff84df092e23fc42f857b1c55125e42b84df10a244bc3f487e70f5e469c2cf81f32326125c41f443b81b612e442b83bb004e10ec2728851225e1fc43be8d3110a5125e42887b910a510ee25c84f90776009c06ec85701ba03642ac887d0ab61a0c42987e7226220fc7ce833910890eee013886686c7008c00b878e81b72124013c02711f2009c00883bb112a0d8c68784d9225a1fa43c080db10ae343c00881cd1a2a205c47440db804e0d8c68784d900220eec44a855f0a3e13fc89687f10efa004406d88e71ad614e42b343638022009c1dd88950ca224ac24b8857237a1fa41b190df08761a6c593853311c2188468a4363892e182400880270776)))) (q (q (ReplayFast.packedGroup 6 0x125a66cc9fb0a3a3182009c2070716004a66bca7b201e2a5a669cdcf03d132a632084cf89fe133a392cd1f103a0e0c392425584260952636c2c70a812e0e1158b8298a72cb43c7800c987b44cc09a8ce31a3d30460fb8abc96a3148c79749f38a261914063848b0f3e21524efcc110a42314a486c90d027120e641c82e29327190426747698ce611642718992874b17f43b443079a26417448883a4807f27cc4ef401390420c1c01f864b0025026e326809a95b303cc56c4277857e09da316c62d12ff20744bf48a9903a2d422a8c8a90aa1125e40e8496834314cc0d04bb3811630f23fac65117651d3e22d87f48c53145c3a7433f8cd20cfa0c0c065030104fe309813e844b18a41124c51859649fa4afc28912bd31063248cfa87230ef41c8400583520012492c51b1cc523fe47f923490630a4c492430790620c1a392c7251685274602d8a40937f26fc19989d0937f26fc1988996987f476c7e2814e9813302419a8331138d302e199898e98132b2c19989a28c5b20743164c018c12144a5f4c64d05ae2fa25ffcf8100f92fe602d839e97ef004c7f64bf58ce611642728b3097e72f7c3cf4bf1903a2fbe4148b4b19f92fb60f982db203d086e10d84b693d727ac28e8c3a97d7145c2918a0697d31fd404d4be39dde2f8a04dc2cd0e56026c35e4be79ffa313a5f1cf6918a51bfe19c86fe97c32f84505851b13cd2f8628e85291849284e7b08a130a5230b25efc38d06fa1cac21d8f64973b12145ce848c97af19cc22c85c71a512e7622d872a971f28ec52a8fb114a525664ac8979066a28924e1ca0f066a2c424cfc99f13860cd4563499f86620ccc4cf44d5889e13543f44b5f89be4272537c53316bd21f643e8a830a4229ba4eac4cd180d25fe09a88292472082c4ea46ed88aa151c37646e189ca1b824b5c97f0a5225aa5b7c4df16dd0f7647283dd0a52147460449f38a2e278247dc9f324be23ea439c87313ea14944f348738a4e14a460843dd8d22239443983dc9713261c2948a76970f0ccc42e4b8589ca34a25c1c285238923666fe88d8970302740b48d5296eb0d3c0e284ec96773bcc606851b189123a659d88e890cb391c4324ad58cb62b525b7c4d916a505860b0853d18d92d7e09a901c918f114471844af895e231c61448e991d227c24f9d25f13e526865af89a106662b225afc335066227125aacb6f09a22d525acc0330062007c1068d82920f241c16f4b51826a347c16f8b4b871a0df435e44cf8c9a133a5a1c2dd05ca04c435e4027804e1af416f4b3fa48234ca11cc23914ea148c4be4b3b8a4e14944f14ab796762ad42fc8ab6967717f43008b7494f30b7453c82de964f3c947a64add899a2eaa53cc2b121d5212e166884a94273d8450949ada0222bd42fe8c56926b24d45a28529135924d62938525135524ce49a8527126526264c4852914f12b5632e865f16bd2a7628d852118fd27b60e58919923209e24ecc0f704f52756101843a93a70e541c18034892f14cc09a8d890342121c22e8496939b273456785fb15b927362fe860317b126ee1c182cd0e5515462a881d8935314a428e8b469327171c0fa497f940e146c4f1496b8a3a3082288c2c70a212566199833112e925462448011129714ac27e491b8b4a246a3d3c7a71e2214645834941822604e249cc0d1016123e647c8c2b0a4a314249aca6f0a5225fa499c52512f924c6306911c9223162448848539696214a495c3fb14bd249e28e8529184522a622c84e311512486433807c8dcf1b9c6d3491f973a13145cf491b88ea193a48cce3704f524462c5872a921b468c0894905899a136461f48ff89b2133462048fb8a4a279247cc51f0a42303a47bc5ff08ad23be019801f041923a62948c0c91c7116425b48d99e7e31f2463c525189d23066f2830a917f0b2c18b919323e20c32455d1f111470bfc188487d8a3e149453a48738a3627b2436c64f0d2e121a433c5a10105219684a8c4e90a729fc2628a8285ff0b2c17f92f702991cae09b872a907f48fc24348178cb2145c29e919c9017043c0bf44078a2e101a3e1c31723751cc693f83e3028e2112395c12f0069167628e8c0a8963149c28c8a06895f148428f8c0c88bf0434188442d8f8645e2178c45f107d00de01b8b43171e10b44ec82f117fe2fdc194c33306723e7429e81690652202a178cc01171e0bc44ec8bf706660ce428e816924c61d2c38384311abe2fba218c1f50242062a178c9d917ce2fdc19982c70ca619940b4845124c61d1c1788798885b00dc6008b43171e07345ff8bf7085a2f9c602857d0bf204d416386530672199428b8f9d0a7a370c4058dab15be1ebc3048ca90b3a191c67f442d858e0ce45fb86530cca14f42288dab05e315f460240dd836a47ac0e84037806e219c06e84af05e210b4258886d0862137c5f8443186660ce43288169086221742ff85f917ae0cf414f44b189be2e1a216c2f1006e219c06e84af0972197c25883390e5610b47f081d910a510b619983390ca210b42a3885d0a7217fc0ec8eb317a51cae19c8bf30a3a0ccc45f8bf31abe10b45f6853903b112c625c8b89096221943288d190e4217e45c644b18a560cd455d8b8d0c121a6c32289051e190bc601b886701ba12bc4dd887d06723f8417844af8d061fa43a284af0e560ce44a1833323c6483429c861102d2) (q (ReplayFast.packedGroup 6 0x9ec912862715523752462c37f0e5515b62b6848a8cdb08140ff81d10192163442f843b05b21214327866d09f922861a78db9231206d42aa913504f513767c184dc909f15b4244425984b23682404ce9f1bf60ffc75846f3a0e605647d040e99142435c0748f1a8d930e5c6b7459ba0da0ef483844fb9d3e3ac4753811d1bf506262e78d8e80bf3a8402f8ea882271d9c8794069854608fa00fcccb022601a442591930486007c2f984d70db613ec1a682a908c6166c30285cd1a660624496921101ee0b8c5698d4e8b37135c01b8153125a03dc0588057076d0aa6110821d0b9a36e401b829b055113ee034801f0be6135c089884b0486464c6db82e5242213ec496834f1a5642cc51c8a230d9228b227dc9d10be6464c31288c509ab35bc01b401f822601a44258243232612e427d84f7063a17440e38c3f1bd60b944e882210b36181c3128a41003e0fb426a830308020fec4278b370de62f4a26ac9d10eb9118e231890b1c9e08ac81f4463a0ce33a48154189831228dc2c08a34881b393c82883bd20990dce5558adf15b61fcc55d427785ae016c5ac839c831328e45168a25144628ac3288ad509aa449a0a9ca33146e25d41b98a2a822701a44258ba90fc903663f2810315520b72034c18901b2044c2068153062e01a43028607072e2b3a034c2770c4e118c06c8153022610342ef85ab062e10bc16d8be500d2071c52640698c4e0edc26b86db0d36054440480b7149a15c403485c5139529368c48db90c3920261db84d70db60bac8c48db922e2155403485c5149a29944bd8fb714c101a67588e7d1d3e38b46fd8e6f1d4e01a475b45c58b8a08ac6b845c59eae05547d4446384ee189c0a982d501b2044c20684d70db617346ea82b116b2118a154c397076d054e06c81131b6e0aa43028a7905b2054a154c0d90226103426b86db04ee0d3c0da869b0c4e145415485c523320d122e2c4d7024201641f18ddb041a0edc2e691e52166298a206c31d1be5044e06c8277040e07fc1028a6b09ae177c36d8d390b8a1704089840d05aa2024567c3b7006d1036206834e94d7036413b831d06360d3c0da8d471a71272e6cf8a6a81b309dc25c84fb063a17442eb834f1a5a0cdc6fa8deb14f2181c16680b7072e0834689801f07d20fec6fb89cb159e2cdc5bf8bd117aa0cd406c4df7872e1d726fad10d1a7109de15f834d0696189413b8db7061637ac6f984d70db6054c02c83e3041a17342d18679128137ce2eb868b0c8229e26f5c4fb09ee175c2ba8a790c8e1a6a6f4d2432191103601b9135081a0eda6f3cde71cc136c602c91810c9e0f042c4820c94c7298c5308db114d9379e84083c32115378e07683f49bb716ac6e34cbf85160a4c7384ca3994608ac65f4ca3a11e328c85b4069849a01a26c7d0b31b1d37667309087077a422a6e7c25d001234e224fc28b05260a4485243bb8776127a6e6cad51b41372e6048f2e82270c5c0894dc987f629ea6e3d02f0739370e20d8cb69b7b4b9c8f4834e9b7700c400f81389b73033c06f81d09b6f30fc1658d1091470b2c33a830d06860b2c33a88a29b672af457189951f6e2b826d5ce4b1ca237ac71f8e4d1c9216dc08e4da79c9639341da8e489b3f28f45318a651eb6297a659ccb31a05367673f85ed1cc910361cb9165081a07e21ddc3bb07860ef483e43bb877642126cacdf31bf20ed46fa4d8fa2c2298a6c4ce6f1d7217b47574d879ca639726c1ce691d4617b474d4d7787860ee47ee408381060d3a6bac0dd069d35ce75a8ead0bda39b247eceb11cfa23f475c4d6b89962c126b1c4cb1521021e18b80869abf2a445258f5b1531215642a8189041222326adc6d90d720ed43634d5794fa2bb46a9c0791bd924fe29585a707060e542d5869b1a82120436d492998ee151c644475d8eba24fc4948e88813712041bf809a89bb13742658c709a830c5c04386209a6f43c487485ed213534c642a818905c934be42a818904120b8c32684889157464c1658343115534b618e9193059619c41a083431b1a228a2c6c64b0b1a163c5eec72b05bd044e8cc8c510cea044a59cc1431521275e0a18b76909f2ce40a18bdc8de7050c7d086f313ae084c4bd46f389d604a437943738a4e04a41b98e1b109d348e0a18b729a4308cc57d4d158a4e1464506493f927e0ed47414d1381c64a4a688c2dd05be01648b448f5889e23d437e4d0f87f62f62686c1690679262e4c5833314b527464e882e49a0b170c8bb4cfb86ea33ea4eecc150a3a277254eca9d1846145c6154a058a42146c2948a048d47265c2948ae08b7714b475987ed15ae4982248c5810c261a8c24885ba99d714ac86c848c9833133460c4c7f8bf239aa5c8cb910a52146c4cd4b91932a147457149c1972214a428d89c097232e4428e89bc98931ebc90288471f8617c2258c4b1189214744f843e787ce3aca4f0c51d0a3627825b1ca110a3a31fa4c2c9850a3a2a4a40fcceb0fc6207a4d4c9a91356146c4d749b1936214745b149df93be149428f8c2c99f71ebc3c085970c6a11c2048c095012209f2483ccc1120d0f7634683dc97cf2f9c7fe909e99f3362444683950c4131f663e851d141d32fe7438e8f0bda399a025c04b197e09fa146c1ff051933b62be85971ef21ac204dc09b05bd339e2958ff099c719ec2ec84d694ff408c53f4ce18972) (ReplayFast.packedGroup 6 0x3741b5801f017e0c5c043831d022613f4240847d08ea24fc17186470c822fa412488610bce18942fb88bb02e2355c0f88d53161e2ae45828f5b164507c66af8aa682e3196489387e90fd61ebc0b881f117221b4c6e58f0d133d07c6452896b03ab267c36941718ca2256436983b11e1a25aa089c0dd017e007c36d829f02da044c35b87ce82db0a7c00e80330ff635042418d328227037400f8821017e021c4e9801f017e021c10c86db053e03742f38821063a177c2d88113107e1a6c24380350c4a187c16b8361081a17242318dd903aa085c38992a10e1a1cd447e8825048624b2089c0bf063a177c00f86db053e03742f383170d32120c17186410c96090c089811d8dee10bc31341138b9618443118463125a453206ec0dd09720eda06ec01f017e037400e80331a820c7418b83b709fa11fc0b681130f9e21841f6805323da01f2089c0bf01ba00cc1db831d09fa05b408983ed0b4218ca089c0dd0066007c05f801d1a820edc18e84fd02da0b340eb85df08ee163c2d883171042053c0b890331baa189432b85c903e20eec26e811d0226050659c8a4a823b0eec618801d0172449c3f487af023a30c400e80b90281075e302858b0b5d037605f8087063a007c10c80dd09720e8403640dd817e0c7400f80dd0f9e0edc27e852b02da0c0444640dd817e0c7406e818789fa0eda06ec0bf063a007c04381fb0bbe086441083170a56223409b82d70e561f8c0b680b901ba061c28986ad0d7219f412186b304a62bb41b88b1c830f177c0a786950c4a193c1b484dd0b920f4c1dd81870227044c249822b077a42820c3cb3904a105b66ad829a81bb19641a8814f186202e406e85130376063c2f786ad0d7219f434f8243020e012403186b304a6075c5c880151b421be419081871aa1037605c8c310bbe196489387e90f5e1f8c2d886950c4a187c32783690b920eec06e811d823a044c0b682290b3d044e6d3822706b503761dd83d3029e137432c91270fe21bc412882ed0d8214e41a4811302da03720fdc6050b5e192c2c481fa87f3297c5138a6d12f614a419a86d2842f227410b8285219904761dd811d092605b411583bd217d04761dd8d951b56089c8508e75023a39da0a0c4b9224e1fc4378812112b247fc6d089a9028205b40af43b19316335a124c8df003d0866326845b03f71cac1714171803e11fc34d4141a09e050472c8e9105da38920a0c14102e23f547da8fd11f46100c7ec417183560bb481290631dfa41fc841822d011231aa0a0c14120f105b61dd83b907863ca424990a12096446c0fd889c8227053c1a88121175e044a0a0d0f721fe42e420190f882270d2426e904f19a2090c65b87cd093e10740af8ccd24e249ac950811305da01e410c4113a1fa0ec487b40dd9d260ed474a40d98876254205fcd31017d030e06e8102817f19b48c982e5003e036401682dd017e26ec24085f3022614ac323869b0c9619043268171121502fe223801f022619b416e864d074213c429586470d36036425185731a66464c01b82dd0c8e0a6c1729211175e071c1a782cd0486157c30f8d13068a226c14080bd119205046e440bd818602f405f8b67085644641fc9057224a42ac89190cf049205b2251c01f022619b416e852b0c8e251a223c66d05ba19343238641232605c69258171069d0ba62cd8e5482830ba46328b99088e035c0a08d3700c20a141e184a307ea06a480643db87b627a45cd8aed184e08cc0b48f8a8cdb036439c802d003e044c29588ab00ba19b4450805d206232e490883e68cdb120433682df0c8e34ca455c1130e7236f400f852b11560e8431f86450c921a2c2898d331217187c93748ab8226007c39c84f10eba00dc295860513e513768708d7709b909465238977144629245258a3f0a52094239cc01f022603648cc92110e7212041f385ab20610f9e30383e68e73007c8cc812f0596044c29587391a66173431d88a38d0a45e239cc11301b2007c45183a10c7e22ac10f44479ae6005c6c38cbf121603cc15a8739088d242e6ce8e789147007c08984f101b2213e8f888a30bbd1a168f28d99069d044e00f811323260b741728647109e120c342484f8226464c16e884f0be6192c326801f090a1a642d7803700da35ba427c01f05ca0b74323919308fe1a1634d86251ae915b67a28b0f15722b3458b8b051112269226ec9611c4d044e26e856d0b5613f40368553076e044a2b6c01f09ba13f403686db053e0364477856d00ba0e6a2b6c4dd0bbe036400f84fd109e04dc06288a3159d13762e880d9003e137434585d70c7e18ec32088ef053e0b7c09b839b01722244242917b07da0edc3b3890e89bb03642eb801f0cda1a1426e85530ece1b7448585d711de1b7414f83ed0ba2083409b80550ada2f94487c90f0c46224c3d4490f82823c745ec490b803a460423b8cb889bb175c336875c80db137403648a184060e0c485435b86b639da336c05d090232e206cc0d9003e081c33688a10c12144c31d890f0bbd23162708d62914319b415f8609020606d48c781d08cdb231404b866d057e18240818d67039e0024313466d918a0afc00f81ff040a025c485835f11421a541a781b50d3219b2485c6bd17b9231610281ff003e0afc12e8609020610ec4858513039e191c89a891905be23143f6490b836a18246dc91890aaa))) (q (ReplayFast.packedGroup 6 0x5ec0ef891323e610bc15483ed17660a0401b84b90ae61374668807f00f2005c6ca805f1b661d0c6f180bc80ff0e5c1b7807f002e360c53d41d7803e0c742ef8673039e1f6c324890b0d36155c0e0c575096906062c3811281bb012416a8087063a007c6dc9189030213fc6cd86db01ba082c10185a30b52044c0c340dd8db601240c082db05aa021c18e8317003e177c06e811f83fe081469c85c1022503761cb891306920ac447780b70a120fa408f80371bce03741158de883030b6c16a8087003e060410582030b4616ac2d480110d2e3cb40c3c61d0c4d060600f845905b60b5418e83170bbe19cc0b890350916061c5fb41718d321a5c6ea8626823f047c7304153901213ec59b8b7f0fe62f6a08fc8091c2235ec4d581291689037606e8de7023e10540aa8073147d047e4048d7b147d044e68382f1006902f673d8df9049a39b203fc155113e3dcc1dc8f7680e73dfc6b28f708093007c024807f00e60bac30583070c8a18ec3218647109616bc17183930272043410d807d226a414a039c07f009201cc00f811305c6191c05e41138c0a138c7ed85af0c8602f62ba8d3280e701fc0248087062e007c30281130b5e01cc7ed811e80e718142a880730a26178431d8e4080ff012418e831700fe212c05e829b0c8e49342ef803705c6186c6ad850504ed02f602480bd05c6193432082cf062e007c28487da817b0b5c0b884b900fe0e5c4258049010e0c7418b801f0bbe19cc01b83490ae6073c0e3878b060215d45d78cd10f9e2d6412183ed0f9a01f434d861f0872039414080bd0fb611340a98079002e37b45738ae11722210c5754153872e0dbc0a98ded00c2333496c8737056a40ec7878253212105c603f8397017d01fe024801f062e0c743b485de809301fc02483071096182c18e830709fe021c18b801f022616bc1c083930d7a00d431382e3021a075c25a41138c92192c31e85c705c5012618b801f00920b8c320831d00fe021c5f484ce8093012402d8113027200c41ce4113809201fc1a4918924820a7a024c317063a012427f8ace80930b5c03f8087062e007c4108137069236e48c4878b02e20a7c5d785ef0d72460c35686b50d3e17a4357818f020e0d44024822705da060203fc087063a0c5c00f811305c6193432386410c960b3c16681c109fe01cc284807f03f611f4485869a83f7122c34c862711c6075e0db925080e701cc67c41c1862e007c089811f93260b8a089c087063a0c5c00f82d70692047c27f934d026e044c410816c82e308741118033230621fa0b6c4590bbe19cc5ff887e823f0c0418b878b1b720d2418e811f1b36212c7ed807f08c605b4498823f125a28ac5188a29087a289a0b6c46306de3a7c7939049221e43ec7eb90c121020184044829103560bb47738a3d147e29145258495148d047e8c48349010e007c22c8821026e047c402816d09062cfa0b6c4850d3216ba08fc1371042007c16b8087063a177c339887f0d2e0702036d1930689007e036801f0392021206ecfe71aaa38b204dce7d21920ef4862406d823e03742eb806d003e047c06e816d03120c7440e81352266026c16f90310c8e218208fc06d003e05c408f41898a6614d41cb4171863a1a2c2eb863b0c8246e416f8135072d047e036801f02e207a40c481350342047c2434189803e07a403684d7072e1b6c8db417180da007c299853503d20e5a036c06d003e037418e8d1f02db073427b40dd803e073427e406d81ba01b400f8d1f039a173c36d869b0c4a0d3c19b88611a6605b41db81710ba20c6c34588f30c824b4c0c44171876e213c01b40dd803e0c5c18e80dc82db007c8c985f301bb07a4567406d803e14cc29784f700da007c06cc5d703d101b605f801f0a6614bc2e7806d23a20b7c320868b09a902fe1db81d680db067400fc01f017e0c740368d2f1296215203fcdb9043901b605f8087063a007c06e82db01b201fc25c806d0a5622e4246811f8c8a116c02e829f0735036610185ab0416036203fc0bf01ba0b5416d8087063a0c5c00f85df02da01740b8807f03fe0afc430843b0376061c1bf811f249a0d8c66741879eba01f491091ed1c6d01fe00f80bf062e0c7404380dd02da01742ef82b120620314448814f0fc60fc414f807f0d5e1acc0bf818f0bde1b6c34f828b034a13f42af86c70db218ec21085cb07ea188c91b86b482e3177c34b853108f240c46ea8d3882db02fc18e8317006e007c05f80dd05b60c74043831702e2122c42f864508b6117414f869b07da053c0bf8be503e607ec10780b702da196489381870fde1a0403c822e83f7192431f890a82db05b403c801718722d3c60e814307b507c66048953133d061e89387eb0ca230c44ac86d30762254c4b54171817e007c18e852b030d047634c81df023905b60f88a7c81bb02fc18e801f01ba05c40b6806d0a5607ec1c1838f1a660fb465e42179ada22920b6c171003e208405f8087063a085c1ca8383127e00d427e86db02d9085e06e81fb817e075e18e8317006d05c606e80bf010e0c7418b801f006e044e0eb81fa81bb007c05f831d062e0374089806d118a14ac0b882bf0fca218435a91f3253a1aba0b8c06d0a56231425c82171a6605c210bc21706be3d748be8eb2842f18cc1a3807c82e30a7c2f384e11ad601e42658c1d140631dc04e86c28227) (q (ReplayFast.packedGroup 6 0x1fc0049199025a007c33b82cb0476464c00180731b5e03146d884a1062101ce00f80090cee01fc8cc823b2326083406281e51216185201bc02b0419002603f81cd00fe000c00f80090c8e0b7c09a80370bae000c03f80090c8e0b7c03982bf00f3066c0414073803e01fc004864700060b7c09a813105ba1a5c31d86950c8a371c0cd8921083601ca01bc4ff0179002603f80030012218415f8103033e07e40e282a10689009e5a181ff040a009a004c07f01b201ec001834f003e00b403f81c5068a0a940e48d130012165401b86f523720e5c03c82e5197223bc02a80c280f3000c1a7802d00fe072400f8d130012189c2fb86f5072e17446d781c5068a0a942ca8079066e04c40cd813305ba23bc061c75d018504ce25c864d0c960b6435e83970cde1d7425b8e4506061a1c7b5853907a604cc380882f0cca0cc4592413382a62cf45fd8a670cca084c09f4037800601fc0e28079003e00dc09982df0c9a190461e84ff096504ce001807f026a06746cd84ff236e1b22061c3e91256035c687407b80fe000c03d80c305bd01ee09982b1000601fc01682d911de1af402a816d01c2052c00f8d1310a219343208625229e01cc3ae83fb00f505b627681b516e901ee5bf8b37067201ec7df413380fe000c17280c38c4a185203fc003003e01fc18f81330c8e0b740b680c3040e0afc0819221038e0d042ef85550c324932061c16d0006030c099416d800604cc32382df0c76191403f801f0f161f6a099c07f0006007c099919302da19dc165913f040e05c46288d1108c21f6a0b8cbf70a9905b603f800302da0d3c00f81330cee0b2c11d9199232605c418881df02f645dc2c38f2d128105ee0999193003e19dc00182cb00fe05c48f8831082e3007c8c98677059608ec68884590a9a21bc8c085a5041905b600f81330cee0b2c8c9807f00060d2c0e3816d043e153489f820717ed05b633b82cb047646648c98c511282344401483111b32161c40d81710a9e0ae2099c07f0006007c0bd834f039e071c03c816d0266344c6e7416d9a6615d42b884b4826701fc001829b02da071c03c801f20621534099417b80fe000c00f82bf005a071c27680790a9e07640bd81c11a6505ee03c8133826629e20b6c07f003e071c001807905ba04ce32686410fb501fe00180c700fd030e32382df2422020c05fc34b0c8e0b7431d830d040222fa043c6970d2a01f49208dc280ff000c00f80870cde1bac03f919904760b2c1f189411a223df4682831080ff021c03f80030186007c33785d70dd629e4167864d017e0d3c0da813319a902fe00f866f0bae1bac05f41538eba2ff2043c07f0006007c0439199047605b412e829f02a505b600f8087047646648c9807f000619dc165816d08b204bc8c08db120ba08320b8c2cb14f1047e67284291391047650d8c8917922e1c5bb40d79946035a043c08700fe000c00f811d069e04cc08f81708267181c0e18626823b021c001801f02e2000c043807f0c0e04cc16c801f0586155c08e417199520b7a099c01f19520b7206ec1f11b41021e14f807f8006007c043866f0dd6174403f82cb18a2344423081ea80ff021c001801f0cde175c375807f057e02fe53c802d0c9a462415d80dd09d9021e001801f010e0afc05f9193233208ec1658677026605b627f8d110ad625020a9c2cb09fe1cc2099c6770596116443791810ff1047e3c590c2823b13fc68884b4817f021c05f8537128d02fe8c480870006007c22c82c3057e00b415d80e5017e0b7c32080dd8366156c25b40bf810e0afc15d82c3005a03940d9801f026e04bc05f855b08b212dc25a864108fe34cc0b640bf8696021e001834f036a007c0e880c9010e13fc22c807f2326466411d82cb0cee21bc8c0812f08fe1634402859110c223ba043c003069e06d40e880c92312007c03f9193233208ec165808722d2116482240878cee0c440ef884480ff000c6ba40798f161f72001c003039a01fc03c8003063a007c05e84ff026a191491c837f0266190c31d808706920d3403e877105f902f68e38d9b0db501fe03c8317003e191431d8073197901e600191b9000601e418e81e880f3000c03c8189072e480409a886117823eca03cc003017e0c7400f8079039a13fa03cc45919e9000e1a6800280632cc4018919080e73e0401883ec80930cd404e8262802f278c4f3899513d240e44d540038006012416d831d062e007c00b820b040e16ac2d480730c8a18ec34b834900f200c48c18939083501e62848b310fb607f2039c01f010e012416a8017000616a4101820b05d6060402fcdb92312061a00bc003063a0c5c3038017006e0d2403e8d672482356a00bc003063a181c2ef804905aa0c5c00f829b053e1a6c27f811d02e2118428484b5036e3102001c04901ba073c71b834905b6017c1038017037617bc35a869d0bd219f45f2818500061aca00bc04900be16a42d582070406082c06e81cf1c6e007c16d81f505aa021c18e831703021a6c479857522c6164c1db89cd07f2090c1b9807900fe02f400b815b00e502f65e884d917b501fe1db81531b5248bc849822b20bd01e66018b41180a1fcc5c6405f8692017c34a8d9280bf0c742ef804905aa021c00f811f003e012406e831d0bbe19cc16d81f5072e073c71b81c70692157c18b82b111de14243ed904f03ae) (ReplayFast.packedGroup 6 0x33ec00b417f966a27245e48bb1159a2e6c52e814303ee027476c411d86b6047450d8a0d1372280c4f486530672382a08ed0a9023a194c38c91c302fe2d843768b6a82ff0b1c19c885d05220bd208ec11d16ee3224494862b067205a443c404d809a05062e9800281372a445438a5d09820a32026c307009a026c13b82b504960aa426385f501bb280c5d8832916c1026e61881d70406196412291270fce1fc48e1877d04c607c415c833b01b90136171924f0cf20c1c04d81391b76013412483ed1241026e16e814f00060ecc18382e3249e04840bf867909de07045d281d3122a33ac29c8fcb06920d341f28c3106d611ec03e843721aa193c0f785790136047c15d814103860dcc2cb81870f5a2ae45908b2322620ce430986a8813730c432c809a871f04d42998cfd071e0ede1588171853e32b402a817086bb0d841ae4239962a17e458841d784723c7c0eb81f717210ec611983a084f70abc2ef83cd0835076e15781db04f50dc61b0837084ef09dc54884c7153d0e9e4c68a7d013a28e21d2cc3319120f6464f43a19106340a1c9cb2104262ae21aed18119550a7e1ae8f9a851b292c53e8aa315222a1c55382c706ea0a7a01ac81d026a217c1c6837d051a00d2008c1350a6600441c58cad039202d46cb8392873b2c641988bc4873724048204395872a2db2161ca8309b20b0a1cacb5303ce2d221c9c05510510e2e1588820848b09dc89387e90fce4b5c8d38393048a28dc5188a29145e0f641c54245874e09148054393971e295a008c003026a18b4299849709ca00421c1ca3b14b2197c1c1438f8c5a1c9424b897f05aa246a1c5ca2d225228ba1c1ca5114ae142c527421b84363cba1bfcd81190d0dce5cd8bcd14ba2cd44e48bbb179e2f24566809d07b2084c0fb8eff1cb640a210dc21b10c50dc65fc926905c50dbe32f82c71b890da64d3833118150d8e1098bb686b70d6c506851b13d10d6e294851d184d0d4626f8adc802f005c19a833315790d1685982d508c50c860fb807e81bb03740fb8074863f289452b8a5b074a25e2183c5d900050c0e11088f3248d0bf62be9089082d0bde5de8bad080e2ed2176c4df05d90bc670b8c5884a70aec62c8aa31436327463b8b7704260b1c27582530efe470c17b42ed899a27ea10fc8b5043e2cba15dc2bb16c2199c5bd42bb8cd219ac63c41419472050420042b996262bfc5598c6d158907c689387e90f5e07dc48081f11a0628745a88c968497092c6448bc902d2286a101c56d03860aec0fb8202856b0ad45af81f709be133457f427789be133454540758ace01d2131c99f1e3e3cba122c5170a4229ca10bcae303ce2bc20c3c187112a08c40fb88a50f5a1ed43db91ad0e0e1cbc1308217048a0ae44f4424590ea09da10bca0d013a309a0e1c11f12d6098a04dc09b0386085c3f49127048a13344cc8b0315fa2b0443a8705108d09162668b00842f1ebc96b8217108e364458f421796362b9c58488031601070e0c382171832225426691f316ba31d46398c6313fa084c1ec809d1dfd061e23191f31259026e04d8b91145a25d45118a2f144a13340c3409b813613345448981151e29c45c08a52813724b48f9809b048a03ac12b81c320563e7c7fa902d195d0aee08f82bb14710bae4298a9f152212ec54342c3953629d40f38a8285772a644c6851d15322a9c4c68a91149629742888a7c85732834510880314050aa61548b16856b2d7c26f82a51a061eb43a98009099a2bfc5d5889918c10a962668c6e840730c40eb82a5023e15b413182a904060ad415c87ad1a050ae68e182b916d632345dd8c69058e19a42a042b98ea6469c15c8899169e3ec460e42b9966a3ec45d842b5979e31ec5be8a211112323a154cc711786320c64d8a150f2e30ba152cc3115aa07c46e6420b97d631f2101ca991522292c4c6888914b9075e79181d71e3d01d656282a713390046101820b002210ec1c58074854320845fa429f8cd6113c2be87c88523050c63442499b760f8c124428b943e14a461b4277813a2e6a0c0c181193d098e6198c9f1792286c5bb8c89163a144463b425393ae31da128cc5909a63252125cc95191231dc7af8b768137433473e90c50136419c6668830848b3cd47898dfb1e623cac2018f00807b00f412242498b22362a121c67b09c2215a117c62f00fd08a62bd85bc844726442938abe84330864293851d15e1087e5b2895b16b9087648f84bf09a22eaa10dc65b0cbe2d5210cc9970a32266a100c65109b211446da41fd8aca150c3df41fb8bfe180457241eb85f230820f4c60703bf0e148d541d986ea370412541d79d562a720e7c37d0e55070e74b910320f620c488041c1826e02fa0c4c5190a4e27e20c3c1691b7d06065e48233163905c60b88cac82f7308c7558c2082e302d406691de82db317c6908ba682a71c5c20487890eb2119a09fc6650d4a1ca44064133826617fc3008ae082672bd43018c0c81b33454626851d13ed030e30085ff132a2af45568ae506522b8a05fc43b17e502f664c853f18f1020e2918c1e80ff194c709407b88a2225a03cc4d913a900de27c8553006d01ce5e38331163500de78490f2803f31742698c988013133426f8c168007332c004807f0006466400f8079057e02fa00fc07f01b201fc004919900e6464c11d8037003d01ce0ce8860803f))))) (q (q (q (ReplayFast.packedGroup 6 0x912026c02d02ce000c30392cb0fd21d143d786590ca644f40bd8333044216148cb9229009a094c10c8291870a098a129d023114a312c1b58262844317e43008d0d161905ee96587ef0ec2088c604833512b20da412a85d31591059e96587e722621fa43a2865904a6059c05f88e7133a266c0e1898e817f3d4c0bd80ef017d059e32c8253005a000c303867b0b2614b489e82210c22189c2e9827b02cd094e4e38991204625e2111d2cb0fd21d1432c82230a3a0af436985f91595088e5618bb920460132110d2cb0fd200b46ef8c49136d02fe4d88523017d07ee4c285231e8105ee0bd85170a3a26720bdcb070a46266a05fc517135d00b600b81f3005a1a3c75586910b26000c129865325961fa42e98220805b164c00b81f3017e00b40bd8046805b000c2e98593017e094c01692cb0fce44c414885f7057e07ec15282bf25961f9c89885f70446047461142a5823a2d1a148c5f714ea0afc08e8a7284471fbc3b0857b23363fda0fdcb4918561fcc5c9417b802e07cc69a8a12805b164c0a08253017e05ec016801703e61b4c7558222805b094c05f860103f6265401684da82f7005c0f9868f1d5605ea146c5d31b72462430e8d3884bf14fc4fc4253817e097c12942778ba6322c08e8c9684bf000c2e982bf0c1217fc00b81f325963aac3f3913104be46545df811d176d097e50889b51412070c4e24253802e17fc05f81f30cb2097c2be8a1318121b4a122c5d3134108864f29197172d05ee574833513c902fe0018253002e07cc13b822103fe081412e80bf0ba61964755817a8443005c13b800304a607cc12280470442098c1b58be1217a26a2122c01703e619641229147066a15f45754221926a21cc4999039044105ee0bd89e51b02303a13bc00304a617e46188d390ba6184432c867f0fde1d845a68c350d9629ea131c4ef19d5094e129865f000617fc00b81f31d56097c33f857d0fd21ebc2cf837517c2011c60481ff04ba081405f85d318b5098646988710f59094e00180170ba607cc32c85ff04be3aac2be8b7884970dac87741e78a8e079a124c37508e1091632c89e712fa408c4ca422f83ee0982111cc2b0a462792110c6a30a4a149c4ca403f940a00fa10dc2cb132507c60df81f0842f145c4f0404fa2d6013c323832283fb0b6442841f185fe472a016c02d03e207ac29e8b1083e307ec2ff853d15c500b630081eb0a7a00b20f3c4551249053e69c86110ec904ce26f82a4802f005c30482bf0c4e1f3c3f282a3060220e208ece5f0ed5030e3088dde80eb174c50b4047845e218a00bd193002d00b678f8c29138607c200bc0030ba6011c33d8003005a2fbc00b404783fa196418380470586137c183807510fa4b2c3f480c311ce0e0a061ca2903ce28aa03ac30710fa030c51983310705011e96587e90f5e07f4183867b008e3e5c1cd8178808f07f496587e9008e01d43d7811d15ee2e8c47c88e6823b240455787f3157d01d696587e90dca1ebc03a88f915d2239c5cb4075920201d455e404783fa0c1c257804702662bd410d83311741011e0fe8307095e1964023821b25961fbc3b0839d023a0cc4597825500e5047655a87f3158d011e96587f10efa1f9c8e187e90f02000c1d983071c72085c0f5856f008e053c8d7811d072a1c9c64841fd839a00b433d8016829f1a340fe88171af20ff41aa409b829e026a10fc4d90265085e89387e90f0204cc3e981eb0c02085a107c51b180d080e07686d683e3180c36941ef83660c2a0ebc4e1099a273a0e1c3391f39061e21b857682ff0a4c43d404d94862a5c51780ef14a9005e00b83070099053e2ff86011451013632c814f00064b2c3f391c302fe061c1b481c3009a0ce46ef82c70ce6375c1b782f30c2214e409d820f096e19242e541c3a5961fa43d781c3137e075c55e84d90dc9075e19a88a506ea26f20e1c68f25961fa43d7800308b20a844d089011b2226441b5879f158a2b0c0e0c53d09b5061e0bf86591862218c4e089a90cb2218c28a92cb0fd21d143d7833924c6375c28088e51722408c452836b1206312a0bfc659133e25ac6188862829f256406180030d1a14544998b8912060dac1508399131104765ca8603158d030e32c92cb10c61fa404d82bd0bfe28a2026c3690fe6268200bc04d060e005c08f87f5119e29a4391876d0186047c467811c818727245d384eb1761005e183804d002e0b34326800317e6233c08f80c30ca6092a061cf230e461df408e89c917622f0c05cc4c71ecd026e519860314ed0136183804d028230c404d80b911f624cc49a8eab0fe607dc11140b98cb2218c4df81c106d1026e4cf88e9120a3cba03ac7f3155901360a08017060e000c32682cd17e62d2c167814f058a088403a82d7013601341b4899f12b22684755821303ee3e840a187f31581013632c804c8137030c5af809a80eb196444684890a2a12e404d8f2f06d2267c4ac89a1224e15ec75582130fde1f9c3f881f70ec2470c3be8ff705e61a8403a409b8cb2030c89382f711b21fa4360894325ae087c8d7404d83ae218a00bc04d030e005c00d802f05c60434001830722da174c05c817f14d219e411082530136243435686af03ee0e4a00bc18705c60c1c09083dd0cb2005a0e0c95913420e6475587f306ea30420c3c8210099005e33f87e91862218c4df899f12b2) (ReplayFast.packedGroup 6 0x2f3450f83331642493c04e8cf1013a180c3498709032100ce8c983172332046c0528ca1179a25bc0818b21046635f414d83070d0a00cc460411b868602946508a1f179a181c08d8b21046604c43138347191a484c4114131979a32845908233143e25bc449917509ea10d420880eb0a5a32349098c990a7a401208dc34312de0d0419b8a1f179a33743f28d3909ea36340758317120e081c8e7829b202a037c05e40eb82d23232052d2f30596466418b919303c2029489a8677118101be50f8b2101d601bc61b40eb8b26287c2968607053609ec646920f02d22f32037caa503ee0cd400183f1013a01bc62e88a702521c7c038c451191901be294826319420dac2be87bd07b23232034c3190ce2000c03485d505c204c2034c4c3000501462d786950c9d00060018623000215dc34c85dd0ba601a4028852f1a123acc30881c7062e10bc03782cd059e0b540a5922b236a09e40f380b7068a3574872406f8aee3acc0e380690bb2177418b85d300a21a5c68483d106e208dc33c814b042901a602885770a5e342475985d900d20b7416f8059027208dc1e840698c460b2c0e38d47069d0146962857719962e94759852f01ea01bc00086991a12184417282e322da192c16682cf0596046c02885dd0b5e14248da87cf069a01a48b181810ba610bc0f3807121ca23fc38e896880e324b495b82268003000475985770a5e005c1b485150d32342431180030bb201c401680eb043e0752075c01703fe0b4a038c0030bb20c5c165834f243e29e2000c62300020ecc00140018aee14bc7598017062a0da428a8d090c22157c00185d9045619643df839300023cc484590c91d6200e45c1825b04b1000621180eb199a11243bd929b0fbe00040388f2700b208dc09c422b800617642bb852f1d66005c34c831506d2157c96290b3045603ac16d83170b8a142401782b105a748ac16943939d664b1400b40eb9cfa37ec75b8e6101d60a140328089084611243bb87d50f0e38f40d68cc71c5908ae84590c904563ac2072c1c901c90e3e26982c284c3184c2fc826087130ce4393432786720c9a1c1d1e70aed0dce2868ab886d303dc71b4355a17641ec1158e96867b0c5c063433b9e12004446c432383ee292a0dec3231a3606f2191c41f07e61eca190c3b509790a7e13a829e863f17740014227a0aa432c113908c861f3db4445815b02ae388a124c63f04910c2e1e98cb281af025c04a886b01ae25ca17fc5ab17150bde19b810283cf2a94553858103cd060650d8bc919120e940c0816920050b86279831a85af0d2c169425f8a7a097a169c9d912310b0e69f91bf0add0a6633b829883cf2a4453e8a9903ce2a9a15ed1a90add0aee2288ee922960dac3a442b986d618a2110c6750441088e2e9868481bf19dc8cc82cb061a00cc06f860903360674912869a81bf000c1658677061a0c448c992c5233208ec10688ef03ca037c66183ed0446066c43342238596454c1e840df8006181c8a8819b0a6a179420d83c9232100ce165867706220c348c992c52332000c11d8d1109ca116446880df051a1fdc927803304450ad632988f6827b49dc1e8400d965a00341b583d3102904c6165813123a204f40ff8b8a85530aa4541851915250aa628b8a80854b22148df80b882a7194c0a94131859604c415282e10562228a098c2cb17164744098812d018a45e2152c3e3027b04f48bb845f22f104f6187830d027a00920f7c1ef04a50a661698f9084ef3dec3534253a2163e1a124c6490c9a10b211cc8eb049100fe502803e8447464443342178ca620ca041c5230a2e13144fc403f807e085c04142219b4604348bc41cf8eae036a0bcc0ad0712276a06fc4e508b20b2c16e8059039e20b48c5916b07a102ae0968c52814b44d4979830c809f037c070861c806314d40558d48802300b40e68003005a19ec02784b900622074299813517e2088424388590022191413a4031809e000c0168031002e07cc42085ff1d56174c0bc4031897219ec29a8607236e4544459821902c62dbc6ef80310c2201f431383470dcd013e001802d0b26013c454813517e207cc32c91270fd21f9c3d791311a06088405285f70bfe30c46168c25057e0472052c1f305aa04d4299881d0b3e2fb4052836b0c8a217c1c742218c0e0e14399404f8cf6164c016804f002e07cc00186592596254c3f3913104420afc30482230bfe0a6408e8c2c8447164c33d802d009e000c00b81f30cb2254c11082bf0c124b2c3f391310fd21ebc469827684434b2c3f487af0cb2254c4ef85931862234c36985d30471013e00185350c0e46dc8a888b30392094c02786db018e13e411185d307920ac4477822124f2460c8be8de084a7191c29a82e30fa21b6c1e4819b203109161c28cda84732f2c1988b1e84470f2459642218c0e344c1a391750c4d086626f84d9173d05ee300832082cf05a43b9404d870a0862016c02d009a05ec0b34219a2821e7a0bdd2cb0fde053e30782bf029d059e026802d02ce05ec0e1c28d000505ee0018593227e0cf40bd852d0c1e19ec69c85d30c2210bc13d8ddf0d5e296c1098bca82f72ccc5b44167809a26dc4e380bfa336377a026d2cb0fce44c43f487450ca6164c0018167009a05ec05f919711e217e455b823903862c320bdd2cb0fde1d843f4865304460c7c604836904aa)) (q (ReplayFast.packedGroup 6 0x27c1ff80ed012a060c93387fe812b0d2c834809f1caa01841ff80ed088a1ddc3968095013e03b40448d69014641dc14a87870356069c7d08cc71ff1028e3ec8cb10aea000204ac34b20d239540308089257e068c37182950c4641da049d0690126025404b8ff920b6104c19288c280b3020472a8efb20c2028c3ad80811caa418477d805901470ffc368877b0f4220644008247049a408405e907680b3418472a806107fe0114044926b25361f7c464822d01463d4402c80cd20da3d441a984210756036c1d7837b0cce1194247857b027237942cc81931f421eec7fc81a512be08a2066cf5100c20404086810f1f423fe40d2895f20da0d4c21083ab01b60ebc1bd86670b0608a42cc87ba814704840aa8fa120da06cc1d7848f23a20542040cefb001602141e7808120e5027e212842320ee1f6483a4051801645aa012c089047e48ac1239077013e0a5493d400b804a034406680cf0aaa03fc77d90610016091c126905b03da08fa005c00b0da2033406780d10aaa3bec07d8e55007241c40738cb5198a028c835906f07e21b52005c0e91ea2033406780d10aaa3bec07d8e5501ee41d401280eb24d605547d081171562123c83680512146002a074c0f720ea00945d78ff903520b6406680cf01a2155477d808901f6395401c80ff20c241c407b9075084603ac07388c920421f7c07482570d8a0a249459077198a028c08a906e8017002c83740f7a14e03dc835907120da04442529073087e0752088c0f720d641c483680250c82193406880cd019e12cc2aa8efb07fe063a07bd07101ee108483640f781ee41cc2528fa10796009472a81551ea2044402d8481039204e207bc0f709720094320864d09660094320864d060a045c59840f781a2033c064906901ee3bec07d855b1caa4184143817f20e607840d38ff902b62ebc7a841e19caa00e4044802501d6039c86b88c902b60b647a8417fa0d2032406880cf0ab6418414380f71df603ec72a803900c20224247802501d6039c252906d1f4206ac37190d702aa4bec4648f512146078c088882720dd00960ea81e120e641c4012906b010310fc836402582fe03240688081019e156c07d8e5503c241cc83880cd1ad21bcc0ad8f51004a043425584a906c20f040c0906c82ff020483883f102fd078604080d1019a15cc2ac418f81a241c407383210ef649ac3d8848f075d06068309021007a4bb440c417f87ee41bc1ff91e720d50206040906d00a3033406780d120ea155477d817f20de014406680cf01a241c42aa8efb011203ec72a806101fe41840758181048e095c126902120b60efc83b854512bd060606680cf01a241c42aa8efb01f6395421180eb01ce499c3d0417fa0e203fc83080cd019e03442aa8efb01f6395421180eb06b20fdc0bf8cc50da21b349358755214614ec1ef417f819e091c12b824d03024082040d07520da03dc77d80fb01fe002c0c7906e801703ec72a803901fe41840059071084603ac0738051088602043bc88c925161e84123824d0179014683880d107e20ffc028411587e20ffc568835f20d5014636a906a801741dc0bf808900ce41c421180eb01ce03440668d6905560a2456c877b0ef21ddc94d928b0f0e002c3ea80fb007a06b48348ff91caa063c7d0803920de045402883f107fe052c835830922fe4604413403d9caa232401e902083ab03dc77d41bb82b63d420c7ce5500724184838842301d6033c1fb82030102091c12688c9030333bc82d417f81fe418208dc6a120d103ae1d9907105d241b41da820920d502f61df905a80a302840c18d7e801f1454028919301d6046c00780110179046e18e869b0c8e0b72075c6071dc50146771860700a202f61838be680a31454028800f063a1a6c055d2c5018d014615480510cb2408c5f1405193de3b8c3d38051062e47445c5823b03fe02aa053d21f069d01464f78ee30f4e01c418f800f00222f9a025cd4d0e361ff2021c2d10625001e34b860d017a001c2d5826b0835001e05e92f300e206ec0c786470c8618ec32283f10c1a091c02883870702012c90786ad0d5e0194003827f0cfa1684021935b00421b6436f81a902fd001e97986af00ca02541f88007014e099c03e86cf0db21ad420f80f3050a397c36f84f50d8e1b741ac83a303521bea05ec6431a8a01c4306820704fa25b42828007056d01c666985db000501be77b869a803f2f34183806f017a31746508c9d003e2dec16380710e8e203433283390d4e1a942f6832f0a0e3232037c0bd18ba3274650806f00e21f1c8cd85f080e315f4329801f16f60b1c33280710f3102f6650801f16f60b1c03782bf0c12323405e8c3722c60f640758c9900060ce419488e1143e29bc63c40eb8a2601f43679221039a03d205ec0bd19320a442ef40bd803e2dec0378c8d0652287c05781e9000501be5e6806f193202f450f801f16f60ca4646406f800603ac63c806f193a339c62e801f16f602f450f8b21179a04a4646816910ea33dc8b7406f817a01ba075cb21017a287c00f8b7b179a0b1c19c8dd10e7a1d14075916e817b073464c8b21003e2dec0018ca1179a0f5419c80ef18ba1d345378813017a09da019c5b51f39007e01981cd0236317464c8877191a007c161411b8f8600ce019811b02630c5c3048103014a0b5a08dd19902420c5c019828b186e) (q (ReplayFast.packedGroup 6 0x34642b080f1007e025c3a284cd001e31bc07787c316b500fe2b0800f097200fc66c84c90ece0e1409e81e881e340f458340ed8a5607d448a84ef030e0f9201cc293007103ae55a8011157103a62958bdf1739039e16583170006464c33a82b1044645e206dc1ff04fd033e228821680ef2fc44548cdb026a0b5403b40cd8a36231a005c3b500150306094838e806b14cc01a40bda2d6224c2e99186817717e467640b78cc2124205acf9704a1029e29281d8814713945eb401b8662006a050d10516e5027e480875104a9025e18f8bc3060e2ef4008919325961f9c8989199062e196400188cb0446037c5d588c1066e042c3534059866a016201ec303007902568e187ac81272ec40a18b34810b348c638405180a22ae2040c6dd236d018e36587511b2101868b382af07a1016e2eb861680b314a4301871480af03e48c7405186462dda022c1f30741010633984b70b7219143248112807b084c002403b86d649e201cd2870b6e12743b1402f86060012013c0030bba0c1c6278c55004e0042014c3172332066c053402798aa009c57982bf122e0c1c00183172326088c1a780df066e36946eb401b8b02184c00d4027801e2a0c1838c4f0c0207dc18f8c55008e0cc45cf40258af605ea00dc5fd04660b1c193400b875e01141ff81ce800b41c4002800b055e3952005c01b004a0014005802703a215d4296907300a606ea013c0051ad206d40d98fa102aa0d3c1378f50803700948368421000a35a4013855f007200bc0148e5505d202ec00d8025005202ec0608d69000a00bc83682470d3609d413990611192242401e4039800a0abc0d98fa1000a35a472a81551ea20c0489f92108053009c2af802520da10840028d69038e00bc72a82e901e200a400dd211016e3b847a883f10036015c0aa844320d63e843bd8353029a49ac24783a8805335a40028025005e3954078906d0842019c13a869b204209b41398028805f03d48b29276804f0014157800b004a07440d98fa1036a001472a81551ea2040c9084025a0da108403380051ad2060c0cd8195033e3d447fc8105004a395417480f102aa056c7d090730366009c020802f20d60d4c01c9075007641a402883a9091e054412481ef091613e2028c08b0ebe49ac9119271251205cc14090770a0e155421a906e8077067c01d869b069607c424784a709420e4446480550b5209d43fb4041835241d401cc4a50aa500be72a80f11ad21a6c02b800b0fae103c8108d9712ae09b4014d061119247f482d4027800a066c7a880251caa056c83980f1032a3fe40cf906d0842019c0058d690ae641d434d81a9004e41ac02b87d7081e255c05a803d20c209b494d828320b5009e00281951ff2066c7a880251caa056c839857320ea157c01d82e920da08f4013906f0a0e06f2013cd69000a067c34d80251caa03c40cd8f51032a3fe4082818320da1084033840b123a0a7c82d88c9194a0d2c8344025855e001677d802503623fe40db907520da00e417480051f421264017906f00b241ac72a86f302aa3d4424081b520d2009c0708d69005201040ce8cb0808336ec403403980b241ac0058cba805f0fdc2134025800a0164835800b004a1bcc65d8e5480531a8483b402580b241ac01380051f420f2c72a81551ea2120402d8d69004a15d40e6869b027229042d682710561009601380051f42002c02c906b079639540aa8f51069641a40d580631df603b46b481d10306064c30a8ff9020e009483a8423194a416c14b8269048100960768089001641b42108ca520b60a5c424817520ee41bc14a927b1ab100160138efb001606cc0128de502a205340dc8f51005204047fc8185007239540ad802f20e6010427e857320ea0014837806120ee0144184811a80a30d2c8844041836605441a58252807306cc0a6801b00a100be0128de51ea20164835815b079241ca012cefb036600e4013814b0052027c076906d00ce06cc2f08f51008233247fc818502960404017834b20d2069c652905b052e0092030c29d086a05ba01cc2990366009c1a582cb0d11009e02c906b1df6002c65d8e55007202140c1802720e61bcc1e3815b1ea237943c58061091e35a4387906f127a41b2030c085001601648358cbb1caa009c839815b1ea2064c7fc86f31bca1e2c33b848f00b604341e381831df600e40309061011235a4836893d20de025c168808108b212a417f9075168649a40d483f112be0d9c83b4081812e41b46b484ad078206041f891e6804f002c02c906b19760ba404281831df6002c02c906b1976395401c9061004e408446481dd25da1dba013c093010a0164835808120de025c1af805d0b56009c65c4081810a060c77d800b00b241ac65d8e5500720fdc20f80808127024c7d0808503063bec005805920d632ec72a80391ad23794086878b00b6123c25384a11716460483682e90f1e24f48374093810a060c005805920d632ec72a81551ea2120477d8e5500720f2483682e90842024c1cb83f10101024e8308efb0b56169c81088c904fe2132042cefb001601648358cbb1caa00e46b4800307660f2483986f302b606cc7a881d11bca1e2c02d91690abe339c22c86770f520e141c191930fee41bc1238202810303b493380a080b3002c02c83b30786021472a40599df60ffc1b5808100b202541a58092812b) (ReplayFast.packedGroup 6 0x260c1838069014617444d78213141103be96587e90f5e07cc68183071769030e0618071000603bc584810700522d92083cddf0ba60a3a014c2bf0c1200a2077cc210bf6196433f87e90e8a0cc407786d316ca1f0c59d40c380e2196433f87e90e8a000c30380c300621764083823301de2d948dc80a522da1aca083c04b1611030e0018071020e17f42ec8b09020234e40618b64820f196433f87e900061764082c651140e465c1058291096104068c983170bee000c09880a503b6031c89e828c81ff0c5c0818337233616ca07dc1eb05f2180457140f990ca0bc207bc37502a50036269800c81e704a415240f1850e03cc07840f588a214f415c87d281b7097c65340b38582496200ec9192456007405980da808f011c35540f1808e042200ac047002903a602382b281cb011c8fc40d798722bb41198b9a8193406c17140bb943632541948bc880c717e43098062816f340c6458b0d12022a5a051c31d0ba200ba047c2fb12a9023631b83e08117050400f404b857e012c69c40898ba6007a012c5d3004a007a023c0892596011a044c3070fd21d140238089002222b404788cc8113022c044808d062e46640528f0503323ffa047c08b011a337a023c31f011e25c402388371a021f2c3a680b70146223a05bcd010f961cbc2fc88690112023419a822e81472374023883701160224046833306560cb419b82c7117a0c5c5c5919910160d3c96e82651dd5023e1838964808f0734023831f129a145c045808f0112000c287879b0e12028c49d80b71246014c537888f106e0cd40c640b7808e0c7c4a6808b011e143c3ba88110f2a1e0c29e851708a2134c2368121233222f441588dc8147011c18f894d011e0592023c31f12b900e605180110f8600e400892cb0fd21ebc05180470c02091c2c98651002e07cc755859f06d6000c8cc8317059647c405b80bb044102de4d089e508ae284201cc01105ce196405180470c02091c2c980b72326000c8cc831704760b2c0f991f1041a0ecc4688eab228e088400281d305da27fc50886350afe3dbc29f8039093502de00887c30147004412385932326466418b81f323e2048416580a3001e180432c92cb0da6451c75587e9066218d43c0821d08da08845d140a3801e18041238593002219dc8c99199047622fc0f991f10242083419b81e501463aac19882190d06387c3f486350f0211b489b8ba281471964007860110c5011e300804703ee0cd4369818303f5011e0c1802d066a18041238593008e028c29182cb0006466418b91f11a3a003c28a802d1d5618bc33f87e90f5e167c1b5890304422d8a051d193005902460c587911bdd017e0e280e480bb181c3134053800e034c2e9805280af324c26d8a1880a7014c0ff805706fa1cac80e869908b22fcc53782bf00bd014e02b838d06fa001c069862114de23443e78053000e0a844498d3880af015c27292c507a1015e15f89030d321c444688b85000e028c13f805700a5001e22c86770596464c00188d109ca02ec1be80070c8621b41f6807d016e19dc8f2844b00ba19dc04840b780ba19dc2f58091828e45b40484007a3260b2c0038003017619dc22c918109ca0d742f58147106a032402e837d230a1b8429c814910de02dc2ac81f50a560b6c3f086771baa170c18683370d3609c46eb80d68177139433b84590a9a12b48c587e107a10246048835f23210246063920300f9001e1658d3b0596001c437860d040e024448840078d2e3fc43218d43059602ec00391871a760c0449040bb800e18341039110816f139c18d4083989a134c641407980223e5a03bc2af0fc209fa01fc339067d002603b8009060e2d7a004c307007e01dc03c8009016e1b4c0018291010502de03b800300f2071c0e6899f122a2ca469c40838bf6306201fc077060e00fa03bc0790012020c099800300ee133436985ff0522306a03bc083000604cc03c84cd25961fa43d789370d1e004425c919300ee03a450081ff066a2c0a041c5f900f212e40418f83016e4b2c3f487af00ed02de04185f900121b4c176833306a1020e03c90ef06d6098c00140799886338c48280718afa17e40088d1d00c307cc8c9403f899a31d2004c00900f201c428d8061097200fc2668c1b0496336a004c009007e01843a0800280f3018425c8009007e01e43a08497048501e603084b9007e125c038851b183101c603884b9007e196433f87e90f5e1f9c03085150ca201e405d8d03058a33fa03cc4cd18cd01c6030803f19c213346314061a1ce146c03c8071001212e433d890509ae182c1c3806080e3310c038846921dd01c603884cd041e30ea038c03f001212e403880af07cd01c60388aef0cb229fa038c00909721974786836b0b7500fe00484b900e2020c01f84bf0cba02dc786836b0cf616ec1ee40b7989614744fa4083899a002404185290a3a30541488002810700244fc851b13ba0a440eb4071899a01c418389fc80e314741838c62807f06244f54009807e3e0c007807109721334630851b048a0022038c67b0a2e17d201fc03f0106336426488b11b5a3d4c3098070807f158401f8f5319b21964264867f0ece1fbc3f38761226202dc038c5d316c500fe01f830711b100fe01f8c81001e1a3425c857d1a3a07cc0d0403f807e1584007851500e202bc30784cd1c12106c1258c6e807f)))) (q (q (ReplayFast.packedGroup 6 0x34e443085d3004a2964449816900ee483a01cc5fd0071010e00180110bb22a6a01cc0110ca20cd402c922914ee02045424013806e1cea008c01101fe00442c980130072000c8c9919904760c5c8f888ef05620834058802b0a72375c19b80431181004e0088593000601c4565806715f21f0c00989a318624654575406780224664090865900cd02c618b81cd122a3142054c167004902462998cfd026a0eda034c0f50049019e8ec8024806f00dc34a82bf04fe0abc01b8695057e09e4979827f0152353412386b5018e1abc0328285253a0d241e2807d0bde32dc7e592370f8a10740724037a58a031c1a485e900fa0d343638067048e1ad41439237006e32dc7e5841d02d603a201bc697015e1ff46ee82db1959003601b802500062f240068a1b0a3a0ccc0b4809109d201a45bb866506720b1c90687470e961cfc38382f5086204ec62c84b50a722202034c0030cee0b2c8cc8317232608ec4059013258a34f471a806902b234447c64091979200940068a1b02d200dc0018c95017603045bb8c590cee466418b9193047601a44058d3c801b00340e68c46801b0094001803714de31645e481cd192a02c400680bc806f2f2463b892901962ddc8cc83170122286c0e687c301f200da048c121004a147419981690121032e5e482c7067231dc46d8024807b0b9c01e801e81871d3406540bd98b2009464f8c33019a1dd4408882b00522dda05bc5170a7a1ba438c8631235a44e2058c0b11436316405ac0c1004902c6058855f016a316428f87f5163a181c5e488b7004a311c19882ba816302dc4678c330abe02d462c87f5163a00940588331179102de2af8c468163114428f83ac800315c42ba80011a7102b65be8339179d026632c808b9b020092040c5dd0101022604b882b16d902062ec81e9055e23441488553002614c419d80808027022430781df055e0e14468808b07a213bc27980990026154c2988b2d01020094298860f0832217c0908f0902c2236406d92cb0a3a1fa43d78703015a018446940ad8d1e0642045c0890c1e077c05682af0a620e1420c885f07a204bc1658477067a207a044c08903d23bb440380d1011602c45f88f58816314c40f48eed0112201c068808b070a2232045c0550f8602c2044c74f242207a2041c2cb062e0882034c05308b21fda02ecd3f0049016e29e8024809b0afc304811d004b000c2ee8024805b1a446a54025809a016c01680110b624b2c3f487af232607cc05b80290049016e016804d0022164c012805b039a01748c9831700060afc6e9822301bd0176012802d009a004418b81cd0f86154c27c90e721e605040b0405b805a013400885930476464c10681e500b619d411d9193117e031419b913680b700b402680251616073401c404d809a016c012404d976a00b401280c3190d00b60458bbb153200b4613804d191217fc012805d03e6234c3d691c307122dac3e1802515322eec0168c27009a32242ff805d03e6234c3d691c307122dac2bd8c4d233204840e6808308dd017654c805d0f5a470c1c4919316d501760268c89005a309c012856300062fc4626404d8c2e0092016cbbb005a2dac0128c8f00962c3c00d808a805b0094016804b161d00b60128535191e181c34d8bbb0466029418b8d7c804b0c7c0018307005a01a46448a0d0ca601346418f4500ba309c2ff82b50e2e1e8c3ac8025017a31341ba8d9101110096016804d1e8a0c1c6448a99000601a4012405d805a01347a2830719122a64001806900ba00960128b0e80bb00b41838c8900ba091c1f8802d009a3d1464183071912194c4a48a99141a000c03487210f4602f462686530d261c2438a87830e7e1bbc26980f30252062c8e08473032e057c0ae8225032206b41bb836d0c6e114c3d086d10d9a492400a824f110e08440bb833905e502f602980b918d101360168003017a01341ad829101b102f60168307191201762fc8c8e809b00b454c8a0d060e32240018069009a0aac05e8b0f03ee0ab406a8c2700ba323c30883b11775035604e8a9901aa31341ba8129114a1ed4383819081ab027454c81f70abe25244a783b304c60dac5ef8c8f114a101463f81d30f6a107c1eb8707089206443bd81270246005205ec04d055600b454c83071912000c30486270ba6184400f80d5227e05e464780bd018e0bf407d40d58006174c30481050c4d0136001804d01aa182415f8d390ba604168c7801c81f70c5c5b540d5a27e05e4051cd39057e02f435a404d805a0c1c6448a99161e07dc329806922862eec1198c8e805b000c2ec802d0596000c06a804d062e466490881e914f100b601680fb060e2d945da87f3014503ee01683071529035606a801703e603ec183896b1d56000c2e9810681f7035403486d281ab000c02685d901f50136026810100d21b4c06a92cb0fd21ebc3f780030386041400b837917c10416148814f0209041e4938a08820b01a450592291895035696587e900060c1c0348bb501aa1b4c082896a81ab0404026c1c3060e01a40168b65176a000c08480d5247a041c369896b009a12c2084cddf16c9041e2f18c8681df04048cb40a382823212034c307020e0ccc52a80ef177601a405185d106c62caa077c10706660c1c5da802d232603bc5dc4107860e281c0838a0d005a4b2c8c987e903e61ebc6818a0a820f) (q (ReplayFast.packedGroup 6 0x17c000869b0bee020c19b805b066600940b4926310f21d346794087811a1aea041c31f004607342b981c70242466401e801d009e020c18782af258a0b8c66088d502ae3b7c0c28f8e81070c7c011803d02424664045805b058e013c41d403d807a000c18f8001039a04848cc8129014600c404c866500ae0b1c183829b001a03140fb85d3003e033c012403d863e0112000c0010c8e1a5409082df25be4b141a4834d1242359c043400180060734090831f0002251496f4023863e00f4022812103ea14ac0018b7109de3d94076891515ae18fc32286490866008c2ae8017079a038c12083ef1b12055c685407d8766110203bc0b1000501be041919880db147c47a406b8a4a08e202fc0cd007a036a027c08b0672016a025c4e91d661fb4296806b0c0e0d941e88503116612ca024c5d3003d011600180018002005a01fc089009200a42ff802c806f02b4024803f00e10006183800d057e182400086270c2200dc66e8045016500de000804b006e038415f87710c12189c21b804f066e038c183800d029e203c30880810ba60d240368685040a344c8cc82cb22d20c44693865705de0354354404f809601f42a54037860e00342e9800100960afc304862722ea184402781cb03a21f9414d81f3061601f2000cd39006e0d2430482bf0ba61844183800d112601dc063869b00020a3488981f90f9e01161188044806f174c44981030c120afc2e9803701c603846b38cbd0d3600040e8869b2226345c0fc403784ba0afc30489ed006e017c889806f054607e204ec09d0a62022c00e832900b5027604e80ad065201c201ec08100050026004803c801b002400640858012021206ec00901b9035e00480d680a3002402840a180120282049c009012503a60048372803f002400f40e580120e9a06dc00906b503660048ef481ab002478440d1801205b2066c00901b1032e004811e818b002446740c180123d2a05fc009188902f60048b60817700245d840b7801231c2057c009182502b60048b4e8153002457640a580123072051c0091319027600489e88137002450a409980122692045c00916ad02260048a9e80f3002457d407580122c5a039c00916e501c60048b9a80d30024566406780122cd202dc009174d01660048ab880af00244e4404d80122972024c00914f9011e0048b04808700245484041801228e201cc009149500ce0048a02806300244dc402980122a1a00ec00913ed005e0048017060e003400e8a21006e1cec62f8e4318720dd40e68c9b004a00a45be80ad09a600ca00ec009002e182415f8003179e00940c181690062326c31385d3009e224c909801d11ae44fa018c009179e00940b483330306005c183800d0ca60ca45be8101062e0bdc05b4017860e002400b8a21154e000c5e78b23001a07dc0a0801f12021eb43db91c30e5e0e245be91930476466418b80a5018a0ac409c9211258a00140408c39013a012478282351be1005e00185d90012073464d8aa700062c8c5e78331001a22dc32981f7002e30e4016806718bd00b629084d301ed005e0048c9b0006020430380251b0a3da462f92750575004e2ec88ee8023464c8cc91f1118100261838003005a005c004801300220204618896b0da500b600480130022267a00bc009002600444cf8013002e004425886d2802f00240098b27013226b2004c0130012005c0088c93004a14f402b40178022002400b8c570026286432c837e802f004c001891504c602048f386b7079a248460040098c12002496587e7226219640098011004a152415f80030766189c2e98611231e36b42d98f75003a01dc29c81af07e20a6c29681790aee028c36c84e9125e03c2004c01300124b2c3f48097002e000c0088651141e0ccc7aa8c290102003c0774017802202fc5b64009801207040124009a5961fbc3b080130072004400480031366095403a40098026040400980110012082c3694009a5961fc43be86590022016c47689f1000e002401689fc802707340098031002e02bc3e74013806200e4014801300f2009406980110d061f9c89891c3009a46bc5b6809701120dbc39385391e7e04ec64881ff040a0102018c01100060ecc02c80690bee1a346188043156e453c1f880810062197c1638f97225a009432389ad04021fa43f391d90256049422887812386048423591e105c60d5c10681d3008d01a602c8003002200e40348bf100e101a602c8003002200e40348071801e3e5c369868300e61fbc3b085d3002219ec038833101d61fcc58c4071965e09545e24069856214cc09a808102e10166001805900cf14cc5f8813501020eda02cc67b002200e47cb9199232608ec18b812d23e208340e292c522e600ac06f84f9069642ca021cbc70bfa2b1a01cc3070086004452c80590022261c01c8003010229dc29086590abe137c15381c301350166001801114b229bc54680fd0f86291a021c0390abe00440078043060e261c52c8a8500b200e42688659224e1fa496b87810c0e01a202cc03909a2196489387e722620164797804d0135016601c8659224e1f9c89880110662013451940438022010c1838a58808700e402184d10d061fa496b80a8808700441838a848073004402183070cb207344c380390a56022c5424039860e00440e6898700062a8496587e90fd600e45198609057e) (ReplayFast.packedGroup 5 0x18e2009c003060e011401c808b232608ec0098891056201dc068909b1afa0a6c057839f1f32425c1f99098807300a4010c0030ba6002200dc003062e006c0148307001a022c02280790ba6016c00f8901012a0e2200dc3170042006c01c80b707d613e404280250182154c42d8fe88073000c2e98307001a000418b8045003e00f402c8039017a24043da876d009e259a01ec045003e0c1c006803d0086011c04f8016807b0004012803789820af43dc401b808a0c5c001801700360c1c00081cd001a009402f857d08a2174c00f8613014e1f0401b836b0095006e03a809700e6006c024403b803e01d404b80730142022419c82c705e6025448040218caa0c5c00180450046147c03f8129004200c405180cb00ae1a4c35f85d30712007a010c01709a601fc0908003008a00f430391b90bb2009496f92c5001a14f40f98013004200ec4b1403d808a147c32a8023007a003401285cd0a7a007c78186610c260f647d38071066202a201ec07f0242011428f8655062e000c2c9808303e6014417182c50ba6007c3098069107a0ce401e80408107011418b80230282007c034808301d20982034c06700d2027c02640838a3e195441e802d866200b4056405d89a6113c29f91a10f1a1e9402e4033806200cc385805680ff0e3c01240538caa113c33186b0809f1464012403d842604fa011c307001a17e400b401d8afa005a005c05f00fd001e00185d90ba60c7c02984e5238e032c18f84e5238e017c006801f0af6194c0408053018a001c01180510d261c5439187090f261df4457831f09ca471c02f866100a60204232848f06d615346948025024200740fb821300ea02642df85690016064200ec05f003a028a011c31f09ca471c02f800d003e15ec0408053018a01fa00ec0e50321001e1838677000e116400e813723261fdc16d80aa803b19dc00384590596000c80e8b850d2e0322000c1cd004604840008003063e017c01e801d2332022c04184e9017e050c043857510b61a6c2fb805b009e0ccc37f8d2524a5021e001831f004600f409091990116020c19b84e9017e050c25c80250a8e021a041c083063e008c0e6803d003a048404680b1011e02fc19b831f004a167402d408fa36a023a058c08d024246640df814b059e023e1a482de811b020c18f8023007a04848cc808b0052071c046834d0162013c059808f0a1205f417181191d1a007c479821306aa056c72b40b3a36a358418740b18242008c18f803d0106466404580bf10b6050c0278fcf0a8e0092046d19905be0b94167821b009e4b140a690d3028a3efa041c5710a7200f4011831f039a04848cc808b003a))) (q (ReplayFast.packedGroup 4 0x113c00691f1002211b2004c005001e0114011800900f202fc18387f51c2a0cc402d40118f0a1d64480806f003d00268cc8121000a003c022802300da011c05d833101b21bf2002c045060e0014015801901a608345c54005860e0114002919323e2037a002c00505ba004425c821a800b0c1c0068045001e000c01188ef1b7a001400980cb14f20b142e981fd0d7a007c050800900aa19841f88025203201ec04e4013a58a031c00191b90ba600260228307001a07cc0098dbd000a008c050800901160164016806680270114020804d066200fa008c307001a000c16e82e50c8e174c090802f014200448dc801300fe00a2009c01f0af60b940908009011611bc05640118022002404580b50061004601480b50145000600d80450002000c27481cd060e086c53c4001803600040018013002200942e98009006e010a008c01b00260c1c0068001008a004405e81cd00be29e44b382c50efe007402940118036464c00880ab053500460228307232623bc11d8891233246c400b801b23e2001403281d3056201dc008833700c2004c006839f002a011c05d80a504660dd484b4015802e0c1c0068001089e01ac2278307001a005c2be87f50006157c00d8045073e3e6405480d700e2425c84c866321360ddc1b6841f00fa1dec00a82c90186) (q (ReplayFast.packedGroup 3 0x42ec808117e200d445482d50121003e00080030bb201141c5400980be000400387230efa02e406e8024800b0004003803301350006011801b0002001400482e50242003c014808905d601b4021400f800a058c0018045232617640068005187e13e47e39043010a024c02881f70e16011a004c0030bb2006c0008011000a003c02280230fea0024020808900863854198804c8013006c0008009000a008405e807300360004002800900221fd4009800f00463854198805b00ba019a009c00f008a008c03c804701d201d43d58e14802300140b14009800a058c00291990242003c0228009004e01d404480b7060e) (ReplayFast.packedGroup 2 0x18f8001000e000c04085d9001a00148c98317237607cc02280e7018a007c2bd80cb00150016022800302821764006801f000a0dac00b80090c2601a4119879c801301040318058800b00040018263000600040038141001e004406585d901020314854800d0ca60014004803a8023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37590 : (runProg 6 (evenMask 217) (s37590,get4 s37590 0) p37590).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h84 h90 h93 h94 h96 h99 h104 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37590 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,Z7334,(R u1 Z4 1)⟩,⟨Z897,(R Z5025 u117 117),Z897,Z897⟩,⟨Z1948,Z5696,Z1948,Z1948⟩,⟨(R u62 Z2790 62),Z6735,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z190 u84 84),Z4228,Z7608,(R Z190 u84 84)⟩,⟨Z1129,(R (R Z5149 u84 84) u109 109),Z1129,Z1129⟩,⟨Z2177,(R (R Z5819 u109 109) u117 117),Z2177,Z2177⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6839 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,Z4526,(R Z7778 u99 99),Z387⟩,⟨Z1375,Z5279,Z1375,Z1375⟩,⟨Z2299,Z6104,Z2299,Z2299⟩,⟨Z3451,Z6967,Z3451,Z3451⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4912 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1744,(R Z5522 u93 93),Z1744,Z1744⟩,⟨(R u57 Z2518 57),Z6464,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3708,Z7159,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4056,(R Z7491 u28 28),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R Z5052 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),(R Z5726 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2908 120),(R Z6754 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z269,Z4336,Z7654,Z269⟩,⟨(R u71 Z1169 71),(R (R Z5179 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2219,(R Z5864 u117 117),Z2219,Z2219⟩,⟨(R u63 Z3231 63),Z6860,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z440,Z4582,(R Z7836 u104 104),Z440⟩,⟨Z1455,Z5305,Z1455,Z1455⟩,⟨(R u62 Z2362 62),Z6192,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3517,Z7005,Z3517,Z3517⟩⟩,⟨⟨(R Z703 u94 94),Z4932,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1764,(R Z5545 u93 93),Z1764,Z1764⟩,⟨(R u116 Z2587 116),(R Z6536 u28 28),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3757,(R Z7217 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4131 u84 84),(R Z7522 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5093 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2051 u56 56),Z5756,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u121 Z2957 121),Z6794,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4374 u93 93),Z7708,(R u7 Z314 7)⟩,⟨(R u120 Z1224 120),(R Z5226 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u12 Z2246 12),Z5964,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3341,Z6888,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z500 12),(R Z4630 u109 109),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u96 Z1584 96),(R Z5450 u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2408,Z6264,Z2408,Z2408⟩,⟨Z3579,Z7047,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4971 u93 93) u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1829,(R (R Z5568 u93 93) u117 117),Z1829,Z1829⟩,⟨(R u116 Z2640 116),Z6600,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3792,(R (R Z7250 u28 28) u99 99),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4171 u84 84),(R Z7578 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1101,(R Z5128 u84 84),Z1101,Z1101⟩,⟨(R u121 Z2125 121),(R Z5789 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6814,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),Z4470,(R Z7745 u28 28),(R u71 Z331 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5258,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u12 Z2262 12),Z6029,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3388,Z6909,Z3388,Z3388⟩⟩,⟨⟨Z599,Z4674,Z599,Z599⟩,⟨(R u65 Z1694 65),Z5479,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2455,Z6392,Z2455,Z2455⟩,⟨Z3645,(R Z7123 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),Z5005,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z5665,Z1894,Z1894⟩,⟨Z2722,(R Z6688 u104 104),Z2722,Z2722⟩,⟨Z3840,(R Z7275 u99 99),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7343 u28 28),(R u1 Z12 1)⟩,⟨Z909,(R Z5031 u109 109),Z909,Z909⟩,⟨Z1957,(R Z5709 u109 109),Z1957,Z1957⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6740,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4238 u117 117),Z7619,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5157 u84 84) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2186 u122 122),(R Z5826 u109 109),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u116 Z3117 116),(R (R Z6843 u28 28) u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4540 u117 117),(R Z7799 u99 99),(R u1 Z404 1)⟩,⟨Z1386,(R Z5286 u109 109),Z1386,Z1386⟩,⟨Z2313,Z6128,Z2313,Z2313⟩,⟨Z3458,Z6978,Z3458,Z3458⟩⟩,⟨⟨Z661,(R Z4916 u84 84),Z661,Z661⟩,⟨Z1751,(R Z5526 u93 93),Z1751,Z1751⟩,⟨(R u121 Z2541 121),Z6480,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3715,Z7174,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,Z7495,(R u65 Z28 65)⟩,⟨Z973,(R Z5062 u84 84),Z973,Z973⟩,⟨(R u7 Z1992 7),Z5732,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2933 57),Z6758,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z290,Z4344,(R (R Z7668 u99 99) u104 104),Z290⟩,⟨(R u71 Z1175 71),(R Z5208 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2228,Z5898,Z2228,Z2228⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6866 u99 99),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4592 u109 109),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1470 u61 61),(R Z5422 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2368 62),(R Z6208 u99 99),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3524,(R (R Z7017 u99 99) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z720 7),Z4954,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R (R Z5551 u93 93) u109 109),Z1787,Z1787⟩,⟨(R u116 Z2599 116),(R (R Z6549 u28 28) u104 104),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3763,Z7223,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u84 84),Z7542,(R u1 Z45 1)⟩,⟨Z1077,(R (R Z5098 u84 84) u117 117),Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R Z5762 u109 109),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4392 u93 93) u109 109),(R Z7723 u104 104),(R u71 Z318 71)⟩,⟨(R u57 Z1254 57),(R Z5230 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2250,Z5984,Z2250,Z2250⟩,⟨Z3357,Z6892,Z3357,Z3357⟩⟩,⟨⟨Z538,(R Z4641 u109 109),Z538,Z538⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5457,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u63 Z2415 63),Z6280,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3594,Z7084,Z3594,Z3594⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z4977 u93 93),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨(R u116 Z1858 116),(R Z5575 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2648 116),Z6620,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3806,(R Z7254 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4183 u84 84),(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R Z5132 u84 84),Z1106,Z1106⟩,⟨Z2147,(R Z5794 u109 109),Z2147,Z2147⟩,⟨(R u57 Z3033 57),Z6821,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4482 u109 109),(R (R Z7754 u28 28) u104 104),(R u7 Z335 7)⟩,⟨Z1352,Z5263,Z1352,Z1352⟩,⟨Z2273,Z6048,Z2273,Z2273⟩,⟨Z3427,Z6918,Z3427,Z3427⟩⟩,⟨⟨Z609,(R Z4695 u117 117),Z609,Z609⟩,⟨(R Z1706 u99 99),(R (R Z5484 u109 109) u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6412 u28 28),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3663,(R (R Z7132 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),Z5010,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1920 u117 117),(R Z5672 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2729,Z6714,Z2729,Z2729⟩,⟨Z3859,Z7287,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R (R Z7357 u28 28) u104 104),(R u1 Z16 1)⟩,⟨Z919,Z5037,Z919,Z919⟩,⟨(R Z1971 u104 104),(R Z5713 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2825,Z6744,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,Z7635,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5163 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,Z5838,Z2194,Z2194⟩,⟨(R u62 Z3193 62),Z6848,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4558 u109 109),(R Z7809 u104 104),(R u65 Z421 65)⟩,⟨Z1391,Z5292,Z1391,Z1391⟩,⟨(R Z2320 u61 61),Z6148,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3498,(R Z6987 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z678 u16 16),(R Z4923 u93 93),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1756,(R (R Z5534 u93 93) u109 109),Z1756,Z1756⟩,⟨(R Z2556 u117 117),Z6500,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3733,(R Z7181 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4100,Z7506,(R u65 Z32 65)⟩,⟨Z1023,(R Z5066 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5739 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6763,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z294,Z4350,(R (R Z7692 u28 28) u104 104),Z294⟩,⟨(R Z1205 u56 56),(R Z5214 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2238,(R Z5926 u99 99),Z2238,Z2238⟩,⟨Z3321,(R Z6874 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u90 Z483 90),Z4602,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),(R Z5426 u93 93),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),Z6232,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,(R Z7027 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4959,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1791,(R Z5557 u93 93),Z1791,Z1791⟩,⟨Z2613,(R Z6568 u28 28),Z2613,Z2613⟩,⟨Z3778,Z7232,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4154 u84 84),(R Z7557 u104 104),(R u65 Z65 65)⟩,⟨Z1081,(R (R Z5105 u84 84) u93 93),Z1081,Z1081⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6805,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4402 u93 93),(R Z7735 u28 28),(R u71 Z322 71)⟩,⟨(R u121 Z1276 121),Z5248,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6000,Z2254,Z2254⟩,⟨Z3375,(R Z6896 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z544 u76 76),Z4650,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1659,Z5464,Z1659,Z1659⟩,⟨Z2434,Z6356,Z2434,Z2434⟩,⟨Z3611,(R Z7097 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4994 u109 109),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5653,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6640 u99 99),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3823,(R Z7265 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4206,(R (R Z7592 u28 28) u104 104),(R u12 Z155 12)⟩,⟨Z1115,(R Z5139 u84 84),Z1115,Z1115⟩,⟨Z2161,Z5800,Z2161,Z2161⟩,⟨(R u121 Z3048 121),Z6828,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4490,(R (R Z7762 u28 28) u104 104),(R u7 Z341 7)⟩,⟨Z1361,(R Z5269 u109 109),Z1361,Z1361⟩,⟨Z2280,(R Z6061 u28 28),Z2280,Z2280⟩,⟨Z3437,Z6926,Z3437,Z3437⟩⟩,⟨⟨Z620,(R Z4715 u117 117),Z620,Z620⟩,⟨Z1724,(R Z5490 u117 117),Z1724,Z1724⟩,⟨(R u80 Z2484 80),Z6428,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3672,Z7146,Z3672,Z3672⟩⟩,⟨⟨Z859,Z5015,Z859,Z859⟩,⟨Z1924,(R Z5680 u109 109),Z1924,Z1924⟩,⟨(R Z2740 u61 61),(R Z6721 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3863,(R Z7310 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3939,Z7367,(R u65 Z20 65)⟩,⟨Z942,(R Z5043 u117 117),Z942,Z942⟩,⟨Z1975,Z5719,Z1975,Z1975⟩,⟨(R u120 Z2857 120),Z6750,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z247,Z4328,(R Z7646 u28 28),Z247⟩,⟨(R u71 Z1161 71),(R (R Z5170 u84 84) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z5845,Z2207,Z2207⟩,⟨(R u126 Z3207 126),(R Z6856 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4568,(R (R Z7824 u99 99) u104 104),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),Z5298,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2354 62),Z6172,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3505,(R Z6995 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z683,Z4928,Z683,Z683⟩,⟨Z1760,(R (R Z5538 u93 93) u117 117),Z1760,Z1760⟩,⟨(R Z2582 u52 52),(R Z6516 u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3739,(R Z7205 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,Z7513,(R u1 Z36 1)⟩,⟨Z1046,(R Z5071 u84 84),Z1046,Z1046⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5748 u117 117),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6772 u99 99),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z298,(R Z4356 u117 117),Z7697,Z298⟩,⟨(R u96 Z1210 96),Z5220,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2242,Z5950,Z2242,Z2242⟩,⟨Z3328,Z6880,Z3328,Z3328⟩⟩,⟨⟨(R Z488 u76 76),Z4614,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1566 63),Z5444,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3551,Z7041,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z742 71),Z4964,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1822,Z1822⟩,⟨Z2633,(R Z6584 u104 104),Z2633,Z2633⟩,⟨Z3784,(R Z7243 u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4164 u84 84),Z7567,(R u65 Z69 65)⟩,⟨Z1090,(R (R Z5109 u84 84) u93 93),Z1090,Z1090⟩,⟨(R u121 Z2112 121),Z5777,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6810,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4408 u93 93) u117 117),(R (R Z7741 u28 28) u99 99),(R u71 Z327 71)⟩,⟨(R u90 Z1322 90),Z5252,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u12 Z2258 12),(R Z6012 u104 104),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3382,Z6903,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z555 12),(R Z4660 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1672 1),(R Z5473 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6372,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3633,Z7107,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),Z5000,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z5659 u117 117),Z1879,Z1879⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6664,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3833,Z7271,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4216,Z7597,(R u12 Z161 12)⟩,⟨(R Z1124 u94 94),(R Z5143 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2167,Z5809,Z2167,Z2167⟩,⟨(R Z3069 u127 127),Z6833,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4506,(R Z7771 u104 104),(R u71 Z363 71)⟩,⟨Z1369,(R Z5273 u117 117),Z1369,Z1369⟩,⟨(R Z2291 u76 76),(R Z6084 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3445,Z6959,Z3445,Z3445⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4907 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1734,(R Z5499 u117 117),Z1734,Z1734⟩,⟨Z2507,Z6448,Z2507,Z2507⟩,⟨Z3690,(R Z7154 u99 99),Z3690,Z3690⟩⟩,⟨⟨Z883,(R Z5021 u109 109),Z883,Z883⟩,⟨Z1930,Z5687,Z1930,Z1930⟩,⟨(R u62 Z2777 62),(R Z6726 u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3873,(R Z7322 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,Z7337,(R u1 Z5 1)⟩,⟨(R u90 Z899 90),Z5027,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1949,(R Z5698 u117 117),Z1949,Z1949⟩,⟨(R u62 Z2792 62),Z6737,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4230,Z7611,(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5150 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z5821 u109 109),Z2180,Z2180⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6840 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4528,Z7793,(R u1 Z389 1)⟩,⟨Z1376,(R Z5281 u117 117),Z1376,Z1376⟩,⟨Z2304,Z6108,Z2304,Z2304⟩,⟨Z3452,Z6971,Z3452,Z3452⟩⟩,⟨⟨Z652,(R (R Z4913 u84 84) u109 109),Z652,Z652⟩,⟨Z1746,(R Z5523 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2521 57),(R Z6468 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3710,(R Z7163 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4064,Z7492,(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z5058 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1986 7),(R Z5727 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6755,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z270,(R Z4338 u109 109),Z7656,Z270⟩,⟨(R u71 Z1171 71),(R Z5181 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2221,Z5878,Z2221,Z2221⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6862,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z441 12),Z4583,Z7841,(R u12 Z441 12)⟩,⟨Z1459,(R Z5308 u117 117),Z1459,Z1459⟩,⟨(R u62 Z2364 62),(R Z6196 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3519,(R Z7009 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z705,(R Z4933 u117 117),Z705,Z705⟩,⟨Z1768,(R Z5546 u93 93),Z1768,Z1768⟩,⟨(R u116 Z2590 116),(R Z6540 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3759,Z7219,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4132 u84 84),(R Z7527 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5094 u84 84) u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2052,(R Z5757 u117 117),Z2052,Z2052⟩,⟨(R u121 Z2958 121),Z6795,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4380 u93 93),(R (R Z7713 u99 99) u104 104),(R u7 Z315 7)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z5227 u93 93) u109 109),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2247,Z5968,Z2247,Z2247⟩,⟨Z3351,Z6889,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z503 12),(R Z4631 u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u96 Z1585 96),Z5452,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u63 Z2409 63),(R Z6268 u99 99),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3589,(R Z7048 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R Z4973 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,(R Z5570 u93 93),Z1831,Z1831⟩,⟨(R u116 Z2643 116),(R Z6604 u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3801,(R Z7251 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4174 u84 84) u117 117),Z7580,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1102,(R Z5129 u84 84),Z1102,Z1102⟩,⟨(R Z2131 u109 109),(R Z5790 u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6817,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4474,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u71 Z332 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5260 u109 109),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2269,Z6032,Z2269,Z2269⟩,⟨Z3390,(R Z6910 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z602,Z4675,Z602,Z602⟩,⟨(R u65 Z1695 65),(R Z5481 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6400,Z2459,Z2459⟩,⟨Z3649,Z7124,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),Z5006,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,Z5666,Z1895,Z1895⟩,⟨Z2723,Z6700,Z2723,Z2723⟩,⟨Z3841,(R Z7278 u104 104),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3882,Z7347,(R u1 Z13 1)⟩,⟨(R u90 Z910 90),(R (R Z5032 u109 109) u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1960,Z5710,Z1960,Z1960⟩,⟨(R u126 Z2815 126),(R Z6741 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4240 u117 117),(R Z7623 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5158 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2187 u122 122),(R (R Z5828 u109 109) u117 117),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z6844 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4548,(R Z7800 u99 99),(R u1 Z405 1)⟩,⟨Z1388,(R Z5287 u109 109),Z1388,Z1388⟩,⟨(R Z2316 u61 61),(R Z6132 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3488,(R Z6982 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4917 u84 84) u117 117),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1752,(R Z5527 u93 93),Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z6484,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3716,Z7176,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4084,Z7497,(R u65 Z29 65)⟩,⟨Z976,(R Z5063 u84 84),Z976,Z976⟩,⟨(R u7 Z1993 7),Z5733,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2936 57),(R Z6759 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z291,Z4346,Z7686,Z291⟩,⟨Z1182,Z5210,Z1182,Z1182⟩,⟨Z2234,Z5902,Z2234,Z2234⟩,⟨Z3317,(R Z6868 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z455 12),Z4594,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1471 u61 61),(R (R Z5423 u93 93) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u126 Z2386 126),Z6212,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3525,(R Z7018 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z722 7),Z4955,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z5552 u93 93),Z1788,Z1788⟩,⟨(R u116 Z2602 116),(R (R Z6552 u28 28) u104 104),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3764,Z7224,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4146 u84 84),(R (R Z7547 u99 99) u104 104),(R u65 Z62 65)⟩,⟨Z1078,(R Z5100 u84 84),Z1078,Z1078⟩,⟨(R Z2056 u56 56),(R (R Z5764 u109 109) u117 117),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2962 121),(R Z6799 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4396 u93 93),Z7727,(R u71 Z319 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5231 u93 93) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u12 Z2251 12),Z5988,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3359,Z6893,Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),(R Z4642 u109 109),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5459,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u63 Z2417 63),Z6284,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3595,(R Z7088 u99 99),Z3595,Z3595⟩⟩,⟨⟨(R u80 Z799 80),Z4991,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1859,(R (R Z5577 u93 93) u117 117),Z1859,Z1859⟩,⟨(R Z2665 u99 99),Z6628,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3809,(R Z7258 u99 99),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4184 u84 84),(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5134 u84 84) u117 117),Z1108,Z1108⟩,⟨Z2157,Z5796,Z2157,Z2157⟩,⟨(R u57 Z3034 57),(R Z6822 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4484 u109 109),(R Z7756 u28 28),(R u7 Z337 7)⟩,⟨Z1355,(R Z5264 u117 117),Z1355,Z1355⟩,⟨Z2274,Z6052,Z2274,Z2274⟩,⟨Z3428,Z6920,Z3428,Z3428⟩⟩,⟨⟨Z612,Z4702,Z612,Z612⟩,⟨Z1712,(R Z5486 u109 109),Z1712,Z1712⟩,⟨(R (R Z2479 u16 16) u64 64),Z6416,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3665,(R Z7133 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),Z5012,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5673,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2731,Z6717,Z2731,Z2731⟩,⟨Z3860,Z7289,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R Z7358 u28 28),(R u1 Z17 1)⟩,⟨Z926,(R Z5038 u117 117),Z926,Z926⟩,⟨(R Z1972 u104 104),Z5715,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2836 63),Z6745,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u93 93),Z7639,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5165 u84 84) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2196,(R Z5839 u117 117),Z2196,Z2196⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6849 u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4560 u109 109),(R (R Z7818 u99 99) u104 104),(R u65 Z422 65)⟩,⟨Z1392,Z5293,Z1392,Z1392⟩,⟨(R Z2321 u61 61),(R Z6152 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3500,Z6988,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z679 80),Z4925,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1757,(R Z5535 u93 93),Z1757,Z1757⟩,⟨Z2560,Z6504,Z2560,Z2560⟩,⟨Z3735,Z7185,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4103,Z7508,(R u65 Z33 65)⟩,⟨Z1032,(R Z5067 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5741,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2941 57),Z6767,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z295,Z4351,(R Z7693 u28 28),Z295⟩,⟨(R (R Z1206 u32 32) u56 56),Z5215,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R Z2239 u99 99),Z5930,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3322,(R Z6875 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z484,Z4603,Z484,Z484⟩,⟨(R u62 Z1510 62),(R (R Z5427 u93 93) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),Z6240,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3546,(R Z7030 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4960,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1818,(R (R Z5559 u93 93) u109 109),Z1818,Z1818⟩,⟨Z2629,Z6572,Z2629,Z2629⟩,⟨Z3780,Z7234,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4158 u84 84) u109 109),(R Z7560 u104 104),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5106 u84 84) u93 93),Z1082,Z1082⟩,⟨(R u57 Z2093 57),(R Z5770 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6806,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4403 u93 93),(R Z7737 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1277 121),Z5249,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2255 12),(R Z6004 u99 99),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3376,Z6897,Z3376,Z3376⟩⟩,⟨⟨Z545,Z4652,Z545,Z545⟩,⟨(R u1 Z1663 1),Z5466,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6360,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3613,(R Z7100 u99 99),Z3613,Z3613⟩⟩,⟨⟨Z811,Z4995,Z811,Z811⟩,⟨Z1871,Z5654,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6644 u99 99),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3824,Z7266,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4208,(R Z7593 u28 28),(R u12 Z156 12)⟩,⟨Z1118,(R (R Z5140 u84 84) u109 109),Z1118,Z1118⟩,⟨Z2162,Z5802,Z2162,Z2162⟩,⟨(R u121 Z3058 121),(R Z6829 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4494,(R Z7763 u28 28),(R u7 Z344 7)⟩,⟨(R Z1363 u28 28),Z5270,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,Z6068,Z2282,Z2282⟩,⟨Z3439,Z6950,Z3439,Z3439⟩⟩,⟨⟨Z621,(R Z4716 u117 117),Z621,Z621⟩,⟨Z1726,Z5492,Z1726,Z1726⟩,⟨(R u80 Z2487 80),(R Z6432 u104 104),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3675,(R Z7147 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z864,Z5016,Z864,Z864⟩,⟨Z1925,(R Z5681 u109 109),Z1925,Z1925⟩,⟨(R Z2741 u61 61),Z6723,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3864,Z7314,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R Z7370 u99 99),(R u65 Z21 65)⟩,⟨Z943,Z5045,Z943,Z943⟩,⟨(R Z1976 u104 104),(R Z5721 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2858 120),Z6751,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z261,Z4330,(R (R Z7647 u28 28) u104 104),Z261⟩,⟨(R u71 Z1163 71),(R Z5172 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2210,(R Z5848 u117 117),Z2210,Z2210⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6857,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4570,(R (R Z7826 u99 99) u104 104),(R u65 Z430 65)⟩,⟨(R u96 Z1427 96),(R Z5299 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u62 Z2356 62),Z6180,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3506,(R (R Z6996 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z689 80),(R Z4929 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1761,(R Z5540 u93 93),Z1761,Z1761⟩,⟨(R Z2583 u52 52),Z6520,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3741,(R Z7208 u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4121 u84 84),Z7514,(R u1 Z37 1)⟩,⟨Z1047,(R (R Z5088 u84 84) u93 93),Z1047,Z1047⟩,⟨Z2035,(R Z5753 u109 109),Z2035,Z2035⟩,⟨(R u121 Z2954 121),(R Z6774 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4362,Z7701,(R u7 Z304 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5223 u93 93),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2243,Z5956,Z2243,Z2243⟩,⟨Z3333,Z6884,Z3333,Z3333⟩⟩,⟨⟨Z493,Z4615,Z493,Z493⟩,⟨(R u63 Z1568 63),(R Z5446 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2402,Z6252,Z2402,Z2402⟩,⟨Z3572,(R Z7043 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R Z4967 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R (R Z5564 u93 93) u109 109),Z1823,Z1823⟩,⟨(R Z2634 u52 52),Z6585,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3786,Z7244,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4166 u84 84),(R Z7568 u28 28),(R u65 Z70 65)⟩,⟨Z1092,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1092,Z1092⟩,⟨(R u121 Z2117 121),(R Z5779 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3020 57),(R Z6811 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4414 u93 93),(R Z7742 u28 28),(R u71 Z328 71)⟩,⟨(R u90 Z1328 90),Z5253,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2259,Z6016,Z2259,Z2259⟩,⟨Z3384,Z6905,Z3384,Z3384⟩⟩,⟨⟨(R u12 Z561 12),Z4666,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1674 1),Z5474,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2452 u127 127),(R Z6376 u99 99),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3635,(R Z7108 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z828 1),Z5002,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1883,Z5661,Z1883,Z1883⟩,⟨(R u116 Z2706 116),Z6672,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3835,(R Z7272 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z164,Z4220,Z7601,Z164⟩,⟨(R Z1126 u94 94),(R (R Z5144 u84 84) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,(R Z5812 u117 117),Z2171,Z2171⟩,⟨Z3071,(R Z6834 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4516,Z7772,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1370,Z5275,Z1370,Z1370⟩,⟨(R Z2292 u76 76),Z6088,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3446,(R Z6961 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R Z647 u109 109),(R Z4909 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1735,Z5501,Z1735,Z1735⟩,⟨(R u57 Z2509 57),Z6452,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,(R Z7155 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R Z885 u26 26),Z5022,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1931,Z5688,Z1931,Z1931⟩,⟨(R u62 Z2780 62),Z6727,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3874,Z7326,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z7340,(R u1 Z6 1)⟩,⟨(R u90 Z907 90),(R Z5029 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1950,(R Z5703 u117 117),Z1950,Z1950⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6738 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4235,(R (R Z7613 u99 99) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5151 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u122 122),(R Z5823 u109 109),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u116 Z3105 116),(R (R Z6841 u28 28) u99 99),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4530,(R Z7797 u99 99),(R u1 Z392 1)⟩,⟨Z1379,Z5283,Z1379,Z1379⟩,⟨Z2308,Z6120,Z2308,Z2308⟩,⟨Z3454,(R Z6972 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z657,(R Z4914 u84 84),Z657,Z657⟩,⟨Z1749,(R (R Z5524 u93 93) u109 109),Z1749,Z1749⟩,⟨(R u57 Z2522 57),Z6472,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3712,(R Z7164 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4068 u93 93),Z7493,(R u65 Z26 65)⟩,⟨Z969,(R (R Z5059 u84 84) u93 93),Z969,Z969⟩,⟨(R u7 Z1987 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6756,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z287,(R Z4340 u109 109),Z7659,Z287⟩,⟨(R u71 Z1172 71),(R Z5185 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2222,Z5886,Z2222,Z2222⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6864 u99 99) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z444 12),Z4584,(R Z7847 u104 104),(R u12 Z444 12)⟩,⟨Z1461,(R Z5419 u93 93),Z1461,Z1461⟩,⟨(R u62 Z2365 62),Z6197,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3521,(R Z7011 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),Z4935,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1771,(R (R Z5547 u93 93) u117 117),Z1771,Z1771⟩,⟨Z2596,(R (R Z6544 u28 28) u99 99),Z2596,Z2596⟩,⟨Z3760,(R Z7220 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4134 u84 84) u93 93),Z7535,(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5095 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2053 u56 56),Z5759,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2959 121),(R Z6796 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4384 u93 93),(R Z7714 u99 99),(R u7 Z316 7)⟩,⟨Z1235,(R Z5228 u93 93),Z1235,Z1235⟩,⟨Z2248,Z5976,Z2248,Z2248⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩,⟨⟨Z519,(R Z4632 u109 109),Z519,Z519⟩,⟨(R (R Z1605 u93 93) u127 127),Z5454,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u63 Z2411 63),Z6272,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3591,Z7052,Z3591,Z3591⟩⟩,⟨⟨(R u96 (R u80 Z787 80) 96),(R Z4974 u93 93),(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z1833,(R Z5572 u93 93),Z1833,Z1833⟩,⟨(R u116 Z2644 116),(R Z6612 u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3803,(R (R Z7252 u28 28) u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4176 u84 84) u117 117),(R Z7581 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5130 u84 84) u109 109),Z1103,Z1103⟩,⟨Z2136,(R Z5791 u109 109),Z2136,Z2136⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6818,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4476,(R (R Z7750 u28 28) u99 99),(R u71 Z333 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5261,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2270,Z6036,Z2270,Z2270⟩,⟨Z3422,Z6911,Z3422,Z3422⟩⟩,⟨⟨Z603,Z4687,Z603,Z603⟩,⟨(R u65 Z1703 65),(R Z5482 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2475 u64 64),Z6404,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3651,(R Z7128 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),Z5007,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,(R Z5668 u117 117),Z1897,Z1897⟩,⟨Z2725,Z6708,Z2725,Z2725⟩,⟨Z3854,Z7279,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R Z7354 u28 28),(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z5034 u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1968,Z5711,Z1968,Z1968⟩,⟨(R u126 Z2816 126),Z6742,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4246,Z7627,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5159 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u122 122),(R Z5830 u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 Z3191 62),(R Z6845 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4554,(R Z7802 u99 99),(R u65 Z415 65)⟩,⟨Z1389,(R (R Z5288 u109 109) u117 117),Z1389,Z1389⟩,⟨(R Z2318 u61 61),Z6136,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3489,Z6983,Z3489,Z3489⟩⟩,⟨⟨(R Z676 u16 16),(R Z4919 u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1753,(R (R Z5528 u93 93) u117 117),Z1753,Z1753⟩,⟨(R u121 Z2547 121),Z6492,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,(R Z7178 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4092 u109 109),Z7501,(R u65 Z30 65)⟩,⟨Z982,(R Z5064 u84 84),Z982,Z982⟩,⟨(R u7 Z1995 7),(R Z5734 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2937 57),Z6760,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z292,Z4347,(R Z7689 u28 28),Z292⟩,⟨Z1194,Z5211,Z1194,Z1194⟩,⟨(R Z2236 u99 99),Z5906,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3318,(R Z6869 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u90 Z472 90),Z4596,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1472 u61 61),(R Z5424 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2388 126),(R Z6216 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,(R Z7022 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),Z4956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1789,(R Z5553 u93 93),Z1789,Z1789⟩,⟨Z2605,(R Z6556 u28 28),Z2605,Z2605⟩,⟨Z3775,Z7227,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u84 84),(R Z7548 u99 99),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5103 u84 84) u93 93),Z1079,Z1079⟩,⟨Z2083,(R Z5766 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z6801 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4399 u93 93),Z7729,(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5233 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u12 Z2252 12),(R Z5992 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3372,(R Z6894 u99 99),Z3372,Z3372⟩⟩,⟨⟨(R Z541 u76 76),(R Z4643 u109 109),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5460 u117 117),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2423,Z6292,Z2423,Z2423⟩,⟨Z3596,(R Z7090 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z4992,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R u116 Z1860 116),(R Z5579 u93 93),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6632 u99 99),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3818,Z7261,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4196,(R (R Z7590 u28 28) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1112,(R Z5136 u84 84),Z1112,Z1112⟩,⟨Z2159,Z5797,Z2159,Z2159⟩,⟨(R u121 Z3046 121),(R Z6824 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4486,(R (R Z7759 u28 28) u104 104),(R u7 Z338 7)⟩,⟨Z1358,Z5266,Z1358,Z1358⟩,⟨Z2276,Z6056,Z2276,Z2276⟩,⟨Z3430,Z6921,Z3430,Z3430⟩⟩,⟨⟨Z615,Z4703,Z615,Z615⟩,⟨Z1720,Z5488,Z1720,Z1720⟩,⟨(R (R Z2480 u16 16) u64 64),Z6420,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3670,Z7141,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z854 65),(R Z5013 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5674,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2735,Z6719,Z2735,Z2735⟩,⟨Z3861,Z7308,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3902 u84 84),(R Z7359 u28 28),(R u1 Z18 1)⟩,⟨Z938,Z5040,Z938,Z938⟩,⟨(R Z1973 u104 104),(R Z5717 u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2839 63),Z6747,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,(R Z7643 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5166 u84 84) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,Z5841,Z2198,Z2198⟩,⟨(R u126 Z3197 126),(R Z6851 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4562,(R Z7820 u99 99),(R u65 Z424 65)⟩,⟨Z1393,(R Z5294 u117 117),Z1393,Z1393⟩,⟨Z2348,Z6160,Z2348,Z2348⟩,⟨Z3501,(R Z6992 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u80 Z680 80),Z4926,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1758,(R Z5536 u93 93),Z1758,Z1758⟩,⟨Z2566,(R Z6508 u99 99),Z2566,Z2566⟩,⟨Z3737,Z7203,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4108 u117 117),Z7511,(R u65 Z34 65)⟩,⟨Z1038,(R Z5068 u84 84),Z1038,Z1038⟩,⟨(R u71 Z2019 71),(R Z5743 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R Z6769 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R Z4354 u117 117),(R Z7694 u28 28),Z296⟩,⟨(R (R Z1207 u32 32) u56 56),Z5216,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R Z2240 u99 99),(R Z5934 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3325,(R Z6877 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u90 Z485 90),(R Z4606 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1520 62),(R Z5429 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),Z6244,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3547,Z7033,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4961,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1819,(R (R Z5560 u93 93) u109 109),Z1819,Z1819⟩,⟨Z2630,(R Z6576 u99 99),Z2630,Z2630⟩,⟨Z3782,Z7240,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4160 u84 84) u109 109),Z7561,(R u65 Z67 65)⟩,⟨Z1086,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1086,Z1086⟩,⟨(R u57 Z2095 57),Z5772,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6808 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4404 u93 93),(R Z7738 u28 28),(R u71 Z325 71)⟩,⟨(R u90 Z1316 90),(R Z5250 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2256,Z6005,Z2256,Z2256⟩,⟨Z3378,Z6898,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z548 12),Z4654,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u1 Z1666 1),Z5468,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u109 109),(R Z6364 u28 28),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3620,(R Z7102 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),Z4996,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R Z5655 u109 109),Z1876,Z1876⟩,⟨(R u116 Z2700 116),(R Z6652 u99 99),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3825,(R Z7267 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4212,(R Z7594 u28 28),(R u12 Z158 12)⟩,⟨Z1121,(R Z5141 u84 84),Z1121,Z1121⟩,⟨Z2164,(R Z5803 u117 117),Z2164,Z2164⟩,⟨(R u121 Z3059 121),Z6831,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4495,(R Z7767 u28 28),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),Z5271,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z6076 u99 99),Z2285,Z2285⟩,⟨Z3441,Z6953,Z3441,Z3441⟩⟩,⟨⟨Z623,(R Z4904 u84 84),Z623,Z623⟩,⟨Z1729,(R Z5495 u117 117),Z1729,Z1729⟩,⟨(R u80 Z2493 80),Z6436,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3677,(R Z7152 u99 99),Z3677,Z3677⟩⟩,⟨⟨Z871,(R Z5017 u117 117),Z871,Z871⟩,⟨Z1926,(R (R Z5683 u109 109) u117 117),Z1926,Z1926⟩,⟨(R Z2744 u61 61),(R Z6724 u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3866,Z7316,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u84 84),(R Z7372 u104 104),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R Z5047 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1977,Z5723,Z1977,Z1977⟩,⟨(R (R Z2877 u117 117) u127 127),Z6752,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z267,Z4332,(R Z7648 u28 28),Z267⟩,⟨(R u71 Z1165 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z5855,Z2212,Z2212⟩,⟨(R u63 Z3229 63),(R Z6858 u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4571,(R Z7827 u99 99),(R u65 Z431 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5301,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u62 Z2358 62),Z6184,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3509,(R Z6998 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u80 Z691 80),Z4930,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1762,(R Z5542 u93 93),Z1762,Z1762⟩,⟨Z2585,Z6524,Z2585,Z2585⟩,⟨Z3752,(R Z7210 u104 104),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4124 u84 84),(R Z7515 u99 99),(R u1 Z38 1)⟩,⟨Z1049,(R Z5090 u84 84),Z1049,Z1049⟩,⟨Z2041,Z5754,Z2041,Z2041⟩,⟨(R u121 Z2955 121),Z6775,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4363,(R Z7705 u99 99),(R u7 Z306 7)⟩,⟨(R u96 Z1222 96),(R Z5224 u93 93),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2244,Z5957,Z2244,Z2244⟩,⟨Z3337,Z6885,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z496 12),(R Z4624 u109 109),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u63 Z1569 63),Z5447,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2404 63),(R Z6256 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3574,Z7044,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z746 71),(R Z4968 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z5566 u93 93),Z1825,Z1825⟩,⟨(R Z2635 u52 52),Z6588,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3787,Z7245,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4168 u84 84),Z7572,(R u65 Z71 65)⟩,⟨Z1098,(R (R Z5113 u84 84) u93 93),Z1098,Z1098⟩,⟨(R u121 Z2119 121),Z5781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3021 57),Z6812,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4415 u93 93),(R (R Z7743 u28 28) u104 104),(R u71 Z329 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5254 u117 117),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u12 Z2260 12),Z6020,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3385,Z6906,Z3385,Z3385⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z4667,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u1 Z1675 1),Z5475,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6380,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3642,Z7114,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z830 1),Z5003,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z5663,Z1888,Z1888⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6676 u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3837,(R (R Z7273 u99 99) u104 104),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4224 u109 109),(R Z7605 u99 99),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R Z5146 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,(R Z5817 u109 109),Z2173,Z2173⟩,⟨(R (R Z3092 u52 52) u64 64),Z6835,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4518,Z7773,(R u71 Z366 71)⟩,⟨Z1372,(R Z5277 u109 109),Z1372,Z1372⟩,⟨(R Z2293 u76 76),Z6092,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3447,Z6963,Z3447,Z3447⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4910 u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1740,(R Z5504 u117 117),Z1740,Z1740⟩,⟨(R u57 Z2512 57),(R Z6456 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,(R Z7157 u99 99),Z3696,Z3696⟩⟩,⟨⟨(R Z888 u26 26),Z5023,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1936,(R Z5689 u117 117),Z1936,Z1936⟩,⟨(R u62 Z2781 62),Z6731,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3875,Z7332,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,Z7342,(R u1 Z7 1)⟩,⟨(R u90 Z908 90),(R Z5030 u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1955,Z5708,Z1955,Z1955⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6739,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z194,Z4236,(R Z7614 u99 99),Z194⟩,⟨(R u7 Z1137 7),(R Z5155 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u122 122),(R (R Z5824 u109 109) u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u116 Z3106 116),(R Z6842 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4535,(R (R Z7798 u99 99) u104 104),(R u1 Z398 1)⟩,⟨Z1384,(R Z5285 u109 109),Z1384,Z1384⟩,⟨Z2310,Z6124,Z2310,Z2310⟩,⟨Z3456,Z6976,Z3456,Z3456⟩⟩,⟨⟨Z660,(R Z4915 u84 84),Z660,Z660⟩,⟨Z1750,(R Z5525 u93 93),Z1750,Z1750⟩,⟨(R u121 Z2535 121),(R Z6476 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,Z7169,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4074,(R Z7494 u99 99),(R u65 Z27 65)⟩,⟨Z971,(R Z5061 u84 84),Z971,Z971⟩,⟨(R u7 Z1990 7),(R Z5730 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6757 u99 99),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨Z289,Z4342,(R Z7660 u99 99),Z289⟩,⟨(R u71 Z1174 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2225,Z5890,Z2225,Z2225⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6865 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z451 12),(R Z4590 u109 109),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R Z1469 u61 61),(R Z5420 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2367 62),Z6200,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3522,Z7012,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R Z4952 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,(R Z5549 u93 93),Z1773,Z1773⟩,⟨(R u116 Z2598 116),(R Z6548 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3762,(R Z7222 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4136 u84 84) u93 93),(R Z7541 u104 104),(R u1 Z44 1)⟩,⟨Z1076,(R Z5096 u84 84),Z1076,Z1076⟩,⟨(R Z2054 u56 56),(R Z5761 u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2960 121),Z6797,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4390 u93 93) u109 109),Z7719,(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R Z5229 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2249 12),Z5980,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3353,(R Z6891 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z535,(R (R Z4636 u109 109) u117 117),Z535,Z535⟩,⟨(R u96 Z1637 96),(R Z5456 u109 109),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u63 Z2413 63),(R Z6276 u104 104),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3593,Z7082,Z3593,Z3593⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R (R Z4975 u93 93) u117 117),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1836,(R (R Z5573 u93 93) u117 117),Z1836,Z1836⟩,⟨(R u116 Z2646 116),Z6616,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3805,(R Z7253 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4182 u84 84),Z7584,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5131 u84 84),Z1105,Z1105⟩,⟨Z2145,(R (R Z5792 u109 109) u117 117),Z2145,Z2145⟩,⟨(R u57 Z3032 57),(R Z6819 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,Z4478,(R (R Z7751 u28 28) u99 99),Z334⟩,⟨Z1341,Z5262,Z1341,Z1341⟩,⟨Z2271,Z6040,Z2271,Z2271⟩,⟨Z3425,(R Z6912 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z606,Z4688,Z606,Z606⟩,⟨(R u65 Z1704 65),(R Z5483 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6408,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3661,(R (R Z7130 u28 28) u99 99),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z5008 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1898,Z5670,Z1898,Z1898⟩,⟨Z2726,Z6713,Z2726,Z2726⟩,⟨Z3858,(R Z7283 u104 104),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R Z7356 u28 28),(R u1 Z15 1)⟩,⟨Z917,Z5036,Z917,Z917⟩,⟨Z1969,Z5712,Z1969,Z1969⟩,⟨(R u126 Z2818 126),(R Z6743 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4247,(R Z7633 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5161 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R (R Z5833 u109 109) u117 117),Z2189,Z2189⟩,⟨(R u62 Z3192 62),(R Z6847 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4556,(R Z7808 u104 104),(R u65 Z418 65)⟩,⟨Z1390,(R Z5290 u109 109),Z1390,Z1390⟩,⟨(R Z2319 u61 61),(R Z6144 u99 99),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3491,Z6984,Z3491,Z3491⟩⟩,⟨⟨Z677,Z4922,Z677,Z677⟩,⟨Z1755,(R Z5530 u93 93),Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z6496 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7179,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4096,Z7503,(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5065 u84 84) u109 109),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5736,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z293,Z4348,(R Z7691 u28 28),Z293⟩,⟨(R Z1203 u32 32),Z5212,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2237 u99 99),Z5922,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3319,Z6870,Z3319,Z3319⟩⟩,⟨⟨(R u90 Z476 90),Z4597,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1473 u61 61),(R Z5425 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2390 126),Z6224,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,Z7026,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),(R Z4958 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1790,(R (R Z5555 u93 93) u117 117),Z1790,Z1790⟩,⟨(R Z2611 u122 122),(R Z6560 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3776,(R Z7231 u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u84 84),(R Z7551 u99 99),(R u65 Z64 65)⟩,⟨Z1080,(R (R Z5104 u84 84) u93 93),Z1080,Z1080⟩,⟨(R u57 Z2086 57),Z5768,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6802,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4400 u93 93),Z7731,(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5247,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨Z3373,Z6895,Z3373,Z3373⟩⟩,⟨⟨(R Z543 u76 76),(R Z4644 u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5462,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2432,Z6352,Z2432,Z2432⟩,⟨Z3610,Z7096,Z3610,Z3610⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4993,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u116 Z1864 116),(R (R Z5582 u93 93) u117 117),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2695 116),(R (R Z6636 u99 99) u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3821,Z7262,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z141,(R Z4200 u93 93),(R Z7591 u28 28),Z141⟩,⟨Z1114,(R Z5138 u84 84),Z1114,Z1114⟩,⟨Z2160,(R Z5798 u117 117),Z2160,Z2160⟩,⟨(R u121 Z3047 121),Z6825,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4488,(R (R Z7760 u28 28) u104 104),(R u7 Z340 7)⟩,⟨Z1359,Z5268,Z1359,Z1359⟩,⟨Z2279,Z6060,Z2279,Z2279⟩,⟨Z3434,(R Z6922 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z618,Z4704,Z618,Z618⟩,⟨Z1723,Z5489,Z1723,Z1723⟩,⟨Z2481,(R Z6424 u99 99),Z2481,Z2481⟩,⟨Z3671,(R Z7145 u99 99),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z856 65),Z5014,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5678,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2738,Z6720,Z2738,Z2738⟩,⟨Z3862,Z7309,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3903 u84 84),Z7366,(R u65 Z19 65)⟩,⟨Z940,Z5042,Z940,Z940⟩,⟨(R Z1974 u104 104),Z5718,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2848 u56 56),Z6748,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4324,(R Z7644 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2204,(R Z5843 u117 117),Z2204,Z2204⟩,⟨(R u126 Z3198 126),Z6852,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4564,(R (R Z7823 u99 99) u104 104),(R u65 Z427 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5296,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R u62 Z2351 62),Z6168,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3503,(R Z6993 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u80 Z682 80),Z4927,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1759,(R Z5537 u93 93),Z1759,Z1759⟩,⟨(R Z2581 u52 52),Z6512,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3738,Z7204,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z35,Z4115,(R Z7512 u28 28),Z35⟩,⟨Z1044,(R (R Z5069 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u71 Z2023 71),Z5745,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),Z6771,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R Z4355 u117 117),(R Z7696 u28 28),Z297⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5218 u117 117),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2241 u99 99),Z5942,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3326,Z6878,Z3326,Z3326⟩⟩,⟨⟨(R u90 Z486 90),(R Z4608 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1553,Z5443,Z1553,Z1553⟩,⟨(R Z2396 u109 109),Z6245,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3550,Z7037,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4962 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1820,(R (R Z5561 u93 93) u109 109),Z1820,Z1820⟩,⟨Z2632,Z6580,Z2632,Z2632⟩,⟨Z3783,(R Z7241 u99 99),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4162 u84 84),Z7565,(R u65 Z68 65)⟩,⟨Z1088,(R (R Z5108 u84 84) u93 93),Z1088,Z1088⟩,⟨(R u57 Z2099 57),(R Z5775 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3018,Z6809,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4406 u93 93) u117 117),(R Z7740 u28 28),(R u71 Z326 71)⟩,⟨(R u90 Z1317 90),Z5251,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u12 Z2257 12),Z6008,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3380,Z6900,Z3380,Z3380⟩⟩,⟨⟨(R u12 Z550 12),Z4655,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u1 Z1669 1),Z5471,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6368,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3632,Z7103,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z817 1),Z4997,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1877,Z5656,Z1877,Z1877⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6656 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3830,Z7268,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4214,(R Z7596 u28 28),(R u12 Z159 12)⟩,⟨(R Z1123 u94 94),(R Z5142 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2166,Z5805,Z2166,Z2166⟩,⟨(R u121 Z3060 121),(R Z6832 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4498 u117 117),(R Z7769 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1365 u28 28),Z5272,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2290 u76 76),Z6080,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3443,Z6955,Z3443,Z3443⟩⟩,⟨⟨Z625,(R Z4906 u84 84),Z625,Z625⟩,⟨Z1732,Z5497,Z1732,Z1732⟩,⟨(R (R Z2501 u104 104) u128 128),Z6440,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3689,(R (R Z7153 u99 99) u104 104),Z3689,Z3689⟩⟩,⟨⟨Z877,Z5019,Z877,Z877⟩,⟨Z1928,(R Z5685 u109 109),Z1928,Z1928⟩,⟨Z2772,Z6725,Z2772,Z2772⟩,⟨Z3868,Z7320,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4054,Z7489,(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z5049,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R Z5725 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6753,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨Z268,Z4334,(R Z7649 u28 28),Z268⟩,⟨(R u71 Z1167 71),(R Z5176 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2216,(R Z5858 u117 117),Z2216,Z2216⟩,⟨(R u63 Z3230 63),Z6859,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z436,(R Z4576 u117 117),(R Z7834 u104 104),Z436⟩,⟨Z1450,(R Z5303 u117 117),Z1450,Z1450⟩,⟨(R u62 Z2360 62),Z6188,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3512,Z7003,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z693 80),Z4931,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1763,(R Z5544 u93 93),Z1763,Z1763⟩,⟨(R Z2586 u52 52),Z6532,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3756,Z7211,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4130 u84 84),Z7518,(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5091 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2048,Z5755,Z2048,Z2048⟩,⟨(R u121 Z2956 121),Z6793,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z313 7),Z4364,(R Z7707 u104 104),(R u7 Z313 7)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5225 u93 93),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2245,Z5960,Z2245,Z2245⟩,⟨Z3339,Z6887,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z499 12),(R Z4628 u109 109),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1574 u32 32),Z5448,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 Z2407 63),Z6260,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3575,(R Z7046 u99 99),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R Z4969 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R Z5567 u93 93),Z1827,Z1827⟩,⟨(R Z2637 u52 52),Z6592,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3789,(R Z7248 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z88,(R Z4170 u84 84),Z7574,Z88⟩,⟨Z1100,(R Z5127 u84 84),Z1100,Z1100⟩,⟨(R u121 Z2123 121),(R Z5784 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3022 57),(R Z6813 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4416 u93 93),(R Z7744 u28 28),(R u71 Z330 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5256,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u12 Z2261 12),Z6028,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3386,Z6908,Z3386,Z3386⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),Z4668,(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R u65 Z1692 65),Z5476,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6384 u104 104),Z2454,Z2454⟩,⟨Z3644,(R Z7121 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R Z5004 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,(R Z5664 u109 109),Z1893,Z1893⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z6680 u104 104),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3839,(R Z7274 u99 99),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4226,(R Z7607 u104 104),(R Z189 u76 76)⟩,⟨(R Z1128 u94 94),(R Z5148 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,(R Z5818 u109 109),Z2175,Z2175⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6838,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4524 u109 109),Z7775,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1373,Z5278,Z1373,Z1373⟩,⟨(R Z2294 u76 76),Z6100,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3449,Z6965,Z3449,Z3449⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4911 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1743,(R Z5521 u93 93),Z1743,Z1743⟩,⟨(R u57 Z2515 57),Z6460,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3707,(R Z7158 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u90 Z895 90),Z5024,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1937,Z5691,Z1937,Z1937⟩,⟨(R u62 Z2789 62),Z6734,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3876,(R Z7333 u28 28),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37590 ok37590)
