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
private def s19317 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 125351037190184) (lf 286725) (lf 286725)) (node (lf 1369121227842879504) (lf 1130525562327777302) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6510338135) (lf 3506553)) (node (node (lf 1155085) (lf 900819988146356278) (lf 1155085) (lf 1155085)) (node (lf 15235326147) (lf 16845226054) (lf 15235326147) (lf 15235326147)) (lf 59930565173291) (lf 963870384875814966)) (node (node (lf 153937533632520) (lf 963880277460566088) (lf 153937533632520) (lf 153937533632520)) (node (lf 121509793800333) (lf 765688905688498188) (lf 121509793800333) (lf 121509793800333)) (lf 2056413) (lf 126453166162010)) (node (node (lf 10773096719422698307588) (lf 1035953265466703962) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48934106603593) (lf 765696606430642202) (lf 48934106603593) (lf 48934106603593)) (lf 3350935) (lf 918820091930968092))) (node (node (node (lf 1335435) (lf 94564040261676) (lf 1335435) (lf 1335435)) (node (lf 34638307581975) (lf 1130496975964553252) (lf 34638307581975) (lf 34638307581975)) (lf 193520556818524) (lf 3539327)) (node (node (lf 1302667) (lf 8486511180285328752694) (lf 1302667) (lf 1302667)) (node (lf 117111478853765) (lf 8191020976244990836744) (lf 117111478853765) (lf 117111478853765)) (lf 958515) (lf 116557561364538)) (node (node (lf 10478164998020038606860) (lf 8412670172889455689804) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1679561) (lf 765693303735009300) (lf 1679561) (lf 1679561)) (lf 3547567) (lf 1117018061242564708)) (node (node (lf 1035923583015338118) (lf 138003608412254) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6510288969) (lf 855785095276511268) (lf 6510288969) (lf 6510288969)) (lf 3473749) (lf 9150593952646429409308))) (node (node (node (lf 13221568645) (lf 8265096202707324796972) (lf 13221568645) (lf 13221568645)) (node (lf 16711622839) (lf 137999850258470) (lf 16711622839) (lf 16711622839)) (lf 15504023779) (lf 100064618266664)) (node (node (lf 1812127763) (lf 1035940071326974010) (lf 1812127763) (lf 1812127763)) (node (lf 40136939708425) (lf 828753600028393480) (lf 40136939708425) (lf 40136939708425)) (lf 1728691) (lf 1035937872303685643)) (node (node (lf 6375596055) (lf 9150621000632472748108) (lf 6375596055) (lf 6375596055)) (node (lf 46734814781461) (lf 972858890755178516) (lf 46734814781461) (lf 46734814781461)) (lf 3522841) (lf 6715389547731715719196)) (node (node (lf 94569476931722) (lf 137997836992520) (lf 94569476931722) (lf 94569476931722)) (node (lf 1117012018962530504) (lf 972868784883286054) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3342687) (lf 94565113888808))) (node (node (node (lf 4899086345) (lf 1026915280154820652) (lf 4899086345) (lf 4899086345)) (node (lf 4228341807) (lf 16845226032) (lf 4228341807) (lf 4228341807)) (lf 61029808136231) (lf 94567328596012)) (node (node (lf 1237015) (lf 1035951066443415610) (lf 1237015) (lf 1237015)) (node (lf 99740291233317385788735498) (lf 7969876220142187741192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130775) (lf 1117009264881107028)) (node (node (lf 2885984291) (lf 1008923970718351446) (lf 2885984291) (lf 2885984291)) (node (lf 990910679573102740) (lf 999881586956959766) (lf 990910679573102740) (lf 990910679573102740)) (lf 3309867) (lf 9150404801462079504412)) (node (node (lf 3288719403) (lf 1130496974890811412) (lf 3288719403) (lf 3288719403)) (node (lf 6510321749) (lf 118753161953328) (lf 6510321749) (lf 6510321749)) (lf 3441003) (lf 954873077803057192)))) (node (node (node (node (lf 548883) (lf 1026943867054456872) (lf 548883) (lf 548883)) (node (lf 1499315) (lf 765696606900404250) (lf 1499315) (lf 1499315)) (lf 6376087583) (lf 3375485)) (node (node (lf 81000834017446539126980612) (lf 9150503894947532996662) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55531042021443) (lf 138003608354910) (lf 55531042021443) (lf 55531042021443)) (lf 13355938164705535475754) (lf 1008906381149601846)) (node (node (lf 85231410240267290920763402) (lf 1008916274136957000) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6375989323) (lf 999900281742016524) (lf 6375989323) (lf 6375989323)) (lf 7449862207) (lf 136347495645195)) (node (node (lf 11611185285) (lf 1117019159478976602) (lf 11611185285) (lf 11611185285)) (node (lf 66526963769431) (lf 6272640672762163413028) (lf 66526963769431) (lf 66526963769431)) (lf 3227975) (lf 9150503880653881835548))) (node (node (node (lf 1597603) (lf 94565114003500) (lf 1597603) (lf 1597603)) (node (lf 101717107957927) (lf 1130514568150859812) (lf 101717107957927) (lf 101717107957927)) (lf 15101321437) (lf 819740903416971292)) (node (node (lf 1433735) (lf 9150620988537844842550) (lf 1433735) (lf 1433735)) (node (lf 125908377182341) (lf 675614714117668872) (lf 125908377182341) (lf 125908377182341)) (lf 811091) (lf 125351036928011)) (node (node (lf 10537361549) (lf 9150548943038434689100) (lf 10537361549) (lf 10537361549)) (node (lf 1728595) (lf 882786895388868628) (lf 1728595) (lf 1728595)) (lf 3178765) (lf 136347495776267)) (node (node (lf 26940786663461) (lf 1130488177992351752) (lf 26940786663461) (lf 26940786663461)) (node (lf 123709622509781) (lf 828755801064947750) (lf 123709622509781) (lf 123709622509781)) (lf 3424599) (lf 1035913683316555804))) (node (node (node (lf 11074183301) (lf 963864884297777196) (lf 11074183301) (lf 11074183301)) (node (lf 34638576050203) (lf 1130511270018580522) (lf 34638576050203) (lf 34638576050203)) (lf 15504007331) (lf 116557292929064)) (node (node (lf 14161191059) (lf 1008922871206674490) (lf 14161191059) (lf 14161191059)) (node (lf 13490495625) (lf 765686706665242632) (lf 13490495625) (lf 13490495625)) (lf 958549) (lf 1008918475777507404)) (node (node (lf 1564831) (lf 8412679184486756958292) (lf 1564831) (lf 1564831)) (node (lf 102762974708232082422267924) (lf 8191048005539336503318) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3293467) (lf 774704903854850076)) (node (node (lf 26941055131661) (lf 1130496974353940492) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232909840411) (lf 855785095679164458) (lf 52232909840411) (lf 52232909840411)) (lf 3514795) (lf 100062672109608))) (node (node (node (lf 109960357789828) (lf 900819985864540214) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819292319) (lf 16845832302) (lf 12819292319) (lf 12819292319)) (lf 1892581) (lf 963864887586111532)) (node (node (lf 84023517546408279781031942) (lf 125351439925306) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 113263322349706) (lf 7969903241739952013320) (lf 113263322349706) (lf 113263322349706)) (lf 16577650871) (lf 1008923973335646294)) (node (node (lf 11208532131) (lf 1117010363385856086) (lf 11208532131) (lf 11208532131)) (node (lf 52232641372183) (lf 8191210135125922136086) (lf 52232641372183) (lf 52232641372183)) (lf 3309873) (lf 85767947239452)) (node (node (lf 3154468903) (lf 137998641971220) (lf 3154468903) (lf 3154468903)) (node (lf 6241820701) (lf 104465953570878) (lf 6241820701) (lf 6241820701)) (lf 3309935) (lf 1008918473160097832)))) (node (node (node (node (lf 1138821) (lf 819749694074175532) (lf 1138821) (lf 1138821)) (node (lf 12416606357) (lf 1130507970409906202) (lf 12416606357) (lf 12416606357)) (lf 1008928926440472734) (lf 3473789)) (node (node (lf 918820095354028164) (lf 8265105215404137693238) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 55531042086981) (lf 5534689829625983565832) (lf 55531042086981) (lf 55531042086981)) (lf 7315742765) (lf 1035927976698888203)) (node (node (lf 711654513434574986) (lf 8412724213885960978504) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 7449862223) (lf 7231799298206673846292) (lf 7449862223) (lf 7449862223)) (lf 3187075) (lf 1035951066443415563)) (node (node (lf 1026915284114751620) (lf 9150612004428334268512) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8120901719) (lf 765702099828031524) (lf 8120901719) (lf 8120901719)) (lf 3293515) (lf 9150548916650155622428))) (node (node (node (lf 1409359877) (lf 9150485875051465343020) (lf 1409359877) (lf 1409359877)) (node (lf 105015642742935) (lf 137999849750566) (lf 105015642742935) (lf 105015642742935)) (lf 15101305049) (lf 954848892238331932)) (node (node (lf 1695919) (lf 109957203165242) (lf 1695919) (lf 1695919)) (node (lf 8412670170696942895236) (lf 8191029983444245594120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023651) (lf 9329000506)) (node (node (lf 14832345229) (lf 112157300310092) (lf 14832345229) (lf 14832345229)) (node (lf 6107619411) (lf 882786895523250196) (lf 6107619411) (lf 6107619411)) (lf 3211535) (lf 918820090991149084)) (node (node (lf 1400875) (lf 137997836484616) (lf 1400875) (lf 1400875)) (node (lf 136904298930391) (lf 909818389160394790) (lf 136904298930391) (lf 136904298930391)) (lf 3391835) (lf 94561892663336))) (node (node (node (lf 1105927) (lf 1026915279752085548) (lf 1105927) (lf 1105927)) (node (lf 11584834534455803985946) (lf 138000118693930) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 13134604257418382426180) (lf 123154362794024)) (node (node (lf 5704491029) (lf 1008923970718318650) (lf 5704491029) (lf 5704491029)) (node (lf 1646729) (lf 909801896485978120) (lf 1646729) (lf 1646729)) (lf 8121147479) (lf 1117004867103031372)) (node (node (lf 12819095703) (lf 116555346821204) (lf 12819095703) (lf 12819095703)) (node (lf 121510599237829) (lf 828752501456273430) (lf 121510599237829) (lf 121510599237829)) (lf 3490077) (lf 774704904928591900)) (node (node (lf 26941055082509) (lf 1130507969470382092) (lf 26941055082509) (lf 26941055082509)) (node (lf 12765570287955624935450) (lf 7969849217236121141290) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3424613) (lf 117653516009512))) (node (node (node (lf 106507) (lf 1026920777309962294) (lf 106507) (lf 106507)) (node (lf 1597507) (lf 972881980969123902) (lf 1597507) (lf 1597507)) (lf 16711999689) (lf 1035922481624170540)) (node (node (lf 963857191810515078) (lf 7822338331533634011208) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 100344827939107644646129676) (lf 7453151215494289850380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1693419988264583256) (lf 117656804737110)) (node (node (lf 11476983971) (lf 9150593984532266614870) (lf 11476983971) (lf 11476983971)) (node (lf 1108007568621101266) (lf 6272631660065350516762) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3359035) (lf 1116978477548388380)) (node (node (lf 7449468967) (lf 1130488178931875862) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 999917876880851032) (lf 15101304989) (lf 15101304989)) (lf 3391859) (lf 963886874261880872)))) (node (node (node (node (lf 1204359) (lf 8412535047308448284716) (lf 1204359) (lf 1204359)) (node (lf 101167016476820) (lf 1130522264061280282) (lf 101167016476820) (lf 101167016476820)) (lf 122609909481630) (lf 3383707)) (node (node (lf 253969) (lf 1026920777310224438) (lf 253969) (lf 253969)) (node (lf 117111747289283) (lf 7231790284410349322248) (lf 117111747289283) (lf 117111747289283)) (lf 7449960551) (lf 1116992772206690358)) (node (node (lf 1286173) (lf 9150611991234194735176) (lf 1286173) (lf 1286173)) (node (lf 1695949) (lf 828753600833699860) (lf 1695949) (lf 1695949)) (lf 3293443) (lf 1117015860944044043)) (node (node (lf 88858040197222780681601030) (lf 9150621013826612281444) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 66526426865737) (lf 765702103988781092) (lf 66526426865737) (lf 66526426865737)) (lf 3457357) (lf 1116978477548650524))) (node (node (node (lf 4630814725) (lf 8412634126500250615852) (lf 4630814725) (lf 4630814725)) (node (lf 9076626847213796245654) (lf 137999849930790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6913040483) (lf 1035913683047514123)) (node (node (lf 3288473609) (lf 1117002666804314170) (lf 3288473609) (lf 3288473609)) (node (lf 98531217821735768226848774) (lf 738665110377365512) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2056403) (lf 954873081225707592)) (node (node (lf 2080595991) (lf 1008918473831350348) (lf 2080595991) (lf 2080595991)) (node (lf 14295916691) (lf 972858889278636052) (lf 14295916691) (lf 14295916691)) (lf 3326223) (lf 1026906483658653724)) (node (node (lf 90068884532267570048622602) (lf 137997836664840) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 136903762026697) (lf 909828290939273254) (lf 136903762026697) (lf 136903762026697)) (lf 3539291) (lf 94564040146984))) (node (node (node (lf 581639) (lf 8486511174787770613804) (lf 581639) (lf 581639)) (node (lf 4094124061) (lf 16844898352) (lf 4094124061) (lf 4094124061)) (lf 125909316706469) (lf 9329000488)) (node (node (lf 117108525670533) (lf 126450683035706) (lf 117108525670533) (lf 117108525670533)) (node (lf 58829979607107) (lf 972878683709308936) (lf 58829979607107) (lf 58829979607107)) (lf 974903) (lf 1008922873824018516)) (node (node (lf 1843357) (lf 9150593983432754987092) (lf 1843357) (lf 1843357)) (node (lf 990910679573217476) (lf 8191102048734865047574) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227943) (lf 7527091322972686172188)) (node (node (lf 11611226276) (lf 137998105427980) (lf 11611226276) (lf 11611226276)) (node (lf 6510321755) (lf 122058139484208) (lf 6510321755) (lf 6510321755)) (lf 3359079) (lf 126450682773544))) (node (node (node (lf 1155211) (lf 7896107283534492270646) (lf 1155211) (lf 1155211)) (node (lf 5570650179) (lf 1130525565414785092) (lf 5570650179) (lf 5570650179)) (lf 2040009) (lf 100064886734902)) (node (node (lf 5972877333) (lf 954873078205808712) (lf 5972877333) (lf 5972877333)) (node (lf 112713566560397) (lf 828747003226963980) (lf 112713566560397) (lf 112713566560397)) (lf 893021) (lf 123154631229530)) (node (node (lf 1351717) (lf 1026943867054456922) (lf 1351717) (lf 1351717)) (node (lf 1108007568621101206) (lf 765696602269892634) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3506491) (lf 900805693421453340)) (node (node (lf 12819226791) (lf 138001058545686) (lf 12819226791) (lf 12819226791)) (node (lf 1008927826794610844) (lf 999917870841004102) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3408249) (lf 1008923970718318632))))) (node (node (node (node (node (lf 548869) (lf 126450683035688) (lf 548869) (lf 548869)) (node (lf 1369121227842846736) (lf 137998776516630) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 6510338127) (lf 3539321)) (node (node (lf 24740957921293) (lf 9150485880549023481910) (lf 24740957921293) (lf 24740957921293)) (node (lf 15235375299) (lf 1130522267282505802) (lf 15235375299) (lf 15235375299)) (lf 61030076801099) (lf 963870385144250422)) (node (node (lf 1269787) (lf 8265105225299742343240) (lf 1269787) (lf 1269787)) (node (lf 990904631520952460) (lf 828755799320117260) (lf 990904631520952460) (lf 990904631520952460)) (lf 2048220) (lf 9329000538)) (node (node (lf 11611185315) (lf 125351439925338) (lf 11611185315) (lf 11611185315)) (node (lf 66526426882133) (lf 972878684917268506) (lf 66526426882133) (lf 66526426882133)) (lf 3547567) (lf 8412634117704157593628))) (node (node (node (lf 1597579) (lf 1008900880973905964) (lf 1597579) (lf 1597579)) (node (lf 11437512784544503578662) (lf 137999715532836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 193520556818520) (lf 9328459783)) (node (node (lf 1433739) (lf 1008906379203444790) (lf 1433739) (lf 1433739)) (node (lf 125908377247941) (lf 666607519023661064) (lf 125908377247941) (lf 125908377247941)) (lf 974947) (lf 9060433978)) (node (node (lf 85837127663780156267462668) (lf 8486457149184428113996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1843405) (lf 828755799856988180) (lf 1843405) (lf 1843405)) (lf 3383707) (lf 126450951569419)) (node (node (lf 1035927981061849222) (lf 1130480481410842632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8120967257) (lf 972878685588357156) (lf 8120967257) (lf 8120967257)) (lf 3490133) (lf 8486529180390187106332))) (node (node (node (lf 10000375941) (lf 8486457131592242069548) (lf 10000375941) (lf 10000375941)) (node (lf 16711622839) (lf 138000118186026) (lf 16711622839) (lf 16711622839)) (lf 15369789635) (lf 100064886702120)) (node (node (lf 10134659219) (lf 1117004865827602490) (lf 10134659219) (lf 10134659219)) (node (lf 48933166964745) (lf 747672309632122888) (lf 48933166964745) (lf 48933166964745)) (lf 1126035161941164210) (lf 1117002667811340360)) (node (node (lf 6375858207) (lf 1117004865827848268) (lf 6375858207) (lf 6375858207)) (node (lf 48933972254741) (lf 6272586621870053474326) (lf 48933972254741) (lf 48933972254741)) (lf 3162395) (lf 774704901707366428)) (node (node (lf 95668988559498) (lf 1130488178260787212) (lf 95668988559498) (lf 95668988559498)) (node (lf 1117015867454570696) (lf 7969903258232626429990) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3408225) (lf 1116987273641295912))) (node (node (node (lf 4899282953) (lf 9150611975841031946284) (lf 4899282953) (lf 4899282953)) (node (lf 4228341791) (lf 138001461477438) (lf 4228341791) (lf 4228341791)) (lf 65427854647335) (lf 900814492802809900)) (node (node (lf 3691175955) (lf 123152416636986) (lf 3691175955) (lf 3691175955)) (node (lf 927853687049044106) (lf 8191237149027105013768) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130743) (lf 1117009263874179083)) (node (node (lf 2886000675) (lf 1026938369496268886) (lf 2886000675) (lf 2886000675)) (node (lf 1761367) (lf 909828289865531414) (lf 1761367) (lf 1761367)) (lf 3326251) (lf 900805692213379100)) (node (node (lf 3288719399) (lf 137998641790996) (lf 3288719399) (lf 3288719399)) (node (lf 6510321741) (lf 972888576092618800) (lf 6510321741) (lf 6510321741)) (lf 3457387) (lf 1026930672914726952)))) (node (node (node (node (lf 548899) (lf 123152416636968) (lf 548899) (lf 548899)) (node (lf 1466531) (lf 1130496975293464602) (lf 1466531) (lf 1466531)) (lf 105784551419033653416149022) (lf 3391869)) (node (node (lf 95118293049477) (lf 8265096208204882935862) (lf 95118293049477) (lf 95118293049477)) (node (lf 46734412161093) (lf 5460866824533992112136) (lf 46734412161093) (lf 46734412161093)) (lf 13355929156955920744490) (lf 1008906381418037302)) (node (node (lf 85232590831888008332066826) (lf 1026930672914874440) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7449731147) (lf 5682272796012252938260) (lf 7449731147) (lf 7449731147)) (lf 210014640652382) (lf 136348770959450)) (node (node (lf 15369347237) (lf 136347495776346) (lf 15369347237) (lf 15369347237)) (node (lf 6510288983) (lf 747687702794911780) (lf 6510288983) (lf 6510288983)) (lf 3293511) (lf 8412670146501176623132))) (node (node (node (lf 7158066364012550996100) (lf 1116987273641410604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015777091751) (lf 1130525563267301412) (lf 105015777091751) (lf 105015777091751)) (lf 15101321433) (lf 85771235573788)) (node (node (lf 1695879) (lf 1116992771199942710) (lf 1695879) (lf 1695879)) (node (lf 8412670172896167502018) (lf 828744803935240200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 679987) (lf 125353654517818)) (node (node (lf 86322065875085) (lf 1008918473160212556) (lf 86322065875085) (lf 86322065875085)) (node (lf 5839167571) (lf 81368558469140) (lf 5839167571) (lf 5839167571)) (lf 3195149) (lf 136348770959466)) (node (node (lf 22542605918217) (lf 1130493675550572552) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311441764553) (lf 7453250308979743342630) (lf 119311441764553) (lf 119311441764553)) (lf 3490135) (lf 9150620974244193681436))) (node (node (node (lf 13221666949) (lf 8265105209906579554348) (lf 13221666949) (lf 13221666949)) (node (lf 32439015923739) (lf 138000118366250) (lf 32439015923739) (lf 32439015923739)) (lf 1035953273856082082) (lf 117656804573224)) (node (node (lf 10403111059) (lf 1035944469373550650) (lf 10403111059) (lf 10403111059)) (node (lf 14564270277) (lf 7969759126551875895304) (lf 14564270277) (lf 14564270277)) (lf 2023543) (lf 1008918476045942860)) (node (node (lf 1826975) (lf 9150548947436481200212) (lf 1826975) (lf 1826975)) (node (lf 102762974726246480931749908) (lf 6125057705276382412822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3375389) (lf 8264916049926136627228)) (node (node (lf 59926672416811) (lf 137998104920076) (lf 59926672416811) (lf 59926672416811)) (node (lf 50033349713947) (lf 909828291207708714) (lf 50033349713947) (lf 50033349713947)) (lf 3539297) (lf 1116992771199516712))) (node (node (node (lf 109960357789828) (lf 963870381587251254) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015575691422) (lf 1130511271360757822) (lf 105015575691422) (lf 105015575691422)) (lf 15504023753) (lf 94567328858156)) (node (node (lf 118209782145171) (lf 1117018059967332410) (lf 118209782145171) (lf 118209782145171)) (node (lf 1679437) (lf 8191327221019652587528) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 1008923973604081750)) (node (node (lf 11476967587) (lf 8412724221582542372950) (lf 11476967587) (lf 11476967587)) (node (lf 103367511432038939215151174) (lf 7969876227838769135638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359031) (lf 1026906483658801180)) (node (node (lf 4228243499) (lf 1130514567077117972) (lf 4228243499) (lf 4228243499)) (node (lf 6241755165) (lf 107764488454212) (lf 6241755165) (lf 6241755165)) (lf 3342703) (lf 1026932871938015272)))) (node (node (node (node (lf 1204357) (lf 7527091331768779194412) (lf 1204357) (lf 1204357)) (node (lf 12416491669) (lf 1130511268944838682) (lf 12416491669) (lf 12416491669)) (lf 123160269340830) (lf 3506557)) (node (node (lf 918828891447050372) (lf 8486466144289054965814) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 55531042021381) (lf 6124985639985762959368) (lf 55531042021381) (lf 55531042021381)) (lf 7315693645) (lf 100064618692662)) (node (node (lf 86871888846986) (lf 8486511190180933402696) (lf 86871888846986) (lf 86871888846986)) (node (lf 1695947) (lf 7453160227091591118868) (lf 1695947) (lf 1695947)) (lf 3195139) (lf 123154362876000)) (node (node (lf 1368103) (lf 1035951066711900256) (lf 1368103) (lf 1368103)) (node (lf 53332287332425) (lf 7010528450110397169700) (lf 53332287332425) (lf 53332287332425)) (lf 3375437) (lf 1026906483659063324))) (node (node (node (lf 2483101701) (lf 7822338316140471222316) (lf 2483101701) (lf 2483101701)) (node (lf 7010591510958326464662) (lf 138001058676774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15101305049) (lf 85771235835932)) (node (node (lf 927837191354269830) (lf 1008916274136809530) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 8412670172896167501956) (lf 6272586614173472079880) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2023635) (lf 136348502523962)) (node (node (lf 121506572181645) (lf 1117004865827717196) (lf 121506572181645) (lf 121506572181645)) (node (lf 5839151123) (lf 7453367392674450538516) (lf 5839151123) (lf 5839151123)) (lf 3244303) (lf 954848888546983964)) (node (node (lf 58827831877675) (lf 138001058430984) (lf 58827831877675) (lf 58827831877675)) (node (lf 136903762043081) (lf 972868784883105830) (lf 136903762043081) (lf 136903762043081)) (lf 3440987) (lf 918828887084204072))) (node (node (node (lf 73735) (lf 1035922479141044268) (lf 73735) (lf 73735)) (node (lf 11584825526706189451290) (lf 16845832240) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 13134604257418382426148) (lf 125353654517800)) (node (node (lf 10537312403) (lf 1117010363385823290) (lf 10537312403) (lf 10537312403)) (node (lf 1663051) (lf 972852292208689160) (lf 1663051) (lf 1663051)) (lf 8121147447) (lf 963886877550231636)) (node (node (lf 14966579351) (lf 1117009263874228308) (lf 14966579351) (lf 14966579351)) (node (lf 121510599237781) (lf 747680004737122326) (lf 121510599237781) (lf 121510599237781)) (lf 3522845) (lf 9150359765465805717532)) (node (node (lf 90673421238059478307651620) (lf 137998105100300) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12765561280206010400794) (lf 7969876238833885413418) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3457381) (lf 6040272936))) (node (node (node (lf 221195) (lf 100062672142390) (lf 221195) (lf 221195)) (node (lf 4765294659) (lf 1130525565012131902) (lf 4765294659) (lf 4765294659)) (lf 2040037) (lf 94567328989228)) (node (node (lf 963870385950048390) (lf 7896125307828606435400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13758980293) (lf 6051225687487578062860) (lf 13758980293) (lf 13758980293)) (lf 206716307144792) (lf 117657073172566)) (node (node (lf 12013854883) (lf 9150611998930776129622) (lf 12013854883) (lf 12013854883)) (node (lf 999917878962176150) (lf 738675004505620506) (lf 999917878962176150) (lf 999917878962176150)) (lf 3391803) (lf 7527172387765978988572)) (node (node (lf 7449600047) (lf 1130494776001740822) (lf 7449600047) (lf 7449600047)) (node (lf 14832804045) (lf 7969876249829001691198) (lf 14832804045) (lf 14832804045)) (lf 3424627) (lf 1008922871206674472)))) (node (node (node (node (lf 1335431) (lf 9150404810258172526636) (lf 1335431) (lf 1335431)) (node (lf 11946721428) (lf 1130525562596212762) (lf 11946721428) (lf 11946721428)) (lf 1843297) (lf 3408255)) (node (node (lf 385055) (lf 100062672404534) (lf 385055) (lf 385055)) (node (lf 125908377182403) (lf 666607516339306504) (lf 125908377182403) (lf 125908377182403)) (lf 7449960527) (lf 1116992771199516683)) (node (node (lf 15944730714125) (lf 1117002666804592712) (lf 15944730714125) (lf 15944730714125)) (node (lf 15101190345) (lf 7231871355800711905300) (lf 15101190345) (lf 15101190345)) (lf 3318163) (lf 1117015862219309152)) (node (node (lf 88859811084653856798556166) (lf 1117018059967381604) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973385289) (lf 90164651491364) (lf 5973385289) (lf 5973385289)) (lf 3375445) (lf 8412724189696705167388))) (node (node (node (lf 9463472261) (lf 8486421102795223040044) (lf 9463472261) (lf 9463472261)) (node (lf 9076653869361651826838) (lf 1130514568285077542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7181475939) (lf 85771235967004)) (node (node (lf 1204243) (lf 112156226453562) (lf 1204243) (lf 1204243)) (node (lf 98531217821735768159698950) (lf 7453223270889304653832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2056371) (lf 963880280480464968)) (node (node (lf 4228112411) (lf 9150593979034708475980) (lf 4228112411) (lf 4228112411)) (node (lf 14430134467) (lf 999880487445512212) (lf 14430134467) (lf 14430134467)) (lf 3227927) (lf 1035913683047612444)) (node (node (lf 90068884532267569981440010) (lf 1130514566271811592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 136904298930377) (lf 972878685722574886) (lf 136904298930377) (lf 136904298930377)) (lf 3211615) (lf 1008900880973791272))) (node (node (node (lf 1122439) (lf 1008900881645305900) (lf 1122439) (lf 1122439)) (node (lf 4094009373) (lf 138002265882672) (lf 4094009373) (lf 4094009373)) (lf 15369543845) (lf 136348502523944)) (node (node (lf 14295474325) (lf 7114276922) (lf 14295474325) (lf 14295474325)) (node (lf 99739700883462732043010058) (lf 999900281473581064) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986798647) (lf 1008922874092453972)) (node (node (lf 15033680028) (lf 9150611997831264501844) (lf 15033680028) (lf 15033680028)) (node (lf 990910679573217428) (lf 7453250300183650320406) (lf 990910679573217428) (lf 990910679573217428)) (lf 3309863) (lf 819740900128636956)) (node (node (lf 11611226252) (lf 1130485979774369812) (lf 11611226252) (lf 11611226252)) (node (lf 6241869909) (lf 972881979022753840) (lf 6241869909) (lf 6241869909)) (lf 3457383) (lf 7114014760))) (node (node (node (lf 1269899) (lf 900819987072614454) (lf 1269899) (lf 1269899)) (node (lf 6644392003) (lf 138001863524420) (lf 6644392003) (lf 6644392003)) (lf 136354878750920) (lf 900819990092513334)) (node (node (lf 5972877321) (lf 8265096218100487585864) (lf 5972877321) (lf 5972877321)) (node (lf 14832738501) (lf 7969732107153134878732) (lf 14832738501) (lf 14832738501)) (lf 892989) (lf 125353654517850)) (node (node (lf 55528357404707) (lf 1035951066443415642) (lf 55528357404707) (lf 55528357404707)) (node (lf 1108007568553951382) (lf 828755800259641370) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522875) (lf 8265042150715703230492)) (node (node (lf 104465350082726) (lf 1130507970141470742) (lf 104465350082726) (lf 104465350082726)) (node (lf 1826911) (lf 8191327257303536304202) (lf 1826911) (lf 1826911)) (lf 3424633) (lf 1026938369496236072))))) (node (node (node (node (node (lf 286731) (lf 7114276904) (lf 286731) (lf 286731)) (node (lf 1466419) (lf 1130493676758532122) (lf 1466419) (lf 1466419)) (lf 6376087639) (lf 3187075)) (node (node (lf 42334217805837) (lf 918834385582129206) (lf 42334217805837) (lf 42334217805837)) (node (lf 1017928978064244931) (lf 1130525565817438282) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 61030076604459) (lf 100064618561590)) (node (node (lf 50031738724379) (lf 8412679177889687191624) (lf 50031738724379) (lf 50031738724379)) (node (lf 1695823) (lf 7969759128750899150860) (lf 1695823) (lf 1695823)) (lf 7986864223) (lf 136347495645191)) (node (node (lf 125905692565667) (lf 1117018059967332442) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973401685) (lf 999900282681540634) (lf 5973401685) (lf 5973401685)) (lf 3178821) (lf 8486421093999130017820))) (node (node (node (lf 1335443) (lf 1026915279751823404) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578646) (lf 138001058660388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 193520556802136) (lf 85771235426332)) (node (node (lf 1695883) (lf 9150593966940080570422) (lf 1695883) (lf 1695883)) (node (lf 117111747289221) (lf 6051207670890045292552) (lf 117111747289221) (lf 117111747289221)) (lf 974931) (lf 9328869434)) (node (node (lf 10478164998020038557708) (lf 954875278302806092) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1843401) (lf 7231889370199221420052) (lf 1843401) (lf 1843401)) (lf 3178761) (lf 1117019159478976523)) (node (node (lf 1035927981531652230) (lf 1130484879457419272) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8120901705) (lf 7969849213937586257956) (lf 8120901705) (lf 8120901705)) (lf 3539285) (lf 1026906484061798428))) (node (node (node (lf 11074117765) (lf 954857686116761644) (lf 11074117765) (lf 11074117765)) (node (lf 2039993) (lf 138001058709546) (lf 2039993) (lf 2039993)) (lf 15369789603) (lf 9328607272)) (node (node (lf 10403094675) (lf 963886874261880890) (lf 10403094675) (lf 10403094675)) (node (lf 48933166948361) (lf 7453232278088559411208) (lf 48933166948361) (lf 48933166948361)) (lf 991349) (lf 954875280517398604)) (node (node (lf 1302683) (lf 963886874530332756) (lf 1302683) (lf 1302683)) (node (lf 102762974726248130400632900) (lf 828747003898052630) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195163) (lf 7527046286976412385308)) (node (node (lf 1417261) (lf 1130493675819008012) (lf 1417261) (lf 1417261)) (node (lf 1117015867454554312) (lf 972868786359828518) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3440993) (lf 100059450884136))) (node (node (node (lf 79791760605864921497911300) (lf 9150620983040286703660) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11732412989545260630046) (lf 138002266783818) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 13208400242012121219110) (lf 918828891312324652)) (node (node (lf 3691241495) (lf 1117015860944044090) (lf 3691241495) (lf 3691241495)) (node (lf 113263389532298) (lf 972852292208869384) (lf 113263389532298) (lf 113263389532298)) (lf 16577781975) (lf 1117009265149542484)) (node (node (lf 3422904355) (lf 1035945568885227606) (lf 3422904355) (lf 3422904355)) (node (lf 48934106488855) (lf 972878684648833046) (lf 48934106488855) (lf 48934106488855)) (lf 3522861) (lf 918820090991296540)) (node (node (lf 4228259887) (lf 138001058529300) (lf 4228259887) (lf 4228259887)) (node (lf 6510321693) (lf 909831590682116158) (lf 6510321693) (lf 6510321693)) (lf 3539307) (lf 954875276826345512)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015860944044072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466515) (lf 137999044444186) (lf 1466515) (lf 1466515)) (lf 123710025162911) (lf 3416479)) (node (node (lf 112711552966797) (lf 8486457137089800208438) (lf 112711552966797) (lf 112711552966797)) (node (lf 55530505183301) (lf 6272523563778688778248) (lf 55530505183301) (lf 55530505183301)) (lf 7315742821) (lf 1026920777309929483)) (node (node (lf 85232590957989897477251082) (lf 109958277054536) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6375989319) (lf 6272568606372032331796) (lf 6375989319) (lf 6375989319)) (lf 210014640652350) (lf 1026943869403299936)) (node (node (lf 125905692565637) (lf 8486529217773582450784) (lf 125905692565637) (lf 125905692565637)) (node (lf 66526426882121) (lf 7453232293481722200100) (lf 66526426882121) (lf 66526426882121)) (lf 3342663) (lf 8265105201110486532124))) (node (node (node (lf 1089541) (lf 7822320301741961707564) (lf 1089541) (lf 1089541)) (node (lf 105015777091735) (lf 137999716040740) (lf 105015777091735) (lf 105015777091735)) (lf 15101321433) (lf 900805696441352220)) (node (node (lf 1433759) (lf 954873077803057210) (lf 1433759) (lf 1433759)) (node (lf 7822338331541218279556) (lf 7231799291609604079624) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13651122103079349665842) (lf 126450682773515)) (node (node (lf 10537312397) (lf 1026932871938129996) (lf 10537312397) (lf 10537312397)) (node (lf 6107603027) (lf 972858889278455828) (lf 6107603027) (lf 6107603027)) (lf 3244301) (lf 774704900767809564)) (node (node (lf 26940786663433) (lf 1130494775062216712) (lf 26940786663433) (lf 26940786663433)) (node (lf 136903762043093) (lf 101166210220070) (lf 136903762043093) (lf 136903762043093)) (lf 3178841) (lf 1116978477548781596))) (node (node (node (lf 13221798021) (lf 9150548925446248644652) (lf 13221798021) (lf 13221798021)) (node (lf 11584834534455804051498) (lf 1130514568553513002) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1876069) (lf 9060433960)) (node (node (lf 12013723795) (lf 1117009263874179130) (lf 12013723795) (lf 12013723795)) (node (lf 1777865) (lf 101164196954120) (lf 1777865) (lf 1777865)) (lf 991351) (lf 1035940071326973963)) (node (node (lf 10671579287) (lf 1008922871206723668) (lf 10671579287) (lf 10671579287)) (node (lf 102762974726248130400518164) (lf 6272631657866327261206) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3391773) (lf 8412490002516081475612)) (node (node (lf 24741897609229) (lf 101164465954828) (lf 24741897609229) (lf 24741897609229)) (node (lf 12765570287955625001034) (lf 999900283755282474) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3375461) (lf 112155286781992))) (node (node (node (lf 13422895238) (lf 100061598400566) (lf 13422895238) (lf 13422895238)) (node (lf 1564857) (lf 138001460543550) (lf 1564857) (lf 1564857)) (lf 2040039) (lf 1008900883591462956)) (node (node (lf 118209782210711) (lf 1117019159478976570) (lf 118209782210711) (lf 118209782210711)) (node (lf 42336231399437) (lf 972852293685411848) (lf 42336231399437) (lf 42336231399437)) (lf 1693419988264583256) (lf 1035945571099918422)) (node (node (lf 12013838499) (lf 8486511197877514797142) (lf 12013838499) (lf 12013838499)) (node (lf 103367511432038939215151126) (lf 7969903249436533407766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424567) (lf 1035913683047759900)) (node (node (lf 7449468971) (lf 1130525562193559572) (lf 7449468971) (lf 7449468971)) (node (lf 15101305045) (lf 122058139484230) (lf 15101305045) (lf 15101305045)) (lf 3482023) (lf 1035940071326973992)))) (node (node (node (node (lf 1335429) (lf 7822239236948668891180) (lf 1335429) (lf 1335429)) (node (lf 12349489316) (lf 137999044624410) (lf 12349489316) (lf 12349489316)) (lf 123160269275294) (lf 3539325)) (node (node (lf 918828892453707914) (lf 9150548930943806783542) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97926681079912863791333380) (lf 666607514862911496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7315693613) (lf 100062672109579)) (node (node (lf 85772310036618) (lf 1008916274808094792) (lf 85772310036618) (lf 85772310036618)) (node (lf 1827023) (lf 675621315348185108) (lf 1827023) (lf 1827023)) (lf 3227907) (lf 123154631311456)) (node (node (lf 30239321546787) (lf 9150621011627589025888) (lf 30239321546787) (lf 30239321546787)) (node (lf 66526963769429) (lf 7453250307880231714852) (lf 66526963769429) (lf 66526963769429)) (lf 3391821) (lf 1035913683048022044))) (node (node (node (lf 4630585349) (lf 918828888023990316) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925158) (lf 1130507971215212582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843421) (lf 1008892087766876188)) (node (node (lf 1140957193) (lf 1026930672914726970) (lf 1140957193) (lf 1140957193)) (node (lf 98530627489893313900199942) (lf 828747002958528520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 2023603) (lf 136347495383051)) (node (node (lf 990878240020267148) (lf 8412724216084984234060) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14430150867) (lf 7969876226739257507860) (lf 14430150867) (lf 14430150867)) (lf 3260687) (lf 85767947091996)) (node (node (lf 90067113590792198824411146) (lf 1130507969201946632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709622493385) (lf 855785095410728998) (lf 123709622493385) (lf 123709622493385)) (lf 3473755) (lf 954857684640038952))) (node (node (node (lf 188423) (lf 94565114265644) (lf 188423) (lf 188423)) (node (lf 11584834533905444192282) (lf 138001460478000) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 107598678076771388835266596) (lf 126450682626059)) (node (node (lf 14295408787) (lf 123151745499194) (lf 14295408787) (lf 14295408787)) (node (lf 58829979623499) (lf 882806691161735176) (lf 58829979623499) (lf 58829979623499)) (lf 974951) (lf 963886877818667092)) (node (node (lf 1302685) (lf 8412724220483030745172) (lf 1302685) (lf 1302685)) (node (lf 119311307415701) (lf 828753600967917590) (lf 119311307415701) (lf 119311307415701)) (lf 3178789) (lf 819740897981153308)) (node (node (lf 90673421238059478307602444) (lf 1130514566540247052) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12765570287405265141786) (lf 8191327239711350259754) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3506533) (lf 123151745237032))) (node (node (node (lf 352267) (lf 1116992771199549494) (lf 352267) (lf 352267)) (node (lf 5033730115) (lf 138001460871230) (lf 5033730115) (lf 5033730115)) (lf 1876169) (lf 1116987273641295883)) (node (node (lf 963870386419851398) (lf 8265060189303468556360) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 14832738507) (lf 6272586616372495335436) (lf 14832738507) (lf 14832738507)) (lf 16711884985) (lf 1117010364392734806)) (node (node (lf 12013887651) (lf 9150621006130030886998) (lf 12013887651) (lf 12013887651)) (node (lf 9076798002144061571222) (lf 6272640667264605274138) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3440955) (lf 7822320292945868685340)) (node (node (lf 11745452199) (lf 1130496975025029142) (lf 11745452199) (lf 11745452199)) (node (lf 14832803997) (lf 999906875724578884) (lf 14832803997) (lf 14832803997)) (lf 3252619) (lf 1026937269984591912)))) (node (node (node (node (lf 1597575) (lf 918828887084318764) (lf 1597575) (lf 1597575)) (node (lf 12349374612) (lf 137999044952090) (lf 12349374612) (lf 12349374612)) (lf 1585320401457348696) (lf 3441023)) (node (node (lf 647199) (lf 1116992771199811638) (lf 647199) (lf 647199)) (node (lf 117111747322053) (lf 7453151213295266594824) (lf 117111747322053) (lf 117111747322053)) (lf 13503516619794991923246) (lf 1116992772475125814)) (node (node (lf 33537051025421) (lf 954875277229064268) (lf 33537051025421) (lf 33537051025421)) (node (lf 1695945) (lf 747678906701889556) (lf 1695945) (lf 1695945)) (lf 3449251) (lf 1035953265466703883)) (node (node (lf 88859811120685952352403462) (lf 1117019159479009382) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8120901717) (lf 909817289648767012) (lf 8120901717) (lf 8120901717)) (lf 3391829) (lf 8486511165991677591580))) (node (node (node (lf 10000343173) (lf 918828889097732140) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 1130522264866586662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6778806339) (lf 1116978477548142603)) (node (node (lf 1543675923) (lf 1008918473160097850) (lf 1543675923) (lf 1543675923)) (node (lf 1646665) (lf 7969732104954111623176) (lf 1646665) (lf 1646665)) (lf 1859795) (lf 109960223211592)) (node (node (lf 6375596059) (lf 1026932872340865100) (lf 6375596059) (lf 6375596059)) (node (lf 14430134419) (lf 7969903248337021779988) (lf 14430134419) (lf 14430134419)) (lf 3293463) (lf 85769020833820)) (node (node (lf 783720904639398026) (lf 1130522262853320712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008925627905638600) (lf 999900283486847014) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3277151) (lf 1026915279751708712))) (node (node (node (lf 1237127) (lf 9150593961442522431532) (lf 1237127) (lf 1237127)) (node (lf 1564735) (lf 138003205521456) (lf 1564735) (lf 1564735)) (lf 125909249589412) (lf 819749699509993516)) (node (node (lf 14295408773) (lf 136347495645242) (lf 14295408773) (lf 14295408773)) (node (lf 99740291179273090748661770) (lf 101164197462024) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986667575) (lf 1035944469373550603)) (node (node (lf 1335331) (lf 9150621005030519259220) (lf 1335331) (lf 1335331)) (node (lf 972894631594852500) (lf 7969759134248457289750) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326247) (lf 8412535038512355262492)) (node (node (lf 11611177100) (lf 1130488178797658132) (lf 11611177100) (lf 11611177100)) (node (lf 6241869901) (lf 107756837699632) (lf 6241869901) (lf 6241869901)) (lf 3359083) (lf 136347495383080))) (node (node (node (lf 1400971) (lf 8265042165009354391606) (lf 1400971) (lf 1400971)) (node (lf 13624713411) (lf 138002265882694) (lf 13624713411) (lf 13624713411)) (lf 61030211084331) (lf 918834388870463542)) (node (node (lf 5972860937) (lf 8412670170690432434248) (lf 5972860937) (lf 5972860937)) (node (lf 13758931085) (lf 6272640659568023879692) (lf 13758931085) (lf 13758931085)) (lf 761917) (lf 126452897726554)) (node (node (lf 55528357437477) (lf 123152416637018) (lf 55528357437477) (lf 55528357437477)) (node (lf 1777753) (lf 7010528444612839030810) (lf 1777753) (lf 1777753)) (lf 3277119) (lf 8412616103305648078876)) (node (node (lf 26941055115281) (lf 137998776188950) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332690034775) (lf 972888577569128522) (lf 53332690034775) (lf 53332690034775)) (lf 3449251) (lf 1117010363385823272))))) (node (node (node (node (node (lf 286739) (lf 136347495645224) (lf 286739) (lf 286739)) (node (lf 3959873587) (lf 1130494776270176282) (lf 3959873587) (lf 3959873587)) (lf 6376087631) (lf 3219847)) (node (node (lf 80999653353768227677749252) (lf 8265060179407863906358) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1613893) (lf 138002266177610) (lf 1613893) (lf 1613893)) (lf 13355938164705535475786) (lf 100064886997046)) (node (node (lf 50031738740763) (lf 9150548940839411433544) (lf 50031738740763) (lf 50031738740763)) (node (lf 5302214727) (lf 972854491231944716) (lf 5302214727) (lf 5302214727)) (lf 7986864191) (lf 136348502523994)) (node (node (lf 15369281699) (lf 126450951569498) (lf 15369281699) (lf 15369281699)) (node (lf 53332287348809) (lf 8191210137324945391642) (lf 53332287348809) (lf 53332287348809)) (lf 3162439) (lf 918820093004709916))) (node (node (node (lf 1597587) (lf 1035922479140782124) (lf 1597587) (lf 1597587)) (node (lf 11437512780695877238806) (lf 1130507971080994852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101321437) (lf 774704907143184412)) (node (node (lf 1302663) (lf 9150611981338590085174) (lf 1302663) (lf 1302663)) (node (lf 125907840311429) (lf 6124994647185017716744) (lf 125907840311429) (lf 125907840311429)) (lf 974899) (lf 123154631229498)) (node (node (lf 10537361557) (lf 8265105227498765598796) (lf 10537361557) (lf 10537361557)) (node (lf 123159128408264) (lf 7969759133148945661972) (lf 123159128408264) (lf 123159128408264)) (lf 3227913) (lf 1117019160754192486)) (node (node (lf 8486322024707295297670) (lf 1130485978969063432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103972048137830297584173128) (lf 765703199339659302) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3359063) (lf 9150611967044938924060))) (node (node (node (lf 13221601413) (lf 9150539918246993887276) (lf 13221601413) (lf 13221601413)) (node (lf 33539064422427) (lf 1130507971483648042) (lf 33539064422427) (lf 33539064422427)) (lf 15504007363) (lf 109960223064104)) (node (node (lf 12013707411) (lf 116554273030202) (lf 12013707411) (lf 12013707411)) (node (lf 1646789) (lf 7969741112153366380552) (lf 1646789) (lf 1646789)) (lf 958565) (lf 112159514902604)) (node (node (lf 1302679) (lf 8265105231896812109908) (lf 1302679) (lf 1302679)) (node (lf 102762974726248130400632852) (lf 7010456384819777716246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3244315) (lf 7822194192156302082076)) (node (node (lf 26941055131685) (lf 1130494775330652172) (lf 26941055131685) (lf 26941055131685)) (node (lf 52233044189211) (lf 972870983906361386) (lf 52233044189211) (lf 52233044189211)) (lf 3490145) (lf 1026920777309929512))) (node (node (node (lf 9195012228) (lf 1116987273641803820) (lf 9195012228) (lf 9195012228)) (node (lf 12819292335) (lf 138003608961118) (lf 12819292335) (lf 12819292335)) (lf 135255434215590) (lf 954857688331354156)) (node (node (lf 5838921751) (lf 1035953265466703930) (lf 5838921751) (lf 5838921751)) (node (lf 112163810721930) (lf 999873890375745544) (lf 112163810721930) (lf 112163810721930)) (lf 16577781943) (lf 117656804606038)) (node (node (lf 6644129827) (lf 117654858448982) (lf 6644129827) (lf 6644129827)) (node (lf 47834326425623) (lf 999900282413105174) (lf 47834326425623) (lf 47834326425623)) (lf 3178801) (lf 954848888547131420)) (node (node (lf 7449485359) (lf 1130507970007253012) (lf 7449485359) (lf 7449485359)) (node (lf 6241820749) (lf 999903583229689918) (lf 6241820749) (lf 6241820749)) (lf 3285391) (lf 112156226453544)))) (node (node (node (node (lf 1106053) (lf 136347495776296) (lf 1106053) (lf 1106053)) (node (lf 12416606373) (lf 138001058578458) (lf 12416606373) (lf 12416606373)) (lf 123160269340878) (lf 3441021)) (node (node (lf 774704907278172292) (lf 9150539923744552026166) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 55531042054213) (lf 828739306377019400) (lf 55531042054213) (lf 55531042054213)) (lf 7315742797) (lf 1026920779927552054)) (node (node (lf 85232590957989897410068490) (lf 1117002666804461640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 7449731143) (lf 828744804740546580) (lf 7449731143) (lf 7449731143)) (lf 210014640521278) (lf 1035951068658057312)) (node (node (lf 15369281669) (lf 1026943867457142880) (lf 15369281669) (lf 15369281669)) (node (lf 5973401673) (lf 7969741127546529169444) (lf 5973401673) (lf 5973401673)) (lf 3195211) (lf 8486466129995403804700))) (node (node (node (lf 872488965) (lf 8265042159511796252716) (lf 872488965) (lf 872488965)) (node (lf 101717107859607) (lf 1130496976098770982) (lf 101717107859607) (lf 101717107859607)) (lf 1843423) (lf 918820095219302428)) (node (node (lf 1695903) (lf 963880277192015930) (lf 1695903) (lf 1695903)) (node (lf 8412634141899923931268) (lf 7969669054559328321544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056439) (lf 126453166161978)) (node (node (lf 14832345237) (lf 1035940071327088716) (lf 14832345237) (lf 14832345237)) (node (lf 5704933395) (lf 972878684514615316) (lf 5704933395) (lf 5704933395)) (lf 3162383) (lf 85765799608348)) (node (node (lf 26940786647049) (lf 1130496974085505032) (lf 26940786647049) (lf 26940786647049)) (node (lf 123709622509769) (lf 91264163119142) (lf 123709622509769) (lf 123709622509769)) (lf 3359067) (lf 819749693805658152))) (node (node (node (lf 7231862348606289805445) (lf 1008900880974168108) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11584834534455804051482) (lf 1130525563669954602) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 59930162520133) (lf 9328869416)) (node (node (lf 1220629) (lf 117653784674362) (lf 1220629) (lf 1220629)) (node (lf 14564270217) (lf 74771488702472) (lf 14564270217) (lf 14564270217)) (lf 8121147495) (lf 112159515033676)) (node (node (lf 12819095707) (lf 1026937269984641108) (lf 12819095707) (lf 12819095707)) (node (lf 121510330785941) (lf 738672805482364950) (lf 121510330785941) (lf 121510330785941)) (lf 3440925) (lf 8486276978811053899804)) (node (node (lf 59926403964941) (lf 138001058463756) (lf 59926403964941) (lf 59926403964941)) (node (lf 12765570287955625000986) (lf 7453340383171314171946) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3391845) (lf 116553870164008))) (node (node (node (lf 1138699) (lf 1008906378532044854) (lf 1138699) (lf 1138699)) (node (lf 1556664) (lf 1130514569895690302) (lf 1556664) (lf 1556664)) (lf 1892553) (lf 1008900883859898412)) (node (node (lf 819742003734659206) (lf 136347495776314) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12249124504285601153036) (lf 5682263784414951669772) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 206716307161204) (lf 1035945568885194763)) (node (node (lf 15235063971) (lf 1008923971389489238) (lf 15235063971) (lf 15235063971)) (node (lf 122610110881943) (lf 972859990266806294) (lf 122610110881943) (lf 122610110881943)) (lf 3522871) (lf 85769020981276)) (node (node (lf 4228243495) (lf 137998642298900) (lf 4228243495) (lf 4228243495)) (node (lf 15101305037) (lf 12348932166) (lf 15101305037) (lf 15101305037)) (lf 3359091) (lf 1117004865827602472)))) (node (node (node (node (lf 1597573) (lf 8264961094718503436332) (lf 1597573) (lf 1597573)) (node (lf 12349489300) (lf 1130514567479771162) (lf 12349489300) (lf 12349489300)) (lf 1008928926440472734) (lf 3359103)) (node (node (lf 7527046286980775231620) (lf 1008906378532306998) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 117111478853827) (lf 828743704423596040) (lf 117111478853827) (lf 117111478853827)) (lf 7315497005) (lf 100064887128118)) (node (node (lf 86871821664394) (lf 9150593976835685220424) (lf 86871821664394) (lf 86871821664394)) (node (lf 14966972619) (lf 7231817312605183361044) (lf 14966972619) (lf 14966972619)) (lf 3252619) (lf 1117015861950873696)) (node (node (lf 56628540153895) (lf 1117015860944126048) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510288981) (lf 7969759141945038684196) (lf 6510288981) (lf 6510288981)) (lf 3440973) (lf 85769021243420))) (node (node (node (lf 1409392645) (lf 8265060173910305767468) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651925142) (lf 1130511269750145062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1843417) (lf 1026906486276390940)) (node (node (lf 3288473613) (lf 109958276907066) (lf 3288473613) (lf 3288473613)) (node (lf 98531217785703672605851654) (lf 6272631650169745866760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056419) (lf 136348770959418)) (node (node (lf 1302559) (lf 8486511192379956658252) (lf 1302559) (lf 1302559)) (node (lf 14295916739) (lf 882786898207604756) (lf 14295916739) (lf 14295916739)) (lf 3293455) (lf 1008892084880736284)) (node (node (lf 90068884478223274941366282) (lf 1130511267736879112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 136904298930389) (lf 882806693175001126) (lf 136904298930389) (lf 136904298930389)) (lf 3490139) (lf 963864884028997672))) (node (node (node (lf 319495) (lf 1116987273641672748) (lf 319495) (lf 319495)) (node (lf 4094124077) (lf 138001863180336) (lf 4094124077) (lf 4094124077)) (lf 13134604257418382180388) (lf 9060565032)) (node (node (lf 10537312389) (lf 125351037190202) (lf 10537312389) (lf 10537312389)) (node (lf 58829979639883) (lf 101164197134344) (lf 58829979639883) (lf 58829979639883)) (lf 974935) (lf 116557561413716)) (node (node (lf 1843359) (lf 8486511196778003169364) (lf 1843359) (lf 1843359)) (node (lf 121510330671253) (lf 7969741119849947774998) (lf 121510330671253) (lf 121510330671253)) (lf 3162407) (lf 7379517370382741323804)) (node (node (lf 95119165653132) (lf 1130525561656688652) (lf 95119165653132) (lf 95119165653132)) (node (lf 1810525) (lf 118759604551728) (lf 1810525) (lf 1810525)) (lf 3539301) (lf 125351036928040))) (node (node (node (lf 614411) (lf 7822320307239519846454) (lf 614411) (lf 614411)) (node (lf 5033746499) (lf 1130522266879852612) (lf 5033746499) (lf 5033746499)) (lf 16711983305) (lf 1116987274916986924)) (node (node (lf 1543675913) (lf 7896161336625625464904) (lf 1543675913) (lf 1543675913)) (node (lf 13758980237) (lf 693631311650439180) (lf 13758980237) (lf 13758980237)) (lf 136905708208312) (lf 1117010363385823243)) (node (node (lf 15235113123) (lf 1117010363385987158) (lf 15235113123) (lf 15235113123)) (node (lf 1108004270019068054) (lf 828753601236353050) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3473723) (lf 7896107269240841109532)) (node (node (lf 12819226795) (lf 137998776008726) (lf 12819226795) (lf 12819226795)) (node (lf 14832738461) (lf 8191327254005001420868) (lf 14832738461) (lf 14832738461)) (lf 3375481) (lf 1117009263874179112)))) (node (node (node (node (lf 1204363) (lf 954857684640153644) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 1130494776941264932) (lf 1499191) (lf 1499191)) (lf 1585320401457348696) (lf 3506559)) (node (node (lf 81605370723245044590002182) (lf 8412724203990356328502) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 125908377215173) (lf 7969660047360073564168) (lf 125908377215173) (lf 125908377215173)) (lf 974965) (lf 112159514787898)) (node (node (lf 10478164998020038606868) (lf 8265096220299510841420) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15101173961) (lf 7969741118750436147220) (lf 15101173961) (lf 15101173961)) (lf 3514795) (lf 1117018059967332363)) (node (node (lf 819750800901554310) (lf 138001460928574) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 66526963769417) (lf 972867685371478052) (lf 66526963769417) (lf 66526963769417)) (lf 3424597) (lf 1008892085552283676))) (node (node (node (lf 11074084997) (lf 9150503889449974857772) (lf 11074084997) (lf 11074084997)) (node (lf 1515703) (lf 1130525563401519142) (lf 1515703) (lf 1515703)) (lf 7181492323) (lf 1116978478823964700)) (node (node (lf 1812111379) (lf 1026932871938015290) (lf 1812111379) (lf 1812111379)) (node (lf 48933166964805) (lf 6272640657369000624136) (lf 48933166964805) (lf 48933166964805)) (lf 1859763) (lf 1008916276754251848)) (node (node (lf 4228112407) (lf 9150611993433217990732) (lf 4228112407) (lf 4228112407)) (node (lf 1744981) (lf 8191327227616722354196) (lf 1744981) (lf 1744981)) (lf 3424537) (lf 1116978477548240924)) (node (node (lf 95669055742090) (lf 1130525561388253192) (lf 95669055742090) (lf 95669055742090)) (node (lf 1117015867454570708) (lf 7969876236634862157862) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3318163) (lf 1035922479140667432))) (node (node (node (lf 1368199) (lf 8486529189186280128556) (lf 1368199) (lf 1368199)) (node (lf 4228341815) (lf 138003608223792) (lf 4228341815) (lf 4228341815)) (lf 1892455) (lf 94561892663303)) (node (node (lf 954848892909928580) (lf 1026943867054456890) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99740291233317385855918090) (lf 7969849198544423469064) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16712130791) (lf 116557561544788)) (node (node (lf 2617548835) (lf 1117009263874359380) (lf 2617548835) (lf 2617548835)) (node (lf 990909030104334484) (lf 972859988790083606) (lf 990909030104334484) (lf 990909030104334484)) (lf 3195179) (lf 8486322014807327686684)) (node (node (lf 1433647) (lf 1130494775867523092) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 972885277557686320) (lf 6241869853) (lf 6241869853)) (lf 3391851) (lf 918844280247222312))) (node (node (node (lf 1663115) (lf 8412616117599299239990) (lf 1663115) (lf 1663115)) (node (lf 14161584323) (lf 138003608223814) (lf 14161584323) (lf 14161584323)) (lf 59930565173323) (lf 954863185889493046)) (node (node (lf 153937533648916) (lf 9150539933640156676168) (lf 153937533648916) (lf 153937533648916)) (node (lf 14832738445) (lf 828753600296828940) (lf 14832738445) (lf 14832738445)) (lf 1711431637323710524) (lf 126450683035659)) (node (node (lf 55528357404677) (lf 1117015860944044122) (lf 55528357404677) (lf 55528357404677)) (node (lf 53332287348821) (lf 7453250302382673575962) (lf 53332287348821) (lf 53332287348821)) (lf 3309887) (lf 9150485866255372320796)) (node (node (lf 11215841098488869093392) (lf 1130514567211335702) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510338139) (lf 999917871914795096) (lf 6510338139) (lf 6510338139)) (lf 3473785) (lf 123151745499176))))))
set_option maxRecDepth 524288 in
private def p19317 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44c05d89a302b2228c1ff89bf082a103c4d8830506c602dc61a4cf599e621cc53186930976019c01f821a99e733c4672c07b19c91a4e12f869299e3195c67889a900b600f40334cf1941e28340d78213140933be02e80c319cf051c0774ce1895e119a278c4c5065a0e741ed84f090e721cc35888db097633840a28117022603140ac821711c609141ff83d911de13141d18c4f184533866708a6298d313342774a6394c6339c109826d19d231a44f34ce78976085413684bb042a086c508807b19cd33ae30d85b18c1a16c2634cc6901ee00fc4da4ce799ca09b45084ce5818a049c08a4a638976339c5314c6981ee30c44da465799ca195c508826d141d195e6728ceb100a195c32c8145022e044c00980c502b2202c03383ff07b231a420f80fb01f22692634c3ff0b86171c30685c90b62187c6348c0e99cb33ac07087db097612bc12e825f0f92339411b45fb8bfa17ea675cceb13f133b629b809e99d71f6c672826d19d3284406589fa99cb097c67249f993f2032c507459d8c1a1672673c2171442283a672c23f0f91338e0e18a4699c328742848c291435337e50e8cdd8a12286a66dc4d70802143a0a6c07b038206fc01280ad18e9032e0a680ca825701ec062812b022932de103825f049d32ce4f080f713e9289625b84af14d208c45128467196530b65058485142d2896118826d146606a40d68a25190226ca204cc2d1351041e08384091435273e02a8a4f1496273c0a08cb699b30c3451c4c9982a208b41354a21818a32624e2ca21138a272266bc05b05a201b266ac05703ce144604f852f0a22159c1014cab80fa07dc0df81c51955334e05c80b7134533460d481ad135528860e881c91441149e2fa8526986b015404f8c3501d115c630c8570999f02e405b8a6513453336057826a93a701fc17282f713a527160e389c4999712ec257814904da08e41354cc99476118453e4c1b940e118450a45ef895a13fc60d85ee8c2f143c27f8c1b0c2d331e022808e998b181c2af4cc38a5e18142944cc18a0200ec01e813494cb0c4c532451b86160c3c53e40038aae156c288851b0a4a162c00145178a2e32fe299809e997b027c29785330a22145c29285890007000c0324cb98bea162265ac05700b228e2533c26d14cd32560b1819a94cb01e464a4a5383ee070a2b4c075039202dc65e42318ad23284646826d046229124e7c0bb01823264505423194a629a42b4826d194207e40a4826b046229944e74c81807e30c2532c9f900be320409c8055016e07240f6807514ca02cc182820094cb01fc339848514c9320625d8a0f1936049c10b4a5384da294a2b4c1f900be32040b48cb5029215a2658c5f50a7530d629d85f50a6515a60fc8c81008a01e4658805f14d209ac0598231194e32e40e28cbb197e283c52981e7060a017c03389f900aa15a405c82008ad312e425789b9135e0c4c18a8c3513760dec4df848506d2259a100c09f0a6e080428d8568997f27e409c8a0e8007000c15b4cbd83ce321c02a805913f932ee0398075141532e625d8217190b01e40968c84996f0da40744cb58456067a640c4bb190208ac10a47d9836612643ec4cb38f8212643df4c8183f23202658c171038532be22f82ba995b087c6524cab83c6015c6434ca9990e320c6454ca78252326a652c1ff18860662651c6070a8932860ed81dd00fa07dc64e4c9f83ba32760b581c28b0f18142c34c9b80f6044a64cc14f18e9325e06180ee991b01f46464c9585ee0b92649c51b0ab5324630d85df8c1a177a647c55b013e146c29b4c8d83ee06fa645cc29151129a61368a68819701ec0654c8982c60662065c0cb022d321e0ff809f0ace18142974c858086023a641c30d150132060a4826a98ff31ec5164c7d80be07e463dc169033d31e602f81f902d2068263bc4cd0a1a302c2764c7580f6045a606c4cd181931ce14e856f87e60d62290c5210add31c61d684f68a3f039c0cb8b5689e30d1c2d184f10a3e1802637c3e5083d148e2fb85230c2e31b6266850e98d7082410b424389c6090c27b4c69894a143a633c41f09920cac2e2859f068d319626c850e98c70cd41fa80db06b515ae30c856a98c3107462fc59d0c1a170a62ec4c5184517ce2f984ac8a9f153c2cfc5fd0b3d16be2d786190a95316e031838f155d31662db85c90af1315e30c85ae8a3b14742b682248b37166c2d3c6190b4d315626e838b18a7039c1b64c5189da313e20e8c4d8bf617f42e24c4b8026009c1564c4987da3112623c3ef188b056c0a4826e9887155c3028566988302bc0ad4c3f80b601a261ec0a5015600aa61dc4ff0ba217f4307416d82da05bc2614c3989ea0f12167c05b059e01a2210c3ff084130de0a3815a986b30a46164c338186037a618c05b05a201aa1bcc37909660dca617c4350a0530b64dd83c9137d30ae0a5815b082710a428142e380fe09f4171440f882602bc2074c29829610bc613c3150829309602d82c900d10b8e179831305c5308e26983a309e1308625c8c1f87ee140a60ec3dd05aa123c1e684ff0b5e306e30c8608983313142778453182f17e42e7c60d0b9d305625c8c1387de140a608c3dd05aa0f4a607c3d9079d3036277850d181717dc604c6190c2d301e26284d309e1301619b83390055300e0b881f5034d30061ec83fd06620f32276c4c509d9) (ReplayFast.packedGroup 6 0x33cc09e807300a6027c29786050a52142451b402f805e022251bc07f00e629440df81c3038a00a40b582e7145a0bac17b8033011227624fdc3c919e604f40398a87146e27ec53781f918fe310a4fdc3c913f528de1e48a8714ce29340f68cf3027a01cc0298a3718fe027a51bc3c9150e299c52681ed02ca14cc2fa855913f629bc135821f146e08c451d4a6787922a1c679813d00e6299c63fc0b914b5310e51d8a5b185b06b466a4a6780a601f434a81c3147605740b581f1145206ac6648406946f014c64481ad14b527ee2848a86939306b46218c889343014c18685171341271e05c80b51395268602985890ab20adc1608a3714ae058c0d6819a834f04f403980530a72290c5258a2f149202d4017830d035a0b040d3809e933f0b040e54967835a101a467c07f05d2007403f80b28a7b0ad4293c36301e10b865338a72847b071c51241a78a66149c0324165828a069c05c8a0d034e02d40578149029605944e9899f119e08f45398a851512092429e423d919e267c0d380b5015e05944e98149047a236c4b3850905c1259e0b28a80847b052411e81a7017227b450c48cf847a052c0a489ed0a0d21ae05c8a5e82cb052c0a48147034e02d411e89ed095e12e41bd899f0a0e259c12488db119e2684242886b02c9268654483691405259e25c84af06f629cc4fd8a7513a20da453282e112cd267e0a58149034e02d405c857d10d605941e48a5e90d7163428485ef94ca275a2c6ca6513b105960b28a868afb29cc4e883c9198d14e652789c907922994526450785be291a1e5c539013d06e62be8a6c82cb1424542400b87be092424283c90796002c0dc81bb05ba2684283825b02c915f654085058a1229fa170c48514dd0b7e66c8a5082cf0bac172416582ce059424b85ee84f7044c6168a1c84f327544ec83c904cb121417041a7847a069c132823114a9002e0f582490012002c08782d9037509960d38a610296092e2848a5e8397014c65e41a7828a08f44f68cbb026e014c1188ca904ca052c508899f14ea291c5398147138e27ec04f80c10a62069c3038485079215142af858f021e042c16f82e10496091c1f58505001609ec13c81cb036d099611e89ed046232a42c689c7029608f411889ed195216340a28cbb026e014c04f852f0a6a18142f385670afa14244358a4f0492099410f8c7b19c628aa2c6c145047a27b465d813700a629442c6814b1512320c04f852f0a6a18142f385670afa099463f8ce3835e071c0ff49c78622271a66cc509149d271e187814b14fd072e0e585ee834f04dc4e3809f0a6617d42c481a7043e29b41b48c348a37146c5408307150d331e5328a6e995332bc0f28a46847b051c11e4c8f9976282c0b18406938f0c34536486f90de07c40f98a3490df29040f78a748ad3118467a453d890a236a203cc8f033508f611e8a03047a052c50080ad0a12332c4fd423d897612bc07089c70ad2097411e886f198e32a40a58a5f018208840f780ad0142014c20382490a7a06640ae81c319e114f609b855b0b7e14f40748401080a055c44b4ca9938e15a411080e1097612bc12e823d10de331c02980b91952052c544807303de336452782490f89336609b80af015a02840e181bf005207141748c8706162a12654c05303de088443780b9198e01cc0a28137015a02842038509195216340e281be998f05144358509143921be0a281ad141a06ac0d6822103de052c52f80ad080e092464e4407880e21b22b4c9c719b215a40d68a548ad3051466c8a11138e0384056814b10de338c0a28a1100e604dc05680a100a6055466180b903c629d41888c87038a06fc5238569038e27446638a269887310c10145f181b60d7a256c60d0be212b2671cce3018204dc0298cf70332156c2df853d01d20da45364cf783c6295266cc0e1015a332a437cccb14e521ae0a58a1a880f030403983fb01c204dc25784b9080e0ffc2028c3510de21ac1ba83af00c221a24e3c14b147e336405680e1199628d40a28a0700e604dc0508053138e28bc0df81c5146202e40f28200938f02b40708ccb146a07ac0a58a3f19b205545188145140e01cc09b80a100a602e410081c50392071c4e38cc7143d338e05680a102ba058c6714caf83d6078452a41a7815e02b405380a114de0ba4536802904e20da465781a698f702b40538c7a98ff087c05680a718fd33d616082b699e70c446414cf18a122942661ca55044227da2b0c0c3042d14de29b81b50b7e158264eca23148631a603e8c9c8b1b28741248a508a9304ec03985488aff16042c6454984ca04242bf85bf0a91298e661809e9433290c1248a5493db01f434a49e581ee27924eec3d906620ff41e74873898a31a2089c87300f609840a28113024e1a4a44dc9e301ee27da2b9c60d0ae521ce4398cf113b921ce067869304c11a560b881f503851a4e25d823f042d14662df85188caf13bc131c4ff0bf21834305426184c221cc12f8a6284c3098434b889b19e6298c43986930cae098c4ee814518ea044c012815911460ffc4f189ed035a10544ef80b1033d098e531887304c21a4c32b80f701fa098c4f88a19028e03d41b78cde84c71a5c44d80cb028a31d44fb8113004a06b40ac89f31146067c1ff80b1082a2802130ccf514c621cc13182610d2e226c34a89a90196051463a8ca7134e)) (q (ReplayFast.packedGroup 6 0x10b41bb4525800e09ea288c1c304c909e60658117018a27f407b89e884cb001c0898cb3037612140da424b800e2852101c48513e906ee50181b981ee27ba0dac9ff01ee27aa0d3c00719bd060606589f500f6059408b80c502cf03dc4f0410d856a161c292400b827e050c50080cb1435001e00580070172149c00380b91852092a05fc1c91041001e0038cf319160c3c6148a7e800f002c0d3800714d208c42c284b7095e201424c8467100500ce02981ad0a75002602989c8800f069c005807300a6155401989ed1952027c29886070a8a157c0c0800914da06e4654855500e6092446d86a5021e043400380bf023206d40e281c9038e274c2888278801306042aa807300a6069c01989ed1952027c29886070b1e14bc30285290016002428b826514de01fc532831302ce2742004c1810aaa01cc02981a7006627b4654809f0a6617d42c485310c0e163c2af85450016059412488db0d4a043c0868009000e02fc08c81b5038a07240e3820304f2142424c81bb05760d8c20c427993de27645168049011d080e00582490d4a01cc18a8313037609e4284808f13de01245164181806627b4525803313da291c528855500e6014c0d38ca9013e14c4303858f185214240dd40338066080c51c40338aaa01cc029886f013e14cc2fa85590a62181c2af85450a5e181429281a7006606041248a350a2e06b42308c94830312bc25b8467001601cc46d86a5021e043446c8007017e046424c81b513de310c0e281c90096023c4ec403390de15540d3807300a600cc51a8a470a2e06b403e8461080e05740e081c5190d00ce2aa807300a621bc04f85330bea16240d38203148228bc01981810af900ce058803284071554039805310de027c29786050ace080c0d3455598520b920d3c00b034e149e52c82311462298425b84af08c2119c4c388d9100606ac29381b1090a06cc52d885314ca076a293ca4303ee32720d3ca5914aa04ec039805314c207cc04f85330bea162429886070b1e05942c689ed1486149c2aa82c30376069c52e458d94c2092c18a81808b0b06b42c2457d8a1228fa2b4c053035a321a125ca5504962982293c07300a632bc04f85330bea162429886070a8a06c4005816514321a8c08780bb0012030415a852713ed080e0d682028aaf297c1b489f68aab29542848a608a7702c405281c3037e05740e28ca483730c540dc42b9813e0ae42984511890a29f20ddc00b00e62a2452781bb150a099613b826485cb04ec09e8a728573181c2c7429580fe0b92000c053013e14bc302852500ca00042034181861e059420c8363082a014c0c0827104ee0b8c664829505710b8e03f82e883030c3c0b2841906c6105402982b505760b0c230818085c30b0c1608a76852b0b0c2158a8283ff186c2854181885628f2019c07d0a5e18142aa81bf038607140ae816b143e00cc0d78180839709dc029809f0a6617d42c4816508c20aec1b183150831002e614800a834f0c542158414820f07940f78a308017069c005810705c206ee0e58073027606ea0e5c0b50bdd06ee54481ed14fe0c3c03f8053013e14bc302852914be2994189816713ad041e0d38a89001629fc187807f00e6293c34a8a3f03e211840e581bb14e604ec08341cb834e21aa083c07f0d2a28fc0838a7f039606b452f410794fe0b041718a788017069c43581a715122a14185800b14e606ec5278485020e08c451f4107834e2a24039810314be06b466a81070fb506ee0b2805300fa1a540fb8c8d147e070c13581c503e205740b5821f145606ac0cc85570c0a159c0ff8a5e8017069c544830b00e6014c09d81f3013e14c430385450abe163c14a89ed149e1214124800b0376001c0844295834e28fc544830b00e604ec0298a5f035a07cc28841a793f6069c14a85690a7602d4118857c8a77069c4fd82950ad2145c0f6807f19e604f40398053013e14bc30285290462295429d857c82cf07240b34569827a01cc4cf850919e607ac029809f0a5e18142948a6100fe163429dc1c90626059e0b3802e852b27ec64189fb034e0a54467851700fe02c4174827d04e2077c679813d00e6014c04f85330bea16242b4853b134211842c245698a2e014c5368a350ad229aa467c07f01620ba413e827103be33cc09e807300a6233c04f899f816a14242c648cf8a1214cc2fa858919e6014c5408a7b0582101415a4295852a27ea2c2c26d14650a560b282948a77145c51c8c2d14b10a5618988ce834f0a540d389ed0462291a0d3c2950a2e27ec03f8cf3027a01cc0d3853b0162077c0fb82e914da28d452a827d08c202e40d6899f14d514ee0d389fb00fe070c014853986260ba228bca6914e9069e14a89fb19e604f4039805314a228bc52381f1034e299c28b8538834f294451781f113f601fc05882e904fa069a29cc53b02ca09ac10f89cf13ea3264522429593f601fc679813d00e6014c51b80b103be0b9417482eb0052005c138827d18fe27b45258a49148600d416080b90a72027c040852f03b61814294858501120a544e2844d032131fe4fd8a370162077c63f8c8394ca271a63fc9fb00fe0ba413e8cf3027a01cc029809f0a5e181429285091887014c5208a8114c229ec0d680350582019251bc9fb14ce28dc4f68cf094cf01fc0b280b50a72070c00d8313016528de12e886f13f6) (ReplayFast.packedGroup 6 0x59e00089be82cb00044de414d800226ea08bc0011371044e00089b6821b00044d84107800226ba065c001135902fe00089aa817700044d3409f8002269204ec0011345026e00089a8810f00044da406b80ba325a034c05d19cd019e217840e80cb03f45b6403f977208845b1403788022122018c6050a8500b600685190ab5000e001807b0002051408b80190026019c4dd89b500ee051464d81270232329c06580011362269c66989a3134a079402a813f006e00b4043852b0c0e14c404f8309185226fa016c001038a07240a689ae800b00044d94003800600c450b8a1500b20c1c5068a11141e00044d489ed141607ac65d805f1902019c5028013005a00ec02081c700ca270c50989f1016e0bb409f8004806300c40018a55000226d44f68a4714de017c2808c8100ce289c0ec803d0076330402081c713ce274401f8a6a806300c4001805f09763204033803d0435019602f8147045e03ba018c001138230a4018403f8606046c1768744800f05a40c84003800609ec00080071351000e0018a6f185228d453983c914aa00044da8c81144e06a40038a55144e291c0ec81c70f7100ce02d803f00d5000e6148002800f016c03e8c810176019a001c107027601cc0008007137628ec52d8a8500b6320402b8cf3145206a404e800313a9001e0328069006601f404d80a9006232040ee8007038102760e880b7190d00c6000803080d301a4083813b00e600044e08a8900b63204679809d0006276204eca2d016e074404e406980fa00044d88c8100d202ee00a803b03ba0702034c001186226c2032c06500670224019406580d20194283406980d2290a04eca41145a015c0d48c86813701f464f81be80cb0924083813b00e6076c04d8065039202dc410865f10520f2416b8a3f013e058c29b409b8002102405f89a280d309246148001097226c452f805b07921a9464081d9144620840e689cb0076024c6428069184a0b3c63989e314ae29741a188c6813314d404f4089807630c2032c1db1396275c1e488211902271201ac315016500ce00089c1006314244df4007802a019a002ca630111000e01d80668003000c1188000800700040b2800500fe000c0658117004e0ba40588cca8007001403f80030132026c000800702ca281c5068031141607dc13581c3043e00a401982e88063001c5068a07035a00140008113096e12bc534846718361f643df8a65194100160008165000a01ec08b802514a606e4002c0030132026c000800702ca014c5038a0d035a149403e8c8d03ee070c0e2826b02ba32b2001c001006208c4001807f02ca00d408b802705d202c400240358002001c02984b7095e281c50a8a0d035a078c5348467061e118464786551955000e0008003006a2884000816503f209ac11589e5000205940fc826b0456001c4fc40358002000c0b281f904d608ac0038a0e8007000c018c5130172001c5064003800600040038113093629a2001c003000200140fb803100ea01dc5264031800e044c0008003000a07dc05d8a69030212146168a3a800b032c66580008007000412e8007141a285c50380030616145a001c1ad000e285c03b800119561492000c007000233a4508807b02ca14ba000c00702ca00c4000805f13da14ec001800b062e10bc20a400380fe001c0b280031502285408b802705d20c5c282400380fe05940028003000e05940298a0d13e232ec50e80b9061e027c29985f50b12059c171827104fa284c16082b506c60da420c8a1a800b001c0b280530196283465d8a1d01720c3c04f85330bea16240b382e3004e09c413e8a13058214f2000c031000e0594029800101320274005831708320b8c2ac836304e209f4065836f1426283450a8a0705c200d40d6810d00c90006018807f000e0594000827914290006018807f02ca0004001c117004e14e2000c107000e014c50e8a0d140e306c18780b9035a059c171827d14260b040008003000a066a0b3c317034d00c601889ed0a4a01ec0b28117018a032c0da803113da149403d8165022e03140658007022627b40b34031800e157c018824b00f6059408b80c5019606d44378031049606ec0e583090616322a0e5c14d00f6059408b80c50a26032c44d854500ee159a0ddc527037500c601889ed0a4a06e603d8165022e0314065826482cf072c0b384850371072e1018a028177296c521848514c100c6003886f0396032c018800b062a1562018c86f039601ec0b28117018a009425780cb097214442aa886f039601ec0658165022e03142a2886f0396032c2ab807b02ca045c05d85130a3600c416f814d0acf07142b44557897212bc1bd84b708ce01dc54389ff150a33241b486ee85bf296c66189f70aae01dc61a40318396144c28d805300620b7c0dd8a5b00ea058c66489668a2302c428841cb8a36001c50e8a17140e072c2afcc290015072e03b8007141a02e40e58cdc8ab3001c0b284af0972002c2aac419085a1052289c165194e271a018c277060e01dc083807b02ca045c06280cb00a6027c29885330c0e17d42898559030200c42a2c9f301ee277a018c07b02ca045c06280bb0196014c0b1800d0062278c4ed81ad0442322229dccaf1952290a297c117018a03dc4f3452780f6059408b80c50196001c0898485196506ee03d8165022e031406581ba885b))) (q (q (ReplayFast.packedGroup 6 0xa7c392807300e20df41d6871107621bbc068832b0246153c1a343ad89f61574177863900e601c41d680d102450eb627f85cb06fa1574212434b8aba0bbc31c829f0e4a01cc03884a109f60d2c1be83b7075a1c44377840118de048428885c2869712841ea834b0e3912862ae855b045615e4250455d85de18e41ef86fe8943156c0398075094216da2adc5bd05df0bbc0a1c143053e11e43924477895e140a1eac143053e11dc392434b891a1c8a177c6ff00e601dc1be81590e220f641ff83d105af16c4155c5c3083d050e1ea80cf0d8201cc03b807105561c440a183d706961b741f983f50d9a18e437f83d10b6a16e416b84ff05de13ec09145158972140a155c6c10556050e2e4871d0a06050c36084b90a2a0d6414786dc85570fb41a586dc82870aac0a186dd05461c7414385158e46123421d855b08a214542f041438d821bfc03980770ace050a159c5d106990aae1ea86cd05560acc1f585a285671b3415585c7050e01dc03882f10b2609ec159829b0ab90ace1ea804b0b920aba155c6cd050e01dc03886dd07ce0aac2e382f0855701cc03b859318ae16aa00bc2ab002e0aca2e4c29f08e61c92023c04705f209f415643d58d820f5436e807300ee17242d545d3897e11722e8c2e9045517261ea86dd0dfe159e14f87250b920f6c19685b30b3e0e6c1a2434b87ae1744388856707de0fc42d986cd0dfe18e42cf828b065a03441a545d180e601dc2d586ff0b66167c1c983d7053e1c9419683450b930a3c2e443d5853e1c94039807700e21bfc1ea83d707e60fb4366871107a216d416b82ef09261726239871c87ab1bfc1ad8329066a0f5437785b309ae101428d838f06da12cc14f872509ee0a7c39280e704821a422e0c3ff07b2107a14fc29f0b3317e4439429f853e1c742ef87230a9712342ad45138b3a173c22884a906890f56039807706520cd437f86ef080a0f5214fc54b053e17e42d885990e22159c28986cd0a0601cc03b85c10dfe0a8c2e445138a260f7437f4513853e17e42d885990e22159c289854b00ee01c42e382f1050e140c2e0c07300ee12e41af85c08b93050c36e4599853e17e42d885988b831b742d5c1430dfd166603980770b320f6437f429f853e1b0426685ab0e220e7c276457b89d20dea14fc4cd0af616ac388854b099a13b41ca83890dba1bbc14f85bf866a0d722d5c54b0b5617042e485bf053e0d822e4c4cd0af5171e24787228b830fb42dfc6dd073a13ca2d5c4cd0d8213b42a5837d07320e3436e86ef07da16a619a835a8a97152c37f458d854611722a5c54b07be0f6c2d4454b819e01cc038858d09f6152c09185aa8a97152c2b8858d09f601cc03a86ff00ee315c1e984ab0b6f094c356458d8b6e16342dec63904b21ab22dbc6ff019e1314039807700e207ac1158c5705ce050c09185a88b5718e42c6c6ff019e036c36e839d0b1916a631c80db0db9168e06d86388b331bfc1e8c3ff07a11656174858f8c0213b22c6c07300ee050c19685b30b13167c1a345858bf213b22c1c5fb068e12942764581854617c206cc0d906bd050e1ed81428afb17ec603457b86fa13b22b6c1790ad3036c10d456780e601dc1eb83ed0dfe050c36e456584c613b22afc16b03751576391871d0ab701dc03a85598876122a2abc20704be09520a1c32d07a504fe0238090827704ec09c8556827704ec5a38141170d04ee09f813b02862d222abc13d02762da201ac14b006915562a98be1058a2f722a9c2c105862f7a2a8c03b0121049e09381108897112c26140658aa203dc0324551962603ec59e454d87ea140a2a2c2ff0262024201fc03f17c9150e10482148a83054c077453f802230c229ec3f30a0514ee1d5833518e514e624e82650ab914de281813382660bfc04845358ae207aa299c029055d14c60b681908a5f03bc06682168503116c158427f850209fc261423b84560dbc20e4233846612d411d440780ae101a004c1e3001114ae1fb8c468a4f0fd4624402f80e200ba204c001081111562638454821301cc084419980ae06620dbc075036d042e039810a821f01cc08742b780b20ada16ec07705b90ad602c82b48577016415d419d80ae06720cdc057033503a602a80e885b701dc16d434989920d221a6c4c906990d2e264834a868f13241a344ef898a13ba279c4c509e50d16264834488af131c22b4451898e1142229c4c708a514962fe85f28a3717f42d445198bfa15b228bc5fd0a7d14562fe85d08407183410145138c1a1652288c60d0a9900362fa800c8a0f160c2bd45058b06159227fc5830aa5126e2c1854086df17242e343438b9216da176c5c90b550ba62e485a285cf17242a842e18bda178a16fc5ed0bb50b5e2f68598859f17b42e9427b8c32177213cc6190bb109962c085ea849716042e042498b7e17a2118c5e70b7908be30a84fe8457184c27f42038c1613fa0f5c60909fd072e30884fe8387183c27f400d8a2a00320e0c4e118e1025e03c8096812701e4049419f80be067a0dfc07f05cd068e02f81a28343017c0d041a580be06920dec07d038506ee03e81bc837301f40df41b580fa0702077c05d01dd03d602e80f480db016c036409180f20242047c079011d025603c809481e7017407940f180ba03c2088c07b0221045603d8114801704ec00541a780be300a0c0c0011381) (ReplayFast.packedGroup 6 0x46c06f8b228b07074c38a817f03a601bc16485e300f201ec19186cf010a160c57c45ed81be085a2f1c6350c62178c191862e8bc7081c26283e70c7611fe12f85ec859314fc0ac807f00fa0b241fb86cb0df21c540d982d517950b260ac86db0d16134c03c807b026a033c27886f883a705fc164847f03a6095c262853f0c660f6461185f9040615f6248863a83a7074c1f083d90dad074e20d825703a6197c24886de83a70e540e9836f072a0ed2240c4970c3111fe20d8257098a179c314853f0bc619fc1f0822b06de0ed61f084248593046420d81d683a7095c26286010456301c2f3417f80de17ac32e817f0cce074c31383e904b2081c26982c908fe199c33283b50c1111fe609866e8593131403f807d072a13b42fc82030c0e12b4339847f09022f2a0e9c4d302b2074c337417f8cba01bc2ee817f07ea0fb40eb417f8cd601ec0bf8627020a2d140738669066a075c1d4814317060e9407d866305922ad20ebc0a102b505fe03c807b061501be2f5824503ae01bc0bf86030cba18142be85028c1309641f4866b020a13142ca457d8c4e096426984c507ae15f433383f30cd6199408283b50b2b08bc2838cb68afb189c1ce83d70b2a03442be4607865a19aa302c65d09a6056429f866f0cce074e1f0839503a613b22bec60f0cd50ed6247867284c70ed41ac417f80de180c330406f848a075c2f5806f0cf205fc0ac86a70a7e098c350453f80f201ec241c3f50617036c09a426386160f841ca81d38c020dbc212417f83a61314315825b02fe1a9c1f282630617134c27742d989ca0dda0e9c4910d6105fe315829f0c0a1a84352850307de1a7c042807f00f21ac406882d515e105ee1f683a90b51020e1248cec80df09140eb85dd0afa1b74304806f01061894008826d18621b1c35b408380fa028c010819f014201e404182130a7e09b40ad86b707de160c32a817b010a1ab454681ad15f905ee03f807d0c521834319408382f6028c010819f002201f45c48b91035a020c55b417b814600840cf807d0a7e1b3403e86c0810711d461f406f8c12177412281d70afa028c010819f038a004403e807b032201bc32986370d1e120c61886fb020a181a037c07d00fe071401080110322028c0cf807900de01ec0e986250c86188c32c848302fe05ec327810515ea2d0c5ba8b7f0106039407182d9001a2e040f8830b197d120e03e826d0c29074e24a807d00fe028c010819f04ae004403d817d16e22e545c48b990b06120c22985d70a0a074c0d68c31156d18e6262825f1819182636e85dd048a075c2be81b30b06028403c807b0c721824109863b02b60fb41f786df0d9e03440428aee8dbb17ac28146b7814600840cf807d00f62d0c5ba8b7916fa2acc11086b68d9b2afc0d78ba68d8f041432746c1835606a456446b7835a190a356c07900fa2c0408d8b208cab18bc08286c68c7301e403d81cd038e2bda305c43b08a517ae05180a100fe09ac00145838bd618ea2bec15900fe15f431c83f70c1515f60518021033e095c26284970caa15f41fa865f04da160c1ca869583861a462fd84f28b0701fc03e868b0df2183438a457d8caa125c12b84c500f201ec09a80cf01b6197c2c1868b073a15f40e14583898a0e5411581c305d2160a32fc4c50cfe1b6c1318c228cab01e403d83d707ce0f8c09a80db0db518e612b84c500f201ec33e86cb184617ec30c81c307ae0f8409a80db0d89186624886ce8c2b2e4c5a682211711184616a83cc8c1f0cb41a345fd86560e141a341d78bba1adc2fe81d70c7e0414385459b87d21374073838501a20db42cd83468c0b007c00880de83af1a74051802103ae067c302807900fa183c0ed86768c1f1c2c1fb86d100fe01f4136872b0c1b06cc16a860f179d075e0eb86770c1a0f5c1fa83f707e21b94368870b0e36132419686110c26033c1cb821b068a12fc143829108ba1c82309c32d072e0d1a308c49704ae1742307cb5b04422eaa306c07f0c1709b40018502891710ec0d982d50915182603c807d00f62bcc5b881c916e5181603c807b042604d20ebc07900fa075a2fec07d00f618142fe872b036609b45be4607956606ac5ba46058cee180e03c807d03b514d603e807b04a6282429a457785c215da2fec25f0d3917d60e582cf08a117ce12f86868bdf089429084ee8bdb095c0bb45eb820a1c0a2f4c4d30bd1147628e861c8bd3089427685218a42180a2f3c4910d2d178e33f83950d15138627084f68bbb007c05080ee8bb7149430e45898b12070a2ecc5d10689159626285648ae31fd43f2828d0fc107ae24884990406186c2e44177892206cc0f58571049905d60ba81770985172e185827708c20aea2e4c4d50a19171e60b84ee8b7b01741bc406580ca16f407b80fd16de12145ae45bd8b7a03ec5868485162916f65938485168116de67583ce85b70f2416d41098272030408445ab80fa07dc05945a3888e139c2614593825e140a2b3c25f180e1576605850e8ab73024285454f880213f41bf8c668a2310e422944a186560dfc1a3427984f217321a5c32b06950f5627e837f0802336c1d6c41f06de187a1a5c37f19b60d1c177c59f0c390a7e1f6850282870fb41ac41238ab6048c2ae82e700e20bbc31c80730241048e2ae834b0dba1324091855b0455048e1a586dd028613ec2ae82ef0c72)) (q (ReplayFast.packedGroup 6 0xa3c245870c8693017c08884830e2e1b641cc805b05022b1c02e8aaf03760a1c27985f90bee16746048349065212941b386e906ee13a430a850e891711a4295870e8503044424187170db20e640dd82bd0aa60a0402f848a8aa70b0402f8bbf0c46154a0ddc11109061c5c02f805b03761b641cc85dd15ca2f043118be0837717cc2f581bb057a02ac053860d17f20c9c1f98359066a1042309c2130917122c32841bb8c260bec0dd460d8222120c3064613857a02ac19345f380b617cc59d809f082604442f9805b1536017c58e8623165517ce2f981110c261862311c1ad0ca1186603186508c2b088434446138be60b0c2178437167d17ce02d8aa10be610bc24145f380b62a8408885f3085e18361d287168be7016c54f842b00b62a7c04f86128223016c20d81110906174430685f3153e184e15e80ab064e14f41e245f3883617ca306c41b090602ac053805d06fa0e7c1c386f50c1310541bc45f3857a174405585f3064d181e21d848d08a518161f981388bfb0f141a985028be714f409cc019001e307c06f41118272044415e8483078a17ae1a981bb8ba2140a088c1bb058604442f545f1887211422f5c1bb058604e42f5848300be084c32d848b891606ac0d78bb289172e3c211c1ad173d06ee1d085d10906017c5e081bb17c10926272848a82730af42e88483015604e4193824906fa0e7c1c983870dc21bd41f985a88493017c58e8b2b037706b432d84f30c020dbc20e83d70a0504e615e85d10582006a088c4f30c020dbc211401b81560c9c02f82dd16362cdc59480b9035a006c2f88b328037017c58d846103e20c3c02e8b1101560c9c17580a9014e014400c801b00ee09dc1248485164a06ec0e28c870a0604e41fb8111162d17c617a85028bd70af42e884648503007400782808bcf133428545dd857a17722f1c3f50be1177624183c48ba302ac053805b082a059a2dac3510a05120624a84808b370cac1a2459189c60904132457d86ca2d2a29ccb8b035e2eba29ac1a903562b4a295c05b15da118457244e189c21ba41d086ba89c30e2c1c786be8917017419a83768907091402d848b15b6120c245805d06f22fc45f68b6705860d9423c86ba893b1bb434081970c95120e241848b8156029c20a448380b6059c16684f508cb02ac193852b0a050b7617d850284cb017c02e8209047100ee01d8c3e83cf079c05b8cbe84930b7424e82490b2103a609c80c101d1066e19d82830985020e02c846100ee12140b180830a72066a041c08303fb06dc2b182650939020e0fe808309390b8617085b4876317e42e7845086970cd41a0c4e9098500f601e8c3e86170a3c0ebc43b08a1074e0a485aa839f12a41a0845482370f841a540a589d20dc2051c20d01aa086a050c08d03b501f65f58add05822fba03dc49908c9008e301801f80de007c33086790bba028c0088021033e191401181970d5e11a4355819102fa2d4433c80a3014208841358ba08047198403c807d17522bfc0e48bac803f01bc2ee81cf0046056408d817f014a19a400f84f703a619ca00fc62700fe007c008807b076e037c333832b01a2039c2cd8b0b16260f2433541d38146028426f867104d6126412f8be8814b01bc0ac80a3014201f4052863b036609ac12f8bc8814b01bc0bf80a5014201ec0e9810508322e140eb81b3080a1bca0ebc07d00f62dea0e9c06f04be074c0d9870283a7028c050807d04d62f220e0c3e901a217f208dc02302b2046c03786770c7e0c8c03c807b0da202140eb870a8047046c011806f039e081c0e081d30e1619dc03c807b0616120c31f430b8da201e403d808503af041457c41d38e361cac38583d90cee12440d983f30e16095c03c807b0a6a0414185863e8383046c011871b039e1b9433b872b007f0f84264847e804701bc05283b1007e075c0e081d309c20ecc0118326890305f422b41d380de0ec401f81d7038217ac33486eb0daa095c240839703a5120660f848083a70f84264823a83830294050807900fa0704334841116122f340e48bd8807f02840ad86dd07ee0fd41eb806f03a6073c236803e83d7123c245403f8bba028c050807f04d600fc2be85d10cd617cc36b870104ae13240f545d185aa0ffc365457d8e2a0ffc38143b387661382011c3f700450ec61b181cf00de029405180a1082209ac1d8825f17cd0ec620084050df1074e0518021033d008e166807f00f2008c008847305620c0a0e7c11b00de1a740e781d30d0d0b26260821683a701e403d81d30c52120c0e986290d160f6432e85e704ae01e403d867f09920b2434183b1026a033c2e884a087631a2c34183fd0cfe0cb426483f70cfa307434b42c98cfe1a2c05284e107660b241fb8326859313241ec85e704ae01e403d8135019e174430941d3814204640ad41cf80de1a1c0ac8629020a073c32e417f8762138208dc06f02fe074c164811b0c521a1c08281cf80fa01ec5bd81b30d2d046e2ee85eb00de05fc0e982c9023615f40e7829f0df1073e26280a300f201f4010807b07be0414103825716f62be45a281cf045e141c1278221033e2dda2bec6350c6615f42698257098a0c8c31783dd0cad160e2fc84ee823705fc0e9806f0592178c262858302361b6c23f83eb06461b1223fc20708fd046e0d98491040e095c03c801f002201f41f485351606) (q (ReplayFast.packedGroup 6 0x10141ff89708c9f193c4bf83df0f41193e1ec83e50f3119161ec87348c8710144b5463f982e13b231dc4c50d2918de27284c28c6b18d43c483e30f4118d61f583e5127518c631883e307ca1e0a319c3eb0e6d18c649a83eb0f35171e24685c703ad121e2438c910a1518be24a82028c5b0cac4b4462b87b60f9c496462987b60f844be450b8932135428546278522144a312c17d183117561ed83e707c224aa174c2e90ba9188e21c84cf1831176627382388b4b13242ec449b81ce169424d80fe8c330e0c1ca896a8c2712343094487887e126424346158c2a1254249883c8c2b218424b893c8c27124424788388c1b01140484609982e13ca174c2e9069918164c8837f12e517f6200823a8bf730ec22945f3820a1df21e6c405079917ae18982e281b30fcc15280d88bbb000436145d198b2094a077c0af01dd172e0128027037a02c4171457f815a02bc2bf458f893226022acc48d0ab115fe0de802905c5159e25e84b106e1156e0738c5a8a730ffc20089448a6f0e241cf88f68a570cf42614523880a25b227acc4d09e5128629184ec891717ec439446584061662224c43b0863133460c4421800218b220cc0010d71105e1c9839506fe241a209c49911c1020e0f08082881313642b3400981720022185c48d06150f461ec83d084c70f64210422987da098a0b9c17304510fbe0a380f0829f0f84250402f816a00ba091c073142a01d450589ed140e287425b84af024502a608a8027193602bc171814f00050076054805d003a02ac171805f1996000a099c04302650f2e1e58abb035a2e721e5c1a903562b42091c46108ce048a1d8c169033d0dae143814286d30eac1ac435182fa125428842298452068a1a4c16903450bb6260823885bb0f6c1f483e70f010b161f6835a85870a4414787de83df257414889408333057c0f78198857f112401542bb899a0d22088c539035a04420cdc20903350ab61c2838b072225620b3c49308a101462678439076213ba000c0ab00ba016c15e82bb000202ec156805105860b045b582dd0002017402d80bb185d014602e805b01760af455782bf155a059c0288502855b017402d800101760af4162427387e60d7a000c2ad04e60004176843706a104a6094809086a313d415e83c3019e0af405384f5078a0cd41af830d87ea056a17cc3db065a0d12156c2bd04e60bb417c80a7003a003c20b815b061a16d4156430d882e307a17cc2bd05da014420c416782ce02ac053805d0c1109ce00080f900b6059413942f382ca140a176c00100b60bb417980f701f22b62179c2ed0576017402d8aab05862d92176c05b000a0af424542dd85ba0c9a162c0ab014e10dc05b815a8577016c08b8273857a02ac0538503185e0c9c1fb815a83cf13441b582ed0b1d06ee17f8502822306ac5cd40b7983e0c9a04fc159014e10dc0ad4051803a003c1f68412803712f41af4001857a016c08882c50036000404f8051016e045c0f38a9a816f0af40dd82f880fb0f141e183f3066a0d7a028c0010036044402f805d00b601440078005152e2b5c5608aab15aa0c340a0836904e601f45668461057615fc05b8537151d02de03881e3016e0f2a0ddc3fb0156029c02e805b003a006425c84af01760b8c63a837b06d210243734001858a000421881ba8003000400d82c5057a0bcc17cc0ab064e029c0ad8c3903ce30841fb835e813f0c8c04f42f380020af423241e789ea17f204fc2c5057a02ac21b832680370b1415e800f003a006c02d82ad06aa027c2da413988b6086a00dc351058a04441fd82bd00ba006c1aa84f5078204e425c84af06f504e616281390037006c1f7805b013e140a00dc05b013e14ac15e8287022201740f3836900362a420f3c05b013e044429582bd050e006c02d830d00ba2a4417c82f305fa050454e8a8b00b6017c549805115462a542e58cb903cd0be6038807715160be454e455380ba12f4258837a8a570b142a984310a55154e15e80ab064e0bec295c05b022e140a1a8c05b000a0d44281448b886e11921a8c2bd003a003c162835105f60ab2231c4c1096a0dea162c427057a007400c800f08c60fbc1f883ed055a0b1406f848a89c3134427642c58032003c06f805b09c22a6c1628b3089c30b0c15f8a9888c7109c08883fb0b7a0af4055832705f6118c270848b80b62a7c59c82c11669118e2138501057a02ac3028326884f016c20c80050a05105e055801d082d1066055801d0a06105e171836784da000a0b3c2bd09c1044615e85f302220d9c0b3841705820b0c2318419084e2fda231c1bb02cd101e0b18406882f059c08885f306ce105c21381ba882f000415e8bf9058a2fd420b85028857148c4394419803a003c1ab841387de0ab20b3c1110be60d9c0b384130156029c02e84b9095e0ddc20c4167857a016c5758ae7057e2b8c0b38417803a003c17d835705590d9e088842b0862059e02d81670a0504e61aa8138847b08f4083428187b6183a124c4310a0506ee00085028223044424185f30ba20af42fe4111837604442f980ab014e0a0423182c306ce1c3c124841700be184c5f8436780be0d9c5e284990e25118e14081bb022202ac053805f00b618345758ac706ce1c3c124841686cf120c38b846308c20d26276855b0bed0a0608884830e2e017c02d86d907320a04563834915c2) (ReplayFast.packedGroup 6 0x19b606d8c6a8bb7176c287466b908e0e5c42e466387461a5a085c40b0216328c2dd465391be097c44f4651847e31aa317c25904051896262825907d6119228ec23f0a850c1e62c83ce856b136428e8c6484ef0c1c13b82b486db135c28e8cda833b324c0ce433387c6080a05ec0bd06660db230bc0010d7517ae10382228bbf14ac20083ff0dcd160600084010d7515fe02f805d097e12c411c452b8ca214ac38b800108f21afa29bc48d0b9e177c288857f094d14ae00086bf0642000435f84750e1a1b2424985370a561c3c21c84cf003a003c0288c19052205e436c850303ba0fd4048457f82f206c40ec45378a561c3c00086bf08ea1c3421c84cf0cda1254312452b800211bc35f419989ce09920afc23f046500b60af802d0331147e04686c0894f123434041d7891a075a1cfc0c307dd0e4e263862e871b012c62580de8607083410b426b82f2115a03fc3ff18c901e603c807f060508f626686a483bf0c4c19341d18ca619cc4bf41c9852a000a0e3c3a3123d04e60868139013906363378002830b0a6c19b835e830313942954177826a051463a417382e62f1c58381cd173d05ce0b981c703a22c120b9cafb03922e5a023c10d000608f405f4041808230fa01dc1590076011c1fa850302e607140ee8ca103b606340c2800313da06f42e58c3f0afe0c4c65a81df030231d40868087022e1054187812319a6002c100417387ea140c25c806d013a043409c80030b0219ba09ccc8d144a07240834047807605cc023850303160f146408165021a027435c81c9020e03260b581b4808f05cc01d83f7008e06140ed839f0379011e0b9812f02aa0fdc1eb804704de31ac1cf826a808f116c23483c504da08fc02386b9070e13141ce838d0a6e095c23240478272011c25388a511ca097c5f94047808e0e4c0648a7102ed04e6337813888272b6459780f716c90e7e0588326871b0e7c464423197862ba40d68be282e700ec0ee81730a060f140368165013a02fc35c81d1021905ce01d81dd08d20f5c1fb812f078a01b410d821d098212d425f820b041a08240b9826d08ba01a41bb8659036a0e041e28139071a147c118438d808e1b441c9413989e618041b78425071a104c09c439f872a0e7a209c4c509e61a542fc859d04ae210441b882f0cd6213a09cc8bd11aa104c35888e2819323744c58953007e2272023c04707fe1b0c12f80c8808f237412f889c8077011c0ac803a808f0fd406d8503097212ec09c835e807700ec0238045031604b409883c50126140c0b28c21095e12ec3498381042e0ddc13680690006009c2f540478262011a253c95912760a2c48b41778cc60e4c1ff86c304ae185c25384d502ee2672366c1f703790e4e41f8857108e1b341c940478076140c25b800508ba011c1b3423d991a08f236bc2e30005054611c823502a203c21c9c39310611abe56c8bd7035a2eea352c4d70d5d07e60fc81a0868308241a0462d8d4a18b44a946d590ee21f41ca888283ab125c0ea46678746199a1cfc39f11591b465ed8ba5038e2f42367c20b041a00aa2aec4cd09e609742ae46b98d720e1a366c85d07fe215a18ac315064d191e00086468d8f0e741d188fa8ce710044b445398a721b1a1c3c3870ce62562365c0a30436082c01544138826238a052c0a509d2130411a46c7928e10144a6467d872e19f2362c1310a051b0e46688dd118623941c988b881932274444888f11060e4c45240c7818e032426146ab899a1aaa360c3f70605033606683768d6f20340cb899487370e741c88944870b1adc1cd8385120d1ae61ce83a5105919fe147867e8d6f252c1c788fe8a830ddc2a083708d630b545fe46af89aa25d2356c4050662314a355c4d709b22252352c32d0662252a350c39112d50b861708c108d3f0e244a4469d91160f6c44b40ef8ce203ba223c4e509860afe22382be8d2f0e74420469185320d7a347c04d055e00a40c8468b89560f3a304c43b091a1892250c4cd0941114e30484528d13336c348861c8ab712342ad4615875616a226ec33109b9182e24a848d10cd147e4b888a5101a265430a851e8ab713b460b860a89bb137407383fd0ab518561ce838512e1156e30a83ce84630ef44a388fb0fe6156c4454099813208c420545b789ae0cc420285b70a1d1a1e3f483dd0ffd0eb61d6850e85af0f641c582d718011a0e07b8b5e88ab0a1c22a403787fe00da340c43b091119fe61d81d68cab0f841ec88f88c2b19541b6427f84fe0aba309c6130c29197619883fd0cba277233ec3a1071623da33cc3fb085519de1cd8385120519ce1d088fe815f02bc1934671862e0a52337c31305290e4e145839318c20be22eac33107fa31522a4c28705f107fe10181fe83e707cc2a444178baa105a335c28b05f114de29b8497091e211229bc925092220ca20bc41707c60f6448e4417923e0f744a6438d871a123c2488836871b24e424b885a870f0e5c1cd891686e733bc1b943818702105c29b838687030e343358380871b251c4ac838d11f519ae1c1839912050e0648b838112e10e1e4a5838711fd19a61c589688ccf0e441d2890281df0a54077837a8ccb17ac18146638cc6123c248883e8cc7219c24b8942857710041c482ba8207040c1e94661880231ba32fc3e507c61e1a32ec5b30a36315232cc27d037d195628d85b28ca7))))) (q (q (q (ReplayFast.packedGroup 6 0x1a12176c42707ae0c9429583a3189e14220ccc3d70a560e8c284860106de177c20f411b864a14ac00e805f00ba08fc17682330afe06641a0825d02361bd41d186e08237029c192823f0afe007402e805f05da0d04119825d0ca2033c213852b0dda0c3408d46ed80ba08fc02f823304ba0c94339852a8dc31bb463b84990de1046e370811b0de91c7638e821a8e4b036c2b484c10d711c8e06d856909820d6a183c259060d1bf606786508d470ffc351805f0a421bf427284668d67097c35943cb87962e345d881af15891ac602e805b0d622aba390c15901bd1a0e3418b2c8d63017c02e86b116bd06ae0d58b528e3b13041af471b87f616f238bc08d03b9144e24985128e2b017c02e82ed0af50b2606d82c90d711c4e1dd84828e2306bc563470f84ae09643a941f783ee05d2386c81104b61d52385c3f506c11ba61f480d10dd11c0e4c283ff13211c0626384c912b51bfe602835e8c6727b40ed430187060e543fc413f860204fa0f4c3e30c6506de0b181e9036d195e26286568df7096c40f46f986c6199c1c5891682cf0f9c14882e902cd1b9e3338907074225c236ec6dd127e125c43146dd892a124c41f460b8c16218c248899a849f15cc2d8824f0956303a363c3ff062d10d62068434860f0fa4082832d060e1a5a18bc10507be0c5a04cc07307920c2404c46ad866a050a2e4cc090b91071e1ce81c682eb12d425d84c102e91a7612f8c648c4f124c313469187b61b9a03dc4d500f519a61f986908273328409c4629825a010a0cdc4e90335135e26b86ac861f0e8c3344083861e020a1c2c62907091a4e480840112110bb625982ec8a270f8c14883950a2513d61d184f518dd1a2e28c82228bd7136c2f5467f81ce097c103836c8b1313242c4462787ce189a156c4c9055919f6272833506e11196262846480f710fc03d467788ea00ea314c3a507220e7447b460f8cfa19dc47d838f128d16ee1bb80c30a81089e0cb80e7044d163e1228215096a13da2c1c43902cd15de1ff8c6e8ae3097c41544ad840e12b22a4c245076514261d184f28913123433f431798da186c2b985b10d16093a161c25b04b220aa13ec31704f90ace26482b285170b0c14587ea85b7005401280de851715c4161828b0fc50b0e1618570849b0c2416d4091891215dc126404380860242071c0e30ba6086a261c6cf0dae130a26fc49709262142252c02500260642235c2590ac9104e249848d1261101e2c78982854b1b3c10d41678522059a139c2a504e50e66349851c870312941f4858886af08fc137427d84fa0b8a156c3e905590d161f48778855b03442c4426b855a09ac1ce83a3128d0b5e1ce86dc85970ff416b426b855a25c41568397129507ce4b2840112f503e620980f9161e03f455540f981f603e454b41a1815a06820ebcaeb15da142456f410b83d2101a072c28703ad038e14d82a906ae1b2a05ec0bd09ca137c25980e301b60fd4259835b05961ae2071c3f501b61be205ec0bd01ca038c0f9826b021507ce27284df07020e0c23589548217038c234897881cb038c272846912d5038e2658583017a15241e780bd0a9213940f983450ae6132c30784e5017a097c103811909960e7427985e9094231dc2fb80e501c60c44205856b021616ec1118255198a058c0f481b7073211bc481460f840e131419684ad087625ba2a4c4e5017a0d1427288d1073a13cc05e85490bcf101446a4549865617dc2d384cb18a50f3e12f820701ce0e442f441f3817a13940f98344879b06cc103825f04ae09321a2c947129a0e44135c4cb09e617dc2d386ac83e707cc13583930ae602f41ed88d50d7e06cc314426b870613cc05e825711aa17dc2d384cb0d5907ce27281f304ae23420f9c4e507260f6c4b040bd89ce21cc2fc85cf0d8e227c1a28817092a02f425a84b301b61ae410d828704d502f627386c7113e0d1440b88730bee169c60485f909ca224408c84cb11160cac1c185b10b3a225c34e84050c1e0e4c1e785e718da02f412b81f2868b139c363889f10e617e42d8859d09ca224437d888b07060d1444384e711160f342a48896879b139c272889111160cac1e6851e8df712cc37d82870bc51bee27386c7113e132c2e388a28d8f137c36346f987860d6a1e6c8970d3a0b4c1e646c788d600ea1a2c32b05220f9c1a242b78312037410d41fd861e118415b417582ea06f20f6c1ed03f9101e03a8406885b10b41bd4387870e0e9436346f3842a31ac377c04901bd19ae1ce83a312a9198e331866a886b03b42748374850b10d4193404f897e0844107820b041a0a14027802a85df0bbc17c46eb87fe1af231bc3350c6d1ba61958383068d1b9e19680d1068d01e61f982a300f11b9619883ce8dbf0cd41d4837688ab0ca425484550d71006e1f982a30036163231fc48f07d6080a0ebc63f03ad0bf617e813e8dbb0e8c4ab40cd819a1502289c5130b0914ce00a85328db3010c04b46d184160852290c25f09a617ac29088728bd7065c2f546c983b2011a361c4d107fa3142360c6d704fa000a1ccc30b073218fa35fc25f040e093235cc3f506bd0da619a83688d6306b45ab46a589a6134443c4697840e093a0fac77b07fe1de20a9c153184d05c60b881f5033d1a560038693841208fc02482168d13030c079468187ca08ea339c3890d110d361f480d10699) (ReplayFast.packedGroup 6 0x1fca078c209045a1584078426581ba099208ac4cd07b21062062c0c502290afe11f866c84cb0354015426187d20f6c3c9424f87c60f8449041f5818608e20dbc2690155057e19d815e803b007444188b903ea1dfc0db8917121e092e12c825f00fe0ffc082824f0c3506de48c88b9036e1dfc487825904be0f7c0828cb70af20b9c0bd85b7120d05ee0bd80cf023d06de3bf88ff121e096410384c709b204141968cb70aea06dc29241f5803a246444188b902b2245c48781f511fe246c21d848d01b6081c263825f09b201fc1ff861b0bb6173c2a68455097615b20fac20704be243c26384d907fe0cb42ed81b78876246a05ec14902b5007605e82bf003a07d40db826505da0b4c12583a31211092e12c825f098a041412583d30926123447a82610a790bb61d188b284cb06dc05e82bf003a07d426982ed04be0ca418b867900be099218bc25904be131418b840507a60fec249805f064623ca194c25f12160f7c12c83ad121616dc18b890507f6017a176c37d116a0fb445b850309720dac2e341b7817a0afc00e81f50ec60bb412f8679036d07d627985f90c0215cc1b781f50652097c20482590d2e0fec08283cf1202017c20883e508490ca6279860106de22d4194842111650ca627985f70b4e17e42e788b1116e123421d84d708a222bc143831187521ab20fac76308120fec0fa81b7879e1ddc02fc33502f60ea41b9401d857e02f400e83b50766017c12f81b711f623e4125c2590d8d06de1ca890904b20414194405f876a0ecc1dd839d11f2096426283d309260c8c478401d857e02f42138447003a13cc2fc857304b232dc082860106de0dd4484401d89e617e42b982590d7e32dc08282070bee15ac269825f0446102463b83110bd2050420d83ad04b2134c262801d11f211ac20e805f091a06dc205824b0ac5111e05e82bf084e13cc2fc859d115a1a44458442789a61dd43be8763081207d4191805d0ee50afe05e84c50b321d5c434887f057e18bc2468880882304144844329996e03962458574817b056405e80e506fa0ca41d188b307ea036c2d4849c86530e8c43e40e58822109c227832904be13cc2fb8c0900fe17e426684c501ca2432194c4f3099a17e4262891501cb10ec256832907ea036c072835e88330ffc62840bd82b20e1c0ac8419017a111a227c25f09e617dc604844e817b13cc2fb8c0909060f1412f8c77040e17a4070840907f613cc300836f0bf20ff405e83758caa109205ec4d3098a245421d8499095a244c19480bd06e912761e789028907097c227c91100fe242a223c159084f22cc279860106de10862e088b08833056420c441d84ae0e4a20cc6d5082313cc300836f10fa170443d43fd8d260ffc202890286db039c1b642b581ce101415a43d3820a0f7c2ca43bb873a23f21dac39d0ee90ece1ce88ac80b70fdc02d43ad8be6242a00ec01d0eea0fa41ef88f8868b06cc1a24331898e17d2170c10506620b821a2c2d5066204142e883d285c30b840f54341820a137219cc5cd04f6129a186c33502bd0bb63bf83a30ef50b4e48c83a312210afe3ab83df10f50a961af871d06720cdc0c481830055099648783911201074e16d821a8003000437f419980020a920bfc001057d057e000844681c7000407141358002130a027c001009d046e00086ce8207000436540f98002074a059c0010b5500d6000803481570004059402b800200aa053c0011809027e12b856480bf1344195856509da17e42ce84ad089e166a02ec6270b09016e046851f026a0b4c081401d87b60d1200cc6f90dcd003e06180f0800302ac12280ab001e0064000817f0c2d000600080ab090614ac37580198156164400780ab023600641dd871301560ecc2ef401981560ecc238805f093a2eea007c01d001e029c02e805b003203e406d829f02b50066007836301560edc1dc815e801f027c007852b01561004241400f8156006400783bb09ee12d40ac85ec813f066404f805d00b60064007872101f106661b180ab02bf120c2c0852a8237046c1be80ab09060fec2de815f09ee12d410b852b014e0e5c1c5815b01b61b4a0afc2450155046e055824506fa02ac00c800f09ee12d40ac82170332037a055c0ab0c8e0994055865b059a0b1c08d815f0a56029c1d184ed02b61804164836f076a192208dc52b047e046c27783a30c020dbc32683d90d86107438d864a84cb02ac192864682bf132c132811b89a61902055c0ab0bba02ac000815f0cf60bb420c839d180e17e42ce811b0a561064000815908421a4435e411b81560bb420c839d0002057c33d841b07c20f14603860106de000408d86bb0b7a0fec20f42ed83320004055815f0cf614ac62e860106de0e8c00e854d0d7a15dc2104199803a0a7a0afc0ab0332000435d839100be01740af800104ba128420286bc833302ac0cc805d066a13a41bb857b06fa0fec2ae805d00be057a0ccc05f00ba10640cc815f073a097425083fb047e1c520ccc419073a000435d84e10bf21674374842102b214ac37e814e81570664055411b81ce1ac2055c2ed06c6046c192852b0156029c02f805d00b61a64073870708220ff45588b59035a2d82176c1990e0e046c0cc869909b21bd421383d7064a14ac05580a707fe10542de837d0d660eb20ccc11b084e0c94295819905da0fec1ff85530d46)) (q (ReplayFast.packedGroup 6 0xcc00a837d0462006200ac03300c6015400a80290206091404b83c30646029c02181dc814f0154014803300c60054081809706a609141e183230a0606fc023409d888a117204bc055002a00cc0b280630052040c04b834f0a05025e0b2853d028602f202ac0630082091401980a700aa0df40a1801880ab018c12280330082029c02a81dd012e0f0c1f683230c521c7204bc35d02660d6202ac063048a00cc02080a700aa0f0c2b781650179015603182450066010404a80a3047e0fb438e80dd04ca0c8c04b8055053e02fc089809d036a041c0e6883f051a218a02ac4cd04e203cc3098097053e02a4091809b017e044c04e80bb036a030401c8055020e07340b0857b001a15942a38247023a042204ac45d097e110c04a40ad8b6a00ca053c4c1066e0256132821a8003029c000406387d200cc04a8063042a0fb4174406380c6035400f8033012a03c402680ad06461a3a17fc21705d312ec2814231828612e414f40f1812a00cc1f6830081ab025403180d50646116c34740d58066194406a8209012a0fb4078850308d212bc0fbc11b02a103c604a8063006603c40a184b306160d5a078c033012a0edc031869501e211ea08dcc7904dd025604a8215006612ec08d413f8c9e215c40d882b10ba21341a08752812b025401983c30032059408dc53d017b02bc2cc409580c611cc252846d006609bc24d8c4107de0c9c63c8ccb0a79006604a8018815b061c14d80bc80c702b4031406f874a01ba05ec11b05d102b60c1826f017a1b3419183ba812b199c1d04083977603ec5aa403380da020c01981d30a3a06d42ca858f070a0594056828f012a11a4281823102e6321410d813f0ba502561c28165003a07dc0b981bb012902b60cf80ad0b310a3e147853508462af2147cbb30e222e3a118c2310f8210fc3df42318f861edc3d887af0f6a131422784ad09d907de3de87c10e5a0a3c3da41c1883210843de84890f69020e01981dd00c609141e0838502ca140c2cc8c2f05fd018e0ec826f03ee0852019c03300c5019603281ad0d05019658f80f716ad018e2cd8213047e16542d48455070a05942818599185e0f5c61580ad026e051c0578c7b03be157c17d806303820ff43528c5117f62ffc5ea84851229018e1608063084201941c7406380c608c45698acb15da020c57245b780ca10822cdc5950b5211541c281650b3609ba22ac24508a916a62ca8183031216a41c281650a0616ae6178545093606f60de81da8b53165412284f704de12bc2cdc1490b3330bc0ad4595886e0ef222ac47309ee12d422a42ff85fe02ba0efc2f503bd108621087c885830b045634591889e15922c6cc7d04dd15562aa81ad05832efc1608bc0893702b40ad40f18412139c11a82690412139c078438f95962bb42428ae8827304e4137406f871e1ff2020c23f00dd00f601e803300821c72202c973080a26121d0c3a1071e25c2081c23f00de040a1f4c03d00660872194c03d0066010410d84c106b90c2e28e820904d20ca2174c265042d0a3e1f480d1051e0ba418541c18c1e241c3bf88ff11060704068849a8b0b039c4524581816233322bfc215042e0124619454f8656153c2c4440d881a24bc1ec89368af715ec1f583dd0e9115ee3a283df106915de2bb83eb07ba1da22bbc8bb07be1d92130c261129e0f7c3c544478f3a0f7c4bd42f98e6e0f7c3ff42a9888e1d641ee875a80b70a0417c80cf00b506160c2871d0552040a2b6c97907be1e6a0ccc183033103361e280cc80f7065c03d4563840e089a245c3e50c750c0614f84b9000a0d7c114803c80f312d4066401b8b1a01e4180801a87a714fc245405f87a6017a2b0c3f50e45127e2628700809f1304027402d80ae00b21c0c49f0701157610486f28aa7154c12c86fa8aa71d9c12b874686071a2418180f2856f0adc12d82570edd14ae12c8740856f20a412c875084171304108820a84ff0adc13f452389ca0cd41d585408a3f14fc241c725090615a213ec27d06f509ce1ec83e50f25082e334820b04ca09cc08d44118cbe10441f5893889c31f143e985d50fa1106620c872f04b61ec202dc28700b5137626e876b04b6209226ec25704b21d32256c32b095a17e226bc3a30d41129e1fa84a6862f0c5c3f983e30fc910d61d5867c884f10d41f5842689a31ce41f587ea89970eac2df44c38c5624841ee894e85a71864169444f899e113a0f9c1f307fe148a253c0db0c290dce1968610849f093c1b98934894312843a78259104d128612d82570ed9127645083951119122e06d82c9042e120e15082970235033626080cc83d307a43f483e50e61115610a8217094a1bba0e9c20b03a5104632f879e876b10441f483b488a31cec1f587ec889f13442698892881b0f741f1897a87770eec0ec405f881a017a223c3eb07be221221ac79307ba1e0a213c3df12590d1610383448843202c3ed873d0496201220cc25904ae1cb2000c35d00020f9e1f683c2818f031c06f43ad875a24dc1f3895688231f941f58732876b0f9c398430188860ed2116c3010459102e1ef83eb125d0f4e19a83a908690e26462838911910eee30681da876b111413243b3863202aa1d6c3e107c6248a1bac49306650dce1f3895486d70e7c11943298d2a03c60788238862f0f841f387e885db0c7405542d38d3e2552116c7f10712) (q (ReplayFast.packedGroup 6 0x201c39f83df100e203c39f87fd0f961f741a287ee80fb023c42e401389ae0e8c03e86070b9a09ec0098391109623440f5896080fb0e444b7406b8c2600f403e8027027e0184047806b012602542e68606812b15ac04a889d131223744b4820709b6089a04ac27b0b4e02540f588890baa24a204ac8750baa234a049c8ef12ee22ac3d683411315023e4b888e512fe265c3d082e1127501f6309844f00de1642036c2730ad901ae40387fd0f961cfc1a087dc807b18d401e863080d3208c235874a80cf0c7c0df40658146148a031c7ab07d62502030c93f133623ac3d388a7130a218c1a2897280bf256c1cb899080ab26444c289730cba229a027c4a3005901361c48383072a2342025c4cf09a61272023c50b093214dc30d404189be24b201ec623081900ee04981768073072c15985a5059e073a01ac4d90a1a1a2c30e4033932a10044ba402d898e17ea00bc3bf081e005a014c8e904ae218200bc1d117e100564ae83971329004e1c883a3124d000603680150002004c3288017002a00042c98650802b00040ac80130002005425d8217002f04b409c4015802609bc0008581016d00060098017000212ec10b801504de32841918042802b004c0148001802e004c00080150a3a00b427482091826062c019855d0afe0cf4216403384fe0c42016c017002609bc000801509d208241cc86510a3a00b411c8169006607e42208637018d00ce00a851d000213a40098209002e00b434a8238805b000428e84e904120e642bf833506220d2c0b684590321005600b80130002055c00a8503086610a41bc40298976085c6428138804f1c3c1618770804b01bc2b240178026311200accef0a5d004e00a8159002e004c00a8245000200941e280db09721ae414c80d9096e12bc020826d063204d2012cc63070e059200bc013047e000425c84af004e0d9a009c015183e005400982450075004e00a8013002e140a009c01500260914000802502b20f12012c3350bc5004e00a81590082091411f8001062a159c1bc8069004a004c106801b08f5009e0778027037d006612d808503a9005600c80150426091411f8001005a063c0c5845b005212e425785010066009c0478664806701a42a0842d00f900b6122823f000211ec2728029097209b4001831305c6009c0348c2906f500a6122826d0032304c24d823f002a140c023853d070e0f14109804105ea00d461b8029030606242d540298192075c03285b6803300640ab826d031a166200ec16303d9006e0c0815f00550056000801500520074609801b097212bc25b84bb03a6117410d82a701be030c13e80030d9a1b2200ec029002a0074000802d043612ec124402d87520e3422e84b7049100760148015008208fc000801d08ba00b41c68032805b017c01e829f00d612bc36f4029805210dc00a4029847e00040198245047e000423d84e5005212e42dd4029985e00561228019002a006c1e2838702ca140c122801b078a08fc000801d05f6117200ec4bd097e12c42dd821a802b08fc0008015043612d412280190082082c0664015802a012c00e80df004e0ac200ec015003209b462086c10a79005611f849b048a00a41e2838703a6005414781650032140c00e8165093e0f5c0dd81dd037205cc0e0402984220064020823f0002028c06e826d0936310467780290a7a339404d81130dae02fc08680bb010e032c09180c104e200e40d48221005900f60718184806701e410d4029833e069401486d7061900666208326800301b4019803d08e600640008033007a013c00b824501b60bfa019c01900020134019401787ea0fdc00b404d848a13dc23984af096a307c10b80db002d00ce00c800100aa00ec01980db0ac201341ad4055803200041fa83f70076005a00cc019000200f412282c9009f05641de403d800205641e14019807a006400082c902b2183c179403d807a0064000824504261c2c019403d80320004392858f00670e14179401980020fd41f883bd00320004239803a803300f4019801918d6085c2c684b5097e13dc233847a807b091411f801d047e00041fb83f1048a11ec019803d030606241938545016206f201ec3f707e202bc07a845f07ea183c25280c918ea09b41428067027602c418283b10582075c2aa80610516042c5e94033800200cc097821c8067000400c821b07e2077c0208131009d006609780018066018c122800106520f9c01e40158936067a000c0630082091401980150426000402a837d00320fb41628361009b12e419b804d0a7a0aba000c18708b6063c000405580c60054122803300aa025404b850302ca0f0c19186590006183465040978066018c1228041002a0154026847b094a1a3c003817f19c214f204ac04d0a020fcc34785330b5501560198063002a084c122847b00aa14541af406f856e156c26e405580c600541098033048a0fb41e1823f06ba12cc25e8467008f140463d8598802b018c1228033002a011c02a801907da01bc14d82a30a0606fc1b3405580aa011a037c063048a08fc00e4047802a018c0208245047e00cc00e809d012900560198063048a08fc00a8097003201bc1f6804703b2140c086817119a2032a023c01907da140c02383230cb1025e00a8055806601541aa821b097602b202ac1650a0600cc0b2853d07da02f200ac063048a) (ReplayFast.packedGroup 6 0x22a4103807f0aea187426c825f0a1e1434242825507922622019c03f12ba26644ce848d006601fc2cb85e10ab206c40ed808108f60c84192894103de02ec178407f8876131c00a88a9040e13640718524807f267400a88a9040e00cc4c48079128219bc16a803f132a000412f824b06da1eac2538974807f0a7c001814d194205642a8403391da037c4ca80330f560054454824b131100ce0ac899510ca00544548001133a23b401f825f079a257428384a70c4200cc05f406385de01fa00ac06302b2041c4ae89950dfa262400a80d6820f0afc031c10700c6042604e83ba80c71944067823f020e018c4a088ed0f56096443286d9010a27340428497045e13fc0924107847e09bc13382690e4e0eca04ec9ed0412194411f851d02d6027436684e906d5038e1968988801f09042718001020e11c4071800e820f152400040d581aa0a3a081c39701ad017624c848d00b903d612f85ea8123097c04840f38ae2206a077c17d0f95035607780f301ea06a406a8365154d03d655c8365154903ce08881af035a15f2078c479000103be0778365169e06ac55440ef81aa2e6a071c3b90485035e2e08c5f0501028e27380a281a711bc08d40c18182000410484e9046a099c17640c7898e0dd2007c209018e31ac00781830a8503360a78c5f00c100e62638038818f082406680c7043212940fb40cd8412150c63580d701a6001c0a840c785b6003e00781f903ea0542007c237046a068400740c184d203b411940bf847a143a05dc99507c62502051c5d90186054204ec6cd13da08d2021c05102b20144021837d013a0fd406d851506b50276021800100f2004c0bc81c70926188c23782d6808701e40098179099a156c02184930826045449c404380f200040098179099a156c43985f90b9e1444021409987460e74464409789320332034c49500d1024e14e8c15045101f618f800080a3014403cc3210001019617c83e50c890146009817900f213ec31184fd0002014426388730bf211bc0324079802605e406f807d00f2007a03ec00108de037c028809700fa0e8c0498872812f1fa41d181150fcd024e300836f09f2109203ec887126e148445e4079802605e4224841080df09bc301814909360bb2028c0df00a1010e23789870086264a028c00108de124c009817910e6188c2fb8c0900a21894470804311b101463ce875f0f2a01443b640658f0a18bc460405d8a2217242e6404f841201e2025c13d0131010e1d1811480270004009832503ba010c02586290435010e0ee81d90086086c24d81748097077425d86c4807b11bc3d1401f809e195a009c51d000211bc01e84eb0002007c2418012807b019426680af007a024c1d180af00960c5c43985f900ba107405f405d8f6601743da404b815e0c5c03787bd04ae02fa01ec8730bf2173c03280af09d600f433580c105ad00f603288730bf2012c01e85cf00fa210c46583ad083901f61a888150a42207a01ec8730bf2189c2e7803d075a20ec20e88c0807b0d4401e881c80970194057824f099a01f402588730bfe0b7c063809704ae21c403d8028812f2064290882480fb21cc2fb856b015e010408a865300fa028c2f5898c80cb0564275801280ab019402a406b8222035455c405184be01fa009c013015e0142032c493092a1eca028c4cd00a2000443985f70ad6025c04e80bb00ca01ac12f820709ca10ac05e822307f603840c9837b097a119a032c8730bf2173c032855301c620741ce862681c7096c24082910ec9019627d88730bf2173c000833500ca12841a885f10e860a1c11488231042029e1ff84f4813b025c26686130cae15dc15484cd0cae0f5c43985f90ae6173c12f8cb708560f1c16e857b0c121204143836912a1025e26684dd084e184c32b4051883201bc00084f907ae0ed42688369050e0194028845080fb22fc24b882480df133443986570bf201541c984930f6501ae05d8521094101861c5866080ab1ef424b87ea807b14844094013802600962378000802702bc06f8025014e004c02a807d07160c3c01bc79111a6092c44a40258c2600f403084cd012e13b42fb86010ad60dbc04e806b00de00dc01240df864a0002022c4a5007705dc022803a807b07a4318803d02fa15ea06ec08903b5029e05387fd0716203206cc73f0fde02143e140d582222b0c0d48ace819b0ce430340c982da112a015c53f01b60a941508297033200aa063c85f04ae239a060c3510cc5028e051889e81271fcc1ce80928147222c02e8886813f12940514097814e13b42fc85f70b62169c06380970f821eec3d987b905aa030204bc09f012e1a1a063c4e10fa902fe3e287d709a602fa060c7b718021ee205fc7cf0faa144c3e6404b8c76012c32b40bd89a6081c2f740bb8e1a095c29540b7832e2362058c0b10f320f743c440b187d60f7c499406982fa00b2012c02502fa01a2057c475000102b60d183490da1023e1d1808e815318144ad408f87221e32037c8591096205c2b1882280d713b42fc85cf02fa0d4403786070f52122c4c9405580aa261447581050f4d018609f8061011e05f403540138026135c0be83a30722212a053c3a307221fe2034c41f00d1027626e86310c75025e1ec83e30fcd0186013842700c1023e013808f0f850256116880d0ffa0dfc3fb409390121fa402e87f2811f)))) (q (q (ReplayFast.packedGroup 6 0x262c00e885700ce01a200ec3f70a0602340ee8ca11902021a007c44d001a0fdc2818477001e215c0468ca106420c6431980030dae01c423d400f801a0fdc4c5850311ba06cc04e823f148900360788001015e007400789850f32131c06f897f0c9e00344998493018e072c2e182cf005e01444a982910be20192017c01d01be193c0578985100e0004007802e801b007406f864f015e26144038001001e0034017c04d10ad003600e80af130a01040e282eb003a037c327897f015e26142638705100e1e64000800f0406170c0288953098e08bc27f81c30b3e146428b839700b6034408f8681069a0ab408080ff070204940a08293051212ac197802f0a5a14a4658800d006203a40ca810f04be088a028c05300c225a2020c48d131500760008321003a004c0bc8041015e109c311800108de0142020c01d001e119200ec001003a11d4020405188161e5200ec0cd003a02bc00780511132235c000807301ca1afc0368465084e024c13040738c722262036c47d1305007605781c5099a003c03780511132235c3c9880100da25e4103825f0a420004339896300a6253c1ca846b180e102463b85f90bee100c2b9856b0d7e088c23e801c80df000411f806e801f02bc08482590fa603b446e800f00e611b405b886c81db042412c80af11ae014428e80ed11b50426057879302121e6402888730a3a17e40bc85cf0c0e1e5a084c735015e003c039846d0eb6065c3ca40ed90e617e42e781790c0e02bc46b40dd80f2042c00080dd10a203b4040889881db18e4237840681bb24b424784cd09de17e42b98257079a119444c82bf0985033611f80010212027406e8005182601ba020c04109be125441a40a985a602a201cc291007101261cb804880b70344066404987fe016a006c04900190266024820081230124643408f8f4e264412588ea80ef03e419083ba80eb181c4c3885506a22012039c24508da020a038c28308cd01a6012801480b7016c155406588de0052026c46f00d20052024c04d10e60122026c0af0bf215cc024806500861a3402686a880cb01cc0388075047e194404e8b0302562dea026c07300ea155a024c0f1009a1ca42a585e50a0e1ad4024863d00e601d412c825104a6097410383570d350136057871e8093056402480f10e120f64039807700e200041e885b909fe013437b80650dc6014c25386750c7a096c0904065809203c4384807300ee0f441a1861f0b66167c1ff83d9065a0e5c1a380cf0ca21a6c34e86b4809b0124078870900ee0b2a024c0f10e31007e0268043057e019402188730bf2173c026801f092a071422684c5002605e43118457050e0004328823f04121a5404780490145023e250878506661e72032c043043e1334026801f092a071422680650a3a0004328823f073208240bc869503220af429d86231832028c025815d011e1e3c3ce84a9087a0aec200809103cd019602182bf009b010c0e2844d0a3a194411f81790d2a033c104806500fe1254266887308ca306431185f904ae12a42ce804d068e028c465406580fe12540e2844d008613a428e8651073205e434a80cf032205bc032862304ae026427984530bf212a42ce834708ce232a032c4cd00fe125432b401f892a007c0be825b08ca0464032401f8232014412d8495038a113400f80ed07ca08240008651047e1a54218807f07ae014431184a309de17e42e78457050e0da4051844681db147402840eb823e16bc37240ab82aa02aa073c267036d03264c784f50f49014e16383690996014c109852680a70da4265813303b901261d584e9066a0c441b484cb0a0201240b6805301920dc40a980e680a70eac19a82d9086a168c07580ed00a5044e4a9839712fd0446021866a821710ec2468043086205e428e406b851e01ac06a83a70b5a161c13b83ca812307c404841079032010c40d40fd841208fc000851d09ce1294069815081ef0f741b940ef81a2040a015c3f50055039e19d837680bf19ac02f406784ae019a071c6b71149035e1a481a703b1016e2ce85b100b5030e1a8827900f502b607888e5015e237c021851d10e617dc6048651047e133400086a701a60304468836b04ba179c28740a5815a029205fc56b0b9902ee46980e710e902e62c28970816702cc40d40b588e619da059c0ef114d006e272837b08c612e425e801a814b065c025405b865a016a048c1fd08c206742c54083815a012a03ec00108f202bc4aa895900fa010a040c23f0ca204b401f407d92b21b6c000823f0a3a034c13780c104ba14e42154067887e12640334069887201a2033c4910366081c0484053987a1052025c00119ae2b0405c8083177603f458c80c3028e049c5d68cd7158202e4041814701020c6c05280b3175207842178bbd08362eec07e8b19073e0d8c677807d15fe02d40298a3316ee012c5dc819b00cd0296040842f19ae2b0405c8083177603f458c839f014a33ba040ccd7158202e45dd80fd1632020c0a3815b025e020205cc2cd000101f603e8131010328cc281407d81122b04040815b086e2eec07e8b1900fa18a2040c0891582014c17e8bb7026e05140a58149028e2ddc5de8bb516aa01cc07b8b190c522eb417582f7017207945dc827506120ae4126407f80f2105a01fcca104dd00ce0e48502802b23b40578033007e25744ce8999002a) (ReplayFast.packedGroup 6 0x10c02280c3007500f61f084c908fe003e12b800f00d900761cb832b0802315428d85c50039006600980190cfe00f2035c103001900d60cb803480d302bc00b848d000d00b601c802c80a7000423a846f01e2014c1d58c63004e03c41d58c630072005c00a8439098e0c84029807b00d608bc11584ff06de0cc407883ab18c6014c1908287062216fc00680cf00d205f4131805080d300e4034806280d703c41d58c630072005c00a84390642014c03d802c80d3021c092403180621942023c3e10a9d00e603c8084806711bc00a40038002000c003400580ae00e40048493001d000e190800308de0054192831d00d2001406b82cd05a20af4006804704da19bc00683bb006630dc614849b07f20de419f8c6900d6035401b4003800a11bc00a831d00d2035c05780170c06000c13680ab0d8a07ec0ee81b102f2025a002c2d1063a09bc03b800501f21b140ed40698c06039c1ab404780ae02bc00b83ff008d002e0058068802f002c00b4091801602e201bc00b006d01ae005806a811f002c059408d8016038a045c00b0175022600580f2802b002c00a408780160362042c00b01610206005862c804f002c013407b80161b7203ac00b129501ce005889480e3002c469406f801625c2036c00b11110196005883e80c7002c39f405b80161e8202cc00b111d015e005880c80ab002c423405180162172026c00b1149012600588c2808b002c4154043801621d2020c00b119900fe005881a807b002c3b8403b80161f7201cc00b0fdd00a6005884c803f002c3fe401b80161f0a00cc00b0f21004e00587608013002c3fb40078016001c057801700121eb4001854d12be307c4a1829102b2265c0068081115601441cb80628013002c0008009064a265a004c00b11de003408c8007049603344554007815e002c00987ad101e00044778867002e05f4012801506a217342eb856b0a0a03d4455851d0732194411f809d000e3214640804b0642250c0428019160600245474013800211d40058159132e203c000886711de095c00b860b02fa01e44a1800f0086257a007c3e3072e00e2005c0af0002006c009800f00160c84309842708c9006e009800f00161372009c00f0026037c005898f001a0ffc064401381be002c00780130f3621cc2fc84c5015a096431f80791269004e00980a70019004e43985ff05be003c01f800b002600043ae807b0079004e066800f82b2003c01487170025003e014803f0102007c088800d0046002c27985f7181215ac0078653113e02b402680bd0bd60fec32180e1131a060c0c4801a8053000401483210c2500a60208001001600fc01d851f005100ee0208001001600fc01d802980fe19ac23284f3005217fc16f846f001613ac0228257020e148442f404590e201ec473403b894a0fd406d832100750106000804100870fd428f80db06420112020c4eb001600fc335851d073208fc34a81911902008406083bf0d5d00fe057804300161f5c024800b0e7200fc00083210fd60f8c266841b09d60e8c284846b0c0201541b7806f00a6018402040498002002c3eb84a70ff60f3c15f87c68087002c05787f5007e0e54007403f81be000400584751011007e001854c8017010c00580790ca208fc314803e8017002c06f801e8017010c2268001021620a40058845057e0c843a886130c4a20f2005c0430ca2033c266800a805f0fd42b480db0089002e278800c8007002c0ee8089001607644f681dd01161c5c0e2810d000a032c02b81e319a209b4094800301360a543388ccf05ca0c14048400b9902001413680870006045c02c81c5021a0794667802f052a19c4182800b013100be280808d0142172c1098176802f005c006800111d601243d383df04b2041402d83af005e229c26c825f040e1a5c2ba85790a320b9c112817b01c2256c1bc83fb060d00be00084e90412194411f851d073203145c18c81141e2ad401780fb0afe2d1202dc8eb001a01243d38105002e00044c8808f01de229c4ad84e90ca208fc28e8399005e03145074049809205643814049801a000400b84a712b60f6c47581591322016c0248064802f23ac4b9840500da229c328823f00e21e9c0ac82bf0152005a038c0cf001a0f7c12c810501d501b6475820704be25cc15a800c80d3087c052801480cb256c006899b127e03dc1a1861f0d3a0204453405f81de003202dc41b00be256c1f0849f10c623ac305870304ae08ea028c8ab04be23ba026c0ad0d3a227a020c7fd00861fea018c209047e028a017c053066a14c200ec5c10019003e08a800d800211e400e802f001e010c22f88730bf2173c28e817900ea0204006402f801e0074021802f0062147411f80010c06034c0604031801a003c00e8043047e056415f840f077e0e6c5f8802503e500be007801d008611341cc851d032205bc01784e7073214740038466805f003c00e800d10a6056400f401d803a02d4006401d91ae003c00680dd1305003e03488dd100e003c499801d130a124c006802f02f214442e6856b01ea227415f800d100e23740078933003a2614249802f02f214442e6856b01ea227421c89530ca2033c0ac811302cd00be403802f0b9a15ac07a851d113900be00e8985001e24cc00685830002147c4a9401d8cee0032007c00d001e19dc4c2400f91ba003c44e825f001a)) (q (ReplayFast.packedGroup 4 0x14005800f093e004403f80690bfa095c020801d0085004603f800300d20154014808900a20f542fe400f800a09aa005c00504d6001432880cf00fe000c005807d00a2015c03780af0656005c34a800f068d002e002807f000601a4005805500ea02bc24f85fd04ae0102007c5a1059e0d44018801480171944067800500fe000c0348047005201c412b80810b11001600180af000a008400880230322150a002c0af0006001428e869501810016002821500260df40274005800211bc1908003015e005c0bc80050b1a012c034808d0016016401f800f00850016001801b0076095c0024013815e005c0008215043a12ec23780cf010602340098c1f006a01ac0044035802a10e410e80cf001601640b3806c802700d4005805900be004a01ac00900be018a019c00108de002a003c001047e001c00480af002e0164001805508de010400a8351017e03d2003c035000608fc000800701be0144056804d00ce00ca01ec01500a202b4026808d00ae097c1038223017e0d4201ac00700020c8400183e1099201a401a8017001a11a41ff8015090e135424c82d503fe012412b8064806b01ac067800307c2132411f8001089a00f40bc808f0436081423780150932011423f825f006a006a01ec003047e01a40128015008a00f4044805c808b) (q (ReplayFast.packedGroup 3 0x140298001064211d400b80070a3a08fc3368179000603f403d80150872009c0164007800600041928001000a014c012800b001a009c23a832100f61aac00b84c7000e002401e400d800a11d4190851f00560f4c107802e8017001400084750006027a004c039000a014c115836f00c200dc0064007800a014c00c805a800b01a400380df000a002c10e80cf001e002402b8095008e007a007c00504d60004001851d08ea005c0028303077e2d945d180910116023c0be867f0051002e0008475000e037c007800500fe000c034849f0016006c02b801f0bfa095c01d400b800e037c0058005006601cc026800701be) (ReplayFast.packedGroup 0 0x1e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19317 : (runProg 6 (evenMask 217) (s19317,get4 s19317 0) p19317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3902 := (m.poolC true [19] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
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
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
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
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s19317 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5166 u84 84) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6224,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R u63 Z2407 63),Z3863⟩,⟨⟨Z247,(R Z5450 u117 117),Z247,Z247⟩,⟨(R u65 Z1695 65),(R (R Z6652 u99 99) u119 119),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2726,Z4334⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R Z5672 u109 109),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1968,(R Z6971 u88 88),Z1968,Z1968⟩,(R u126 Z3198 126),(R Z4632 u109 109)⟩,⟨⟨(R Z885 u26 26),(R Z5823 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2244,(R Z7342 u119 119),Z2244,Z2244⟩,Z3613,(R Z5004 u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5227 u93 93) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1358,Z6356,Z1358,Z1358⟩,(R (R (R Z2478 u16 16) u40 40) u64 64),Z3886⟩,⟨⟨(R u71 Z324 71),Z5489,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1753,Z6745,Z1753,Z1753⟩,(R u57 Z2937 57),(R Z4384 u93 93)⟩,⟨⟨(R Z676 u16 16),Z5711,(R Z676 u16 16),(R Z676 u16 16)⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z7107 u88 88),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,Z3339,Z4688⟩,⟨⟨(R Z966 u84 84),Z5942,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u12 Z2260 12),(R Z7522 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3712,Z5040⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5270,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1424 90),(R Z6448 u119 119),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u121 Z2535 121),(R Z4130 u84 84)⟩,⟨⟨(R u1 Z398 1),(R Z5537 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1822,(R Z6808 u28 28),Z1822,Z1822⟩,(R u121 Z2963 121),Z4495⟩,⟨⟨(R u7 Z723 7),Z5745,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2145,(R Z7169 u119 119),Z2145,Z2145⟩,Z3439,Z4922⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6028 u119 119),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2292 u76 76),(R Z7614 u99 99),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3757,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5299 u117 117),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u63 Z1568 63),(R (R Z6532 u88 88) u119 119),(R u63 Z1568 63),(R u63 Z1568 63)⟩,Z2632,(R Z4200 u93 93)⟩,⟨⟨Z493,(R Z5567 u93 93),Z493,Z493⟩,⟨Z1897,Z6859,Z1897,Z1897⟩,(R u121 Z3047 121),Z4582⟩,⟨⟨(R u1 Z817 1),(R Z5789 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2188 u122 122),(R Z7245 u88 88),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3524,Z4964⟩,⟨⟨(R u7 Z1132 7),Z6124,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2360 62),(R (R Z7714 u88 88) u99 99),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3805,(R Z5128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5172 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6245,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u63 Z2417 63),Z3873⟩,⟨⟨Z270,Z5462,Z270,Z270⟩,⟨Z1720,(R Z6708 u119 119),Z1720,Z1720⟩,(R Z2741 u61 61),Z4342⟩,⟨⟨Z620,(R Z5680 u109 109),Z620,Z620⟩,⟨(R u7 Z1992 7),(R Z6998 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u63 Z3231 63),(R Z4643 u109 109)⟩,⟨⟨(R u90 Z907 90),(R Z5830 u109 109),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2248,Z7489,Z2248,Z2248⟩,Z3645,Z5010⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5231 u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1369,Z6380,Z1369,Z1369⟩,(R u80 Z2484 80),Z4064⟩,⟨⟨(R u71 Z328 71),Z5501,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1758,(R Z6753 u88 88),Z1758,Z1758⟩,(R u57 Z2945 57),(R Z4399 u93 93)⟩,⟨⟨(R u80 Z680 80),Z5723,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z2083,(R Z7120 u88 88),Z2083,Z2083⟩,Z3372,(R Z4715 u117 117)⟩,⟨⟨Z971,Z5968,Z971,Z971⟩,⟨Z2269,(R Z7568 u28 28),Z2269,Z2269⟩,Z3719,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5277 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1461,Z6464,Z1461,Z1461⟩,(R u121 Z2548 121),(R Z4150 u84 84)⟩,⟨⟨(R u65 Z422 65),(R Z5544 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u104 Z1857 104),(R Z6818 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u62 (R u57 Z2971 57) 62),Z4526⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5755,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z2160,Z7185,Z2160,Z2160⟩,Z3447,(R Z4929 u109 109)⟩,⟨⟨Z1079,Z6056,Z1079,Z1079⟩,⟨Z2310,(R Z7643 u28 28),Z2310,Z2310⟩,Z3763,(R (R Z5098 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5419 u93 93),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u96 Z1585 96),(R (R Z6568 u28 28) u119 119),(R u96 Z1585 96),(R u96 Z1585 96)⟩,(R u120 (R u116 Z2693 116) 120),Z4220⟩,⟨⟨Z519,(R (R Z5573 u93 93) u117 117),Z519,Z519⟩,⟨(R (R Z1923 u109 109) u117 117),Z6870,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u121 Z3060 121),Z4594⟩,⟨⟨(R u65 Z840 65),(R Z5794 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2207,Z7262,Z2207,Z2207⟩,Z3550,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u7 Z1141 7),(R Z6144 u99 99),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2367 62),(R (R Z7740 u28 28) u119 119),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3824,(R Z5141 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5208 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1317 90),Z6260,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R Z2449 u109 109),Z3877⟩,⟨⟨(R Z295 u72 72),Z5474,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1729,Z6731,Z1729,Z1729⟩,(R u62 Z2781 62),Z4351⟩,⟨⟨(R Z646 u93 93),Z5687,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u7 Z1997 7),Z7045,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318,Z4655⟩,⟨⟨(R Z913 u84 84),Z5841,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u12 Z2252 12),(R Z7501 u88 88),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3668,Z5027⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5256,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1384,(R Z6408 u88 88),Z1384,Z1384⟩,(R u104 Z2491 104),Z4084⟩,⟨⟨(R u71 Z332 71),(R (R Z5524 u93 93) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1762,Z6761,Z1762,Z1762⟩,(R u121 Z2955 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u80 Z693 80),(R (R Z5728 u109 109) u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u57 Z2095 57),(R Z7145 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384,(R Z4910 u84 84)⟩,⟨⟨Z1023,(R Z5988 u88 88),Z1023,Z1023⟩,⟨Z2274,(R Z7582 u88 88),Z2274,Z2274⟩,Z3735,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨Z88,(R Z5286 u109 109),Z88,Z88⟩,⟨(R Z1471 u61 61),(R Z6492 u119 119),(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R Z2581 u52 52),(R Z4162 u84 84)⟩,⟨⟨(R u12 Z453 12),(R Z5552 u93 93),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R Z6833 u88 88),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,(R u57 Z3021 57),Z4548⟩,⟨⟨(R u71 Z748 71),(R (R Z5764 u109 109) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2173,(R Z7205 u28 28),Z2173,Z2173⟩,Z3456,(R Z4933 u117 117)⟩,⟨⟨Z1088,Z6068,Z1088,Z1088⟩,⟨(R Z2319 u61 61),Z7656,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3778,(R (R Z5106 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5425 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1659,Z6585,Z1659,Z1659⟩,(R u116 Z2700 116),Z4236⟩,⟨⟨(R Z541 u76 76),Z5653,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1949,Z6895,Z1949,Z1949⟩,(R (R Z3094 u28 28) u64 64),(R Z4606 u117 117)⟩,⟨⟨(R u65 Z849 65),Z5800,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2236 u99 99),Z7308,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3589,(R Z4977 u93 93)⟩,⟨⟨(R u7 Z1148 7),Z6172,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2390 126),(R Z7763 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3835,(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5216,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6280,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R (R Z2453 u109 109) u127 127),Z3881⟩,⟨⟨(R u7 Z304 7),(R Z5482 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1743,Z6740,Z1743,Z1743⟩,(R u63 Z2836 63),Z4362⟩,⟨⟨Z652,Z5696,Z652,Z652⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z7097 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3325,Z4667⟩,⟨⟨Z938,Z5855,Z938,Z938⟩,⟨Z2256,(R Z7511 u119 119),Z2256,Z2256⟩,Z3675,(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5262,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1391,(R Z6424 u99 99),Z1391,Z1391⟩,(R u57 Z2509 57),Z4103⟩,⟨⟨(R u7 Z340 7),(R Z5530 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1790,(R Z6799 u99 99),Z1790,Z1790⟩,(R u121 Z2959 121),Z4474⟩,⟨⟨(R u7 Z716 7),(R Z5734 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 Z2119 121),(R Z7154 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3390,(R Z4915 u84 84)⟩,⟨⟨Z1047,(R Z6004 u99 99),Z1047,Z1047⟩,⟨Z2282,(R Z7591 u28 28),Z2282,Z2282⟩,Z3741,(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5293,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u62 Z1510 62),(R (R Z6508 u88 88) u99 99),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2596,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z484,(R (R Z5561 u93 93) u109 109),Z484,Z484⟩,⟨Z1888,(R Z6844 u28 28),Z1888,Z1888⟩,(R u63 (R u57 Z3031 57) 63),Z4562⟩,⟨⟨(R u96 (R u80 Z800 80) 96),Z5772,(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨(R Z2183 u122 122),Z7224,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3501,Z4955⟩,⟨⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z6100 u119 119),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u62 Z2351 62),(R (R Z7694 u28 28) u88 88),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3784,(R (R Z5110 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5445,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u1 Z1677 1),Z6620,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u120 (R u116 Z2709 116) 120),(R Z4316 u93 93)⟩,⟨⟨(R u12 Z550 12),(R Z5664 u109 109),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1957,(R Z6922 u28 28),Z1957,Z1957⟩,(R u62 Z3191 62),(R Z4624 u109 109)⟩,⟨⟨Z864,(R Z5817 u109 109),Z864,Z864⟩,⟨(R Z2240 u99 99),(R Z7332 u88 88),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3595,(R Z4994 u109 109)⟩,⟨⟨(R u71 Z1172 71),(R Z6196 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2396 u109 109),(R Z7827 u99 99),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3859,(R Z5158 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5167 u84 84) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z6232 u119 119),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,(R u63 Z2409 63),Z3864⟩,⟨⟨Z261,Z5452,Z261,Z261⟩,⟨(R u65 Z1704 65),Z6660,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2731,Z4336⟩,⟨⟨Z599,Z5673,Z599,Z599⟩,⟨(R Z1975 u118 118),(R Z6972 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126) u128 128),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u90 Z895 90),(R (R Z5824 u109 109) u117 117),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2245,(R Z7358 u28 28),Z2245,Z2245⟩,Z3620,Z5006⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5228 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1363 u28 28),(R Z6360 u88 88),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2479 u16 16) u40 40) u64 64),(R Z3902 u84 84)⟩,⟨⟨(R u71 Z325 71),(R Z5490 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1755,(R Z6747 u119 119),Z1755,Z1755⟩,(R u57 Z2939 57),(R (R Z4390 u93 93) u109 109)⟩,⟨⟨Z677,Z5712,Z677,Z677⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z7108 u28 28),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3341,(R Z4695 u117 117)⟩,⟨⟨(R Z967 u84 84),Z5956,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u12 Z2261 12),(R Z7527 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3713,Z5042⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5272,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z1427 96),(R Z6452 u88 88),(R u96 Z1427 96),(R u96 Z1427 96)⟩,(R u121 Z2541 121),(R Z4132 u84 84)⟩,⟨⟨(R u65 Z415 65),(R Z5540 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1827,(R Z6811 u99 99),Z1827,Z1827⟩,(R (R u121 Z2964 121) u122 122),Z4506⟩,⟨⟨(R u7 Z725 7),(R Z5748 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2151,Z7176,Z2151,Z2151⟩,Z3441,(R Z4923 u93 93)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z6040,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2293 u76 76),Z7619,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3759,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5301,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u63 Z1569 63),(R Z6536 u28 28),(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2633,Z4208⟩,⟨⟨(R u12 Z496 12),(R (R Z5568 u93 93) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1919 u109 109),Z6860,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z3048 121),Z4583⟩,⟨⟨(R u1 Z823 1),(R Z5790 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2189,(R Z7251 u28 28),Z2189,Z2189⟩,Z3525,(R Z4967 u93 93)⟩,⟨⟨(R u7 Z1135 7),(R Z6128 u88 88),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2362 62),(R Z7719 u88 88),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3806,(R Z5132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5174 u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6248,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2423,Z3874⟩,⟨⟨Z290,Z5466,Z290,Z290⟩,⟨Z1723,Z6713,Z1723,Z1723⟩,(R Z2744 u61 61),Z4344⟩,⟨⟨Z621,(R Z5681 u109 109),Z621,Z621⟩,⟨(R u7 Z1993 7),Z7037,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4644 u109 109)⟩,⟨⟨(R u90 Z908 90),(R (R Z5833 u109 109) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u12 Z2249 12),(R Z7494 u99 99),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3649,Z5015⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5233 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1372,Z6392,Z1372,Z1372⟩,(R u104 Z2485 104),(R Z4068 u93 93)⟩,⟨⟨(R u71 Z329 71),(R Z5504 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1759,(R Z6754 u28 28),Z1759,Z1759⟩,(R u57 Z2947 57),(R Z4400 u93 93)⟩,⟨⟨Z683,(R Z5725 u109 109),Z683,Z683⟩,⟨(R u57 Z2086 57),(R (R Z7121 u88 88) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373,(R Z4716 u117 117)⟩,⟨⟨Z973,Z5976,Z973,Z973⟩,⟨Z2270,Z7572,Z2270,Z2270⟩,Z3722,Z5049⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5278,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1464,(R Z6468 u99 99),Z1464,Z1464⟩,(R Z2556 u117 117),(R Z4154 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z5546 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u116 Z1858 116),Z6825,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3018,Z4528⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5759,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z2161,Z7202,Z2161,Z2161⟩,Z3451,Z4930⟩,⟨⟨Z1080,(R Z6060 u88 88),Z1080,Z1080⟩,⟨Z2313,(R Z7646 u28 28),Z2313,Z2313⟩,Z3764,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5422 u93 93),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6572,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u116 Z2695 116),(R Z4224 u109 109)⟩,⟨⟨Z535,(R Z5575 u93 93),Z535,Z535⟩,⟨Z1924,Z6878,Z1924,Z1924⟩,Z3071,Z4596⟩,⟨⟨(R u65 Z843 65),Z5796,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2210,Z7268,Z2210,Z2210⟩,Z3572,(R Z4973 u93 93)⟩,⟨⟨(R u7 Z1143 7),Z6148,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2368 62),(R (R Z7747 u28 28) u119 119),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3825,(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1328 90),Z6264,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R Z2450 u109 109) u127 127),Z3878⟩,⟨⟨(R Z296 u72 72),Z5476,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1732,Z6735,Z1732,Z1732⟩,(R u62 Z2789 62),(R Z4354 u117 117)⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5688,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7047,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3319,(R Z4658 u117 117)⟩,⟨⟨Z917,(R Z5843 u117 117),Z917,Z917⟩,⟨Z2253,Z7503,Z2253,Z2253⟩,Z3671,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5258,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1388,(R Z6412 u28 28),Z1388,Z1388⟩,(R u80 Z2493 80),(R Z4092 u109 109)⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5525 u93 93),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1764,Z6767,Z1764,Z1764⟩,(R u121 Z2956 121),(R Z4414 u93 93)⟩,⟨⟨Z696,(R Z5730 u109 109),Z696,Z696⟩,⟨(R u57 Z2099 57),Z7146,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3385,(R Z4911 u84 84)⟩,⟨⟨Z1032,(R Z5992 u28 28),Z1032,Z1032⟩,⟨Z2276,(R Z7584 u88 88),Z2276,Z2276⟩,Z3737,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5287 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1472 u61 61),(R (R Z6496 u28 28) u88 88),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2582 u52 52),(R Z4168 u84 84)⟩,⟨⟨(R u90 Z472 90),(R Z5557 u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1871,(R Z6835 u88 88),Z1871,Z1871⟩,(R u57 Z3022 57),Z4554⟩,⟨⟨(R u71 Z749 71),(R Z5766 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2175,(R Z7216 u88 88),Z2175,Z2175⟩,Z3458,Z4935⟩,⟨⟨Z1098,(R Z6076 u99 99),Z1098,Z1098⟩,⟨(R Z2320 u61 61),Z7663,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3780,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5427 u93 93) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u1 Z1663 1),Z6592,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R u116 Z2703 116) 120),(R Z4240 u117 117)⟩,⟨⟨(R Z543 u76 76),Z5654,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u104 Z1951 104),Z6918,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4608 u117 117)⟩,⟨⟨(R u65 Z851 65),Z5805,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2237 u99 99),(R Z7309 u88 88),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3591,Z4991⟩,⟨⟨(R u7 Z1149 7),Z6184,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2391 126),Z7772,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3837,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5220,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6284,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2454,Z3882⟩,⟨⟨(R u7 Z314 7),(R (R Z5484 u109 109) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1746,(R Z6741 u99 99),Z1746,Z1746⟩,(R u63 Z2839 63),Z4363⟩,⟨⟨Z657,(R Z5703 u117 117),Z657,Z657⟩,⟨(R u104 Z2061 104),Z7099,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3326,Z4668⟩,⟨⟨Z940,(R Z5858 u117 117),Z940,Z940⟩,⟨(R u12 Z2257 12),(R (R Z7515 u88 88) u99 99),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3707,Z5036⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5263,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1392,Z6428,Z1392,Z1392⟩,(R u57 Z2512 57),(R Z4108 u117 117)⟩,⟨⟨Z387,(R (R Z5534 u93 93) u109 109),Z387,Z387⟩,⟨Z1791,Z6800,Z1791,Z1791⟩,(R u121 Z2960 121),Z4478⟩,⟨⟨(R u7 Z719 7),Z5736,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2123 121),(R Z7155 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3425,(R Z4916 u84 84)⟩,⟨⟨Z1049,Z6008,Z1049,Z1049⟩,⟨Z2285,(R Z7593 u28 28),Z2285,Z2285⟩,Z3752,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5294 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u62 Z1520 62),(R Z6512 u88 88),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u116 Z2602 116),(R Z4182 u84 84)⟩,⟨⟨(R u90 Z485 90),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1893,(R Z6845 u28 28),Z1893,Z1893⟩,(R u57 Z3033 57),Z4564⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),Z5777,(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,⟨(R Z2185 u122 122),Z7232,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3505,(R Z4958 u109 109)⟩,⟨⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z6104,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u62 Z2354 62),(R Z7701 u88 88),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3789,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5446 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u1 Z1678 1),(R Z6628 u119 119),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u116 (R Z2716 u84 84) 116),Z4322⟩,⟨⟨(R u12 Z555 12),Z5665,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u104 Z1961 104),Z6955,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u62 Z3192 62),(R Z4628 u109 109)⟩,⟨⟨Z871,(R Z5818 u109 109),Z871,Z871⟩,⟨(R Z2241 u99 99),(R Z7333 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3596,Z4995⟩,⟨⟨(R (R Z1177 u88 88) u119 119),Z6200,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2401,Z7837,Z2401,Z2401⟩,Z3860,(R Z5159 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1235,Z6240,Z1235,Z1235⟩,(R u63 Z2413 63),Z3866⟩,⟨⟨Z267,(R Z5456 u109 109),Z267,Z267⟩,⟨(R Z1706 u99 99),Z6664,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2735,(R Z4338 u109 109)⟩,⟨⟨Z609,Z5674,Z609,Z609⟩,⟨Z1977,Z6978,Z1977,Z1977⟩,(R u63 Z3228 63),(R Z4641 u109 109)⟩,⟨⟨Z897,(R Z5826 u109 109),Z897,Z897⟩,⟨(R u12 Z2246 12),(R Z7359 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3632,Z5007⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5229 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1364 u28 28),(R Z6364 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2480 u16 16) u40 40) u64 64),(R Z4052 u84 84)⟩,⟨⟨(R u71 Z326 71),Z5492,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1756,Z6750,Z1756,Z1756⟩,(R u57 Z2940 57),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R Z678 u16 16),(R Z5713 u117 117),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z7110,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3351,Z4703⟩,⟨⟨(R Z968 u84 84),Z5960,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u12 Z2262 12),Z7535,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3715,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5273 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z6456 u28 28),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,(R u121 Z2542 121),(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z5542 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1833,Z6812,Z1833,Z1833⟩,(R u62 (R u57 Z2966 57) 62),Z4516⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5753 u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z2157,(R Z7178 u28 28),Z2157,Z2157⟩,Z3443,Z4926⟩,⟨⟨Z1076,Z6048,Z1076,Z1076⟩,⟨(R Z2294 u76 76),(R Z7629 u119 119),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3760,(R (R Z5088 u84 84) u93 93)⟩⟩,⟨⟨⟨Z164,Z5305,Z164,Z164⟩,⟨(R Z1574 u32 32),(R Z6548 u28 28),(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R Z2635 u52 52),Z4212⟩,⟨⟨(R u12 Z499 12),(R Z5570 u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6865 u99 99),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u121 Z3058 121),Z4584⟩,⟨⟨(R u1 Z828 1),(R Z5791 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2198,(R Z7253 u28 28),Z2198,Z2198⟩,Z3534,(R Z4968 u93 93)⟩,⟨⟨(R u7 Z1137 7),(R Z6132 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2364 62),(R Z7735 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3809,(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5176 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z6252 u88 88),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2434,Z3875⟩,⟨⟨Z293,Z5468,Z293,Z293⟩,⟨Z1724,Z6719,Z1724,Z1724⟩,(R u62 Z2777 62),Z4347⟩,⟨⟨Z623,(R (R Z5683 u109 109) u117 117),Z623,Z623⟩,⟨(R u7 Z1995 7),Z7041,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4650⟩,⟨⟨Z909,Z5838,Z909,Z909⟩,⟨Z2250,Z7495,Z2250,Z2250⟩,Z3651,Z5022⟩⟩,⟨⟨⟨Z35,Z5248,Z35,Z35⟩,⟨Z1373,(R Z6400 u119 119),Z1373,Z1373⟩,(R u80 Z2487 80),Z4074⟩,⟨⟨(R u71 Z330 71),(R Z5522 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1760,Z6756,Z1760,Z1760⟩,(R (R u57 Z2948 57) u61 61),(R Z4403 u93 93)⟩,⟨⟨(R u80 Z689 80),(R Z5726 u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u57 Z2089 57),(R Z7124 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375,(R Z4904 u84 84)⟩,⟨⟨Z976,Z5980,Z976,Z976⟩,⟨Z2271,(R (R Z7578 u28 28) u88 88),Z2271,Z2271⟩,Z3725,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5283,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1469 u61 61),Z6472,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2560,(R (R Z4158 u84 84) u109 109)⟩,⟨⟨(R u65 Z427 65),(R Z5549 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R (R Z6829 u28 28) u88 88),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,(R u63 (R u57 Z3019 57) 63),Z4535⟩,⟨⟨(R u71 Z742 71),(R Z5761 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2162,Z7203,Z2162,Z2162⟩,Z3452,Z4931⟩,⟨⟨Z1082,(R Z6061 u28 28),Z1082,Z1082⟩,⟨(R Z2316 u61 61),(R Z7649 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3775,(R (R Z5104 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5423 u93 93) u109 109),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z6576 u99 99),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,(R u120 (R u116 Z2697 116) 120),Z4226⟩,⟨⟨Z538,(R Z5579 u93 93),Z538,Z538⟩,⟨Z1931,(R Z6880 u119 119),Z1931,Z1931⟩,(R (R Z3092 u52 52) u64 64),Z4602⟩,⟨⟨(R u65 Z845 65),Z5797,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2212,Z7279,Z2212,Z2212⟩,Z3575,(R Z4974 u93 93)⟩,⟨⟨(R u7 Z1145 7),Z6160,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2386 126),(R (R Z7751 u28 28) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3830,(R Z5143 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5212,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z6268 u99 99),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,(R (R Z2451 u109 109) u127 127),Z3879⟩,⟨⟨(R Z297 u72 72),Z5479,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1735,(R Z6737 u88 88),Z1735,Z1735⟩,(R u62 Z2790 62),(R Z4355 u117 117)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5689 u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7052 u119 119),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3321,(R Z4660 u117 117)⟩,⟨⟨Z919,Z5845,Z919,Z919⟩,⟨Z2254,Z7506,Z2254,Z2254⟩,Z3672,(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5260 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1389,Z6416,Z1389,Z1389⟩,(R u104 (R u80 Z2495 80) 104),Z4096⟩,⟨⟨(R u7 Z335 7),(R Z5526 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1787,(R Z6769 u28 28),Z1787,Z1787⟩,(R u121 Z2957 121),(R Z4415 u93 93)⟩,⟨⟨(R Z703 u94 94),Z5732,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u121 Z2112 121),Z7148,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3386,(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z1044,Z5996,Z1044,Z1044⟩,⟨Z2279,(R Z7588 u28 28),Z2279,Z2279⟩,Z3738,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5288 u109 109) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1473 u61 61),(R Z6500 u88 88),(R Z1473 u61 61),(R Z1473 u61 61)⟩,Z2585,(R Z4171 u84 84)⟩,⟨⟨(R u90 Z476 90),(R (R Z5559 u93 93) u109 109),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1879,(R Z6840 u28 28),Z1879,Z1879⟩,(R u63 (R u57 Z3029 57) 63),Z4556⟩,⟨⟨(R u96 (R u80 Z787 80) 96),Z5768,(R u96 (R u80 Z787 80) 96),(R u96 (R u80 Z787 80) 96)⟩,⟨Z2177,(R Z7217 u28 28),Z2177,Z2177⟩,Z3488,(R Z4952 u93 93)⟩,⟨⟨Z1102,Z6080,Z1102,Z1102⟩,⟨(R Z2321 u61 61),Z7682,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3782,(R (R Z5108 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5429 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z1666 1),(R Z6600 u119 119),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 (R u116 Z2704 116) 120),Z4247⟩,⟨⟨(R Z544 u76 76),Z5656,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u104 Z1952 104),Z6920,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u116 Z3117 116),Z4614⟩,⟨⟨(R u65 Z854 65),Z5809,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2238,Z7320,Z2238,Z2238⟩,Z3593,Z4992⟩,⟨⟨(R u71 Z1167 71),Z6188,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2393 126),(R Z7800 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3854,(R Z5151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5224 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z6292 u119 119),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R (R Z2475 u40 40) u64 64),Z3883⟩,⟨⟨(R u7 Z315 7),(R Z5486 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1749,Z6742,Z1749,Z1749⟩,(R Z2848 u56 56),Z4364⟩,⟨⟨Z660,(R Z5709 u109 109),Z660,Z660⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z7100 u99 99),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3333,Z4675⟩,⟨⟨Z943,(R Z5864 u117 117),Z943,Z943⟩,⟨(R u12 Z2258 12),(R Z7516 u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3708,Z5037⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5264 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,Z6436,Z1393,Z1393⟩,(R u57 Z2515 57),Z4115⟩,⟨⟨(R u1 Z389 1),(R Z5535 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1818,Z6802,Z1818,Z1818⟩,(R u121 Z2961 121),(R Z4482 u109 109)⟩,⟨⟨(R u7 Z720 7),(R Z5739 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2125 121),Z7159,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3428,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R Z1072 u117 117),Z6016,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2290 u76 76),(R Z7594 u28 28),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3754,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5296,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1553,(R Z6520 u88 88),Z1553,Z1553⟩,(R (R Z2611 u118 118) u122 122),Z4196⟩,⟨⟨(R u90 Z486 90),(R (R Z5564 u93 93) u109 109),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1894,(R (R Z6847 u28 28) u119 119),Z1894,Z1894⟩,(R u57 Z3034 57),Z4571⟩,⟨⟨Z811,Z5781,Z811,Z811⟩,⟨(R Z2186 u122 122),Z7234,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3506,Z4960⟩,⟨⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z6108,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u62 Z2356 62),(R (R Z7705 u88 88) u99 99),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3801,(R (R Z5113 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5447,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z1692 65),(R Z6632 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2723,Z4328⟩,⟨⟨(R u12 Z561 12),Z5666,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u104 Z1963 104),Z6959,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u62 Z3193 62),(R Z4630 u109 109)⟩,⟨⟨Z877,(R (R Z5819 u109 109) u117 117),Z877,Z877⟩,⟨Z2242,Z7334,Z2242,Z2242⟩,Z3610,Z4996⟩,⟨⟨Z1194,(R Z6208 u99 99),Z1194,Z1194⟩,⟨Z2402,(R Z7839 u119 119),Z2402,Z2402⟩,Z3861,(R Z5163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5170 u84 84) u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1248 57),Z6244,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u63 Z2415 63),Z3868⟩,⟨⟨Z268,Z5457,Z268,Z268⟩,⟨Z1712,(R Z6672 u119 119),Z1712,Z1712⟩,(R Z2740 u61 61),(R Z4340 u109 109)⟩,⟨⟨Z615,Z5678,Z615,Z615⟩,⟨(R u7 Z1990 7),(R Z6988 u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z3229 63),(R Z4642 u109 109)⟩,⟨⟨(R u90 Z899 90),(R (R Z5828 u109 109) u117 117),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z2247,Z7367,Z2247,Z2247⟩,Z3642,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5230 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1365 u28 28),Z6368,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u104 Z2482 104),Z4056⟩,⟨⟨(R u71 Z327 71),Z5497,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1757,Z6751,Z1757,Z1757⟩,(R u57 Z2941 57),(R Z4396 u93 93)⟩,⟨⟨(R u80 Z679 80),Z5718,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u104 (R Z2078 u72 72) 104),Z7114,(R u104 (R Z2078 u72 72) 104),(R u104 (R Z2078 u72 72) 104)⟩,Z3353,Z4704⟩,⟨⟨Z969,Z5964,Z969,Z969⟩,⟨Z2263,(R Z7567 u88 88),Z2263,Z2263⟩,Z3716,Z5045⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5275,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1455,Z6460,Z1455,Z1455⟩,(R u121 Z2547 121),(R Z4142 u84 84)⟩,⟨⟨(R u65 Z421 65),(R (R Z5543 u93 93) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6814,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4524 u109 109)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5754,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z2159,Z7179,Z2159,Z2159⟩,Z3445,Z4927⟩,⟨⟨Z1077,Z6052,Z1077,Z1077⟩,⟨Z2299,(R Z7639 u88 88),Z2299,Z2299⟩,Z3762,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5308 u117 117),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u96 Z1584 96),(R Z6560 u28 28),(R u96 Z1584 96),(R u96 Z1584 96)⟩,(R (R Z2665 u99 99) u119 119),Z4216⟩,⟨⟨(R u12 Z503 12),(R Z5572 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6866 u99 99),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u121 Z3059 121),(R Z4590 u109 109)⟩,⟨⟨(R u1 Z830 1),(R (R Z5792 u109 109) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2204,(R Z7254 u28 28),Z2204,Z2204⟩,Z3545,(R Z4969 u93 93)⟩,⟨⟨(R u7 Z1139 7),Z6136,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2365 62),(R Z7738 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3823,(R (R Z5140 u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5188 u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u90 Z1316 90),(R Z6256 u28 28),(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R (R Z2448 u109 109) u127 127),Z3876⟩,⟨⟨(R Z294 u72 72),Z5471,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1726,(R Z6721 u28 28),Z1726,Z1726⟩,(R u62 Z2780 62),Z4348⟩,⟨⟨Z625,(R Z5685 u109 109),Z625,Z625⟩,⟨(R u7 Z1996 7),(R Z7043 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4654⟩,⟨⟨(R u90 Z910 90),(R Z5839 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u12 Z2251 12),Z7497,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3663,Z5024⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5251,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1375,Z6404,Z1375,Z1375⟩,(R u104 (R u80 Z2489 80) 104),Z4080⟩,⟨⟨(R u71 Z331 71),(R Z5523 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1761,Z6760,Z1761,Z1761⟩,(R u121 Z2954 121),(R Z4404 u93 93)⟩,⟨⟨(R u80 Z691 80),(R Z5727 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u57 Z2093 57),(R Z7133 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3382,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z982,Z5984,Z982,Z982⟩,⟨Z2273,(R (R Z7581 u88 88) u99 99),Z2273,Z2273⟩,Z3733,(R Z5058 u84 84)⟩⟩,⟨⟨⟨Z87,(R Z5285 u109 109),Z87,Z87⟩,⟨(R Z1470 u61 61),Z6484,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2566,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z440,(R (R Z5551 u93 93) u109 109),Z440,Z440⟩,⟨(R u104 Z1862 104),(R (R Z6832 u88 88) u99 99),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u57 Z3020 57),(R Z4540 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z5762 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2169,(R Z7204 u88 88),Z2169,Z2169⟩,Z3454,Z4932⟩,⟨⟨Z1086,(R Z6064 u28 28),Z1086,Z1086⟩,⟨(R Z2318 u61 61),Z7654,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3776,(R (R Z5105 u84 84) u93 93)⟩⟩,⟨⟨⟨Z194,(R Z5424 u93 93),Z194,Z194⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z6580,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,(R u120 (R u116 Z2698 116) 120),Z4228⟩,⟨⟨(R Z540 u76 76),(R (R Z5582 u93 93) u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1948 u40 40),Z6885,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4603⟩,⟨⟨(R u65 Z847 65),(R Z5798 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2222,(R Z7289 u119 119),Z2222,Z2222⟩,Z3579,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u7 Z1146 7),(R Z6168 u119 119),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2388 126),(R (R (R Z7753 u28 28) u99 99) u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3833,(R Z5146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5215,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6272,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,(R Z2452 u127 127),Z3880⟩,⟨⟨Z298,(R Z5481 u109 109),Z298,Z298⟩,⟨Z1740,(R Z6738 u28 28),Z1740,Z1740⟩,(R u62 Z2792 62),(R Z4356 u117 117)⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5691,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u71 Z2018 71),Z7060,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3322,Z4666⟩,⟨⟨Z926,(R Z5848 u117 117),Z926,Z926⟩,⟨(R u12 Z2255 12),Z7508,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3674,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5261,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1390,Z6420,Z1390,Z1390⟩,(R u104 (R u80 Z2498 80) 104),Z4100⟩,⟨⟨(R u7 Z337 7),(R (R Z5528 u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1788,Z6794,Z1788,Z1788⟩,(R u121 Z2958 121),(R Z4416 u93 93)⟩,⟨⟨Z705,Z5733,Z705,Z705⟩,⟨(R u121 Z2117 121),(R Z7151 u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3388,(R Z4914 u84 84)⟩,⟨⟨Z1046,Z6000,Z1046,Z1046⟩,⟨Z2280,(R Z7589 u28 28),Z2280,Z2280⟩,Z3739,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5290 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u62 Z1509 62),(R Z6504 u88 88),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2586 u52 52),(R (R Z4174 u84 84) u117 117)⟩,⟨⟨(R u90 Z483 90),(R (R Z5560 u93 93) u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1885,(R (R Z6841 u28 28) u99 99),Z1885,Z1885⟩,(R u63 (R u57 Z3030 57) 63),(R Z4560 u109 109)⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z5769,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z2180,Z7223,Z2180,Z2180⟩,Z3498,Z4954⟩,⟨⟨(R (R Z1123 u88 88) u94 94),Z6092,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2348,(R (R Z7693 u28 28) u88 88),Z2348,Z2348⟩,Z3783,(R (R Z5109 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5444,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1672 1),Z6616,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u116 Z2706 116),Z4248⟩,⟨⟨(R u12 Z548 12),Z5663,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u104 Z1954 104),(R Z6921 u88 88),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R (R Z3120 u122 122) u128 128),Z4615⟩,⟨⟨(R u65 Z856 65),(R Z5812 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2239 u99 99),(R Z7322 u28 28),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3594,Z4993⟩,⟨⟨(R u71 Z1169 71),(R Z6192 u88 88),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2394 126),Z7812,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3858,(R Z5155 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5225 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,Z6352,Z1341,Z1341⟩,(R (R Z2477 u16 16) u64 64),Z3885⟩,⟨⟨(R u7 Z317 7),Z5488,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1752,Z6744,Z1752,Z1752⟩,(R u57 Z2933 57),(R Z4380 u93 93)⟩,⟨⟨(R Z675 u16 16),Z5710,(R Z675 u16 16),(R Z675 u16 16)⟩,⟨(R u104 Z2067 104),Z7103,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3337,Z4687⟩,⟨⟨(R Z964 u84 84),Z5918,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2259,(R Z7518 u88 88),Z2259,Z2259⟩,Z3710,(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5266,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z6440,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,(R u57 Z2518 57),Z4116⟩,⟨⟨(R u1 Z392 1),(R Z5536 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1820,Z6806,Z1820,Z1820⟩,(R u121 Z2962 121),Z4486⟩,⟨⟨(R u7 Z722 7),Z5741,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2136,Z7167,Z2136,Z2136⟩,Z3434,(R Z4919 u84 84)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z6020,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2291 u76 76),Z7608,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3756,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5298,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u63 Z1566 63),(R Z6524 u88 88),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2613,(R Z4197 u93 93)⟩,⟨⟨(R Z488 u76 76),(R Z5566 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1895,Z6852,Z1895,Z1895⟩,(R u121 Z3046 121),(R Z4576 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5784 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2187 u122 122),(R Z7244 u88 88),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3519,Z4961⟩,⟨⟨Z1129,Z6120,Z1129,Z1129⟩,⟨(R u62 Z2358 62),(R Z7708 u88 88),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3803,(R Z5127 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5448,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z1694 65),(R Z6644 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2725,Z4332⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z5670,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R u104 Z1965 104),(R Z6961 u28 28),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z4631 u109 109)⟩,⟨⟨Z883,(R Z5821 u109 109),Z883,Z883⟩,⟨Z2243,Z7337,Z2243,Z2243⟩,Z3611,Z5000⟩,⟨⟨(R Z1203 u32 32),Z6212,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u63 Z2404 63),(R Z7850 u119 119),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3862,(R (R Z5165 u84 84) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19317 ok19317)
