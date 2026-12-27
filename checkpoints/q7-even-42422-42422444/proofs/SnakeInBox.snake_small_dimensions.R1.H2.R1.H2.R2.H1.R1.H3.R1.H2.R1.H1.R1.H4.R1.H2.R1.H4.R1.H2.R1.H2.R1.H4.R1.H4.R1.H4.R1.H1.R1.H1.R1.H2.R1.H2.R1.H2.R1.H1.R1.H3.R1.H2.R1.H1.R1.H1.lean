import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s28500 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470121496) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 981886979388424232) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 1053962166686400598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 8191246189211708604484) (lf 16175194319) (lf 16175194319))) (node (node (lf 79791760605869320014209030) (lf 109956800512011) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1062944631225090188) (lf 8265006130714777223212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726246480931749908) (lf 7674512142180183867400) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007707)) (node (node (lf 14027071633) (lf 123157516910616) (lf 14027071633) (lf 14027071633)) (node (lf 12349489300) (lf 136351656640596) (lf 12349489300) (lf 12349489300)) (node (lf 15101321437) (lf 828753600296828940) (lf 15101321437) (lf 15101321437)) (lf 3309863)) (node (node (lf 990879889489084564) (lf 131953610424432) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8338874188302428700867) (lf 1008911876090396736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175128777) (lf 7305658338692754096160) (lf 16175128777) (lf 16175128777)) (lf 3244383))) (node (node (node (lf 1204359) (lf 94568470077484) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1026930672914726952) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747535) (lf 9150666044325327929434) (lf 7449747535) (lf 7449747535)) (lf 1657386792661942320)) (node (node (lf 9887652990688889487364) (lf 131950455947350) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452199) (lf 1080958476085805100) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 828753600028393480) (lf 1794139) (lf 1794139)) (lf 1949918)) (node (node (lf 12013756563) (lf 105558888153112) (lf 12013756563) (lf 12013756563)) (node (lf 12953526455) (lf 1035953270835429476) (lf 12953526455) (lf 12953526455)) (node (lf 15369789635) (lf 7305649324896429572116) (lf 15369789635) (lf 15369789635)) (lf 3309873)) (node (node (lf 10805829783) (lf 1116998271174115392) (lf 10805829783) (lf 10805829783)) (node (lf 125357748953220) (lf 8855491103254022799424) (lf 125357748953220) (lf 125357748953220)) (node (lf 109412288176133265261609002) (lf 7305658340891777351716) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408231))) (node (node (node (lf 2483134469) (lf 128652189450280) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 1053962166686400552) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 936830094205911060) (lf 16040845519) (lf 16040845519)) (lf 1007699)) (node (node (lf 1302673) (lf 10469310488) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 864793395250855994) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 999920078253801626) (lf 1071957875511640072) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195149)) (node (node (lf 100066162565254) (lf 136347495596056) (lf 100066162565254) (lf 100066162565254)) (node (lf 102816283967642) (lf 8265042167208377647162) (lf 102816283967642) (lf 102816283967642)) (node (lf 130307497681061) (lf 7674755343157132083220) (lf 130307497681061) (lf 130307497681061)) (lf 3342663)) (node (node (lf 123708011454623) (lf 125354795368534) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120453701) (lf 8634058121173113978952) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584194667) (lf 101166210334758) (lf 7584194667) (lf 7584194667)) (lf 3457393))) (node (node (node (lf 319495) (lf 125356540485732) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651620) (lf 1026920782142144556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1080987069898670280) (lf 828739306377019400) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8121147479)) (node (node (lf 3288473613) (lf 128649974317080) (lf 3288473613) (lf 3288473613)) (node (lf 1466419) (lf 1080969475899916352) (lf 1466419) (lf 1466419)) (node (lf 53332690001999) (lf 828743704692031500) (lf 53332690001999) (lf 53332690001999)) (lf 3326231)) (node (node (lf 120407060603027) (lf 837764099160358956) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953518256) (lf 8412724206189379584058) (lf 12953518256) (lf 12953518256)) (node (lf 16577847527) (lf 1071957876451164182) (lf 16577847527) (lf 16577847527)) (lf 3342673)) (node (node (lf 11476967587) (lf 981879282806915112) (lf 11476967587) (lf 11476967587)) (node (lf 14027399365) (lf 1080983764853276756) (lf 14027399365) (lf 14027399365)) (node (lf 1080994218402152620) (lf 891813893100847152) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 12214009867) (lf 155659) (lf 155659)) (node (lf 10846892702916925472774) (lf 900825483422728232) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5033730061) (lf 1117018059967332438) (lf 5033730061) (lf 5033730061)) (node (lf 131407411994799) (lf 8191291226307494019142) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 109960357789828) (lf 1008916276754251848) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719399) (lf 900814489111822380) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907527) (lf 7305586267904576503816) (lf 65427317907527) (lf 65427317907527)) (lf 1007677)) (node (node (lf 1543675923) (lf 131953610063896) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 126456051843158) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321377) (lf 936849886958714892) (lf 15101321377) (lf 15101321377)) (lf 3522857)) (node (node (lf 1302559) (lf 102265051054138) (lf 1302559) (lf 1302559)) (node (lf 5704851525) (lf 981890277923536960) (lf 5704851525) (lf 5704851525)) (node (lf 16711983305) (lf 7453277327278972731424) (lf 16711983305) (lf 16711983305)) (lf 3375457))) (node (node (node (lf 1335435) (lf 125354795655268) (lf 1335435) (lf 1335435)) (node (lf 1333091880732508168) (lf 123151745450024) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6375989319) (lf 9150666047623862812768) (lf 6375989319) (lf 6375989319)) (lf 16175194321)) (node (node (lf 774698310208405636) (lf 1008926169741606923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189365801) (lf 8855419034664868462636) (lf 26941189365801) (lf 26941189365801)) (node (lf 104576584825608357357895706) (lf 6494019600652427411464) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3252619)) (node (node (lf 1243006692703223812) (lf 1053947873035026456) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136352328261814) (lf 1053968768856572006) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 7305658332095684329492) (lf 15504007331) (lf 15504007331)) (lf 3309887)) (node (node (lf 14966579351) (lf 1026930676673052744) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 981894675970031688) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407546245291) (lf 7453277329477995986980) (lf 131407546245291) (lf 131407546245291)) (lf 3391851))) (node (node (node (lf 10000343173) (lf 100067101990956) (lf 10000343173) (lf 10000343173)) (node (lf 129205167022243) (lf 1035951066443415592) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510223433) (lf 792721503199559712) (lf 6510223433) (lf 6510223433)) (lf 2023651)) (node (node (lf 1433739) (lf 10469687320) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1008908583326974010) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510321755) (lf 8191237149027105013768) (lf 6510321755) (lf 6510321755)) (lf 3162383)) (node (node (lf 18143619768329) (lf 1080989262411497496) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738356244527) (lf 8855337977568157040698) (lf 35738356244527) (lf 35738356244527)) (node (lf 130307497435301) (lf 6272631657866327261206) (lf 130307497435301) (lf 130307497435301)) (lf 3162443)) (node (node (lf 864779649745649808) (lf 1117012564825276506) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1477224663142154308) (lf 8486529204579442917448) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7584194661) (lf 936849888703545382) (lf 7584194661) (lf 7584194661)) (lf 3359091))) (node (node (node (lf 1368199) (lf 128655075369066) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 1116992774689718316) (lf 97318390292621) (lf 97318390292621)) (node (lf 8855446076609906933904) (lf 7674476113383164837896) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16712130743)) (node (node (lf 5435957257) (lf 837764092583575576) (lf 5435957257) (lf 5435957257)) (node (lf 1466531) (lf 981894682144096328) (lf 1466531) (lf 1466531)) (node (lf 12913148743045081579550) (lf 7453151215494289850380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277083)) (node (node (lf 8043492070650799079562) (lf 1026915283510263852) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 9150611983537613340730) (lf 4765294659) (lf 4765294659)) (node (lf 16577781927) (lf 8191237156723686408214) (lf 16577781927) (lf 16577781927)) (lf 3473749)) (node (node (lf 12013854883) (lf 1080958476085461032) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 1053965465221333076) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929839) (lf 7674755358550294872112) (lf 62129856929839) (lf 62129856929839)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 9060401176) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 1008911876090232872) (lf 127005338427555) (lf 127005338427555)) (node (lf 7315529741) (lf 1117021358502264918) (lf 7315529741) (lf 7315529741)) (lf 16040911023)) (node (node (lf 221195) (lf 123151745449991) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 8633977040986658373676) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856248672278) (lf 6493974564656153624584) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 761917)) (node (node (lf 5570224147) (lf 102260353220632) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 1026940574022533210) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101206689) (lf 7674521155976508391444) (lf 15101206689) (lf 15101206689)) (lf 3309867)) (node (node (lf 6375612447) (lf 1053944577855930426) (lf 6375612447) (lf 6375612447)) (node (lf 6778560517) (lf 8634058116775067467840) (lf 6778560517) (lf 6778560517)) (node (lf 131956832239816) (lf 936849888300892192) (lf 131956832239816) (lf 131956832239816)) (lf 3490145))) (node (node (node (lf 1597603) (lf 12214140939) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 136347495596072) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448519) (lf 9150639029324633423974) (lf 14027448519) (lf 14027448519)) (lf 16175177905)) (node (node (lf 385041) (lf 1035951066443415563) (lf 385041) (lf 385041)) (node (lf 35737416605737) (lf 8855446056262632734764) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610379350171) (lf 7231916385199915925512) (lf 122610379350171) (lf 122610379350171)) (lf 3514795)) (node (node (lf 1237015) (lf 1035937872303685656) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 1117021362663129194) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 882806691967041556) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 35736342700049) (lf 1117002669220626504) (lf 35736342700049) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 1053952271081701448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 7305793448880598712356) (lf 131407411765419) (lf 131407411765419)) (lf 3162479))) (node (node (node (lf 11074117765) (lf 12214919252) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 1080992560946429992) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192777) (lf 101166881923120) (lf 62128917192777) (lf 62128917192777)) (lf 1859763)) (node (node (lf 1695879) (lf 102258474024984) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 1080966177365033018) (lf 132504104607917) (lf 132504104607917)) (node (lf 794717) (lf 8191291192222633558024) (lf 794717) (lf 794717)) (lf 3293455)) (node (node (lf 50031738707987) (lf 12215091240) (lf 50031738707987) (lf 50031738707987)) (node (lf 1432179870104141854) (lf 1080966172667183162) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 56631493189671) (lf 6494019608349008805910) (lf 56631493189671) (lf 56631493189671)) (lf 3375437)) (node (node (lf 1008911880453062800) (lf 1117018062383415396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13490512069) (lf 8634112164368642523208) (lf 13490512069) (lf 13490512069)) (node (lf 7315693613) (lf 7674728331454972461094) (lf 7315693613) (lf 7315693613)) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 136351656763512) (lf 40133852209157) (lf 40133852209157)) (node (lf 130303739125901) (lf 8264979109117012951084) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 6051198663690790535176) (lf 6107603027) (lf 6107603027)) (lf 2039929)) (node (node (lf 9731940489) (lf 94563771711512) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 1080973873946427464) (lf 12282388627) (lf 12282388627)) (node (lf 15101321375) (lf 6051207673089068548108) (lf 15101321375) (lf 15101321375)) (lf 3244321)) (node (node (lf 88521223397517) (lf 102266796474426) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 900825484362317888) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941383) (lf 8191291199919214952470) (lf 135805726941383) (lf 135805726941383)) (lf 3424599)) (node (node (lf 8338730055520019054755) (lf 125356540198952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646729) (lf 1053968763756265556) (lf 1646729) (lf 1646729)) (node (lf 13503521126143666798638) (lf 936856486981271620) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 125353654517784) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 109956800512040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 9150612001129799385178) (lf 1695823) (lf 1695823)) (lf 62129722499121)) (node (node (lf 1269899) (lf 126450682986507) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 1053936877918912556) (lf 7449600047) (lf 7449600047)) (node (lf 2031840) (lf 7674566185375712411656) (lf 2031840) (lf 2031840)) (lf 16577847519)) (node (node (lf 14161191059) (lf 1035930175722176536) (lf 14161191059) (lf 14161191059)) (node (lf 1107986675685277846) (lf 1026943872557416544) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 7181475939) (lf 7674566191972782178324) (lf 7181475939) (lf 7181475939)) (lf 3522861)) (node (node (lf 4228112407) (lf 105563585937472) (lf 4228112407) (lf 4228112407)) (node (lf 109964384813188) (lf 8486511185782886891584) (lf 109964384813188) (lf 109964384813188)) (node (lf 1925227) (lf 7674728328156437577760) (lf 1925227) (lf 1925227)) (lf 3424613))) (node (node (node (lf 1409359877) (lf 109960491499560) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 126450683002920) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 666607519896076296) (lf 14966972619) (lf 14966972619)) (lf 1007735)) (node (node (lf 647215) (lf 1117018060974129252) (lf 647215) (lf 647215)) (node (lf 62125695672337) (lf 8634112148975479734316) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245001371) (lf 891813890416492552) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 10256777031044682629126) (lf 125351037141016) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550815914) (lf 9150449853951027707962) (lf 12550815914) (lf 12550815914)) (node (lf 107598678076771388835266596) (lf 7674728321559367811092) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211591)) (node (node (lf 10625756967207516225552) (lf 125354795368532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035937878814244998) (lf 1026930672914841672) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1071986469458493610) (lf 8191291207615796346916) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 119858982346842) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 900819992575541292) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353737) (lf 5460866824533992112136) (lf 132506252353737) (lf 132506252353737)) (lf 958565)) (node (node (lf 7600842271574581133446) (lf 5771690008) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1080969475564880044) (lf 1008911881861857344) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101304989) (lf 6051198665889813790732) (lf 15101304989) (lf 15101304989)) (lf 3162391)) (node (node (lf 85232590957989897410068490) (lf 125354795368488) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1441187619047702576) (lf 1116994970223034426) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13208400242012121219110) (lf 882806692101259286) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539277)) (node (node (lf 2886000675) (lf 837764092583575592) (lf 2886000675) (lf 2886000675)) (node (lf 1646791) (lf 131948912230484) (lf 1646791) (lf 1646791)) (node (lf 15906726061) (lf 828759099868315690) (lf 15906726061) (lf 15906726061)) (lf 3449251))) (node (node (node (lf 40134926082057) (lf 900825483422728203) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 7379562415175108132908) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 666607515802435592) (lf 14698569875) (lf 14698569875)) (lf 25233924212)) (node (node (lf 10805715081) (lf 105565330604056) (lf 10805715081) (lf 10805715081)) (node (lf 12416606357) (lf 125356540198996) (lf 12416606357) (lf 12416606357)) (node (lf 53332555735073) (lf 7453160222693544607756) (lf 53332555735073) (lf 53332555735073)) (lf 3162407)) (node (node (lf 121506840682645) (lf 119858982518874) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161600707) (lf 8633977051981774651456) (lf 14161600707) (lf 14161600707)) (node (lf 16175128805) (lf 6493992592248802672672) (lf 16175128805) (lf 16175128805)) (lf 3473755)) (node (node (lf 11611185315) (lf 136351656640552) (lf 11611185315) (lf 11611185315)) (node (lf 129207314768067) (lf 1117024657037197396) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194347) (lf 999907981276201030) (lf 16175194347) (lf 16175194347)) (lf 12214919179))))) (node (node (node (node (node (lf 155653) (lf 9060024344) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 1008908577555300392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432453) (lf 1080983764853276758) (lf 5436432453) (lf 5436432453)) (node (lf 16175194287) (lf 8191291225207982391364) (lf 16175194287) (lf 16175194287))) (node (node (lf 79174032212100) (lf 109960491597896) (lf 79174032212100) (lf 79174032212100)) (node (lf 1062946280693858444) (lf 8633941012189639344172) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509764628) (lf 8191020976244990836744) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1007675)) (node (node (lf 14027202705) (lf 125356540198936) (lf 14027202705) (lf 14027202705)) (node (lf 101167016476820) (lf 119858981978198) (lf 101167016476820) (lf 101167016476820)) (node (lf 123710025212113) (lf 7453232280287582666764) (lf 123710025212113) (lf 123710025212113)) (lf 3326247)) (node (node (lf 990879889489084556) (lf 136351656935544) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 1053947873035190336) (lf 1613893) (lf 1613893)) (node (lf 16711999689) (lf 7674593220167616217120) (lf 16711999689) (lf 16711999689)) (lf 3277151))) (node (node (node (lf 1335431) (lf 12215091335) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 1053952271081603112) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 9150621011627589025888) (lf 5302214727) (lf 5302214727)) (lf 1657386792527724592)) (node (node (lf 95117487743109) (lf 131950724382806) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452267) (lf 1116987273641639980) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 7231871349203642138632) (lf 52232909840411) (lf 52232909840411)) (lf 16510730462)) (node (node (lf 14161240211) (lf 981890277923356696) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1053967669344944228) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 7674584206371291693076) (lf 15369789603) (lf 15369789603)) (lf 3522875)) (node (node (lf 14966595743) (lf 109961632448584) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 9150639008433912496192) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261412394) (lf 7453250307880231714852) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424615))) (node (node (node (lf 4630618117) (lf 131950724382760) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 1080983764853276712) (lf 129204227498147) (lf 129204227498147)) (node (lf 8781650092566125297862) (lf 936830094608564244) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 811091)) (node (node (lf 1433745) (lf 12215091224) (lf 1433745) (lf 1433745)) (node (lf 91882494582086001678942224) (lf 900822192269885498) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990912328639266970) (lf 7305793433487435923464) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244301)) (node (node (lf 819742003734659206) (lf 1053962166686400536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362575931) (lf 8412616119798322495546) (lf 4362575931) (lf 4362575931)) (node (lf 15906676933) (lf 8191291198819703324692) (lf 15906676933) (lf 15906676933)) (lf 3408201)) (node (node (lf 123705863938193) (lf 131951865233494) (lf 123705863938193) (lf 123705863938193)) (node (lf 40136939708425) (lf 8855419050058031251528) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 882806693175001126) (lf 7315742821) (lf 7315742821)) (lf 3482023))) (node (node (node (lf 581639) (lf 125356540518500) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1035927981396901932) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1008921229322158224) (lf 7231754255613330292744) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 7986798679)) (node (node (lf 5435957261) (lf 131948911853592) (lf 5435957261) (lf 5435957261)) (node (lf 3959840787) (lf 1116998272918945856) (lf 3959840787) (lf 3959840787)) (node (lf 53332690001951) (lf 666609714825691148) (lf 53332690001951) (lf 53332690001951)) (lf 3162395)) (node (node (lf 120409073885339) (lf 864785696924631084) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953518240) (lf 8486511182484352008250) (lf 12953518240) (lf 12953518240)) (node (lf 16040911047) (lf 7305793441184017317910) (lf 16040911047) (lf 16040911047)) (lf 3375445)) (node (node (lf 12013838499) (lf 1008900880973791272) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 1117012562409111636) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 936849889374634032) (lf 1957999) (lf 1957999)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 109960223064088) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 105558753935400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241738765) (lf 1053968763756265558) (lf 6241738765) (lf 6241738765)) (node (lf 16040943823) (lf 8781587036667273412678) (lf 16040943823) (lf 16040943823))) (node (node (lf 109960827576454) (lf 1026930675532202056) (lf 109960827576454) (lf 109960827576454)) (node (lf 4228259887) (lf 900814489246040108) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 7674521149379438624776) (lf 52232641372183) (lf 52232641372183)) (lf 958525)) (node (node (lf 1812111379) (lf 864793387331960856) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 128655075131478) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025113761) (lf 7674737324360576057356) (lf 123710025113761) (lf 123710025113761)) (lf 3162411)) (node (node (lf 2214846491) (lf 981886983817871418) (lf 2214846491) (lf 2214846491)) (node (lf 6778593349) (lf 1080969471202082880) (lf 6778593349) (lf 6778593349)) (node (lf 16712081609) (lf 101165807681568) (lf 16712081609) (lf 16712081609)) (lf 3408225))) (node (node (node (lf 1597579) (lf 126454307012619) (lf 1597579) (lf 1597579)) (node (lf 1333091880732491784) (lf 125351037141032) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 9150621013826612281444) (lf 7449731143) (lf 7449731143)) (lf 16175194289)) (node (node (lf 774704907479523466) (lf 1035947767908483083) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 35737416622121) (lf 9150566939844758159404) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584816600607743361050) (lf 828755799051681800) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3318163)) (node (node (lf 10537312403) (lf 1080969471201902616) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 1080990366620844134) (lf 1531963) (lf 1531963)) (node (lf 15772442819) (lf 7674593213570546450452) (lf 15772442819) (lf 15772442819)) (lf 3350935)) (node (node (lf 1318945) (lf 1035937875927810120) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 1008916274136907848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307900137643) (lf 8191147092427720228900) (lf 130307900137643) (lf 130307900137643)) (lf 3441003))) (node (node (node (lf 11074084997) (lf 1035922479140667403) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 1053965465221333032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965257) (lf 101165808181280) (lf 7583965257) (lf 7583965257)) (lf 2023635)) (node (node (lf 1695883) (lf 131951865233432) (lf 1695883) (lf 1695883)) (node (lf 132503030849709) (lf 1026922981836488762) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241869909) (lf 8781532959386884407304) (lf 6241869909) (lf 6241869909)) (lf 3211535)) (node (node (lf 18143619751945) (lf 1080992560946429976) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356244511) (lf 9150485882748046737466) (lf 35738356244511) (lf 35738356244511)) (node (lf 1062975421309026468) (lf 6493992586751244533782) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3195211)) (node (node (lf 1008894837821505680) (lf 1080987066341130336) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1477224663142137864) (lf 8634103157169387765832) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 925805) (lf 999900283486847014) (lf 925805) (lf 925805)) (lf 3391859))) (node (node (node (lf 1630343) (lf 128655075401834) (lf 1630343) (lf 1630343)) (node (lf 130304007577771) (lf 7379535393577343860780) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898621072) (lf 5534689829625983565832) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023655)) (node (node (lf 3288604689) (lf 864785690750451736) (lf 3288604689) (lf 3288604689)) (node (lf 1466515) (lf 1008916279908368456) (lf 1466515) (lf 1466515)) (node (lf 15101321435) (lf 7674512144379207122956) (lf 15101321435) (lf 15101321435)) (lf 3293467)) (node (node (lf 8043618171440365453450) (lf 1035922482765021228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 8855473085556978401338) (lf 5033746499) (lf 5033746499)) (node (lf 15503777959) (lf 7674737329858134196246) (lf 15503777959) (lf 15503777959)) (lf 3490133)) (node (node (lf 15235080355) (lf 105565330604072) (lf 15235080355) (lf 15235080355)) (node (lf 1712329) (lf 1080987063388209236) (lf 1712329) (lf 1712329)) (node (lf 62129856897071) (lf 108863999754302) (lf 62129856897071) (lf 62129856897071)) (lf 3441021)))) (node (node (node (node (lf 548899) (lf 119855827861528) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1053947873035026472) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124504285802479628) (lf 8634085152666482901082) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 8855513644349823500462)) (node (node (lf 352267) (lf 123154362794068) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 94563772039212) (lf 7449468971) (lf 7449468971)) (node (lf 16711950537) (lf 828750301493461000) (lf 16711950537) (lf 16711950537)) (lf 14020074998952721350716)) (node (node (lf 10134659219) (lf 981886979388424216) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 1053962171786805338) (lf 135801968320663) (lf 135801968320663)) (node (lf 1013431976714698912) (lf 8191029990041315360788) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326251)) (node (node (lf 2080595991) (lf 1080966175620202554) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 8855419045659984740416) (lf 125907571876035) (lf 125907571876035)) (node (lf 136354878750920) (lf 999900283084193824) (lf 136354878750920) (lf 136354878750920)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 12214951976) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 119852807929896) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966989007) (lf 9150666050922397696102) (lf 14966989007) (lf 14966989007)) (lf 132507057660081)) (node (node (lf 647185) (lf 1080987064931844192) (lf 647185) (lf 647185)) (node (lf 26941055115281) (lf 9150593961442522431532) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510733373595) (lf 7674638242969750470664) (lf 121510733373595) (lf 121510733373595)) (lf 3178761)) (node (node (lf 10256524826167014998022) (lf 1053952271081603096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 32439015923739) (lf 7379562422871689527354) (lf 32439015923739) (lf 32439015923739)) (node (lf 13134604257418382426180) (lf 936849887495585812) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522881)) (node (node (lf 53330676293657) (lf 10469687380) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486189767) (lf 1080973869248577608) (lf 127007486189767) (lf 127007486189767)) (node (lf 129207851638955) (lf 7674728330355460833316) (lf 129207851638955) (lf 129207851638955)) (lf 3244399))) (node (node (node (lf 13221601413) (lf 12214952020) (lf 13221601413) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 1117024657037197352) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 101553901350691461298454544) (lf 909823889604427824) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1728691)) (node (node (lf 1433759) (lf 105557411561496) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 1116994974384062522) (lf 132503030833297) (lf 132503030833297)) (node (lf 761941) (lf 5534689831825006821388) (lf 761941) (lf 761941)) (lf 3326223)) (node (node (lf 10404224882845061103626) (lf 102265050841128) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1432179320012783646) (lf 1116994970223018042) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 61029808136231) (lf 828755799991205910) (lf 61029808136231) (lf 61029808136231)) (lf 3391821)) (node (node (lf 1335331) (lf 1053968767111741542) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 9150639012831959007304) (lf 110514274869385) (lf 110514274869385)) (node (lf 892973) (lf 7674737338654227218470) (lf 892973) (lf 892973)) (lf 3375481))) (node (node (node (lf 40134925950981) (lf 136351656796280) (lf 40134925950981) (lf 40134925950981)) (node (lf 97318390243469) (lf 8486340038001930223660) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107619411) (lf 6124985639985762959368) (lf 6107619411) (lf 6107619411)) (lf 206716307161204)) (node (node (lf 10805715085) (lf 981879282806915096) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 12214517844) (lf 12550824099) (lf 12550824099)) (node (lf 1008928926708908190) (lf 6272568601973985820684) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277089)) (node (node (lf 86322065875085) (lf 105565331357760) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8043681241621995257920) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941351) (lf 828753601236353050) (lf 135805726941351) (lf 135805726941351)) (lf 3359067)) (node (node (lf 1351717) (lf 126456051843112) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1117019159478976596) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 999906881764573252) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 126452897726488) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652230) (lf 109956934729768) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465227) (lf 9150621008329054142554) (lf 5436465227) (lf 5436465227)) (lf 1657386792662171728)) (node (node (lf 1400971) (lf 119855827861590) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 1080958476085788716) (lf 11879702699) (lf 11879702699)) (node (lf 2031816) (lf 6272631650169745866760) (lf 2031816) (lf 2031816)) (lf 16510730462)) (node (node (lf 10403111059) (lf 1053944574500093976) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 1035951071812173920) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 8191075026037589147668) (lf 7181492323) (lf 7181492323)) (lf 3178801)) (node (node (lf 6375596055) (lf 1026926278626541632) (lf 6375596055) (lf 6375596055)) (node (lf 1026930679425286276) (lf 8634085138372831739968) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076604459) (lf 8191237162221244547104) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 2483101701) (lf 123154362794024) (lf 2483101701) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 131948912230440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 101164197568520) (lf 16040714443) (lf 16040714443)) (lf 974947)) (node (node (lf 81605370723245044590002182) (lf 1053968763756265483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446953) (lf 8855491092258906521644) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410684874907) (lf 909828288926007304) (lf 120410684874907) (lf 120410684874907)) (lf 3293449)) (node (node (lf 100615985488019) (lf 126450682986520) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550815898) (lf 900822185693216826) (lf 12550815898) (lf 12550815898)) (node (lf 13134604257418382180388) (lf 8191237155624174780436) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3227975)) (node (node (lf 87046201075363972919787536) (lf 128653330301012) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1035941177416278150) (lf 1053952271081717832) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1062978719843958954) (lf 828755801064947750) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3342703))) (node (node (node (lf 1105927) (lf 119858982379610) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 100067101540396) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 6051162634893771505672) (lf 123709085524113) (lf 123709085524113)) (lf 958549)) (node (node (lf 1187857) (lf 119852807553048) (lf 1187857) (lf 1187857)) (node (lf 1080961229026328720) (lf 1026926280371372096) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123160135155868) (lf 6124985642184786214924) (lf 123160135155868) (lf 123160135155868)) (lf 3227927)) (node (node (lf 102815008792731) (lf 131951865233448) (lf 102815008792731) (lf 102815008792731)) (node (lf 1441187618913386528) (lf 8412697184591615311930) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16040911075) (lf 891813891356016662) (lf 16040911075) (lf 16040911075)) (lf 3178833)) (node (node (lf 3422871587) (lf 900814488306286632) (lf 3422871587) (lf 3422871587)) (node (lf 13490512009) (lf 136347495612500) (lf 13490512009) (lf 13490512009)) (node (lf 16175177957) (lf 882806693443436586) (lf 16175177957) (lf 16175177957)) (lf 3473785))) (node (node (node (lf 79790579942186610048679940) (lf 105562176651328) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 792728653582860428) (lf 864785692092792876) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119860928987282) (lf 7231790284410349322248) (lf 119860928987282) (lf 119860928987282)) (lf 2040055)) (node (node (lf 11879456905) (lf 109963377180696) (lf 11879456905) (lf 11879456905)) (node (lf 12013838485) (lf 126456051843156) (lf 12013838485) (lf 12013838485)) (node (lf 1585320401457348688) (lf 7674521151578461880332) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211559)) (node (node (lf 121506840682637) (lf 125356540657764) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235342531) (lf 8855337980866691924032) (lf 15235342531) (lf 15235342531)) (node (lf 16711999717) (lf 7305649331493499338784) (lf 16711999717) (lf 16711999717)) (lf 3490139)) (node (node (lf 15369281699) (lf 900822184887795752) (lf 15369281699) (lf 15369281699)) (node (lf 981897982089117834) (lf 1008926169741606998) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192090799) (lf 1071965575314260038) (lf 132507192090799) (lf 132507192090799)) (lf 9060401163))))) (node (node (node (node (node (lf 286725) (lf 12214009863) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 1035930175722176552) (lf 1368103) (lf 1368103)) (node (lf 5436432397) (lf 1117012562409111638) (lf 5436432397) (lf 5436432397)) (node (lf 16040943847) (lf 7674755370644922777670) (lf 16040943847) (lf 16040943847))) (node (node (lf 900799099506311300) (lf 109960223178824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (node (lf 52232641470535) (lf 828744803935240200) (lf 52232641470535) (lf 52232641470535)) (lf 1007725)) (node (node (lf 7674638256168252833928) (lf 126456051843096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11946721428) (lf 123157516910678) (lf 11946721428) (lf 11946721428)) (node (lf 123710025212065) (lf 882806691430170636) (lf 123710025212065) (lf 123710025212065)) (lf 3408169)) (node (node (lf 990878240020267148) (lf 864793393506025530) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778560579) (lf 1080969471202066496) (lf 6778560579) (lf 6778560579)) (node (lf 16712081637) (lf 828759099197227040) (lf 16712081637) (lf 16712081637)) (lf 3318163))) (node (node (node (lf 1597575) (lf 12215091339) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 5772050472) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 8855491120846208843872) (lf 6375989323) (lf 6375989323)) (lf 16175194349)) (node (node (lf 95118293082253) (lf 136348502523990) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 8265123224305089069100) (lf 16040452263) (lf 16040452263)) (node (lf 104576584825608357357961290) (lf 7305658325498614562824) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 1008911876090232856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 1080989267109216356) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772475619) (lf 6494001592850987663380) (lf 15772475619) (lf 15772475619)) (lf 3244351)) (node (node (lf 10671579287) (lf 109961632464968) (lf 10671579287) (lf 10671579287)) (node (lf 47834058006599) (lf 9150666030031676768320) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288167125515646877738) (lf 828759099465662500) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3457383))) (node (node (node (lf 4630683653) (lf 100067101958188) (lf 4630683653) (lf 4630683653)) (node (lf 129205167038635) (lf 1117012562409111592) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 101165137043478) (lf 1712209) (lf 1712209)) (lf 811059)) (node (node (lf 1695889) (lf 102265050841112) (lf 1695889) (lf 1695889)) (node (lf 91882494649641645491191824) (lf 102266795884602) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 999919527894007962) (lf 7453367386077380771848) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260685)) (node (node (lf 18143619768341) (lf 1080983764853276696) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094124077) (lf 8486403096093294919738) (lf 4094124077) (lf 4094124077)) (node (lf 15906676901) (lf 828750302432985110) (lf 15906676901) (lf 15906676901)) (lf 3457353)) (node (node (lf 123708011454621) (lf 136349911810134) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453641) (lf 9150566955237920948296) (lf 44535120453641) (lf 44535120453641)) (node (lf 893035) (lf 891813892429758502) (lf 893035) (lf 893035)) (lf 3506545))) (node (node (node (lf 1122439) (lf 126456052113510) (lf 1122439) (lf 1122439)) (node (lf 90673421238057828838834188) (lf 1053942379906416684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080978823360086160) (lf 7305541231908302716936) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2040055)) (node (node (lf 2214731785) (lf 136347495235608) (lf 2214731785) (lf 2214731785)) (node (lf 1499315) (lf 109963377279048) (lf 1499315) (lf 1499315)) (node (lf 12913153249393756454942) (lf 7231790286609372577804) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195163)) (node (node (lf 120409073868947) (lf 900814493943660588) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953452704) (lf 8855446063959214129210) (lf 12953452704) (lf 12953452704)) (node (lf 16040911015) (lf 7453367393773962166294) (lf 16040911015) (lf 16040911015)) (lf 3391829)) (node (node (lf 15235063971) (lf 1035922479140667432) (lf 15235063971) (lf 15235063971)) (node (lf 1646789) (lf 1026943867054456916) (lf 1646789) (lf 1646789)) (node (lf 62129856929895) (lf 7305793455477668479024) (lf 62129856929895) (lf 62129856929895)) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 9060384792) (lf 548875) (lf 548875)) (node (lf 10847144907794660253702) (lf 105558888153128) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6241787973) (lf 1080990361923141718) (lf 6241787973) (lf 6241787973)) (node (lf 16040943791) (lf 8191291228506517274698) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 1035937872303685643) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 8265042159511796252716) (lf 7449485359) (lf 7449485359)) (node (lf 65426780905495) (lf 6051252706886319079432) (lf 65426780905495) (lf 65426780905495)) (lf 893021)) (node (node (lf 1812127763) (lf 900822184887795736) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 131953610063958) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305041) (lf 828744804740546580) (lf 15101305041) (lf 15101305041)) (lf 3195179)) (node (node (lf 2214846487) (lf 1026922980091658298) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 1116998268757917760) (lf 55531042054213) (lf 55531042054213)) (node (lf 1117024664420122824) (lf 882806692772347936) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3440993))) (node (node (node (lf 1335443) (lf 131951865454704) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 128649974677544) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 8855491123045232099428) (lf 7449862223) (lf 7449862223)) (lf 132507191877809)) (node (node (lf 774704907278172292) (lf 1026943869403299936) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 62125695688745) (lf 8486511174787770613804) (lf 62125695688745) (lf 62125695688745)) (node (lf 104576584825607806998102042) (lf 7231889363602151653384) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3350935)) (node (node (lf 10537312389) (lf 1116998268757737496) (lf 10537312389) (lf 10537312389)) (node (lf 33539064487963) (lf 1117019163639873638) (lf 33539064487963) (lf 33539064487963)) (node (lf 15772442787) (lf 828759098391920660) (lf 15772442787) (lf 15772442787)) (lf 3408193)) (node (node (lf 35736342749209) (lf 1053952274437324872) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217785703672605851654) (lf 1026930672914825288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411962059) (lf 882806693040783396) (lf 131407411962059) (lf 131407411962059)) (lf 3457387))) (node (node (node (lf 13221568645) (lf 102266796335162) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1080987063388209192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7584096337) (lf 101166210785318) (lf 7584096337) (lf 7584096337)) (lf 2023603)) (node (node (lf 1302663) (lf 94560953106456) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1035930181091246138) (lf 132504104607919) (lf 132504104607919)) (node (lf 761947) (lf 7674737322161552801800) (lf 761947) (lf 761947)) (lf 3244303)) (node (node (lf 1269787) (lf 1117021358502264856) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935505438) (lf 981886979388637242) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 828752501456273430) (lf 1892455) (lf 1892455)) (lf 3260747)) (node (node (lf 1008911880453079196) (lf 1035953269090599012) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114912455614661) (lf 8855464086054305038408) (lf 114912455614661) (lf 114912455614661)) (node (lf 7584194605) (lf 1071957877524906022) (lf 7584194605) (lf 7584194605)) (lf 3473779))) (node (node (node (lf 1122313) (lf 131953610252400) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 837764094328520748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 5682263782215928414216) (lf 1728595) (lf 1728595)) (lf 2023607)) (node (node (lf 5436088337) (lf 900814488306286616) (lf 5436088337) (lf 5436088337)) (node (lf 12550856883) (lf 1026930678417883208) (lf 12550856883) (lf 12550856883)) (node (lf 123710025195679) (lf 8191020978444014092300) (lf 123710025195679) (lf 123710025195679)) (lf 3178785)) (node (node (lf 8043618172539877081226) (lf 1053936881274535980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644359235) (lf 9150639005135377612858) (lf 6644359235) (lf 6644359235)) (node (lf 131407143526599) (lf 8191246163922941165590) (lf 131407143526599) (lf 131407143526599)) (lf 3359063)) (node (node (lf 12013887651) (lf 109963377180712) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 1117015860944044116) (lf 14027399305) (lf 14027399305)) (node (lf 61030076833839) (lf 891820490707484740) (lf 61030076833839) (lf 61030076833839)) (lf 3473789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123154362794008) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1080969471201902632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285399777292) (lf 8855446081551400173658) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1974385)) (node (node (lf 614411) (lf 123151745449995) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 981879282807242796) (lf 4228243495) (lf 4228243495)) (node (lf 16644833480) (lf 7231844327605877866504) (lf 16644833480) (lf 16644833480)) (lf 1941725)) (node (node (lf 10403094675) (lf 1008908577555300376) (lf 10403094675) (lf 10403094675)) (node (lf 828762948696850582) (lf 1080983769551077466) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1859683) (lf 828750302298767380) (lf 1859683) (lf 1859683)) (lf 3391789)) (node (node (lf 4228112411) (lf 1116994972639232058) (lf 4228112411) (lf 4228112411)) (node (lf 125907571875973) (lf 9150566950839874437184) (lf 125907571875973) (lf 125907571875973)) (node (lf 136355549855944) (lf 891800691847708704) (lf 136355549855944) (lf 136355549855944)) (lf 3375461))) (node (node (node (lf 1089541) (lf 102263909990440) (lf 1089541) (lf 1089541)) (node (lf 58827831861283) (lf 123151745466408) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040730831) (lf 9150666053121420951658) (lf 16040730831) (lf 16040730831)) (lf 16174948529)) (node (node (lf 385055) (lf 1117015861950873696) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 8634103141776224976940) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245066955) (lf 101164197068808) (lf 122610245066955) (lf 122610245066955)) (lf 3211529)) (node (node (lf 84023517438318590189256710) (lf 119852807913496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178115550791936065562) (lf 8043645209526441345082) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 13134604257418382426148) (lf 936830091722735636) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3547567)) (node (node (lf 10625612834976808763408) (lf 119857237147732) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 927851487757353094) (lf 1117002666804412488) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1071986469458690250) (lf 7674737337554715590692) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3260783))) (node (node (node (lf 11074183301) (lf 12214919254) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 837769597792239660) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 936845487368699952) (lf 123709085573321) (lf 123709085573321)) (lf 135255098540210)) (node (node (lf 1695903) (lf 109955994943512) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 105565330767936) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305051) (lf 5682263784414951669772) (lf 15101305051) (lf 15101305051)) (lf 3195157)) (node (node (lf 10404368998033136959498) (lf 109961632350248) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 981886979388653626) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 828759098526138390) (lf 65427854647335) (lf 65427854647335)) (lf 3457357)) (node (node (lf 2617548835) (lf 1117021360918298730) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 126450683002964) (lf 14027399367) (lf 14027399367)) (node (lf 16175177963) (lf 8191246172719034187814) (lf 16175177963) (lf 16175177963)) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 1035930175722176523) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304007577765) (lf 8855274919476792344620) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151123) (lf 6493920521460625080328) (lf 5839151123) (lf 5839151123)) (lf 206716307161204)) (node (node (lf 11879456909) (lf 1053936877918584856) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 119858981978196) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 6493929530858903093260) (lf 1843297) (lf 1843297)) (lf 3326241)) (node (node (lf 121506572230805) (lf 12215091284) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 8265042170506912530496) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 882806692369694746) (lf 131407143297191) (lf 131407143297191)) (lf 3391835)) (node (node (lf 55528357437477) (lf 128655075131432) (lf 55528357437477) (lf 55528357437477)) (node (lf 7181393995) (lf 1080992560946430036) (lf 7181393995) (lf 7181393995)) (node (lf 13503516619794991923246) (lf 1071964475802632260) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9059893259)))) (node (node (node (node (lf 1335429) (lf 128651921014808) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 981894675969933352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 8855491117547673960538) (lf 5436465223) (lf 5436465223)) (lf 1657386792662171696)) (node (node (lf 1663115) (lf 119856096297046) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 1116987273641623596) (lf 11879702695) (lf 11879702695)) (node (lf 16644833480) (lf 6493992579054663139336) (lf 16644833480) (lf 16644833480)) (lf 2015470)) (node (node (lf 12013723795) (lf 1080966172666970136) (lf 12013723795) (lf 12013723795)) (node (lf 1107986675685179542) (lf 1053965470321688672) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 15504023779) (lf 6125057704176870785044) (lf 15504023779) (lf 15504023779)) (lf 3244337)) (node (node (lf 6375858207) (lf 1053947876390813760) (lf 6375858207) (lf 6375858207)) (node (lf 1026930679425286276) (lf 8855446067257749012544) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 58830516477995) (lf 7674737335355692335136) (lf 58830516477995) (lf 58830516477995)) (lf 3506533))) (node (node (node (lf 4630585349) (lf 126450682626059) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 1008926169741606952) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 666609718516678668) (lf 14966972615) (lf 14966972615)) (lf 974931)) (node (node (lf 1187979) (lf 1080990361923141643) (lf 1187979) (lf 1187979)) (node (lf 62125695639569) (lf 9150638997438796218412) (lf 62125695639569) (lf 62125695639569)) (node (lf 999920078253867210) (lf 936849886690279432) (lf 999920078253867210) (lf 999920078253867210)) (lf 3326217)) (node (node (lf 86871553228934) (lf 128649974677528) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550750362) (lf 900822185827434554) (lf 12550750362) (lf 12550750362)) (node (lf 15369789637) (lf 7674737328758622568468) (lf 15369789637) (lf 15369789637)) (lf 3260743)) (node (node (lf 106113677910173) (lf 131951865233492) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177349128326) (lf 8412697192288196706376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071985919098699946) (lf 828759099599880230) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408241))) (node (node (node (lf 73735) (lf 123157517230176) (lf 73735) (lf 73735)) (node (lf 24741897609229) (lf 981884785868357676) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178546321) (lf 6272523563778688778248) (lf 132505178546321) (lf 132505178546321)) (lf 2023543)) (node (node (lf 1140957193) (lf 123151745089560) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 1035933479626129472) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1826911) (lf 6272559594774731063308) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 120407194837147) (lf 136349911810088) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115288670369) (lf 8634058113476532584506) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007367) (lf 936849887629803542) (lf 15504007367) (lf 15504007367)) (lf 3244369)) (node (node (lf 6644097059) (lf 94563637493800) (lf 6644097059) (lf 6644097059)) (node (lf 13490512009) (lf 1008926169741606996) (lf 13490512009) (lf 13490512009)) (node (lf 16175177901) (lf 7674737340853250474026) (lf 16175177901) (lf 16175177901)) (lf 3506553))) (node (node (node (lf 79791760533807327459983364) (lf 1008911878707740736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1062946280693907620) (lf 864785692227010604) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308438262509879364) (lf 7305577260705321746440) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2039993)) (node (node (lf 14026940553) (lf 12214501400) (lf 14026940553) (lf 14026940553)) (node (lf 12416491669) (lf 128655075131476) (lf 12416491669) (lf 12416491669)) (node (lf 1585320401457348640) (lf 7305631306099873546252) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227943)) (node (node (lf 121506572181645) (lf 126456052285542) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 105558888316992) (lf 14161633475) (lf 14161633475)) (node (lf 15504023753) (lf 6494001599448057430048) (lf 15504023753) (lf 15504023753)) (lf 3539291)) (node (node (lf 11611185285) (lf 102260219002920) (lf 11611185285) (lf 11611185285)) (node (lf 1053955576127045770) (lf 1026940568519524438) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194343) (lf 936859785516154954) (lf 16175194343) (lf 16175194343)) (lf 126452897726475))))) (node (node (node (node (node (lf 548869) (lf 12214919192) (lf 548869) (lf 548869)) (node (lf 56627600613411) (lf 1053944574500093992) (lf 56627600613411) (lf 56627600613411)) (node (lf 7315480645) (lf 1035953265466703958) (lf 7315480645) (lf 7315480645)) (node (lf 131407411994831) (lf 8191264204709729747014) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 900799099506311300) (lf 981894679258415176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 47834326425623) (lf 7231799291609604079624) (lf 47834326425623) (lf 47834326425623)) (lf 1007709)) (node (node (lf 1204243) (lf 128655075131416) (lf 1204243) (lf 1204243)) (node (lf 12349374612) (lf 125356540198998) (lf 12349374612) (lf 12349374612)) (node (lf 15101321425) (lf 909828289194442764) (lf 15101321425) (lf 15101321425)) (lf 3457321)) (node (node (lf 990879889489035404) (lf 900822190525055034) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 55531042021443) (lf 1116998268757901376) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175112393) (lf 7305703374689027883040) (lf 16175112393) (lf 16175112393)) (lf 3342687))) (node (node (node (lf 1204363) (lf 109961632866376) (lf 1204363) (lf 1204363)) (node (lf 1333091880732508196) (lf 119852807913512) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449731147) (lf 9150639026026098540640) (lf 7449731147) (lf 7449731147)) (lf 132507192107185)) (node (node (lf 702640716170477700) (lf 1008926169741606919) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1450033) (lf 8634058105779951190060) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 7674593206973476683784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195139)) (node (node (lf 1220629) (lf 1026926274868150296) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 1117018064128245860) (lf 16711688377) (lf 16711688377)) (node (lf 15504007363) (lf 828753600833699860) (lf 15504007363) (lf 15504007363)) (lf 3277119)) (node (node (lf 14966579355) (lf 981894680399265864) (lf 14966579355) (lf 14966579355)) (node (lf 56630687899719) (lf 109956934828104) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245323) (lf 7305703376888051138596) (lf 131407546245323) (lf 131407546245323)) (lf 3359083))) (node (node (node (lf 9463472261) (lf 100067101212683) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 1026943867054456872) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192783) (lf 101165137092630) (lf 62128917192783) (lf 62128917192783)) (lf 111830139851395718072385586)) (node (node (lf 1302667) (lf 105563585773592) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491159056) (lf 981886985562701882) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1810525) (lf 7674728314962298044424) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 13745439023113) (lf 1053967664244621336) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 8633977048683239768122) (lf 4362575917) (lf 4362575917)) (node (lf 15369543845) (lf 7305631311597431685142) (lf 15369543845) (lf 15369543845)) (lf 3490121)) (node (node (lf 123708011454609) (lf 1026940572277702746) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120437257) (lf 8634085142770878251080) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 909828290939273254) (lf 7315742765) (lf 7315742765)) (lf 3539313))) (node (node (node (lf 1237127) (lf 126456052146278) (lf 1237127) (lf 1237127)) (node (lf 97318390292645) (lf 1080963977670688812) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 7453115184498247565320) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 16712130791)) (node (node (lf 3288473609) (lf 100067101212696) (lf 3288473609) (lf 3288473609)) (node (lf 1532083) (lf 109963377295432) (lf 1532083) (lf 1532083)) (node (lf 12913153249393488019486) (lf 7305577262904345001996) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244315)) (node (node (lf 6862900449933387776138) (lf 94568469659692) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115221553312) (lf 9150593969139103825978) (lf 106115221553312) (lf 106115221553312)) (node (lf 16577781959) (lf 7674728322658879438870) (lf 16577781959) (lf 16577781959)) (lf 3424597)) (node (node (lf 11476983971) (lf 1053936877918584872) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 1035951066443415636) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929871) (lf 7674737344151785357360) (lf 62129856929871) (lf 62129856929871)) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 9328820248) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 981890277923356712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436383245) (lf 1080992560946430038) (lf 5436383245) (lf 5436383245)) (lf 16040911055)) (node (node (lf 106507) (lf 1053952273296474184) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 8412616112101741101100) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 6125039683181291503624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 892989)) (node (node (lf 3422740499) (lf 102260219002904) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669463) (lf 136351656640598) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304993) (lf 7305586274501646270484) (lf 15101304993) (lf 15101304993)) (lf 3260715)) (node (node (lf 4228128799) (lf 1035930179346415674) (lf 4228128799) (lf 4228128799)) (node (lf 6778691653) (lf 8265123235300205346880) (lf 6778691653) (lf 6778691653)) (node (lf 136355549855972) (lf 891813892027105312) (lf 136355549855972) (lf 136355549855972)) (lf 3473761))) (node (node (node (lf 1597587) (lf 12214919208) (lf 1597587) (lf 1597587)) (node (lf 32438747504683) (lf 131948912214056) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448523) (lf 9150639028225121796196) (lf 14027448523) (lf 14027448523)) (lf 16175177937)) (node (node (lf 253969) (lf 1035951068658057312) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 8634085127377715462188) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610379350219) (lf 828759097586614280) (lf 122610379350219) (lf 122610379350219)) (lf 3482023)) (node (node (lf 85771907383428) (lf 109956800512024) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115755) (lf 1080992565644099690) (lf 34638576115755) (lf 34638576115755)) (node (lf 8634112179769926238370) (lf 7305703368091958116372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3440961)) (node (node (lf 53328528793625) (lf 1080973872201597000) (lf 53328528793625) (lf 53328528793625)) (node (lf 98531217821735768226848774) (lf 1035937872303784008) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962027) (lf 936849888569327652) (lf 131407411962027) (lf 131407411962027)) (lf 3506539))) (node (node (node (lf 10000375941) (lf 109963377696840) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 1080990361923141672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7583965201) (lf 101166881873968) (lf 7583965201) (lf 7583965201)) (lf 1859795)) (node (node (lf 1433735) (lf 12214140952) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1053944579600760890) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321749) (lf 7674755336560062316552) (lf 6510321749) (lf 6510321749)) (lf 3260687)) (node (node (lf 50031738740763) (lf 94568469332008) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893935505438) (lf 1008908577555513402) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 61029808365639) (lf 828753600967917590) (lf 61029808365639) (lf 61029808365639)) (lf 3342667)) (node (node (lf 1008911880453079184) (lf 1053967667600113764) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13490512069) (lf 9150611991234194735176) (lf 13490512069) (lf 13490512069)) (node (lf 893029) (lf 7305793449980110340134) (lf 893029) (lf 893029)) (lf 3506547))) (node (node (node (lf 22541666164741) (lf 131953610285168) (lf 22541666164741) (lf 22541666164741)) (node (lf 130303739125925) (lf 8043618180232095678508) (lf 130303739125925) (lf 130303739125925)) (node (lf 5839167571) (lf 5903624711100845686792) (lf 5839167571) (lf 5839167571)) (lf 16577781943)) (node (node (lf 5436219409) (lf 94563637493784) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 1053952276182155336) (lf 12282388643) (lf 12282388643)) (node (lf 15101321423) (lf 8781316788803793485836) (lf 15101321423) (lf 15101321423)) (lf 3211553)) (node (node (lf 88521223397525) (lf 1080958479038808108) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 900825484228100160) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526567) (lf 7674755344256643710998) (lf 131407143526567) (lf 131407143526567)) (lf 3408215)) (node (node (lf 15235113123) (lf 12214501416) (lf 15235113123) (lf 15235113123)) (node (lf 14027399305) (lf 1117018059967332436) (lf 14027399305) (lf 14027399305)) (node (lf 110620845065368920025317422) (lf 909834889216999492) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 125353386082328) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 1116998268757737512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285802430476) (lf 9150593986731289870426) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 62129856716849)) (node (node (lf 1155211) (lf 123154631229524) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1008900880974118956) (lf 7449468967) (lf 7449468967)) (node (lf 1835208) (lf 7305631303900850290696) (lf 1835208) (lf 1835208)) (lf 1933532)) (node (node (lf 12013707411) (lf 1026922976333217816) (lf 12013707411) (lf 12013707411)) (node (lf 1107986675685277862) (lf 1117012566570106970) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 6913040483) (lf 7305631310497920057364) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 6375596059) (lf 900825489059938368) (lf 6375596059) (lf 6375596059)) (node (lf 125357748953282) (lf 8412724209487914467392) (lf 125357748953282) (lf 125357748953282)) (node (lf 136355549839560) (lf 7305793446681575456800) (lf 136355549839560) (lf 136355549839560)) (lf 3391845))) (node (node (node (lf 872488965) (lf 109955994943499) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 125351037157416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 666607519493423112) (lf 13893198023) (lf 13893198023)) (lf 1085498367919390896)) (node (node (lf 647199) (lf 1035953265466703883) (lf 647199) (lf 647199)) (node (lf 62126769446957) (lf 8855464070661142249516) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245066907) (lf 882806691161735176) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 10256777031044749778950) (lf 123151745450008) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 102816351084699) (lf 8265006138411358617658) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604253569890156580) (lf 7305793440084505690132) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3162439)) (node (node (lf 10625756950164884619280) (lf 123155772080212) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8486430125394151096454) (lf 981894675970048072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1071986469458690218) (lf 8191246171619522560036) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 12214952022) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 864791195556511788) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595529) (lf 936856482887630916) (lf 132505178595529) (lf 132505178595529)) (lf 991349)) (node (node (lf 1695919) (lf 5637472280) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 981890284097585216) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853149) (lf 5903624713299868942348) (lf 14832853149) (lf 14832853149)) (lf 3227925)) (node (node (lf 10404369013426501148682) (lf 10469687336) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 35738356162593) (lf 1080966172667199546) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219142) (lf 101165136592918) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490125)) (node (node (lf 2885984291) (lf 100067101212712) (lf 2885984291) (lf 2885984291)) (node (lf 14027399367) (lf 128649974693972) (lf 14027399367) (lf 14027399367)) (node (lf 15906726117) (lf 8191291208715307974694) (lf 15906726117) (lf 15906726117)) (lf 3424633))) (node (node (node (lf 40134926016521) (lf 1053944576715079738) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577741) (lf 9150422824656682041388) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 828743704423596040) (lf 14698569923) (lf 14698569923)) (lf 206716307161204)) (node (node (lf 14026940557) (lf 1080958476085461016) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 123157516910676) (lf 12416606373) (lf 12416606373)) (node (lf 53332689952801) (lf 7231799293808627335180) (lf 53332689952801) (lf 53332689952801)) (lf 3309861)) (node (node (lf 88521223348365) (lf 12215091286) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624729795) (lf 8412616123096857378880) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 6125057710773940551712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 88255274378863047984037892) (lf 131953610063912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1117021358502264916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090855) (lf 936857586492899398) (lf 132507192090855) (lf 132507192090855)) (lf 9060024331)))) (node (node (node (node (lf 1597573) (lf 136348502523928) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1008916274136809512) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376005711) (lf 9150639022727563657306) (lf 6376005711) (lf 6376005711)) (lf 13577312605488510795824)) (node (node (lf 1155085) (lf 126450683002891) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 981879282807259180) (lf 16040468655) (lf 16040468655)) (node (lf 16644833480) (lf 828752500516749320) (lf 16644833480) (lf 16644833480)) (lf 2015454)) (node (node (lf 14161207443) (lf 105558753935384) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 1080987068085960800) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15772459235) (lf 6493992585651732906004) (lf 15772459235) (lf 15772459235)) (lf 3260721)) (node (node (lf 10805829787) (lf 1080969474155085888) (lf 10805829787) (lf 10805829787)) (node (lf 125357547602052) (lf 9150593972437638709312) (lf 125357547602052) (lf 125357547602052)) (node (lf 109412288176133265261609034) (lf 828753601907441700) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539301))) (node (node (node (lf 1409392645) (lf 126453166161960) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 1035947767908483112) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714439) (lf 666609718919331852) (lf 16040714439) (lf 16040714439)) (lf 1007715)) (node (node (lf 1187975) (lf 1117019159478976523) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 9150666019036560490540) (lf 62126769446929) (lf 62126769446929)) (node (lf 999920078253867162) (lf 999900281473581064) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178765)) (node (node (lf 100065692762246) (lf 131948912214040) (lf 100065692762246) (lf 100065692762246)) (node (lf 102816283967642) (lf 8043681238323460374586) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789605) (lf 8191246162823429537812) (lf 15369789605) (lf 15369789605)) (lf 3293511)) (node (node (lf 123705863954589) (lf 136349911810132) (lf 123705863954589) (lf 123705863954589)) (node (lf 1646665) (lf 8486484168583169130568) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7305703377987562766374) (lf 1941613) (lf 1941613)) (lf 3441009))) (node (node (node (lf 188423) (lf 123157517262944) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1008906383632629804) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 6493884492663606050824) (lf 132506252353681) (lf 132506252353681)) (lf 8121147495)) (node (node (lf 2214731789) (lf 125351036780568) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 1053947878135644224) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 53332690034775) (lf 6493920523659648335884) (lf 53332690034775) (lf 53332690034775)) (lf 3293463)) (node (node (lf 102814874558611) (lf 100067102130220) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115221553312) (lf 8855419042361449857082) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007335) (lf 999900282413105174) (lf 15504007335) (lf 15504007335)) (lf 3293521)) (node (node (lf 11208532131) (lf 94563771711528) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1053962166686400596) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 882806693846089776) (lf 15906676909) (lf 15906676909)) (lf 3539321))) (node (node (node (lf 79791760605864921497911300) (lf 109956800512007) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062946280693907596) (lf 8043645201829859950636) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308438262509879316) (lf 7453151213295266594824) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1007723)) (node (node (lf 11879587985) (lf 12214517784) (lf 11879587985) (lf 11879587985)) (node (lf 12349489316) (lf 131953610063956) (lf 12349489316) (lf 12349489316)) (node (lf 1585320401323032608) (lf 7453223273088327909388) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3260711)) (node (node (lf 720662262378037388) (lf 128655075541098) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235375299) (lf 981890277923520576) (lf 15235375299) (lf 15235375299)) (node (lf 16712081639) (lf 828753601639006240) (lf 16712081639) (lf 16712081639)) (lf 3162463)) (node (node (lf 15369347237) (lf 102260353220648) (lf 15369347237) (lf 15369347237)) (node (lf 1053962173398212746) (lf 1035947767908483158) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192058031) (lf 999913478834339920) (lf 132507192058031) (lf 132507192058031)) (lf 10470088728))))))
set_option maxRecDepth 524288 in
private def p28500 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29a7a9c6f103693d460738ece8283019c0a04f4f81e6029e04b80a69e9b0a2c075835705813bb677682389df306540308ef89c97142c7254f4b808e03c47234f498a8e0e6a784cf0906a53d1e3148f458a2211a27a1c50f0d2d0ef603583bc9e830efc7274f3f8bf21a82394c7850e513cf6325869e8e9f1cac3a74e69809639a2371c7e10dc5010604780e104be01040504f3b8132069c79a470d83be080a367c70d047502ee36780ba9e730f740434f37820610c406c4f35820610cc06c4eb380ba02ec02e8eb29e670d5c0da4f3181263b4a797c7370d651aae02e80950d563c7a796c06907ae15ac1dd4f1b86d63c6a75aceb501753a461478e909e57040c794474b8fc61d2a794c09b053603621ffc09d07fd1b2602e80bb0d921f84359807f000a3c5a169c2d301b13ade05d8eb70269100604e84009e4f01a414e80d89e4b0654048810d1da53c8e06282dc9e3f106c02e836b1e3d3c8602e8f1f878a0eb2366c0bb0d9a1adc03f46d38da602ea78ec05d029204d278dc59b07ed38d627b8e348d5301743544ef182923bc278cc6c901753c5e749820a9e133c2405d47cb8fd21f2c3234f158c6a0b72789c36f07313c4602e8221007601ea787c6b70e393c360a480e504460a243804f0b86ae0b1a760c4f708a53a7e0c480c101a617cc1a8861506aa0b72380c05d1d821e143808209001e001474f4ec180ba1aec36f8ec09d6b3ad41064f098d9e1c9e3db87269e0f18d416d4ea181763a840dd4ea5802a02ec75286a68e231e143884f0580ce06a409e4f038c5638da3a0c72b0e811b2e36580ba9e030cc4753c0bb1d4e054a71ac0bb08a638d43644eff80720174072807d0dab1b540944efd9dae06d277dc6b70d853be60868132846f0cc411b4ef7899211cc26f84a69d1301a47444ef5812608da779c34705620d6a778c05d01ca06340da81330db61bc2777c32106313bb605087110f0a1b1a775c0f504e60b5a397c7d70e5d3ba60f983049dcf0a7410a46758cea1a4c3ea87e90fcd1c1e3e187068cef195c23884cb0ced1ac6358876a9d130a7474447758fd21dd2772c3d708c91f5e3ec87d68da31b4405d4e6386420d8a3b2c7e90ec91c2e3858e6305813b8e0e283648dab1b543f186b49dc310d406c4edf84721c3605d8ea50e193b763f0870a9db7012c7334ed983b2154c10746fd8fa21bf276bc6f10d6f1f4435b4ecf80c2088c7674ed5829206d2769c05f01763adc09c4ed1820214440e74ecf807201ea360c7e30d813a3674682c29c57191c3498e2b0f913a5e29a86471d2e1e52762c09300c2076476282390df63b363f1870c9d6b3ad437e4eaf838a0d9a37cc0611d891ab6070825f05851aae3a080bb0d5a1b4a352c6f90e021a9435586b30e7e3aba39dc6cd01751aa605d86c90d9a1a9435486b30e763abe757807e9d9702ec1d686cd1d931f4439d4ec78e021e1439f4ec583b2082a761c36b09160ec2760c07b000604ca75fc04b1c853ac675880ba810701240414ebd813a10bc06c4ebb9d6e02ea75cceb301751b6e3e886da9d6f1b6c75ac7d10d993ace3678e5d02653ac636882c50e431aac3904eaf800e0eb236cc7e10db13a2e03d80bb1d161aca374c7b70dd13ab61e6839a9d373a6c37c4eab832604ca754c7e10df11b963f186e48e6f1f8439b4ea78dca3a963f186ca9d471bb40db4ea19d161bb236ec6dd0f6e1bfa74fc13300f63a7636c8e9b8fc21aca74cc1290dde1f8c36a4e978fe61f22728c09d1ca13a5635587008f531fa43d44e938e0202ec35586d09d2307641044e8f85823a3605d871b1d171f843644e8983be0852044c06501111f0630e86af8d5e1f02042c04d010905b604c816c9d0f17f434e41eb83d207ac32a467788fe1dac33b86b18d621f72742c65f0ce53a0e33183a7091d3a0617283008ecf1f643b34e7f8cca1a7273ec4ef1ce939ee3b187738fe61dca73cc48f0ec61db63f9876c9cef0cec19e82f3049939d616a82cd01b139ce0f782a3049906c615f81b106b539c6150824c9cdf19cc27d846b8fae1f643c6446188c203142354e6d8cb611bc23e4e6b803600bc1cc4e6980ca03ec0414e6780ca0fc40444e3386ee38ca732c09d086e0ddc2004e638fc21c6a730c0c501aa072a1dac06b0769397e39e8e5d8f6e1b7272dc55d0ace195272cc2e705fd395e06580d10065395632c853b03cb1a4c3cc87d90fd5078e0f181e50ca9394e03584370769394621c84009c9f19f424f4e4180ca04047204e4d823211ea725c4331c93068c2794e4780ca020a722c0f91c711dfe3f0877e83a3044c09741cd83a203040e64e4380ca39061f780869c7f142c71ec43308d138ee03280fb010d38e603283e9010d38de07f835d05b938d63f0875a9c67027421b83fa8a07140c34b45058346072c282869687c702741b88e32810b019407e83e3010938ce21783fa9c631a4c1ac87e70fd21cb2717c20103f600ca716c4cd0d020fd42e284a50d261dcc715c7f30fc938a60f3824a9c4f1a042e283f50b45389632b86750a6a388e3ea87978fd21e5a710c2610d261c5c3e187ec9c3f1a0426683f50955387626484a688ab115422d80d89c37195c33086769c33048c0b446798cae19e270bc99f0686264a70acb85068e2a6a709c4c90d02137c23984a49c23112470746738cae19ca707c3a70791) (q (ReplayFast.packedGroup 6 0x99445e8fed0bb61ebc45b8757082a0e3c44c4ffd85463fde0f0824c84cb13442df8ff11fee09947f9c095011e3fca132c5bf012a024c13288b70bae22ec2d187598bc61a72132c7590e3216fc04780931ff222ec2ec884b04ca3fee2ec884b068a21d4173869d0b520ce27fcc09501263faa7fbc4d10b7e025404787af0eae3fca132c26503ea20f27f8c4d11fe13fd633987d70f553fc67f885bf0cca22fc32e8095011e19cc3ea87530f523fb445e8ff3889a104a7f8c89f0cca22fc32e80911fe222ac77b8fef0eed3fc634b84d710553fbe3eb86729fdb025404985db0baa22dc45d8feb8a3216927f4c47109553f9e030873f1d923a5439d800b04153f9604a84270f253f8e04b80f301b13dce1b78f728f9315643d287c89fc3014c053435386620d4a797c3ad1e5e01fa72fc05f09161f9c72f81389fbf14942da4fdd89b2061a7edc03d07860eb47eccf2f00f93f5e14f862d086a184a7eac4b71c313e2e0508f8b036d3f4e07d8e39809a38e27e8c19902653f3e10182e906013e0e2eb8f829f9b0efc7b54fcb80a602a27acc3eb1d8538360818f068a5b14b47ac4e07894213ca2b8c571083e10a470245719c1a1074703456d8ada15c432a4fc98b9618727e3c52f0ca93f1604b81849f87044c782437b86f60de432a4fc181260a4478046cf81260a4419886ce9d373a6c1054fbf88620eda7dec3ef01153eee13b80a89f73180434d4fb783aa3c447dace9b04113ece17282fe9f6303ec7d7c3f101153c560818f149f5b107c3c94fab8a16073a1cfc0590a8e0e7a7d4c04f01513e9e305869a9f4b17542fc85b89f470a7c31582da9f43011c0534f9f8c6a1192319c6330d2d3e7613a86969f370a4c39d4f9981ae118a7cac0f500a23e527cbc5dd05013e5613980a89f2704bc08b82fe9f230da41d54f8f8bb20a027c6c13d005e0ed27c5c6c10ddd3e261b9839c9f0f10f41de4f85887a0eea7c1c51f0b753e06089813c9eff3b5c0db4f7d887a0ed2721c0fd1c853dee3b9878909f53de61f480889e27015c7894f7787ae0ed27bac43107693dce1e883b49e9f151c7a74f718862118a7b7c62f0d2d3db613c86969ed31e4c36986b30e823da27b5c67d09353da603f8007075539060238e409ecf122c09c4ea38f263a8a74cce99036d3d9637681b89ec70dbc1de4eed81ce0a1c049825b006e3bb27b0c04b1c8d3d7e1b483ac9ebb1ccc3494f5b807e02827a7c36f07a20e7279ccf1d0d2d3cde08e83009e4b1dcc252470b81ee02a21bac09304ae075c385437386ea0dcc32a4f21832e1e4a78ec05104f202a278dc67d06513c6607c8f178092391a786c7eb0f2213ea785c10108c53bfe1c4847c9db30f641dd4ec782923aaa762c3bf09393b0e33e8594863b013c0bb8f4e862b0c54326831c9d833b1c1d64e9f885a3a7a385c2870e153ad60308f169c3b018475a46ab88461aaa352c0630d4908de04982368fe7107c76047f185163c2a3f7c0951e351fb614a8f248fd3018c76c47e7884a3b0a3f1c10b1dfd1f860358f388fb301ac79b47d1831a3c723e1c18d1e191eee20e8f208f730a3c762407f80ba01fa03dc05d00f501f602e807c8103017404045a38cfe168a2d2c67f0b49168633f85a08b3f19fc2cf44ad8d0212b2254c6810951129634084a48a6f196429b45398cb214e2104c061041108e6049823882ab02440aa4159812205621d6c0630759028604780a08757018c1d543b180c60ec21d7c063075d055e0488156841f0184107420b80c2082a106c061041904e602f8138826b017c09a413780be04da099c05f0265120e32d84828903196c240447f8cb611fa11dc09304750fde04a83f689571a0425544a78d02129a3dbc6811c390cd6341833488fb196c23e453b8cb214ea299c6590a6514d632c85348107019c04147a38fb21e8a3b8c7d90ee11e663ec87988f631fa43f347538fd21d4a38ac7e90e291b5e3e886d68f271f8478c47498fc21ec239ac7e10e911cce39a87328e471cd439147198e6a1c62384c7350e111e463c987908ef71e4c3bd476b8f261daa3abc7930ead1d1e3c987468f5b1f0c3d647a58f861e923aac7c30ea91d163e187448f371f0c3cd46a78fe61a9a3d3c7f30f4d1cae39587ba8f0f1cac3c347618e561d823c2c7850f711bde3c286f68f071edc3c146f38f6e1bca00ac7e300291a4e3f886928fd71fbc34947e78fce1a4a3f2c7e50d251f3e3f686928f9b1fac34946478f9e191a3e4c7cd0c8d1a9e3e48646802b1a9c00a4efd81ca017477e434d86620654148834c9d2301847484eab821a017c75541538316054a796c4311e593b9e0348ee69def1a0477b4e73813639ca738c09b1ce138fe0808e3e87f702741fd40ad812e02b2054c09701510856034821487fb02741fe421d80d2087210cc0690431085e0348216843701a410d42538136094a125c09b0495093604d824c849f026c1274e29813638a2128c09b04a10ede03583b68287019c0a1408b80ca022a055c097015504f6033813c810f01940434e19813238620b4c09902d1059e04c816682d702640b543b980d60ee21ddc06b0775394e1bb8e529c77012c71d4ebf81fa3afa722c04d1c891c2e38582389dfb3bf403d41538122042c0a94f598a5600ca7abc113027f019c09f4ecf8072039c36a8ece8e2f1f0c38b4f55809e) (ReplayFast.packedGroup 6 0x145c2e48533071e214a38bc27f02fe3a6c6fd907f0f3a1dac3c885910926214c42f8717104937ee83d817e9beb37d466083c31bf542c66508dc307863712437d07f10dd3a6e0bf907f20f6163a426ce9b00fd05fe0bf884ca15f100c6e14e878cd63a1a856c079196d428e0fa853aa1171994839c4dd0d3d36ae2e2908a99f7112c30d4cf78c4a1a6a439c09d0132135c260485b90b633ec2018cf690b710142048d6690af0dac75248338c5211a2262c029042905fe851868304fe027404c887310920d1483990ad10be20cc42d88530cb6133c3f5876b10ae05fc74b84dd024e1314329830082ff1a0c8398345099e196c3f5876b012e02642378dab035611fc093817f104936ae81784fc9067217c42b84df0942032c06384f31092032405e80190052125c2c4858b10660b6c101886310de07d415a8daaa15b424c41250a3a1462092844c345211142ae2f186a0a153190c18381270901429e32390a58ed611f2851d093214519d62698674a14719c424c508f8bb61a5a38bc4cf012e026438b81ab030605fc26b908e8e2f133c04e809709fe13f426e90a309ae216c238871708f9428e267809d012e02640c284c1211f049c84750a18a2e155a84fc7b10faa19e284ec5250c0a16f238bc40f0806341a13fc71704fe2122844c683212d09fe13f8824a0f7025c04d85df20f541fe04b809b05a241fa13fd08905fa025c04d809902fe06141ae869504fd1c5e38b884ca127025c04c9092a12b135484a509b8f0a1b4284cc2a706c91c5e19388730e2e209284bc6570ce9425604e809909d6130238bc09701321c5c849c4d9038a060a38bc3450d06195c04b80990ba6424c429871702fe06ac42f87eb0f9a1e443eb84fd0ce6137432e869e8e2f1a0c09386570fd61f343b58716a127134c2688896a1230fd4252508f88fe11c442d508d88e211fa845c51904620fd42d25089812e026c04c827b05020d74843c695030542162ad8654a1071abc30d50818bb21a5a83fc5dd04fd1f063e087cea0fb1f3c3cd8532a0f707fc14050798f9e1abc30f50778a3214d283ac7d70cf141ce04e809b0b8e17444358f8310c541c6358847ea0df009c0638142905720ac3e64ff99ff211f2836c5f90c6d41ae3cb87b10c7e14d2834c2a103ce085a833ce9d0265419614e905aa0c728ac1c58a1883df07b40f78654a0c3384c26f905f8eea1e2c27e505d81260a1c368505b83be085a82cc095084a1e4a82bc295033a1cea82ac0f504d202a2829c5990499414607f904f83460362826c43f0775412e31a843108c9412614d8267208f07841255045805e04ba821c5c92029410628c8e24a07f146429c503d80b23e2281dc4050806339281cc61d206f1abc3ed4fd99fb20eaa81ac10101e633aa819c72b0e2540c677d80a0a05f1e443f5502d8b3617c2815c6150be540a6084810d19a9409e090816ca04b005435a4eb780be3ada811c05900654086293901f8cde195280ec28703ae095c11c501b834a046c0a15009886e402275dc18d1d7604da16fc27701ea02a216cc2df01860b6280cc36302f21a5a80bc2ed0671405628b85349d2f11bc23f468b8d1e1a2c34485171d2d404e08a8166a0230c8c18c500f864e0d9a805c5d50d2d40261bb83b687431e643d54397872e007c1d050078f9e1abc311500186e20e627fdc6510a953fe63b587ea9fe7132427e4ff18eca1e5c299864308f93fb60ff8304917b0b9c18248bb8fca1e9c2d148b78f9e1eb42d248b185ca0c0a455c245067d227e28f85b4913307141b1487589ae212e0b184be88d711ac339483d8eee20ae3b3847e8ffb1f5433947538f161e343b287178fae11fc31e8672895b148c290803284cb18ec339415d89aa1a5a046c7530d2e0574347808d0ef21eb43bb87d704ca22dc7fc88bb20123fea132c15d0d1e099404687790f5a1ddc3eb80950126175c45d85a50c76401c34e415d8ea6057445e808d0ef21eb441588bb0b823fe445b86970bbe1c5c425426584ca22c4256808d0ef21eb40ae88bd0bc61ff445d882b0d2e3fec2d485d90c9a0ce4425834510e920ae0ae88bd0b961a5c38b85d910951c5e04687790e2e023c0498263056a20f23fec095012617042d142d385960b4a0aec15d0ea7099445884ad89b220aa0aec08d113e1de2046c265116212b479e875304ca22c42568ff10ffa02340488095113220ac7f488ab097e057422f86a09fd3132c7f4445f8c06180406c81c308be144a45fc60301b1070e0e181bf01b1227e3d686970b7e3fb23a9c8bf0ea512b6048809509ba13ac455889f08e612b245fc4d311311d4e13288b11fe23fcc45584eb0ea63cf425e4753917a226413288b109d6402c3a990010d351d4e2e58095011e197433288bf0ce61f543a98415071e22dc806c5d70d2d402e45e85cb012a024c45d86a10bc6168c3d587d70d3e402632e90078cca19cc45f50018b4e1a5a7f9c091012a3fca7f8c091012a131c26a900084cb09947f885cb0b8a22f445d90058bf21a72801c2d106c9104e12285b684cb099420984c70d2d40064558ff39fd22262446c6930c7219ca209c2650d2e024404a808f1056135c7f98899115622f47f487790eaa104c20a8449071e22342c388b69fe7024404a84d7113222ac7f48ff30eaa1de27ffc2e706711ebe168863684cb025404785bf09a2))) (q (q (ReplayFast.packedGroup 6 0x3312636c0cf004631b41268c6f8baa175c2cb4c6d8bbe17742cb4c6b821e01947e68cbc988331046674c4382c6436a620c40918d130e6087853780ca01ac7e68cb8874b132c846410fa23e043c76283a50a6d30de17e8db4902b034405f85518c5e11921d2c3c3078e0e0c1df80d1017e154428683a48aa301ac0348067225638246e98d6b0a12367417e80e5029206342a88db48a6f447c762810f102a141c1df806b004a005c29b8399221237c229bc10f223e3b1440a85070a1230dc29b80e5077e01ac034806705fa207c62083c51ac6373c61c8db09883039403480671ace37446d98c39831a154261bc3bf00d6009400b83991b2e0f146cc4815877e009400b8815186e0f141cc8e030a22366a61bc06b004a005c1cc8e00902b14dc035806900ce039440a8df91baa35b40c682fd0aa236da40ac537077e0f1440a88b98a1a229606880bf0749207e012801707312056072806900ce380c6b88dd7031a449c6dc85519efe3c4229bc3bf004a005c1cc806b00ce14dc1e28e011ac6142489245378a6e380c6b385090292366229bc5070a2235a40a48d9a890f37c42838df283b7177434b410f83b6043c035806518fa3b1424341db821e01ac0328c7d03b634f469f80671a1e142468b814900d6019463e8c7b00d234a41df8025002e0e6c2a391211a41076e035810f1a7e141c0ed43a59ede11920edcec5021e01940358c7d00d234a41df80d1017e11a431a85371a5d043e0878ec5077e076c87a83a48a6f088c41d43a5877e0f0c1e283a51a71121e40a807910750e960128017074a3d2469143a580d234ac110883a83b70efc08783c3078a019c0ed85071a6619f42848d1901ca43dc6208c4300d234ac0338d1100b620443fa881f074e121c24683a50ce61f4c0888537052a34d20edc0671a86344c69d85111a36034405f8025002e11941cd857921dd043e0328c83077e4474032806918e6019c6358c7701a2016c2848c6f031a141c6408c7b083a0f04076867d021e0e9c243848d03b6154429b8095012231fc63685558972431a2a8c06500d231cc14a8c788a6f063436881dd9d2a083a0edc06518ee19f461c806918e630dc0ea81dd022231c43ca87d30a8e14dc33988b8822307740ed86a6821f019461c806918e6019c6358c3700b61fec4529141052a1cec7698ec90022043c08883b10aaa154489f514180ca31e289fc6730d4e1f4a89ec73d1d92397439d8009026944ee1df90f49d8b13d46ff84f51d8944e63c285f2a26f14642e18534a26b165c2ca851d0a9544ce06780bf0c62165c2ef82daa2631d2c37d512f8a2e14ca380c2950e0144b66ac81491b1944ae6fb9129878637c2893c025002e3d22876d0eb21d944960a48d96a24701ac0338d47028e345a890c2211005447e1df911d9bfe127a88dc0d1004a445a88cc5530be5445e2ea83fc99830a5c1448cc10c5632ba88ac399196d444e8848cb8a04b409403e5111899e13f2887c013000a3cba851c5d1214544361688366a21743944034dff9fb637fa69bc065196d31ee0358c7b078a0f1c69b4c7b80d6019463e83c118f5345603380651a2937fe6ff84970b1621b4226885ca2130f141e38deca20f05dc882c40f1a01440e2ef86969fb719a419190e69b7f0da47ed4da180d601a40328ca51b4208946df51019e1e0b0a68acd0d1a2a31dc033806521ff05146424d1580ce34340328c929a1b34540a4814b1a19345668a81471a8943f610786dd027143ee0a38d5c9b2705246c94d1b828e052468d50f989ae058c0c050f78292052c6884dff8cfa37fa87ac0bf01a2118a879c26705ad43c626b86969bff034406780cd017e01a403284970b160f941f58df11bfe372465e90e509e620bc11182211bc636bc16d827304ea342434b84af081237f2877c81b10160e9c40850ed80d201946508dbd044a367a875c22304423692874c5df03fe3fec17f50e780d2019c172831a9067034405f8832a1cb01a40338314a1c71ae439e83c50756001c03e50e185123ad286fc6a50415437612990db85da0cea86cc1a50279435e0ea90d5852e082a15cc04705713de60268f78a1a7395c1db50d1887e0eda867c5250b7943362b5905aa197035406281cea1930a840f3826b1ce2175416d50c786e20fea862c66d0d39430e14680e10e7543062518158a17f064c0868138a17b017c0cd86d0a1770dfc32a509b897238ca15ec28f041d0ae607880868567018c2a980950b3607641598eb504161ee438182b90e5617ba159c2b304721c4c766872b0d960af42f742b3856a0acc84d85eea173060c7ee811502d9303e21d85ad06fe0ff2601c4cd09a62f82450c6610cba22846018c0d89d61a7a5c5c1c310dd228e3e787ad0b3d2286330863d0cba197c4508b8b181a2c3432b869f0d3a13742f1860511462d5c1768c0f06720cec116814d1c3e389c85bc7ad0ef1398e09e831e9147303c1a18e2c91432c34606886709e21a7430884ef1146228406c81c71cc542d6034821700520362859c7d50f2e14ca83fc5fd1f5319ac34d48638b9e218a74dc049011138ae1c68dfb8a3214ca437c4d90a25219e336869e90c70e2c299485f8d2a060c7d481808eaf1d5c3ce48538bca146c2cf468b87260e54019464788de38ac323868b0ed607cc74b8825824e0c1a38bc17f10de219c6fd88630e2e) (ReplayFast.packedGroup 6 0x3f3402d47f9899611c423e47f58cfa165a398d02f09fd1be62838e068d8712e40b44487831a03ac75b410f9dea1c4482e40e189fe1e44398405b81c2049c02d8d1500ca043c1df8067090e32141e28cc521f5121e070805b028e121c03280e1024e016c68a810f077e34dc1e08cc51979121e0708825002e0efc0128f4880b7019424383bf00b632f408783c1103e32da02dc06500ce121c6428c7f0d861b7c3708e5d0f0a1be464987f5031a016c27a8507190232fa02dc06500ce32140c6810f00d232841df80d1017e01ac02d84691066330431a8df5195e10ac07580ba8df3043c032806919420efc06880bf00d6144423488330c2a33046fa842b22311b0e1df80d1017e0acc0328487021e03840338c8502120efc649818d026a122c88e806500ce121c642810f1022122c2838cbe8ae318c434b4487890e01dc4014487821e0f141df806b00d2121c2b8912b1b923c448938dae8ae30384243810f07860efc06880cf017e01a42b88dc31e223d446d68ddf1e0e18d413a858d996211a22b8c0e10072121c03d83bf004a005c2b88f4921d915c606880bf1f3d121e63f84868a6f066c2458134890f1acc36c810f078a0f0c07080671be2356408485370a22121c6c6848b0fa114de08783c300d2370c1e28df10d761c8435987491d520efc06880cf017e01ac032802308d220cc30a86351bea377c2158553051a088c16186f90bde09548298dda821f3f3429b80e100ce01ac6ad814702120efc0878cc51bee03a42b885091bf2066c20f806700d6356c0348dc500b60c546f582950ff23ae22b8cfcd00d60efc0878067198a37dc0348449062a2172270c2b7068e0d6a159c51108c5043e29b80e100d601a40878d8f1b020acc6c384e10ae209dc1398d7b044202fc00b80a700d60efc068869709b2118c41d84491b3915c605f80170151139e34b863105b513860358127224600e467e80dd09c21b0c0508255019e02fc16b8321100d138603580671a8e042409391230db63f446ca42b381c2043c29b806b00ce351c0848127224601a47678d80821f14dc1df806b00ce043c27382b3031a35ac1e38570856714dc070814b077e01ac03480670566374c6b58de71ea2088c14487f709c10ace29b80e10296039401c83bf00d601a41e38449036e1bc435b807b056616347a891271b9d163603591271bc9139e27384490a6e0f1c070814b01ca00e41df858d0212063474c458d80d6019c2b8c025002e0e646b144e789ce043c29b80e100d6019c6fb8d6b021215c41aa8ef08ae30efc06780bf05ae0b742ee867d0aa3163434b44e78a6e03840a587fe89c30634084814b01ca016c35986b90db21e4c37987d1036e13d4270911c821f0efc06880bf021e118a159cc6300d636841108da6821f043c1df850d1871043e29b80e10296049c7ee87fe81c3038489d855118fe01ac032810f197232dc1e08cbc821f3d04070c55118fe043c03580650ae2205464580e11986325c63e8511199a0c742078c6481c331e41df806700ca03846438c950336144434b82b3198d0386070851118f20efc45240e1878210a463c84f5019e019402d88b9186e32640cd848b0d2e0c746348ca31966139c0704ca38c6238da070c08f051203843694c8b902a154463f806b00ca32e465b8c930782144465e4c8180ca01ac65c8067190a122c21484e6914b1374452851298f7034405f84649873034405f8c3908c9205608784dd035631fc2a88c790d2e0efc40a4c798042005c28684d9025e22e261bc06700ca321c1e08c8a9173019463d8c80902b1a5440a85128ff740dc30d45718aa231fc1df806b00d201946528ca3078222e46534551877e01ac03487fb195a0f1c2a88dc51a52374c33e8c37114915462a8857118f232c6286869698f303442b880bf077e118a2b8c551195a0f1c3fd806b1bee34f417e8db5044215c261bc021002e04bc2c6c4d9093d15c6033806b1ad6200c0a48d9d0d2e143c63c4551995a0f1c3fd83bf00d615442c6857103aa205461b458d80d6205469e4551995a0f1c63f83bf01a202fc0358551225515c665683c70ff6043c26e83bf01a201ac03380250cfa44cc40a8d6b1bce066c0738223196216343fb85970a9a43842eb842507fa15c2662c51121e932c606780bf00d6005c011862f0baa1774312911b1961163606880cf017e01ac0128017004616342eb85df08ca0ff43098cb1849a02a47028e0b1bba32c46854cad8ff631fc1df8cac9963166c7764cad80d63dac6f64c838fb619e23fdc3bf1ed60f141e18c7f077e034405f806b00ce44ac6ac87fb08c605242888d8c8ff70f141e18c7f021e0efc06880bf00d601a4033912b1ab2370c23287fb0c6a377a3c3c171014d139e3c384e698ff0efc40f4c79819a02fc0bc81ca8ff710a402d819b09161fec073822305121e4c75b86b3000601ea637c28f0df131b61108fb698c70a9c1118da09873005c0ed870a821f447c1df88b9021e0efc0328025002e30e46318cd107820e646644c6b819e02fc16e4c63a23e043c61c83bf0a12140463583c100ca009400b8c6d18c64452636c06900ca009400b83991945318e03380650d2e207c6438c95031a0ace33e841d00ca31b4656828f18de318c2cb8625223618c46658cc5056632c2631c0d1017e019401280170bbe02a41fe8c63080a)) (q (ReplayFast.packedGroup 6 0x2e9623883f5089a422c7bd4a0d8d020fd42268fb70e6228325c2c3f5089a37a255fc681185a407c55f8bf915362e1470a908d07ea24fc16c8a2f03660ac47798c531eb92afe3408c2d227e2afc8998ba4a27f398c5338e63185a44ee340913315c11efe7f787bf0c3541e681b862297270adc1a3907895530adc15a8a0e928b2aa452189451c362e4a899c65b224d44ae32d8b9d1562449e1a387e50ee6446c8714f7b89923dec252511f98a6447c62a4e1b868e06cc70d8692a24b10e41ff5123856a1872890c471099619e465987d50fb61d94383847f0ff2049c1e3830503e608aa88fc42f07fd447622682b51965446e0a68ca697370d1c8034aaf85ce0c9c17f8301067615140ba86968f830adc3e045238b0a2e6c55783470a4544661918e80a22b04b410083048f8b1e443e24e1f87ea387c254864309ba167c87dc5e31c1130961c48e0a94970adc30e45238a462abc6128a4b056a1624803844b178d43de15b82b5142143d621c83fca1df0e2473650df8bc61a6a715c1e11fd51ede340901f21b605340ad90df185a1fac3bd87b709ba373e79e8dce916f146c45b86a7045a38aa6f5c4dd1bd5407e269901e8f6f11c43db50c1a182305c70f8c26a1db06040c280f30151438e2388e1ea1c30074018839898271a0433f8c12a1bf219c862860109e5407e26884cd17b9147628e901ea09713445d545238b8a174c55745218a46148482550d98d0219fc5ef50d58cbe2bea861c2b504c10d661588358a183305c2388beca17711bc7054d9d899636727dcc02d08f63ee285cc0990675429609e83149def3bdc26f8f7aa11b0ffc21c843b1c1141d628d85e50b41415e14d80f505b50cf619d833d01360bd2829c09901360cf2825c2f50066057c19d4fd5a1b6057c86d8fd502b604f281fc0c509e50bd617982f500653f1604c8fc4a063073c0c14e77867a0cec04d864d1ced40be06b80c505b537b66f6869e9ff31a0433f8c1e9feb1a0433f8b12911b1f7c4464feb8536093273bce77067a0a8c34e4fe98cc22c127eac2ed0cda3d4418f4dcf85da373c33683391a4619527e6c7e50ee6387a7e0c37107f93ee617985230ca93ede26f8f7b1c2530b62e28c2c9f43171c2e08a669cc719a41768339067622e40ad815f1cc539ce3408e729f3f178c30e4c2d8b96174c55d4ab5985a17342e48ab4985b30b42e88aba9f1711cc25245298cde14a432a4f5191720ce2398c3470e613d3622484fa9e9337241118cbc9e8311cc54947af8bba1eba788c2ed06813c1e2e887b09d3b132c74e4f039d9e37ea778c46f1ddb0e3469f8ecfa14a1e72762c4711d7711bc6024e9d871e367274cc5cf071e382a73dc14d045a0cfa739c4711c1539c61c78ff09cbf0d1c3f54e2b85c20cfa68bcce7091633b2425c6951a2e212c21d86a09c5308b46e84df39be61e72712c5170cbe3892398c1b30e61386e3998ef29c17196c7fc4e098cca1a6a451c5e3114502b602880ac9a27135c6894e0786fa42ea702c57f0b162f22701c799192d38062e785d3156937e6236847e9beb134c26889b69be71dac2414ded8c9a0cea45bc5c5116d3346668869e9bd705342544de780b622226f2c67f0a32170c6eec1e50a69375e33f85190b86228a333c6670aed11ae23584fc9bab1eb46e84dd3829a060a6e8c5c31fd5373e33686a29b731dac3ce4db588760a8c6da44aba16e12aa6dbc66b0aed36d61298031080136ce32f8ff510a536c67098e7b1a5d1eae2d290750f5536be3d487bd0c3522de28d88b69b5b040c16e4da79c9a19526d0c6651f7136762388fe91cf611f2397c72f0ce5155e1d385568c8b0e3473643358c8a0cd26cdc05f1d7522de33f88b69b2f19646c04d958cc23fba6c7c1e70542094a6c3c6650d3d360633f85c30a3222da45dc67f117535ee26c90b89ae3037c7c54d6d832a3f02367c1950d9d30de21d8c369ad703a48714d69811e430a6b1c06120ad351e0cd8e5e86a70a441a946ab81d21aaa64bc5c3192d350e0cb90c09a7f170c7154d3d8206412a11bc291046d1fce07687f28fe303ac3f847ef88461fba3f4c2930fd11f9e03187e68fc7052c3f14d1989ae3462662c1e9198931f602c8c7c8d87069c3614d3b853e3c0a69cc1a1027934de2e1903e9a6b046c86c48538b82214a697c4cf1d2d34ae07b8fba913f175c44f481f8abe207a694c1a71fa9348e2d78e729a430a847144d118b5609c46888d210151212e1ff83fd00620df442582509a43007400f824d01ae0ff268dc553193134660b184c09a2f1a54689c163097e194c19f4d1181860314126803107f9343e21e8f7299fb113427d4cd18c9a0ce2358c6b11c35333e0e2886e999b077c10a4ccb85da0c5a664c1f50ba24052663c29d0435331618482189987077c10c4cc18b9214ca659c623206e19e2656ce9d00f9329e173833a994b095c7a64ca388760a8c2d886129933443c86f42bd83b20af24ccc9890686266264bc38f207d32562e585c50b9e30b2645c38f17e5229601b88a4990f0fb415c4c8183aa0a541044c7f81e23e8263ec26718f3151c634c1e104053196294803298c70dbc7ba4c398ac6434261bc5b107f922e60f38e70914b0374818807a906703e47d7482589b2076a40fc6490c9e07ac40ac29d042d20462e785329007197c28b90b30ce51ffe2a990d480b7) (ReplayFast.packedGroup 6 0xca55cc03104052ad652085349567137486f4aaf8b864102556cb95068e2aaa520c79b190525061c789411482120a554c6731ce21f52552c5e10d2d2a6654c8678821f0a1c0874aa181de185c1468e8c9283196433f89409533388c83b40e181c21262546c3291cb12a163b587f88f2b3c943ca48ef971223bc1c7846f1d9e325a541c2ed1ea2332a540c7970f7a2e3430e4a7f9b0e28342794a7d8f32410a53dc163067529463a3879c948b132482f8e129483049c7744a3d85761872518cab50b82171c2e18ab6942f049c74b45a18a321682507c67f03ca37ea506ce7f0882361a505c43909e5253685b859e929700c423d49459cfe0a8c7ff49419c061f3249ac79d0e8e0f2a45dc65907ea1a043f28d811cf622ea494c3f5071e1fe46ce8769029a1eb4714833e81c3038424b49238cb20d1c3e68de50f3207d48318dfa91eb145c55c48f3871e42ea478c38f1ce505d62e28e0081c303842c5817491df29fc0fa8a0e8ea70dec1de417585ce178434b8ca702ea0c143a98ffe91771dcc3d38e1e91530e3c3fc88a79b7214ea3dbc38f1e051d4e0f08e7f05460932396c0311f7103860708163194d187e33f85c71cbd168e32b909e81c30384173833b02b6423c0ba830503f63ffc291824c8a43178c26e8e0881c30b9c2d1852101c23f5458e40e18a42304c0708c2d203e0cac30f8a97112222545f58b810e5a28a230fc52118260384616901f0656187c55288a9114e30545c78a3d0e5b195c1a387b10f7a1cb415b8ef3200e1874718818f084203b42f48f088c3f0fd480f80e10a42304c30f82e7185a1d4c54089e305764484546857d1b662ab23a9cc130cae43dc8938a1105ce44845ba83f51b6615f45cc461f8cae0b9c6168ab1173a0d1c3f2877321c6053419d452185ce14842d1ce7702b63ffc291824d00620784182816f06ca0b6c06288f28a47035c15188ee8a43038432b8c2d203e148429185a321b22a6430f8b828b47168c5c8844d0e6229022d1c5a31506113439889e68b47168c88e8a128b471a0432b901f068e1f343db8fef0cc22c2a291c657183a2fd455d8ba1068e1edc597452181c230b480f867f0a42148c2d1461f856e11345cd45a3889a168c53f873113c1168e2268aa90b46447450745238a420384616901f0a46113430f8a7b13ba1cc615d8cb28c3f285c30f911d1415187e226867f0b47195c5cd45238a42038480f852307ea11c42268f7b09ba373c7db8a7d07ea11347db82e711e219c40d9832909fe0c0409387528a470384290901f185a148c2d1911d11a5168e80f8c2d089a038433f86571749148e32b911d1419148633f80e10cae30b480f89450cfe038432b8c2d203e148470a83f50fca1dcc7098bd88a43407c1fa852111ee2a140d9906115411486616901f1faa44ea070c0e10a4239dc557814d1ffe30a46138c17218208b41fa87790f5a389c42985e3125a308a290c0e11826407c2d1852117d2196c2914521982630b480f8521147a2a945ee8c15171e0ad432d83470d261c647ff8e7f045a178c1318b93080a22ea2d1cc13185a407c5598bed173e196c1a387e50ee6446c860452198260b9c88a90b9185a407c332908d05b2168c3988893152e2e042908a1707ea0d1c32a8c5308da187a398ce6314be398c56c84710cb60d1c30fd08b1c59168e8958bea81c3407c2d1861f183e2a9c60e8aaf089a250c5208b9103660384779461f8b460b9c616901f0e6239dc5578a4502b63ffc5558c21056a113430f836505360b6c12680c5006223ce47786130cd63ee2477c4f30d41187e0d5816f09fe0c143c781fb0d5e093430f82a30bca1a743358c1a8e6319fc2d18c2d203e1cc45558be318422e54226865b17491cc6616901f05b223bc3988a95144e24d44948b7e8e63196c80f8c2d11de113439889231eba23ca398d01f185a23bc226873114fe252c4f04731a03e30b4477844d1cc61cc456b48ef928a196c5f045a3a03e168c4778e77155e053461a844d1dee3042477c681185a23bc61a8bf7157a2e8c226894d0e63196c39848ef8d0230b473182d911de23d454c8a2d127a2e0c494ca17089a06cc70d8c491462315247ac44d0cb61a04616894111ea3d744944941985a250454189e7129706cc15d84ff0f1e1abc5c6861e9283196c340873115bd23be5fa8abb1742252c528865b1c35168e616901f11de3f5473b814d1ffe08b45578941155e3ffc1168e77029a0fd422685a31f6e2f6a2d1c3f521c61de43d688530b46178c34e866b165925061fa894117f242dc87149418b4a168c28d85e3186624b6335869c91df2afc4968941153a29ec84683f511de0b644ee81b3057636245c28a318202073c06a8466928324b455f901f146225043408c2d211a247c16c8a1707ea11346298f5d97262e362f18e7e946324b455f8681203e2e345c382b707ea11345c38c2d14620b6488f8e1a971b30b480f908d05b2285c34083f5089a314c7db873116f9285e15b82b5141524b655f901f142e24b41fa844d1f6e23c2496ca17157e407c5c6892c9bd308b47ff492d925a113432d8681185a2e9615b8b9a971b11c432d8c2d203e1a041fa844d1ef63edc26e89211c12178c5c94a17957e407c5d28a1707ea11347db8aa2942f30b45c6865b0d0211343988a16971b196c3408c2d1c360fd42268fb71719)))) (q (q (q (ReplayFast.packedGroup 6 0x34e26b3c2991d3d0bce17983389653017c75c4b1380be44f2585c18d180921ae1e3803d00f91f4637f86b900f600141054777829235ac1e28e5d0fa200440018fd88e8b196478346b18cb241aa167c2cf05920362196c86b0d22373c196876f16261d14598897f09b221bc26e8b0b0cc211cc57e8fef0eee129c0a686b090d7383c43546b18302049c358847e90d7373c196876f16262c2c7fa87451662195c34b85bf1b2a13343e6476f89aa36023a2c32d1b9e1d14437897e8e8b359c56f832d0e8a124c5778afd161611bc6f5876f0e0a241c6e7886b10d2137427884ef1d06036459489f500f227d419383670af60a9c1678b23045607d45324d67865a124c5778afd161611bc6f58743120e373c707851309e2050471483470d2e29940ed85df165e0e5c22583891ace36640a483ca9c532bf41968dcf1c1e144c2758b1309262bbc1c48697099616fc7394e0f89b225fa3fdc0571cd604ba3a2ce7f0c222ca46c38b0b09d62c4c23984dd065a124c5778afd1bd61dbc741432d888a2c2c196845915de38a42fe8b2915fa0e2470987690e8a383a024c049010d0cb61968b2f0b9611142f18e7709262cc47318b290ff63a12731c66b0c22398a73bc5e3165e172c585844515de2bf470990830ed1398e435886908aa397e278869e9c53141c350432d865a153e2838e08891f1cac2fa432d8d3a11145978b310b962c2c33086730fb61abc30d87d30eda1f543ba86570c9a19ac59486a109ba13ac5898ff508e6133424784a70f62153c0a686a706760cb45674e238cd6184434e4e1fa0f219ca70acfd70d41384e26990ee9c07015c1cc4e0185d60c026f5cdcf0eca37ac28984eb16260e243fc4deb898e3bfa6e7cdcf1bcb142434f4dd182023b826e7cdcf15be143c3358b290cca2cc46e88b2f03b629940d58e850fbe1ccc77989f49ba319945988dcf15be19ac594865d0a1e06ac33987df0e66138453286970b7e177c5918803071e2bf245fc601117d373e0e2897e9b530d846d1c29f20a1367634e829f1dc536260e383649b0313ac2894d198b8a172c61a4d0d85060a041648252999701340444c298132025c61441258c9619340924cb381e202a264fc4cd09a62dfa35ac6e50d6915ce2b98654992f07147ee4c9389a6412a641c19f02d931de178816c85970a0414182cb04a52f661008bd898cb0b9481042618462098262acd0d192643fc63b4c5389923eda624c5f70b6d30ce67f8da904b6368a614c0bd018e40c2608c09d1821309e05e80c905ad2aee0b08aba98470a6c1274c1d81ae3072610c29b0495307606282d6982f07841284c1385ce0c02608c37100653016084813497e70b441414bdf8b3608e25edc37d07f50d661a3835897072e0c75d8be297b338bc5cf8bd885df19bc177865497b304ac1804bd7807201f25c7cb8f193e43ac6cf431b86362e9608f8654974716ec2fd824a974304ac0194b9f85d20bac01942ef85de2e7a5c9c0530e152e3e5c98b8e973f0bc40194b9d8866118a5cdc2a5042d2e6631e847c972b0c1c18282e506512e4e112821f19412e460ff8282971f36f48758cae96ab11bc5aa4b878cd22e1a08bc117023219525c3c2f1062d2df626b84bc965b07643674aad88962ab256bc1c301b202946bd4abb88f212fa556c5cb200d2a9e2e59096954b0a7c16e46758cae19d24a0c47707f924a60b184c291e30dbc1dc46338a32167a30fc2e70c3e18cc552487b88de28ca319c0e12126071426c815b06720d941668633049a333c0118e7c8c3f0b9c30f484b89a639ca30fcaa510f6212c07084d91faa1a5c2df8aa7155a187c5898a6509960d1c478461f9252136434b85bf14ba134c32c83471282187a556c0e11faa212c86c8afd09b21a5c2df8af514b6133432c83470c3e1f343e7877b0fae1eb41fa8e851ba22bec116907f1bd60cfa553cfd515aa2b7c7ea884b12522b5a552c0e109b22a92509c32905fd21ee173887a8aaf17942ab492381c223ce26c869691770c9c1b1487b909621ec45d88ef899a134c5f148bb909613342698e6315e9056e0ad833a90f7038485c84d910f6071473b836502b60ce414d824d00461a5c2f086271cea22de27786a090f705d4425887b0cca22ec5c18a13109619947fc866b0cba19644918929170e2fcc1a383f515761f940a688b691771994479487b91de21ec45d8a13953a24a455e48bb91de21ec5c1868102ea22ec491cbf717262e8a45dc8ef10f605d432c892917062e1c1a38b2d067521ee731887b14ca398c4948a5a90f721ec45d847108e62f5a45dce630d0205d457e838f1c1611f41a3876914261e6c851487b82ea21ec238847316fa0d1c45d487b81c2136434b85e10676056c0a68e6302ea42e432c89291246137422f887b068e2aea491c4a70ef6187c56a48ef82ea212c47788f3955a3fe45f188f3180923be425817511de2a9c54a8a9f08de1eda477c84b01c2124c5c788ef180211bc5ef48ef909605d4320865911de0d1c30f892312831dac4a04b8f81c2124c731884b1fea05d44258b8f17222f7c5c9c38f068e382a5c7c84b11de196430f876b068e05d44a0892291df23bc5bf445f89b2117c34d4b8588e23d025c1c47108e62f6a425c0e109b213ac68c884b0d2d2cb60a68aba957f167c85b84a8957719fc2668fcc8a4f149c63245298a52) (ReplayFast.packedGroup 6 0xa241468cdd19b63f5c67751558782339402683bf01114546062843b19d238e481d513f8ea2337c0778225007601fc3598ea9227e336c14481d5041144fe3a88cdf01de089401d807f0d7a1d8435d87210d661cdc20c91510a9a454c6778441087633b467480951bf6122c6698d3519aa338c0ca913ea2a7337c11280ef051a185c83482c304ae33728a8c41901de3c7c674843b19de185c12cc25908a5453e07c903518b21d44112803b0f6545360f481e70671452e0a18cd2a293077c0f48304a19f38dc670505d86ba3382819c36919c91ece074807e8ea30f141e08c591c8a3392259c2a3087616c465183fd07fe00c425981db04991d268a18cdb03be03bc3a4875b0f663b243c2842b00c60f1422982590a9a41a466e905d19c60664669821909c70c2c6704259878a10ac3dd8f1f075e096467484e30ea233b2389c59b203a1c4c395902c84730a4c11c90330bdd0b5e14d82d70ca6099c18243d387a6433a8a3c18f19c5451610f822319b231648a18ebf19d5450e7e990859db631627e9c0ef052e088c7cbc3c51a353b062f7859907f921360ce819519da12e466a47558002002c4264751883a1d543d98ec9075a0da43a88ce48eab0a3430b841d0be51d467ec84b9082b33540ca8ce284b30034146861701de107403186d30ec21cac22982590be10db68348cdc84b313441b5836906da004c00680ef083a018c61e8c3f0b8a10543a887550f4e1f3c2d282591d620d0c0874d0b9f2e0efc7e98ce507ba0fbc6738d0b0aa60da476087e884e709cc5c945618ac2421289ac57d0bbe44d276ac3d1187102960528186950719b434e85f915052d7633f8b5c9a970bfc7408cf580aa04ba678c0e51da90976678825d04ae33d2678ccf104b6352a5aec6810d062d72896d12d196d35068a08d41081233aa8a0c40f080633a289fc28b0d99322e21f8db50aea00c41de4c2b991630aa654c093195144f62168792a27741a48328280a05b0a4c81651339d6e2c4c895c011075520f6238883d0949012607e804892cb0d1c4b25127864e2dba890c0fb219f01340434f9781f6022a718c4af1fb1375e32b8e308ceb198433a4d8b812e026c7cb494d87ea17144a684a499530a445944c9d8cb2375a64dc09d0136433a62fcd8b0292355a42bc42310ad3176829871698b7317464d8c5b04ae317a64dc25b04ba327262ecc5d1936097c6544d458cfa351288fc09b013a3e0a88dc28101ea029a880ce591826015487b50ff8b9218722acc2050ab11d5e25c8e48882f173c20b87570a75389e074886a957f170c50744ab957e0fd4713864309552afe2e283f5099a2afa87bc2450492080a506c327141936a60d1819f1bd928365068d871cfe36a41b150ef814a0a0a875c683068638c2873c583092d438e0fa9136a1bf0df425a8400a19307cc72c4261868a0982860c5e3218929060fa8a41226d188e2e5844b0c45368e2208da2a177069c19d4c8980ba017c0318c88837313dc0dc50b980ba039c14380baa16f198426f8e6ea13f135426c81689967011c659509180a21c2a841c26b05b11e5626584710a320e3c40883f50f2939e6736846f1cf141e623990909893149462450778c56328a838c115023212fa68dc42b1a3541ae06e807ea0c3063c07686d2a0bf184c220869ea0970a8c129504188620eea262c4c501b13f0601d8fc0a06300ec03e4ff98de61c7a0f5c21b042e0c340f54135821a04d27fac10d02a93fce0f7824a8aab10e42aa4fef894213927ecc439218d3f5e0f38fd58aca085a787cf0f05813a861458ea09f9b157c32a47f58a8e1fd27e4d0c90d2d3f06112807a9f7b040c2324c63879a318a7dcc36b08460eb27dbc03700f93dee06080d508c93d9e2178fc09eb7006c7ad4f5d83520502685c4210856342a1baccdf19b20dd466e4f5b805e0e6a7a8c42104be2a827a0c14519c13a3e049828704ae3a3a792c0fd1f793c262ec88f29e0f079c15082149e0710dc1bb83bc9dff1c34172832100aa0c0277bc00d00263ad2774c3e51d853b861b890f49abf175c6af4ed7885a17d275dc4d509d612fa75cc2a504353a7e073910100fd3a0e26f8ff29cfb10e41fd4e7b840a0c5a73bc3211d0136be1908fb28b3f36bc2cf4e7380b23042735c4a31ae5398e0cf81668d9b01743664e298ad63d8a662c039021603940aa86b500f91d4e66283bd0ea600c418682189c1f026c15080d89bf7108c1b583aa9bd7042c0c581549bcf066c7b34dcf87da03f46c9c5071739357e28f85b699fb17e42db4cbf8eca1d0a45ac0e700fd22ce292841288eb042423a8490915f357c6c98cbe915b134467e488981ca06d476b807c90fb133c235485d9b8a122c6e5483b9076217443e88b500b6162c4444893a0e219ca43ec05b111221742c388ad0b9e21f44578803071e224a43ec85d00b61604444485d9bce22b46f58dfb0bc622cc2b0805b1112160c45a885d21ce0c846e7887c9bcf37ac2be8de69bd737ac45a908b1bfd37ae45988af1bf6178c32f86730fb61abc6f5887d05763f226f5cdeb10b937ee862885c882717642094deb864243926e7c5c90cf20aec81c4db58aea2e6a1a9c19506a52c2e0a28b0a9893175462446338b8618ca494c4d7125116862e185a09b3316c46da4d958b8637ea69ec3d71a79360606f8f5a9577135c55d4d6b8226)) (q (ReplayFast.packedGroup 6 0x3354048813719d6068466b80ed035233b4030875318b20f1471a8615083a1cec7648d6719320eb4110836919b233843fa8ce49acf04dc675858d19a6068466b80ed034a335404881890276336c0308ce3052a06a4676875318b20f1471a86150a9a361c2ca458d826e33ac20e813b19b606242c68cd701da359c2458ced034e338c66a9029052a024459481490fa1359e09b8ceb0b1a335c20e80ed0eee1f463a98c588b1b04dc675841d0276336c419819f0346316466a8ced19c603a424587ec862310a41888ce6826f04dc7928c58826f04dc6714311885a10946778e0d19d104de09d8cdb0312035406080d3052a04dc66981a50352068466a8ced19ae024407283110b1a337c31a87d11d661bb40dd84f51acd3ace09d8cdb00c2062482c879319d210b42148cef19ce0f5c706c37718711f461aa8f148b1b0c4409b8cd30342335c07281a519aa02440d48ced0276336c0c480d50182088c1ab858d037613d43e88d6787d611a23e8c13b19b60a5403081890c2a18a43f88cef227a1c6a2c6c311026e334c0d08cd701ca069466a8091035233b409d8cdb052a01840c486ed0de61e4c3e884290a9a359c67343119db233bc31483eb1ef504de06a80c1026e3b640a48cef07d63d1c66b41378276336c14a818901aa03040698eb31df20c4409b8cd519ae069c07287c319da31b466f848b19b2383431a8ce704ea0f542c64eb38276336c14a818901a61b7c3948e951d66088c66f8f151f1f0d541a84eb38276336c0c480d30e02320474880e719b2337466f8db584ce38326b3c42519d20f548044ca581d6039c4ecccd7106631621d7c0e71f810c460d0819f19a63aac66a413b8276138c8a4413b8ea604ec6778cd318b23b6418883ae827742ac060801d1c8e04ec1888cd28277077c0f38cdd03d204ec66b819f19aa0d0467183311f1e337466c8cdf04f6095c4ec43af99ae338c0d18ced033e335406983af042e42ac2a68cef1d5610b414c86df1d661ca43c280e71acd0ebe66b8ce3033e335409d81e903ce33741a0833111a10c4662c813b01ca05241888cef2156077c0f38cd919ba00ec03d86bb0e423294671431198b205248d183110076466466c4311829204ec0728189062201ec004906686233b6402e813b031203948d28e8a827703040698db502760ebc1888214875f0ebc8af4db5875e334c06080d31b6a3164723801d09c608526dac3af19a6034c76c8cef19c2463c1858ccc875f034c3a98c5902763b640a4807919de335c8c7819f0346077c82d902919da36d42a68ce71bce122c21486e10e820eba3a9c0c11f5d0c4600e8e46827706240698c590276416c834821b19b2463c66e822522ce33bc049829319be334c8d58f150ea633ac66b917f01d2067c8148b288277316402e81890182034c2a685650ad615a46778ce70856469c66981a50342338c66a8cd7053202440728dbf0d961b446728ecd0f0a17cc30a813b042a3c1c0e98cdd046e095415a82db19bd04ee06680c70426459c188813b204633628d3c56519de15ac673842b18b2469c67681a3235146ae62c8ce1044a337c1ae91a98ea6335a8d3cce7091633bc2a68189026e1b843a0919f076201dc00680111652469614c8ce2a157034c7ea4ca5994a42aa8c7ccd9044a42ae7c78cde9db33b648558cd69db3034c0a48cd319c23b6466d830b231d3b6606a91a30292334c670867d234a339c072818900ba338c14c81a519aa024439d8ec91db2126c1df903387ca40cc1d651a587b2126a76cc54d0aa63b6467350ab834242ac66951a3885610842138ce719d633a48d0c3d51ca5359e6b38cdea157052466b81a32155467e24583ae86a70d4c66e519d87d63d128a4c0d3229208523a9cc5901ca338c06a919919b2089466f8ce11f1e33bc8ce8ce70ad61d4a7c7c0d50182034c31585651f46184c8348f8ea33b062414c842b233a122c67681a719aa40a40488b28a33b2c4c6cd80932337003466e83b10a9a41a28cccc5901ca338c0698ccd219a416c673866f0aca33bc14c842b1d6633540d386a2a32f3f0466c519584ce0b6a759c10d0122062475951939c8e31628c8c43f0779462e145829919be33bc08184351e4d0c4e21c8cec85e7207c20e829d01d20f1417991910076462a179c0630d661adc39b83ad0a9a41a410b821b19ba00b40f483130caa338c8b78189033a06546768cd5096e0bcc0b65191878a03a420e80630f6634d466a8091231a15342b283ad19de3b246718299032a1cea8c7c215005a04fa8c6c29d20ca086c8b38cd8a3173364670830b1d11462600e8216a30f002409951858332017c87e873b1da61bf4007820ea1fb002400590fca17f083c36e90bea30709ec12b822513b546061ab87930dda0c2c6788cd2974b04745d2517f883610748becce91e06339a8a5c149229545ee245914a9c6b107c71a517987ae33aa8bbc59904a50fbe00c809d017a33a404383ef22ae33aa8bac06501f603628b9c3c50a0e33aa8b8c18f05161e4a8b7c09305221cea795c289051e337c7958cdca2db40d420e841b0842339c6748cef22d7158c781516987ae3dd28b3c22122cb33841858cdaa0470dcc811516380d23f0403d8cd9006a077c01e803306e633928b0c19922bf33848aec30b19a5456e08d813ca2b3046c78251579ef240ea7ebc285050e) (ReplayFast.packedGroup 6 0x1bfe37f8ced08521c7e8c88ce68dff464467386ff084633a237fcf870bf243d22b6c30f0e1e046c66a819509c6336c0308091023e04747a380bb0dfe107420d8ce719d215b478146ff805e047408f830f023633540ca80911e8e138c66d80610e1e02ec0138021026e106406c87b519da1c7c37f802d19d640d479a80fd19ae337c62c835704460b1c30a874d19ce108c6748f870a9a31bc66e85b11fa13e1e30985ad8b5a3b5e34c86548f6b107c2148ce70e9b15b48bc90d08e1f0084013813701b6276406c843519d50c3e08d8cd5032a138c66d811d1e8e041c0108027005a04dc677830f01b6276406c8ceb086210cc2178ce719da33a42a984a30e1e1ed43a68ed70fde39962cc8fd119b91c3e4ec8ceb086633b42178ce909461ba40aa430f99de1c3c08d8cd501223d1c0ca84e319b6018472886d10f0a3a54017830f19da39942a98ed919cd39962718cdb023a046c7a3802d1dae16647e882bd19b90c3e728802f1f0e339c6708f5d09c6336c2a98061023633540488f47032a1b4474a811f023a006c016830f057a083c70e865519ba07548a290dd19b2337c28f90f720913946215842722f91c3e3358cef023633540ca84e319b60184048811f023a3d1c083802f005a19542928fd119ba0764198870f0476166c6748e6501761ba40ac84a11ca21a8a732c02f08320ff2387c0911e8e041c3878ecd0dd21b2c0ac842b084e12846738e6519d13f4619d825289c7138c7e8503387ee0cac8bb4fd5805a085a7e8c02d04293d1e7a391a519dd3dee1e2915518b13d1e7958285005a3f522b9c56f0ae53cae66d8295852a338a77ec29719de04dc21a8f2a89d31e0c2744ef980623b661ec83b89d8f064471a4ec3852e122c2a990be9d7f1084215842719d6339c674809d0fb1322e14f80d90882219a392ccd7031a036c05e8cdf054a04dc0368149020a338c8c5835706a21c942b286b720b6465a2bac149031a000c77e436d99b6159483440118332017c4ec81490aea0dcc35986b70e6e1b64099800900223acc6778c8b19ce10743dd916f0a9a0db21b9c9d910d633941b9807d077e0f14673856b077115d60cc805f13b200040038003007604cc66c86e10db641943a0854d0f76339c2ba8cef1d67108414c873a9d1b338c6dac19919a6065466a811b1acf04dc09e4d418856154c1d64d3b853636d245ac22311690bce1b4841d00c627646df83ad02921d0466982f31a6a336c66a829719c602448304cada19e335a0f7c9d900c220cc66b854d07e219f47bc859519ca18540f783c119da20dc71a4bdf843e3afc66c4aa195422c4e0ce8ce295430f144ec842b00c60a4c04980bb0f261b4c72e86b30e822a84589855319b6419466c803b00fe4634669848b2256379a589c093052610ac550806313b21b4474a86d30e820f14354919f19a646343f48cda9543018c4ec86d11d2a1b4c3a083c5026e15343dd919f0026334c0a0820f22c91f4614e82db083a10e41a98ce91e3e1cfc3c287d119ba0a4c2cd85f48fa310e46748f1f0e821af41e289d904ce3c1c66c803b00fe338c8b3829919a6066435546cf85262f7a1a9c54d06a6336c14e8cc705ba0b6c89d85df0b1e0c94670435386a631642a6841d13b2018c09b855319de110414f86130b32338c1f78f2901b2337404c81d90d9e33521f7c29500ce334c0cc8ce11a7631ac66b835502920d4439287270db6461c05d4353826e0fbc8ab8ce908723c9c8ba8cdb053e0d4a0f7d15719d210e404e813703de337c07d8f270c56336c1a9c55319dd07be2a681ef1db6336410f8cdb01160224061918883df20cc66b914706a63f5c15386150a9a20cc66b915719d210744ec806300ca07cc55087d119ba07bc677855320d2336a0f7c0c3087218942d890df0d3207bc141824c954310e404e841d13b2018c09b80d91542336c2a98cef0546338c66e83571d1d2a8609b8e0f054a3374677809304ae2a823e8c09304ae3a323a9cb1307550d4e76d8cd882773a5415e41378fa204ec09b8ceb06a6339c06a83c71d6504ee09b8ceb13b20d4c673813b0842107c20d8cef19da33a40d481a703460ddc6698cd519ae1d4c62c81491d8e397435c8ed510d633923a9c13719d604ec20d8ce906a6339c1ed8e5282771f446b38cd7026e33ac4ec813b012200040048cd5034a334c6718149195a3f4209dc13706a6339c09d8cdb01aa3b6467785631ec633943a9828f0512337466f90771a811d4e1a98ce71db233bc2b1813719d627643a9813b19b60624364822319be338431583d91d853b6609b8ceb13b20d4c673813b19b601840c480d51db20a5c39d86b710d63ace7b98ce49acf04dc67589d90ea604ec66d8189106606840cf8c5919a633548148ce301220a543648b290446338476c8cdf1a7633ba4ecc0e901da27623a9c54d06a6339c09b8ceb01aa1d4c1db900906de1fd681d8ce88ea70d4c2c6c3d919cd0d4e09b8ceb0276336c0308189083a163466981a5035206846718cd519da335c14a809101da1cec05d8ec90e4e1d4c62c83c51c6a18543fa8d6719de40cc2a683e519ca350465183529c1b0f946724d67826e33ac3a98c59078a04ec66d80610b1a334c0d08cd701da10740d28cd50122062467182950e761adc7648ed90aa601f400383ac8feb04ec66d858d19a6338c14a8189034a))) (q (q (ReplayFast.packedGroup 6 0xecc6738f470aa6451410646dd8432336c1d98ce700ea334c02f8f47053e0a6c6778cdd0aa608760498e930579086610e82a119ba024c7a3829d19be329403a8cd300be338c0cc86d10e52086466b835703320d422fac11f19aa0ecc67384a109721fbc6744219843a0a8466e80931e8e0a7466f8ca500ea334c02f8ce303321b4c3a782a519de035c0ac8ced023e33541d98ce70a1208647248ce909421fba2d7c19919c5087608f8cd5024600bc00d8021004e00b410a82170abe0bba10cc4390ead07ae0108027026e036c4ec80d9086633aa0acc15919b600b40f58ca519be0a742d7854d042d07ae67181eb0766339c083807519a6379c37087410db6056466d819b0916047c66a812100be3d1c0168ed322de003466e83b10542153410e866d063107ae1d98ce7020e01d46698de70dc21d0436d815919b6066c245805f1e8e07ac769916f233507ae08f8cd50246329466f829d03d615342d7415982b2337c1d98ce70bea33bc2a9821900ea334c0cd848b1e8e041c2d790fd1da508661d98ce700ea334c083829b19ba08646f345f582b2337c03a8cd303360ecc673848b1e8e041c14f870f1da6094e08f8cd5005e00b4049809519ba094c674415980360564271ce6718b110562a9914502490566652807519a6066c1d98ce70916047c66a8f47005e00b411181250aa633bc0ac8093012a337467482a304a710ec2d8825302ca10020acc07519a63d1c0cd83b319ce122c0838ed2824b3f9c77b83b0823f047c36e8cef00ea334c0c980910766339c7a381070042009c09b829f0e1e049406c917501fe040c62c8cd719d6052420e8b28824b1b74677807519a6064c04883b319ce017c7a384190876110421a86d319d233b4675874106d6122c7bd83aa823f337c671811f194a1b74677812519b601d4669819301220ecc673805f1e8e00b409b81590d961b443f684150bea1b943a58729091633741958ced09c6094c2cc85b119d20dac1fb84a109e614241a8835719ad05661d98ce700ea334c0108027026e106420e80d919d603f481a8c590f86335a08fcca50dba33bc0928cdb00ea334c0c983b319ce3d1c083802f01ae0a8c6718cdd0662047c20a815908461284674860d08011b7637c8cdf194a1b7237cc6ff01ae0ecc673812519b601d46698193020e04dc14d8cdd19c607641988ec30fd21b7467686fb13b21b9467586f902b11bfe1d98ce7024a336c2a985af0db91bae78f8ce88dbb0ecc673842b00ea334c0c98f470122017c36987410da23a540928cdb0aa6041c5948e1d041e451400981d519be0eb466c83bf00f238ec62c45af8766339c03a8cd3020e0084013813701b6276406c8ceb086610bc6768d4719d1049601681250b5e329440a8cde8b5f16bc36e82a119ba105467146dd824a3f522d7c3b319ce01d46698021004e04dc20c842b085210746778ced19d60a946e88f3501b203f43928c58824b01d40a68125005a16bc4ec8ca519d6337c773829d1e4a3c54178831918b20d740728cd68b5f01d4669854d19c61594677805f0766339c21581931e8e02443688785082a33742fa832b0b5e363a2fac07519a602440c981071e8e017c753441580ea334c0488193020e3d1c02f8f00876700bc76c841507663dac6704415805e0f641da434d800a01fa187c223116a0016002820884331b7415e411f8dd61ca438886e70dfa076411b820905620d3203ac02f00ea33bc08f871f061e01d467782a519b608641518cdd0036030c14f8cdf047708ec74843bd839e335a11dc22323250866187807519de0a9466d80610236335467182a319ba0cc40ec829f19be329420a80d701223d1c083802f0df61bf476686e50e7608ec0ac84230b3217d208fc07519de047c08e856080eb1054187811b19aa024408f811d1e8e086466f829b053a337466d86ff00ea342c62c8ce1077a396c67343bd99b6018409b842b0d9627640728ceb19ae0d7476840758dfe1bec187821919be0a7466d806102363354671829b19ba0cc40ec811d068210540488f471ca21b2c1de8ce70aa61ffc6858c5900ea24621dec30f01ae00bc1de46ff82363354187821919be338c14d8cdd06620a7466d81d9082a035c7a38107005e3b34372823b02b216642cd85f58942100467442198bea336c016811d023e338418582190d9315a47e645f5861e030c00d85f50446451462c87e119cd17d601785f5084210ac675916919cd17d60308ca5082a046c66a80911e8e006c368872119c617d462c883319ae1fc430b8e4319d517d620a811b19aa02447a3830f01ae00bc2fa8ce70aa638722fac3bd076a15341df86c8882b046c20a45af8b3217d2274c4e901750c3e1878ce28adb10e467444e38832041c016843f088210ec6738ced19d2128c6a1836b20650c3e2718cdb00c2046c66a8091023a3d1c083802d032a0c3c387856d0dd216bc20c843f088210ec3698ce719da33a43a784a31a860dac1988e6507ed16be187811f023a1584017830f0f6a1c3c08d8cd509c6336c030811d023e1bfc083802d0b5e3f446b68cdc8b5f01842cc86990caa16bc3a647b5861e1c3c08d8cd501223d1c0ca84e319b60184017811d023e1bfc369874f0ada1ba4083802d19da1ed467484a31a860cc466e8fd10b320fdc1b5871e8f6b33541fe80610b3216c43a6cb2d19b9) (ReplayFast.packedGroup 6 0x335c0ac8cd3031a017c20e83f1065e3d046658edb19ca33641e0836d0e763b241a6848519b6087c0f7436d812620dc66e821f06d90cbe0f38cef1e4a33ac419915719d210ec0ac8cd3002604dc197848b19da15d40488cd50d8612e47ee84f28aeb20cc66b815919a63c9467589d91f62337c7eb83f1083a063402f873b1d9215d446a834d1db6336c10f8cd88aeb3c948aa8cea865f20cc66b815919a63c9467589d91f62337c7eb83f1083a06342ba832f226515d67d88cdf1fae05646698f2519d610744198cd7031a27641f8800d0ea60cbe1e08ccb19c9079e7d88cdf0aea339c7928ceb065e336c8a281e68aeb0f742ba8e5319d115d67928ceb199640ea244c16719a9121620e83c11ebd0cbe1f8915719d210747d8808b01120d3466f80c3018a007400f873f051a185c10b87850a9a3b020f3cce70c2e20cc66b832f19b6450c2a98cd921ae1bf438e81e6865f0fc4197871d1d920d3620e808b1ef202240618ce5003a0f041b482170a9a0eb2197c6171066335c0f3c7f119c5074e67380c519b6079c66c81d319de3f4c7d78c5883cf0a2403189d9083203148a18cef087611046748ced012a3dec58986d10f263a54359834d1ec231620e9c289054e10ec674844119da3dec04a89d90832454462c803b227e1b340c88cd6821f33bc21d8ce9088233b47bd836b012a074c03189d9083230f461f820503be079c66c8cdd050e095c58986d10e76043c3888ec9203a0eac1d6859d091212143e4832f19c50c464ec82a1054a338c66e8cef0332024c759402999c20c4466f829d0522024c2d6914701ca01a409b830b0022334c67580291b3632a481480991e761f6468b402982060a7409b84191d7e3c9c0148cee86230a4411680930b5a451c072806900ba004c1538575044a338466c830b2302077c66984190b661b7403e831119ca01642fa46dd883201a40098035007a33942facc111c5233a42118ce68b670d5c2d94311877e0f0c1888ce719da15ac7c245b38d721bcc67845758b5a451c66f8ca50026338c1ab85b319c20c2c186830919a6458c2ba90668b67338c66e809919aa3c4419888348b5b05248af4401998e03fc66b810319d60ece670801186160c341848cd30022338a10dc2230512329402e854d0eaa1e4c210856319dd0866081852501ae10bc16d8fdf04d616f2105c51f0a95049601d828d194a346c03f8cdb0d6601a476e8137051a407468d8cdd1c1e336a059c12501fa316410c8cdf0c523384129821b19b6088c1448cd7194a004c09b83b30a9a158c67383eb0cfa165c0598c99078633942a38cd903aa082c75486b31f82052423340b3802602cc67680151e0a334a1d9c6291eb2338210dc0c30aca086c185872519a5049621a81370766086466f8289080233841298cd7194a18a421a8013026e0fac33e84690b2a141c2a6856319da339c0598191024a138e2458467827a334a200c435026e0ea466d822317be31621d9ccdb07530a942b290b484a704043148435233908ee1b78ed4843318a421a8103040f0fac23241eb8c6a36b47c78ce282b3004c6b3413b8ad604e677c8216823f064482c40b38852339c1eb8310802b335c62c8149023e005466f862d016602e40348cdb019e02fc20c8c6d19b20b6c13a850308cd047e0148137023e0a7c79a4029802600a400c802b013a33a42118ce70ac60f5c869401580d2005208fccd718b2337c0378419026e03643e1872519b501d61848ce080df0a9400ac7c319b5004e01783b319ce047c66a81210246004c20c842b0852108c6778ced19d212e42d684008027047c66a807519a63d1c0838021004e04dc0ac8ced002601bc00a8cef04a6110406c813919d640d479d80fd19ae337c62c8149090d04e609d813919ad04ee1d98ce70ea20054677815919da04ec4198c5900ea334c7a3805f002601bc0f582530b5e3da209dc01519de086466d815919da0084013813919ae20cc6d18c590446337a09cc06f02b233b40f580130766339c03a8cd300361ddc271401580de0564676801300ea334c10c8cdb03d63d1c1d9801519cd01be009821919b60ecc673807519a63d1c09c806f002a33ba09cc0130432336c1d98ce700ea334c08380af194a337c14f829b027233bc66e86df0aa604ea037c01300ea334c7a381070546338c66e81991e6100562a9918519c5004e10c8cdb02b233b41d98ce7026e004c4ec8ca503d633ac66f80d70a0e0a7c14d84f319de33742a982bd226217d2009c07519a616bc67183b319ce01d4669821919b6017c7a38107047616cc67782530e761b2c59486b70dfa004c1d383a9002a32041a6908519b1005610c8cdb00ea334c02f81070036081c00a806f09c5004e03a8cd31e8e041c594805f0e761bf4764821919b60ecc6738e1d041e004c0ea83ad19b201e484245b38476086466d815919da047c66a83b319ce01d4669805f1e8e00842a985b30e76387476486fd228a083c66f801303aa3cec1d68cd919d60f147348c588b670ecc673821919b6154c2f1815919da047c66a802f012602540468cdd19d210e425c84010b6636da11dc21919b60564676811f19aa0ecc673802f01ae08ec049809519ba33a415184b9080233bc2d985531b6e023211dc6dd19be030c10c8cdb00ea334c02f8f4700361cec37e86f919de0a8c11d8cdc8df3)) (q (ReplayFast.packedGroup 6 0x81c09c8421083633bc674829f013a03620ead05304fd04e666f813903aa337414780cb19d627640f38c5900ba3a3410e420783aa33740ec828f03ce31640658ceb13b2337c008813900ba035c20c843d086e10fc6768ce919de2c4c2cd80930da61b4439587110bde1b3c30a825505b507560f38c5903aa33841108cd9019633ac4ec8cdf002201ac02e81371e5207ac03a8c7d087a10dc21f861506ba33946768ce919de335c67183c7012a0a5c0c78e3483ab032c67589d919be00440358139026e08e47948207083210f421b843f19b233b46748cef03aa025414b8b131d6908e60658ceb13b2337c008806b0272079c62c805d026e3374049828f18de1bf474a82910472036420c843d0da22c4c676423999ba027441f823919d10a4666e809313b2079c62c805d053e33bc6718e8d1d6508e62ae85630b7a33bc2cd8840840f032c6758cdf002201ac09b8f2918fa10dc3fa40cb99be34f4008c011019618d4103421987c211920f7c3bf1e89032e0088ce7027204dc67580cb19d207bc66e809b1e523c9c66d806719a6079c62c85af052a1aaa0f7cce70272079c62c8ceb019633a478f873f1d2a07bc15e8cda83df08b4673813903ce316467580cb19d23c7c39c874b002204dc034881f053a13141d48f270b7a405c67780990526166c3f78cd50d56053c43b40cb99ce33ac20e81e718b22764008805d026e02747938cdb0196086411c8cdd059233bc6718e8d03dd08e609b8c6b1e5108660088137013a3c9c66d8ce7083a27640f38c5900ba0864677829f01b20fbc6714219883a079c62c89d900ba0a5c166822119b233841ae8cd719c6063c0f58cdd03df45bc37e87e883d70a6c8ca40cb802204dc04e8f2719b633ac673813903ce31643158cef052e0b341108cd919c2032c1688e750046005c101857906422192065c62b19de33ac318869703ce316414b82cd0442336403a8cdd154233b41e28139026e38c4672850105e60ef203ac29b21e50046673813903ce316406b81eb0d2a004406582c91e2a0b746778ceb0c2a07bc66d881f22760d4c2b485810af20864674843919da2a8466e82d700ea195210cc403072e33920f7c2550832079c62c8297059a088466c826719ba2a840ec82388197004420c813903ce316410c8cdb20ba335c07280cb19d607bc677844108760a446768ce91d9202546b18ce283df079c62c8297059a088466c826719ba3a3455086ab03dd032e0f38c5920ba335c072841901ae0344065805d002604dc79a842f1dfa33b46748191012a1cec76487e708cd0b360f38c5913b23e5a148c1e718b202cc21d86eb19d5086600882d10d2a04e420c80d722761594677829119d608641a982cd19590d4e7838e8905010b360f38c5901ca1a540098137042616b46df8ce507c2118484f90db072e151c686429181ae079c62c87d119da2a8466e8f07219e08de1d98cd6802304e406b8fa305b633bc0f38c590c6a33ac1e289d90c2a307420c805d002604dc1488cdb046e3364670835d19ae338c008818f1e0e452c66e90310d6e45ba148c1e718b20f1420c829719c20d7466b8ce3031e1aac674843919da1fcc89c875e846f419474485791dfd07ae06b81eb09ce106406b81e718b20174009813704aa1a5c318826b04ea337466c809303ae088466d8ce11c6e335c0c38ce301ca063c01482910da23b9c388914d046e122211cc23919da166c2b641eb8272339c0f38c5903d633ac1a98fa3087633a478f87410d7a0b340fb43538832339c0f38c59027207ac67589d9078a1a948878cef0ffe336c1a98ce9087233b45508fc919b90d4e20c8ce70272079c62c81eb19d60f144ec910f0d4a33bc3ff8cdb07e6110c2b887d083d704e420c80d701a2032c09b80b30c6a3cd42178cef05b633b40f58ce8859b00ec7ce8cd883d709540f58cdb059a336469d8cdd0b361ee20f5c36b06a60ec439e8727162646940f54353802604dc1b642cd84aa435c0ea86fb1d9a1b3c34b826b19b907de1e287b2827304e466d81f7059233bc2a98ce7059a34f4675434fa296335a166c1f7059233bc09c8cdb0aa6339c2a683d9201245044788ce4859318ac55241f78272336c2a681f70c2a18ac31a82cd05a233bc67582970aa6339c1ec89d9026e3afc1aa81e718b201741db9009087a33a4676809519c6067405d86d30e4e1cac1a785f1205a0cac2cc8c2319b907de09c8cdb0a9a07dc7d18cef0aa6339c1ec8e7f0b2907de2ba858d0aea04e466d82c907ba33ac2a6835319da07dc6c3858e83ef33ac20e83bf13b209540f38c59002604dc29881f719b2151c1338ce519ba0da40498ce31ac63b2427183aa8aeb04e466d82c907ba33ac2a685950aea339c1a98d8683ef08840ea803b0f6607dc37b86ba8aeb15342ca8137076e10f487d843f19dd0ede03583b701b10f762a68137016633bc2a98ce708621f641eb83b780560eda09cc54d053a4194834813919d618d416d82810bbe0fac2c841398a9a41a466e813707ba33bc14e90b50272339c0f38c59154233b41a986310aea44ec60e4575a0ca36bc66343dd853a42d40658cc700d2322a1b6cce1091645748bd4139853a04e21a6d15f22f50cbe12b82c286270a3439d41ef862633a20f3c1e719de07bc67383dd1872007c04441ef83ce33bc7d88cdf1fae3c9467589d91066) (ReplayFast.packedGroup 6 0x79c62c80ff046d00160ac8cd319c6066400380db018a079c62c805d000a1c04636822319b2337c0818ceb000700243c9873b16521acc37e8003001e21ac03e820f19ca0f142a680119ec6339a004c007020633ac0ac8cd301b6079c62c8093001233740998c7d1cba339435c886a800b05646698ce30332001c06d80c503ce31640a48cd7206a03fc66f8223016633947b98ce7078a0014000800b1f6a22d2003ce8d00de33ac01a8011000e336c14481e718b2088c652802919ca02ce01e83c7011a1b34359800b1d520822014c0350052339c008800719b60a240f38c590446329402e836f01661cec04a8ce9016e15343aa83bf1ca502de0148ce7012a33a421b8f62816700a467380b3076a02cc0148ce7086e33a404a83b90a9a02da059c1e718b200440038cdb044601bc67586b7011a339401483cf19cd023601e83c70f6501be0148ce7011a02cc0378ce9012a02dc0148ce7011a153482040b7806a00440038cdb0512079c62c8223194a3872059cce3033a063c6768cd71f0a3a1c71f408d8052032a037c3eb0052394c673406ba342339a01ac15919a610640148ce700d600440f38c59026e468c677803519da107c2128ceb19d20f5475e900900de17fc7a28cd6806b468c677802919ce343c672803519d60f5403fc563209900d60f38c59007a02dc0148ce70022001c66d822308360f1c3d98ce90d66086c7814029802604dc01480b7006900a60038cdb005233ac03f81e718b200441118289041a1c0c395808d194a02cc6778c99077e004c09b914719ae04f4669819b19da40ac71f408d802604dc01ac13d006901fe2a9807e806b00a4675803500ff02cc6774035806a079c62c8011000e336c669802919d60a241118ca51a3610ac20a83bf091633b42838e871c7900d6008800719b60a240f38c590446329401a8cef0aa610ac0468e1c806b00a40598cea80530e8c008800719b60a240f38c590446329409b8fd303a60f1420e8cef0052337404d82a301b2019c66985af0fee001602e873b0d9a1bf4002402999c6001c66d81d9012610740f38c5900220a241118ca500ba36d439d86fd0411001e0088ca503ce316401a8285054a0a846778cdd19c600a467584210c2e043c67383c500fe33643a480070a9a17ca003c011006a0a9401482a7000e338433e85930b2a176c31b410f800e00a4675803501ae38a42b58ce520124502003c035054a33bc008802919d60a8466e809319c60a1465281e718b20efc03f8cd9021e16341df8421194a079c62c80070a9a330c10381e718b200f470640078c2e04e4003410f83ce31640088ca5006a0a141528cef0542337467183bf00fe33640ef80c900d2004c67083d919ce04941088569021d049667281e718b200446708ca5006a0a141528cef0542337467183bf00fe33640148ceb06d20494661830d0d3904960f38c5900ba004c09b854d0f7604f4764831119a500a61f5802881970f5c673407f8126017401d822504ae075c03f86b30d763b74390901d1dea032c160834b0bce1e4a014c0291e5a339a014c035054233740498ce3054a33bc1428011194a079c62c805d085600a40928ce91ece0dc41f185991abe0e6c42680590da23364388901c824b00d41508cdd054a33bc2cd8029027610ac67180d70192004465282a703ce3164108821919b20dd4389812506ae18540f78cd68433151c66191190b25084603481e718b2004c1128cd919c2077c661830d021d00a60f38c5919ca0f0c09d80350542337400882a70052330c8c18cd88053079c62c80350542337467180d700520acc66b4207a2c21b3209dc035054a33bc21582a119ba024c671828501ae03240348011194a079c62c854d0ad2157c108820719d20864672803d06d20f0c09d8f2e843308646248f66840f33bc66e8093054e079c62c83f30b360dac2de813b14460f0c672820719b209ec12b89e6840f004c0878ce0827715342158ca503ce316402e8013026e089466c8ce1021e33941e183ad1d9204f439d819919a5043e17b9022806b01a40088ca503ce316402e8137006a33ac75e8ce9012a04ec673810f08460dac11280b319b23384677905b199a0c2c146854d19c6334c0cc873b1d920eb43f383bf19da45cc727413b806a33ac034813708620364015856b07ae3efa087c03519d601a400881e718b204dc1f9810f19da10cc70780d919ba02cc677859b0276081c1df812519b2416c64d8840840f10cc0f38c5908d245cc41c413b816618bc2dc8840821f00d46758011021e0efc0598cef16260a341b58423012a32940f38c5900ba004c09b873b1d9204ec3f3834d076104ee1468ca503ce316402e8fe50e361acc00981370a9a416c66c8fc10276335c2d6914a82770a342888ed106aa0b1c30a8460821f108c04a803519d6004465281e718b202cc677828d16261aa4366854d0076416c66c40358022079c62c813b19ce1074087854d0aca33bc14686170272001c1128cd90e9217ca003cca503ce31640fb8035000e00f401d87bb19ca336439f854703be1c841018255058504e630b841d03ce31641e28ca50d661af439b876104b1043e09d8ce700220a9c0f38c59026e416c66c803b044a07dc35d872122a6085c08790b481970a1c197401199be00440658cdb053a04ea065c0cb19d6337c008806b026e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fba369c3f50ad11b3e1b4806308563b2a366c6550d8711e423b8032857b216c15e8cf9081e35ba35ac3571d611aa6210861708a50bd61fc82f48d4b091419c462f9bd61ad403d461f9a420c5a307c0911e4117fe1ec85908bef134c4df45f58d3a368c34f407b807203940a5807a8be3024c143873a858f219c19082c68bdf134c1c78df3027516e67368cbf079116ce2e587e48b5f145c43145ad8cda3032121c4dd1c5907c612181f08aef0a842bb459d8c0a3f7a14ec5c517e909ee10b9069053a09ea2cdc0591e9d0b0607582c11ff206ea2c6c2dd04f515d659285c3165d15c660784bc82cf059c2614415831610522b6c5cd14950e8e2e783a285a3062c168456b8852467a2b4c4cb107909862e382608abf133483c455da0a628322a5c093217114a60d18faa8a4714c430f44e781a6148a21bc3d5086d04e627a813884d309a482b44e381ba3eda262c03720d512ee2ea8cfc894b17745f9404987da0122106c16f0419122607b8fe0890b197c553431b8cb6429a178c2f1063511d62ea8ba28597177416544698b861eda233c6571119110e2e788a8887f173488e443788620cc220cc0f30f0d032e25c80ca882b037c0db4135832604d2203d1131bed10061b78eac87df134455442398cae11c43f5884b0ef608e425243dd94a238421ebc517002236e409d43bd8ca6192c34f84b706750ede431838b126904a62378661099e19cc43e87d50fa61f743b2876d0f223a5c736849108ea13ec022818d028a04a407686d71ea5075e2e581d6876706cc88843ad8cb620aa1d4d0390ce50e8e2698e7086eb1734861437398be32d21b6c66d062d0d4e32c865b17590d3e24c845909350d360ff8b948697024c76f43318a223c2a159c05707390976159825d19e50cbe07f81ce8627170c26987b6862335fc6a7814919410c3e6dd83311b810c361918fb286170b1c34f420b8bae082a184ce7506c90bce2688f4c85af06340db42d182963312166c5651d710b2633584ef0c1e1a6a163c36306c2368c34e416b82d6258c1a1896082d70d1c1a2898482cf059c0b581a709790af642d8d648567027c12e8d4904be3542150c37b0769007600e802d025d0a4e83182930712288214ac0571f110a4e1c79062815703cc0554291973219ca144c5f9218909fe335869e84b32d040d98b3284af10bc1fd42398806101c78642378306013c0c0421d80aa01440c2421b812a215a10cc231005108561728c650a51084625681ff0029083e08a8168841b04540cf816884133fec1824207995e378c1e38dde83df07bc1038c91044235f2103c225043e323a0f7cd79191a088c6bb41e98bba217a0f3c02d0036080a025c04b0111075e226861a833304b40eb41598bee22ca09dc38f102104e609c865d0d3904e60ac85fd027204ec0cc866117f5075e0fe88bc8333178c308860f0332198460085c10cf21f6c357861d057628ca0ccc6611606226c44e8b8910ce13c406c8199038e0d8a0e9c5cb18490666330832116050566330865f17fd04ee330865f0c0a2ffa09cc8a1182904de04e8439209d049626f8a44821f357469981471979032e0d38a0a81730bb463b40b78c96194c18c40b3973616da046c0d3042d01c6168836080df34d418c406b8bba119201ac2eb02563fb2014c5c120e900562ef854a8027178c6af401188de0e3c269847c801f006c09590ec8017107c0ce8792801303ac189400781da3eb2002c0531821000e0018f2b000a335c00180b9000e02f40f38c59026e338c145918b19be33ac1d9800a800b000c00380ff1fae337a001c007000645b400181e7001e001c082800519d20024035400582b2334c0f38427084a0012007c0030012339c00380c3026e040c75f8ceb19de106c8b58ce880130564669800703ce1074215842919d640d4002ccef002a33b2001c15919a6001c06d80c503ce316402e8ce30332002466f810301fe33ac66b8149000a336c636800319b100160048cdf000a338c005c1e718b23a2466c803b000e10040ac8cd301fe335c0a4810319d6066406d805d1dce3c1c0f48cdd0ad245bc35b8372801300140f38c5900120894111806f19b2077c66d4009800e036c0f38c5900ba05646698ce30332002439d86fd0f261bb43598005018a002c672800f19b61c0470e830f006a153403881f70021003e00281e718b2003c01d8cd903be001c0618214801f00140ac8cd319c606640f38c5900ba001c06d80090f261acc0058ce50186004c09b8e8b2296335c666800f19b1002e0f38c59007a00a2004c005000e030c05f801301260254000800b19ba33a40048cd903c239cc672806f00521acc7548209199a336a037c0070186079c62c8223042a336a014c00701b6079c62c8013026e023403d9035069d002600281e718b20894418400599c600140048cda801f001c0628028801300240488cd5012a33a40498cdd000e03148348ce10abe19bc184865509762f6a004c15919a6066400380db0186079c62c805d0f261cec35986ed1d9200d4004800f19be3394046822519b2433482d8ce70a9a121201ac15919a6066400381e718b233ac81a810319ae337c1ab8cf0801f0564669819903ce316402e800701b61e4c35980c5017e02f400984450012337c0828ce106120c340078cd90053453c7148ce6801f077c8114009800e) (q (ReplayFast.packedGroup 6 0x15645e98bb1026214b45e5908f09ae26b2296c38f0a59033609880cd09d61252066c27f0ab219fc5e98bb1026203343438bd11d0a1f741128791024e16a426e84eb178e44444d681ab21f116a624a8131019a135434f86a10c96193425e8ca3067115760f981271179156624a813109aa13ac06686971ffe155e2d486a08a5b1a1431f90b31d0912ce00b852c8923119c24a446b856e276a233c4eb0d3501a60cc8068849336e400841318262092473f849485eb401479f864d0c920cec06585b482631a0409882f5178904c6340867f02622f0217ac681019a119c17a815b134d119e1248a7e85eb1a0406682ed15d104c62f185f902622f0a124c681049219b4574424988ce1a0417a8249178a39fc340867f1782175c302859088cf1a0447989a685eb1a0433f900517810926340867f178209248028bc284931d6409842478a5639f2098c6390d0204c45b9868507520aec50e4131802e033433f86390d0a1a048298131049213ac27884ef17820bd45e282470d3a40142f1860d178603641d481c72131091e00b8131049213ac17a86810cfe2f0427784f1019a414c326866b0672091c06c81c706ca39d42ca42f5802e15740664249802e03342ae849c830f005c2ae4131819a1a040988445030e034466789a6830f361c24e41319b0e127406686a10bc6361c33f86390d0a1a040688bc1178a3cfc3df8bc281a31a7c325827f0d4233446f684d5096612f2066c6830d022cfc0988b4109d61a8431c86830d022cfc0988b4101a206ac0c38b4b0ce61f6c357876f088a19fc5a386850199061e3418681167e04c40c38b40819b178c2fc80cc82631a0c33f8b4702620a2456141318d062d2433f8b470df204c45a582490d42137417a41319b0e39fc26e85e3026222b217ac6830d0e18e47378b4a8493178c3028b451d0a40dc0eb40d18d0609245a580d11b0d04c63e281d681a31a0c06890c5158503463418681167e2cf42758b4109ba0344599867f168e09245a586870c8218e431f85e30c0a2d1427e878d0ee21e8c2488ac302620c942ac831484b3199480242498d0609244338ac284931a043418b3f0d0e18e426e84eb08d62d02068c6830cfe2d1c3408b3f0c7203445a5824909ae096434b900b0bb22d24535872f09c1096634189fb03561a043418b3f0492135c0688b4b06aa19fc5a38685121a0964805876f1692111439842498d06261a120c73308cd03463418b3b0d0609045a0867f168e1a0459f824909ae403406842498d062434120835504b2073433e8c4a84831a0c3408b3f030f13ac6c340d18d062d0c27a867f168e402c37c8461072e0e3c62b40cf8baa18da066c61b169102fe01e80e5204901a600b8d1310ea090436140658c0a3ea202dcc83030d00960cf816f0391008e00b812d174100865d2813c802f008417a8025064e396406683070dfe01a400b8f93038a136437e82ff017e008c3b790271f76060a011c2f5004a0c9c01083070dfe01a437e8631092631ea010c2f5004a0c9c02d802300422212011c2490049008603280250042005c2ab883b1bfe137426f80cf01a23454011812e81a300942c1880d103616241eb8816819f20ec0128dff09be137406680bf0396008e0128fdb0b060344067801700462164704858b09ae184c2c490810405155e249802480cb008400b849700b6202c2ab8d15025e1364032455785ea0714413425d8a36155a012c0250e3620ba112c6390c82224a0f7c3f51b6501a617a8021002e3abc0974025804a1c02033c8ad1566075a032c2f5019e02fc00b80230d2e0d9c13a872505b5009624c872b004a076c17a850f200500963958587004a005c26c82f50046080c6d78822804b1cac34b908f0c62005c0118203019e402c12680bf0152009406891170e72008403481270e3e0c1445e88290ca6059c410806700ca316c12e81f5028e30cc40e83f5102501a600b80230406033c12680bf01520bd403480650042089409781c503de211433b8806844b01a40328729044a31cc10f8c74844b08841128d248e730bd400b80230e4a36ba395c2f50e560c84872872b90e2208c39588610cf221441d187d48e57136443686970bbe175c4228869056a1c4c2be88648e5301a40328d1d18e2088c68f4725a11e080a38fc2f5017e005c64b8825015119de033806504ba052462d42f58cee19f417a471b85ca01a4033871a8e3b17942b6471b8cda0c7a0d6c1ad0d9d1c4e32f85c10bca0ea2387c5df11e51c0e2f1892c87df173c1f746778cee442a37fc6ff09311bee0c881b68cef19dc87288508cef1c3c3818d15024e019c03286ff00d21c4c457831509321bec275867710b11c4e01080170e06345409786ff0932137438083eb10dd1c3e37f870e8e071bfc381870fa1ca21c2381c703024e439437d885510a219cc3ea876509a63a5a381c0cd017e073c18085090c9a1a7a380c49b0dff3f6c124805b109d1bf6010801711e604ba124c66520e6092219fc12707490bd60348067065219b4172831e8493124c6ff416382c6092445582f51251092632986c304920cfa19bc655066e3fca37dc66110a90a8e2da85bb05463fca37cc449089a2d2237bc67d1b491bae09190ec8c67172c67d43a19b2a0e8431942618e32098225ac4b508722f6a36fcdfd1be2102468446dd87ea3a7236bc6590cb6) (ReplayFast.packedGroup 6 0x29627580d080df05645b78385093e2eb4037807106a62eac64989a30b9e2864066892f0366386c54485dd014a43c45d88ba907ea04945d346cd8a02382224fc49f070b01c40378159175a0e144d146c383ea110a0acc159092d005e00b86cc8d4b005c36145f5802e17d2108c017042104de00b81368d47005c5c54527802e149a10ac01704290c2600b83088d17005c75e4005802e0012343c01720450bbe00b82ee895b005c25642cf802e0b3a33ac017117d190600b8c108c7b005c5ec445f802e117a2fec017173d16ce00b8ad6867b005c19e45a9802e1a2a290c0171e5112ce00b905085a7005c1694469802e3f8a0e1c0170385115600b8f3a8743005c73a4249802e38ba06cc01701b1091e00b84548067005c01942378bf2091411b4159874201c40378159048e173c4d2857f13560e3c12443a180e201bc0ac824713510a463d487a0848f0e144128aed06462a0a0acc06f00e205645bb8385132d08de123869a82b301bc0388237070a08dc037807102b2173c2698353019a1fac3e6876b0fae26c4269838f05210566347852103b626c426a838f134e200c3fc89ab0ed205643cd8d9513590e1626c88252016148a11bc9a9179e01bc26c80cd2016076c0ba8a8f068e19d45dc406f80de268c037849b00e2058c11b812b027a2b94132c2e70cca404211bd11915c9066660988bd04de405c194406f80de06645bd8b770742126a0ccc06f16f6265c5bb85c916e211bc269838f002211a43b48b790f363c2429d8a7903ea28220b1c2e72176361a037c06f135e01bc26989a90b920d4c066838f02c614843f587cd0ed61e64132416380de26a403882e709a6269423784690d4a26b2037c06f092d029600b819920a60b9c33285d9048a22ac0b1815f096608dc2dd406f893601bc2d480a509a623cc2df8353019a1fac3e6876b0f320e3c132ce6d1516428c50d40a589a6005c784807105ce056c4a2905309b223cc2df8353019a1fac3b58d8709d613bc13281c301b2285c052406f80e21994173806f068e296434885a91e120e12132cbbb04ca2eda1c2cae7070a0cb22d4c0710cca0b9c576806f864601bc86d45598652304a290c965132d11ce2758ebb12821302124c249225d113e26b900a87df13ac79f4071892e126c3328c0d00e10e861998b7487231a441c782c70c7618f47678cc0870b11bc234433389a60e3c2e48ff10f161ef4456852103ad0c9617282a08617134c1c783ef0c7618f47678810858f0e8c3fe42bf83c212ea12cc64d20090546825869c829f36e474b40718666053c12c807117522eb457282bf218901c600b8333029e054412c8665058e01c44438385064a0c2a1c2cae900e309945118aef064a01c422181f515210b1e2698bbd179611c438084dd1c0a146c4a690c115d9098666481f5056209843cf424383e60c320a8c333029e0d4c1c28ba916762eb45b78259176205441a1824307ea0d0c26682c71c110e16199814f06a60e1412c839107422dcc1a18bc1071e134c55f43a1871e173c26980cd08e209943208b7887232cfc1328b46870b3a1c5a18b7706862ef423884d3179209645e5851b070a090c704438587ea17141a180cd1145091e7d2824709750cce199814e857f2ec428c85e302a2133415f894c86673a1c2c9431b8a320fd4238838f099a1b74008831b0ed20ccc6ea42c78bc6327211bc5fd0ca908ce00b830a829f15641c8814f17520e3c343414f8722053c1a98385046e08ca15fc4dd10ce2b92119c265176609941fa84cd019a16cc64e87730bc608cc7044237829e0e441c282651766220c1fa8559057e42341a185a916de268c2c8823708c20b1c5d54385899a0e442ac8c95029e0afc0668bb1071e11c41c28e0a846f005c164866511e608dc2f04385802e223c3328343070a2de21c8c559029e0afc1a98bad17960e445de83f508e213345e680cd0b6638b43d384dd10a609fc5e44391802e222c332834316ee0e16193830a858f11346fe42bf968e2d0c59d8b3f04cb0e3c1fa87950a420e8211ac0170cda0b1a0a7c55904ca053c59d423389ba3e2c5d3414f802e03341a98c95175222045d88bb310fe2eb45da83f50df22ebc335814f16de220c1638ae482a311cc5d3414f87ea13341a185b3141e365c64e8773070a0e4411a82330bc6179c15f814f09521374351414f829e054475242bf889e0afc80346f99b662eca296c3f5071e1c7a132c3530ab214b437c86fd071e0994343cbc10d0e3652132c3530ab214b437c86fd192a099437f838f0cd61c6c1fa871f8f2a2acc1d0471b802e19ac44782c715dd08de11b8d9d15ae069c34f426589a60d4c06683430f9e1f343cd87d7071e365409d826517a51bfe23884d308d22de237ecbcb0dfa1bfc5bb470190ce2bb237fc017111619ac1638aec846f136434b81c5046e421c16f83648dfb2ef423883431c5a137413f46f989a62d1c5a18b3f08e211a2296cc950df20e3c2968bc510062efa296c4d308e214b42348bd08df32ef45e58bcf179a07bc5e446878f3a1dac0088bb68cef23cc24b46418686382a31cc02d129517f63258bdb096a3e9a2d4c343224d15662cb85910c0a39fa296c38f225e2a143ce4491868a1212098c66b0c0a1a72066c0cd0262361c2758496819b19fc2ac8131019a14b45e8866b0bfa1242296c0cd0cfe))) (q (q (ReplayFast.packedGroup 6 0x1f6c3578809100a06b448487310ada03b427c85e6835b01a446788f9069a022603488f9119e022448488c30576170438989050e6206b448185df11e615f4480845111f5022603488c300d219fc04481ad120620f416541ad8cf21f541d188fc8113177403488f90ce20ca4347803111e6213c481406980d202240d683b31f420cfc13f43b3835a19e43ea87a90e2a01a404488290cfe19c419483b312a210342e382b10b4620ec4b882310af2098c4be851b08161692206c0690112257a1d9c95112be29044bd41ad92e60226034867106520ecc33c87df0e6610341a682d9035a02241588ef309360fc46578149029621046aa40899092299c31e82bb0e26007c531857d14b20224291c079195d06b6206834d1f4219e43ed86af0cfe06b41a38a410b46201c3bb87ef106106b616c86790fbe1ccc3ed86af0faa1e5c338884714ce298452d82bb0a46365469f90ff0e26165c1ec87b50bd206b46f0434d8b8a19fc1a6867f0aa20d1c52085a309a62be22a8c6790faa20bc52d440d8cfe275c1a385c70b4609fc263908f0cf21f544f883a313dd0ece034867113d6295c1d98ae114820ad456d871303622b721d9c9eb14ae171c33f8a4115b60d362ed89230f6a20f42d1427f8cf21f6c35789f713ae15b438e85e3125a27ca034c671065201a44258671065201a413f834d0cfe1e84165434d8d1e20ac392897a867f19e43ed86af13020aec389861d0e0625f213fc97300d319c419480690bbe41ec874863d07261542034c34d0cf21f543ba87e9067e15d403483b3164a0aec3988713088a2c84308827f162213742af8b06876719e43ea87970cfe19c41948519156a36540f98e590cae0e8c57f8ac50e620d0c20687b080d319c41948068867f19c419485dd11e61714034c6790fba1e443ea87650cfe213c4038af91632168c1d9834309ba2b2c0348c13067e2c42427c6790faa19fc28c8ab503e639643e185a306860e8c56247e98ce227c42e18519156a07cc5ca81270bde27ba1a6c671065219e442787d515b61d941a690e915aa049c1c187e8909f14642e18671156a07cc5ca81270bde2b52426c5091f51212e0ff834d103e43a2422c5df11e61262420cf571a5906c62be849a835b06c40d6835a907f13347b245e78bd2179c751483b85ce3964609883b067520f6263908e9077080439c42cb8b8a168a018c32920f607fc1a6863d151a423c018817d059520e626a81da906f296c1d28a5c906b2bfc0148afa906713445f448119022273a418cb2514c21c74590482f87462982415c34312e120a61a3895e8d53267c0d989ca8c23425430844ed89aa13b2034c87300d103be07786a8837303b40dc46d78c9a3032294c1010a51132632b86d68473132411c482780ba3a2a10dc0630435133e267909690470b946a548218af244d22cfc5c10b3d13360759170800f064400344ab899a12aa0dcc1910371084683d821084bb198c12e463d8c7a1ee22bac5750b921704591481f80ae3e4a40ec989068a259a40dcf571c0204fa40bc96d068a264240ac347068623a2409c8c7068623121c2c64b0709204616389ba844b168c11290d8901b2d742d1480b92ea132c4bc47598fb61abc3ac856c900f2be42678b188ef742ec13f46eb8ef6254a34ac6950caa045c3754803937a3a5c4e147ff931a0d144b447f18fe226323fecdf90ca91fde1d28bfc8feb264c1a2896e8fe30d0c4cd47ef8cd630323f6c1fb02b11a8e26984d11451184627582c91f52184435147e989a6120a3f3c02f07f91f86694865488f3134c23c47d99c2a0d923e8c27f09e2388c12346278a3627320dec0c1037a07a40d383650c4e1a823bbc77715f11f3e84b879f8cbe1e7a3a6c4d10e991f264b58345131d1f0e26884d315ed1efe58e84cf15f91ee617f8307025a17f23dbc0230bfa0c023dac7b5068e0d0c52a47b595820d1452b44ed838213b23d1c2ff0602079c67a415985d205623d0c4d312e91e7e3308b088ae3135432485708f2b303436e478d94ce0d145684787899a2bd20b3c4d502cd1dee1a2894e8eef132c58840b99a6a02e418f45718c9e13ac2b884668ee31c2c843476d9abe3e0c30583fa8e7b19b480b90690e791d7e08b812e859f0b3c6c4429d8b960a723abc66d0e521a74152831e8c07180c862475589a613445f547538bbe2e42276c4ed0a2502ce83480b285db19b480b88b905d91d463368e5e8e9f00c400f82028e9b134c5f2474b8062092a3a4c2e51ddd130e0b38115098511e626689b488af115c22e80d888ef11dc23c83fd1cc613023a2c01f2089182669a8ca686831a0c30442ed85da219c18f84f11a6a04f41a0802d21b91cf6176833b1a6a0c7a005c28b0015085635282148e7304540974609868a1d12303c6070c120362132c86704ca4564653472f8cb241f2279c4f30d3d0bd62fc85d505e91cae80185f91e7e392c3d74729a0be1a72392d0c915311c7e33585270ca91c6e06280d503911b7e36f87018e0210142018d048e0337bc2078d068dff3104201840f18cd1bf627886f98c261a8236ece5f02d9016e02d818480e3182c0384577899242da24fc0f505b90e86010831e870b193c329857686a7097c4ed40718d46070c06c80f71fb901be038806f030e126a0acc01d0609034616a80d0824b05a410781e7117903461d08675116d) (ReplayFast.packedGroup 6 0x1efc89b897a8f7f0b1c4e747b9865a44dc57c47b786521ed62c381148f0f12642c7878709ff13fc4c146fd81a6035437e44ff88f230b427f89808eef0fd45fa44ff8f3e19cc3ed86af16ba13fc84b87c90bca1ddc4af478786020ca418285d70d2e1dc42f189830f3e1d6433987db0d5e260430e82a70a1e0d923bbc61d056a1d223b8c5d71abe411c82480c30d4214141b247598ba6172c4b746858d0a1a3c539848514e91d2637587cf0d021a0c500464989ce411a15fd00508ea192415f47318062260a38ec71d1341199e2e686668c4313ec3e286208e371a0434189128c870b9c653820f01aa42ec37c452f8e8a007429744819d8a1202261ca7d0f9911de23b876e867f1364180833f21d912fe32183b68703130c1fe90f501aa404c25f4033870200ca2ddc6810d062cd22dac5bb0b6a183482346778cda0d7418c45398ae2425400b44bd803a19da23bc4eb02de1cc434f41f789d62aec329864d03ed0fbe29c8d370a2e30c21a7c3ef08ee0d3c3b7447789d6135438d847708e612f43f38e628e67192425d47318c963aea392c6830cfe2db238ec343132907de3ca8eba834f348c34e416d82da069c350403b807607da352c6990eda092c30686a08547194c32682a30dae3f6434f46998d3239f42da40118ce61f543b28797155e4054605801117e1191608c84d50c8904e6330865f02722f542218c068a5f14bc6d343818d4a0e0223ac5d50bf211d480286370c92308425d4475a00a095c23a47139d2e1fda381ce7d0d411b3633c816b0cae14c423c87d70f9a1a043418533166a1d64537467b8d061a044c545578aae0ce233bc33b041e0936069824d0671199e1a387c08c6318c470b42bd828e0af2318c99907221fc2315c6310c55191683890f509851906320805a8c8714443b84641815203040b64631868a0d1c59c462b94ee0d0c543461986863a62308c28102fa1a5a1c0c3f9070109f688d827c88eb192423a46078416175c32082a28bd3196432d89388b7b172c2e789488b6f19646ee44758baa11d42da43ad9d8a0eb22cbc6810d062d6a299c6810d062d7a298c5cb0b9e174c55b452788de0c4a206c7b903f207f43db4159872e05621b3c949071a24fa1aecf050d3d0b562ed8676822b045424d83271132125a128cf07059a357a0e0c531194105661db806e822b0d7412881c1022a05642f485d5221a0d9c17f8e590c56308416a4115822a0d760e082510baa103208ac251038217a42ea910d06ce18ac08a8c130602412416ac6510b6d045616a801d00aa0bec101812f0c32045419d90488383126c1ae81591b5e094419382ff1cb20c1c29384970ca23e4c10580190b2222ec28781c70382420430385331ca60d8461085bc8a67199c77383608a6337141e28dc886bb17a4298853f04020d7460985970a6616522cbc18706b914c61ae81870b2d0d761ae849a86fb0df42b0435d8c220d74193836086bb09441ae80ff209218642cb85310c6118660ff86188c6303fc24b867b0a1e1d2434b90811d12175c7d185910a4a199c72985bc8c333e8c6af461186ca094482488bb0b2e16543028d5e8bfb015c3af42518bfa094424d84970cf6142467b840c8bfb17a4128849706ce18c434b862b0d9a126a1cec547073917be6f08ddf078632ba2f4c327093513fe40b880c84a3094427f849a8b8324f44a3844312850e7655c839c8aa30d542a84579824e0be43fe42a18ace0a82299c66b0ebd14c640d82e503a1112e1338e2a86f70dec72b82a0881b3d0c24b4003807200dc001432180ae016418341d586420752203c2c907690ede2038579225232f2148cf85209a3822128c251093509767ae869e84a30c9c20681870cca0944037853302ff05fc1194251864e19940c385c1081a097412888c90aea15ec4e089570a3201e422583b684a30c9c2f38187081a11bc14882510af61e84776897a84a316443f6853304a225444af8079195608c44b8429188de19941938187081a0a442ba857b103208ca148c4d31dd909764d985c10bd20c9c0c3840d05222be4299857b04b90a4619385e7081a14c41cb838b215a27ba12ecafb158a296c12e8291043117a61938665101e08ca2f3ce9b1db60c1a2e0c3270cca20b41194579a2120f0465b4551933a15e42a841d185fe0c0402a81d08b730a7c309457993aa0c9c20685830cca061c2bac717046515b61c688a70c8915464ce89d509ff13fc24b4533a1d207fc293c81f060d13fe206832c87130e242dc440d864e39dc334882302261d22205c5170bdd0ece336846685df408429382ee8747134c3c34393958a2b241858aca86b7134c41943598f2e1d94299864309010d3615c8ca084130e943fc812707060822169cd8b05a643bc06c433f8c9a0bac3ca41ad83fe06b2165ccd11ffa1a820d6c1ad1cd909fe0ff907b21d20bfc1c983950bf906b674b8383024e00543288fec811341ec0ff80351fda194417485a9002901a60708b4e806301a44fa8adf120e19e43ef87330062299477981b3065a2c72018c06912fe01a456f81ad159e0d0c34189070cf21f7c39987dd0f221f543388afd065a2c743df81b30b4613fc1ad8619165e00c404441ad80d219e43ea8671065239640ff8afd01130e8c591406980d2230c03488f9119e19e43ef87330112239c1ac8ef3031e171c33f83470b46)) (q (ReplayFast.packedGroup 6 0x2242c38127025a05f430882110ea608b42738383054e1ca432e86730faa1d943d4848315fe0a7470f8835089a2fa2063ca25145a157c51340a3802605fc01880a30f6a2cac32f878d185a2d7480f909681472d7480f8615185a031c1408615185a407c08c8a5f14ca028c52e41198cbe4222063c0c703ea2b1c0f78ace818f281c5028a031402028e28d813a802705fc00c80310e2e045412881190b0e031c05181d70026299c59583450d06197c2678b1e802704542c380c70146407c0f88a630bae297c0098a5c83e31a0c13f41d7803200c408a817f0e2e094408c8587018e028c341901f21aa075c13f8a9a83af407c8448a97152a11342bb8a928147172c05140c7818e04542c3901f03ae07c45b581f596c610fc53941f1822a161c80f835503e209640fa8b5f16ae04a45b241f59d0a1f543ed87650d5e11f41c1820b0c92357c2f1861d0c360ad42268a7083e329b45a8843f169d075e2e986848233147c08a872b03ea00d40ff808904160be40f885a880273a143ea87db0eca1abc10481d70c92004a063c1150b0e046480f865704021a0c0638a4f149228e44f28a3f089a137c1a28f0c818f046480f82bf0d06031c52689e9148628ec1a284df0471031e3418485068a278c4ef80c713c10afe34189dd092228ba100c355140627f4500812913fd05fe1d1801911e6175c5ae85db0bbe16fc0bf82010503298c13fc3450b450806196851b0402299c58a823107ea1eaa100c5a31b660d141fa8a5c82ff2b3447985db0bae0cb456381ef15a100c60bf803104022b8c4778b5d16020afc5938b830c3109f62c0849a8403006410085db11e60c6a100c17f006208045808b31164e2e0c1894201893200640bf80311a322d7426c910316020804093862b11de0eb2100c32900322e54100833e82ff00640bf900b09b212620bfc13102fe12620fac27f0b2905fe00c88f30bae163a0b3c5d520d904ee2f283f5089a167a051c5d314cd006600c8e8703ea00640bf813b01461c7408a81670afa27144df89d10a4e27520b3c66b0bb218140b3859c827705fc00c81310cd6028c38e855104fa272429689be814700640fa813102fe028c264827d0bee1c9468c89d50f9a14643cc813b137d09f600c81f50262028c0bf89d0814719ac2ef81ff0afa20848708151050209f40518fe082cf059c34b417f80320bdc08a857d12f605fc330897683eb00640fa81150b02126400c81f506ea1fbc1c883810aa21fbc5c189d1072b0c4c4df439186ea0e0440583950ffe20741c887f4872b28c44064381803207d42be811486eb04c400c42f7826200c20fac01902621cc20d6c1f50b6d05765918afd06162c7200cc98309321e843cf801902fe25ea00cc0190f3e177c0ff815d12ea19cc3ea8765035a082458142e188e221ea15fcb5916da2da42938b528547177408a87af08ba400c28286a08253137c094425988e22d520bfc2c712e9031e2268576803312644c180190dae031c0bf879f09920b8412c8b5d0ce61f543e9879705460afc31f8b850d4e146447a42bf83ea332489b89d285472d744dc89c708e21a9c31389ce84b31e7c33989d70faa1ea44ac82c7098228b20bfc79f00321b5c06382e104b214c4264847902fe0a8c22186730d1220743e487d50a2e38943e581f508e211bc54f42a38a621ffc2cb909682ff11e429886eb0885031e151801905ee031c326817e8547126400c80c7022a0a8c2c386d709fd031e3988375018e0064175865104b2447c2eb85b504920fe44c1879f057d0dd600c82a30e610c6e2c3849485470bac17486510c9a194c12c820b0c0e0e542ca40c7818e1cc20eac5870935031e0ea801905ee07cc36b82590bae1a5c4c184c705461d243cf82d902d6031a151c79f05b205ac063811883ab006439886510bae0a8c10541c78a32377208cc5cb0ba627a200cc4990032071c3d14019838e006417f80550e7204bc0ea81191d75075600c81d5022a071c17f87450636161c27f431b8a3e175c3b885b5186e1db2063c0c714ce172c84b84ed0b75031e0b5831b1abe178c2e99097018e14ca18dc6730faa1c5411683750a66174c84b41d58e62175c0ae85d70a3e071c00c82ff00aa16d43a2875f0eda1a646cc86a0838f12641c08019024e0ca40ea811508e6071c3a2801d08f211d40ba8b5d0a5e197426a895d13a226fc23387690f360fbc53b8aa3157a0c6c5554467871e12021f7c1f508ce0fba26ac4790ce61f543cb87650f52135428985a7106d18fe1638a948b4f07d4851838f0f71144e3898af889ab11e44eb89571d2e28ac19684c193fa36ac51344738702163a233ccc918550e0624c801905fa0ca408a85130b0e1d1437e901309fe13ac26a838108e61304325843b08cd144e00e87450a3e175c105815d0d4a17f2276c2bb18a1110e33990970faa1a0431f86830b2e1e5c09d8b4c857f37d40b5867b0eb2425a00cc0190601031e15a83a88033006415f8329022a031c24c81c789d6135422c851309da071c33a86a082cf12bc34d40c7857e0c1406381e7093205742f0816709d6169c350416789d63cf40b340c7857e0c1424c854502b9006600c80bd018e41bc38b81c91c8e0ca462a8800857f0c041828787057e1edc0f989bf1392110c4e842bf8f6e1d3c24c81f3057e1e7c33987d50f2e1ee433987d50f2e) (ReplayFast.packedGroup 6 0x183403840a58932004400980a511e6189486240c7981230642af8c2e814b163c009801111e6175c2ed875105ca0c14095813d0ead028e3b28775018e134c2bc4035895a005a008c0130cda0b9400880350e7a436c3a28d35063e04e424c40358022004c33682e5014a126401a827d002636bc01a80110cda0b941a780a3200a14ba051c1d5006b126400982e5006a028c0088745027316b472686c880cb14940328654806b0044009866d05ca00d4052c2fd03a20c6201ac011003a00d4051821704f6030c7aa40a380260044172866d09321d447c0831e806b00440098daf006a0294616816b0e8a049c24c864501450296009866d002200d408b851f0b1d00d62c780110e8a04bc02b8035185a004c6d7816b024e12642d680a396ba11e411283ad137d026e04d8097017a03242c64035a23e09241054011802600d480b80110931019603284b52139004600880a303e6004c73b82e502c23fb409885ad0936160464a847909922d740ae871d13a2071c4ea4011893205d405181f3014a193c2368035002639dc0b0858f107212ec23c81690272059434780110fe105a60b489d082eb004c1728fed02c3028c052801302c21d3c0f385ad08f5058605180130cda1514068c6970a021a7a056d11f0031029624c80a500260b9433686550a2a39dc2b880a303e602b429280d102c2076c280907e82c32d7464a84790992057438e8ddd13a1057631885a281a3126c0b5858102b902b6009866d014607cc24c82e50caa15c40528515006a39dc23c816101a202b40b289d1170605a61ca89d482cb04e45ae85a30b8a20420b0c0a50b1d0576336817516ba11e426486cd13a22e0c4ea895d03ca438c1898a9c82b7030481f41198cda0d7418f40d18a5617e43818fa4815b1a3c38e8ab50fe1029600982e50cda195473b853f172900d6009803521b619b40528d290d3d029600982e5006a19b4304831f1f9a1cf201ac01305ca0c140f0866d02a2004c17280351fda0c1404d823f04de099c24c8751026205742c74035802619b417280350e7a436c69a831f117214943f08064806b3484009866d05ca00d432780a3208e034c1d040a3802639dc5ca40358cda069c32a401380260b9c0518339014a00d424c88f304d63b8a01ac49900260b9c051833b014a29ec0ad814d0672045482980351dc6034426e8269192e049c056811918062c5409287d50cf230d43698bf8824b1d943ba83a50eee12a208cc0a50026028c08a803509de3b8c1738339015a3fac0ad905301a223cc2f08a7b0e5a19ac32e829b04d2325c093833b08aa45d426e814d1e0e08b408c8125170623bc580847f0ed21d8c3d68773094e307c0148c1a824b045401a91251132325c17e8ee3054e23cc2df86791c3e1f5464b8127024a0584207840319fd05860b082210dfd058620784031a0504963d48765065a0e8c2418834823327e433c87d50eea031c17084d3112502b600980a3014a0b9c0ad8ee320a6034447985d70262163a052c01305ce028c19c9053015a02940fe826f04ce0d946d481190546180433a82cf0931046634b82e7067208f4122833b20a63d0c26d8e61077a0594258871f0df102960568013014622f40529003063a1292052c013015a22f408c80a5093104661738339047a091419d820f0ef6190a056c49900260294173833902c205fc71580ad0232140479f40ad80260294173833902c205fc71582a7015a07cc19d901b03d640bc0608103024a05a470c851f005e19541fd865d113e178c2a389830eb219e41d487d50fb61d94383890908f2254411582bd100505fe05183650026058424c82e70a1e142434b85570595058600982e7014622f424c833b014a083c10680d3018242ec1b286a105b617e425e415d8bf218dc22b85928147126400980a311e60b9c509815d04de0ce20aec013014605841738a1302ba04b4634833882c3126400982e70146284c2a288f282bb15640094129848a1ccc11b411985ce423c8058fff0676078412681248147004c17383291826396402a87390675019e0f18fc680630874876400f89ae058400740198c1a182c06c40138932004c3f780670032004c26b803103b6163a044c5d921e1019e00c884500631264009801909d600c401a811480630064009832903ee0c0423b83eb0935004e24c8031022a0064849801300ce388c16487d10b6613c46674067803223cc41285df0b1d004e018801911e616fc08a84d9038a004c01a84dd15a62c0458b8a69161e0d140338b3104620fd42af85690ef21df409387ad0e4606042d2814d0669019e0098a69162e006458089f911e6175c3618b26806b424c0e28ccf0fa2116c22c87d91dc61a8430682da802700c408a80890b0200d400980890cd619e43ed87dd0d5e1e4408c80671fd2028a08cc6790fba1e443ed86af0cd60462044c0310026022401a879f0ce61f543ba901f06aa0e4c0bf812906820c2c52d8af515e61cac26f855f02b904a65838af902522c420bfc0a3163104ee2ee81f305a5019e185806715fd046659280671631028e1638af6806b004c0188115003223cc84980351c461f441648ccf09e216cc09885810bc100d600c8031022a424c47981c5006a0226009858e806b11640de8ccf09de0c22009c031022a15f40188115003205fc80f80130146177c34b803503fe)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c6dd85990a8e40746cf40fd809a10148008dc681ef036c08180f701fa36f46808ca1006e085c08083af00fa367c1df81ef040a42c20f7c1ef1b9a03f465080f71a02085c080803701b601f41df823b1b86158c804823c820304046bf81db0d721bcc10b81011afe040c6de80db1e66370210bc0fd194204046bf80c1045907be07e8ca101ee340401b81011afe036c0f782171b9608fc858822500fa090e188814b1f86349a112c23f1b8a10ac10b8dcb020636f414680fd1942017407b8d01011e04046bf80db0d6608943c9818b1ae508fe0f78dc301ee34041ea8e53047b10246e3421783de040c6de828d01fa328402e80f71a0200dc04781011afe036c060842d032235a436587930d6e1b0437683eb047242c411e8827042e349c6c082b10369085e0808d7f032203dc68080fd194210b406d81031b7a0a340f7805d1ad21adc1f580c1047242c410b916920820de417d8e5a847b03f408080c501823e341884239994235fc11bc4e3045b0c4410ec14b0439089635981031b7a03f4650805d01ee340404781011afe0894114c4cd1b81089621584271b8a426c6e341ef98c6371421581031b7a0a3407e80f71a02036c1ef81ef040a085a10ecf811a4d085e0478ca100ba1b2c3608dbd0082367a0f7c1011afe076e0c8818b031a372c6b991591a9d04e66508dc903820f1c7b18dc2814b19a417283230c3e3762007c011014a076c80f82551bea131c0078c290f8619a419182e51f663a0402a81390299076e00881150b1208343e140b98b060452052c0a50172004433281db064e045403385830ae9076e263801122060832052c011014a02e209cc32305ca0bbc09c8214814b076c263868d0eaa1a8c840910306b61d3428c80a505761f0c54081ee814b134405241db898e076c05c42138cd20076191801c84231aa446540ad815a184a107c5cd1bd23882106c3230cd204542c1801c8413039475142058a8e0e5a100c565054a416a0fec901089a24220fcc4b91cf907de0498f9a83eb173489141f180222bc4037808d864615ec04641eb802207ac191817483d72b9c03781eb011b023400841ef848614d20f5c01103cb15ec0374003878a000c03e408181ca02020f0c585002106fe031809508461cea070cf5d1b0d033e19188b080eb0384127405180220b546348051037e01d40618ff705ea411a03ac055022a078403a81eb0496305c2fd80ce837f13648058c1700ca3fda028cc6900aa045402881e503de3f740df8ed083df01540f081eb1f32092a0f5c67d1825079663480552232030c7fb904702ea44020f1c5c909850586237816083af424413c850283ab01447b6820283a7161403741c78db21cdc2458429225614da0e2c03d00fa389c0728d82836318e40f141ad835a06c447541bd8346361a0d3c0d3034d06c615d82b111ed06b615a82b11255069e06082dc833309d416c4187859a39fa06bc0d71e45032606480bd184e362c16e4185865e034c07f82dc82ff3ae473f4175822a3c6a0b5cf85209a1a6a063c64b018d05a66e284291b9505960ff8fb2811b19a41728e81011a07ec7d941638cd200720b0c4d303a5057e0ec828f069502ce5cd8e7e805b19a401680b305e100ae015836282bb19bc18b41398426046200ec2e5003a3a0404681f91f6500761728139003a0c0c0f3814d862e416c18c80d3027904e61728fb31d0204b409c401d803a023618c8317011a3e02015c02b024504961c788d682472e1c85240b7871a02da08cc669018f194c18b40bf87160f742d740b7874e198c7368e790ed213743d280b70d3502e626884d3152d02de2f190a0814b134c5c040a38ba206b204dc265002101c60b1801080cf061c0084065928a004202dc05d017d00d60768ec68063184c82f843b0882192c5be401587ca0052015c1a10629009e2689006802f0a2c1ab82c0802719c4008c499002e004c008866d05ca136447987511c460b24013905321b6310c80b8867046a070c06c8e87125a02e40a6815f045a420c33b84dd0bc6181410285730ade0bb42368199220609c4015806d006223bc01a85790ed21d8c3d68773018e129c2d08c1e806b2f8c2558bf68063049c33c87d50fb61d940518707045200c415d8c03024a15e45f040318eea1d9464f8579094e2dfa015c5070209009e009866d05ca00c401a81fd03f214e40188011006a13647b680170592004c711875105ca16cc6bd802700563f1417e847b06da15cc4264035802200c441280170592004c71187511b5e026c0e185b30ede091c24d40318062005c009801111e60b9401a8e870bc100d6711866d0a4a18140328655076618e412540318362005e009801105ca005c86d901702be41a408c401780260044052801700e21264301905b0cda0b9426c8751104a423c3a781e700ce00c417e836c806313647e2803100b612dc22f4017893200d403880a50026004433682e509b223cc2f081fd03f23db400b812b05fa19da00bc4d91f8a061400b86dd005e048c03340178ae2005a01ac499014a07ec0ff8011002619b4172911509b223cc3a885410caa1a5401a82fd1f0202da01ac05b1f8a00d2038c0130e7a004400980a500e2126202dc03100b6014432040718cda0b9447985d90bae079c038812d05fa04e6386831680e31d4426c866d1f8a00c436e84eb0766) (ReplayFast.packedGroup 6 0x71c3b081c51b8a03bc6e18f630ac63732002c0051b8603dc6e4823f000a370c0ab8d7f03b604e407b8dc91942008401e840f1112340407a8dbd06ae370207ec3e71d3500160028ca101e234041f380f701fa3722080c01311c9001e1688d72800b055c6bf821d1a9e0634036802100ba000407b8dc901b6343c6e2841d020a03d46de81010d6e17c46dd81ed000e02540488dc71ae604840024007800e3702080c06d000204e407b8dc901b601f401d80390201001e03681571afe343c6e2810501ea36f407b8dc9083a017409c84cd0d66001c01d421d800203040a1c11d05ca050a010c1570002194432680c100420c420abc1571b8614240f7c3e5092d055e06280c3018211a40ab41678002194432686530186095412d816682af055c6804167866e36ea080c2fb1a4d00060808d010002370c0abc0f7017b103c6e440019ef20002003c3e50a8e01ba000c0bd018a000406180071b8a04040828d7f0966340407b8dc9080a103c6e38dc306e2055c35b839f0075055e00081011a0203dc6e484051b8e103c6e18ee1017a031406180071b8a04146bf84b31b7a04e43ae8157089a059c1f281f082af040468080f71b9200042028dc7096a04e40778dcd181e3b5a082cd01194203dc6e4813903560874082804d0dce1bc415384e30d66103c6e1815702b710542028d730aaa371a0abc08f01ee372420e806301b6313427a84f902b6128420284111b8e12e46b9818b036a055c3c9834921d504060038dc5000203dc6e480f101ea03cc02681011b8607bc01d83e5040907be00080071b8a03c4079804d0202370c35980f31afe03d46de80f703de3722114c547171d07be20e806302720f946e08357099a0d7c43c410181e635fc07a8dbd01e2328407b8dc91b8a1074031813901b60314061803d1b7e01f42a686b30d7a1adc3b081010c2a185c6e686131b82063c8b784031b7616c46e3410181ee37240798d7f01ea36f420e80630272036c20184531b8e13d40658d73012208a2026cd7f04863282003c001018a0f641508f848003031400080071b8a0f6403f83bb070a396a003c0c10186031407b8dc91b9613dc6bf84691a0203e4650803701fe36f409c80071b8e113420781011b8637341b8828d009a3a7c1cf8b8e809b37242078dc31b7a095412f825b1b3e36ec02c8c78800f03dc6e484f71afe030406180c508d2091a000c0f71b92372c0f78dc5000234040268d7f044a001c080c0ff1b7a023c03180f71b92107c06d80c50182103c11c8dc31b760dc414383fd0b32040476687110d9642f40cb8d4f22b635ca080c371203a0e7c6cf404d800e023c03180f71b92107c06d80c5032208dc39d86cb043a3b346508405081e03ec6e38dc31b7a01341f48100846f001c07b8dc9046e328407d8dbd050e36ec11280f71b9208e62078c3706e2370a11bc19101ee372420f80c5043a1e04202840f1b8e08e46e1421d80da06ac09c80c1046d001e07b8dc9044a37341258dbd01f6328407f8d7f00c604e407b8dc90182001c10e87f30eba08de35b8236843b092c6de80ff1afe064407d8ca101ee372420f80c50bd6103c6e1821d0f0208e627284a1218d087609c80c11d921adc2b584e3043a353a003cd7f011e03dc6e481390182001c35982388497023c03180f71b92107c09c80db051a03bc3ad87930c1e066c6b9800d9a6a353a000c1ef1b8a018c6e5813901ee372407a80f31b7a35fc0008dc7012a00346e6828d0c2e00d2006cdc701ee37246e584031b86371c04a80f31afe064407a8dbd01e2328403180f71b9204e406280c3001a36ec14386ab006a153430a86131f060f94037400d80a6371c0798d7f01ea36f407880f71b92003401d826d18f100ee6508b8f0076367a006c09500c603dc6e4841f04521aca000c0f31afe064407a8dbd00c603dc6e4841f0272036c000845301de18546e6824d1b760a1c2f8800d1d92092a126cc3706fa328a006c0f51b7a018c06d80c5001a0da43658dc31d9a014c1f28100849704e407b8dc901ea36f40778dcd083e036c60784530c2a03cc6bf819101e2328406280c107561eec245854d1a9e328c6dd854b0f0613942508bdb07f61954017866d028500060798d7f01e2328403180f71b92107c09c80db0eb6000407a8dbd048b0a2c6e041ef83de09146e383770496340407a824c8497372c0f782451b8e0ddc1258ca101f609361268dbc849709146e380b50272036c1288dbd01fe35fc1258d2702963dfc271425186ee093614682871b9a30dc6dd424b848a371c05a80f71b92107c12586b30efe3fbc719424b80da04e406084e31f020c42123c4051a01091607b8dc9080a100c6808dc301ea36f4146824483df03dc6e48dcb027207bc68080f101ea03cc6de824701de092c6e68dc7047642ba123cca100ba35fc07b8dc9083e04e406d875b0003000430782470621000602e875d0eb61adc003800100f9092e09c80f71b9203bc8b58dcc8493183c123cd351ae5091611d8dcc844b10146e341ef81ee3724062840f1ee6370a09cc1ef077e03dc6e480c5044a08ec2b18139201203c4380422583de031411282451b863d8c2b3869a848b03dc6e483c7194208fe0789104844b03dc6e481ef077e343c7298dc3042f100c6e341ef877e03dc081cdc9038237141e08ccb1b8504061b88c3707fa)) (q (ReplayFast.packedGroup 6 0x44c7828dcb010632842078dc90a2235fc0c881b70de21adc27180a1a16210c47b78ee4805700ac1f5849680af001427186b90de6056a015cdc90002028401581ef1b86015c02fc001081e3d546804057800a07bc6e18e270d721bcc35986e30db201b46bf80ed092e0efc0938001081e34040b9817d1ae602440c581b709ee372c7e18d4f00ae04d47fa805f127e100c6d840a19b92125c05080ab87ca370a050c0a11e323282050c0050002389c35986d9220e072c0d0819f1a9e3aac6b9405f81da00140008ca100ba00f471388890d661ae41aa86f3036e111c3c98285055e0b746de405783d21a5a01bc5950b2618d4114402b9e2e3282012ce09093900160128dc907d600146bf80251b92144402f80051afe00946e4851100ae118402b802b1a02002c650803701ba017404780251b9200146bf861504a618d46e68dbd051a014405086bf0d8e1c8416283551da214a40c4913d1b95014612a825b04be36ec0288d9e80773c646bf402b807600146bf802b02f600946e4805700eb3dbc2304057804a0fac6e4403b800a35fc01285111b9100ae0128dc9000a35fc000802b0a22072a015cf4b194200146bf81a100ea353a012c025005600146bf8001018e143c0e54025805600940028d7f0156000401580051afe031c0e480d5015e02d41aa802518fe015c6e282550d2e3db413b8dbd171e3c3c01d40c7804a3d2c00280c71afd03560158025000a35fc0558025005631fc65080e906aa015c6e2841d00c63db434b8d9f04e209dc07740c78342353c0128ca100eb051c03a402b804a00146bf800102ee349c0638ca1028e353c0d080d5039e0504015849881df36f45c78e8f1b75035601280051afe031c65080e902e235cc0bd80571b8a107403180010a12372c34b819701aa370c0298f1d05be02a401d8dbd04e21adc2f88dba81ab085c0028d7f004a05ec34b80c7194203a40bb8d2702e235cc08580571b8a10740318d111b7635b46e040c79e96009202bc0251e9600940028d7f00ae01d618e8d2680bf04540e640579942015c6e180051afe051c6a781a101f634e401783d90282031c1e383b90a3a01ba02bc025000a35fc18e8d27028e353c0d080fb079e05040638e5b11e100968828dc3004a03547b991051b8603bc02b8d4f000a35fc01281a31b9611146e281c109160f940f54057a20a370c020c0011c7100968828dc3008203bc6a7805f1a02038c0028d7f00023de465081471a4e015c6e0807503920cbc01281790a1235cc34b8dcb021a107c2028d6d1b8e36ec1b885ab053609ac19e824e80eb00146bf91051b8601040778d4f1ef232840a38d2700ae01d428788990d2e04bc7c9854904ea079a03ac041000a35fc0778d4f000244146e18f791942051c6938dc100be340407181cb02de40646b9810d01e2372c20f84051ada371c6dd85ab053609ac03a40f181c600046878dc5083a35b46dd829b026e0892077c0051afe06840a081230021010600091051b8638e422280051afe03c46a781a100820efc0e0836f01f60ee40a080c71cb501066808001220a370c71c8ca1006e36f40778d9f171e010477d87b281df03d407791051b86091c6e3809d06e201642a3840d1f9d03d60788d4f000a35ac6bf40f181de00048828dc31c7232840028d7f028e349c0b78d73032634040788ca100ba36f4047823b0b3637346cf8b8f1ea103c61f28d01088a070407882b301e70dc411240f19b7a34042a385431b3e2e3c141835281df00048828dc31c7232841f280ef1a9e051c3fd8d2681df0f940028d7f0002068408a81c881b734e46a740d38002391a002c005009b3284005cf791b86002c1f68dc9081e00d67a58d00801700040454005835601b40a583111a4e044c002800b027e04f40ae80d51ec63c0c1dd8dc31b8e0f5400bc4031b91002e002806d035601340a58d270622002c00b81d101a605a46e581910226039402e82ff006a04fc24c8669062d00d66e08d73012206ac27a84d91132060c7758dbd06ae20fa00bc06d035608b2005c06d035634d4188400580da06ac0a58d2706220b947ab40018182000407c800b1a0203c4079800b1a0203c465080f51b7a00146e580f91afe064407b8dc909ee04e406d80351b7603bc12a826d171e005c6e0403580ba064427b841f01260a1c2a585f1006a1bcc35b81bb05760202077c00b1a0203c4650805d01ea36f40028dcb01f235fc0c880f71b9213dc20f80010ca2193432980db01860cdc6b98dc101220d5c750400b81ee37242078dc3001603dc6e480c5080a03ba07cc0c1018603142348d01001603dc6e4840f080a370c077d0c71b8d002e250800a8043103c6e1400b81ee37240028dcb083e000409c80db0042340404780ef1afe03e407f8ca11b7a017401b810501f6353c08e8ff51ae6059c0508dc100161afa08ec03700ba023c37386e90d6e1b1405d84c505520282082c0051b9606746e040fb823a34e2077cdc1000a372c0c880f71b9213dc0d5800101b6030407781b703720d5c6de80fb01e7050c18840ef800a372c0c880f71b9213dc20f86ed0efe1392010c0f71b9200146e5841f01b603c407a80f3194236f46bf805d004237041ab828b03720924376402181ee37240028dcb01e635fc27b80f51b7a03c4650813901b603146a7831105ae1bc437686f50d6e) (ReplayFast.packedGroup 6 0x36f42208dcd03ee41546dd40358082006a017c0df01ca0d34680401b8002006c2198021005e118a010c3e5004100be6e180091b8e141c00b402187d6006e6e18009002e371a00cc3d90002006401e843d076a007c7c28001003237246878dc3093a15ec0438ca1078e01ba00cc43d0a0e0f5423140098032340400480028033006c6bf8005001237240768019087200ea00cc03f0012372400d8d7f0056349c01a80191b8a38cc729909b09420f6c6b982d11941006601f801b005600646508c7f196600842808181210212e4892402180323284659825518fe011c0048dc9083a018c01f801b1afe03b40158d27019635cc0c080910216062c26b83ff1b8235b46dd85b120aa37346de82990c2e1ad200cc0091b9200d401f801b1afe00ac693801909ea032c3f18d72803300140048dc90042370c71386b90de61074031803f003635fc076809d0002014406c828500f635cc25c81f907fe00bc00f837f003205b420980a880f702440c58208807f006c6bf80091b9203b4002803b9b96064427b81b7000a00846e186f10d6e389c02640358042370c1df83c11ca63712004c01b1afe10bc00483771eed006e03d8dc9003600ec6e2401b800a00846e180351942389c35b80e900ba023c68080a11a9e34e401f81a1003635cc04880af032a3702057c41d013a000439d828501b210ec6e681f7051a36ec82a8dbc8143107405080050042370c01a8ca11c4e1acc36c86b701d2017400085371b96142406581371ae60a1404881930e7502860158d27020e042406d4035806a023e010808e813f14dc24586e10e823e42010c0af1a020084001403f823634e2010c0b5085e0f7c05040078056349c0d081a5000e35fa006cca1001a367c00280010c2a18d43148dbd171e3734073828d075e1aec39086ad0586340412a8fca801b151c1f08396800700ac6938003021635cc084800c8007372411280bd194200846e480e30056349c01f809f000a02d46e286d5000502f67bc802180423722057c0011fc202741b8840d1f95028600483311afd023e6e1840f1b9201ee21783eb0661017e0008f71173a2172004cdc5085e0004004805f19420fb46e7846508c6372c0478d01008e02a44128c7e80bf039402f86b90de610bc000807b07d6118a03dc00509ea141c0db81911b95017e072802b1a4e00e4036842f000a000403d807d077e42c42328371073e18d45c740099b8a06ac0158d27000a35cc085818b00be328401c80e500121bc437786b70dca01f40aa80af216100260d58dc500be3284072802b1a4e00e46b9818b085e11141f98005000206dc27a8463077e0f7c03e82d11b861acc35b8c530e6e1b6400481351f22353c0d4816880bf35cc217802b00020fb46e784631b96143402f8d01008e06040534009800210bc0158d270dce054c0048dbd0a420c3a004c02b1a4e042c0c586e702aa1284000868b014237340048e331b8900260c5809100c610ac00440a1800a0a7c6de80a11b8102be25083e2814303ac799408f89ea023c2888d7e811f023c21480630056349c00280010322037c75181b7050a1bc434586db034a353c2458c0480bf00ac693803f011e10a403184f5000a042c0cb85111afe037c20a8d711d461bbc12a82850dca05540a984a1065608bc12b874b1b7500f601e836f07a2101c4784057880a0e640298d0080a300140d481a31a9e0b5c6bf403d9b8637242018dc700770f64729402b8056014401d8f131b8500ee01d8d01007a08f2024c07f0a0e3ea4820403d80560144729403b800200ec7aa402b80a200ac6e480491b8600ec0008fe11c0603cc680402b80a200ac6e1803b0ff500ae01585111afe141c6e580011e2e32840728dc5000a0f0c01e807d0d66071c6a781131eae1d4409e40518056013e24980108093017c01dc02b09ea001401d8d01009e05dc0b98d7f1ae6062c0288dc30092372407681b70de21adc71380d3194101260288dc3007634040bb8d7f02e635cc0c5802b09b213d400280010092328401e80e5036e1bc435b80a100f9014601d8d0102ee35fc0b98d730316013c015800100a2035402b8081810a328202bc4f5000a03940db86f10de61adc02b8d9f075e36f46958cb080af2e4c139826d03ae36f46dd81690a95014601d8d0102ee35fc0b98d730316024401584f5000a372407681b70de21bd435b876100a23714031841d1d4603f465081c1010240c422982ad1b3e3e546de4051800201441e98ca080a300ec68081771afe05cc6b9818b005613d40028dc901da06dc37886b709b2000402890311e72367a028c06d007634040bb80bd005500ee01584f50076370c0288ca1015e35fc0638d73013203bc6e48057077e07041b7863d0565015e06e800509c6015c35c8dcb0de61bea077c03b1b8600ac1ef8cb10a860e5a06ac4d9079a10c4200908f08c9031e057809f005613646e940bd90de343c0e040af80a200ac0b78d73015e35ac6a740af8a22020c05740b587a2394a057cdc919420014359840509c6371c1df8e530381020e00286d91d55014601d80fd1b85010e6e6828d1b7900ee02180dd01be00ec65040438056020c6a78043009202f2021c043070613d400280011942103c6e485111afe063416b8d710de21adc27183bf216210c47728d3d00a236f2041c3830056136427a80050002))) (q (q (ReplayFast.packedGroup 6 0x5e50a8a3b12b6005c526801314a619a419182e510863ecc7408a2f001e238c093812d025606cc74b8317029a1d940ef878b042a3a0c521402b8b16074a010c0590739005e4ad804f00220084421866511e6005c06180c1018a27dc0058e811f66026c09681b10a8a16cc10140178cca1a7447980210116007c03f8d870a0e0edc4fb8543002d00860158021002100ae1918010804f0c8c010c49302e9007e0378011003e0c344f6401f8022255408a8a09005603340ff89db068e009c2a2858503e2007c4798021143d00ae32d8a18804f00440ff858513b617340f8402583c201ba010c44d004d007e0f8846b1411006606b8fbc801b2b24008800d0032160c10940198b120036006801f0b0a006200fc01f16ca280c0108b410576245403c822b0e121f1c311402183e6004c5b3830d1591007e08a8b36803719f4657401980222b241918b4114062d84002838d122a01e400b8cb71db63a6c0674017864619a417283211f1100360098b66801713ac6c380108013196472a87eb0e5e07cc3b590a8800f35042a981dd0e7d00160028011152e2bdc1918165041a2e04003857f02c5001e5f58005152e2bdc008832302ca2f9417282ff03e619a4514800f000e099c0048343202e2d3a004c2bb0b921ac43828e7b044d001e5f58a29057600440038323126e28a400885831756012c291400795ee004424b85890425001657b80051702225c11a400595ee00245a780050d022f7462189b6800b00245a78011000a2fac0078323000d0016002828917d10026002834711222254007868300122fac2e682b700162fb432b90970482375c33390070cbe13841a48421091e4182005c00917d60adc2e68683068e0d5412a800f06460b6462787b10f7a3e7c86240098d0600445148347001e16142bf8be517ce145c0514005802200140048a290b0a15fc5f2826117cd0016004800f17d6002c0028bec80170adc11885c70cfe0d1c32b87e50d26425c80387a70e3218ec2d2840504c500262cc825500d226da003c2b7068e0d5412a8e5905b207cc627820e800b2fac15b823106560d5412a82d90149000e33e8010800300840008dc9000a000c21b8d7e800300246e390af0002001411d836f076a10f40124001800200f40024001801600140008431001a1192002c0031afe00140158f371a7100160158d271a9e04240048dc71b8a108c0018d7f000a00040038dc9002e370c2048d01003242c404f8dcb07d6006a00cc0031c8235fa00bcd4f000e37246e28019002e340200dc50b1739005e0018d7f002e03740158d27021200246e38423000635fc04a800500020f7c2888461173a017c6e5819b006e3ada00ccd4f000e37240018d7f091205ec1ef851100e9001e0048dc7000635fc20284031a02370c02984191ae6001c07480179c8a3282003c4450056349c0018d7f000a391465081c1007201f404186b28007001400c8191000e372407684f7036e1bc400180071b92005c6e1801b0012371c1b780568007006c00380031a02007c15c81c0803f1adc0038dc901da00ac693800500162f5c650401b8156005e0048dc7002e001e00c81910012371c0158d27000a00d46e18045000e006c1df83ed07aa32846e280e500fa1adc0df401b806a370c0048dc7003600d400f8dc5005e321c858401f8002007a017c0070056349c01a8dc3008a00640c880091b8e001401781bf0d6e01f4026401f9eea007c218803b1ee223cc053403b80d61c2a003c04d07d601b401a8001000e42c421880371dc9001e01a8dc3003200040038dc5086201242314007800a00ac6938045016201f435982850012371c21280011b7e071c2a68d4f048a36f4003803b086a18b4056806e807737342f5803703e1001e0048dc7034a39ac00340378c6a18a40214035803200ac693800500760efc01b8d4f006a2c2c36d86f1007e02c416b84f5092d00fe00c80371a9e00d40158d27021200ec1df80091b8e10940c88095000a3adc24380e51b7a44846504035891600d201bc03b077e00246e38019084a064404a802b1a4e00140428ca100ba00e4072803f1ae6069463180471b8a0dac0208827041206fc27a84df1d920ec42a6803708c201462c28396808f00ec0428ca1007e35cc072805d077e00246e38019084a064404a800518c6371402883a7008e082436884f50f0a118430a86290be63732028c085007e35cc02380091b8e021465080e500ba00642128191012a13a2023c1a500830264000828501b210d46e682991b8100fe65080e50056349c02e80091b8e00642128191012a0014251862f1bd61ba437180bb0dda0a140da835505563c546de403b807635cc04c803f034a02040048dc7003210940c8802b1a4e0014000805d0072039403e86b30d721cdc39a811f0de60a140db80d9086a10c46e68dc506d637ec7dc84df0bda0fda01fc0190056349c0028d4f010a328401c80e500fa1acc0e38034807700640048dc70056349c25182d1010100d66318dc48037102468040199b960064010801b0206372c01080011b25006e6e580210002364c002802b1a4e372c01a8ca10072039403e86b30db2006c6a78109031a04ca00dcdcb0036000c680805300323714002802b1a4e00d4650803901ca01f435986b70352076c04b80091b8e108c031809500021e4c142824501b2) (ReplayFast.packedGroup 6 0x3c49c8949057600ba007c06118aa0e2c89b8d8d1ab232dc6ed8def1a6235d43ce818d021201dc03981d9051e01ec3a3821b08360f22006c029124d001e2b18f7d1c11000e008867d0022439c0038003001a005c008802b0b22003c01880130cca09742ff83f119120f941df817f000235646ad8c85083a03a411182211aaa353401a8d5301260a3c0208d45006600fc6b085530d9e06bc49d403f80560044332829f1176355c39482d9031e166412a815e806700440bf80010cca00ac12e8c85044635541108d4d006a354c14781d9012603a42ff8d5b083a0da46238c45191216441df8fff007e36fc48488ff005a016c33182e30066240a020c00d00560044332818518ba17d201fcc8501d206ac0d781b301761c9c1a88372806b4124880844a800f000c0068017001e00c401a802b000e11345864007805616441f88013007e0f941df85ff0082001c1eb8b2a800f11bc32d801102fe0004332825d0b92011423e8d2f070e049c0a28147008630ec65c878b0f1e1e2424687970d5e0444183800703e6187451e9015054e0d8456e40458b9211bc32d801102fe00043b487630eca1e6c357878b008606ac0d98149225a30ec65c8387091a0444003861d054e087c807901515b9001e14b80068087004484584fc808300ac2268b24807f00ac2268afe806b00c4015800d03f900ce28b8044802700ac22680128063004484580110056005c2c8800f07e20fac006866504ba05fc00180311e92002408784fb024e1e2c3b289ef1a5e28e42058a36806300c45c6801080630044007800d00061994310803118ba08ca018c02b002e16441f58de3030a00c41088d90806300ac00880170b220fac6f181a701ae00c40cc8042806300ac00b859107d60f942ff82ff060e194417482eb025a378c015801101ae069c064803f1cfe00cc14f8030801b0044191804100221994873801c800b3b6c74d88b0800700443328003001a00d41068b97124a284400e858300de01e4191800500763ecc1c68edb196d01162e48646806b003458c8005160a00d41eb8b1a806b000c00880b915b100560c38010801b004404680030022162408a8ad8800700ac00883550006003416c80d7006a07fc881857b098e39fc2f185b90a3e082c00a83831dd20c1c002812709061da43578b1f0c662baa006c0030022023400640419f66006e00883230af60b9433281fb01660c5a006c047002200340bf80e100060104015866500363de47d78edb0186082c394401b8cfa2e3c0ff8901008a006c6aa81491b09011e008800d06aa000c0158665037a07340e790cb01861ca42eb8043a1e200fa006c0110af6000e008867d0022439c0088003001a0d0c34180410056164410983f1030e003c002865b008e2c6c5c781f30085011e008802b0b220fac1f2866506aa0b6406b81a7007e1a7c73f85b90c1a420424f84af0dbd010e58f81e31631000e015809b0086000c6098e59024e07cc00b800f000a2c6c58f8b19160a053c8214017802e0042022c2bb05622ac2020c0411492010e87380108083004451a84970b1200141eb8a468057004433e802a807f1994279403d872e0024149912c80770b9414a903d019d00e62f78001044632da015c011005618a470485070b16125a015c011007215fc2c5802b0076179c1db403b8522004201cc0110b16014201bc3bf1ed61bdc10383bf0bde45a4820857b0e9d00be2698aac805b00bc0168038805f00dc017800d0016244c4878471022a242c40988151e121c3c48d8313122d00e601c891d121e00bc00680110cca124c01281e1122e002c48984cb0afe246405b89108073172c01b8025005e003400589130e36243c26587cd0ece384c4884037802200bc249800c805f004401b8585122e162c012802f123202fc4884037922200dc012891d08a200bc48c83a709a20e244874037805e2464487801107ae162448b402f802215ec48b857f123a0ccc487402d8cb6243a014c921193e15b448f4025802200940e981f0804b004447d8615004a24cc19181e50b22147c2eb802d05ca0c8c334814d06190096012803900dd0096008806f005e00dc4768009004a07c40fa87bd0f5208640148de9121900e601281f100221794017403780de004447d803583fe0c32017c57b12610026008802f0016236c3408027001100be46e80110072004c017803711bd002601788df0072004c2e480350076002446b4039802200e401dc4d311ad00e6460803909b2124c01788df2016238428c85c30076007c01a802f11be0e2c397403991ba00ec268803880772304340867f11b6113c4704039805e237c2e780350cb21fac3b588d911ae049473640378666235a004c125001100d646b8011006a23341a38345006d00d6460803511ba00e4469834311a2236401788df08de0c4c19988e1002602240944039805e0834467403791a2019c469403589261a44347802f11be007c08a88d3068e0d0c46088cd11a2004446b838d006a1d0c3c5807100ca00dc46e8f0911c23bc446c4037871a1a4422482f306660f2c26e8013114a368409d8416806b1e5c1ac855d0a7500be01b8035005e0454469834711821c3c46640378022124c0174035820200bc00588db0d0223640f080130926007c0b088d6805f040400bc589092d004e4fb801314a6005c08a85890419)) (q (ReplayFast.packedGroup 4 0x1c009905300ca003c000800905f6015400886650006002c0d881f309263a6c08a801504ba00ac26c88f30256008c2df854506f61a1c703859100de075416481c3007a00e42f78017001a0aec1b3401780f232ec2048c608027000400480110cca000c00581b11bca001c26c88f3025615143ca81d50305001e000800900aa000c00884931d36199401587450ebe04bc29f8f5b0b2201bc003855b0a9e0eda007c0090022000c2498115005619940cc80d08013000c008849300023a6c08a802b0cca003c00480190d3e39fc280807f22060562004c0030022003c24986651bca000474d801504ba2e3c00f803d0e1e0022007c0110006124c08a80011d36005401582d9171e003c00180110926000474d866504ba379401e400f8022000c24980011d36045400a802b05b22e3c00f86651cb215ec0b5800f022e1e5400488f3025a150c25f400980020044332800f0006124c2bd816b1d3617f4004400f8022000c24986650af605ac0008e9b0a7a00261db85071b0d000618380110006124c08a86651bca097401581f31db63154004802500020b640d68021006d000600880030926199412e81151826379476d8c55004a002c38d802d001206c40f9801509ea00ac0ff8301040a16f42c885e905d604c43ca8151211a170400683430002) (ReplayFast.packedGroup 1 0x22000c01380011f66000c008849300020014172866500360074037803b05920c941db85071c12080408c85608003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28500 : (runProg 6 (evenMask 217) (s28500,get4 s28500 0) p28500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h27 h28 h38 h52 h64 h76 h84 h90 h94 h95 h106 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28500 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3976 u14 14) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z910 90),(R Z5107 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1923,(R Z5792 u107 107),Z1923,Z1923⟩,⟨(R u127 Z2859 127),Z7800,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z166,(R Z4475 u106 106),Z166,Z166⟩,⟨(R Z1127 u94 94),Z5240,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2161,Z6743,Z2161,Z2161⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z4806 u27 27) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5471 u27 27) u106 106),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u108 Z2481 108),(R Z6961 u28 28),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3505⟩,⟨⟨(R Z701 u94 94),(R (R Z4963 u14 14) u27 27),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1706,(R Z5610 u106 106),Z1706,Z1706⟩,⟨(R u116 Z2698 116),Z7416,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4054 u14 14),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z5132 u84 84),Z973,Z973⟩,⟨(R u7 Z1987 7),Z5835,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z2903 u52 52) u64 64)⟩,⟨⟨(R Z268 u14 14),(R Z4610 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1167 71),(R Z5282 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z6808 u28 28),Z2295,Z2295⟩,(R (R u127 (R (R Z3261 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z430 65),(R (R Z4829 u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1421 90),(R Z5494 u27 27),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u121 Z2541 121),Z7088,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩,⟨⟨(R u71 Z736 71),(R Z4989 u14 14),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1764 u102 102) u106 106),Z5647,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2741,Z7494,Z2741,Z2741⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4176 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R Z5168 u84 84),Z1054,Z1054⟩,⟨(R u71 Z2023 71),Z6149,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4733 u14 14) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5418 u27 27),Z1203,Z1203⟩,⟨(R Z2345 u125 125),(R Z6847 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3373⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4866 u76 76) u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5525,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2593,Z7158,Z2593,Z2593⟩,Z3651⟩,⟨⟨Z794,(R (R Z5023 u14 14) u107 107),Z794,Z794⟩,⟨Z1819,Z5683,Z1819,Z1819⟩,⟨(R u62 Z2774 62),(R (R Z7588 u28 28) u95 95),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4346 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1098,(R Z5216 u27 27),Z1098,Z1098⟩,⟨(R Z2077 u102 102),(R Z6721 u28 28),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z337 7),(R (R Z4764 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1235,(R Z5440 u27 27),Z1235,Z1235⟩,⟨Z2406,(R Z6891 u28 28),Z2406,Z2406⟩,Z3430⟩,⟨⟨Z632,(R Z4923 u14 14),Z632,Z632⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5566,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2644 116),(R Z7256 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3696⟩,⟨⟨(R u65 Z843 65),(R Z5065 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1856 116),(R Z5765 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R Z2821 u102 102),(R Z7690 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3991 u27 27) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u27 27),(R Z5115 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u38 Z1931 38),(R Z5805 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2864,Z7824,Z2864,Z2864⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4486,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5248 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2206,Z6757,Z2206,Z2206⟩,(R u62 Z3183 62)⟩,⟨⟨(R u1 Z389 1),(R (R Z4810 u27 27) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R (R Z5476 u27 27) u107 107),Z1369,Z1369⟩,⟨(R u108 Z2487 108),(R Z6996 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3515⟩,⟨⟨Z705,(R (R Z4969 u14 14) u106 106),Z705,Z705⟩,⟨(R u38 Z1723 38),(R Z5617 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u116 Z2706 116),Z7438,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4098 u14 14),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5150 u84 84) u106 106),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z5850,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z2910 116)⟩,⟨⟨(R Z296 u102 102),Z4623,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1183,Z5289,Z1183,Z1183⟩,⟨Z2319,Z6818,Z2319,Z2319⟩,Z3322⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4834 u76 76),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5499 u27 27),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2548 121),Z7100,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩,⟨⟨(R u71 Z749 71),(R Z4996 u14 14),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R Z5664 u106 106),Z1779,Z1779⟩,⟨Z2749,Z7516,Z2749,Z2749⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4196 u27 27),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1067,(R Z5173 u84 84),Z1067,Z1067⟩,⟨(R u38 Z2041 38),Z6305,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5424 u27 27),Z1210,Z1210⟩,⟨(R u62 Z2351 62),Z6860,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3382⟩,⟨⟨Z551,(R Z4891 u76 76),Z551,Z551⟩,⟨Z1555,Z5529,Z1555,Z1555⟩,⟨Z2605,Z7203,Z2605,Z2605⟩,Z3661⟩,⟨⟨(R Z805 u76 76),(R Z5034 u14 14),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5693,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u62 Z2783 62),(R Z7592 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4354 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,(R Z5220 u27 27),Z1105,Z1105⟩,⟨Z2081,Z6726,Z2081,Z2081⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z341 7),(R Z4770 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5446 u27 27),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2427 u63 63),Z6895,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3446⟩,⟨⟨Z647,(R Z4931 u14 14),Z647,Z647⟩,⟨(R u1 Z1663 1),Z5575,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2648 116),Z7269,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3712⟩,⟨⟨(R u65 Z851 65),(R Z5070 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1860 116),(R Z5770 u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2829,Z7718,Z2829,Z2829⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4014 u76 76) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,(R Z5120 u84 84),Z956,Z956⟩,⟨(R u38 Z1940 38),(R Z5812 u107 107),(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u127 Z2869 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4561 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),Z5254,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2212 u44 44),Z6782,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u1 Z402 1),(R (R Z4817 u76 76) u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,(R Z5482 u27 27),Z1381,Z1381⟩,⟨(R u108 Z2498 108),Z7048,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3524⟩,⟨⟨(R u7 Z714 7),(R Z4975 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1731 38),Z5628,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u116 (R Z2715 u84 84) 116),(R Z7448 u28 28),(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4131 u27 27) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5155 u84 84) u106 106),Z1032,Z1032⟩,⟨(R u71 Z2010 71),Z5864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u7 Z305 7),Z4655,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1193,Z5295,Z1193,Z1193⟩,⟨Z2325,Z6831,Z2325,Z2325⟩,Z3337⟩,⟨⟨Z493,(R Z4844 u76 76),Z493,Z493⟩,⟨Z1461,(R Z5504 u27 27),Z1461,Z1461⟩,⟨Z2560,(R Z7129 u28 28),Z2560,Z2560⟩,Z3618⟩,⟨⟨Z775,(R Z5000 u14 14),Z775,Z775⟩,⟨Z1791,(R Z5668 u106 106),Z1791,Z1791⟩,⟨Z2761,Z7539,Z2761,Z2761⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4330 u27 27) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,(R Z5187 u84 84),Z1074,Z1074⟩,⟨Z2047,(R Z6495 u28 28),Z2047,Z2047⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z329 71),(R (R Z4754 u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,(R Z5428 u27 27),Z1223,Z1223⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6875,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3388⟩,⟨⟨Z618,(R (R (R Z4906 u14 14) u27 27) u84 84),Z618,Z618⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5548 u106 106),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2629,Z7227,Z2629,Z2629⟩,Z3671⟩,⟨⟨(R Z810 u76 76),(R Z5045 u14 14),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 Z1847 116),Z5698,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2790 62),Z7607,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3854⟩⟩,⟨⟨⟨Z156,(R Z4362 u27 27),Z156,Z156⟩,⟨Z1112,Z5228,Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z6734,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3071⟩,⟨⟨(R u71 Z361 71),(R (R Z4775 u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5451 u27 27),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u127 Z2437 127),Z6903,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3471⟩,⟨⟨Z680,(R (R Z4952 u14 14) u27 27),Z680,Z680⟩,⟨(R u65 Z1692 65),(R Z5589 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2656,Z7284,Z2656,Z2656⟩,Z3719⟩,⟨⟨Z859,(R (R Z5096 u27 27) u84 84),Z859,Z859⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5779 u106 106),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2849 u63 63),(R Z7743 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4028 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5128 u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5826,Z1977,Z1977⟩,Z2894⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4571 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5273 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),Z6788,(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z422 65),(R Z4821 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1390 u95 95),(R Z5488 u27 27),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u57 Z2512 57),Z7077,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩,⟨⟨(R u7 Z722 7),(R (R Z4981 u14 14) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5633,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2719,Z7463,Z2719,Z2719⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4144 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R (R Z5160 u84 84) u107 107),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z5959,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 Z316 7),Z4686,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1198,Z5303,Z1198,Z1198⟩,⟨Z2336,(R Z6841 u28 28),Z2336,Z2336⟩,Z3355⟩,⟨⟨(R Z519 u27 27),(R (R Z4862 u76 76) u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5519,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2585,Z7147,Z2585,Z2585⟩,Z3644⟩,⟨⟨(R Z782 u14 14),(R (R Z5015 u14 14) u106 106),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1815 u107 107),(R Z5674 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2769 u125 125),Z7558,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4338 u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,(R Z5210 u27 27),Z1078,Z1078⟩,⟨Z2073,Z6713,Z2073,Z2073⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1230 u84 84),(R Z5436 u27 27),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u126 Z2390 126),Z6887,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3422⟩,⟨⟨Z625,(R (R Z4915 u14 14) u84 84),Z625,Z625⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5557 u107 107),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2635 u52 52),(R Z7249 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3679⟩,⟨⟨(R u1 Z823 1),(R Z5059 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5758 u106 106) u107 107),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u126 Z2807 126),(R Z7633 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3861⟩⟩,⟨⟨⟨Z161,Z4423,Z161,Z161⟩,⟨Z1121,Z5235,Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R Z6739 u95 95),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4800 u27 27) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u90 Z1317 90),(R (R Z5467 u27 27) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2469,Z6911,Z2469,Z2469⟩,Z3498⟩,⟨⟨Z691,(R (R Z4958 u14 14) u27 27),Z691,Z691⟩,⟨(R u65 Z1700 65),Z5594,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2693 116),Z7400,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3738⟩,⟨⟨(R u90 Z895 90),(R (R Z5100 u27 27) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1914,(R Z5786 u106 106),Z1914,Z1914⟩,⟨(R u127 Z2853 127),(R Z7751 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z3915 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3978 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R Z5108 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1925 38),(R Z5793 u107 107),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2860 127),Z7809,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4476 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1128 u94 94),Z5243,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2162 u44 44),Z6745,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z370 71),(R (R Z4807 u27 27) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5473 u27 27) u107 107),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2482,Z6965,Z2482,Z2482⟩,Z3506⟩,⟨⟨(R Z702 u94 94),(R (R Z4964 u14 14) u27 27),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1712,(R Z5613 u106 106),Z1712,Z1712⟩,⟨(R u116 Z2700 116),Z7418,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4062 u14 14) u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R Z5134 u84 84),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5845,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2904 u52 52) u64 64)⟩,⟨⟨Z285,(R Z4612 u107 107),Z285,Z285⟩,⟨(R u71 Z1171 71),(R Z5283 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6810,Z2310,Z2310⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨(R u65 Z431 65),(R Z4830 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1424 90),(R Z5495 u27 27),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u121 Z2542 121),Z7090,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3596⟩,⟨⟨(R u71 Z740 71),(R (R Z4992 u14 14) u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,Z5648,Z1765,Z1765⟩,⟨Z2743,Z7506,Z2743,Z2743⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4180 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,(R Z5169 u84 84),Z1056,Z1056⟩,⟨Z2024,Z6151,Z2024,Z2024⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4736 u14 14) u27 27) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1205,(R Z5419 u27 27),Z1205,Z1205⟩,⟨(R Z2346 u125 125),Z6856,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3375⟩,⟨⟨(R Z545 u107 107),(R Z4879 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 Z1504 62),Z5526,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u116 Z2598 116),Z7164,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3653⟩,⟨⟨Z799,(R (R Z5026 u14 14) u107 107),Z799,Z799⟩,⟨Z1822,Z5684,Z1822,Z1822⟩,⟨(R u62 Z2777 62),(R Z7589 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4348 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1100,(R Z5217 u27 27),Z1100,Z1100⟩,⟨(R Z2078 u102 102),Z6723,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z4765 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1254 57),(R Z5441 u27 27),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2408,(R Z6892 u95 95),Z2408,Z2408⟩,Z3441⟩,⟨⟨Z635,(R Z4924 u14 14),Z635,Z635⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5567,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2645 116),Z7265,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3707⟩,⟨⟨(R u65 Z845 65),(R Z5066 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R Z5766 u106 106),Z1857,Z1857⟩,⟨Z2825,(R Z7692 u28 28),Z2825,Z2825⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4002 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R (R Z5117 u84 84) u106 106),Z940,Z940⟩,⟨(R u38 Z1933 38),(R Z5807 u107 107),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2865 127),Z7826,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4492,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),(R Z5249 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z6759,Z2207,Z2207⟩,(R u62 Z3190 62)⟩,⟨⟨(R u1 Z392 1),(R Z4813 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,(R (R Z5477 u27 27) u107 107),Z1375,Z1375⟩,⟨Z2489,Z7017,Z2489,Z2489⟩,Z3517⟩,⟨⟨(R u7 Z707 7),(R Z4971 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u38 Z1724 38),(R Z5622 u107 107),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u116 Z2709 116),(R (R Z7444 u28 28) u95 95),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4103 u14 14),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5151 u84 84) u106 106),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z5855,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u116 Z2911 116)⟩,⟨⟨(R Z297 u102 102),Z4631,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1187,Z5290,Z1187,Z1187⟩,⟨Z2320,(R Z6819 u28 28),Z2320,Z2320⟩,Z3326⟩,⟨⟨(R u90 Z472 90),(R Z4835 u76 76),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1447,(R Z5500 u27 27),Z1447,Z1447⟩,⟨(R u121 Z2550 121),Z7102,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3613⟩,⟨⟨Z758,(R Z4997 u14 14),Z758,Z758⟩,⟨Z1787,(R Z5665 u106 106),Z1787,Z1787⟩,⟨Z2755,Z7519,Z2755,Z2755⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4235,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R Z5174 u84 84),Z1070,Z1070⟩,⟨(R u38 Z2042 38),(R Z6311 u28 28),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z4748 u14 14) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1212,(R Z5425 u27 27),Z1212,Z1212⟩,⟨(R u62 Z2354 62),Z6862,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3384⟩,⟨⟨Z557,(R Z4898 u76 76),Z557,Z557⟩,⟨Z1556,Z5530,Z1556,Z1556⟩,⟨(R Z2611 u122 122),Z7204,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3663⟩,⟨⟨(R Z806 u76 76),(R Z5039 u14 14),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5694,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z7594 u28 28),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4356 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1106,Z5223,Z1106,Z1106⟩,⟨(R Z2082 u102 102),Z6731,(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u7 Z342 7),(R Z4771 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5447 u27 27),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u127 Z2430 127),Z6896,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3447⟩,⟨⟨Z650,(R Z4932 u14 14),Z650,Z650⟩,⟨(R u1 Z1672 1),Z5578,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2649 116),Z7273,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3713⟩,⟨⟨(R u65 Z853 65),(R (R Z5089 u27 27) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5771 u106 106),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2832,(R (R Z7734 u28 28) u95 95),Z2832,Z2832⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4018 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5123 u84 84),Z958,Z958⟩,⟨(R u38 Z1948 38),Z5819,(R u38 Z1948 38),(R u38 Z1948 38)⟩,Z2874⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4562 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5268 u106 106) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2285 108),(R Z6783 u28 28),(R u108 Z2285 108),(R u108 Z2285 108)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u65 Z415 65),(R Z4818 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,(R Z5484 u27 27),Z1387,Z1387⟩,⟨(R Z2504 u128 128),Z7050,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3525⟩,⟨⟨(R u7 Z716 7),(R Z4976 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5629,Z1741,Z1741⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7450 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4132 u27 27) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1038,(R (R Z5157 u84 84) u107 107),Z1038,Z1038⟩,⟨(R u71 Z2012 71),Z5866,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2920⟩,⟨⟨(R u7 Z306 7),Z4662,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1194,Z5296,Z1194,Z1194⟩,⟨Z2330,Z6834,Z2330,Z2330⟩,Z3351⟩,⟨⟨(R Z514 u27 27),(R Z4845 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1464,Z5509,Z1464,Z1464⟩,⟨(R Z2581 u52 52),(R Z7132 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3619⟩,⟨⟨Z777,(R (R (R Z5012 u14 14) u106 106) u107 107),Z777,Z777⟩,⟨Z1797,(R Z5669 u106 106),Z1797,Z1797⟩,⟨Z2764,Z7541,Z2764,Z2764⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4332 u27 27) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1075,(R Z5190 u84 84),Z1075,Z1075⟩,⟨Z2055,Z6509,Z2055,Z2055⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z4755 u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,(R Z5429 u27 27),Z1224,Z1224⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6884,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3390⟩,⟨⟨(R Z620 u14 14),(R (R Z4907 u14 14) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5549 u106 106),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2632,(R Z7228 u28 28),Z2632,Z2632⟩,Z3672⟩,⟨⟨Z811,(R Z5047 u14 14),Z811,Z811⟩,⟨Z1848,Z5703,Z1848,Z1848⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7613,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3858⟩⟩,⟨⟨⟨Z157,(R Z4364 u27 27),Z157,Z157⟩,⟨Z1114,Z5230,Z1114,Z1114⟩,⟨(R u57 Z2095 57),Z6735,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,⟨⟨(R u71 Z362 71),(R Z4776 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1279 121),(R (R (R Z5464 u27 27) u106 106) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2449 u107 107),Z6905,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3472⟩,⟨⟨Z683,(R (R Z4953 u14 14) u27 27),Z683,Z683⟩,⟨(R u65 Z1694 65),Z5590,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2657,(R Z7322 u28 28),Z2657,Z2657⟩,Z3733⟩,⟨⟨Z864,(R (R Z5097 u27 27) u84 84),Z864,Z864⟩,⟨Z1871,(R Z5781 u106 106),Z1871,Z1871⟩,⟨(R Z2850 u63 63),(R Z7745 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z968 u84 84),(R (R Z5129 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1981 7),Z5830,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2899 u52 52) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5274 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),Z6794,(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u106 106) u107 107) 108)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z424 65),(R Z4822 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z5489 u27 27),Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7079,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3545⟩,⟨⟨(R u7 Z723 7),(R Z4985 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u102 102),Z5634,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2735,Z7465,Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4162 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1049,(R (R Z5162 u84 84) u107 107),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z5991 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z317 7),Z4695,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1200,Z5307,Z1200,Z1200⟩,⟨Z2339,(R Z6842 u28 28),Z2339,Z2339⟩,Z3357⟩,⟨⟨Z531,(R (R Z4863 u76 76) u106 106),Z531,Z531⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z5522 u106 106),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R Z2586 u52 52),Z7149,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3645⟩,⟨⟨Z783,(R (R Z5017 u14 14) u106 106),Z783,Z783⟩,⟨(R Z1816 u107 107),(R Z5676 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2770 u125 125),(R Z7568 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨Z88,(R Z4340 u27 27),Z88,Z88⟩,⟨Z1079,(R (R Z5212 u27 27) u106 106),Z1079,Z1079⟩,⟨Z2074,Z6717,Z2074,Z2074⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z334,(R (R Z4760 u76 76) u84 84),Z334,Z334⟩,⟨(R Z1231 u84 84),(R Z5437 u27 27),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2396 u102 102) u106 106),Z6888,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,Z3425⟩,⟨⟨Z628,(R (R Z4918 u14 14) u84 84),Z628,Z628⟩,⟨(R (R Z1632 u28 28) u64 64),Z5560,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u116 Z2640 116),(R Z7250 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3689⟩,⟨⟨(R u1 Z825 1),(R Z5061 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u108 Z1853 108),(R (R Z5759 u106 106) u107 107),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2809 126),(R Z7644 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3862⟩⟩,⟨⟨⟨Z162,(R Z4430 u106 106),Z162,Z162⟩,⟨(R Z1123 u94 94),(R Z5237 u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6740,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨(R u71 Z366 71),(R (R Z4801 u27 27) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1322 90),(R (R Z5468 u27 27) u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6912,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3500⟩,⟨⟨Z693,(R (R Z4960 u14 14) u27 27),Z693,Z693⟩,⟨(R u65 Z1701 65),Z5595,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2694 116),Z7404,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3739⟩,⟨⟨(R u90 Z899 90),(R Z5103 u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1919 u102 102),(R Z5789 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2855,(R Z7753 u28 28),Z2855,Z2855⟩,(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3989 u27 27) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,(R Z5110 u84 84),Z917,Z917⟩,⟨(R u38 Z1928 38),(R Z5794 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 Z2862 127),Z7818,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4478 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,Z5244,Z1129,Z1129⟩,⟨Z2200,(R Z6754 u28 28),Z2200,Z2200⟩,(R u62 Z3181 62)⟩,⟨⟨Z386,(R (R Z4808 u27 27) u76 76),Z386,Z386⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5474 u27 27) u107 107),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2484,(R Z6993 u28 28),Z2484,Z2484⟩,Z3509⟩,⟨⟨(R Z703 u94 94),(R Z4966 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u38 Z1718 38),(R Z5614 u106 106),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u116 Z2703 116),(R Z7434 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4064 u14 14) u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R (R (R Z5148 u84 84) u106 106) u107 107),Z982,Z982⟩,⟨(R u7 Z1992 7),Z5847,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z2905 116)⟩,⟨⟨Z287,(R Z4614 u107 107),Z287,Z287⟩,⟨(R u71 Z1174 71),Z5285,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2316,Z6811,Z2316,Z2316⟩,Z3318⟩,⟨⟨Z436,(R Z4831 u76 76),Z436,Z436⟩,⟨Z1427,(R Z5496 u27 27),Z1427,Z1427⟩,⟨(R u121 Z2544 121),Z7096,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3609⟩,⟨⟨(R u71 Z742 71),(R (R Z4993 u14 14) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1770,Z5650,Z1770,Z1770⟩,⟨Z2744,(R Z7512 u28 28),Z2744,Z2744⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4194 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1058,(R Z5170 u84 84),Z1058,Z1058⟩,⟨Z2030,(R Z6193 u28 28),Z2030,Z2030⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4737 u14 14) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1206,(R (R Z5421 u27 27) u106 106),Z1206,Z1206⟩,⟨(R Z2347 u125 125),Z6857,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3376⟩,⟨⟨Z547,(R Z4880 u76 76),Z547,Z547⟩,⟨(R u62 Z1509 62),Z5527,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u116 Z2599 116),(R Z7192 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3656⟩,⟨⟨Z800,(R (R Z5027 u14 14) u107 107),Z800,Z800⟩,⟨Z1825,Z5685,Z1825,Z1825⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7590 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4350 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1101,(R Z5218 u27 27),Z1101,Z1101⟩,⟨(R Z2079 u102 102),Z6724,(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z4766 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5444 u27 27) u106 106),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2425 u63 63),Z6893,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3443⟩,⟨⟨Z644,(R Z4925 u14 14),Z644,Z644⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5569,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2646 116),Z7266,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3708⟩,⟨⟨(R u65 Z847 65),(R Z5068 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5768 u106 106),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2826,Z7705,Z2826,Z2826⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4010 u76 76) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u27 27),(R (R Z5118 u84 84) u107 107),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u38 Z1935 38),(R Z5808 u107 107),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u127 Z2866 127),Z7834,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z194,Z4495,Z194,Z194⟩,⟨(R u7 Z1139 7),Z5251,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2209,Z6779,Z2209,Z2209⟩,(R u62 Z3191 62)⟩,⟨⟨(R u1 Z398 1),(R Z4814 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,(R (R Z5478 u27 27) u107 107),Z1376,Z1376⟩,⟨(R u108 Z2491 108),(R Z7043 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3519⟩,⟨⟨(R u7 Z710 7),(R Z4973 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,(R Z5623 u107 107),Z1726,Z1726⟩,⟨(R u116 Z2713 116),(R Z7445 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4112 u14 14),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5153 u84 84) u106 106),Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z5857,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2914⟩,⟨⟨(R Z298 u102 102),Z4650,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1189,Z5293,Z1189,Z1189⟩,⟨Z2321,Z6821,Z2321,Z2321⟩,Z3328⟩,⟨⟨(R u90 Z483 90),(R Z4836 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1453,(R Z5501 u27 27),Z1453,Z1453⟩,⟨(R u121 Z2551 121),(R Z7118 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3615⟩,⟨⟨Z764,(R Z4998 u14 14),Z764,Z764⟩,⟨Z1788,(R Z5666 u106 106),Z1788,Z1788⟩,⟨Z2757,(R Z7523 u28 28),Z2757,Z2757⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4316 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1072,(R Z5175 u84 84),Z1072,Z1072⟩,⟨(R u38 Z2044 38),(R Z6409 u28 28),(R u38 Z2044 38),(R u38 Z2044 38)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z327 71),(R (R Z4751 u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5426 u27 27),Z1217,Z1217⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6864,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3385⟩,⟨⟨Z599,(R Z4899 u76 76),Z599,Z599⟩,⟨(R Z1574 u27 27),(R Z5543 u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2613,(R Z7205 u28 28),Z2613,Z2613⟩,Z3666⟩,⟨⟨(R Z807 u76 76),(R Z5042 u14 14),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1845,Z5695,Z1845,Z1845⟩,⟨(R u62 Z2787 62),(R Z7596 u28 28),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3839⟩⟩,⟨⟨⟨Z141,(R Z4358 u27 27),Z141,Z141⟩,⟨Z1108,(R Z5225 u106 106),Z1108,Z1108⟩,⟨Z2083,Z6732,Z2083,Z2083⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 Z343 7),(R Z4772 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1274 121),(R Z5448 u27 27),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2431,Z6898,Z2431,Z2431⟩,Z3469⟩,⟨⟨Z651,(R Z4933 u14 14),Z651,Z651⟩,⟨(R u1 Z1675 1),Z5582,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2651,Z7275,Z2651,Z2651⟩,Z3716⟩,⟨⟨(R u65 Z854 65),(R (R Z5090 u27 27) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1862 108),(R Z5772 u106 106),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2838,(R Z7741 u28 28),Z2838,Z2838⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4022 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u84 84),(R Z5124 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1949 38),Z5820,(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z2878⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4563 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5269 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R (R Z2289 u106 106) u107 107) 108),Z6785,(R u108 (R (R Z2289 u106 106) u107 107) 108),(R u108 (R (R Z2289 u106 106) u107 107) 108)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z418 65),(R Z4819 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1388 u95 95),(R Z5485 u27 27),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2507,(R Z7072 u28 28),Z2507,Z2507⟩,Z3528⟩,⟨⟨(R u7 Z719 7),(R Z4977 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1754,Z5630,Z1754,Z1754⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z7454 u95 95),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3775⟩⟩,⟨⟨⟨Z35,(R Z4136 u84 84),Z35,Z35⟩,⟨Z1041,(R (R Z5158 u84 84) u107 107),Z1041,Z1041⟩,⟨(R u71 Z2013 71),Z5869,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u7 Z314 7),Z4666,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,Z5299,Z1195,Z1195⟩,⟨Z2332,(R (R Z6839 u28 28) u95 95),Z2332,Z2332⟩,Z3352⟩,⟨⟨Z515,(R (R Z4860 u76 76) u106 106),Z515,Z515⟩,⟨Z1472,Z5513,Z1472,Z1472⟩,⟨(R Z2582 u52 52),(R Z7140 u95 95),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3620⟩,⟨⟨(R Z779 u14 14),(R (R Z5013 u14 14) u106 106),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1813 u107 107),(R Z5670 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2766 u125 125),Z7547,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4334 u27 27) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5208 u27 27),Z1076,Z1076⟩,⟨Z2061,Z6513,Z2061,Z2061⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z331 71),(R (R Z4756 u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R (R Z5433 u27 27) u106 106),Z1228,Z1228⟩,⟨(R u126 Z2377 126),Z6885,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3413⟩,⟨⟨(R Z621 u14 14),(R (R Z4909 u14 14) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1606,(R Z5551 u107 107),Z1606,Z1606⟩,⟨Z2633,(R Z7238 u28 28),Z2633,Z2633⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R Z5052 u14 14),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u108 Z1849 108),(R (R Z5756 u106 106) u107 107),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 Z2800 126),Z7615,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3859⟩⟩,⟨⟨⟨Z158,Z4403,Z158,Z158⟩,⟨Z1115,Z5232,Z1115,Z1115⟩,⟨(R u57 Z2099 57),Z6737,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4780 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1280 121),(R (R Z5465 u27 27) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z6906,Z2454,Z2454⟩,Z3475⟩,⟨⟨Z685,(R (R (R Z4956 u14 14) u27 27) u106 106),Z685,Z685⟩,⟨(R u65 Z1695 65),Z5591,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,(R Z7354 u28 28),Z2658,Z2658⟩,Z3735⟩,⟨⟨Z877,(R (R Z5098 u27 27) u84 84),Z877,Z877⟩,⟨(R u38 Z1879 38),(R Z5783 u106 106),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z2851 u63 63),(R Z7747 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4034 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R Z5130 u84 84),Z969,Z969⟩,⟨(R u7 Z1984 7),Z5832,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2900 u52 52) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4592 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5275 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z6795,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,(R (R u127 (R (R Z3259 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z4823 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1392 u95 95),(R Z5490 u27 27),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u121 Z2535 121),Z7082,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3547⟩,⟨⟨(R u7 Z725 7),(R Z4987 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1762 u106 106),Z5635,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2738,Z7469,Z2738,Z2738⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4171 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,(R Z5165 u84 84),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6029,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z318 71),Z4699,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1201,Z5308,Z1201,Z1201⟩,⟨(R Z2342 u125 125),(R Z6843 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3359⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4864 u76 76) u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5523 u107 107),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R u116 Z2589 116),Z7153,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3647⟩,⟨⟨Z787,(R (R Z5018 u14 14) u106 106),Z787,Z787⟩,⟨(R Z1817 u107 107),Z5681,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2771 u125 125),(R Z7578 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4342 u27 27),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,(R Z5214 u27 27),Z1082,Z1082⟩,⟨Z2075,Z6719,Z2075,Z2075⟩,Z3018⟩,⟨⟨(R u7 Z335 7),(R (R Z4761 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R Z5438 u27 27),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2401,Z6889,Z2401,Z2401⟩,Z3427⟩,⟨⟨Z629,(R (R Z4919 u14 14) u84 84),Z629,Z629⟩,⟨Z1649,Z5562,Z1649,Z1649⟩,⟨(R u116 Z2642 116),(R Z7252 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3691⟩,⟨⟨(R u1 Z827 1),(R (R Z5063 u84 84) u106 106),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1854 116),(R Z5761 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2813 126),Z7668,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3863⟩⟩,⟨⟨⟨Z163,Z4442,Z163,Z163⟩,⟨(R Z1124 u94 94),(R Z5238 u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2157 u44 44),Z6741,(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4803 u27 27) u76 76) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1328 90),(R (R Z5469 u27 27) u106 106),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2477 u44 44) u64 64),Z6939,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3501⟩,⟨⟨Z696,(R (R Z4961 u14 14) u27 27),Z696,Z696⟩,⟨(R u65 Z1703 65),(R (R Z5608 u106 106) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2695 116),Z7412,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3741⟩,⟨⟨(R u90 Z907 90),(R (R Z5105 u84 84) u106 106),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z1920 u102 102),(R Z5790 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2856 127),(R Z7754 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3990 u27 27) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z921,(R Z5111 u84 84),Z921,Z921⟩,⟨(R u38 Z1930 38),(R Z5802 u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2863,Z7820,Z2863,Z2863⟩⟩,⟨⟨(R Z190 u84 84),Z4484,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2204,Z6756,Z2204,Z2204⟩,(R u62 Z3182 62)⟩,⟨⟨Z387,(R (R Z4809 u27 27) u76 76),Z387,Z387⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5475 u27 27) u107 107),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 Z2485 108),(R Z6995 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3512⟩,⟨⟨(R Z704 u94 94),(R Z4967 u14 14),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1720,(R Z5615 u106 106),Z1720,Z1720⟩,⟨(R u116 Z2704 116),Z7437,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4074 u14 14),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5149 u84 84) u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),Z5848,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2908⟩,⟨⟨(R Z295 u102 102),Z4621,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1182,Z5288,Z1182,Z1182⟩,⟨Z2318,Z6813,Z2318,Z2318⟩,Z3319⟩,⟨⟨Z440,(R Z4832 u76 76),Z440,Z440⟩,⟨(R u90 Z1433 90),(R Z5497 u27 27),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u121 Z2547 121),(R Z7097 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩,⟨⟨(R u71 Z746 71),(R Z4994 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1773,(R (R Z5663 u106 106) u107 107),Z1773,Z1773⟩,⟨Z2748,Z7515,Z2748,Z2748⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4195 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1064,(R Z5172 u84 84),Z1064,Z1064⟩,⟨Z2038,(R Z6195 u28 28),Z2038,Z2038⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z324 71),(R (R Z4738 u14 14) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1207,(R Z5423 u27 27),Z1207,Z1207⟩,⟨Z2348,Z6858,Z2348,Z2348⟩,Z3378⟩,⟨⟨Z548,(R Z4890 u76 76),Z548,Z548⟩,⟨(R u62 Z1515 62),Z5528,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u116 Z2602 116),Z7195,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3658⟩,⟨⟨Z804,(R Z5030 u14 14),Z804,Z804⟩,⟨Z1831,Z5689,Z1831,Z1831⟩,⟨(R u62 Z2781 62),(R Z7591 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4352 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5219 u27 27),Z1103,Z1103⟩,⟨(R Z2080 u102 102),Z6725,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z4769 u27 27) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5445 u27 27) u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2426 u63 63),Z6894,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3445⟩,⟨⟨Z646,(R (R Z4927 u14 14) u106 106),Z646,Z646⟩,⟨(R (R Z1658 u94 94) u128 128),Z5570,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2647 116),Z7267,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3710⟩,⟨⟨(R u65 Z849 65),(R Z5069 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 Z1859 108),(R Z5769 u106 106),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2828,Z7713,Z2828,Z2828⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4012 u76 76) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z943 u27 27),(R Z5119 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u38 Z1937 38),(R Z5811 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u127 Z2868 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4500,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5252,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2210 u44 44),Z6780,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u1 Z401 1),(R (R Z4816 u76 76) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1377,(R (R Z5479 u27 27) u107 107),Z1377,Z1377⟩,⟨(R u108 Z2493 108),Z7046,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3522⟩,⟨⟨(R u7 Z713 7),(R Z4974 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u38 Z1729 38),Z5625,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z7446 u28 28),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4130 u27 27) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1025,(R (R Z5154 u84 84) u106 106),Z1025,Z1025⟩,⟨(R u71 Z2007 71),Z5858,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u7 Z304 7),Z4654,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1191,Z5294,Z1191,Z1191⟩,⟨Z2323,(R Z6829 u28 28),Z2323,Z2323⟩,Z3335⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4839 u76 76) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1458,(R Z5503 u27 27),Z1458,Z1458⟩,⟨Z2556,Z7121,Z2556,Z2556⟩,Z3616⟩,⟨⟨Z765,(R Z4999 u14 14),Z765,Z765⟩,⟨Z1790,(R Z5667 u106 106),Z1790,Z1790⟩,⟨Z2758,(R Z7526 u28 28),Z2758,Z2758⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4322 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R Z5184 u84 84),Z1073,Z1073⟩,⟨(R u38 Z2046 38),(R Z6493 u28 28),(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4753 u27 27) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5427 u27 27),Z1222,Z1222⟩,⟨(R u62 Z2360 62),Z6869,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3386⟩,⟨⟨Z615,(R (R Z4904 u14 14) u84 84),Z615,Z615⟩,⟨(R Z1577 u63 63),(R Z5544 u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2625,(R Z7217 u28 28),Z2625,Z2625⟩,Z3670⟩,⟨⟨(R Z809 u76 76),(R Z5043 u14 14),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u108 Z1846 108),Z5696,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7605,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3840⟩⟩,⟨⟨⟨Z155,(R Z4360 u27 27),Z155,Z155⟩,⟨Z1109,Z5227,Z1109,Z1109⟩,⟨(R u57 Z2086 57),Z6733,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4774 u76 76) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),(R Z5450 u27 27),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u127 Z2435 127),Z6900,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3470⟩,⟨⟨Z679,(R Z4934 u14 14),Z679,Z679⟩,⟨(R u65 Z1689 65),(R Z5588 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2652,Z7278,Z2652,Z2652⟩,Z3718⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5092 u27 27) u84 84) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1863 116),(R Z5777 u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2848,(R Z7742 u28 28),Z2848,Z2848⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5125 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1950 38),Z5821,(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z2888⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4564 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5270 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),Z6786,(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u106 106) u107 107) 108)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z421 65),(R Z4820 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1389 u95 95),(R Z5486 u27 27),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u57 Z2509 57),Z7075,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R Z4979 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5632,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u116 (R Z2718 u84 84) 116),Z7461,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4143 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z5159 u84 84) u107 107),Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z5957,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u7 Z315 7),Z4675,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1197,Z5300,Z1197,Z1197⟩,⟨Z2334,(R Z6840 u28 28),Z2334,Z2334⟩,Z3353⟩,⟨⟨(R Z518 u27 27),(R (R Z4861 u76 76) u106 106),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1490,Z5514,Z1490,Z1490⟩,⟨(R Z2584 u52 52),Z7145,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3642⟩,⟨⟨(R Z780 u14 14),(R (R Z5014 u14 14) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1814,(R Z5672 u107 107),Z1814,Z1814⟩,⟨(R Z2767 u125 125),Z7549,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4336 u27 27) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5209 u27 27),Z1077,Z1077⟩,⟨Z2062,Z6611,Z2062,Z2062⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4758 u76 76) u84 84) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R Z5435 u27 27),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2384 126),Z6886,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3415⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4912 u14 14) u84 84) u107 107),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1614,(R Z5556 u107 107),Z1614,Z1614⟩,⟨(R Z2634 u52 52),(R (R Z7248 u28 28) u95 95),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3677⟩,⟨⟨(R u1 Z817 1),(R (R Z5058 u27 27) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1850 116),(R (R Z5757 u106 106) u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 Z2803 126),Z7624,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3860⟩⟩,⟨⟨⟨Z160,Z4408,Z160,Z160⟩,⟨Z1118,Z5233,Z1118,Z1118⟩,⟨(R u121 Z2126 121),(R Z6738 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z4781 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1316 90),(R (R Z5466 u27 27) u106 106),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2463,Z6909,Z2463,Z2463⟩,Z3495⟩,⟨⟨Z689,(R (R (R Z4957 u14 14) u27 27) u107 107),Z689,Z689⟩,⟨(R u65 Z1698 65),Z5592,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7398,Z2665,Z2665⟩,Z3737⟩,⟨⟨Z887,(R (R Z5099 u27 27) u84 84),Z887,Z887⟩,⟨Z1897,(R Z5784 u106 106),Z1897,Z1897⟩,⟨Z2852,(R Z7749 u28 28),Z2852,Z2852⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4042 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,(R Z5131 u84 84),Z971,Z971⟩,⟨(R u7 Z1986 7),Z5833,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2902 u64 64)⟩,⟨⟨Z247,(R Z4603 u107 107),Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5277 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R (R Z2294 u76 76) u106 106) 108),(R Z6796 u28 28),(R u108 (R (R Z2294 u76 76) u106 106) 108),(R u108 (R (R Z2294 u76 76) u106 106) 108)⟩,(R (R u127 (R (R Z3260 u95 95) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z4828 u76 76) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1393 u95 95),(R Z5491 u27 27),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u121 Z2538 121),Z7084,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3548⟩,⟨⟨(R u71 Z733 71),(R Z4988 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5636,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2740,(R Z7491 u28 28),Z2740,Z2740⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4172 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R Z5167 u84 84),Z1053,Z1053⟩,⟨(R u71 Z2022 71),Z6031,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z319 71),Z4703,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1202,Z5310,Z1202,Z1202⟩,⟨(R Z2344 u125 125),(R Z6845 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3372⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4865 u76 76) u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5524,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u116 Z2590 116),Z7155,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3649⟩,⟨⟨Z788,(R (R Z5019 u14 14) u106 106),Z788,Z788⟩,⟨Z1818,Z5682,Z1818,Z1818⟩,⟨Z2772,Z7581,Z2772,Z2772⟩,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4344 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R Z5215 u27 27),Z1088,Z1088⟩,⟨Z2076,Z6720,Z2076,Z2076⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z4762 u76 76) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5439 u27 27),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2402,Z6890,Z2402,Z2402⟩,Z3428⟩,⟨⟨Z631,(R (R Z4922 u14 14) u27 27),Z631,Z631⟩,⟨(R (R Z1653 u94 94) u95 95),Z5563,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u116 Z2643 116),(R Z7254 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3694⟩,⟨⟨(R u65 Z840 65),(R (R Z5064 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1855 108),(R Z5764 u106 106),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u126 Z2816 126),(R Z7689 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3864⟩⟩,⟨⟨⟨Z164,(R Z4473 u106 106),Z164,Z164⟩,⟨(R Z1126 u94 94),Z5239,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2159 u44 44),Z6742,(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4804 u27 27) u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z5470 u27 27) u106 106),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6953,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3503⟩,⟨⟨(R Z699 u94 94),(R (R Z4962 u14 14) u27 27),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5609 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2697 116),(R Z7413 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3750⟩,⟨⟨(R u90 Z908 90),(R (R Z5106 u84 84) u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1921 u102 102),(R Z5791 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2858,(R Z7760 u28 28),Z2858,Z2858⟩,(R (R Z3974 u14 14) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28500 ok28500)
