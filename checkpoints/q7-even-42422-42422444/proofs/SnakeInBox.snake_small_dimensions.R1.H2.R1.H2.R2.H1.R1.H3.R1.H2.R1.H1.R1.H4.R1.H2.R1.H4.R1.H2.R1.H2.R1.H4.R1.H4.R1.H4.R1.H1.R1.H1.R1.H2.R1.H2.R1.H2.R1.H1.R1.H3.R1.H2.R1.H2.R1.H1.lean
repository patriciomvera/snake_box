import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s15202 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 108862791794726) (lf 90117) (lf 90117)) (lf 3288719403) (lf 1071985919098699946) (lf 837764092583575576)) (node (lf 1155211) (lf 102816283967642) (lf 7986798647) (lf 126454307012680)) (node (lf 1220629) (lf 5436465227) (lf 3375425) (lf 100061195862070)) (node (lf 12953329821) (lf 1827035) (lf 3375485) (lf 10067337238))) (node (node (node (lf 1335443) (lf 122059079008326) (lf 1335443) (lf 1335443)) (lf 26941189365801) (lf 16175177901) (lf 1026922976333217816)) (node (lf 1302673) (lf 175926223011888) (lf 3318163) (lf 1053942375476805672)) (node (lf 13745439023113) (lf 16040714443) (lf 3375445) (lf 102260219117626)) (node (lf 55528357437477) (lf 6778806307) (lf 94568470110252) (lf 93467615510536))) (node (node (lf 10000375941) (lf 1080969475564880044) (lf 16040911055) (lf 125351037141016)) (node (lf 5435957261) (lf 6778593349) (lf 3260687) (lf 128649974677544)) (node (lf 88521223397525) (lf 119860928987282) (lf 3318163) (lf 8634058116775067467840)) (node (lf 26940786647049) (lf 15369789605) (lf 102263910105146) (lf 87970996813846))) (node (node (lf 40134925950981) (lf 11946721428) (lf 16174948529) (lf 819749700650844204)) (node (lf 14027202705) (lf 44535120453701) (lf 3309863) (lf 981879282807144492)) (node (lf 10805829787) (lf 122610245066955) (lf 3285391) (lf 1035953265466703944)) (node (lf 1417261) (lf 1892581) (lf 10469310488) (lf 91270202834976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 130853024677926) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 7449468971) (lf 893035) (lf 1035922479140667416)) (node (lf 1155085) (lf 12953542839) (lf 1007675) (lf 128653330301012)) (node (lf 85771907383428) (lf 5302214727) (lf 3522881) (lf 1053942375476953142)) (node (lf 2885984291) (lf 14967070927) (lf 3473789) (lf 11141079078))) (node (node (lf 872488965) (lf 62125695672361) (lf 62129856929895) (lf 105557948629016)) (node (lf 1695883) (lf 5033746499) (lf 3178761) (lf 102260353220648)) (node (lf 10404224882845061103626) (lf 1712209) (lf 3490133) (lf 1035930175722291258)) (node (lf 15369347237) (lf 15772475619) (lf 10470121544) (lf 111059801817096))) (node (node (lf 13221666949) (lf 1080969475564863632) (lf 62129856716849) (lf 128649974693912)) (node (lf 3288604689) (lf 13222035588) (lf 3162391) (lf 131948912230440)) (node (lf 121506840682637) (lf 12544308438262509764628) (lf 3391845) (lf 126450682986568)) (node (lf 58827831877675) (lf 1062975421309026468) (lf 9328820296) (lf 7453277321781414592534))) (node (node (lf 79791760533807327459983364) (lf 1396180759362289686) (lf 1007699) (lf 100066027798582)) (node (lf 3422724115) (lf 1477224663142154308) (lf 3178801) (lf 94563772039212)) (node (lf 10671579287) (lf 999920078253867162) (lf 3441009) (lf 1080990361923141704)) (node (lf 97318390292645) (lf 1925227) (lf 10469687320) (lf 7305793446681575456800)))) (node (node (node (node (lf 1335429) (lf 108863462883376) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 7584194605) (lf 100061195714584)) (node (lf 774698310208405636) (lf 1581231) (lf 761917) (lf 131951865233494)) (node (lf 84022336846697872777953286) (lf 7449731143) (lf 3342663) (lf 1035927976699134006)) (node (lf 12013838499) (lf 1826977) (lf 9060401163) (lf 81372987424776))) (node (node (lf 1409392645) (lf 91882494582086001678942224) (lf 16175194347) (lf 1080969471201902616)) (node (lf 1433759) (lf 15235326147) (lf 3293449) (lf 5637734440)) (node (lf 102814874558611) (lf 131955422773392) (lf 3490135) (lf 105558888218688)) (node (lf 88859811084653856798556166) (lf 15772442787) (lf 128653330571370) (lf 91268860657676))) (node (node (lf 188423) (lf 1532083) (lf 16175194349) (lf 1053968763756265496)) (node (lf 10805715085) (lf 56630687899719) (lf 3195163) (lf 819749695013699628)) (node (lf 990878240020267148) (lf 1794139) (lf 3408231) (lf 125351037157448)) (node (lf 129204227498147) (lf 13208400242012121219110) (lf 119856096297032) (lf 114359276273686))) (node (node (lf 79174032212100) (lf 1531963) (lf 111830139851395718072385586) (lf 1080963976596946998)) (node (lf 10403094675) (lf 981897982089117834) (lf 3408183) (lf 8634058105779951190060)) (node (lf 1826975) (lf 761947) (lf 3359091) (lf 128649974693972)) (node (lf 97318390243469) (lf 131407546245323) (lf 105557411561496) (lf 96768029491236)))) (node (node (node (node (lf 1597575) (lf 114362363281476) (lf 1597575) (lf 1597575)) (lf 1433767) (lf 16175177963) (lf 102259413696536)) (node (lf 385055) (lf 1532063) (lf 1958111) (lf 94563637493800)) (node (lf 100065692762246) (lf 14966989007) (lf 3457357) (lf 8634103147273783115830)) (node (lf 15235080355) (lf 122060556337312) (lf 9060286488) (lf 82472499068936))) (node (node (lf 9463472261) (lf 132504104607917) (lf 16175194287) (lf 126450682888216)) (node (lf 1187857) (lf 14161633475) (lf 3260685) (lf 126450682888232)) (node (lf 6862900449933387776138) (lf 6107619411) (lf 3490139) (lf 1080969471201968192)) (node (lf 1035927981531652230) (lf 13134604257418382426148) (lf 1053936879865249836) (lf 87970862596116))) (node (node (lf 1237127) (lf 12013838485) (lf 132507191877809) (lf 10469572648)) (node (lf 11879456905) (lf 113263053914246) (lf 3211553) (lf 864785691287486508)) (node (lf 6375612447) (lf 104576584825608357357895706) (lf 3359083) (lf 1026940568519524424)) (node (lf 8633859947400709554314) (lf 16040911047) (lf 119855827861588) (lf 8191237156723686408214))) (node (node (lf 106507) (lf 12550824107) (lf 15168323762) (lf 10469670984)) (node (lf 12013723795) (lf 5436432397) (lf 3440955) (lf 8633913996089433210934)) (node (lf 10625612834976808763408) (lf 1810589) (lf 3252619) (lf 1053968763756265558)) (node (lf 1062946280693907620) (lf 1071986469458690250) (lf 119852807553048) (lf 8191291207615796346916))))) (node (node (node (node (node (lf 155653) (lf 111061815083046) (lf 155653) (lf 155653)) (lf 3288719399) (lf 1941613) (lf 864785690750451736)) (node (lf 1269899) (lf 4362575931) (lf 7986667575) (lf 128653330301000)) (node (lf 1243006692703223812) (lf 5436465223) (lf 3408193) (lf 100061330079798)) (node (lf 12953329809) (lf 14967070879) (lf 3391869) (lf 882787998591647766))) (node (node (node (lf 1597587) (lf 8191246189211708604484) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 15906676909) (lf 1035930175722176536)) (node (lf 1433745) (lf 12953460897) (lf 3350935) (lf 1080963973643681832)) (node (lf 18143619768329) (lf 14966972615) (lf 3391829) (lf 102260353335354)) (node (lf 11611185315) (lf 7181492323) (lf 100066028249142) (lf 96766150443016))) (node (node (lf 11074117765) (lf 1080961229026328720) (lf 16040911023) (lf 126450682986520)) (node (lf 2214731785) (lf 55531042054213) (lf 3293455) (lf 131948912214056)) (node (lf 88521223397517) (lf 12544308438262509879364) (lf 3342687) (lf 5772050504)) (node (lf 1333091880732491784) (lf 15906676933) (lf 105562176553024) (lf 91269531746326))) (node (node (lf 40134926016521) (lf 1343636) (lf 1085498367919390896) (lf 94568469561388)) (node (lf 1204243) (lf 40136939708425) (lf 3408169) (lf 1026915279751938092)) (node (lf 10805829783) (lf 122610245066907) (lf 3342703) (lf 1053967664244621384)) (node (lf 26941055131685) (lf 1974503) (lf 102265050841112) (lf 7674593220167616217120)))) (node (node (node (node (lf 1106053) (lf 8191291208715307974694) (lf 1106053) (lf 1106053)) (lf 7449468967) (lf 7315742765) (lf 1053936877918584856)) (node (lf 9887652990688889487364) (lf 1581243) (lf 1007725) (lf 131951865233492)) (node (lf 1237015) (lf 6375989323) (lf 3547567) (lf 1080963973643829302)) (node (lf 2886000675) (lf 1827037) (lf 3506557) (lf 882802292242808880))) (node (node (lf 1409359877) (lf 62126769446957) (lf 62129856897071) (lf 105558753935384)) (node (lf 1302663) (lf 13356277955) (lf 3211529) (lf 105557948629032)) (node (lf 10404368998033136959498) (lf 7583965257) (lf 3359063) (lf 1053944574500208698)) (node (lf 15369281669) (lf 15504007363) (lf 10470121556) (lf 114358336749576))) (node (node (lf 13221798021) (lf 1466419) (lf 1657386792662171728) (lf 1053962166686400536)) (node (lf 5436088337) (lf 125357547602052) (lf 3211543) (lf 1080983764853276712)) (node (lf 720662262378037388) (lf 52232641372183) (lf 3424613) (lf 128649974677576)) (node (lf 90068884478223274941366282) (lf 1892455) (lf 9060401224) (lf 107762206408726))) (node (node (lf 79791760605864921497911300) (lf 12282388647) (lf 1007667) (lf 100066027814966)) (node (lf 5570207763) (lf 1477224663142137864) (lf 3244337) (lf 981879282807242796)) (node (lf 1302683) (lf 999920078253801626) (lf 3457393) (lf 1080992560946430024)) (node (lf 97318390292621) (lf 109412288176133265261609034) (lf 126454307012632) (lf 7674728328156437577760)))) (node (node (node (node (lf 1597573) (lf 114361021104176) (lf 1597573) (lf 1597573)) (lf 11745452199) (lf 893029) (lf 1035927976698888216)) (node (lf 774704907479523466) (lf 1581215) (lf 14020074998952721350716) (lf 1053967667600113764)) (node (lf 84023517438318590189256710) (lf 7449862223) (lf 3408201) (lf 1053942375477051446)) (node (lf 15235063971) (lf 1810641) (lf 10470088728) (lf 7231790284410349322248))) (node (node (lf 2483134469) (lf 132503030849709) (lf 132507192090799) (lf 5637734424)) (node (lf 1695903) (lf 13624729795) (lf 3326217) (lf 5771952168)) (node (lf 120407060603027) (lf 1728595) (lf 3359067) (lf 981890277923422272)) (node (lf 819750800901554310) (lf 8634112179769926238370) (lf 9060286504) (lf 107761535320076))) (node (node (lf 319495) (lf 1466531) (lf 132507192107217) (lf 94568469332008)) (node (lf 11879456909) (lf 98530627489893313900199942) (lf 3244315) (lf 819749695819005996)) (node (lf 990879889489035404) (lf 52232909840411) (lf 3424615) (lf 126450683002952)) (node (lf 129205167038635) (lf 16040911075) (lf 125353654517832) (lf 7305793441184017317910))) (node (node (lf 79174032212100) (lf 33539064487963) (lf 1859795) (lf 102265050955834)) (node (lf 12013707411) (lf 1053955576127045770) (lf 3424567) (lf 8634103141776224976940)) (node (lf 1318945) (lf 761941) (lf 3424627) (lf 1053962166686400596)) (node (lf 130304007577765) (lf 131407411962059) (lf 4832165912) (lf 107763145932836)))) (node (node (node (node (lf 1204363) (lf 122058944790596) (lf 1204363) (lf 1204363)) (lf 16040452263) (lf 15906726117) (lf 102260219002904)) (node (lf 81605370723245044590002182) (lf 1499311) (lf 1949918) (lf 94563771711528)) (node (lf 100066162565254) (lf 16040730831) (lf 3178833) (lf 8634112154473037873206)) (node (lf 12013887651) (lf 1859683) (lf 9328820248) (lf 87970057289736))) (node (node (lf 10000343173) (lf 132503030833297) (lf 16040943847) (lf 128649974579224)) (node (lf 1140957193) (lf 15235375299) (lf 3162383) (lf 128649974579240)) (node (lf 8043492070650799079562) (lf 5839151123) (lf 3162463) (lf 105558888316992)) (node (lf 26940786663461) (lf 107598678076771388835266596) (lf 100064618414134) (lf 91269397528596))) (node (node (lf 1368199) (lf 1458340) (lf 16175177937) (lf 10469687336)) (node (lf 14026940553) (lf 126457193447558) (lf 3244321) (lf 8043645201829859950636)) (node (lf 2080595991) (lf 104576584816600607743361050) (lf 3391851) (lf 1035947767908483144)) (node (lf 8633913991695816810634) (lf 16040911015) (lf 128651921014868) (lf 8191291199919214952470))) (node (node (lf 221195) (lf 12550824091) (lf 958565) (lf 10469687368)) (node (lf 14161207443) (lf 5033730061) (lf 3473723) (lf 864791188845625398)) (node (lf 10805829789) (lf 1826911) (lf 3449251) (lf 8634112179761805312100)) (node (lf 1062944631225090188) (lf 1071986469458690218) (lf 125351036780568) (lf 93469628776486))))) (node (node (node (node (node (lf 548875) (lf 114360350015526) (lf 548875) (lf 548875)) (lf 7449485359) (lf 7584194667) (lf 94562832187416)) (node (lf 1400971) (lf 4094124077) (lf 1007723) (lf 131951865233480)) (node (lf 10537312403) (lf 6376005711) (lf 3440961) (lf 981884780365283382)) (node (lf 864779649745649808) (lf 1827023) (lf 3416479) (lf 792724801734443046))) (node (node (node (lf 1597603) (lf 8191291225207982391364) (lf 1597603) (lf 1597603)) (lf 62126769446959) (lf 1080994218402152620) (lf 1053944574500093976)) (node (lf 1695889) (lf 12953452704) (lf 3482023) (lf 102259413696552)) (node (lf 18143619751945) (lf 16040714439) (lf 3424597) (lf 981886979388538938)) (node (lf 15369281699) (lf 15504023779) (lf 102265051504698) (lf 107761266884616))) (node (node (lf 13221601413) (lf 8855301943827497320592) (lf 8855513644349823500462) (lf 128649974677528)) (node (lf 3288473609) (lf 6778691653) (lf 3326223) (lf 126450683002920)) (node (lf 86322065875085) (lf 12544308438262509879316) (lf 3514795) (lf 119852807913544)) (node (lf 1400875) (lf 15906676901) (lf 105562176651328) (lf 93468555034646))) (node (node (lf 40134926082057) (lf 1499191) (lf 1007735) (lf 837769596718497846)) (node (lf 1543675923) (lf 44535120453641) (lf 3195179) (lf 1053936877918814252)) (node (lf 1319071) (lf 122610245001371) (lf 3375473) (lf 1080989262411497544)) (node (lf 26941055131661) (lf 1974501) (lf 105563585773592) (lf 107762877497376)))) (node (node (node (node (lf 1138821) (lf 107763548586026) (lf 1138821) (lf 1138821)) (lf 11879702699) (lf 7584194661) (lf 1080958476085461016)) (node (lf 95118293082253) (lf 12953510047) (lf 1007677) (lf 125354795368534)) (node (lf 47832447000599) (lf 7449731147) (lf 3162439) (lf 981884780365381686)) (node (lf 11208532131) (lf 14967087313) (lf 3383707) (lf 13154345028))) (node (node (lf 2483101701) (lf 62126769446953) (lf 13503516619794991923246) (lf 105558888153112)) (node (lf 1433735) (lf 13624713411) (lf 3227913) (lf 981890277923356712)) (node (lf 102815008792731) (lf 12396716465226540187664) (lf 3408215) (lf 1080966172667084858)) (node (lf 1026915284114751620) (lf 15504007331) (lf 10470121558) (lf 122054918258696))) (node (node (lf 1105927) (lf 3959873587) (lf 1657386792662171696) (lf 1053967664244621336)) (node (lf 5436219409) (lf 125357547602052) (lf 3227927) (lf 1080990361923141672)) (node (lf 990879889489084564) (lf 12618104422856248672326) (lf 3457381) (lf 131948912214088)) (node (lf 129204361732267) (lf 61029808365639) (lf 119852807815175) (lf 108861718052886))) (node (node (lf 79791760605869320014209030) (lf 12282388631) (lf 811091) (lf 1026920781068402742)) (node (lf 1812127763) (lf 1663051) (lf 3309873) (lf 981879282807259180)) (node (lf 1302679) (lf 1810525) (lf 3482023) (lf 119852807929940)) (node (lf 95119232770189) (lf 109412288176133265261609002) (lf 131951865233432) (lf 8191237162221244547104)))) (node (node (node (node (lf 1204359) (lf 108864805060676) (lf 1204359) (lf 1204359)) (lf 1433771) (lf 7315693613) (lf 1053942375476805656)) (node (lf 253969) (lf 1532087) (lf 1941725) (lf 1080992563899269226)) (node (lf 819742003734659206) (lf 14027448523) (lf 3457353) (lf 1053942375477067830)) (node (lf 11476983971) (lf 1810593) (lf 10470121496) (lf 7305577260705321746440))) (node (node (lf 4630618117) (lf 132504104607919) (lf 16175194343) (lf 119852807815192)) (node (lf 1695919) (lf 14161600707) (lf 3195149) (lf 119852807815208)) (node (lf 120409073885339) (lf 5839167571) (lf 3440987) (lf 1026926274868215872)) (node (lf 1035923583015338118) (lf 1876069) (lf 9328721960) (lf 111060070252556))) (node (node (lf 581639) (lf 1466515) (lf 16175194321) (lf 100066027552808)) (node (lf 14026940557) (lf 98531217785703672605851654) (lf 3277083) (lf 8633895976193365557292)) (node (lf 2214846491) (lf 104576584825608357357961290) (lf 3457383) (lf 128649974693960)) (node (lf 129205167022243) (lf 15504007367) (lf 128652189450312) (lf 7453367393773962166294))) (node (node (lf 9195012228) (lf 11585104750433446281258) (lf 1859763) (lf 1080966175620202554)) (node (lf 14161191059) (lf 1053962173398212746) (lf 3522871) (lf 837769591081353270)) (node (lf 10625612834976808763408) (lf 1810651) (lf 3473779) (lf 1053962166686400598)) (node (lf 130304007577741) (lf 131407411962027) (lf 5637472280) (lf 108862657576996)))) (node (node (node (node (lf 1335435) (lf 130855037943876) (lf 1335435) (lf 1335435)) (lf 1958063) (lf 15906726061) (lf 102260353220632)) (node (lf 1187979) (lf 864793395251757214) (lf 3162371) (lf 100060390408232)) (node (lf 819742003734659206) (lf 13893198023) (lf 3244369) (lf 8855491097756464660534)) (node (lf 15235113123) (lf 6913040483) (lf 9060401176) (lf 90169080578056))) (node (node (lf 11074084997) (lf 132504104607889) (lf 16040943823) (lf 131948912115736)) (node (lf 2214731789) (lf 1613893) (lf 3211535) (lf 131948912115752)) (node (lf 8043618172539944263818) (lf 14698569923) (lf 3244383) (lf 981890277923520576)) (node (lf 22542605918217) (lf 13134604257418382180388) (lf 1053942377423388726) (lf 107762072190996))) (node (node (lf 1630343) (lf 1458324) (lf 16175177905) (lf 128653330300968)) (node (lf 11879587985) (lf 126457663250566) (lf 3277089) (lf 94563637723180)) (node (lf 6375596059) (lf 122610379350171) (lf 3441003) (lf 1053962166686400584)) (node (lf 8633913990596238000266) (lf 15503777959) (lf 119855827861590) (lf 91269800181786))) (node (node (lf 352267) (lf 12550758555) (lf 958549) (lf 119857237147720)) (node (lf 12013756563) (lf 5436383245) (lf 3506491) (lf 864791189650931766)) (node (lf 106113677893777) (lf 12913148743045081579550) (lf 3187075) (lf 8855491123045232099428)) (node (lf 1062946280693858444) (lf 1071986469458493610) (lf 128649974317080) (lf 96768163708966))))) (node (node (node (node (node (lf 548883) (lf 122056931524646) (lf 548883) (lf 548883)) (lf 3154468903) (lf 7315742821) (lf 94563637493784)) (node (lf 1663115) (lf 4362575917) (lf 1007707) (lf 10469687380)) (node (lf 10537312389) (lf 7449747535) (lf 3473729) (lf 1026920777310076982)) (node (lf 1335331) (lf 1826975) (lf 3441021) (lf 11141029926))) (node (node (lf 7158066364012550996100) (lf 35737416605737) (lf 1957999) (lf 1080966172666970136)) (node (lf 1302667) (lf 4765294659) (lf 3547567) (lf 102260219002920)) (node (lf 1269787) (lf 16040845519) (lf 3473749) (lf 1026922976333332538)) (node (lf 11611185285) (lf 15772459235) (lf 10470088776) (lf 108860778528776))) (node (node (lf 11074183301) (lf 1080969475564880016) (lf 1974385) (lf 131948912214040)) (node (lf 5435957257) (lf 15302435010) (lf 3195157) (lf 128649974693928)) (node (lf 88521223348365) (lf 102762974726246480931749908) (lf 3375461) (lf 125351037141064)) (node (lf 32438747504683) (lf 15369543845) (lf 981890280943468608) (lf 96767089967126))) (node (node (lf 79790579942186610048679940) (lf 1396180759362289702) (lf 974899) (lf 100066027700278)) (node (lf 1812111379) (lf 44535120437257) (lf 3309867) (lf 1080958476085690412)) (node (lf 14966595743) (lf 999920078253867210) (lf 3408241) (lf 1053968763756265544)) (node (lf 26941055082509) (lf 16108011748) (lf 10469572632) (lf 108862389141536)))) (node (node (node (node (lf 1204357) (lf 107763951239216) (lf 1204357) (lf 1204357)) (lf 1450159) (lf 925805) (lf 100060390408216)) (node (lf 702640716170477700) (lf 1581239) (lf 892989) (lf 126454307012694)) (node (lf 47832447049751) (lf 6375989319) (lf 3227975) (lf 1026920777310175286)) (node (lf 11476967587) (lf 1827025) (lf 9060024331) (lf 76974940848136))) (node (node (lf 4630585349) (lf 91880723694654925561987088) (lf 132507192090855) (lf 1026926274868150296)) (node (lf 1695879) (lf 14161584323) (lf 3260681) (lf 1053947873035026472)) (node (lf 120407194837147) (lf 16174948497) (lf 3424599) (lf 105558754000960)) (node (lf 56628540153895) (lf 15772442819) (lf 125354795688036) (lf 81373255860236))) (node (node (lf 73735) (lf 1499315) (lf 1657386792527724592) (lf 1080989262411497496)) (node (lf 9731940489) (lf 15302434948) (lf 3162395) (lf 1080992560946429992)) (node (lf 990879889489084556) (lf 12618104422856248672278) (lf 3506533) (lf 119852807929928)) (node (lf 102815948431523) (lf 13208400242012121219142) (lf 119852807815179) (lf 111060741341206))) (node (node (lf 79174032212100) (lf 100617260679318) (lf 679987) (lf 1053942378832674870)) (node (lf 10134659219) (lf 7181393995) (lf 3359031) (lf 1053936877918928940)) (node (lf 14966579351) (lf 6241869909) (lf 3539313) (lf 125351037157460)) (node (lf 130303739125901) (lf 109412288167125515646877738) (lf 94560953106456) (lf 91270471270436)))) (node (node (node (node (lf 1335431) (lf 111063828348996) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 892973) (lf 864793387331960856)) (node (lf 385041) (lf 1532079) (lf 1933532) (lf 94562832187432)) (node (lf 86871553228934) (lf 14027448519) (lf 3490121) (lf 8634058111277509328950)) (node (lf 12013854883) (lf 1712289) (lf 9060024344) (lf 7674512142180183867400))) (node (node (lf 4630683653) (lf 106114751766673) (lf 16175194319) (lf 125351037042712)) (node (lf 7600842271574581133446) (lf 15235342531) (lf 3244301) (lf 125351037042728)) (node (lf 120409073868947) (lf 6107603027) (lf 3473755) (lf 1053947873035092032)) (node (lf 1035927981061849222) (lf 13134604257418382426180) (lf 131950724382760) (lf 82473304375316))) (node (node (lf 1122439) (lf 12282388627) (lf 16175194289) (lf 102265050841128)) (node (lf 10805715081) (lf 98531217821735768226848774) (lf 3178785) (lf 837764093523214380)) (node (lf 2214846487) (lf 104576584825608357357961242) (lf 3539303) (lf 131948912230472)) (node (lf 6862972516324592599178) (lf 15504007335) (lf 131950455947336) (lf 7674728322658879438870))) (node (node (lf 9664798854) (lf 11585104750433446281242) (lf 1728691) (lf 105563585839168)) (node (lf 10403111059) (lf 5436432453) (lf 3359035) (lf 837769591886659638)) (node (lf 1297054836638023696) (lf 14832853149) (lf 3506547) (lf 1053967664244621398)) (node (lf 130303739076749) (lf 131407411765419) (lf 5771690008) (lf 114360215797796)))) (node (node (node (node (lf 1597579) (lf 114362497499206) (lf 1597579) (lf 1597579)) (lf 1450033) (lf 16175177957) (lf 981886979388424216)) (node (lf 1187975) (lf 1581121) (lf 3195139) (lf 100061195714600)) (node (lf 18143619768341) (lf 14966972619) (lf 3342673) (lf 864793387868880954)) (node (lf 1351717) (lf 7181475939) (lf 125353654517784) (lf 91268592222216))) (node (node (lf 13221568645) (lf 864788446912544912) (lf 16040943791) (lf 119852807913496)) (node (lf 3288473613) (lf 5704851525) (lf 3244303) (lf 125351037141032)) (node (lf 8043618172539877081226) (lf 14698569875) (lf 3277151) (lf 981890277923536960)) (node (lf 26940786663433) (lf 15369789637) (lf 1053942377691824182) (lf 7305793440084505690132))) (node (node (lf 1122313) (lf 11946721428) (lf 132507057660081) (lf 131951865233448)) (node (lf 14027071633) (lf 1035941177349128326) (lf 3326241) (lf 94563771940908)) (node (lf 6375596055) (lf 121510733373595) (lf 3457387) (lf 1080983764853276744)) (node (lf 8633913991695749628042) (lf 1071983720075411622) (lf 1053962168632688730) (lf 107762474844186))) (node (node (lf 614411) (lf 102816351084699) (lf 7986798679) (lf 125354795368520)) (node (lf 14161240211) (lf 12249124504285802479684) (lf 3350935) (lf 8633941017687197483062)) (node (lf 10805813393) (lf 1576312102422429726) (lf 3219847) (lf 720658412006014998)) (node (lf 1433647) (lf 1062978719843958954) (lf 131948911853592) (lf 107763280150566))))))
set_option maxRecDepth 524288 in
private def p15202 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x22c457817691c300fc03948a9835a094c12e413d883622a207fc139027a03fc1b348df848602d419848dd808a024246dc16d022d2366070886491af0ec444548d581de20e215bc2b7056a11e2469c2af059123460fa8090919f154c29a8354919b10dc24d48cb849e096a464c0d900ed21e60708878918f0c1425d48c58096220a280c5010541230e21e849a918310641fec43107f922fe1088457048522f601c808e9177118419848b9841212fa45bc171053921060b88840916b0424079825a91670ea41ff488f82da016444748b1822e008c16c48af896a1362456c2af0599210610e884091570c8c16e48a9874e0ffa453c16d114b03bc08b45798af205da451c371106521de024887691430c5c16c489f878e21ca44ec45b092d226e0fb849690c712ec431486190c205da44cc8870539225e15582de912b09441404893818a0794014808a91230994138829c8a630594298826d04b914c6298811c910f087424d487d8062022a439c2ab059916362c284968a6303e412e44718a6211c22c5c53306a916260b6811a8563035404842af85620abc23c458782ba12ea2c2c04303ee02422c1c0d70afb00ec039457b857e0d0a2b9c041028e221a0d8c0530361128e18484a28adb0c14196456380f221ca270c15709c11586181887c80d7013c0354067809e019a034c04f00d101b6027806c87df12141f743ed890a0fb21f5c48507d50d66243835886ab121c1aa43bb88f60eea094c07b0251072e03e81ca825701ec09542d580aa0b52045c07901150b4e02a82d285af015416b411380a2044a1a4c47d06910d1e23e8346868b11f41a24275891209d21adc48706b50d5e243835684ef122413b434388fa0d0a1dec47b07790ede23d83b6877311ec1dc406f80b201ba2a9c57b0ae5152e2bd85528a5f15ec29744f38af613ca2a2c57b0a95142e2c28582897715f425d40098afa0022284c50b0a1114e62a285388a63151429845298a8a14a228bc5450a2d157e2b6855e8aab15b42aa45198ada146228ac56d0a2915362b6854c8ab316342ac44ff89fe158a2a1c4ff0a85147e27f851e8a7f158429f44dd8ac21372249c58b0925160e2c184928b03160424945778b12124a2bac587092511c62bb8470893b15d42384009893a0022088c0ed00a20442446c1551119213e042884e85e3021c1784091810202420d9c05b03650bce04382f2836f016c0db41b580b606d20dcc05b0371077e04281de83af02140eb41d9810a07620edc08503b520b6042882c83bb02140ee411d80b2047203bc05700ed024e0408092822f016408b4829810620a209dc083027504e6041813885b7017416d42dd80ba0b72421c2b3108520f601f883c911f0874436411580b20452446c07b01ce04a2445c3af004d046602c811891130104047486b818a21aa08dc0590235221e068808f8102023a442c039019e01ca441c3c7059522061ca849685bf017416f44cf8afa133a019c079017e079c019808a898306340d6409b8982026a43fc50d0951128e027807f094621ea17ac08705e908ee11d80b689db026c276811290f70c0402782a910f521f6027887b85ca0b52262c4c5013513860278123022512ee25d809a836313840d8487988c2091a43bc2ab059121d602781bd005a019a275c4ad09d521962308242893f002404d8865093d1506077825c89cf1504273483980b205bc08b44bd897a026a263c09b065a20e425d4103898e040a439c04f0176022c03484b7895a12da438c19f04c121be11682a08987130c04d457f82020972291c5850a45131e263857f095521b618d80b6807b00f403a457989b612b62bc84ac90d7014c0df886a89ef163427b486b8056019a25ac57f096913a627482308ae311c42b8854689cb15fc272486983020a92288c0bf03ce08c2251c5110136128c26244bf897e026a287c5790a1d01be01d806e90cf021c18a80b6899b15e426644ed899a15e425f44a1894213b2264c57d09912176033809b10ba12a226ac56109a904460ad811089a315fc268450d8afa1432432c57f0979218e26b8176827b020c09e411581de0452430c10309b215fc26345718b1a15c22adc5850ab51386270809b0942130a09fc08301ee04fa42fc22f09d3026c274885d8afa12ea2b5c05b043206340d944f580b608640c681b4894b12942b54071807e01c2253c083027d066625384f4832f065c0cc8478869b11fc168834c90b7093c12e45018a0213be2c684ee90b3043413445738ae611c2292c57b0a49215e29085338b1a14ca42ac34d0a4214ae2c6852a87670ecc23c4235847a08d405b485388a2125a1d9c02100460eca428c10d069d213e10a81d6909b11f419a83429097003c01182c890930a04042818f042a076203ac05700e920de159883685b3017416c43d587aa11e2423c25104b502a605480af004d211623d83bd0327124c2a5857b0b0d06460c8819308f1210e02e831d05b1210619380b6907f03d41a0483d81ae01ca29dc57d0a7520ee077810880e7015c03948398afa146a41bc087063a0bc21c6c38d092d20d604382ad106901c602b80db00e120d618a82f09067124c15085830b0a140a418c1ab034a009a417c371090e0bbc2048355092614cc2c68580905b06540eb45498b0a1522415c48706e20bbc1ad482981fe04ea413c2d105d1) (q (ReplayFast.packedGroup 6 0x16c3d5804d05c2251202dc05700b200643cc804d0b3a0d2c1c787ac80330064031859680330134172805d00b6080c00c8983100a21d44bf87f68033000c101804d05c602b404f805b00321ffc43a886b0fe6203c43281f30b210066001802b0406019c00c800b08b6220c4b6445b815e027c45d42038fd2080a122c15f0696044a101c4a90992013417282e30006016440c87cb01ca0e5c4c787e506961382026c05d1016116c0268977072e207a026c00300b201743e6880b0242016c400845b072e207c063804d09521e4a026c80b00b201743e6845b072e207c06383911042057c1828395009a20441518245092d013602e805b100201340df82030b1d1e4e43a897f0fe90916056809f0032002c4be824508460b2a22dc05d0fce116c40582e700060494061802b0f2603940ab88608f27017402c801900160b243e9445b904a116c1c9879288b7202c00181250202238c2c9400388b6000c3f4805d00ae1e9c3d2879b0f2f0b841cb87aa8f2702bc04f88230661116e3ec837b02e61fa4001879308b6125a3c9c01500160e4c1bc810900ae1e4c3cb445b892a1fb41cc400388b6000c2c8c393092d000e2c882e70006209602e881e88b7164417387e9015e027c02e845b1305164600187e900ba2052001c2e505c61fa402e805913061f2c0018123072e1f92001c2e505c61fa43ec80af013e017402d805913061f2c3ff83310006118440741438286023a001c30f009a057c1a58591018a06fc10184bb09da12a400180669047002c4c682b08fb31fe43ec8823104a0b8402b89458032002c4bd48258fb2015c3d548238fb2202e02b805d0f4d1f6e1b789448fb31f6c3ec47ed815e027c22dc45b06611f6e17382bd015e027c3ed839311391f6e02e89828fb31f641c7805d0032002c164897710311f6600c800b0fb21f6c17282c9104a0e5c3f647db80ba006400582c910451f6602e88210fb20b943ed87f9872602bc04f889c8fd3006400582c88fb7030c02d8059104a1f6c405815712fe1fe42bc88748fb3006400582c900ba01643ec82e510461f4c1c887e88fb31f6441287d70722048c3f547d9871e0e5c3ec81230fd9263e40c838f103526362108496913b2274198498b86ca258a4c4c39f080e0ee24c3c39d076d26163e581230fc9260e40f898185c620624bfc0190016220a4b6c1bd12d91fa609187e88b1f163c25d497d8032002c20f82ca92f70b243d2495792ee1e9a3dfc1af0f85105620a8956847308e4152479580ae1e923c9c05d0f260b9417387be8f27017402b879505c21e4a3dcc05900ae1ee24bcc1c90f8925de17282e7102925d617e87b090ff0a9c43f47b98f6e1ee43c8805900ae25ce08f87988f7301643db80570f351ede3dc8123024a1eda3dcc7b902421f024b8c1210fa125be0f4823e92db016c02b879f0ffa07043f741bd837e06f43f84907884606a4483825a92d7016c02c8969849e09ba4b3c169022d25961bb815280eb00fc03a42df864a0b7a4b1c2ad05e102fe10280bf097d130e0cb81b280a301440af84c292c30aec23c495f86ca20da4aec14f11c603c425343f386420fcc15d82f2916723dc2d545778aee157c1f545378abe14da13bc12704ed16c621a849a8b53104c2d4403b807601d22d7c2c30b5b0e7c1db45ab86f20e622d4c2c1076d169621483a307d5168e04380851165168608082628b2b1e7c3ff82e31001007e2a2856880370bdc3ff400d801a251c2d2400d8b46251c2d08947003616b400685b1039202142ca810d0f8900362d68087003e0034042813d0b5e16ac2ca85a9059a043416187ca92b706bc3fd495980ca1e924abc1a107792556080834492a7114424d449f8552127a2d1c9470b450d1e236826302020d1a1fec41907f925462948342929f107c24b494d873a0f3a4a5c3a9087610024a3c0810106251a4a4c375010e020c1c0836a928f0de40c0814e90b3120c42c4945866e0d124a1c495029d25061e9847888971294225493f883a125a27dc55f09f524f62bb854d076d0ff6043808507f924ee1cf83b88037006c053811c920b24141a149398862118a0cac213032a06d249bc6bf05821ac249ac58109ee09d2499c19b033a11e20c6c18d036924c606981eb012124be0b5827d027124b60b280b692570374494c167016d249e19282dc924b118418b8330924708340f48921831e075a48fc02302110eee1cf83ba8253056c0768128923b083c14e491b810a085405b491981fa129a276c05109d90eae025802683970eac23c4189840206240f181ca921b05a407b811c863b0c74486491782d609f410a829c922b07d4124c0d30121090612480a30481244e1ce83b892230cd41a241b1837a06c2487c419092d243615982de859f15142ae42c7858e004c167490b8aee12942274909855a0b22483c4750791241629484929207148c2a483b708da0d0a480c25104c10fbe2bb855f07dd23fe127825e91fb074c14048fb86ee08ee09a8368846708cc11d435b86de0d6a21cc439086e02dc47b832f073123e621c80b691ef05fc0bd80b691eb106c24b43f1888a0fc424b48f383a60fea478c18f03b123be18c832f016d23b61cf83ee86b70cdc1ad48eb8102034405b48e985560b6224ec5550939239e022808e91cb0ea41fc48e386f2054a43fc02f05c60b5443f8068915f) (ReplayFast.packedGroup 6 0xdcc4cc470f80920b222bdc3250a4615ec1cc83810e2e0afc026457b86da15ea192c5bf0b7a0e4424d8165043a0c9406f886c864b0e4424d873b0e3a1c54384870f064a110438d82d10656207a387c21d0b7e16f438746f985060a5c37c473b872216fc2de849b119a0874387c8f70cdd1c360c186fc886f10dc47c46fd85260a4405b46f187020e62377c0cf01211bb61b883730e791bae26884aa8dd3060447145c78356171a0e5c24f0395181e3db879b12e61e421f5c0870c0d04ce09983ea8d5f08340eb463f831e0772305c25104b9129e0b584a68c0f0ab4013411381ca044a2efc2b905e1177646d826e8bb70a1c4c841b5843206d22ecc12f06d1171e41885b3020a09720dec02b00d106ee0dd879d037a1fba2e2c26f01f703ec23c45b9820a009a2d9c25304aa009a234c045056106ee0dd84688abf000c2d9452f843606d20ddc1c103761e7a234c7fd037a1e8a079c0f301ea11e21ddc32b0775105e046814e881723dc05b808d0fe50fae19f83688777103c48543b9867a0bca1acc2ab05b50d261cf83ea803b094400e423b8852202a0ecc36f066a120c08688bd069e049c296814d0a462552098c379092d007600e8299047604c414a811d06e20dcc16382950eda1c343a2863f058204b608687ca803b0a2c1a48379092e109414a823b03b224340968127003a0d643d683b90b721b5437784390906182c1bd873e87730b1c14a823b12fe157c36986e90dba0b041778607021a1f521acc23b03b204b4093801d06b20ee419b83390ee10ee61bc8497084a0a54243841707720b144418343050e149c357854d08290ee63b885db0e2610e4241837b0e7e19121acc41707720cdc19c873b050e0d621dcc379092e109411d81d9025a049c14a8417003a11ec2af83b906f610e42e2828710e10ee61ab853908161bf439d84830a5e043431543498476105c1a486f10dd61bb419a87a68693105c11d83490bbe17642e385dd090a1c3a1a4c23b03b204b41bc8497084a007421c837b04761d041a48775066a1dca1a4c23b082e11a423d83bb050e102c1dc852906911d0614a8417047611ec3a0848d08ca12144c9896d132a1dd4325852d10a11d0620b823b120a1d043b982c5050e220a482c23b077611ec2058529050e105c1a483b887770eec39e443986f210e424d47ad866e254211dc37907021eb411d8496846b08d41524871890a0dc44b343ad875a009a379c02503590d56176835486930b143798871069113a60668449040a13a2379c47b090a1bca387c2870e1d22f6241873f821a14ba356c529009914be29783568b17162c2a343bb8e7e1ab41628335120a0eea00fc407045a007c49d4131804204c2438c10110e120960cf825a904304044884193890a064c2d645378746120421483d1835e0f42297c52f069d0d6e1ad853707d51dbe01283408de71bcc2ba43ef8a9e145c175435988f60bbc243858107de22f41ac455f85de0b1402688210a4e049c2af882505010ee623d82870aea0ee42a281a1126e16b2387c2c5131d105e20484168db71c3c320810d0edd1ab636d81a10d590d66299855906b12126162804d107f208c1de47a7858a25120ecc1d910920a040128933107e0982205c48508161e9a4d0c42706f6126a2ebc0030bad2576143895c90570c7c17a446d845211321acc2ef10560d64236899f86f60fac213849a933b0afc441499b845611324ccc2bf1099265e0a6815101a202424cac5230a16121c2348485132a0d0a1d2c3a508f1265615f875c9327121c24287729323089c150498f866a220a4c1c0030b3120861b78820803b020c00e81d892ff0bd44bec31f115d25ee1d1842907d925c610680d3048504c609881d892db121c242871692cf1604299882a9177121c45d4535884e1132297c52f0a69258619c8354875b0eb423c41d9850208540ec495d844e20ca4a8c3390dd1251648285ac924b0cd42d7c2c30b5e24164a8854e91db0b1444148bd824e071414048bb866e220a3d3c287092508ee24a87a7047622be190849a904b0714412488388fa24122bbc4270aed1e5e1bb879690eb0ae44b0486b87c61d82379c5450775105e20984170de5219619f813706d1218618a82f2877312141cf840703260ee242bc485073e101c2bb45c38006170a416c127029d209620388ec8acb15642b242338466118a411c5290a9d208619b835b10ae0d0a405c2d1079d1fde161884c8feb0b641ef43ef890a101c1cf83ee8fe70de44ae47ed817a22ba22dc32108b502fe03c80be8947031c25143bb880e0eea02ec41d00b916be20385ae8fd30384492456d819615b22b1c0290ac51eb61bb87ac8fcf058c08b47d981ee259a2d2c4050b491f4e06a88d08427084c416423b85ea0bcc01282b9047607723d6c13506d51e9e24a8797826a0da423b82808f2b0c8c4744793830216aa3bec321042e0fdc22243bb858a0eea2d0c40f0812104c3be401f803e11322cec0cf1179165e1e3858f831e06b2270c2ab11410b7e1ec82de88b70fdc179423f81ae01da101c0dd030a08fc12381f986f2263202ec1d303f1016e20983b6809b0dbc19b83428033055c06484ec8007000c08080190f72015c026805900b61e64172839712e1016e00180190242016c02b8003020200643dc804d0f2e1e5202dc00312fe168200cc0570032))) (q (ReplayFast.packedGroup 6 0x4241bc80168847015c0c085a684770e8c11d40ad80ae005400588690211005e02b80ad013e002c00b8497054a07cc121894f0359105e1e28496815f108c098405982b205da02bc96b015a027c02b83e3048e170c02c89830006157c2eb85bb0b9608b408687c680af015c4c180ab013e02bc22883ff0f7204c40c240af87ca02b4055800b002e126c1c5829d131a06b44234057815a02ac02c805707ce02bc24d829d0722260c30383ff078a211a057c3e7015a02bc222841b07fe125c09883950b250ffe00a800b026204221a4c57f0fb505f60be841683ab11dc41481d5050109fe23c827f0ee9085e1fc83ff042e1dd2167c44b059e0d22496c17109350d861b0831f0bbd242e23c8829867e0cf401341cb8572072a1afc3071215074e49681d3083a23f445d849706be20a423c46eb865e118a1d8c1db0dd6019a0e8c41d076207441fd458780f6161a44ac16b04f622524dbc3730cf126d619f810892cb25940a540678056030c092806692cb259409f49b380fa080425f4513909a144c17449b1881e16024d7c37b105d1e76280879c934f10ec472499b82ca226244fc04b113d0ece44a83b302710d9e1f98366823303e408c45a982aa16a24b8c4111335255e1d489a6928b037c4d745bd82aa16f216bc30f05ad202e03e880a803b0ed400e47ad83d625c238ec0bb0e39171601487ac8af710642bd442f883210ba09fc169027d095e12b85c48f4f101c3d348cd880e2512424c4131091207e06888e6828703440a145a9817a05da10cc957103d06e610c81b887130e2446643ef8b520b041f746a1849a2162247c48f0d420a924d7c31b10d926b61c0849a93571bf44d4c3891185269e21d88e50802107410949a588f611f43a349a380920b324cec40706e61e9a4ccc7e10f86048c3cf49958652070a1e4c41b0791264e16282c10e9926460ab81768b7b04942de46d587b61b524c7c3850882126a49bc2b705b100460088021021113ee10c88b689c724dc27182bf0d6d138e162893681270344049449f862a0bc20a8c047008605421f6c07f093d0f460e4896e8333138c0cc83d0875b0fb427d82748277093c0e583ac81e303c409d45d987061762409c7a310260b9c407498b8042003c0d641fb883a074c0fd47eb8fd6125a4bdc10712f5016e162805a8df31be4465497b834e24024b9c40f133924a6043831f125114be29783fa88431084198496f880a25ea4b6c335058a0dcc1a1492d883a074c1ff486d843a24b2064c0c910d9231e06588c692cf01141f5495587b2249a106c20d12dd2546172806a90db081425f43c9874e0f2216fc2ab05bd08460708210898f05642634211842221b20e0c0c503810b5e1a582d681f703e407d44c7860a131a49dc3d906390eae15783aa926703dc08b491181ee20e2485c4490659080e0b2820280d7031c035490583e211a221bc08d02a50c6605b8437119a0c6423148f984b6216c479c047021117661bb85d891b726143d248bd870a2332003c00705a522ee0b58280912b03f409c487d81b615f2331c2870cc521c606c88e08b4710742d1485788f6215a24fc309093d21be04280831129217e0428087027921460e9805d03f6034c0474557908e182c0238850833306642ab45718ae20eda11bc0c7046d064e203819290ab10741d483fa90a3074c0ea81ac87a312041e8484f875210ec1fd44c38432130a135c5c50bb90476136811c836711e40cbc3df032e086413581b2909710ec24d4827864e0c7c472480b809e0314100809a8fd70dd41bc813a8ddf00e437747d780860ac22c5c36f066e0e7c162805b05de162a3eac84d066a21523dbc0f101ea0da2217c42f11c91eb605d806a8f3b1204271c1af09c51e6e18b82dc838300b40e04791805a01a2076c0ed02551dd649981d68ee70c7c4c5476d86a20dfa275c933109d08be275822e83830704033471d805201a238dc0a101660cc238cc00f0e31164e3dc85928e33008c16544e9860e079c27441e380fa08040f1885e8e2f036c03b4715883a04c237fc4c10df3093c023825c8b5b106c2d646f186ea0e041b446d5843606e2350c21f089d19be18f82f0893b12741e7461586a61f722dfc161027116f601580e7018604ac375806883b7039c0aa812a833b076c0eb819d07f116b61d383fa8af710c41fd45138a46144a28ac3a905d50cee072833b069d138e126826685d71074479411f823e0baa1a4c4070691112e20385ac869b02f443e413386ee04ca192c0ef0fcd0bae0ab8112846f0b9c017806883870dd437840b588960c9405a85ab0cdd02d617586ff089602d438487130e2a0cd42bd852d09c6185419285bf0b7a0dec1c38385069a02dc38d86a100ca1a8415283e1043e08dc38c81c303421b52175c44b0e121c4c38a83350af6144c30a83250a2a0e641c3811b0df20a1c24b86d5131a108c38e82c706560afc3eb87eb02460baa37cc71308960c9428a839907021c5c38482bf092e0dbc20188ba8a2b0de433745038092212c08440b5910e1c541c0871706720dec05a80a3089616fc2de86fd0dfe1be438487130af6140c296834d0e360f8c38e886f0d41112e194871508961c243a084350e361c4c15f873b0a4e1454413444b8e82109c38e840f0e2a0ca438487130e76112c2934741871e126a39fc22d10651cf607082a48e77) (q (ReplayFast.packedGroup 6 0x243c395417d866a1e9a09bc72700161cb43908373058a10341c08723066a2134293854d130e1ca442587a70e5504561278936821708540ef404d845a1ada005c00b009a042c4d281370e8a1c843a3874b051e1c0418382ef08260dc402e8115038904de005804d021626940c9828f026e065c162841300ba1c141f1875b02fa0a820cbc2c508260b3c0cb828f0e11065e19b805d05420f8c3b3419386e601743ac87270ec60cdc20482ef10d604541478706822b0e8c08a410b886210641fe849b05260a440e7810b000622f44778232821708540ce819709d5013600589a5009a1d1439087470e5e0dc4209810b0e960c1c0c941c587c61d220c9c283135e0bbc141837104e6126a08ac24d0902154c467855d133d042e390872f05060174218826709361d240b881cf038a08540ca829d021611bc49a410b8862126c1bd81150496119c137810b0e860d3c2968549104a244a08ac28300ba24d2026c00b134a0bc40268137022a1ccc141875d058a0dcc0c94115858a104c1b9805d066e0b3c08a8736826f1c94167872a809b0b14209837308621064133849b02e2073c0e28215053a075402685470a9e04dc27b85290e660a0c13a846f0685013602d839b009a0fe2178c7590e4e1cd419b828305e216c4133837b105e1d8a178c7270e6a0a0c3ac833706e61d84178876307460d544d7849a86ab0bbc204828300ba15da178c7610eb210c424d81cf038a0654178847f0ea10bc6218849b06f605c420c87270e6a0a0c19b805d06b60e741788275073613f41fc853906a90e761bd8337049609bc0858751069e14b4291835d868a040442d41cf9182073c2bd435b8e4e1cd4141805d0e0e0a74126821505e20e6c2bd4267886a099a178c553119e13e41768275038a2302150c39d049a12042b84273884e215a133c3a9085e20dc0cb81b2809b093c0cb84788017002c139804d0e8a0b14133417d866a1d3a026c273134a01340be82cf0e9a0b3c177837100ba26c442b8533084e0d7424d417d84e6013416785c900160d6c141872f0cf205f41f3404d86e209cc00585a106b601743a582c5066e0134441417d8006263c09882f1084901363a582c50baa0a1414186e50e6e1a0c1498849009a067c293825b0a9a24644c3817d0ecd09ce00585a106b626943a3876304e61d64177833706e21d9402e89b1105e15641bd85a50cfe0a843b0427380061d6417787650ba6017414282830dc61cd433f828f0e0e0a4c14882730ec2263c205427387461204139435b8e561c9c3908725059f0b14177858b13420b3a139c429066e16941ad855d04e6154a1aec37b12c21d0a183c3390e85099e3ae826708950bc6148840b01421bf20bec003131e0de40be86fc8543000c2e9849b131e087445988f70e360cc406a87f284cf153c294896d0e9d04561418882801704542398477032e0f9c425843b134e255c00582b706461fd210fc0210edd065e2ef83611185045608a849507ce0ea44d38837032d07560ea8724822b045441b897d05e20aec1f3819788f210ec0cb41d58e52261c09bc6ad0a9d045608a813682a30a1414186d8826f252c1f34115842a125c20e8774821f103c2098764815b0ddc0018135022a23ec08381d480bb121409b80ad052a1c2414c805d0e96043c1c0837510ca045c3aa863b129e04343b182c7058a1e0a09bc0ad021e0174218849b07ca0944487835d0aae0a0208ac90104a204d40a888fd132d03ee00188d680bb017407d80ad052a1bec128829904ba04543148781021a1cc202ec307015a03ec02e86bd026e10ec1f085150eca09043738993044e0b1c3c541378d7a02b414a870b060e094414c846b08ca1da40d7826709e614142ed81370dcd01760878307015a0a542358465091a017430785f3045a0a8428284f304ce06bc1c0884b0c710176087848b091a017411682a10a0e129429a89ac826f043c056841d11fa04dc3f5405d8006043c056886f04a20f7c10f822b0d2e017447e81a7034604dc445890a87bf02b414a869d08d61234150850509e6216435943af88761452183c0ad052a03ec242846b091a1cdc384876b0eaa1aec11682a10a0a13cc42c863a842725ec04f4203904625b2087c487090a1d740568297021e0e14461410f8426080c001848701f61ccc3af84850eba1074370822b0ba202b4183849b0e9e0e1c14a80b70e0a02e40874307890e12143ae841b08760f9a109c487026219f2087c48701f61ccc2e785cd090a11ac232848b091a0a84282850709e612941348267089a113c087820b060e131435a84ff035e10b2101c003090e03ec39984850eba1744056846b08ca1234218841907c61ad414a82990eb61c1405b81af0dd6099c10f8500839f0ebc33740fb851602b60018489015a1c7c243872501f605cc0e184850e56170439e89aa81f7000c24480ad0e3e0a3c37a85c1090e1c94242872b13521bf40c186190e461624086877e815b1224242872b090e1c941ba80ad127e1b5a056c489090e1c944d684850e5610c43968427091a08ac1508507094a25c2055c41908c5027e001879711f6073c41440578546080a00bc003020e16e200ac0fb022d002e1d4841d0802084c1ef40038006015c42380ab04c602b400588b503020de41ff825b013e1fe40e1891911a2053a001c0150016000c2cc84230f72) (ReplayFast.packedGroup 6 0x2d634a80f50b1202d432287130e960c1c360832b00ca1f4438b8798816b06c417f80f50b12082c1aa8249036e02d41ae8395047e0a8c24b83c5037619721aec2a511920d7436386490ef206bc4cc435d86ce0d7432e43678c7619441afc32b06bd0d764cc810d035e1e64032876686ab1ddc3b1835d06560afc289420b876a0f9a0d8c0f50b1206c432287130e960c1c36080650f32232411f82a483630f842d0869307c20b1c17f80f50b120b143e58355058a0f841638397072208fc40c881b0f4a0c1406381b106561d520d8c15f079621341a58527102a153442183dd07b20edc1de88170ffe20741d0807f041606c21aac2c51206159c3c682a511921e944c286490c760cd4195848f110503d642d824f06aa004407a80ef04de11e41eb81b486bf0afc16885128273008c09c4281910a1e7a078c281117603c21aec77b05a21d8a066c0cd06bd04661368118833312040cc435b809e21721abc05507d90d5612788f8869f05644634345883a214211dc47f047506860d0819c8687012445a433f850e0a0c300433d8bca0a0c2f1433388ee2254378431988820752183c771021a1912142c2850cad09260d2804c8457263c24d84430455054e0a981f183e2092217fc3730d11067612d8263020e0672178c017033a0972177c25b04ba262c479404d84a60132176c3730cd10b3e1ba82ce825f129c097838111310a161428652859f11cc1c0836713590a861588942853303cc08441538086011c0a9429386ea0e0c1cc4195832a14ba148c025051f004c0d64277804a075a13ac6ff022e09ba139c013123d045e1278541022d099e077826e84c311ec49e4235888a0294059818482a3054417c82f70f65054640b82fd0f6902c60e4842912de15944b840a783ce1a5a00ec0a701620542005c00b05160072026c01104c1007e1c5849a803b002c00f804d0e8e007433c400380062512119c003125108ae00188b2842b000c43342138006259a108c0030755080e001886c83bf000c18c41d580061bf20e9c0030e19073e00183ea8343000c2e3419d800616ca0cbc003081505f60018234825b000c49541278006246a080c00311d502de00188f6815b000c420409f800620c2046c003016d009e0018026809b0234005801f009a104c33d83e30d020b140ce408d8016007c026867e80b7156c2a8404d803a000c3a885d3052e0a6431b8439039e075200ec37903f2243c00e401f803e19e400f872f00161d1c098874d081a269402e804d0dba1094143822b015a228c3a2404d8b921ac4116804d0702084a026c7150e960a64319874302621d144bf82ef009a041408b82950e0204343e7404d8c661d0c42d89010e02046c0f9810d0f91007e00f87390cee1cd42068731066a0dcc162896d0f4e149c39b854d0e2a0ef436c81a10d55007e0268685009a0dcc33f840d134a0174162805b003e124c2ba85290a8a040202dc04d0cfe002c1288373058a19ec19a884d0f4e149c341854d03a60e6c02d404d80160134163808d13261d5c14c863d052a1c2c08d812c811b0234026809f06e6049a056c86f070202b2093c1310806269402e84930aea14a42a282c50203213436f84150d65027e1b980030e2a002c14c829710de0de40988403134a01742498529013e0e041c2820311ee02dc4108436813f269402e800b0262100c4bd871510de027c101833511061cfc271408d80160a540058299050e0134163811b011a1b7c36881970c090236005829902361244026871502fa000c38a800b05320a5c437849106f2077c1bd8381070a080c47b80b7066a120c21b808d0202053c1a281270a4214cc2958357069e043431a41df801625ec38a886f013e080c19a849103be1e9c31d42038eaa0b3c3a741df858e065e08682c50f9505f6381817d016901360058765032e01320eac2950e0d01360988403134a0dcc02e804d1065065e14386e3052a1d4431b829912f60a5c383811b021a065c0e7c0030ba60de41bd8381070a1d6447b81d8832f1c543b185d3013e25fc3ac82ef0f9d007e33186768017002c1ba81970016007c4d6843107120e042d881c502d604e419f83b2838b0e0437883b906d506761018986832f002c00f800306ee0e241c08949027610e4443816b0bb222cc1b5833d10c1064e1bb890e827710c44d6410f83920eb200fc01f00160e044a489ad0526043c09b8678821f0dcc1c08293129226b409d8381052625244d6810f032604dc33d4193858a0e04149894906ea26b44b685270a32064c1b5813701fd064e001894905da25f417f870d132904ee33f813780061e4c1088868803f04dc4d2805d0326007c3a68739021e0dcc14185750a4a25b43ab401f8016007c1c08949110e26dc0a88899070204cc44389490262093c09d842511961774425818c8277000c42d88cb020e068c1f388290275054600180b30e3622ca00fc00b0702064c09b800b134a126c213840d00ba0dd40a881970e5e1d0c31989b109de142c2b386a10e02007c4b886dc803f125c20e88cb0d621d2c0cf801e832f103402e858109ee23b4199846f04ee1bc20a8c28302a2125c3978731083a0b1419a88cd0e6d064e09b89a50e8e1cd402e83730506043c3b285750a4a26c427783730ea218dc19a835d0d421c1a09bc727026e002c39083730e4619cc19a83770f4e)))) (q (q (ReplayFast.packedGroup 6 0x7c41344275914a1eea134c0790f3e013c25e84b50ffa00cc3f7421b81be1f840ac815502ae201c3ee89110f8505f63cf8805009a0b9c44b87fe824f1074425884f08760ebc413817d125a09a40934217842e1112106c0c310c507c61e382c6831b0f6c10d818c83ab0d9433741d180fa22e20e7c41108d906ce342800d0e721af400581cb036602bc38585890c7a1b9c120810d044e1f1a0e5c00b001a1cc4359818f0ea60f943ab822d03661c0c0dc81af0ffa09040d48847048d06ce00581cf031f0f84005417d8752216c0e881cb1196011c0d9414b85ca0754034406d818601b2055c05500fe0c2425f404382fa163c021804704ea02ac05188f1124207c406e827d029502ae023800d031e083430581d70c7e10cc05542758b1e011c021839711c5068e19a81a283ef1f5c0fb838c84df010c44d81ac84d3028c050829c84bf0f94005425784f62462003c4c90a1a0d2c18780070489087e0178069046e030c3f14191843e0642114c2290c0608b4113860c845308a41138630848f2474107c20f0142091a0f9c1f3048108e61c885bf0471094e36a84fb093502ce14e80b3070e0652091c98502460b8c3e6421990020c3c40341cf849e216c12981a51195068e1b98972832b073c24d40218042065412b4011849e004442d82530346232a008c24f0432004412f898b04cf13d42ee4219849e232c42d8107020a0862008c01104a706d413385dc849b0b142fa42438586090a124c47308ee09aa121c2d108fe21343ea852706f6155424d84271299072e20e81cb11c908f611988ae839b0ebc0e6411782da045a11dc0cb098d045e08b858880af083c02b41398272218211cc37506d1086626085dc813f217c04f83c8842f217c0fdc43f087a02320f8c4191271073621d88551096073445b41dd890e122430f41cf910e11120d3c1a7033107261c8899a836703cc01341b184a2240447e814503f506ae1a2804103f500b60168950834f0e5c15041838792106c0e7821682a711ec23e8640826f103c209864e821f06740d181a705e1007e163801e81f7193c1618646803b05c400e400d801a0de408780fb082e043c0838136821f21a41bc818104c6054c37440fb801a041c082886906f2251c087813704b207c424b81f3084a03ec43483790302053c24b847903e60724148839906c60d0209bc869128e0604423825b026224544a1816b123226b41c0813682fb107c098410f821e00340c0894710d208ec1cc8171070a05f2087c379001901360c1879e803f0664005400d860e06c400f800d021e013420c8239054a096c42384570d5e06aa087c10f0363003400f84191101043e00f800d083208e41528457021e182c12e8923035711d41fd410f847a004402381ad03560a2c491400d801a007c0d883c907ce098c45a801304b611d423b88cb0876043a0c1c80105ca2012006c28b0019016e15c8940801b016c00683c51101003600f83e7072a060c49f800c835706a445f85ac80b70a9410781dd003e016c12188d9043202942b581b303560f1c1e083e105320b7430381990bcd06ce1f3843b0365016e491819f083a06a40d384970b220f9c16383750752215414c83d90c0e0664124404980920a6200fc01f00b60e444a98880849318dc31988490c69007e02d82a508ba125c22b801e8477117c2c84203878e080a05ac811101e0b8c3d1405b80b602d210cc85b0df2093c1378011035a0f840da420b8c8a1934424864a84071bcc16641dd8b12093c15140a9856e02a449b41c983920e5c152410f8986263c3fa400d821e0bbc23b847504a2096400641b384860bbc052847504a60a3c3fa400d8ad622a400680130366080c3fa41b38632126c19181b283ab00ac01487ae83a7012402582628393038446f41b7931e0b620ccc21905fe26043d5410f9196093c146827481eb22ac493849a80b709a407a85890516016c005824907c206dc08781c90d661c8c38181990ea50726333810d0f861a040d78658821f18e430785f30332186202dc28b04d203d42c4805b060e07242f4810f07c21a3432d839f00ca0cac1f7410f87ce092410581b70cd6043c032879f035e1a3a087c6a9050a093420286c5021e1a6a0e4c307051603d419a81d303920f8411d810d05da16bc33641c987ce092410581dd03aa195433080650f42072433241d5821a1f143cc80650cae072432941d3866a0a2c07a81d306aa0f844c7859f058e075419582bf03060d0a1aac3e70492082c0db81dd06e60d741aa835f0c250d561aa81c90bc2256c2f5435d86be188a1aac5ef033218220e9c3730b5d016e02d8686838b0dd40e2405b84d2074c14580f50b120c1c1aa835d021a1b6c10583e100b50d763cc80650d7e1a9c124820b03ba25e434c4355860e03d42c483b5058e08ec08682c112b21a7a11dc2c70f961e6403284e280b71c4437b86d30476016c1e841d3851603d4308861b0bea074c32083e10332190a0e9c59b076a0f9c4c782c703aa074c19582c106870a940708818821f0e8c214810e84d303d42c48269001618f4385875707c2092408686bd0ed206d43df4307807600f413142698d161a4407a828b0bda19c433a810d0906093413484f10a461cea17fc97705c21e920ccc3a308520662151c25b04ba011c41d423f858620fc3fb420b920e06a40d8c34304c5) (q (ReplayFast.packedGroup 6 0x35440240d982ae04643e1405b8b7a1f72028c3910fc204b43e1815700be04940278001017e201405c879510020c0c02880d30ffa016c25689b30ff6066c06c807f00f6200c3ee80fd0425036602f83910fc21e54400805101a61ff4027812d0f86055c05f88050606049402d84ad01b1016e02f800101c202fc40280b900d200b4015805a825b0004050811d81f20472092c391000211d4050801513310276000847508ee028c0f081e504fe1fea02dc2590f75000602d87b100021ffc05f803f85fa2012000c075013a029400080a3007e200402d80510fc204b43d880bf100a0be417e88030ffe0ab409284ad118a00b2092c00100b6027405280a300a21f8409687fd0a3a016c3d880bf100a000417c880306c20384066880907e611e2028c7b10f3e02fc4028173027e014426d82fd0ffe036e2d482f90fba1dcc401405b807e200400080bf100a033c06980d100a2036c3ff805b03e200b202dc0bf100a00fc400830301c202e4259851f065a000406987fd017e016c40240db81a61ff4067879f017e201440080e1017200bc03484b30a3e036c02dc44900b5036e05f88050606038405c832c81b3032402dc499101101463f0828d0f3d00fe0528936800302fc4028807024a200400087b1007e1f840a8805b01ba1ff403c8055017e201418280b9014a028417e82750ffe1fec156820105e60fa406c84e509ce12f4028815d0f8624cc3ee40d9855a062446287ee807f016c03c8055017e201418280b9014a05640be84bf097a04fc272879f05f20bf406c88030ffe1ff401f80da82fb016c05f880502fa1e7c06c87fd04021fec0a880bf100a09d617e845b055a1ffa0bec159017e201418280a5027e14f417c82fd100609d43ff413f80be05cc07080a10509016e05f880502a2202402d87fd01b21e7c06e87e100aa038405f8805014204fc0be856d0a3a0a16256828482fb016c3fe80dd0fc2056406c879f017e201418280a508560bf43ff817d0a7a09d61bf835112c505f607080a10a1e12b416b871d04ea1f0a09fc7e100f202fc40280e101420d3c254828a80b701e402a80bf100a0c1407080b9040a033428d84bb0b0e057c3ee80058fb21f0a000c1251002015440380e1017e201406980d10ffa1f84000880300fe00144048205089208ea002c803017e201440382f70ffe200c03f80d10fc2056406987fd019e1e7c02a80bf100a038405280a3000a1fec10084a304760f2c2238445027a002a002c0451006034c067879f017e2014002802d03da165a016c79f037600b43f74005855202fc402830501c202e405280a1014612a4259850d0a3e21ec169832d07960d2c22384450f860fd400a400181a21f840ac80d30ffa015405f8805060a038405c8001065a0334223880900b61fec10089b3000a143c09f405b88b6016c3be400581a61ff402a80b9014a001415384bd0ffe139402280da827f038405f880501a61ff40668809060a02e41f9832d088e03443f08159019e1e7c052856107961df43fd880b0a7e0dfc1a885df08f1000606887e1019e1e7c02a80bf100a0c1407080b90a36000406987fd014a081410088090ff60fdc43a82f2824b04fc0be8803056604943d880d3051d0496403813f02fa200c15981250f3e0364147c29d0ff904960be88030132038405c82a10ffa03743f0828f0f7604942bc871c85430acc14ec2050402202422d87fa851f05f44018099017e2014182828f095214ec3b68836851f017c07080a10e3a22944cc426985f21ec20bec0bf100a0be417b87b10ffe034c3fe820502f904fe05f8805100e038409f87b1019e034c06887fd04d20334147880910060b7c00d42698f3e013c3f080bf100a0c1407080b90a360006000858704d22662000c04f0a3a146c256834f000201a2147c0e1017e2014066893b101109a63ec87dc82fb0b7c404415185f2200a09fc0bf100a029417e88e90ffd038607080bf100a029409f82df07b205f418e80cf02a104fe09f849a8437033c4ba413f817e2014070879510861ffc17b880281c302fc06fc805009a200417080750ffd036e156845b05e60b2c3fd83e9078e06243f740d5807e0be44848802817f02e407080d501b61ff43d8879f005204fc06f81c100d21fbc05f81f10b2902fe05f880901aa1ec416f87ff07b20c7411340df8172037c3f080bf101204fc2bc81590932201a09fc0db0f3e037c3f080a104f502fe06d879f01aa1ec401480df0fc202e410d80bf100e09a42ca813f00d20a364cc812511aa1eea09fc26910020c4405f880701c21ff410280db0f3e013c06a87b100f2037c3f080b9095204fc25d81550fb909a610d87ff01aa1ec4421822785f6200a05fc21b01c21ff410280db0f3e013c06a87b1005201e406f87e1017202841898159017e12f425d84ad096a135c1458595051a0d6c13487bb069a089c0ba426981be1f840ac80d50f62036c3cf8313017203843fe82050436013c05f84ad01420a2c2ca826911421e6c15a825907a90a3606d80df014a0284458899885171e7c3f082858e3a09ee4cc8275824a09d209fc4ab096a12a410d87ff01c21ff410280db0f3e013c06a87b100f2037c3f080b904f612ec0ab87c305f6200c1b2813f112609f43fd427b86220c34400895f1005086e2708801062203843fe820501b603543d880b90436) (ReplayFast.packedGroup 6 0x11840dd406f900205cc01687bb00521f74073815500de1e7c01580c3012a136c26c84ad09a201a409580930b2902560b9880100de1e7c06187dd02aa00a40bb406f8fba00b4000838f100e0e4c03787b100720534047409386a220d2039c07300f30e5c3f0407380f20c3c02a802d0f7600a40008159017a218c0bb81ff09b6085426681690f860d2c089406f805a1eec0188079061e015401480e702ba0e5c3f080bd0b521fb443184d903c207fc268812b111a0d4413881c7093e09dc3fd403f807e0aac0db835880b30be416480450f610146014816f02ce1f0c4c887e0807f1ffc40282f700dd00be0848047108d00b6017802d10ee1ffa016c02d0f6200fc113404192aa1d0201fc843005d00b6000802d111100be0178805007e1ffc016800111ce1c3c06787b0805f00bc3ff802d0a0500be1cb87e1071e201c000857d0f3e030c400802905c600bc03484a9000e229c3e1403f80a200b6014802d0f6201040a381450fc21f740aa803f0ffe016440280cb02ee136c256823700e61e7a02cc03f0ffe00b43d881470fc205143ee815506f200a4000887d0f3e00bc061817709b612b404a8068807f00b43d881470fc205143ee81550082000401f80c900b201c43cf40598052030c0bb84db09ba12b402c87ef03821ff43e9859080b311a448281ed03ee1ff43fd8219101500fe000803f11c21e7a01fc02d0f62051c3f081450fba05540148805019605dc26d84ad06f2000401f87910b1a1fba01fc05f005a1ec40a38098805b00b43ff803b0f3e00fc3f080a70fba020c066880500b2013415581a11345016605d80290e3a024c257880709ba0162066c02d0ffe16441e182c681930de418b8873129e0cc2053c03f01120de441640998b561e54026403f807605040bd81810fba00fc19287c2807f0e5c3cf80bb009e01e4402803f006a0c0c180880100df210c401403f900a1e7c01484a905f21c744018843009900d60ad80290992133c25d8111025207fc4484033901208143fe402d806602ec05e802d0f3d00ce03787c3006621f401f4033806a0af401480010f3e0bf440283970fc2055c4c887ed09b612b438e8595062e0cc43f480330ff901be15e8379005200040778839100e01bc3cf82fd100a0e5c3f0815902ee136c256871d012b165418b889c812700a438e84af09ba036a035c001019202b4404405180020bf444487b0805301443f0802900870e5c402403383c207940f387fb00861fba016c5830fc100a60148051072a1f82014c0a7005201443f080930002029c02887e100d60614066809501320a7c014859d006620040f08497113607d43fe81bb045e00b2035c029110a014403587e0819b029c01480510fc2024c01480a70b3a1e7c063829f0066200418180551136125c3f781ef03ea0332035c1630f8600a43cf812100d5029e01480510fc2051c3dd80a70f3e048408b87c281a30a7c3cf80c7092e011400085850fde237448a81ef019b1ff40dd81e30ff5029e4428028806700a4442802900a21f84019806b8ae61eea019c79f00661ffc02887e102421f0c0b180f90fce008c08d824905ce0b6c1d2800a806700a402887e10ae61eec09087c302c600ca02bc00111c100a6014805100ae1f82014c00112ea1ffc470832900a21f8405387c302c600a40268033855603e416d811b04920f52014c7b1000225d43ff88e10f3e00a43fe80cd0fde06ec01984b700d5033606880cd12ea1ffc1348803010e0ab402583c7021e22a2068c0a70f86014419287e0814f033400089750ffe23843cf80510fc204843dd81410fba056c3d880a70f3e013c3fe807905be227c40487ef037613a2053c7b10652013405389a3019f0ab40a840a78ffa1ec41e383c30fde06ec0fe80a6819b00044ba87ff11c21e7c06687c30242140c3dd40cd80a21f840008163001a061205fc7e70f8501ce000807280a3014405cc07d0f3d022e44287b080fb000403b406d85ee2012028c05f02e626640b6805f02e609ea000c0a10002035406687b1019e034406687b1019e1e7c02780d30ffa014440380d50fc2056405f880501160c1400080e10172028403e87fb01ba07b40dd806d095212bc25984dd0a3e095c0bc856d0fba08942c3407d809e0564182807d0402202c4d9823b09ba12b40bc822d00d9037600080a3033609e40eb40cd817e201417e87ff011602fc40280a505f2033206ac0a10146029408087b1011602fc40282fd05f21ffc066c9631005022e1a8808a813b0bf43ff408b817e20140288807060a000407080b9019a1ec406a87e101ae03743cf87fd01fa03e43e1808b01da02743ee408b8052013c03c84d309aa12b425c809b0b8a0884045409d81ba1ff406b879f0002038444a809d0282158c09087ba81fb0144403800102ba057c3ee87c304da243207cc0f90fcd035606687b1017e20140288807060a000405c80a102e6056408e87c305fa1ffc06a837d0a7a150c26684df023e05dc3dd803b133103560288807014a0d2c474880081a304744cc40cd8002028408e80bf100a014440380d10fc2034c3fe80cf0f3e038405c80a50f8626644c884db09ae137c25680070a3e087c40080cd0ffe225c1ec880880a301443ff80bf100a086c02887ff00020e443f080d901c202fc05c879f024a15e410f405180a21e7c06787b1017e))) (q (q (ReplayFast.packedGroup 6 0x562ff86c30b6e1b2400980030d960de400a849b003a0dec1c281d9011a0a6c3514015826201dc2ff86c30b6e1b24003801300061b2c1bc8955002a0dec1c781d903321a8c1e18004802b0de44438399003a0c6c046401380061b2c24385b702f605fc00386c90d860e441cb833908fa126c115842703f61b34367847f05a20e8c24e83cf049615442918348800f002c32c8007015e1a5a003c0070cb2096c42386a50b6a0674009802507ca0f8435c81b3001a1aac0f080b100321aea003c659078a04c2002c24f03a622b2001c005135a25244c784430046023400a80070006035c199893707c2007a00ac005131e008c1ba83811096070c0e280150666006c432802f04b9005600289ad07b6008c1678015131e0e0442581c5001a04cc09a8969025d008e002838102ca0a4c2d8871a800b25241c080050386009c4d688870052114c22c832f03be05ac0114029800a0e040e18375004e065447a83e6804f0c6c4d6402382760712002c94907020dd4011802702fe05041b58005047a001a013c023004e0dd41c087b7001a05940178898804f0dd41c080230f6e0a5411c89b5008e232a011c85b06ea008c42989ac80470f9c1f2800d07020dd4011836b02c2226400289ad122e04d409e823480470e0424d83e506ea0c8400283f0803704e407f4019874e11dc12a8182801f11ec422849304c2067c2948346801324040d881aa800f02dc002c21d13590006004800f1006006c000803f0009000603e800500020c5c0188330800b00143f08007005a14c2003c7c3000e0026402800500f1001e0078803000a1f8400082f905ee1ec43ff8045103e23740a181490fba001c063883d0f3d001e0ad802d0f76039440080050fc2003c40180070996133426880ab025607fc1a9880702ce04041938809040a08243fe81eb0ff5001e0ad8329005a1eec072800f100620041848055000a1f8403f8029048a201c0b3883d0f3e0134015806901a200d42544005805200240ac8007100a032c0bb84db000a001c40280190ffe003c40182ab00b1001600380050f62008c442804c804712b40038805019600b43dd802900fa06f43cf4019801e200c036800780321ffc0078803004600640138801000e22142ca40278002009a003c007005a1eec00c87ff006e00240ac800f100600a402180ab095a01a405c40279142004c18b80270262023a013c4210561001e05c805f003200040038595062e009c198400780321ffc004800700822002003c029005a1eec01b809700d212a40ff800f10060c2c000887f000e0f2c3e180330ffa00e4028831b08b2085c0054051901210ac01381b28073003c40181690c2a016a019c001040208143fd8809010a223a013c46108aa00ca00cc009005a1eec01480390f86009c08f84cd09b6006404b89908033002401c87c3004e00b43dd80e5001e200c185815900fe00a4276801901861ff4438879e804f0d2c013404f87ca0b1a01cc0710f3e00e43ee804f001e200c004830b02b205cc03f8029041a03dc0b48083005a00040ff808d0636202410282090ffa1fec230827d125e1eb44b240398f3e030c01687bb009e003c40180090616056403f802906a60ec40ed84d5099e026c26b81ff02ea0a7c11188790ff9009e270880080470bec3d84009900e008c00480df071e201a004c807071e00a401687bb100e01443cf802b018601a425484ad0072008c40080050f62011400487c302ae05c402b4009900e00e400287b1008a02040e580231002003c4018309055200a401687bb00a21e7c01580c300d212a428682d508fe12b402a807f00021e1c3c4816f00ae055406c87dd01ee02b440482af079a009c0c3800901d203ac238833a80af020400788030612015403f8001097607fc035808d0ffa0c9c40481d112621fea028c0570071010e05e80c305021ec201cc7ff001e200c1c7806c80470e3c01f400f80e6003c3f08029007220140658023063e01ba011c04300ea003c01680230f3e1674377838b029a24fc1b2882a804700a401c880500ce1ffc11b84af09ba0c0c02a8075001e1f8406580870002014404681ff00f61f741b281d505ea008c00982bb03f6129c175809080f701ec0aa820c80eb003c3f08039100a032c014806f900e05640bb802900ce1ffc26d84ad046e02e2007c397100a003c021c8431001003e01480670ffe01d43cf8237095a031c02780430f62000404487c30fce01bc0b1811b001e1f7403d808b02ba201c14d823281170c0c0438001097e07fc04683211012074410287fb12621ff2044c0890052019c3ff80750f3e08dc25484c9048a0e444034089805a1eec07180e5017d01d604580438086019e03380738f6200e4002406f81ee1f9a01cc8430071016e01687bb02c605a402d87e080631e7c0f887ef00520004223846108aa1ff40dd8809018a08140e084b10942144411887b103c22372002c02d0f7600c407387dd01ca0012018c80502a201bc3cf8805018200b43dd8031011200a442188010206052a037c075013a2012033c00111ce021c156810f11b900e601c807880871ffc17e80428073200418a800100de019c3cf838f0662201c03987b1007202440fc859c80cf030c03384af09ba00a41c7817702b2201a033c0c3005a1eec015805f062a00a4000806700d2165419882ad118a) (ReplayFast.packedGroup 5 0x3c000803b0b1200340e48024801f000401d800d0052008412081bb000e211c1f080f5001e03cc00c80090262041c1e181a68013000400780f307c203d4006803b004209cc024809f0011003e1f080f5001a000401d8021077e0e9c004c19901660e3c443400184c6003430581c90b1200840cf803d0c0e003c0048001048208a400a801e80031624006860b039200f430380090006077400d800f0322067c0148021035209740f8813707ce054c12a81cd0032042c4bf820b00260a0c000802d0c82193c116801c805b014c30382c113121f943e587a5101a205c3de87df0a9e055c072806300c2062c103807b0a2e0d5c18082e88027004c317402b807a00ec47f402984a615ac423402787c2093c0d283c1036a09aa012c2c7001e138c46d4023816a00040df87a48043008422a87408043013c1f1825f01ea0c1c0cc401f8fe2204c05a88a10f360f84148401d86e60eea00dc01f0036007200fc0030c3e186c19b800d0c2e0cf419f8715015e18944ce8620803b0074313861b00120f9431080030c3e0dbc1f186230486187200ec40f0012000c30f81dd0c360dbc2ba85250e76187200dc47d0c35004e31686ed047e18aa004c00904be06ca004c00d00261814004860f003a002a004c01f0c76006c30c800b0352002200dc629001e08b400f863b05061e7400d8638802718a4007822d050e008c30c80210c1e1e740094021888e007c31d818f07ce0e9c20d8021049e099c465402380460a543074023888e07841208629003e18ec011836d11ea002a011c18f04ca1044007822d00ba18e40d781b90f0a257200fc0250c1e008c007825f0366007c30281cf0ad2152c29b80138026002a012c0250047008c00540258016004c00f8605001e097c0d981cf0ade14242b3855b07a2186414485db0c51007e006801e8047097c0d984290025007e005825f0366003c314822d080a0f8431c8429089a15a42a585370c1e00760d488ca80270f8431c400f800617e4243801d0bf6008c009840d003e009400785f48047008c012c3730be9008e2f08379003a17ec48785fd073e101c0118007003e00742fd82c104c1008e2f08487090a17e40c985fc801f0934007401f892200742fd8007001a17c414385e10bde17d438a85fd124a17da00ec01d001a17c414385e1015e17ba00ec0030bf2121c2fb83e50026001c0d185f48037168c09340198006129a00ac04b0405004e32f80070026000c3658379001a16dc36486c30bfe04c418380150146028405280190d46046c08681d90c0e1f043cc837b020e126c44c895504a2234c09140198006216c4658295020e06441e281970359)) (q (ReplayFast.packedGroup 3 0x144c7811503320e3c24d818d04922502000c00f002a21bc14b80090002001c12c8047000606440cf803b001a00a42c4802106f204c4082801708060f14054821110ea0f9c005826f131e02dc0128023016a0064009822d01f5006603287a905f61e3a00ac001000e000c0c8800d0392003c1bc8131020a0f1400c826f029d003e0008007008e00ec0108273053204241e0871907ce002c0db83d30e820662004c001000e096400680030042090410781f303d204c424b80f107162262003c00d0042211c123800f001a211c0e48001007600a42c481bb000e00940578008801f00344238001007600a401082410376) (ReplayFast.packedGroup 0 0x446580010056093c01380110016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15202 : (runProg 6 (evenMask 217) (s15202,get4 s15202 0) p15202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h95 h100 h106 h107 h108 h116 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u31 := (R u95 Z1553 95)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u112 := (R u108 (R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107) 108)
  have u124 := (R u108 (R (R (R (R Z2292 u76 76) u100 100) u106 106) u107 107) 108)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15202 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z7590 u28 28) u92 92),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u7 Z1132 7),(R Z2771 u125 125),(R Z4770 u76 76)⟩,⟨(R u71 (R u65 Z221 65) 71),(R (R Z1498 u94 94) u125 125),(R u57 Z3033 57),(R (R Z4997 u14 14) u100 100)⟩,⟨Z440,(R u7 Z1981 7),Z3614,(R (R Z5444 u100 100) u106 106)⟩,⟨(R u112 Z800 112),(R u127 (R u112 Z2430 112) 127),Z3873,(R (R Z6195 u28 28) u92 92)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z7751 u28 28) u92 92),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1183,(R u126 Z2813 126),(R Z4820 u76 76)⟩,⟨(R u71 Z320 71),(R (R (R Z1628 u28 28) u31 31) u64 64),Z3326,(R Z5098 u84 84)⟩,⟨Z548,(R u71 Z2019 71),Z3707,(R (R Z5522 u100 100) u106 106)⟩,⟨Z877,(R u57 Z2516 57),(R Z4056 u14 14),(R (R Z6819 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1230 u84 84),(R u127 Z2868 127),(R (R Z4862 u76 76) u106 106)⟩,⟨(R u7 Z338 7),(R u38 Z1724 38),Z3386,(R (R Z5153 u84 84) u106 106)⟩,⟨Z679,(R (R Z2131 u106 106) u107 107),Z3756,Z5628⟩,⟨Z982,(R u116 Z2590 116),(R Z4376 u100 100),(R (R Z7192 u28 28) u92 92)⟩⟩,⟨⟨Z157,(R (R (R u90 Z1339 90) u94 94) u122 122),(R u116 Z2923 116),(R Z4922 u14 14)⟩,⟨(R u71 Z370 71),Z1819,Z3505,(R Z5250 u100 100)⟩,⟨(R u71 Z733 71),Z2332,Z3823,(R Z5693 u100 100)⟩,⟨Z1076,(R u124 (R u116 Z2694 116) 124),(R (R (R Z4733 u14 14) u76 76) u84 84),(R (R Z7413 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7596 u28 28) u92 92),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u7 Z1145 7),(R u62 (R u38 Z2780 38) 62),(R Z4779 u76 76)⟩,⟨Z247,(R u95 Z1580 95),(R u62 (R u57 Z3131 57) 62),(R (R Z5017 u14 14) u106 106)⟩,⟨(R (R Z488 u76 76) u106 106),(R u7 Z1990 7),Z3619,(R Z5450 u100 100)⟩,⟨(R u1 Z817 1),(R u127 Z2441 127),Z3877,(R (R Z6411 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z36 1),Z1195,Z2826,(R (R Z4826 u76 76) u100 100)⟩,⟨(R u71 Z326 71),(R u1 Z1672 1),Z3351,(R (R Z5106 u84 84) u107 107)⟩,⟨(R Z620 u14 14),Z2030,Z3713,(R Z5527 u100 100)⟩,⟨(R u90 Z908 90),(R u121 Z2544 121),(R (R Z4076 u14 14) u100 100),(R (R Z6842 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1234 u84 84),Z2888,(R (R Z4872 u76 76) u107 107)⟩,⟨(R u7 Z342 7),(R (R (R Z1760 u100 100) u102 102) u106 106),Z3422,(R (R Z5162 u84 84) u107 107)⟩,⟨Z693,(R Z2162 u44 44),Z3776,(R (R Z5667 u100 100) u106 106)⟩,⟨Z1032,(R Z2611 u122 122),(R (R Z4476 u100 100) u106 106),Z7242⟩⟩,⟨⟨Z163,(R (R Z1364 u28 28) u31 31),(R u57 Z2943 57),(R (R Z4956 u14 14) u106 106)⟩,⟨(R u1 Z395 1),(R (R Z1839 u44 44) u52 52),Z3545,(R (R Z5268 u106 106) u107 107)⟩,⟨(R u71 Z742 71),(R Z2344 u125 125),Z3828,(R Z5699 u100 100)⟩,⟨Z1103,Z2719,(R (R (R Z4742 u14 14) u76 76) u107 107),Z7461⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7690 u28 28) u92 92),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1165 71),(R u62 Z2787 62),(R (R Z4803 u76 76) u106 106)⟩,⟨(R Z296 u102 102),(R u127 (R u95 Z1588 95) 127),(R u62 Z3193 62),(R (R Z5026 u14 14) u107 107)⟩,⟨Z514,(R u7 Z1996 7),Z3651,(R Z5468 u106 106)⟩,⟨(R u65 Z845 65),(R u112 (R u108 Z2487 108) 112),(R Z3939 u107 107),(R (R Z6738 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z40 1),Z1205,(R u127 Z2853 127),(R Z4835 u76 76)⟩,⟨(R u71 Z330 71),(R u65 Z1695 65),Z3357,(R (R (R Z5128 u84 84) u100 100) u106 106)⟩,⟨Z631,(R (R Z2079 u100 100) u102 102),Z3722,(R (R Z5589 u100 100) u107 107)⟩,⟨Z940,(R u121 Z2551 121),(R Z4108 u14 14),(R (R Z6961 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 (R u90 Z1268 90) 121),(R u116 Z2905 116),(R Z4894 u76 76)⟩,⟨(R u71 Z362 71),Z1773,Z3443,(R Z5210 u100 100)⟩,⟨(R Z703 u94 94),Z2295,Z3786,(R (R Z5674 u100 100) u107 107)⟩,⟨Z1056,(R Z2635 u52 52),(R Z4484 u100 100),(R (R Z7252 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1447,(R u57 Z2948 57),(R Z4963 u14 14)⟩,⟨(R u65 Z418 65),(R Z1919 u102 102),Z3574,Z5288⟩,⟨(R u95 (R u71 Z751 71) 95),(R u62 (R u38 Z2356 38) 62),Z3833,(R (R Z5757 u106 106) u107 107)⟩,⟨Z1114,Z2748,(R (R Z4755 u76 76) u84 84),(R (R Z7512 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7743 u28 28) u92 92),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u95 (R u71 Z1172 71) 95),(R u126 Z2800 126),(R (R Z4814 u76 76) u100 100)⟩,⟨(R u7 Z314 7),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z3257 95) 127),(R (R Z5063 u84 84) u106 106)⟩,⟨(R (R Z543 u76 76) u107 107),(R u71 Z2012 71),Z3675,Z5495⟩,⟨(R u65 Z853 65),(R (R u112 Z2504 112) u128 128),(R (R Z4002 u76 76) u100 100),(R (R Z6754 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z62 65),Z1223,(R u127 Z2860 127),(R (R Z4844 u76 76) u100 100)⟩,⟨Z334,(R u65 Z1703 65),Z3376,(R (R Z5133 u84 84) u100 100)⟩,⟨Z646,(R u57 Z2095 57),Z3739,(R Z5595 u100 100)⟩,⟨(R Z968 u84 84),(R Z2582 u52 52),Z4238,(R (R Z7072 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u90 Z1322 90),Z2914,(R (R (R Z4909 u14 14) u84 84) u100 100)⟩,⟨(R u71 Z366 71),(R (R Z1813 u100 100) u107 107),Z3470,(R Z5235 u100 100)⟩,⟨(R u7 Z714 7),Z2319,Z3801,(R Z5681 u100 100)⟩,⟨Z1072,(R u116 Z2645 116),(R Z4558 u106 106),Z7269⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u95 Z1484 95),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R Z4992 u14 14) u100 100) u106 106)⟩,⟨(R u65 Z427 65),(R u38 Z1928 38),Z3593,Z5427⟩,⟨(R Z783 u48 48),(R u126 (R u112 Z2390 112) 126),Z3854,(R Z5807 u107 107)⟩,⟨(R Z1124 u94 94),(R Z2766 u125 125),(R (R Z4760 u76 76) u84 84),Z7558⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z7591 u28 28) u92 92),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1135 7),Z2772,(R Z4771 u76 76)⟩,⟨(R u71 (R u65 Z231 65) 71),(R u62 Z1504 62),(R u57 Z3034 57),(R (R Z4998 u14 14) u100 100)⟩,⟨(R (R Z461 u14 14) u26 26),(R u7 Z1984 7),Z3615,(R (R Z5445 u100 100) u107 107)⟩,⟨(R u112 Z804 112),(R u112 Z2431 112),Z3874,Z6203⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7800,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1187,(R u126 Z2816 126),(R Z4821 u76 76)⟩,⟨(R u71 Z321 71),(R u95 Z1640 95),Z3328,(R Z5099 u84 84)⟩,⟨Z551,(R u71 Z2021 71),Z3708,(R (R Z5523 u100 100) u107 107)⟩,⟨(R u90 Z895 90),(R u57 Z2518 57),(R Z4064 u14 14),(R (R Z6829 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1231 u84 84),(R u127 Z2869 127),(R (R Z4863 u76 76) u106 106)⟩,⟨(R u7 Z339 7),Z1726,Z3388,(R (R Z5154 u84 84) u106 106)⟩,⟨Z680,(R Z2157 u44 44),Z3757,(R (R (R Z5663 u100 100) u106 106) u107 107)⟩,⟨(R (R Z996 u28 28) u52 52),(R u116 Z2598 116),(R Z4422 u100 100),(R (R Z7217 u28 28) u92 92)⟩⟩,⟨⟨Z160,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R Z2928 u128 128),(R (R Z4925 u14 14) u100 100)⟩,⟨Z387,Z1822,Z3509,(R Z5252 u100 100)⟩,⟨(R u71 Z736 71),Z2334,Z3825,(R Z5694 u100 100)⟩,⟨Z1077,(R u124 (R u116 Z2697 116) 124),(R (R Z4737 u14 14) u76 76),Z7418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7624,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1148 7),(R u62 Z2781 62),(R Z4780 u76 76)⟩,⟨(R Z268 u14 14),(R u127 (R u95 Z1583 95) 127),(R u62 Z3181 62),(R (R Z5018 u14 14) u106 106)⟩,⟨Z493,(R u7 Z1992 7),Z3620,(R Z5451 u100 100)⟩,⟨(R u1 Z823 1),(R u112 (R u108 Z2481 108) 112),Z3878,Z6503⟩⟩,⟨⟨(R u1 Z37 1),Z1197,Z2832,(R (R Z4828 u76 76) u106 106)⟩,⟨(R u71 Z327 71),(R u65 Z1689 65),Z3352,(R (R Z5115 u84 84) u100 100)⟩,⟨(R Z621 u14 14),(R u38 Z2042 38),Z3716,(R Z5528 u100 100)⟩,⟨(R u90 Z910 90),(R u121 Z2547 121),(R (R Z4084 u14 14) u106 106),(R (R Z6843 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R (R Z2899 u52 52) u64 64),(R Z4879 u76 76)⟩,⟨(R u7 Z343 7),(R (R Z1761 u100 100) u102 102),Z3424,(R Z5169 u84 84)⟩,⟨(R Z699 u94 94),Z2207,Z3778,(R (R Z5668 u100 100) u106 106)⟩,⟨Z1046,Z2613,(R (R Z4478 u100 100) u107 107),(R (R Z7249 u28 28) u92 92)⟩⟩,⟨⟨Z164,(R u95 Z1378 95),(R u57 Z2944 57),(R (R Z4957 u14 14) u107 107)⟩,⟨(R u1 Z396 1),(R (R Z1844 u44 44) u52 52),Z3547,(R Z5269 u106 106)⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z2345 u125 125),Z3829,(R Z5702 u100 100)⟩,⟨Z1105,Z2740,(R (R Z4746 u14 14) u76 76),Z7463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7692 u28 28) u92 92),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1167 71),(R u62 (R u38 Z2789 38) 62),(R Z4808 u76 76)⟩,⟨(R Z297 u102 102),(R u127 (R u95 Z1589 95) 127),(R (R u62 Z3194 62) u64 64),(R Z5043 u14 14)⟩,⟨Z515,(R u7 Z1997 7),Z3653,(R Z5469 u106 106)⟩,⟨(R u65 Z847 65),(R u112 (R u108 Z2491 108) 112),(R (R Z3974 u14 14) u76 76),Z6740⟩⟩,⟨⟨(R u1 Z41 1),Z1212,Z2855,(R (R (R Z4839 u76 76) u100 100) u106 106)⟩,⟨(R u71 Z331 71),(R u65 Z1698 65),Z3359,(R (R (R Z5129 u84 84) u100 100) u107 107)⟩,⟨Z632,Z2083,Z3733,(R Z5590 u100 100)⟩,⟨(R Z964 u84 84),Z2556,(R (R Z4142 u84 84) u100 100),(R (R Z6993 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 (R u90 Z1270 90) 121),Z2907,(R (R Z4904 u14 14) u84 84)⟩,⟨(R u71 Z363 71),Z1787,Z3445,(R Z5212 u106 106)⟩,⟨(R Z704 u94 94),Z2310,Z3787,(R (R Z5675 u100 100) u107 107)⟩,⟨Z1058,(R u116 Z2640 116),(R Z4492 u100 100),Z7265⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1453,(R u121 Z2961 121),(R (R Z4967 u14 14) u100 100)⟩,⟨(R u65 Z421 65),(R Z1920 u102 102),Z3575,Z5299⟩,⟨Z758,(R u62 (R u38 Z2365 38) 62),Z3837,(R Z5764 u106 106)⟩,⟨Z1115,Z2757,(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z7523 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7745 u28 28) u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u71 Z1174 71),(R u126 Z2803 126),(R (R Z4816 u76 76) u106 106)⟩,⟨(R u7 Z317 7),(R u127 (R u95 Z1597 95) 127),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z5064 u84 84) u107 107)⟩,⟨(R (R Z544 u76 76) u107 107),(R u71 Z2013 71),Z3689,Z5499⟩,⟨(R u65 Z854 65),Z2507,(R (R Z4012 u76 76) u106 106),(R (R Z6783 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z63 65),Z1224,(R u127 Z2862 127),(R (R Z4845 u76 76) u100 100)⟩,⟨(R u7 Z335 7),(R u65 Z1704 65),Z3382,(R (R Z5134 u84 84) u100 100)⟩,⟨Z647,(R u57 Z2099 57),Z3750,(R (R Z5608 u106 106) u107 107)⟩,⟨Z971,Z2585,(R Z4322 u100 100),(R (R Z7097 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R u116 Z2916 116),(R (R (R Z4912 u14 14) u84 84) u107 107)⟩,⟨(R u71 Z367 71),(R (R Z1815 u100 100) u107 107),Z3471,Z5239⟩,⟨(R u7 Z716 7),Z2320,Z3803,(R Z5682 u100 100)⟩,⟨Z1073,(R u116 Z2646 116),(R Z4574 u106 106),Z7284⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u95 Z1485 95),(R u62 (R u57 Z2970 57) 62),(R (R (R Z4993 u14 14) u100 100) u107 107)⟩,⟨(R u65 Z428 65),(R u38 Z1931 38),Z3594,(R Z5431 u100 100)⟩,⟨(R u112 Z788 112),Z2401,Z3861,Z5853⟩,⟨(R Z1127 u94 94),(R Z2767 u125 125),(R (R Z4762 u76 76) u84 84),(R (R Z7568 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7592 u28 28) u92 92),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u7 Z1139 7),(R u62 Z2774 62),(R (R Z4772 u76 76) u100 100)⟩,⟨(R u71 (R u65 Z232 65) 71),(R u62 Z1509 62),(R u62 (R u57 Z3129 57) 62),(R (R Z4999 u14 14) u100 100)⟩,⟨(R u90 Z472 90),(R u7 Z1986 7),Z3616,(R Z5446 u100 100)⟩,⟨(R Z805 u76 76),(R u127 (R u112 Z2435 112) 127),Z3875,Z6405⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7809,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1191,(R Z2821 u102 102),(R Z4822 u76 76)⟩,⟨(R u71 Z322 71),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3335,(R (R Z5103 u84 84) u100 100)⟩,⟨Z557,(R u71 Z2022 71),Z3710,(R Z5524 u100 100)⟩,⟨(R u90 Z899 90),(R u121 Z2535 121),(R Z4068 u14 14),(R (R Z6840 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z68 65),Z1232,Z2874,(R (R Z4864 u76 76) u106 106)⟩,⟨(R u7 Z340 7),(R u38 Z1729 38),Z3390,(R (R Z5160 u84 84) u107 107)⟩,⟨Z683,(R Z2159 u44 44),Z3763,(R (R Z5664 u100 100) u106 106)⟩,⟨Z1023,(R u116 Z2599 116),(R Z4430 u106 106),(R (R Z7228 u28 28) u92 92)⟩⟩,⟨⟨Z161,Z1341,(R u57 Z2938 57),(R Z4952 u14 14)⟩,⟨(R u1 Z389 1),Z1825,Z3519,(R Z5254 u100 100)⟩,⟨(R u95 (R u71 Z739 71) 95),Z2336,Z3826,(R Z5695 u100 100)⟩,⟨Z1079,(R u124 (R u116 Z2703 116) 124),(R (R Z4738 u14 14) u76 76),(R (R Z7445 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7644 u28 28) u92 92),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u71 Z1158 71),(R u62 Z2783 62),(R Z4781 u76 76)⟩,⟨Z287,(R u95 Z1585 95),(R u62 Z3183 62),(R (R Z5023 u14 14) u107 107)⟩,⟨Z503,(R u7 Z1993 7),Z3642,(R Z5465 u106 106)⟩,⟨(R u65 Z840 65),(R u112 Z2482 112),Z3881,(R (R Z6539 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z38 1),Z1200,(R Z2851 u63 63),(R (R Z4829 u76 76) u107 107)⟩,⟨(R u71 Z328 71),(R u65 Z1692 65),Z3353,(R Z5119 u84 84)⟩,⟨Z628,(R Z2055 u48 48),Z3718,(R Z5529 u100 100)⟩,⟨(R Z913 u84 84),(R u121 Z2548 121),(R (R Z4088 u14 14) u107 107),(R (R Z6845 u28 28) u92 92)⟩⟩,⟨⟨Z88,(R u57 Z1248 57),(R (R Z2900 u52 52) u64 64),(R Z4890 u76 76)⟩,⟨(R u7 Z344 7),(R (R Z1762 u100 100) u106 106),Z3425,(R Z5184 u84 84)⟩,⟨(R Z701 u94 94),(R Z2210 u44 44),Z3780,(R (R Z5669 u100 100) u106 106)⟩,⟨Z1053,Z2625,(R Z4481 u100 100),(R (R Z7250 u28 28) u92 92)⟩⟩,⟨⟨Z166,(R u95 Z1379 95),(R u57 Z2945 57),(R Z4960 u14 14)⟩,⟨(R u1 Z398 1),Z1871,Z3550,(R Z5277 u107 107)⟩,⟨(R u95 (R u71 Z748 71) 95),Z2348,Z3830,(R (R Z5753 u106 106) u107 107)⟩,⟨Z1108,Z2741,(R (R Z4748 u14 14) u76 76),Z7465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7741 u28 28) u92 92),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 (R u71 Z1169 71) 95),(R u62 Z2790 62),(R Z4809 u76 76)⟩,⟨(R u7 Z304 7),(R u127 (R u95 Z1592 95) 127),(R u126 Z3207 126),(R Z5051 u14 14)⟩,⟨(R Z540 u76 76),(R u71 Z2007 71),Z3656,(R Z5477 u107 107)⟩,⟨(R u65 Z849 65),(R u112 (R u108 Z2493 108) 112),(R (R Z3976 u14 14) u76 76),Z6741⟩⟩,⟨⟨(R u1 Z42 1),Z1217,(R u127 Z2856 127),(R (R Z4841 u76 76) u100 100)⟩,⟨(R u71 Z332 71),(R u65 Z1700 65),Z3373,(R (R Z5130 u84 84) u100 100)⟩,⟨Z635,(R u57 Z2086 57),Z3737,(R Z5592 u100 100)⟩,⟨(R Z966 u84 84),Z2560,(R (R Z4144 u84 84) u100 100),(R (R Z6995 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 (R u90 Z1271 90) 121),(R u116 Z2910 116),(R (R Z4906 u14 14) u84 84)⟩,⟨(R u71 Z364 71),Z1788,Z3446,Z5218⟩,⟨(R u7 Z707 7),Z2316,Z3789,(R (R Z5676 u100 100) u107 107)⟩,⟨Z1067,(R u116 Z2642 116),(R Z4500 u100 100),Z7266⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z1469 u31 31),(R u121 Z2962 121),(R Z4976 u14 14)⟩,⟨(R u65 Z422 65),(R Z1921 u102 102),Z3579,(R Z5419 u100 100)⟩,⟨(R Z779 u14 14),(R u126 (R u112 Z2377 112) 126),Z3839,(R Z5792 u107 107)⟩,⟨Z1118,Z2758,(R (R (R Z4758 u76 76) u84 84) u106 106),(R (R Z7524 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7747 u28 28) u92 92),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 (R u71 Z1175 71) 95),(R u126 Z2807 126),(R (R Z4817 u76 76) u107 107)⟩,⟨(R u71 Z318 71),(R u95 Z1600 95),Z3317,(R (R Z5090 u84 84) u100 100)⟩,⟨(R Z545 u107 107),(R u71 Z2016 71),Z3691,Z5503⟩,⟨(R u65 Z856 65),(R u57 Z2509 57),(R (R Z4014 u76 76) u107 107),(R (R Z6796 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z64 65),Z1228,(R u127 Z2865 127),(R (R Z4846 u76 76) u100 100)⟩,⟨(R u7 Z336 7),Z1712,Z3384,(R (R Z5135 u84 84) u100 100)⟩,⟨Z649,(R u121 Z2126 121),Z3753,(R Z5609 u106 106)⟩,⟨Z973,(R Z2586 u52 52),Z4354,(R (R Z7129 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R u116 Z2917 116),(R (R Z4917 u14 14) u84 84)⟩,⟨(R u71 Z368 71),(R (R Z1816 u100 100) u107 107),Z3472,(R (R Z5248 u100 100) u106 106)⟩,⟨(R u7 Z720 7),Z2325,Z3805,(R Z5683 u100 100)⟩,⟨Z1074,(R u116 Z2649 116),(R Z4590 u107 107),(R (R Z7322 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u95 Z1487 95),(R u62 (R u57 Z2971 57) 62),(R (R Z4994 u14 14) u100 100)⟩,⟨(R u65 Z430 65),(R u38 Z1937 38),Z3595,(R Z5433 u106 106)⟩,⟨Z798,(R Z2423 u48 48),Z3866,Z5857⟩,⟨(R Z1128 u94 94),(R Z2769 u125 125),(R (R Z4764 u76 76) u84 84),(R (R Z7578 u28 28) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7594 u28 28) u92 92),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1141 7),(R u62 Z2777 62),(R (R Z4774 u76 76) u106 106)⟩,⟨(R u71 (R u65 Z233 65) 71),(R u62 Z1515 62),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5012 u14 14) u106 106) u107 107)⟩,⟨(R u90 Z483 90),(R u7 Z1987 7),Z3617,(R Z5448 u100 100)⟩,⟨Z811,(R u127 (R u112 Z2437 112) 127),Z3876,(R (R Z6409 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z34 65),Z1193,Z2825,(R Z4823 u76 76)⟩,⟨(R u71 Z324 71),(R u1 Z1663 1),Z3339,(R (R Z5105 u84 84) u106 106)⟩,⟨Z599,(R u71 Z2023 71),Z3712,(R Z5526 u100 100)⟩,⟨(R u90 Z907 90),(R u121 Z2538 121),(R (R Z4074 u14 14) u100 100),(R (R Z6841 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1233 u84 84),Z2878,(R (R Z4865 u76 76) u106 106)⟩,⟨(R u7 Z341 7),(R (R (R Z1759 u100 100) u102 102) u106 106),Z3413,(R (R Z5161 u84 84) u107 107)⟩,⟨Z689,Z2161,Z3775,(R (R Z5666 u100 100) u106 106)⟩,⟨Z1025,(R u116 Z2602 116),Z4438,(R (R Z7238 u28 28) u92 92)⟩⟩,⟨⟨Z162,(R (R Z1363 u28 28) u31 31),(R u57 Z2941 57),(R (R Z4954 u14 14) u100 100)⟩,⟨(R u1 Z392 1),Z1831,Z3524,(R Z5255 u100 100)⟩,⟨(R u71 Z740 71),(R Z2342 u125 125),Z3827,(R Z5698 u100 100)⟩,⟨Z1088,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R (R Z4739 u14 14) u76 76) u100 100),(R (R Z7446 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7689 u28 28) u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u95 (R u71 Z1163 71) 95),(R u62 (R u38 Z2786 38) 62),(R (R Z4801 u76 76) u100 100)⟩,⟨(R Z295 u102 102),(R u127 (R u95 Z1586 95) 127),(R u62 Z3192 62),(R (R Z5024 u14 14) u107 107)⟩,⟨Z512,(R u7 Z1995 7),Z3645,(R Z5467 u106 106)⟩,⟨(R u65 Z843 65),(R u112 (R u108 Z2485 108) 112),(R Z3903 u84 84),(R (R Z6721 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z39 1),Z1203,Z2852,(R Z4832 u76 76)⟩,⟨(R u71 Z329 71),(R u65 Z1694 65),Z3355,(R Z5123 u84 84)⟩,⟨Z629,(R u112 Z2076 112),Z3719,(R (R Z5588 u100 100) u106 106)⟩,⟨Z926,(R u121 Z2550 121),(R Z4100 u14 14),(R (R Z6891 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 (R u90 Z1265 90) 121),(R (R Z2904 u52 52) u64 64),(R Z4891 u76 76)⟩,⟨(R u71 Z361 71),(R (R (R Z1764 u100 100) u102 102) u106 106),Z3441,(R Z5187 u84 84)⟩,⟨(R Z702 u94 94),(R Z2212 u44 44),Z3782,(R (R Z5672 u100 100) u107 107)⟩,⟨Z1054,(R Z2634 u52 52),(R Z4483 u100 100),(R (R Z7251 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z1391 u92 92) u123 123),(R u57 Z2947 57),(R Z4962 u14 14)⟩,⟨(R u65 Z415 65),(R u38 Z1879 38),Z3572,(R Z5281 u107 107)⟩,⟨(R u71 Z749 71),(R u62 Z2354 62),Z3832,(R (R Z5755 u106 106) u107 107)⟩,⟨Z1112,Z2744,(R (R Z4751 u76 76) u84 84),(R (R Z7491 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7742 u28 28) u92 92),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1171 71),(R u62 (R u38 Z2792 38) 62),(R Z4813 u76 76)⟩,⟨(R u7 Z305 7),(R u127 (R u95 Z1594 95) 127),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z5061 u84 84) u100 100)⟩,⟨(R (R Z541 u76 76) u107 107),(R u71 Z2010 71),Z3658,Z5484⟩,⟨(R u65 Z851 65),(R u112 (R u108 Z2498 108) 112),(R (R Z3978 u76 76) u84 84),Z6743⟩⟩,⟨⟨(R u1 Z44 1),Z1222,(R u127 Z2859 127),(R (R Z4843 u76 76) u100 100)⟩,⟨(R u71 Z333 71),(R u65 Z1701 65),Z3375,(R (R Z5132 u84 84) u100 100)⟩,⟨Z644,(R u57 Z2089 57),Z3738,(R Z5594 u100 100)⟩,⟨(R Z967 u84 84),(R Z2581 u52 52),(R Z4180 u84 84),(R (R Z7043 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1277 121),(R u116 Z2911 116),(R (R Z4907 u14 14) u84 84)⟩,⟨(R u71 Z365 71),Z1790,Z3469,(R Z5223 u100 100)⟩,⟨(R u7 Z710 7),Z2318,Z3792,(R (R Z5677 u100 100) u107 107)⟩,⟨Z1070,(R u116 Z2643 116),(R Z4502 u100 100),Z7267⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z1470 u31 31),(R u121 Z2963 121),(R (R Z4979 u14 14) u100 100)⟩,⟨(R u65 Z424 65),(R u38 Z1925 38),Z3589,(R Z5421 u106 106)⟩,⟨(R (R Z780 u14 14) u48 48),(R u126 Z2384 126),Z3840,(R Z5803 u107 107)⟩,⟨Z1121,Z2761,(R (R (R Z4759 u76 76) u84 84) u107 107),(R (R Z7526 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7749 u28 28) u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1182,(R u126 Z2809 126),(R Z4818 u76 76)⟩,⟨(R u71 Z319 71),Z1606,Z3319,(R (R Z5092 u84 84) u106 106)⟩,⟨Z547,(R u71 Z2018 71),Z3696,(R Z5509 u100 100)⟩,⟨Z864,(R u57 Z2512 57),(R Z4028 u76 76),(R (R Z6808 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1229 u84 84),(R u127 Z2866 127),(R (R Z4860 u76 76) u106 106)⟩,⟨(R u7 Z337 7),(R u38 Z1723 38),Z3385,(R (R Z5151 u84 84) u106 106)⟩,⟨Z651,(R u121 Z2128 121),Z3754,(R Z5617 u107 107)⟩,⟨Z976,(R u116 Z2589 116),Z4356,Z7145⟩⟩,⟨⟨Z141,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2920,(R (R Z4918 u14 14) u84 84)⟩,⟨(R u71 Z369 71),(R Z1817 u107 107),Z3475,(R (R Z5249 u100 100) u107 107)⟩,⟨(R u7 Z723 7),Z2330,Z3806,(R Z5684 u100 100)⟩,⟨Z1075,(R Z2665 u123 123),Z4634,(R (R Z7354 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1490,(R u57 Z3032 57),(R (R Z4996 u14 14) u100 100)⟩,⟨(R u65 Z431 65),(R u38 Z1945 38),Z3613,Z5439⟩,⟨(R u112 Z799 112),(R (R Z2425 u48 48) u63 63),Z3868,Z6175⟩,⟨Z1129,(R Z2770 u125 125),(R (R Z4765 u76 76) u84 84),(R (R Z7589 u28 28) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15202 ok15202)
