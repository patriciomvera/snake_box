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
private def s28466 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682626059) (lf 90117) (lf 90117)) (node (lf 56628003266595) (lf 864791194482769974) (lf 56628003266595) (lf 56628003266595)) (node (lf 119860928987282) (lf 1026922976333447226) (lf 119860928987282) (lf 119860928987282)) (node (lf 3195139) (lf 7453178241490100633620) (lf 3195139) (lf 3195139))) (node (node (lf 6346382602072256233604) (lf 1053944576715079738) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 1008906378532012072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1843297) (lf 136347495612500) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 909809593470238742) (lf 3522861) (lf 3522861))) (node (node (lf 10182981044251920580612) (lf 1035953265466703883) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12349374612) (lf 8412535047308448284716) (lf 12349374612) (lf 12349374612)) (node (lf 61030076604459) (lf 909804098797781004) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490145) (lf 8781559996377811468324) (lf 3490145) (lf 3490145))) (node (node (lf 2080595991) (lf 1080966172666970136) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 8486340043499488362550) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175194349) (lf 909820588183601160) (lf 16175194349) (lf 16175194349)) (lf 94567060045848))) (node (node (node (lf 1204359) (lf 981879285827190828) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508196) (lf 1116994972639232058) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 2040033) (lf 8634103149472806371386) (lf 2040033) (lf 2040033)) (node (lf 3178765) (lf 101165002522644) (lf 3178765) (lf 3178765))) (node (node (lf 1302673) (lf 1080969472745799744) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 105558888153128) (lf 16040452263) (lf 16040452263)) (node (lf 6913024035) (lf 1053968763756265556) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 909811792493494298) (lf 3522875) (lf 3522875))) (node (node (lf 100065692762246) (lf 1117024658043895920) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 864785692227010604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1071985919098699946) (lf 909820591069544490) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3441003) (lf 909818389160575014) (lf 3441003) (lf 3441003))) (node (node (lf 35736342700049) (lf 131948912214040) (lf 35736342700049) (lf 35736342700049)) (node (lf 1053955576127045770) (lf 1026920777310175286) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023651) (lf 5903624713299868942348) (lf 2023651) (lf 2023651)) (lf 125353654517784))) (node (node (node (lf 2483200005) (lf 837769595577647158) (lf 2483200005) (lf 2483200005)) (node (lf 129205167022243) (lf 125354795368534) (lf 129205167022243) (lf 129205167022243)) (node (lf 122610245001371) (lf 1116998268757901376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 6125057705276382412822) (lf 3293463) (lf 3293463))) (node (node (lf 3288473613) (lf 131950724382804) (lf 3288473613) (lf 3288473613)) (node (lf 91882494649641645491159056) (lf 119852807929896) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 13134604257418382180388) (lf 1053968763756265558) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391821) (lf 101165807730720) (lf 3391821) (lf 3391821))) (node (node (lf 10404369013426501148682) (lf 102258474024984) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 102816283967642) (lf 981879282807259180) (lf 102816283967642) (lf 102816283967642)) (node (lf 16175177901) (lf 747678904554258440) (lf 16175177901) (lf 16175177901)) (node (lf 3473779) (lf 909820588586516522) (lf 3473779) (lf 3473779))) (node (node (lf 1335331) (lf 1080989262411497496) (lf 1335331) (lf 1335331)) (node (lf 12249124504285802430476) (lf 8412724203990356328502) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7986667575) (lf 828744804203675660) (lf 7986667575) (lf 7986667575)) (lf 105563586355264))) (node (node (node (lf 9739988966106397196292) (lf 1053942377691824182) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238059478307651620) (lf 1080992563899269226) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15101304989) (lf 8855446067257749012544) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 7453250300183650320406) (lf 3211559) (lf 3211559))) (node (node (lf 1812127763) (lf 136348770959446) (lf 1812127763) (lf 1812127763)) (node (lf 1499315) (lf 1080987063388209192) (lf 1499315) (lf 1499315)) (node (lf 16577781927) (lf 8634103170363527299168) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 828755800930730020) (lf 3424599) (lf 3424599))) (node (node (lf 86322065875085) (lf 1035922479140667416) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223011872) (lf 9150593961442522431532) (lf 175926223011872) (lf 175926223011872)) (node (lf 16175194343) (lf 792721498568917000) (lf 16175194343) (lf 16175194343)) (node (lf 3441021) (lf 111063023091786) (lf 3441021) (lf 3441021))) (node (node (lf 1351717) (lf 128653330300968) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 8043645209526441345082) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007725) (lf 7453250294686092181516) (lf 1007725) (lf 1007725)) (lf 100064618266664)))) (node (node (node (node (lf 155659) (lf 131950724382760) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1026920781068402742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12544308438262509879364) (lf 1116994970223034426) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3326211) (lf 6125057704176870785044) (lf 3326211) (lf 3326211))) (node (node (lf 774704907278172292) (lf 1116994971498381370) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449485359) (lf 1080963973643681832) (lf 7449485359) (lf 7449485359)) (node (lf 1585320401457348640) (lf 1053962166686400596) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309873) (lf 1071939182068891670) (lf 3309873) (lf 3309873))) (node (node (lf 85771907383428) (lf 1080989264223535204) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396180759362289686) (lf 9150404810258172526636) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 109412288167125515646877738) (lf 82471627128854) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391845) (lf 765703201487142950) (lf 3391845) (lf 3391845))) (node (node (lf 10805829783) (lf 981890277923356696) (lf 10805829783) (lf 10805829783)) (node (lf 56630687948871) (lf 864791189650931766) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507124990128) (lf 1071953475719790600) (lf 132507124990128) (lf 132507124990128)) (lf 102263909990424))) (node (node (node (lf 1335435) (lf 1026915282100977708) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 1053947876390813760) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133398278171) (lf 8855473085556978401338) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162383) (lf 8781559987581718446100) (lf 3162383) (lf 3162383))) (node (node (lf 1433739) (lf 9328836692) (lf 1433739) (lf 1433739)) (node (lf 62125695688745) (lf 1035933474257109032) (lf 62125695688745) (lf 62125695688745)) (node (lf 15772459235) (lf 1117024657037197396) (lf 15772459235) (lf 15772459235)) (node (lf 3440961) (lf 6493992592248802672672) (lf 3440961) (lf 3440961))) (node (node (lf 13745439023113) (lf 100066027552792) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 8486367059599694495788) (lf 16711688377) (lf 16711688377)) (node (lf 893035) (lf 909823889604427824) (lf 893035) (lf 893035)) (node (lf 3285391) (lf 8191264187117543702566) (lf 3285391) (lf 3285391))) (node (node (lf 10625756967207516225552) (lf 136347495612440) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436432453) (lf 1116992771199762486) (lf 5436432453) (lf 5436432453)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763)) (lf 128651921014808))) (node (node (node (lf 11074117765) (lf 100064618528822) (lf 11074117765) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 1008926173768187994) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 999920078253801626) (lf 1035933474257289280) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522841) (lf 738672806824542230) (lf 3522841) (lf 3522841))) (node (node (lf 5435957257) (lf 119856096297046) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 128649974693928) (lf 132504104607917) (lf 132504104607917)) (node (lf 15906676901) (lf 1117021358502264918) (lf 15906676901) (lf 15906676901)) (node (lf 3178833) (lf 999900283084193824) (lf 3178833) (lf 3178833))) (node (node (lf 102814874558611) (lf 119852807553048) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581243) (lf 1080958476085805100) (lf 1581243) (lf 1581243)) (node (lf 62129856929895) (lf 747680004065902600) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375481) (lf 101166881488944) (lf 3375481) (lf 3375481))) (node (node (lf 3422871587) (lf 1117019159478976536) (lf 3422871587) (lf 3422871587)) (node (lf 6376005711) (lf 8486529194683838267446) (lf 6376005711) (lf 6376005711)) (node (lf 2023655) (lf 675616915288408076) (lf 2023655) (lf 2023655)) (lf 10470121558))) (node (node (node (lf 1138699) (lf 1116992772475125814) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 837764092583575592) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332690034719) (lf 8855464081656258527296) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326247) (lf 7453277321781414592534) (lf 3326247) (lf 3326247))) (node (node (lf 10403094675) (lf 1080983766665396314) (lf 10403094675) (lf 10403094675)) (node (lf 12282388643) (lf 1117018059967332392) (lf 12282388643) (lf 12282388643)) (node (lf 16175128805) (lf 9150666047623862812768) (lf 16175128805) (lf 16175128805)) (node (lf 3473755) (lf 828759099465662500) (lf 3473755) (lf 3473755))) (node (node (lf 121506840682645) (lf 100061195714584) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526433) (lf 8634112148975479734316) (lf 12953526433) (lf 12953526433)) (node (lf 16040943823) (lf 792723697592205320) (lf 16040943823) (lf 16040943823)) (lf 3383707)) (node (node (lf 10773096719422698307588) (lf 837764099160358956) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12396716473473078771728) (lf 8633941019886220738618) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 892989) (lf 909828289194442764) (lf 892989) (lf 892989)) (lf 105562176487464)))) (node (node (node (node (lf 548883) (lf 819749693805658123) (lf 548883) (lf 548883)) (node (lf 1035923583015338118) (lf 1116992773615976502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308438262509764628) (lf 8855419042361449857082) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 385035) (lf 981890280943468608) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 981886979388424232) (lf 11879702699) (lf 11879702699)) (node (lf 15101304993) (lf 1035951066443415636) (lf 15101304993) (lf 15101304993)) (node (lf 3424567) (lf 828753601236353050) (lf 3424567) (lf 3424567))) (node (node (lf 47830836387863) (lf 1080990363466727526) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639155) (lf 8043618180232095678508) (lf 12416639155) (lf 12416639155)) (node (lf 131407411962059) (lf 909811795379175450) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539301) (lf 8781442903887011250214) (lf 3539301) (lf 3539301))) (node (node (lf 1302683) (lf 1080969471201902616) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768159698950) (lf 8412580088802280210486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 12348686344) (lf 974931) (lf 974931)) (lf 9060401176))) (node (node (node (lf 1597603) (lf 1053936877918584839) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 119857237147732) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 104576584825608357357961242) (lf 9150666026733141884986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293455) (lf 693636811356061718) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 123154631229524) (lf 1695879) (lf 1695879)) (node (lf 62125695672361) (lf 5772050472) (lf 62125695672361) (lf 62125695672361)) (node (lf 15504007363) (lf 1080983764853276758) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 828753601639006240) (lf 3547567) (lf 3547567))) (node (node (lf 1261021641035644936) (lf 119857237147672) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 32439015923739) (lf 94563772039212) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584194605) (lf 111058526797898) (lf 7584194605) (lf 7584194605)) (node (lf 3441009) (lf 792726997469364266) (lf 3441009) (lf 3441009))) (node (node (lf 106113677893777) (lf 1080983764853276696) (lf 106113677893777) (lf 106113677893777)) (node (lf 6241738765) (lf 1035927976699150390) (lf 6241738765) (lf 6241738765)) (node (lf 958565) (lf 7453151215494289850380) (lf 958565) (lf 958565)) (lf 136348770959384))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 188423) (lf 188423)) (node (lf 33538393350187) (lf 1117015863360159840) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510321755) (lf 8265123235300205346880) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 6494001593950499291158) (lf 3277083) (lf 3277083))) (node (node (lf 10805715085) (lf 125353654517846) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 1026940568519524392) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 61029808136231) (lf 8855446081551400173658) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 8191264183819008819232) (lf 3375445) (lf 3375445))) (node (node (lf 6862900449933387776138) (lf 128649974317080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1532087) (lf 8486484153190006341676) (lf 1532087) (lf 1532087)) (node (lf 62129856897071) (lf 82467935666184) (lf 62129856897071) (lf 62129856897071)) (node (lf 3473785) (lf 909823886718713904) (lf 3473785) (lf 3473785))) (node (node (lf 12013838499) (lf 94568469332008) (lf 12013838499) (lf 12013838499)) (node (lf 6375989319) (lf 8634112154473037873206) (lf 6375989319) (lf 6375989319)) (node (lf 206716307161204) (lf 7453205258689818394636) (lf 206716307161204) (lf 206716307161204)) (lf 125354795688036))) (node (node (node (lf 614411) (lf 102263910219834) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1008900880973791272) (lf 97318390243469) (lf 97318390243469)) (node (lf 12913153249393756454942) (lf 9150639008433912496192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 909828289865531414) (lf 3195179) (lf 3195179))) (node (node (lf 12013723795) (lf 1035951068658057312) (lf 12013723795) (lf 12013723795)) (node (lf 12416606373) (lf 1080992560946429992) (lf 12416606373) (lf 12416606373)) (node (lf 1974503) (lf 9150666049822886068324) (lf 1974503) (lf 1974503)) (node (lf 3244383) (lf 792723699739787300) (lf 3244383) (lf 3244383))) (node (node (lf 990879889489084564) (lf 1053942375476805656) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1597507) (lf 9150638997438796218412) (lf 1597507) (lf 1597507)) (node (lf 1974385) (lf 101166210138120) (lf 1974385) (lf 1974385)) (lf 9060401163)) (node (node (lf 15369347237) (lf 981879287236476972) (lf 15369347237) (lf 15369347237)) (node (lf 5704933443) (lf 1008908577555513402) (lf 5704933443) (lf 5704933443)) (node (lf 1933532) (lf 8191264172823892541452) (lf 1933532) (lf 1933532)) (lf 9060401192)))) (node (node (node (node (lf 1138821) (lf 94567060373548) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 1026922980091658298) (lf 26940786663461) (lf 26940786663461)) (node (lf 65426780905495) (lf 8634085135074296856634) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 7453250299084138692628) (lf 3227913) (lf 3227913))) (node (node (lf 647215) (lf 1035933476472012864) (lf 647215) (lf 647215)) (node (lf 11745452199) (lf 1053944574500093992) (lf 11745452199) (lf 11745452199)) (node (lf 7181475939) (lf 1035953265466703956) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 828755800259641370) (lf 3391803) (lf 3391803))) (node (node (lf 84023517438318590189256710) (lf 1117019159478976523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 8633913990591875072044) (lf 101717107859607) (lf 101717107859607)) (node (lf 1071986469458690250) (lf 792724801734443046) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3457383) (lf 101166210482214) (lf 3457383) (lf 3457383))) (node (node (lf 1826975) (lf 123151745450008) (lf 1826975) (lf 1826975)) (node (lf 99740291233317385788735498) (lf 9150449851752004452406) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 999910174259494920) (lf 1007667) (lf 1007667)) (lf 123154631229464))) (node (node (node (lf 2483101701) (lf 1080958477629521964) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 128653330301012) (lf 129204361732267) (lf 129204361732267)) (node (lf 122610379350219) (lf 1026926274868314176) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162391) (lf 720658408315027478) (lf 3162391) (lf 3162391))) (node (node (lf 7600842271574581133446) (lf 128651921014868) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695639569) (lf 126450682986536) (lf 62125695639569) (lf 62125695639569)) (node (lf 1876069) (lf 1053965465221333078) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 8781397864592202580000) (lf 3260743) (lf 3260743))) (node (node (lf 50031738740763) (lf 131951865233432) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178115550791936065562) (lf 1035922479140995116) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16175177963) (lf 765688905285599240) (lf 16175177963) (lf 16175177963)) (node (lf 3539313) (lf 909828291207708714) (lf 3539313) (lf 3539313))) (node (node (lf 864779649745649808) (lf 1080987063388209176) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6241787917) (lf 8412697182392592056374) (lf 6241787917) (lf 6241787917)) (node (lf 8121147479) (lf 6051207673089068548108) (lf 8121147479) (lf 8121147479)) (lf 94568470110252))) (node (node (node (lf 1368199) (lf 1035927978913873974) (lf 1368199) (lf 1368199)) (node (lf 33538124898317) (lf 1117018062383415396) (lf 33538124898317) (lf 33538124898317)) (node (lf 794717) (lf 9150566950839874437184) (lf 794717) (lf 794717)) (node (lf 3293473) (lf 747680006884605974) (lf 3293473) (lf 3293473))) (node (node (lf 1204243) (lf 128652189450326) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1117012562409111592) (lf 1466419) (lf 1466419)) (node (lf 16040911075) (lf 8855491117547673960538) (lf 16040911075) (lf 16040911075)) (node (lf 3490133) (lf 828753601907441700) (lf 3490133) (lf 3490133))) (node (node (lf 8043618172539877081226) (lf 94563771711512) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1581121) (lf 8412724198492798189612) (lf 1581121) (lf 1581121)) (node (lf 13503521126143666798638) (lf 1071939182068416520) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3219847) (lf 12348604484) (lf 3219847) (lf 3219847))) (node (node (lf 15235080355) (lf 10469687336) (lf 15235080355) (lf 15235080355)) (node (lf 16040714443) (lf 9150639002936354357302) (lf 16040714443) (lf 16040714443)) (node (lf 2039993) (lf 828753600296828940) (lf 2039993) (lf 2039993)) (lf 128653330571370))) (node (node (node (lf 1663115) (lf 1026922978950807610) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 1116987273641295912) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101321423) (lf 125351037157460) (lf 15101321423) (lf 15101321423)) (node (lf 3326251) (lf 909809593067536406) (lf 3326251) (lf 3326251))) (node (node (lf 1220629) (lf 1080987064931844192) (lf 1220629) (lf 1220629)) (node (lf 12349489316) (lf 7084369473998944649260) (lf 12349489316) (lf 12349489316)) (node (lf 2040037) (lf 82471626653704) (lf 2040037) (lf 2040037)) (node (lf 3375457) (lf 101166076264484) (lf 3375457) (lf 3375457))) (node (node (lf 1302559) (lf 981886979388424216) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 837769592020877366) (lf 14161633475) (lf 14161633475)) (node (lf 1657386792662171728) (lf 91264834125832) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 10470088728)) (node (node (lf 30239321546787) (lf 1053936881274535980) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107586627) (lf 1080966172667183162) (lf 6107586627) (lf 6107586627)) (node (lf 1958111) (lf 6493929535256949604372) (lf 1958111) (lf 1958111)) (lf 123154631229480))))) (node (node (node (node (node (lf 155653) (lf 126453166161960) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 100066027798582) (lf 56628540137507) (lf 56628540137507)) (node (lf 51132995625029) (lf 1035930175722405946) (lf 51132995625029) (lf 51132995625029)) (node (lf 3227907) (lf 6125039689778361270292) (lf 3227907) (lf 3227907))) (node (node (lf 702640716170477700) (lf 1080966174210916410) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 1026920777309929512) (lf 1433647) (lf 1433647)) (node (lf 53332689952801) (lf 1008926169741606996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178801) (lf 8191264178321450680342) (lf 3178801) (lf 3178801))) (node (node (lf 1243039678052057092) (lf 1053967664244621319) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1499191) (lf 8486322023603420708908) (lf 1499191) (lf 1499191)) (node (lf 109412288176133265261609034) (lf 101165137092630) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3514795) (lf 6494019617145101828134) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 1116994970222805016) (lf 6375596059) (lf 6375596059)) (node (lf 6778691653) (lf 8633913996089433210934) (lf 6778691653) (lf 6778691653)) (node (lf 132507192107185) (lf 101166881308680) (lf 132507192107185) (lf 132507192107185)) (lf 94567328481304))) (node (node (node (lf 1335431) (lf 981879286095626284) (lf 1335431) (lf 1335431)) (node (lf 1333088032240467976) (lf 105563585937472) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 2031840) (lf 8855464078357723643962) (lf 2031840) (lf 2031840)) (node (lf 3195149) (lf 999900282278887444) (lf 3195149) (lf 3195149))) (node (node (lf 1433745) (lf 1080969473014235200) (lf 1433745) (lf 1433745)) (node (lf 1958063) (lf 981890277923356712) (lf 1958063) (lf 1958063)) (node (lf 7181459523) (lf 1117019159478976596) (lf 7181459523) (lf 7181459523)) (node (lf 3350935) (lf 8191264180520473935898) (lf 3350935) (lf 3350935))) (node (node (lf 100066162565254) (lf 1117024658312331376) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953526455) (lf 8043645201829859950636) (lf 12953526455) (lf 12953526455)) (node (lf 1941613) (lf 909820591472197674) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 91264834388006) (lf 3457387) (lf 3457387))) (node (node (lf 53330676293657) (lf 136347495596056) (lf 53330676293657) (lf 53330676293657)) (node (lf 1053962173398212746) (lf 1035927976699134006) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635)) (lf 126452897726488))) (node (node (node (lf 4630683653) (lf 864791193073483830) (lf 4630683653) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 128653330301014) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410684874907) (lf 981890277923536960) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 6272631657866327261206) (lf 3326231) (lf 3326231))) (node (node (lf 5435957261) (lf 136348502523988) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 123151745466408) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906676963) (lf 1080990361923141718) (lf 15906676963) (lf 15906676963)) (node (lf 3457357) (lf 101165807747104) (lf 3457357) (lf 3457357))) (node (node (lf 85232590957989897410068490) (lf 105557411561496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362575931) (lf 1008900880974135340) (lf 4362575931) (lf 4362575931)) (node (lf 15906676909) (lf 792714901499052040) (lf 15906676909) (lf 15906676909)) (node (lf 3506547) (lf 8191264189316566958122) (lf 3506547) (lf 3506547))) (node (node (lf 2617548835) (lf 1117018059967332376) (lf 2617548835) (lf 2617548835)) (node (lf 1695823) (lf 8486511180285328752694) (lf 1695823) (lf 1695823)) (node (lf 2040055) (lf 675616914483101708) (lf 2040055) (lf 2040055)) (lf 10470088788))) (node (node (node (lf 9740061023700435124228) (lf 1080963975187660854) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 90673421238059478307651596) (lf 1117021360918298730) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1826911) (lf 9150593972437638709312) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8781415873493153955862) (lf 3227943) (lf 3227943))) (node (node (lf 5570224147) (lf 1008926172627337306) (lf 5570224147) (lf 5570224147)) (node (lf 1532083) (lf 1035953265466703912) (lf 1532083) (lf 1532083)) (node (lf 131407143526567) (lf 9150612004428334268512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 765702101170208804) (lf 3359067) (lf 3359067))) (node (node (lf 121506572230805) (lf 1053936877918584856) (lf 121506572230805) (lf 121506572230805)) (node (lf 175926222913568) (lf 8634103141776224976940) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175194319) (lf 101165807435784) (lf 16175194319) (lf 16175194319)) (node (lf 3473789) (lf 999910180299456586) (lf 3473789) (lf 3473789))) (node (node (lf 55528088969251) (lf 131951865233448) (lf 55528088969251) (lf 55528088969251)) (node (lf 7584096337) (lf 8265006138411358617658) (lf 7584096337) (lf 7584096337)) (node (lf 1007677) (lf 828759097855049740) (lf 1007677) (lf 1007677)) (lf 100064886702120)))) (node (node (node (node (lf 286731) (lf 136348502523944) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1035927980323160118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262509879316) (lf 8412697184591615311930) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3350935) (lf 6493992585651732906004) (lf 3350935) (lf 3350935))) (node (node (lf 253969) (lf 105562176651328) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1116992771199516712) (lf 3154468903) (lf 3154468903)) (node (lf 1585320401323032608) (lf 1080983764853276756) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3195187) (lf 7453205266386399789082) (lf 3195187) (lf 3195187))) (node (node (lf 30238247673875) (lf 1117018060974129252) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512780695877238806) (lf 7084387488397454164012) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 131407546245323) (lf 765696606900404250) (lf 131407546245323) (lf 131407546245323)) (node (lf 3424613) (lf 828759099599880230) (lf 3424613) (lf 3424613))) (node (node (lf 1319071) (lf 1008911876090232856) (lf 1319071) (lf 1319071)) (node (lf 12027664488512300269574) (lf 864791189785149494) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 958563) (lf 12348588040) (lf 958563) (lf 958563)) (lf 105562176487448))) (node (node (node (lf 1597579) (lf 1035922479140667399) (lf 1597579) (lf 1597579)) (node (lf 32438613270563) (lf 1080969474155085888) (lf 32438613270563) (lf 32438613270563)) (node (lf 52232909905995) (lf 9150620990736868098106) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211535) (lf 6125012669280108625942) (lf 3211535) (lf 3211535))) (node (node (lf 1695883) (lf 119855827861588) (lf 1695883) (lf 1695883)) (node (lf 62126769446959) (lf 1053947873035026472) (lf 62126769446959) (lf 62126769446959)) (node (lf 15369789635) (lf 1026940568519524438) (lf 15369789635) (lf 15369789635)) (node (lf 3473729) (lf 828752502127362080) (lf 3473729) (lf 3473729))) (node (node (lf 18143619768329) (lf 102265050841112) (lf 18143619768329) (lf 18143619768329)) (node (lf 136352328261814) (lf 8633941012189639344172) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315742765) (lf 96764875636784) (lf 7315742765) (lf 7315742765)) (node (lf 3309935) (lf 8781559997477323096102) (lf 3309935) (lf 3309935))) (node (node (lf 87046201075363972919787536) (lf 1026940568519524376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436432397) (lf 981884780365398070) (lf 5436432397) (lf 5436432397)) (node (lf 1728691) (lf 828743704692031500) (lf 1728691) (lf 1728691)) (lf 131950455947288))) (node (node (node (lf 11074183301) (lf 100064886964278) (lf 11074183301) (lf 11074183301)) (node (lf 8633913991695749628042) (lf 1026940572277702746) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990912328639266970) (lf 1053947873035206720) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162395) (lf 738672806958759958) (lf 3162395) (lf 3162395))) (node (node (lf 3288604689) (lf 123154362794070) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 131948912230440) (lf 132503030833297) (lf 132503030833297)) (node (lf 129757741858980) (lf 1117024657037197398) (lf 129757741858980) (lf 129757741858980)) (node (lf 3244369) (lf 909815090625675296) (lf 3244369) (lf 3244369))) (node (node (lf 120407060603027) (lf 123151745089560) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581239) (lf 1116987273641639980) (lf 1581239) (lf 1581239)) (node (lf 62129856929871) (lf 765694402843820040) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 909828291610361904) (lf 3408249) (lf 3408249))) (node (node (lf 6644097059) (lf 1080992560946429976) (lf 6644097059) (lf 6644097059)) (node (lf 7449747535) (lf 8634103147273783115830) (lf 7449747535) (lf 7449747535)) (node (lf 2023607) (lf 8781325796003048243212) (lf 2023607) (lf 2023607)) (lf 119857237549146))) (node (node (node (lf 106507) (lf 102260219002887) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 94563637493800) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909938767) (lf 9150611986836148224064) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457321) (lf 792716003158392854) (lf 3457321) (lf 3457321))) (node (node (lf 12013707411) (lf 1117012563415990362) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 1053968763756265512) (lf 12282388627) (lf 12282388627)) (node (lf 16711999717) (lf 9150621013826612281444) (lf 16711999717) (lf 16711999717)) (node (lf 3490139) (lf 792723698934480932) (lf 3490139) (lf 3490139))) (node (node (lf 121506840682637) (lf 1008906378532012056) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953460897) (lf 8855473077860397006892) (lf 12953460897) (lf 12953460897)) (node (lf 16040943791) (lf 101166075904008) (lf 16040943791) (lf 16040943791)) (lf 9060024331)) (node (node (lf 11611185315) (lf 864785696924631084) (lf 11611185315) (lf 11611185315)) (node (lf 1728595) (lf 9150449853951027707962) (lf 1728595) (lf 1728595)) (node (lf 761917) (lf 101164465651724) (lf 761917) (lf 761917)) (lf 105562444922920)))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 864793393506025530) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232641470535) (lf 9150566947541339553850) (lf 52232641470535) (lf 52232641470535)) (node (lf 3383707) (lf 747678906701889556) (lf 3383707) (lf 3383707))) (node (node (lf 385031) (lf 1008911878707740736) (lf 385031) (lf 385031)) (node (lf 11879702695) (lf 1008908577555300392) (lf 11879702695) (lf 11879702695)) (node (lf 123709958095008) (lf 1053965465221333076) (lf 123709958095008) (lf 123709958095008)) (node (lf 3473719) (lf 747682205236772890) (lf 3473719) (lf 3473719))) (node (node (lf 47832447000599) (lf 1080990361923141643) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639143) (lf 8264979109117012951084) (lf 12416639143) (lf 12416639143)) (node (lf 131407411962027) (lf 792721503602212896) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359079) (lf 101166210383910) (lf 3359079) (lf 3359079))) (node (node (lf 14966579355) (lf 1116998268757737496) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 8486367065097252634678) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 122058139484168) (lf 974899) (lf 974899)) (lf 119855827861528))) (node (node (node (lf 7158066364012550996100) (lf 1053936879865249836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 123155772080212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 104576584825608357357895706) (lf 105558888316992) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326223) (lf 6125039690877872898070) (lf 3326223) (lf 3326223))) (node (node (lf 1433759) (lf 125353386082388) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 119852807913512) (lf 62126769446957) (lf 62126769446957)) (node (lf 15504007331) (lf 1117012562409111638) (lf 15504007331) (lf 15504007331)) (node (lf 3162439) (lf 747685503771656224) (lf 3162439) (lf 3162439))) (node (node (lf 1261025489527685128) (lf 125354795368472) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 11585104750433446281258) (lf 981879282807242796) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 893029) (lf 111058929451082) (lf 893029) (lf 893029)) (node (lf 3457393) (lf 7453277332776530870314) (lf 3457393) (lf 3457393))) (node (node (lf 123705863938193) (lf 1026943867054456856) (lf 123705863938193) (lf 123705863938193)) (node (lf 6241787973) (lf 1053942375477067830) (lf 6241787973) (lf 6241787973)) (node (lf 958549) (lf 666609716033650700) (lf 958549) (lf 958549)) (lf 10470088744))) (node (node (node (lf 319495) (lf 1008906381418037302) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 1035953269090599012) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241869909) (lf 8412697187890150195264) (lf 6241869909) (lf 6241869909)) (node (lf 3178785) (lf 828753600967917590) (lf 3178785) (lf 3178785))) (node (node (lf 11879456909) (lf 126452897726550) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 1035947767908483112) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13208400242012121219142) (lf 8486529214475047567450) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391829) (lf 8781559994178788212768) (lf 3391829) (lf 3391829))) (node (node (lf 8043492070650799079562) (lf 136347495235608) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1499311) (lf 8634058105779951190060) (lf 1499311) (lf 1499311)) (node (lf 61030076833871) (lf 82468069883912) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 96762392526896) (lf 3506553) (lf 3506553))) (node (node (lf 15235063971) (lf 100066027552808) (lf 15235063971) (lf 15235063971)) (node (lf 7449731143) (lf 8855473083357955145782) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161204) (lf 828752500785184780) (lf 206716307161204) (lf 206716307161204)) (lf 126454307283046))) (node (node (node (lf 1155211) (lf 981886982677020730) (lf 1155211) (lf 1155211)) (node (lf 130304007577765) (lf 1035922479140667432) (lf 130304007577765) (lf 130304007577765)) (node (lf 12913153249393488019486) (lf 9150666030031676768320) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244331) (lf 101165136740374) (lf 3244331) (lf 3244331))) (node (node (lf 14161207443) (lf 1035951066443415563) (lf 14161207443) (lf 14161207443)) (node (lf 12416606357) (lf 1117021358502264872) (lf 12416606357) (lf 12416606357)) (node (lf 2040039) (lf 9150639029324633423974) (lf 2040039) (lf 2040039)) (node (lf 3277151) (lf 8191147092427720228900) (lf 3277151) (lf 3277151))) (node (node (lf 990879889489084556) (lf 1080963973643681816) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4765294659) (lf 9150666019036560490540) (lf 4765294659) (lf 4765294659)) (node (lf 62129856946225) (lf 91264028819464) (lf 62129856946225) (lf 62129856946225)) (lf 123154362793995)) (node (node (lf 15369281669) (lf 1008900885000749100) (lf 15369281669) (lf 15369281669)) (node (lf 5704933395) (lf 1026922976333430842) (lf 5704933395) (lf 5704933395)) (node (lf 16577847519) (lf 8781559983183671934988) (lf 16577847519) (lf 16577847519)) (lf 9328836648)))) (node (node (node (node (lf 1204357) (lf 94567328809004) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1035930179346415674) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104422856248672278) (lf 8855446063959214129210) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 828759098391920660) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723245044590002182) (lf 1035933474257109003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433771) (lf 1080966172666970152) (lf 1433771) (lf 1433771)) (node (lf 6778806339) (lf 1053967664244621396) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 7453250302382673575962) (lf 3440955) (lf 3440955))) (node (node (lf 84023517546408279781031942) (lf 1080992562758418538) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388647) (lf 8855274919476792344620) (lf 12282388647) (lf 12282388647)) (node (lf 1071986469458690218) (lf 909818392046288934) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3539303) (lf 999900283486847014) (lf 3539303) (lf 3539303))) (node (node (lf 1318945) (lf 125351037141016) (lf 1318945) (lf 1318945)) (node (lf 129206509461699) (lf 100061330178102) (lf 129206509461699) (lf 129206509461699)) (node (lf 811091) (lf 1071967769371164680) (lf 811091) (lf 811091)) (lf 125351036649479))) (node (node (node (lf 4630585349) (lf 1080958477897957420) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 131951865233492) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510733373595) (lf 1035933474257272896) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 720658408449245206) (lf 3211543) (lf 3211543))) (node (node (lf 1187857) (lf 128649974677515) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 128649974677544) (lf 62126769446929) (lf 62126769446929)) (node (lf 13134604257418382426180) (lf 1035953265466703958) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3293511) (lf 7453250305681208459296) (lf 3293511) (lf 3293511))) (node (node (lf 50031738707987) (lf 136349911810072) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104749883086422042) (lf 1053936877918912556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15906726117) (lf 792710503452475400) (lf 15906726117) (lf 15906726117)) (node (lf 3359091) (lf 101166478917674) (lf 3359091) (lf 3359091))) (node (node (lf 1008894837821505680) (lf 1117015860944044056) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12249124504285802479684) (lf 8634058111277509328950) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 8121147447) (lf 6124994649384040972300) (lf 8121147447) (lf 8121147447)) (lf 100066028216374))) (node (node (node (lf 22541666164741) (lf 1035927976698888203) (lf 22541666164741) (lf 22541666164741)) (node (lf 59926403964941) (lf 1053968767111741542) (lf 59926403964941) (lf 59926403964941)) (node (lf 761941) (lf 8412724209487914467392) (lf 761941) (lf 761941)) (node (lf 3195173) (lf 8191102048734865047574) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 131950455947350) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1026943867054456872) (lf 3959873587) (lf 3959873587)) (node (lf 15504007335) (lf 9150639022727563657306) (lf 15504007335) (lf 15504007335)) (node (lf 3539285) (lf 747687702794911780) (lf 3539285) (lf 3539285))) (node (node (lf 88521223397525) (lf 981879282806915096) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738221944865) (lf 8486511174787770613804) (lf 35738221944865) (lf 35738221944865)) (node (lf 13503521126143398363182) (lf 909811792090447880) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3375485) (lf 111063023042628) (lf 3375485) (lf 3375485))) (node (node (lf 12013887651) (lf 119857237147688) (lf 12013887651) (lf 12013887651)) (node (lf 16040845519) (lf 9150666024534118629430) (lf 16040845519) (lf 16040845519)) (node (lf 1007723) (lf 747674508655378444) (lf 1007723) (lf 1007723)) (lf 136349911933048))) (node (node (node (lf 1155085) (lf 1035930175722176523) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 837769590141796392) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101321375) (lf 126450683002964) (lf 15101321375) (lf 15101321375)) (node (lf 3375405) (lf 82468741349398) (lf 3375405) (lf 3375405))) (node (node (lf 46730922074131) (lf 1080987063388209163) (lf 46730922074131) (lf 46730922074131)) (node (lf 12349489300) (lf 819749695819005996) (lf 12349489300) (lf 12349489300)) (node (lf 2040049) (lf 12349038600) (lf 2040049) (lf 2040049)) (node (lf 3408225) (lf 999900283352629284) (lf 3408225) (lf 3408225))) (node (node (lf 2214846491) (lf 1008908577555300376) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8043618185729653817398) (lf 15235375299) (lf 15235375299)) (node (lf 1657386792662171696) (lf 999890383049900040) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 10470121496)) (node (node (lf 30239724216359) (lf 1080958479038808108) (lf 30239724216359) (lf 30239724216359)) (node (lf 102157552558725185994768402) (lf 1116994970223018042) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16510730462) (lf 828744804740546580) (lf 16510730462) (lf 16510730462)) (lf 125353386082344))))) (node (node (node (node (node (lf 286725) (lf 128651921014824) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 100066027814966) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734814781461) (lf 1053944574500323386) (lf 46734814781461) (lf 46734814781461)) (node (lf 3252619) (lf 828750302298767380) (lf 3252619) (lf 3252619))) (node (node (lf 774698310208405636) (lf 1080966174479351866) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 1035927976698888232) (lf 3288719403) (lf 3288719403)) (node (lf 53332555735073) (lf 1026940568519524436) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211569) (lf 8781559988681230073878) (lf 3211569) (lf 3211569))) (node (node (lf 10537312403) (lf 1053967664244621323) (lf 10537312403) (lf 10537312403)) (node (lf 1396146124410372118) (lf 8633895976193365557292) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 109412288176133265261609002) (lf 82471627046934) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539297) (lf 828755801064947750) (lf 3539297) (lf 3539297))) (node (node (lf 6375596055) (lf 105558753935384) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 8855274924974350483510) (lf 55531042021381) (lf 55531042021381)) (node (lf 16175194289) (lf 96761721257992) (lf 16175194289) (lf 16175194289)) (lf 100064618266648))) (node (node (node (lf 1597575) (lf 1008900883591462956) (lf 1597575) (lf 1597575)) (node (lf 1333091880732491784) (lf 1026926278626541632) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1794139) (lf 9150611983537613340730) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 909808493958610964) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 1116998269764829248) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 1008911876090232872) (lf 1450033) (lf 1450033)) (node (lf 7181459491) (lf 1080992560946430036) (lf 7181459491) (lf 7181459491)) (node (lf 3375425) (lf 8781559990880253329434) (lf 3375425) (lf 3375425))) (node (node (lf 819742003734659206) (lf 10469310488) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16711622839) (lf 8265006130714777223212) (lf 16711622839) (lf 16711622839)) (node (lf 7584194667) (lf 101166881873968) (lf 7584194667) (lf 7584194667)) (node (lf 3506539) (lf 999890383050162214) (lf 3506539) (lf 3506539))) (node (node (lf 10625612834976808763408) (lf 123151745466392) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1053962173196812426) (lf 1053942375477051446) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603)) (lf 126453166161944))) (node (node (node (lf 4630814725) (lf 100064618512438) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 131951865233494) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 999920078253867210) (lf 1008911876090413120) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408153) (lf 6493992586751244533782) (lf 3408153) (lf 3408153))) (node (node (lf 2214731785) (lf 136348770959444) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 125351037157416) (lf 132503030849709) (lf 132503030849709)) (node (lf 15369789605) (lf 1117019159478976598) (lf 15369789605) (lf 15369789605)) (node (lf 3490125) (lf 909828290536620064) (lf 3490125) (lf 3490125))) (node (node (lf 102815008792731) (lf 5637472280) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 1035922479141011500) (lf 4094124077) (lf 4094124077)) (node (lf 1080994218402152620) (lf 101165002031112) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539315) (lf 8781559999676346351658) (lf 3539315) (lf 3539315))) (node (node (lf 2885984291) (lf 1053968763756265496) (lf 2885984291) (lf 2885984291)) (node (lf 5436465227) (lf 8634085132875273601078) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 675616914617319436) (lf 16712130791) (lf 16712130791)) (lf 10470121556))) (node (node (node (lf 9740061028098481635332) (lf 1080963975456096310) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 90673421238057828838834188) (lf 1117024659453182064) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332690034775) (lf 8486529200181396406336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 828759098526138390) (lf 3260711) (lf 3260711))) (node (node (lf 5570256915) (lf 1035947767908483083) (lf 5570256915) (lf 5570256915)) (node (lf 1466531) (lf 1053967664244621352) (lf 1466531) (lf 1466531)) (node (lf 135805726941351) (lf 8855473106447699329120) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391835) (lf 7453250307880231714852) (lf 3391835) (lf 3391835))) (node (node (lf 121506572230797) (lf 1080958476085461016) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187618913386528) (lf 8855464070661142249516) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16175194287) (lf 909815090625380360) (lf 16175194287) (lf 16175194287)) (node (lf 3506557) (lf 122058139484240) (lf 3506557) (lf 3506557))) (node (node (lf 55528357437477) (lf 136349911810088) (lf 55528357437477) (lf 55528357437477)) (node (lf 7583965201) (lf 8412580091001303466042) (lf 7583965201) (lf 7583965201)) (node (lf 958525) (lf 7453277316283856453644) (lf 958525) (lf 958525)) (lf 102263641554984)))) (node (node (node (node (lf 548875) (lf 136348770959400) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 1053942378832674870) (lf 127005875298467) (lf 127005875298467)) (node (lf 12544308434414017740820) (lf 8486484160886587736122) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3482023) (lf 7453223277486374420500) (lf 3482023) (lf 3482023))) (node (node (lf 385041) (lf 105562445086784) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 102260219002920) (lf 7449468971) (lf 7449468971)) (node (lf 15101321437) (lf 1117012562409111636) (lf 15101321437) (lf 15101321437)) (node (lf 3359031) (lf 828752501724708890) (lf 3359031) (lf 3359031))) (node (node (lf 47830433718291) (lf 1117018061242564708) (lf 47830433718291) (lf 47830433718291)) (node (lf 1396180759362191382) (lf 837764094328520748) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 131407546245291) (lf 101165405528090) (lf 131407546245291) (lf 131407546245291)) (node (lf 3457381) (lf 792724798580326438) (lf 3457381) (lf 3457381))) (node (node (lf 14966595743) (lf 1035933474257109016) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 8043645207327418089526) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1007735) (lf 12348604424) (lf 1007735) (lf 1007735)) (lf 9060384792))) (node (node (node (lf 1335443) (lf 1035922481355735084) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 1116998271174115392) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232909840411) (lf 8855491099955487916090) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 693636810684973078) (lf 3244303) (lf 3244303))) (node (node (lf 1302663) (lf 119856096297044) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 1080969471201902632) (lf 35737416605737) (lf 35737416605737)) (node (lf 15369789603) (lf 1035947767908483158) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 7453223284083444187168) (lf 3506497) (lf 3506497))) (node (node (lf 18143619751945) (lf 105563585773592) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 8855301941074556616748) (lf 1531963) (lf 1531963)) (node (lf 7584194661) (lf 111063023394890) (lf 7584194661) (lf 7584194661)) (node (lf 3342703) (lf 999890383050244134) (lf 3342703) (lf 3342703))) (node (node (lf 106113677910173) (lf 1035947767908483096) (lf 106113677910173) (lf 106113677910173)) (node (lf 7315480645) (lf 1008906378532274230) (lf 7315480645) (lf 7315480645)) (node (lf 135255098540210) (lf 666609715228344332) (lf 135255098540210) (lf 135255098540210)) (lf 131950724382744))) (node (node (node (lf 1105927) (lf 981884783385329718) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1117012564825276506) (lf 1417261) (lf 1417261)) (node (lf 999919527894007962) (lf 1080969471202082880) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 7453223278585886048278) (lf 3195163) (lf 3195163))) (node (node (lf 5436088337) (lf 123154631229526) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 136347495612456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1892455) (lf 8412724223781565628506) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 909815090625691680) (lf 3342673) (lf 3342673))) (node (node (lf 120409073885339) (lf 125351036780568) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581231) (lf 8265123224305089069100) (lf 1581231) (lf 1581231)) (node (lf 62129856929839) (lf 792716001010696200) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 101166881570864) (lf 3424633) (lf 3424633))) (node (node (lf 11208532131) (lf 1117021358502264856) (lf 11208532131) (lf 11208532131)) (node (lf 5302214727) (lf 8855464076158700388406) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 828747003226963980) (lf 16577781943) (lf 16577781943)) (lf 123155772432480))) (node (node (node (lf 221195) (lf 102263910203450) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 94563771711528) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232909938719) (lf 9150620994035402981440) (lf 52232909938719) (lf 52232909938719)) (node (lf 3522857) (lf 101165136642070) (lf 3522857) (lf 3522857))) (node (node (lf 14161191059) (lf 1117012563684425818) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 1080990361923141672) (lf 12550824099) (lf 12550824099)) (node (lf 1892581) (lf 8855491123045232099428) (lf 1892581) (lf 1892581)) (node (lf 3539291) (lf 792723699068698660) (lf 3539291) (lf 3539291))) (node (node (lf 121506572181645) (lf 1026920777309929496) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288670369) (lf 9150620983040286703660) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040911055) (lf 909817289648668680) (lf 16040911055) (lf 16040911055)) (lf 102263909990407)) (node (node (lf 15369281699) (lf 94568469659692) (lf 15369281699) (lf 15369281699)) (node (lf 5839167571) (lf 102260353433658) (lf 5839167571) (lf 5839167571)) (node (lf 14020074998952721350716) (lf 999900281742016524) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 9060384808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764098019508268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 102265051054138) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834326425623) (lf 8412724206189379584058) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 7453232284685629177876) (lf 3178761) (lf 3178761))) (node (node (lf 385055) (lf 1026926277217255488) (lf 385055) (lf 385055)) (node (lf 1450159) (lf 1026922976333217832) (lf 1450159) (lf 1450159)) (node (lf 1859683) (lf 1080987063388209236) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 7453232287984164061210) (lf 3522871) (lf 3522871))) (node (node (lf 47830836371475) (lf 1080990363735162982) (lf 47830836371475) (lf 47830836371475)) (node (lf 12416639127) (lf 8412553061706957799468) (lf 12416639127) (lf 12416639127)) (node (lf 131407411765419) (lf 909817292534661156) (lf 131407411765419) (lf 131407411765419)) (node (lf 3408231) (lf 101166210400294) (lf 3408231) (lf 3408231))) (node (node (lf 1302679) (lf 5772050456) (lf 1302679) (lf 1302679)) (node (lf 6107553867) (lf 8633941017687197483062) (lf 6107553867) (lf 6107553867)) (node (lf 1007715) (lf 130854232637448) (lf 1007715) (lf 1007715)) (lf 119856096296984))) (node (node (node (lf 872488965) (lf 1053936877918584843) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 125354795368532) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 104576584816600607743361050) (lf 981890277923520576) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195157) (lf 6272613643467817746454) (lf 3195157) (lf 3195157))) (node (node (lf 1695903) (lf 126452897726548) (lf 1695903) (lf 1695903)) (node (lf 35737416572945) (lf 123151745450024) (lf 35737416572945) (lf 35737416572945)) (node (lf 15772442819) (lf 1026943867054456918) (lf 15772442819) (lf 15772442819)) (node (lf 3211591) (lf 7453232291282698944544) (lf 3211591) (lf 3211591))) (node (node (lf 1261025489527668744) (lf 126454307012632) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11585104750433446281242) (lf 1008900880974118956) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7315693613) (lf 666609712007053320) (lf 7315693613) (lf 7315693613)) (node (lf 3482023) (lf 792726998274670634) (lf 3482023) (lf 3482023))) (node (node (lf 123708011454621) (lf 1035951066443415576) (lf 123708011454621) (lf 123708011454621)) (node (lf 7315529797) (lf 1080963973643943990) (lf 7315529797) (lf 7315529797)) (node (lf 2023543) (lf 8191020978444014092300) (lf 2023543) (lf 2023543)) (lf 10470121512))) (node (node (node (lf 581639) (lf 1026920779659116598) (lf 581639) (lf 581639)) (node (lf 59926672416811) (lf 1053967667600113764) (lf 59926672416811) (lf 59926672416811)) (node (lf 761947) (lf 8634058116775067467840) (lf 761947) (lf 761947)) (node (lf 3244321) (lf 747680006213517334) (lf 3244321) (lf 3244321))) (node (node (lf 11879587985) (lf 126450683002891) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880016) (lf 1053962166686400552) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 13208400242012121219110) (lf 9150612001129799385178) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424597) (lf 6272640672762163413028) (lf 3424597) (lf 3424597))) (node (node (lf 8043618172539944263818) (lf 819749693805658136) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1499295) (lf 8855419034664868462636) (lf 1499295) (lf 1499295)) (node (lf 61030076833839) (lf 909809593067159560) (lf 61030076833839) (lf 61030076833839)) (node (lf 3539321) (lf 1071953475719970864) (lf 3539321) (lf 3539321))) (node (node (lf 11476983971) (lf 102265050841128) (lf 11476983971) (lf 11476983971)) (node (lf 7449862223) (lf 9150620988537844842550) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 7453223273088327909388) (lf 206716307161204) (lf 206716307161204)) (lf 126454307012619))) (node (node (node (lf 1269899) (lf 1008908580172857402) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 1053936877918584872) (lf 130304007577741) (lf 130304007577741)) (node (lf 12913148743045081579550) (lf 119852807929940) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3260715) (lf 999900282413105174) (lf 3260715) (lf 3260715))) (node (node (lf 12013756563) (lf 1053965467167572064) (lf 12013756563) (lf 12013756563)) (node (lf 12013838485) (lf 1117024657037197352) (lf 12013838485) (lf 12013838485)) (node (lf 16712081637) (lf 9150666050922397696102) (lf 16712081637) (lf 16712081637)) (node (lf 3318163) (lf 101166076166180) (lf 3318163) (lf 3318163))) (node (node (lf 990878240020267148) (lf 1116992771199516696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5570601027) (lf 7084387493895012302902) (lf 5570601027) (lf 5570601027)) (node (lf 62129856716849) (lf 91264163037192) (lf 62129856716849) (lf 62129856716849)) (lf 126452897726475)) (node (node (lf 1026915284114751620) (lf 1026915283510263852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107619411) (lf 1035930175722389562) (lf 6107619411) (lf 6107619411)) (node (lf 2023663) (lf 6124994653782087483412) (lf 2023663) (lf 2023663)) (lf 119855827861544)))) (node (node (node (node (lf 1335429) (lf 94567060389932) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1053944577855930426) (lf 26940786663433) (lf 26940786663433)) (node (lf 12618104419007622332438) (lf 9150593969139103825978) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 7453277320681902964756) (lf 3293449) (lf 3293449))) (node (node (lf 1187979) (lf 1035933476740448320) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 1116994970222805032) (lf 16040452267) (lf 16040452267)) (node (lf 7181492323) (lf 1080989262411497556) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7453277323980437848090) (lf 3473723) (lf 3473723))) (node (node (lf 819742003734659206) (lf 1117021359509012586) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388631) (lf 9150422824656682041388) (lf 12282388631) (lf 12282388631)) (node (lf 1071986469458493610) (lf 909818392448942118) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359083) (lf 1071957877524906022) (lf 3359083) (lf 3359083))) (node (node (lf 35736342749209) (lf 126450682986520) (lf 35736342749209) (lf 35736342749209)) (node (lf 129207314768067) (lf 981884780365381686) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059)) (lf 125353386082328))) (node (node (node (lf 1409392645) (lf 1116987274648551468) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 136349911810132) (lf 129205167038635) (lf 129205167038635)) (node (lf 122610245066955) (lf 1053947873035190336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7453205264187376533526) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 128652189450324) (lf 1140957193) (lf 1140957193)) (node (lf 91880723694654925561987088) (lf 131948912214056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 13134604257418382426148) (lf 1080989262411497558) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342663) (lf 792721500045443104) (lf 3342663) (lf 3342663))) (node (node (lf 10404224882845061103626) (lf 94560953106456) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12550824091) (lf 1080958476085788716) (lf 12550824091) (lf 12550824091)) (node (lf 15906726061) (lf 909804095508938760) (lf 15906726061) (lf 15906726061)) (node (lf 3391859) (lf 909820588183814186) (lf 3391859) (lf 3391859))) (node (node (lf 8265006124671624773776) (lf 1035953265466703896) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12249124504285802479628) (lf 8855419040162426601526) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7986798679) (lf 6272568601973985820684) (lf 7986798679) (lf 7986798679)) (lf 100066028249142))) (node (node (node (lf 22541666230281) (lf 1035927979182309430) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055082509) (lf 1080990364876013670) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101305051) (lf 8486511185782886891584) (lf 15101305051) (lf 15101305051)) (node (lf 3227941) (lf 6494019608349008805910) (lf 3227941) (lf 3227941))) (node (node (lf 1812111379) (lf 131950724382806) (lf 1812111379) (lf 1812111379)) (node (lf 3691405331) (lf 1035951066443415592) (lf 3691405331) (lf 3691405331)) (node (lf 16577847527) (lf 9150666044325327929434) (lf 16577847527) (lf 16577847527)) (node (lf 3359063) (lf 7453232293481722200100) (lf 3359063) (lf 3359063))) (node (node (lf 88521223397517) (lf 1008900880973791256) (lf 88521223397517) (lf 88521223397517)) (node (lf 1441187618913386528) (lf 8634085127377715462188) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 13503516619794991923246) (lf 738678302235164680) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3391869) (lf 12348686404) (lf 3391869) (lf 3391869))) (node (node (lf 15235113123) (lf 125354795368488) (lf 15235113123) (lf 15235113123)) (node (lf 6510223439) (lf 864793388674187322) (lf 6510223439) (lf 6510223439)) (node (lf 1007707) (lf 7453232280287582666764) (lf 1007707) (lf 1007707)) (lf 136349911965816))) (node (node (node (lf 9887652990688889487364) (lf 1035930178205564986) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1062946280693907596) (lf 864791188308672552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14967070927) (lf 128649974693972) (lf 14967070927) (lf 14967070927)) (node (lf 3391789) (lf 82468741365782) (lf 3391789) (lf 3391789))) (node (node (lf 46730922074117) (lf 1117015861950873696) (lf 46730922074117) (lf 46730922074117)) (node (lf 101167016476820) (lf 8043600165833586163756) (lf 101167016476820) (lf 101167016476820)) (node (lf 136355549855972) (lf 792710508083281932) (lf 136355549855972) (lf 136355549855972)) (node (lf 3440993) (lf 1071957877390688292) (lf 3440993) (lf 3440993))) (node (node (lf 2214846487) (lf 1026922976333217816) (lf 2214846487) (lf 2214846487)) (node (lf 124258908455107) (lf 8264979114614571089974) (lf 124258908455107) (lf 124258908455107)) (node (lf 13577312605488510795824) (lf 1071947978161569800) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 9060024344)) (node (node (lf 56628003282983) (lf 1116987276057837612) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698569923) (lf 981886979388653626) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 675621312663830548) (lf 3162371) (lf 3162371)) (lf 125353654517800))))) (node (node (node (node (node (lf 548869) (lf 131950455947304) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 981884784794615862) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132995510293) (lf 1080966172667199546) (lf 51132995510293) (lf 51132995510293)) (node (lf 3318163) (lf 7453205263087864905748) (lf 3318163) (lf 3318163))) (node (node (lf 774704907479523466) (lf 1116994971229945914) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719399) (lf 1053942375476805672) (lf 3288719399) (lf 3288719399)) (node (lf 1585320401457348688) (lf 1035947767908483156) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244337) (lf 999881586957221910) (lf 3244337) (lf 3244337))) (node (node (lf 10537312389) (lf 1053967666459263076) (lf 10537312389) (lf 10537312389)) (node (lf 1396180759362289702) (lf 8855256905078282829868) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 109412288176133265261412394) (lf 909809595953266710) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375461) (lf 7453250308979743342630) (lf 3375461) (lf 3375461))) (node (node (lf 10805829787) (lf 105558888153112) (lf 10805829787) (lf 10805829787)) (node (lf 56630687883331) (lf 9150422830154240180278) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177905) (lf 909823886718533640) (lf 16175177905) (lf 16175177905)) (lf 102263641554968))) (node (node (node (lf 1204363) (lf 1008900883859898412) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 1035933477881299008) (lf 1400875) (lf 1400875)) (node (lf 52233044189259) (lf 8634112156672061128762) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293453) (lf 8191264177221939052564) (lf 3293453) (lf 3293453))) (node (node (lf 1302667) (lf 9060401236) (lf 1302667) (lf 1302667)) (node (lf 35737416622121) (lf 1026926274868150312) (lf 35737416622121) (lf 35737416622121)) (node (lf 15504023779) (lf 1117021358502264916) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 6125057710773940551712) (lf 3408193) (lf 3408193))) (node (node (lf 18143619768341) (lf 94568469331992) (lf 18143619768341) (lf 18143619768341)) (node (lf 136902151184567) (lf 8412580083304722071596) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315742821) (lf 101166881923120) (lf 7315742821) (lf 7315742821)) (node (lf 3244399) (lf 909818389563260966) (lf 3244399) (lf 3244399))) (node (node (lf 10625756950164884619280) (lf 131948912230424) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8634058124478159274122) (lf 1080963973643927606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 6272559594774731063308) (lf 1859795) (lf 1859795)) (lf 128649974185991))) (node (node (node (lf 10000375941) (lf 100064886947894) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 136349911810134) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 999920078253867162) (lf 1026926274868330560) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3490073) (lf 828752501456273430) (lf 3490073) (lf 3490073))) (node (node (lf 3288473609) (lf 119855827861590) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 126450683002920) (lf 106114751766673) (lf 106114751766673)) (node (lf 130307497681061) (lf 1080992560946430038) (lf 130307497681061) (lf 130307497681061)) (node (lf 3539277) (lf 101165807829024) (lf 3539277) (lf 3539277))) (node (node (lf 120407194837147) (lf 5771690008) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362575917) (lf 1053936877918928940) (lf 4362575917) (lf 4362575917)) (node (lf 1957999) (lf 909808493555515400) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 101166881472560) (lf 3252619) (lf 3252619))) (node (node (lf 2886000675) (lf 1080990361923141656) (lf 2886000675) (lf 2886000675)) (node (lf 5436465223) (lf 8855446061760190873654) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 7453160222693544607756) (lf 16712130743) (lf 16712130743)) (lf 10470088790))) (node (node (node (lf 9740061028098951421958) (lf 1116992772206690358) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 90673421238059478307602444) (lf 819749693805658152) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53332690034767) (lf 8634103152771341254720) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309863) (lf 792716002487304214) (lf 3309863) (lf 3309863))) (node (node (lf 10134659219) (lf 1053962168901124186) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 1080989262411497512) (lf 1466515) (lf 1466515)) (node (lf 1108016365720846502) (lf 9150639026026098540640) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 765702101975515172) (lf 3440987) (lf 3440987))) (node (node (lf 88521223348365) (lf 864791188308672536) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526449) (lf 9150611975841031946284) (lf 12953526449) (lf 12953526449)) (node (lf 16040943847) (lf 765702099425329160) (lf 16040943847) (lf 16040943847)) (node (lf 3539325) (lf 130854232637520) (lf 3539325) (lf 3539325))) (node (node (lf 55528088969221) (lf 819749700650844204) (lf 55528088969221) (lf 55528088969221)) (node (lf 62128917192721) (lf 8486367067296275890234) (lf 62128917192721) (lf 62128917192721)) (node (lf 893021) (lf 101164465553420) (lf 893021) (lf 893021)) (lf 102263909990440)))) (node (node (node (node (lf 286739) (lf 819749699241558060) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 1080963976596946998) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102762974726246480931749908) (lf 8634058113476532584506) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795))) (node (node (lf 253963) (lf 105562176667712) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 102260353220648) (lf 7449468967) (lf 7449468967)) (node (lf 15101321377) (lf 1026943867054456916) (lf 15101321377) (lf 15101321377)) (node (lf 3408183) (lf 7453223280784909303834) (lf 3408183) (lf 3408183))) (node (node (lf 30238650343447) (lf 1053968763756265483) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 837764094462738476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 130307900137643) (lf 909811794976522266) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506533) (lf 7453277330577507614758) (lf 3506533) (lf 3506533))) (node (node (lf 10671579287) (lf 1053947873035026456) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854511622) (lf 8265006136212335362102) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 974947) (lf 111063023042568) (lf 974947) (lf 974947)) (lf 9328820248))) (node (node (node (lf 1597587) (lf 1035922479140667403) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 10469687380) (lf 58827831861283) (lf 58827831861283)) (node (lf 104576584825608357357961290) (lf 9150639005135377612858) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260687) (lf 7453178242589612261398) (lf 3260687) (lf 3260687))) (node (node (lf 1433735) (lf 123154362794068) (lf 1433735) (lf 1433735)) (node (lf 26941055115281) (lf 1116998268757737512) (lf 26941055115281) (lf 26941055115281)) (node (lf 15772475619) (lf 1053962166686400598) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 6494001599448057430048) (lf 3522881) (lf 3522881))) (node (node (lf 1261025489527685140) (lf 10469670936) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 33539064422427) (lf 9150449846254446313516) (lf 33539064422427) (lf 33539064422427)) (node (lf 925805) (lf 111063023444042) (lf 925805) (lf 925805)) (node (lf 3408241) (lf 828759099868315690) (lf 3408241) (lf 3408241))) (node (node (lf 123705863954589) (lf 1053962166686400536) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033730061) (lf 1026920777310191670) (lf 5033730061) (lf 5033730061)) (node (lf 991349) (lf 666609715362562060) (lf 991349) (lf 991349)) (lf 136348502523928))) (node (node (node (lf 73735) (lf 981884783653765174) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 1080987066341130336) (lf 26941055131685) (lf 26941055131685)) (node (lf 1810525) (lf 1116998268757917760) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 738672807629848598) (lf 3244315) (lf 3244315))) (node (node (lf 5436219409) (lf 125353386082390) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880044) (lf 1008926169741606952) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 56631493189671) (lf 8634085152666482901082) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342675) (lf 909815091028377632) (lf 3342675) (lf 3342675))) (node (node (lf 120409073868947) (lf 126450682626072) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581215) (lf 8412697176895033917484) (lf 1581215) (lf 1581215)) (node (lf 62129856897103) (lf 101165136265224) (lf 62129856897103) (lf 62129856897103)) (node (lf 3449251) (lf 96761721421872) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 1117024657037197336) (lf 11476967587) (lf 11476967587)) (node (lf 7449731147) (lf 9150611981338590085174) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 7453178237092054122508) (lf 2039929) (lf 2039929)) (lf 125354795655268))) (node (node (node (lf 352267) (lf 102263641784378) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 981879282806915112) (lf 130303739125901) (lf 130303739125901)) (node (lf 105784551419033653416149022) (lf 8855491103254022799424) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 101165136658454) (lf 3162411) (lf 3162411))) (node (node (lf 10403111059) (lf 1026943869403299936) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 1117019159478976552) (lf 12550824083) (lf 12550824083)) (node (lf 16712081639) (lf 9150639028225121796196) (lf 16712081639) (lf 16712081639)) (node (lf 3162463) (lf 7453277329477995986980) (lf 3162463) (lf 3162463))) (node (node (lf 720662262378037388) (lf 1035927976698888216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115221553312) (lf 8855491092258906521644) (lf 106115221553312) (lf 106115221553312)) (node (lf 8855513644349823500462) (lf 765703198936973320) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 9060384779)) (node (node (lf 11611185285) (lf 94568469676076) (lf 11611185285) (lf 11611185285)) (node (lf 6107603027) (lf 981886979388637242) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 909804095912099852) (lf 1941725) (lf 1941725)) (lf 9328820264)))) (node (node (node (node (lf 1106053) (lf 864785695515344940) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 981886983817871418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232641372183) (lf 8486511182484352008250) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 8191102047635353419796) (lf 3211529) (lf 3211529))) (node (node (lf 647199) (lf 1026926277485690944) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 1035930175722176552) (lf 16040468655) (lf 16040468655)) (node (lf 6913040483) (lf 1117015860944044116) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 8191102050933888303130) (lf 3359035) (lf 3359035))) (node (node (lf 84022336846697872777953286) (lf 1117019160485757030) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16577405111) (lf 8486340038001930223660) (lf 16577405111) (lf 16577405111)) (node (lf 129207851638955) (lf 909817292937314340) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424615) (lf 909828290939273254) (lf 3424615) (lf 3424615))) (node (node (lf 14966579351) (lf 119852807913496) (lf 14966579351) (lf 14966579351)) (node (lf 7181393995) (lf 8855301946572114755638) (lf 7181393995) (lf 7181393995)) (node (lf 1007699) (lf 111056043720712) (lf 1007699) (lf 1007699)) (lf 123154362794008))) (node (node (node (lf 1409359877) (lf 1053936880133685292) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 126454307012692) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 104576584825607806998102042) (lf 1008911876090396736) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227925) (lf 828750302432985110) (lf 3227925) (lf 3227925))) (node (node (lf 1695919) (lf 126450682986507) (lf 1695919) (lf 1695919)) (node (lf 62126769446953) (lf 125351037141032) (lf 62126769446953) (lf 62126769446953)) (node (lf 8634112179769926238370) (lf 1035951066443415638) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227975) (lf 747685504442744864) (lf 3227975) (lf 3227975))) (node (node (lf 1269787) (lf 128653330300952) (lf 1269787) (lf 1269787)) (node (lf 11585104750433446215706) (lf 1026915279752036396) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 892973) (lf 738667307118723080) (lf 892973) (lf 892973)) (node (lf 3506545) (lf 8781442906086034505770) (lf 3506545) (lf 3506545))) (node (node (lf 123708011454609) (lf 1053965465221333016) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436383245) (lf 1116992771199778870) (lf 5436383245) (lf 5436383245)) (node (lf 8121147495) (lf 8781316788803793485836) (lf 8121147495) (lf 8121147495)) (lf 94568470077484))) (node (node (node (lf 1237127) (lf 1026920779927552054) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 1080989265364385892) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510321749) (lf 8855419045659984740416) (lf 6510321749) (lf 6510321749)) (node (lf 3277089) (lf 7453232285785140805654) (lf 3277089) (lf 3277089))) (node (node (lf 96767761850508) (lf 126453166162006) (lf 96767761850508) (lf 96767761850508)) (node (lf 1080969475564863632) (lf 1080983764853276712) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 13208400238163494748198) (lf 9150621008329054142554) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473749) (lf 6494001601647080685604) (lf 3473749) (lf 3473749))) (node (node (lf 8043618171440365453450) (lf 94563637493784) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 864793395251757214) (lf 9150566939844758159404) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 110620845065368920025317422) (lf 82468740972552) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3187075) (lf 909823887121399856) (lf 3187075) (lf 3187075))) (node (node (lf 12013854883) (lf 10469670952) (lf 12013854883) (lf 12013854883)) (node (lf 14966972619) (lf 8855491097756464660534) (lf 14966972619) (lf 14966972619)) (node (lf 25233924212) (lf 6272640659568023879692) (lf 25233924212) (lf 25233924212)) (lf 128653330538602))) (node (node (node (lf 1400971) (lf 1008908580441292858) (lf 1400971) (lf 1400971)) (node (lf 130303739076749) (lf 1080958476085461032) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101321435) (lf 123151745466452) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 1071957876451164182) (lf 3309867) (lf 3309867))) (node (node (lf 14161240211) (lf 1080987063388209159) (lf 14161240211) (lf 14161240211)) (node (lf 12416491669) (lf 6863008545114027376684) (lf 12416491669) (lf 12416491669)) (node (lf 1974501) (lf 9150666053121420951658) (lf 1974501) (lf 1974501)) (node (lf 3342687) (lf 909828290805055524) (lf 3342687) (lf 3342687))) (node (node (lf 990879889489035404) (lf 102260219002904) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 837769591886659638) (lf 5033746499) (lf 5033746499)) (node (lf 62129722499121) (lf 909818389160312840) (lf 62129722499121) (lf 62129722499121)) (lf 136348502523915)) (node (node (lf 1368103) (lf 1035922482765021228) (lf 1368103) (lf 1368103)) (node (lf 5839151123) (lf 1053944574500307002) (lf 5839151123) (lf 5839151123)) (node (lf 2023647) (lf 6272568606372032331796) (lf 2023647) (lf 2023647)) (lf 123154362794024)))) (node (node (node (node (lf 1597573) (lf 94567328825388) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 1080966175620202554) (lf 26940786647049) (lf 26940786647049)) (node (lf 12618104422856248573974) (lf 8486529196882861523002) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3326217) (lf 909828289731313684) (lf 3326217) (lf 3326217))) (node (node (lf 1187975) (lf 1053947874981527616) (lf 1187975) (lf 1187975)) (node (lf 1433767) (lf 105558753935400) (lf 1433767) (lf 1433767)) (node (lf 6913024067) (lf 1117018059967332436) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 909828290133966874) (lf 3506491) (lf 3506491))) (node (node (lf 86871553228934) (lf 1117021359777448042) (lf 86871553228934) (lf 86871553228934)) (node (lf 16577388711) (lf 864785692092792876) (lf 16577388711) (lf 16577388711)) (node (lf 1062978719843958954) (lf 101166479269930) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3391851) (lf 91264834371622) (lf 3391851) (lf 3391851))) (node (node (lf 53328528793625) (lf 128649974677528) (lf 53328528793625) (lf 53328528793625)) (node (lf 981897982089117834) (lf 1008906378532257846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 111830139851395718072385586) (lf 5682263784414951669772) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 125351036649483))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 129204361715875) (lf 119857237147734) (lf 129204361715875) (lf 129204361715875)) (node (lf 122610245066907) (lf 1080969471202066496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 720658409120333846) (lf 3277079) (lf 3277079))) (node (node (lf 2214731789) (lf 131950455947348) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 136347495596072) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 107598678076771388835266596) (lf 1117018059967332438) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342667) (lf 7453277327278972731424) (lf 3342667) (lf 3342667))) (node (node (lf 10404368998033136959498) (lf 100059182333976) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12550758555) (lf 1116987273641623596) (lf 12550758555) (lf 12550758555)) (node (lf 16175177957) (lf 738671705165299720) (lf 16175177957) (lf 16175177957)) (node (lf 3424627) (lf 909820588183830570) (lf 3424627) (lf 3424627))) (node (node (lf 1008911880453079184) (lf 1053967664244621336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12249124504285399777292) (lf 9150566945342316298294) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 7986798647) (lf 6493929530858903093260) (lf 7986798647) (lf 7986798647)) (lf 102265051504698))) (node (node (node (lf 79790579942186610048679940) (lf 1053942377423388726) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416781) (lf 1117019161895043174) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832853149) (lf 8634085138372831739968) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 828755799991205910) (lf 3162407) (lf 3162407))) (node (node (lf 3422724115) (lf 136348502523990) (lf 3422724115) (lf 3422724115)) (node (lf 11289668611578869858322) (lf 1053965465221333032) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16040911015) (lf 8486529217773582450784) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 6494019616045590200356) (lf 3408215) (lf 3408215))) (node (node (lf 121506840682651) (lf 1026915279751708696) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926223011888) (lf 8855446056262632734764) (lf 175926223011888) (lf 175926223011888)) (node (lf 16175194347) (lf 747685501624123400) (lf 16175194347) (lf 16175194347)) (node (lf 3416479) (lf 12348686406) (lf 3416479) (lf 3416479))) (node (node (lf 8338730055520019054755) (lf 126454307012648) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7583965263) (lf 864793388808405050) (lf 7583965263) (lf 7583965263)) (node (lf 1007675) (lf 8191102043237306908684) (lf 1007675) (lf 1007675)) (lf 94567060045864))) (node (node (node (lf 95118293082253) (lf 1053944576446644282) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 100061195714600) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008928926708908190) (lf 131948912230484) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457325) (lf 999881586957139990) (lf 3457325) (lf 3457325))) (node (node (lf 1243006692703223812) (lf 1117015862219309152) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11946721428) (lf 8264961094718503436332) (lf 11946721428) (lf 11946721428)) (node (lf 1925227) (lf 909804098395127820) (lf 1925227) (lf 1925227)) (node (lf 3473761) (lf 909817290051633188) (lf 3473761) (lf 3473761))) (node (node (lf 6375612447) (lf 1053944574500093976) (lf 6375612447) (lf 6375612447)) (node (lf 6778560579) (lf 8412553067204515938358) (lf 6778560579) (lf 6778560579)) (node (lf 1657386792527724592) (lf 792726996127137800) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 9328459800)) (node (node (lf 56628540153895) (lf 837769596718497846) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569875) (lf 1008908577555529786) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 7453160227091591118868) (lf 3187075) (lf 3187075)) (lf 126452897726504))))))
set_option maxRecDepth 524288 in
private def p28466 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x180400a45fd8bfa00527dcc0c5009e406a7c3c29b0abe0d241254f8580a6415234bc0e100a23fc2337c5dd2071197e03b8fb8873f01e41cf408980e60222042c0730109083e02c820e874301e41d043a580f20e9210bc059042d084e02c821284230164108421580b20852125c0770495090e03b8242848b01dc122424780ee091a325c0771f09092603b82488c6b01dc7c3412580ae0492043c073010d047e02b811e82a701d40a9415180ea05420abc07502ad186634b823287f30874065817b038e01b4143805301ba04b4834803720220d6c30a86170c321d5c3ac87470bfa192c32f866f0c6a195400a9077027e401c7ed82330202069c24f83f9066216fc12a84571f1141f612b82f71ddd406e80d805ea0f700d483cc2f71ba941be063803701ba41ba83bc06d01ba04f283ac0e70243015c090507385ee3b92838c0c720df408c808467f8e6a19fa836c2f71d1d41ae0238082a0d3031c096901b2021419e32a81a4a063031c808412380ae048a7c5c0d1010701cc0414639a06208ca197c0e10302031c03686150c321d5c3a386390c9619bc32a904b027a08cc0d3832f04aa3db42288f8aa0bb01b482e506585ee3b72831c2f71c29418617b8e1ca0bf12442f8505d8286194411b50338a7a09f2328d0330ca1416e7a5821d1b1d1afe35186bea0b31d5c325462f839a07d204dc62f0135415e35986148c0f013c038860707891ce639c86b10d5e0d9282ac28b1fb50e8e03c83a2a0a70b2c05c50038136400c08c43a780f20e9a828c059052602e2827d0190ce50f161e2804f06ee0e32826c04f071918b604d862d2032018a319c6330135412e027812b0231181602786048c5318a404d4fdf9fbe082239ec75f0e7a167a802c04f043600e402f4687a0321a1a7f4cff900cd199e09580c5043a0a1c007464189060fa2007c04f0c821bd43338207001e00147f44641809e187432090049fdb005404d8fed0c01412607382fa8cef1bd433b504780ae065c08f50458b0a3e52821c0e702391af635186bca083161416a462b8c56026a81fc037009e03140309023a04603fa81ed02b06c9406e80d81a49fef07347fb503b809e02f403e80612032189281cc45107ea11942184fd580b23f52118c06f046140de110866b0ea140d61a382ad06c91a663af8698a0671ca433a503180fa40be33b86f50c4d40b60698271059940ae3a686a8a053078417f45d38ba6409e2f6874b0ebe1d72335c7350cd53f6604d8fd900c117562d783ef08a61752307c60f0db13f561498fd48dcb1d7c3725025856e0d7a3a6c74f0e9918c6318809a9f5b03e417d46d38ebe1b4a34bc66f1f5a0af2309c35f0c261a5a040c0d10101408e31a87590c2d047602b8195062a0472338c23301363fb433850218eae19ba80fc359058140760e384d10415198e3a38662a037195480cc7470c314046029821d2021405e09581a4a02b014404d90030235404e3b486968d0b19c434282bea02300dc02f46238eb2188a7c4c59f0bda3e2439d500f897a3f8e2cf8fe30e0d40363ac86709fff06d41b7460b80a6401a303c6bd0136182c31945ff8cbe199c2ff86070c2a1aec7ff46b78c5a026a302c09b0c5218b42ff86050c2a1adc7ffcfff00c5402e04d838d0c5a40263a386b6a00f071c104500580be000c08b46858eb21a12800d001013518f63a3863ca00718f43a3862ca00318bc7d581168d13181c3444fff800e0e32040c07302ce02027fec7570c713fee02f8ff981363f667ec86149fef0a7c02c8313041d3fd639486509fe70c4c17c4ff18302045a7f7c7570cbd19363ac864c8d671d5c3594fed8eb218aa7f5c653034d199606581a501363f64329415580ea055231fc63f0e5219927f4c11700be3f9e31c87570c293f963ac86349fc71da439d4fdd80ee3f727f0c6070ccd1c7e3af871e9fbf199c04d86070c613f7614d82469fb7071c1034683857a026c3418fd98eae18a2040c04701013f5e02c829f1fab0734107473380b20a7c0e682108d2b15ec306c60d0e65056603a81588c23184434a41d983ae07642d641f783ee0c1a2eac40b0db21754307c60f0ea53f4e2db85d09f833f0434b4fd183460d827e7c2e105f53f362f583608c27184c3524fcb86c20c247e4c6a50d1b1da43464fc782260c2239fc73f0b3d1b563a786d48c8f183c3234fc58dd61c0c34f4fc38da21b8e3b486e29f831da43a446dd8ed21b727dfc02d005e12da7dec5c11f77044c20d4fb98536090a7dbc2bb03420d927dac5d1090e3ece3a6874f0df93ec62d983ed081107460e881cf06813ebe1a08077039e0a6c1224fad8eae1a0a7d5c7290c7d3ea617182f89f4f02ac05880329f4b14b47d1c5b109823e862f6870b0e9e1d827cfc1d103a616b27cec3db01713e6e07684009f33063423f46ef8eae1bba7cbc0e702113e5606a836d05a93e4e2f6835f0eba1d7c3534f9183e607b40194f8f88aa17741cb85291f1b10bc7c5c5ed0dc63e263b4875a9f0f143414e82469f0b07541214f838b5e174c25e8f818e961c263af87089eff177422a839708693df62d785b90ba9175e2d785d69ef716bc7bcc5bb0ba93dde5158343143d3dd661f834716793dce2958af09ee314c4159857e9edf177c16d834306653db622885dd08ca0fd42174f6b856614c41304f6983fe08822e8c5af0ba1) (q (ReplayFast.packedGroup 6 0x384328832d06ae0c0c7c28fe10c6237c61e483cb202237c2841c1c7050a42146f4825321064084119508583160a141b49081210636c40948ff91b8d420e31080c70d0b094c01a807c8ae7031c0e382850d0a15ca83dc05f006a37a2342d01b0316031c14283692102185402f907b0d0942060e38fef204241be103823706060cb41ab4685818e40c402f80351b6111ce0408619020211cc34245739bd2094c01a857288e7031c0e382851c1a41bc6f4818b038e014c0378369208606fc6e384810302123c6f78df1079218c404d8fe10de6081c0898472a0df071c706901b1baa0bdc6f450118bf237ca342c101038e186470680810d0a37a2706c0c7050a18e60378253006a18e2342c18b06d24042040c619018e0404040906f2102381c76286851d9d1d7e212813e8d0b410c71e81810ebe071c029828500de08cc342900d0aea3834315475f849e1d7a840c1291c7a40bc762506f810218648378ec520361d7a328c13d0ca208da837c0810c3204048378e06a0773b3c1e58e0d87923b4c2fc8ed0810318640638101038e01bc0c580d1210238340408e1f025239c40c5903b063a0bea706c0d103160da40df81b908c23834068903e9c1b062c06883690372059c0e38285210618547f79021040e08cc181824f1c1a04a40918e4ca107062c06883690372059c0639083006e018a841c0c71c1a00e40315081a102420a81dd03b0249420e3ab906f1c3d406e0638285049e406a840c0d103160da40df81b908c2059c81f907fa0fe093c8378e0ca0ff031c0e38285203608cc7068673203240c230cc1010c3241fc0608d3ca0ff071c1428d3d04a608cc33b862720aa00fc6c7907785ee35b230ccd650c323dae0678d969b370a8c2fd461981a204043ab8d47008235b402487590316071c142806f04661864342867306b2198c10383031b1e365c2ba8d9b05463dac1ab506986e60e3282acd3d20aa351a832c6af0bd9418e0c581b8a0ab00f403e40818102059c126861906b206e2342c2850d0a08ca020c1c7050a093c0208232a09b0f241e5904b9b3217e46cd503f9fb617c2020c1c70ce61974020503b81e20bea3b1cf850c7e1a5a197c2a30171010602081e882031d8c75a81011aee3c5c81d812d065d40ee6bb821f1e2e3b7439f9062a0731b8c217502f862a408e0ca8122a03b0cb41ac835682031d8c75a81011aed0cbe70a812b0583410c72b410182023c5a0d5c1ab07c20b02080c1011c2a410c72b901d049e4192115c0e1025605ec142861520b204fc09e822b065d407614280cb0256419480dc1c5007215ce119904f00bd040602780cb02f6347468d828500de04b406e803700be3ee430a86170c3618741ad90590c523f9432b8689027e04040d383ef08a6119c2178f290dc617e43a18f2b0ae6095415f403f807e07143b4c07d205e08ca3b1c2850ed2377412980c10ec635dc10f8edd1e2e0bdc1b48ddd006a062c70a807d0c4a188431e9021046a0cb48038357014640460dc81bf08c205d2803c303062a395c09486968ec73774060825303161d8c70a803d00fa189480c8d7700be04a478b8e571ff30c5409147639e2e37748328253050a00fc3b14ff18bda1abc1b047698ed21d5c70a8f1701ba0c0c18a8e571aee04a401b86971fcf18ec7f280fe9fbf060c3144fdb809209dc0424f8b80be3f9c34b47699e2e0da43b44f6b85e20d023b4cf170ecf17641954765a046017a3b1c1c5046619cc32e81e88ec31d6c38084868ebf0bdc756475d9ff240c23acc24d01091d5e02381671f151d3e02480848c330a1430c474780a63f7a303c3cd0c0d17fe02a85fe8c830f24320474580aa407239fc0dd207d1cd6035903a8e5b05f4825466782fa199a395c3c72099018e027806280bf013c02f4065809e0192030c04f00c1019e02780668a0f176c28345098bb61422282c5db0a09140e2ed8502886f177421b44338bba10ca217c5dd085d12fe2d884be827b01b409e420780a6081a119c06f046504fe036813e828701b40a1438d80aa0e3203ec06b00f90e2e02a838a872301541c8438f80aa0e3a0a0c06d0281082e029820a8413014c104411b80a2046a08cc0510231045e0288116881b16cc20644118b661042207c5b3081d102e2d9840a846f01bc11b439980e20e62199c5df066510d62ee843488631774218433b8bbe0cea19cc5df06710cde2ef8336866b177c19a44098b66102211ac06f04691c8e1a38f6a898316c426044bb8b6212ea25ec5b109791c5e3a7873e8e171d3c38b46e18e9e1b82348c74f0d211c0e3a7870a8d831d7c3a246b18ebe1b0233ec75f0cf9180e3a386028cbb1d1c32e46378e8e18da314c7570c5117f63ab85fc8d5f1ac435746a18d621a82340c6b10d0119b6358866c8c931ac432447018e061c02375c7030dd51b6638186d88d8b1c0c362471d8e6a1c8a38cc7350e311b0e39a86c28e1b1cd438646098ed21822389c7690e391a8e3b4871287f71a8c1fd47298d461cb237bc6a30ded1b3635186cc8deb1bd439546f38e521bca32bc7290cad0b7e3ac82de8c031d64300465b8eb2196a2f6c7670bd91d6e3b285ec8e8b1d742f647438eb617b23a0c7630bd91cee3b085ec8b3f1d142cf46cf8e86167a345c7410b3d182639d859e87f71b3c1fd42df8d160b7a00ac6090029180e30180148c03) (ReplayFast.packedGroup 6 0x3c5c069836d20c5186613a85f0890b0f2c31443f983320d5a1c3c0d304bf01241388084835706640d54255821203ac17c404186e60e2a01ec03d1e9600f40208f3883570a8c7ce41018952147a020c101038e0a1c0208253007a03046c74041807a3a7c01e8de90c32040401e8d8f008204b40958e1f1ce2065405fc0e7023d010610e817b0196010405180a11ec2019c065806f050e014c0d540418082011c10e9070808334b469783f91c3d00f6020803d1e1e3a747998de50516095475f80bf007e3bbc6c3825f20c10cbe05f861b0cae069422a8f9284bf0cbc39f403f84ae00fa12acf33038e3a741458de51b0e095470e907d018109560c582550252097a12ac3690316095412fcff91cd1095606e80350302176419583031fce045a060c035017a1da201ec04102020a1c06080cb04be3a6c6e781c704a608cc3399019007a38048218e2f1ab6087401a812b00bd00f6065803d04a9097e24283871bc2097c096812b0c7338641add0431cc1097e01a8d211a4608740bd80cb1f72017c1ad86150c2e186c82c86231fca195c03e81a704be11642f686a10c4e38648218e6101c2199c7b7813c8c4f037407f4387850e071c3138035070d189e10e8cff1a020fe46d890431b8e04ac80d9078890b360424286390d36189a3aed0431b611a6e0658287024e34f46a38253007e41da31cc1c7050e18e2242c1c7050e18e43138053050e071c24246598dc61be42434639870e34f2313cd3d1aaa00f48218d46890b038403680cb1a7a094c6cd8232870f032c12ac2530ed10306080804101823a6c6e781c71c1a356a060c101050e014c02086191bc23aec06083691b0208741158e61062a1d9a115c06d0302378401a8f41045618b2080ce9502023c1a020c0411e1e3a747998d87070e3afc19782551ead0cbe096812b1c3a410c7344255818a05ec036828b00a6095410d8eef065e00dc830425580da095401c803720c23bba12ac28b00a6095402f43879d3a01b479982510eae39a470e8181025200dc14580531eae0324197c06104ab185431483c71ea101060208f071d363604143806d043a031c12a8e19208639840c080e10eae3aec839812b00a6070c80280390c2a185c3008ffd1fde046410483871e7d09567a080c71d3601b4143805304aa3aec0bd812d20621854115862884ab031c74d806d050e014c11582511cc20604094875c84a3062c7fc422b878e3cfa0d4c2770be10206809874280833f6c0e38053065e028405d80d10082086410e8d6d1ab6365c6b2808105ee351a040c17b0cb20a14037863904660ab40d28653209a18a2020c32f01a23f6c04080411a1e34446ad8ea120da02ec05080a3038e0a1409690310c2a186c7f790212102195c103860b046608dc1ac85bf04a2095416d83350d36404c3488743061212140be81a880830cbc06880811fb608ac02041ab8c2a186c30e86292102195c3448359035508ae05d81c70c4e410c8088627208602ec80f82f72036393468a8d170456019a82ac047011134ce39485588c4f02846998627025a04ac7fc8dfea07f18a431986150d7a40fa313c17b0176014c142806f0c4e069c1ee8fe88c4f02ec029828500de194c31383df0c5102060408e8aa03f032c0e390549a6734c469983f91c490cbe7ed81c700a60a14037832f043208746b68d5b1b2e012430c817b019e41343188677203d3fae7cf81f4865f3f6c7f5832f1ab641fc836ce01208638bc095901b20d941fe0e38285025a00dc81886150c2e3fbc8108fe5040e182c11982370b7e094416d83350d3603fc34880db06110cbe7f58fdb00820cbc00d80470092047483f812d025637fa197c0cb038e0cbc8219071202304ac808908385ee3932808c285049e00e48085071838e032c3ac9055850a08cc825c6732032019a197c32f025a04ac8178dfea07f018c003838a865f05ec06581c7050a01bc039877d065e407e3ac8232865f014c339900d203218ac818832e9fd73f6c0408d5b1d16062c3ab8e011ff200dc717812901b641c27edc1011d293dae20b811a9c5318a47f54e278d42167a020c1010c320104065817b1b2e071c029828500de413431886770466093c83b4d9b82f619d48068ff50cae18ac09f81a70786109423384811b321d3e0cc847e8c734034826862a865f0f0c71283c90796389c7148199065d01060bd81c7050a01040508d471b2e0374328832d0c7219660938ff91aa918e605080a3019605ec029828500de18e41ab8359034a194c31386290aea0f24825463986060c543b18d548c4f028405182850cb2194c344901f210101060e38285008218e431346859b360d5a31cc1c7050a19cc33182070606351c09390231aa901060e382850082189e119824f049a1d3c6b64041819605ec029828500de19d48068ff50cae18ac6a380dd034e04fc02084671ada36647ed85f90a3a254230cc1010102186410e8219038e189c6b682f720b5189e1428639046619dc3138f6b20a918e61298d3c8c3308746b2821d0432062c068905b06d206e46b6816b207d15ce0b381b888e70b8c1a040818202071c1428619018e020423986391ba111ce0408619020211cc05180c7038e0a142b986851bd2094c01a9011846619cc80c80628d0b420c0c580c7050a0da482190810c421a140c581c700a601bc6f78dc70302))) (q (q (ReplayFast.packedGroup 6 0xb0604b828b038e019401e82c11ab635943b48d5b1b1e365c1458d1d01a6348268ec17b1a39348669e803f20ed34761b382950516071c029806f209a199a68bc0e7208d1da66b2817b1a8e049c69747638b9617ea160c03d012e363c1608d5a8c773a3c01f8dce85830db46cb80d50516071c029806f031606fc14a902f1aaa06042478d990792199a04bc0651aee025c75a812d02563c5c1608e14812f35dc04b80c91e4d025e78b8d77007a019404b8e15070e37741b680d5052a062c0df81b908c217c431d8edd04e60b3231dc295007e0a34795860b8b063e521c3c36d04bf03542b9409782523c5c1288e5680cb025c0328d81028303247a04065812e097c0648ea1012e097c05e80c91bde025c12f80c9018a02ec01e80650c163b3a032c09704be03240a0803d00ca086c1c340658192031476780c9011a02ec7b0836b052a062c840861504a218ec01b80648c7718ec6ff416b82d617c212fcd5b012e050412f803c8ae7062c2b9462784ea0212305c1670ed1097e05d825f1aca12160668d9684bf363c128863b1aa904f638b86e7085d025e0a0803d012e097c09e8f38865f158c2fd413d827a086c7728367052a40b46f08f41076e3cf209ec367052a3a6c6908d23054a121470c90431cc20604070860b1bc200d402f8f8b0c2a185c18190590c4601f409e813f068a14dc196832f06ae062c75d460b9c32410c73080e103020d9c14a902d1dca00e48028f8b0c2a186c1818ffd20b2195c08c813d027e0cb41ab819903163d0c75d8465034d121601b805f0c2e3f943138e9a87bb0b8417c425f9b02025e0a08053007a01bc0e3828b1a2e0a5404b825f1b9e00d474f836707ba3a2c75080610c2a408411b8233065a093468a82cf0b0a38bc752817d09090f766e7803501aa0b341268233209e018212fc097052a097c10d8e8f1d3e0d9c816425f812e3a7c14a828b06ce40b4747900504be18540bc908084bf0a54145806f00a6401430a8629210234b40cc8ea2812f0a5414581c704be05ec0c0860b04360f7404b8ec51bd203541b582cd0d2f0934060409784be05ec0c0860b04360f740c18097052a0a2c0e383670d2e34046e88ed11a2a0304196824d0bf208dc1678ed30cf215c4699469786ce097c0bd81810c16086c1ee8179052a0354166824d1ff2071c14580c11b8d0f761ee8d9a8c17097c0c1817b05161a5c3b18dd11da200d402f86151fde182c2fc8ed309a23b323b1c7630d2f1a5c12f8d1d1b350e1e1c38efe9a3b05ec0bc82950516401430a90810ebb0dac762469784be06040bd8179052a0a2c1b390810c2a401402f8035006e0f743ae8dc687bb0d9c14a902d1c9a0944756425f8516071c029825f07ba37a47b083b71eb506960d28655203201821eec2a51a3a028434b8df11be600d4060806104b2096c30a861b2042195c11b81a5034e177c1ee84591a623e4a34bc367052a01bc31886b70cee1bd431e823704660cb41268d1506ae0b3c18185710d2e15642c28e849be7035481d4df19be237ba68ec367052a01bc16682d5049a08cc806862b018216146f783cb1be51d961e486288ec71d8c14a828b06d6062c840861520f51d8e0e3828b209608cc1268237065a0a541b38d15059a028484083570c2a0c0c02f8763006a371a12fc2951c1a097c30d86570eca086c68e835906ce069476247658516097c30a81c7204208cc1268e691d3a1d9470f4e9d81a6361a74ac057032a02e2734c25f0c2a0a2c0e3902104660934069829506ce0b3212fc0d3052a401468e836704be3bda706c29505160dac0c58e0d0c2a420470ec21b1a3938361b58295200a34726cdc3871ded3476069828b038e01bc029902d059a0b54126858504663bfc68e8f008ecb037401b87649b0f011c0424d17828200f468b8d5a9adb15a42fd4d2d87923a8268bc28b038e345c05080d51aca365c0bd8d2d1a5f35546c790431a2a351c19680dd0ca134b60bd82950516071c037805301c219441968d2d06ae0c0c34b8fab209a026a696c3671b1d345e68b8d55205e363a68ed00d1a370f2c3154d179b1e0d9c07082950516071c03780530c7635946cd82348ccf199c3154235846a0b3268ac195052a0d9c18a83569a2314e4687c55f0a3934060bd81811c7933fe14581c700de014c35b86310cc619dc837473583063d8a31dc18b06d60a5414581c703020384328832d06ae0c0c34b863b0ccf0b348068235849a08ca114c36d1d3d050668d8e951a3a3c1c6bb86671bba00d405e82351d6a05ec67f8f2700c21cd430a861b04b2096c11490590cae04f40a081a701ca11542418f8c99ff3a546bb86671bba08d475a817b017a00d4027806d1e4e018430a861b0c52195c1ee81a6846b00f4783829501aa0dac680803d1e0e199c6ee823506d603546bb8295017a00fc67f8edd02d20b3413985f0846b0dac06a8295046a340614690411e5508d674a8d771c2a02f40c5836b01aa0a5401a82cd049a01f431286210c7a408411a832d06ae401c78b4cff81aa062c1b581bd052a02f401f8edd01aa0b34139905e8ed30dac831469b851a1ada333cd771d2a01b4783803d01a6199c75a817b018a1a6c12f8edc8d370a5402781c51e2e0d9c16682d5049a1a6a333c03d01a6199c0b5829506d6186630c82cc8d3716147958f27051a0f2c3384667807a) (ReplayFast.packedGroup 6 0x150c487882f0a120d1c2c7889b0d2e0e1a19dc3bd0676244c19b86e90e3a141c48785250c7224042f88543088620ba1adc26511e60d6c19b86e90e3a0cec4898547086e243c28386410be1141e19d89130a5e17c4221853d105d110e19b86e90cfe01ac03782630562200221bc07100de149428343bf858a414a19dc33b077b0994479835b88c21f5219dc33706b61ba219bc26511e601b421b833b066e0fac2d185fb0abe243c1de8f7f11c90ef619d826511e610dc19b85a30bf6157c2b183bd0eea01a4038806b00de0ff41df83a108910efe1ff85a30bf6158c2b2844303221a740a8833f077d0cde0368071116e097c19b88e484bf114c12f43378faa09944798437077a01b40378447029a21ec2ac850d066d1a762b28563035e124a328c565017118ee2e881b3a0560d820d7c1b3035e02e22acc33b04ca23cc21b83bd0bd617c431d854111ca20bc22383450ab221ea286c26511e60ef419d869d06b71c742f8852306b50cee286833a886f01b4038846308ee239446a83f5086d143622d88b68677244c13288f3077a01c4037863b11ca11dc297833b089211142d188d50bf6151c286890f0a0e1c843a684211efa2462286c19105460994479877500e201ac03785690be214341dfcde1046e124a19dc913116e0994479847706760efc32885fa877f14bc038806b0b6a170c48c85d10e961ac41df838312021a7e29d85f08677244c487833b07b20a8c2b746978b86174448c433b8bb614bc2d9806d00e201bc2fd85b50b86246434b86a10ba21d2c38f86c10a1218e42ce89010be20cec2a1887b105e0d241a3889a8d2f1d542e846518a1617c231dc06d00e21a5a1dec06d00e2113c22e86c484cb0ef42f3865104ca1a7c37587d500da01c422f86c484cb1c9448083bd0bd20994036806f0a5e14a429b8913121e20bc254855f0a3608f431d47258a660ef2363c23d0a350ef613283bd089e17c2362c8e50d2f097c45b465184ca17c21dec265077a17c231dc33710f50ef6036807100d61f5422f83bd116e2394489825f0dd21b0c1df838309ee24021dec06d00e2117c45b88e504be0ef436186e88c330b242c4426580e201ac291845904ca244c1ad853f0e4a240436283bf070622da2c5c1cf0489099622c85230c3209941dec07100d60ef2132c52300e201bc36182651202150c29d882f121e176c284858b0c761d02132c6c70d02148c035806f0c72243c29e882f04ca190629e882f0c770d141a3887b0692226a31cc07100de0c5a30cc4590a4601c403587250d8a0ef2132c26503ca2002305c5d10b071d3439043bd87c60ef22b9c4850dcd15660a687d4890b1d342e8438780da01c403785fb08c611dc1a5834911ca235442d887b07ea0b6c19d8fc5086d0d6e038806f0a7e14e4480890f062f126428442c187b215ba12fc3ef0869094602986bb20123f8435b800b041108de03980d1017108d626a87190d1508ae1c6905700c505562578518828311840bb410180760e3406ed05700c1030e6e883b71d95025e0fa82e505f5019629d8100807f05440aa80f7088900f601e8065007e3c1c6c080971d7604b409586391e71025e79c8d81012e0504061821b20e5030e04b835b1b023a6c04b838706da03540298295031608ac0dc828f02d23d1430585f0812f360470c812904a2398201fc065007a00fc04b80c5019202f47678def1ec20db41288e810252097c7124097812e356a060c18b037d025e01f84851aca025c01f803d1b1e02ec1b68d97018615cc69e40979aca00fc04b803d1b1e062c6cb80c31a8e03741b6808b01760a2c0e381b9037e0a54230848f0ca20cb41ab83170bf634f41b685f10b0609d4169403f80ca0b0401f80c11d1604b40958e9f1c02410c71740c1807e0b0404b8065018200f2114c195023d030614581c700a601bc14a80c1014205e40ca8199046a04ac7388769045108d614a806f0c323b14114c63106ce08d2060c0c1045202fc14a828b038e014c0378d01046e04ac7408e710ed23a0c1b386310c5219dc36482330c8209342b882ce846f0a5414581c700a601bc30c8ec50c620d9c33b823704660cb412682cf06ae16143b142298182345c14a828b038e014c0378d01045218c433b86f50466093431d812b1ce20d9c2fc82cf0ab23a1231dc1c7051601bc02986310cee08cc12686f5052a3b141b385f9059e3b4c2acc5710ab108a681d812b0bf233fa08ec52f0af5030611480c1023a345407883408c333b3c1e48ed08453387c0968ec48183030471e812d1bfd0306094812b1c0d00fe16080970516019401e803f01823804114818b1d3e03540dc816705ee18ea060c1291d3e0944717403f807a019404b82c10c32035414581c706d6062c0dc816702d200fc06080bf1ce1199e25b85ac818303541b5818b037e0a540c080e10ca237a42f8832d0182123c1ab824d0b960b4c2c185fa807f186406a836b031606e40b382950516071c029806f208600fc0c0866703160dac14a80d5037218640b3828b038e0b3434b8df0846b19dc11a403f9b8e00fc8414cff9d020f2c742473580e605d230cc0d50c320dac0c581b9037e11840ba8d1d052a01cc74a83c308f21cd414a8e1d19fd347673881291c3d186606a836d031606e40df846102ea03541b6818b037e0a540dc84610c311da674083c91d05)) (q (ReplayFast.packedGroup 6 0x212c74c88f308c603e422685ab05f53a662ef8e8b068a115c2d9875b0db201cc03a83ed1b9a066c20580f902de1ef26e6cd230911206e429884b08ca109405580a708fe204c054809d003200a427c84fb0fc60b440fa885710ca07941588ef28fa322c43de45d39dbe174c3de425b85b60d142ef8e991b9a096c2f686a10669174e40d85d31dbe3c243e687c50fa2114c79547d18fa216ec76ac3451da9343e29c8d0e9e130d6c40d85d31dbe01e403b87cd08ba3c9c1168f090f953c9e40d85d31dbe1f3422e844f0bde0b6c2dd83450b5e177c03c80770fa21f143e587d907de147c24a8f889e130e5c79c4f078d9e3c0636c84089dbf22c475f4ed38db21b3a75fc5cf084522b629f85f08ba7174c40d47d180f201dc29585350fb201943e845d386b63afc2d7807900ea174c227845708a21e3c4568f790892112c3a488a908c60fac36e8fbc9d9f0e0c20445d38b760d142d785df0ba53afe1a285af0bbe3a2c3de884708ae1d6c36c87011003115c03980751002066c0b9816f08be3afa400c45700f201cc245848908c63b3c22f884f07de20042044ecf88ae01e4039807502ea112475fc0f91da53ab6360874b0bad375e25785670a41206e1ad881310361ee42dd88b1104e375c1f78ecf08be208a6ebc45700f201cc2e8874b0ea61b4c3808ead0812066c2458801876e0ea46f4435b865220041ad8dd71d7e1ee276ac5df1e653b3e03c807507d60fbc22588229d7f204c2dd88b1104e206c22b85d10e961b4c1b48ead80e601d40b9816f08be03e476e88229baf0d9c6eb4e3580e601dc2a18eac9bef12ec1c188c09baf01cc03b827d04f2148c2f7853d0a8607847678f410ba21d2c38487d91d461f426a5c07300ee0b2475f48ed8bde09f21adc32910020d6c42087bf116221dc7bd874b11da21b2458c07300ea22c2476c6d30b7601cc03a8d4b10e6175407c88ec9a97115c039807508be05d407c88f310e11ed603c80770a5614d4440806510f11dee22e8f26879f0f3c2ad86f50c610d6e19488011cd20d6c78087b51bae0bdc1b480770f7a1dec3e481131bee352c0968e349baf375c0548029041e01dc76a83671e7e3b7a6ebc0a90052083c03c807300ee3d147838dd707563c227a2c07706ce3d0a79fc21d1acd3c0679f832910020d6c11685ef00f201dc03a8f450a3a147c2fc85670b4e113478085bb0b6e21727a2c44f068a177c2d788610b76174e29b85d29e87086c10c8d7e9e7f0ca4400835b068a16bc79f87bd1ef20b6c3a5869906653cfe79f822d0fb13cfe79f8f011e8316ec3de4f018a6e3c0279fc07900ee01d422584490b4e17e429048d98226236279ec5bb1e6716bc2e94f2b8f963c9e03c807508ee1122780c7cb068a177c2d784550ba50d6e039807506b622c623081b502e50d6e1a285df00e601d429b88b11e0223b42ef80f90b5e1d6c39d86d906b53c062d78847204e3de2458c45b08b222c277fc397085d3b4e20583ef109d3b362e08fc6900322243ee880100e601d417b88ed86d205ba400cecd107e3b4c2f7844f08be231447685b307de200476e80f905fe10242d483830996243276ec3ef0815200629b83450bbe2002769c07300ea05cc0da84229da3126411683970a113b3e039807505ee05d2766c07300ee01d413c827f06da17bc0b94ecb87ea3dfa685c4d90b5902062ef807700ea0ce468580809d8b14f42f84ebf8a8209f234ac6950e813aee3a0870d09753ab60f8827e9c4b177c1a28e248afb1d04306857c9d1f16ec16d8e8e9a1f01e403b8d0e9d4b3a9448d8531106d3a96292852b10753a8e24c84bc9d433a84296852712353a86483852512113a7e1af86a91d3b1d342eb4e9b8b763a3e18485d10c221d52745c07900ee14ac29a886100ca215a742c60f081539a601380a7024910de21b873a9cc320042044e57853207541084e4d85263852712c52b045a1d0c809833283b7076c0ee85ac9c3f16b40ee83409c3b3db423286e50df6122270cc06f050a18c270ac1cd042138360708d009c0f086c700c1c303d109ae069826b010937fe0c8833f02a137ce06a818b017137c606a8def831a02e26f0c29104d237760e782429ba300bc0844dcf8a5a24026cdc4991f0536662608d979f0217426c0c499097d35961d583a91b59356e2d78d479ef60d1c8134d3d868e0acc7c94d338af634c6306875081bb03741c54d2f873e1482186c0d11b650c161828593061919e639486789a5b0a541ab4d238e021d6a690c29f041d347607a81589a0301448014cff896224662e685ac9227063c0778124921f064419f829b06ad0b5e19f865e859f0b5c05182ce9203125c25e48f387da102a472c6a30e0d17962f485e50bc6125c80748d581d2054245bc32906dd226e29c85f090f71c0c390485b8e8218342bf482f8b52132a400c6d90eb518e629386388fab053423947758da61c2425d859b08111da60f882fe8e4b0b8c17f46fd8e821c7428446c5847a0d0234bc4a90a31190622f8565829a111a2accfb30ba1143636c87530ba1141e036807104be0fbc221c6e7086f1b5420543bd8e9617421c3c6fb0dfa1b4c1adc74d081616442e8433b895a12ac019433788ba17c2132c3bd0be20cec2f483370dd21c7413289010c7219044874265867617a41ad83370dd21c74373874d04ca23cc038806f0a76) (ReplayFast.packedGroup 6 0x3c6405780ad013e06fc16a87e31e9a08743be47ef8a8607c441782f88fcf016402b82e106411f8e02b8e731b2204ac76347dd9b1a1f6610e8f488d731b7437c40078c361ae41c5800700c11f4614387468bff17fc10447cd83023f2a3e5cfc906c1063e0c7811e8f930a3c10447c5816a02940df47bf885a050a3dec37b0b591ed6145820a8f4b068c3ccc1b30bad1e260b9814101d205623bfc3d90a220dec1d0475d88aa116c64545938b6e16e42dd85b5176a330c3ae8cb108ee17ec1a583510a8e159c6268c07198e0d0c2c9845b18fd164e22e85af0a52164c2c6858f0bda1d0c3508713066a140c09b839308911d762db85b9198616ec5da85930b2216342d7875d189a0d4460383430f12118c2fc877f095e11543cc85230bda1d0c35086e3066610bc11383930a411e6625785930b22055428d8393044e10bc7e283328f1316d42fd85470ace11543c4478f835e0f023c4ccc70b1a163c1cb85290e821c74281477f9f1e331a3b6c71d0dd11d761a58bb48d8701641088029017117963a58709097514762b084d78b9217ea213c49909750f06230849284b716c412d8fa30d820974397857e86b717bc187c1731b0e05c212dc7410d860f0212cc549093a140a034c259007a0c3c034825b00e601dc291852d04fe07c43fe425b86b61d7403487e3100616fc12c82db007a096c40185df0b62125c21087f30ff21fbc22b83ed1f121b3c2f286d903c223cc07c830080d300f412c830f00d22174213885709ae125c29684bb0706211a26bc35b0eba01a438786d90e021084423885310021ef2213ce35007901a603c8e6906b6109c3d280a90052083c034807311ae044c6e083ab1ce5109e01e8e3506b600f412c875d061e02a4014820f1cd2352c05580a909ae15bc0ff807900ee1084213851d00d23c147298f1d0a02236228ec7990f1e0f8c1c18f1e882b1054388442780f201cc3d088d1084e01a226bc1ff0b7e01e403980770a7a147c13e827f0a3a125415281e10a8e135438d84158cda0882187c5df1a9601e403b88651012245416d81ff0b7e38d448485b1061e125c29e851d0a8e08d446e83ed11810c3e6a58909122a246c24e8ea1061e1c1c6fb430f922a246c24e89090b6216fc40481ff0d1a1a8c30484d7061e105446e475d807a352c71a84fc879f1c0c398425b9c6a1ff212cc03d1c6a21e4734835b10821e2443683831cda044c43840699ce23c5c6c7905b02561d7201ec03d0efe2224034835b108216ec73485d104b616ec2d788150f6a01dc03a874b0e921a3412c86c10bba16642ed8d1f1a063434183828b038e0604070905c84b3221440a80a9013a01cc03b87e705a20ac46f182591e5d096e1e7825b10ed0f3e22b886c80d30d6c01e8815108239a40548073003200a410787e70f7e07ec0ff887d09d221e40fa81e51ad6374c05e8e4700ea3a3403c8ef710fa15c43b68069030215841e78efc8f7f01e43dccf171e320ea4789477f807a2054420835b003200a442584f310fa1dfc279887d102a02ac054809d00f201dc44287e705a21ee415881ff1e1e019478188810ade140478847b990f2221440a80a9013a006401487e705a207d415881e503fe3b5a3bfc4f510f207d43f381e503fe3b622e9c6d108571b7420d425b91621efa01ec03d0842096a213c1130f59096e01e88b10ba61f720b7c5bf093a3e2201ec35b0ba600f441f88ff02de248c27b880d118a20fc00c8029121a07d41c181e51de905be462807900ee0f8c0b7891f00ca24341c18f5c82df08b479d408183ca130201ec77f007a02042ef881f119a22a41a2853708ae16cc039807502de37341f7819b1192117c0b9416f88ae16cc03980751b9a1d6c0cd86d902de025e07c840a81031dfc3e4403d8efe118c01e884f0f9100f63e8835b007a020403c8077004e006408487d900ca025c18040818f961ee416d87cd0f8a11442d98e24807b0d6c42587d100ee10ac227842710363a9401e80811046238c474822d07c63cea040c0790102209c41d83e3072e3d82040c2db00f201dc1168f39045a0d142168080807b01e4039807700ea20dc45e88e7007a16cc216825a903710ac1ad85c308c6006401484f503ea17ec2c2836f02d20c023cac5291da1109e21585ef0efe212c3e8807900ee01d427f80650a3a147c01e84d9103e14dc213442b8efe170c23187d100f201dc2f885231036370c3ca80650bf6159c213c2db0bbe207c46488d711a20d1421584270b7e125c2d88f889b8716042fd47958be202ac05487950ade17ea40dc5f1109602ac054807900ee01d401e84ff0b8617ec2c0856f0f2b13ac2a2477f90961f4473480ab015201e4039807700ea206c3bf8463109e1e542e185fb022613ec279856f09fe1eb401e484f80f201d422f84488f5b1eb46e483a91b851eb61d583af1cf51e0e14586288eff206c1ad884b0fa239a405580a70b863a2c23f85fb00e637b405580a900f201dc03a84f909f613cc2b784ff007a213c2ef87830f1e1e643d6877f0f420d1422b83af03ca3e92745c079003200a403a845f089616ac17c84f903e91e563ca84650f31213e0898e7490370d6c40d484b815200a4107481b8152029c04e84fb03760b441b748139f5a23ca3e8c5d30bbe0d6c03c807510d2204c1a28e8b0fa2214c40d884f108e16cc22b875b0db2)))) (q (q (q (ReplayFast.packedGroup 6 0x12b425590aca17b17742ed8c88a17716ec2db8ba2a1730ac413050b7855a0d7a85ac3ed1cc1097e229825ea16701d401490808cdf19bc2328658a1630e8c1eb83d9207942be24e85490a0942a6854818b02e142b6176803302924202176c2ed05de00ca39ac0750e69077e25681de971716ec2dc8b8aa15706fc0b950a982e205d406881bea14f17742ed8cdaa14b11947c750a38bba176c5dd50a18522091284fc5b90b762eb284ec0b708fd426e3a186e31efd426623286591ed94236294908ca11f423c295852516e5425e294853716e142562958525160d424e09b8f7ea0af177482b50918b6e16ec5e8508f99ee14c45b8508d8a5e14dc5b7508b8dce1b847de50898dc21b9a843d0870a6214b45b1508799da14d45b750858b9a420e25985ac9a470d1c691508186820a6c122507f9e3208746c8507d855a2b6a83dc45914a1321e22a8c86a0f3323c59a8ef5156941de1fa8b308c33150430c5073946211445194d978a4e365c21350718a6a1b02830c45320c141be2138f019e021c3a836c3ef20c70fb465950618706097a82fc53307063982524c45308ae292282ec7030d51416e09b82270681415e1f78e60a0a70e0c3ba504f83ca3e0a826c3470eb53c9e16c83409e1f17bc787856507b23c9a825c227062d403e807870ea08f1a8c3a45045892e16dc7c14d238346348a821c6af206939862d98e60a0831b6c324812ea07b170c2fd503b80920222784c45f1e111ef61bc87bca0631c0c750502f8a6614dc5b1502b87d6102a813c45b08b228ca80fc0490105406e152827aa02308641af500f8db21042803c3ff029e111a801c3831ff314cc2f246fd8a521bf27f3c13708653f6e1f788dc9f97176c24c85271f933e8425e45c58b8a139a7e3c55909113f1638e83169f8740f42e843178a4e0c5a46ec5db093a16dc46e4fb98b92129c2734fb38db21c3a7d6c5c909cd182e2db860b04b13e960f084ca9d3b3db47e18f388e43142474e87209f47125c2968eba9f3b1c7c39785788dfb127437e4f959f3616b212fc3ef04be3f0c2044f8d8d5e0d7a7bcc023015e092a713c49d1c4d1c5e38b87210a1106ce0d98f7a8673167419c46fd8bb61bf27b1c52519e13d462dc84849e97075414c824a837b061c0de4f458bb6149c24c86fc9e8333dc2968cee910b0c0c442478988c21e226fbc3d91bed001e06480068c0f03243034ea18a4e3a82746c5b91d19370e29e8dc28f07014c3c147bf83061efa703c0391c0d37ce14a8df28e8b0a343a2473f825a1cfa78fc45f1e3d3cfe14b90449e77062408f4d818a4e36020c7c0ef031d096629282589e73115c479450788a6141a34bc53b0d2d192e14c864a9e5f143c1378f2b9e063cac042456587460e8401883790aca0922795c01d003e091405b83a09e4f17bc2fd85a3067e111a115c4d104553c7e0a684489e1f17bc784c14d088e16ac1a04f0381460294122803107413bf61f184868c1f183c7be4ef7836a0f0277ac1e50a6a2402779c29304293ba60e682129dbf14b425d4edb8afe34c42eb4ed18b560c82764c61500c117fe1ec829d0a2a15ba115c22b0bfd1ed60e387b49d4b28541a18a229d430e0c6c04e998a5e14a42998cec9d1b0fb420e4e8b93820e0c4d04e71868209a47d74e198706328a1e7c3cf0af538364fa838313d938160e781f49bf712cc0194df78a2a0e823b1c76306ad37b6166854105a9374e06a81b9037e0b3416a8dcd88c2238a6e1c23d04f5363e29984ba8bcb16dc24b85e50ba1361e2998f828f9313443e44d4b88a60fbc2044d239a46122a33bc2310cee386268fc303121d1ab624587010d5919760c284170231189612e8d1f0c4a19747034d1f84ba01f2686c3690e4a0d5a663c2b3068e0d923c1c06f038e1802310c7830c41247e3a885d092371d442eb491582ba020a488c22d1edd243620b87f09213071c3a348ff91b6223c159881c91d302bc04f82d491cf114c76e48e38a8217c20e5c1cb0392182246ec5d10c121d2246cc4990a4e12f246bc49709752346056809f037d2336736812b1d8123160588025115123060c08e0c915314e41d048858bb202bc04f805909f613cc3c5877d0f560b5440682b71e1521de08981ff1ca5211e22b84888ba717041f685d3081908ae00980050455020629a80808fe7211c3f9879709f60f8c3d548479096211a411c05710450e161c28600908f1fcc43b84fb09e6211c1f18836908f211c403427185a209c41db8dc09103043c0858fec90fb1854359838a90ef176402c8d7100b217643f980571ca602b404f8059025604a47898eb11c2206ec438c167076e3762432c5430be1217640d877c90a7401430a82050c51212e2e383250fcd211e43181ff122104061b98100908301646ba8edb043e3c3241bc85111e207fc3fb480d8efa20343c248238c7e208c6a28057104f049c6a7482380ae358c31fc63f025604b46fd463f9c0a04a471b411b841618fc08d481f82563b2240dc7f703461fa240acd931cea04a471146b98d723ef23f9c5d90fe520360ff87a2901309a4166480388be17c23f9c0b1015e02b404f805900ae13ec3f98f5d1eca39cc78c8d91069611fc3fe821d04363d3477c82d104e209cc6f585f108720ebc7b0480180ae39bc6c6812b1d851ff63be87f102261f823fcc21d04363ba23f9cd9100b2) (ReplayFast.packedGroup 6 0x2a8c1cb825b0d4a1be44c2899513420f8c3374985934e0f8c4c28f751fa1269e84c848b034630ca219c5b11f95096e37187130865030e17185450be22d0c0b182fb06520b3c17f81e102be117c2278e990186096c66c8c5515aa26bc5a983e303460adc6898d2a84b717744d383e30bba096c2ee85b30afa2d8c6918c668afb0e0c6a58fb30981030e2d982e30a8a17c45a1816305fe078417d832908be113c74c85db01861b842be89aa8dc3176c2d983831d421c3c38686d90e8210241f690d48afb2b445a7904318a505961c1906e818716cc17185450be22d0c0b182fb06a20ca40b2815f026e117c858844f1d320fbc7bf83970dce1b9412f86e10df60e0c0618b61138215f44af4b6183462d82061c0c309152d8662390d117212d0e2a285f108be0b8c2e18b23a1023ebc1a0803103b63e6c17f4aa3993630f459d899f15462aea4cbcc85166630d45598997154716c4821425b937e263c4b18383068e096a4c9c2e30652436a4c2c2cf187e2c7c5c4898518660f8c4c981131cd526c62d9840b0da21b6436e895b12ba2bfc7de8b428acb117c22485651e563c0c05a90aa9313118c20d4387870e05341718faf1f521764211498788be0534787844892b7176c295904c92b316bc75647058c1a1aaa35ccc970b5e3e4a1c3c4f7070d1ab62a384ad88c640f21c3c349070e333c256908d215a1ab45ae8c5f068e3ccc2dd835117891ab61c38ccf095a423485686ad166a325435c8c368d5b0e1c66784ad211a42b43568b4d19a2314435cc5af1a791ab61cb90ad095a0e1c66786ad211a1ae4276860b16b51ae666785af219643841cb860b09da3172356c5af05c642345af8c61068e1d0c37190bf026e0d447d78bc705fe16ec8724387869212b484683870d5a1ae462a83e310b62b5235cc6b916560f8c42d8a748d731ae486e8aaa8d7317742d790ad068e351c39d8351090a16e45d946ad8b5e42348568cd916de31bc2ee8d4706a22f5a1c3c4ad211a42b42ed86ad070e0f8c35c8b2310b629ba35cc3e318ae1ae486e8aa2870f1ab4256908d215a0e1c1f18705163e29ac42dc2b71db51c164c9870521ba2a7a382c3e30bb61ae62d7885a870f1ab425690ad0d720e5c1f1835121322c841cb83e321320b8c4ac85cf03460cac24582fb01f20e1a35cc4ad0d5a42b484686b90e0a43744a14705a15a42341f184ad0bb616bc84546b98b5e43747c746ad8bb612b42d7908d215a26c42ed84ad0b5e423485686ad1eea0e5c3a186e31eda31fa356d0ad072e1ab44b28b2d034638745a446ad8d5a2644856908d095a176c2d78d4706a225ca356d08d215a0d4485244ad869212b427c8ccf211a42b46748b61192e318c2d98d3c895b42b435c84ad19b62d4c66c90d907c626bc56a8c5503461ab481a44ad8692176c35c908d215a12b45ab8c8d19ba31641f185b3211512b684690ad059e261c2568b331566265c6258c34895b16cc856908d130e12b44c48d3d12b512b6856908d130e0f8c2568b230e0a29ba256d0ad211a0b8c4c383e3059e0d442e190d72166315c6958891171a12b42d68c43022639ac0798120930f26c42d98c8a8d7342b44c383490d7134ae2d98d228d7317748468351059e269c35c8b3b1576267c61e8c4b93260f8c69546b987c616cc2ee908d0d72258c69e898e8d73423435c8b2b14ea1c160d182b709161c1435783628d730fbc2d985dd1a462e5462584650d72121a4d3cca516de31bc4e58af10b66410a4c3c349134e261c8328b3f163e42c41678f5714d541964c389a7215a41944d185dd211a42c44c282cf13260e5c1a38d291f2541964c389a70bba42b48328c4105660f8c620908d157e0b3c695cd2b2085419684690ad21620b3c4c985dd072e0f8c69490991a4630ca4c9c2b305622a7a4c3c9a7215a41944c3839707c642644ac4987a0ca269c856898713260f8c2d985dd211a422e159885a930f0fbc2d9908d215a15f62ee839707c6196484c8463130e40f42a3857ca0cb269c85684f920ca0e5c1f190991695419684690650b6617741f18d23155d41962d985dd211a410c1cb83e32132313a7abc2b71ead3e3e2ee839707c642646918aa09eaf0e5c1f18f56934f177484690ad134e32a459e8c3f1eea42c41cb89a1059e2af40d182ad206a34a483249a787de0d444d38965160e0e5c8458b48934f0d441f785b3211a42947c78465134d42961f785b321c62ab456583472149438e1f785dd072e438c5cb8c4d2117119484550e3855a438a873c5d91f5134c6698857ea1cb03e42ea457d85660d1c2be4c5785660ac455149b196aa2b5c4d8904318ad438e2d990e1868e3e4a32cc4510cb210ba821c3470346410c2f650df87ae0e8a7c7c9911f1e259286ec3e305623b6a86dcfaf05f1216e1a3885aa1b30b8c19482f905f63ebc26481630be13e3e1a38f8ea1af041c0f982fea1ab310c1a38b40a117422c7b647378e021cda869c3f521a311947de4433872e3dfc219859b08c6140c2a3903ca19f0acc2bd50cd88b6324a865c2b305622a92864c3d70741431e07c90c0a143151c2fd41c5838a180c33982309e4f073c85046fd893a1bf430482271e4d3f9e2318fe6a15b116c85650c588c61472861c50d1a9543060b8817501a2021285fc3ef1efd333e2ee85db199d42b622c8455190524662538918895b)) (q (ReplayFast.packedGroup 6 0x158c328450d8a1a23ca827c1b5141941361a7834d0171412e23b8492a08714a42978cf6814f01d403980a6a073115422d8c349a9b04b40938d4ca063193430b44e589ca16b2817c1b5028140a60c381589fcf09fc14082c504951c4e0f987129ddf05dc0b981051ddd35161708cfe904f08b4130463f8c7e358c4138d449ddf01d40194ee588b6116464b4dd59baa3bbc1298ee4814f027405390aa9fb7116c5464fd1813a02a416649b1829626c27dec0b71f793f2e14882429f7b02941664fbb85c60bea7d3c3451e653e3e0c8815889570e9425584ca9f1b2ad40ff8c909f030de41cf422984520c827bfc347216d3dd614f82109183105c4604f7182b205c2712c4571c493d5e22f83ff02963d5c864844a9eaf117c6a384470742052c7d34e619a26418c64647139f223b2c38942e98b9a0ba42d64713820a0bea282c7130a0935ae0d190348ff339846b587f91db13d161908f2b81e616b2787c2db0b5e3f6a786c10500653b2e17282e700650ba61748f0c91bb16bc46e4e619d963982786c2eb00653c0e78684171ca13b3e18082ff05c20caa765c21f043235c20d9c34303653a8e0f882809cc33c2c3fc8d829c930fb45fe40eb81d603b42d64d4788be1112670c5d91eb92e8e0d780b900fe1e224d8c3ff088d26be2978f32932f0a5c16a49938c823c7c4c3c3fd074125760a6844a92b71264281474187de0fb4658425f8692097a36fc3ed1581097e171825e8d4b116c82b425f930e1b7c67080c308c20d442f8852313261d0412f895b132e114c1a386a492b72d4c22d89b084bf097c23085f10a46257422d895a92bb2bf41c18e6092b716c41a3895d12b51d0606184610be2148c1a88ce10b6242f43a08b3b1c92351c5d2474188c217c429189af174611543a04ba395f60e5c7bd874b0dca1c7c18b82270682348c84947418b620d1c6a3895b0e761d04375874d0e3a0e5c7e983171746089c28e8fe7068126be5998b9d0b76312c559499386a2338475189af01860d44670825f08b611842f8852313253a8e61a8c3d171216ec1de83970dca1c7c18b8227068230cc09b8eca9cc316ec6cb4987818611844c34e4988aa322270fc32b05f137ee1f783ed18851bf60f287228dbf0b8c37e438788ee190204bc45307da17040898387083604dc36f81710da6025a340c68104cd333e0618ccd88c217c237ecce10dfa387c591c45508b63232567c4d1060926167f18dce8dfb0d243378ce1159e170c4c28d131bf633842e190a70b9216d42d88ccf04be31046518347072e33343a181370df926162e18984959f2b3c70f8b231bf72cfc12f8b7096472b3c70f8d130bba19bc5918ccf994e37ec6384b23959e387c3378ce10b62097c6898c41068e333c5914acf8cde338470f8985959e429c64689851965387e21080c292bb1b644ae4dfb87060d1c730469d88c21a742fd4d2387de41da689c3ef07ea3202670c0c308c211dc78f8f0f0be1333e09b8ccd8bb6115484d4cb9896237ea62dd085006531462dd8c4b8932149c8274c45923612f25c6c46321412d362938d9a959f31641a38b56936f19f43534997932e2c1248dc70d123526c629a85b117763dec6a3874b0b2e1b4c76749af98aa2e544cbc5bb0706430a4aec38312ba344c2084993971a16ec4c5c5d120a61d2a4c3c5450be11c4638885d68cef0a1433b495d8b62176c4cb47119f023a8a370c7090da63a8c689840a870f17041c340c38186108a336c32b1f510e1e08989af08610bbe388866d1ed1096e81c870681870d241a8825b01860e1c5e08c8f04b6030c1c38b5918b633843708ccd20fa0bba370c0c3070e096c67085db0b662d6462d83470a56116c3a186dd08be17c44c38463196a0fb42e08fbb13650bbe1a3852b0bb616cc2298f9284b70d2412d80c318be2d741a385350b62324c866838315be079415682ef199e3e4a177c351178a26dc171814d1f5e32e417781131c910f3e29382b7079e3a8a36acf8d0e21096e1a4825a8acb1b4c479425b8aca030c17190ad0daa096c12f8b4c84b7149c4ae834704b6149c56781e50dc1257612f8c508dab42b42938c831c3e096a2b2c14d132615922e9c7031b9d15962b2814d0a4e030c36a845b166a30dc2e982e30d4e0d0433e8227156a079469146d58aca149c2ed85b101861b0435385d30bb616c4293873b0daa117c2e1814d05c642a462580f92055174e59a8c3706be0ab455a4565829a030c1718faf1f520c9470f85d30aca2e3c1a38afe8ba7262c1a3895c8acb05342e18c4b07d6117c85480f9068217ac061856508c626c462283830226174a70fcb35068e30da70ec13702e10bbe4898121005a0bbc8404d2b892e1cf2691c2ad04c1344e07c902899b3421c292852b0a4e2d92630c0f911e5315e24c85049897387c84046818d021c4239cc7390afd1c161a382b31ee21c141af4b61856e2dba5a1c49d0b7e1524551c1ff09a926be844841a88ff0f5c23f476d8eda140a4d3c031080105160a2840e932f40c439d425b8b620e5c2ee87431e8a416c12d425f872e0e0c6a5825f0dae04dc38e904b0681265624b8b68930b0e0c85a46a58706415a337c529205d030e1c384fb0185058e5d0899b022631e20a2c6d70e1a109a061c2e306a2151474c85f1089e117c5a18137029205140b1812505f60ca406190bd132e) (ReplayFast.packedGroup 6 0x404c7b74d379a7235a469b824f1a7535a612982571ad1359e6b785011af911ce03b807508e534e669c8d6704ba35fa841c5c9210538de2ec8e36a137285c2298a14a13301dc03c8064a12708f46e1827f01a6020a848c5db0a4a3cca34ac5af0d2909067d48fbb00960902845c52d0af542260648100860b0c1438dc6110e350fee4dd89b4802b0fec00a4fe39fc612ea75dc4971d75421e06480dca10b14f4257851a848308f412081f4954716fc5514d858a92361412c501b86863dbc1af8227203541f615b90778bbe0d0c7c950738706109a838c1e511b13d167a28228a0cb0de421e83a6a09f07847d44827868a209a4ddd04f09e626ea827c4ed136626641c1845b209e26942dc87750779418e18e8124863716b427381d90635416e11d834086370a7c18d820e9237079448d88d8a09f13b429989b2a0030b9417c4fd9809e014402a8d529f8f013c063828501353b6e76d821f05793ee62dc84651f69096e22983ef09320e0c6c7839704b53bfe1fa8efe9f4b03a4076844684570f4c11540bd817a018a7cec5bf1ed707fc2f246138c263dba76dc0391db53d5601c80609ea7038408c4f5181c204fa7a7c1db04853d0e0ea84df04211a1e0ed865e857b1a1c15e4efd89b616b276dc21f00bd3af61bb83cd07190cd616d83349a9b065c09148f191e235346a14e8580de0a1412786828533075414c820e9ccf0034009874687ab0f541e5848691df14ec4774d9b80a2014c1854d9988ba11dc22342a1854208526c3c3d7073d36161d485789a370e742224c5786463f3a5d9c32307b9153e24c870d0e3a153c25e45039f3a140a0c3c18702a129260ae818702a2008411b462d809e18b247ecfbb0cbd23e61e6837707150776123824303ba146247ac1851ed523c6096812b1bf123be254851a91a3157c28d48cb89e620da457c0c700c5224e7f0820a90ff0b543fc48758b4617dc32043f781b60fdc20d4205840a135240fce75103e364a428c5df0bb621fa420c4591df920de05880af0a7a15042b74825892e361a3fbc7531fa5142e05880af0a1615ba0d2c0c503491e5e22b8fc68f07016478a84171e35078e16c860881c71fdc07181e309f623f23b9ce850ba11b1e20b80068bcb0b6c183459d8a4e1c2438f89010a9f153c52441e381c613dc477853303c623c42f28383115d153e0f0822704f507f622f808283c713c4071411d8b9a1f9a071c1fd11de0474071854711f2137427988fd03c621443f383231766224a0f1c8f9023a13cc47e81fd11de14b407185470b7617443a587510e1218342bd879703c6153c24dc2a503c2086442041e391f2038c2a3852d0b7617443a8860d0af215ec3a5871f023a1dcc1e381e30ace23d41d4895a83c70aa415c85bb0ba21d24346874b0e1214b46cc84bb03c6079c10c859d09361f34185454f91b2159c47a41fd89da047608e88fd03fa13e447741fd91e2047447e88f901c602c4057884b10a216fc41b856f0a8e027c24b84d50e2a1c6c38486111b9e3bd418381e1104a0b6416d82f910ea0ca416a8dc2823b23e447880e30a8e16dc2e887510c1a07f444982b7023907f607188f10b6e17443a887190a8e0d2c41b84d50e921a34428859d06161e5c42881131195038e46881fd01c623c42db85d10e921a341a58851106e0c1c16d834910e912b629e86c681c723e402c84ed11de14b42d781fd0ee601347d6834b092a16a4257885111ea16ec1a485db0ba23e0c6cb88751ef21d2c3a8874903c2079c16d860d0d1a0be4183873d1d360da41b3821903f6086c7a1837501c6358476d857b0f0605f40668d1a83fb01640fe8fb911de23e427988fd1b36315c42841fd91f2224c04f80af05aa1dcc478854f095a23f42db85d10ea218340fe454f8a9e234647e84ad895a1fca2a7c8f111f2027c05782d500b2224c15b8f110a9223d447c889311e216dc2e887510c1a19ac04f80af05aa0adc3b98f5111de12a429d81fd1f4a08820fec2b700ae01340fe90011b0a399c7aa88d10a9e3d4c75e8f4f019205f4095803b1fb14006268811c9ea3173c25c84fc9b3723e404f80af05aa12e42e78d9b11ea13f402c84af1f59366e2dd83030a5a173c02c8d9b03c20cac3fc4c578bae1d541a8834b0d5e21d444982b717770d0c1af4bb38a5a175c15b8d3292b7149c4ad495d88be2572524c52718ad26c65249072884f149c213488188be26c2312c0bd0c49214e02988528f9b0144440416f8bb605ba396c05120011b9e0bd87cc81bb00ec03040078256001c7d5872d0022000c06e463b8b6241c2161c2c7058602e2242cf510bd618ec8258bbb08422f6450684610782118c5d985b907ea2e9424286e7086204dc82d4f51a09e3d4282dc17101f2183e307840a9ea318ec8258bbb1766428c2108bd90b5e17c42918f5120af115439d504b88ba412a827c461141934c6394855c90c334c42e8465185ce0bea31dc63b08422f6231dca0d20ae2f5c328848f0bf60a8c8278b950a8e066c430885f035e15b45e88fd30c761d442f4860d0af60adc5435057891e1944430885f0bf60cbc15181af141918ee848863a8ca3413c5ca84910b922f442e18bd90ca22f5c4718b0503363f4c3aa86af206a2a1a328c5c317b2413c5ca85c917a216d4248819b0ba21d543578cc7160a17c42918543179617941c18ba48ac7))) (q (q (ReplayFast.packedGroup 6 0x34d416a80a51b660e9c1e28db0841736bc1e980931b3a0604046806d00a218cc35e86311fc20bac6d284d104150e366d783d305d6369426880931b3a06040368051011a0c0c17683198c6218cc7f086bd0417082c009838c85d700b414f81aba162083a0bcc295053636a46d390f5043a2422079c063000a081a04dc1bf1b41024e049809b054636da04dc09301360a546d4409b8136369401680f101e636ac18c821309c23bf204dd0a701360f2c6d9409b80a643d404d809301de367c036808d0c623f8414d8da7038e1f246d7409b812602dc05180ef1b3e0084013818302f636d46d081ab1be60a7c6db8d351b5236946d790a31b65024e1758db70136009c01090ef02f202e40498da5011a36bc05d822b1a69026e6d78027004243bc0bc80b90176024c6d2805301de367c036808d01b200bc1758db709a2429c1e98da91be634d46d08db302f636ac04d86310c0e34547fa86f51b620cb40a184250aba13fc1d342eb805e03bc07880f302f2009c01090ef0172024c6d284dd077e02ec0298d9f00da023406c85f50b5a17e46da818301363fd417590db1b610bae0c1842d027d05e60498da501de03c4176817905d6429c6d48dab06823452175cdaf0126369417681791b4e0f0c02980ef1b3e01b404680d909c636dc1ed83d91b6a36c40c1842d05d6026a271c1c7078603bc6cf808d0f92134433489090d7a060c2718db506ee0b1e1eb8db082f30b1c0bc8daa858f0f0c05280931b4a014c0778d9f00da03c4046809b0c621adc3198ff51fc21bd480486bf058e36dc6d784d109c6004c3e490a71b52139427f85570ae2433416a44e5805a42cc12244e387860e32163c3c301b200b41ed83d91b5e36d46d8842d0f7e0ddc16343bf877e36d41e88dae877f36bc1df83cd1b610efe1df855f21910efe2b783998a2217cc2d642eda1e636ca175cff5027d024e85a8092858f0e6419690ea812700b4107408d811a0a0c016820f21620232048c4e309c90236046828301b200bc00d8021004e00b48778da5051e0a1c1458db71b52369c0488df31b4234d4049832d05da0cfc6cf82c7048a39c41df8da30bf215bc6da84dd01e60ffc6ce83a7025636c480290310f7d0b1e6d2828b1b4e0a3c6db85151b6235946d940939b4a0a1c6d490ef004e0a0c0488d35004237cc6d080b91b660a2c6d3828f1b6e0264046802d0496197c163835705d617e42898db501e636743638dae812336941478db707b236c46d7837707b636d41458da7050e36a40498091050603640168569048a092c134832d067e368c6cf81c30f7e193c30180391a69144e2fa85130b59438681e832aa1b714441d04179862a05e22b1c2970ac60d2c16a5083a1de047a6e9c3d309a20e32457c21d115d1d161e390f3020204ac6d58d9d062a3532302c60502fe3684866829521de374a302d0f307a60154146806f013618a43198fab0c2a1af486d860509a236947268ef31b460c0c01c806321c2367420b801111e91816037828d07a6436c02a90f30c623f8431986bd21de18148418d9d21c236943a28122a1b7015487986311fc218cc35e90ef099a1cac84180131b3a048c181820b21b50c9e26690f91b4a0a4c77982d505a23cdc2a184fd064e36aa87cc4d11a151ed67f087b4a1df43bc6d750f3819234d2877d0ef21f2105c87950f99b66062c6d083c7019a001c69a46138686184a87bc1db049543d60638d34a1e706646da50ef832a3672841c417071d4196181820e83af0324316411583aa369c03781cd1b463674879829f082e36d40cc81c1099a43bc87a81d71b6204546d941d7814a07540eb84b30062420c21e8d2f20c943d66d18d9d082e36d40e08029004602e41eb8db31b6234d408ac37700aa00e41e286070d6a045430050efa1de36ba879c1d51b4e07346d1802900460a346db8f55035636d420b8dae9eab0a147aa8da8a1e30a646d350e18526393410a90e11b45046e004800b023543be20b90e38bf236d2795c0f11e553d566d990e31b5e03546d08d35025605f4037804f1b6602ec00384171eaa36d430a8629051a342a80ecd0b1b693b6e142824f1db6407411850ed882e432a875c4ff049543a62b882cea1c70f1c6d750e18436436e6d583191b4943666d583191b3943562ba8d0a9e870a0c14282870512369c6d28f431b6d244e0c2818312263672868cda9043e033c14485751cae0afc1278da68e4f1c9c6db50cd86ce36aa865c1251b39430e0c58dd2a16f032403150b5863236aa33cc28d046619e42ab50b384d20bfa858c3131b5524260378908a1570c0c854cda7121e367a853c21d1a69429669a90a3819e0a3c10e822a8e4f0f1c851872720120e341b98daca1470a242ba83c70ab505e60bc81229227244c6cf4d0b8bf236da26ec4dd1a1501fe03f81769b17176c6c550a185f23f3c80bc04b0211391606290169b7f391412b824f1b7d39166dc82531c893f0661a8eff1865362e2ee85df181d23364668d8a9c333864675432f88f20cba7b7c38307da05123a2c3030e893cde72b8e4d04fd0046008838a9aff3c647588f1b1ca63c546b883c90d8d35f60c8834088870fbc221842e9adf03d40a84d6987c6122a69ec345045a0acc30948279ef63f047b7476d872e14a43b6842e8cf708b42a48f368a0b209c11685050cf534ee2988d3c9a73) (ReplayFast.packedGroup 6 0x3684186815f0c2a05e20afcd35011a36740798dab025636841b480dd00ea02ec027800d1fde082c31480930302081c7c28d9f0382369c6ff82d702be09b42f8420b80de01b40058da71b3e347c10340f3811a367469a80f306b2085c30d820b0cae08ae6d0817d1c89085e06e806684170da46d540f383b236a406e808d1b3a01d469a800f01e606140be8db51b420c346d790a31a15019e03a80bb00ce34d2079c0dd01e601d2007c08d1b3a01d405d8d3500de01b40478da71b3e347c00741d981ba02346ce8075017634d406a8da102fa003c6d5830306ce046c037806d2151046e0468d9d00ea03546d0817d01e702ec69a804f1fd103760468d9d00ea02ec69a804f043a36a46d580d506ce3684095817d01e618a430a80dd1b5903ce0468d9d00ea03546d0817d1a6a04ac037806d215603ca08bc1cd00ea028c10740f380ea02346ce80bb1a6a002408b8fab1b5a186c06e407580ea36ba04dc17d1b41024e181800d21de043c86540759b66026c08d8da5050e34d410e90f521de428c07983c71b6e01d46d38077053a02e402b8d9d03b21dac02786290d6e18b481f86150cc600140338113040d01d608d8da51a6a026c10e90a31b6e03cc151809303b2367474a80751b3e060c87141d9830a438a049c11b1b4a071c03783c71a6a026c143821d21ea013c00690ef0c521adc81f86150cc6019c10381130125046e14f8db3013636bc08d84cd09be1c9a0bcd0b7007636b208dcdaf01360a9469a90ef1c2a368c01c821f216e187434490d10422046c36140ab850a05e204dcda91b66026c6b28db08137026c866829505a9026e0ec90ef00f241446d28daf1b560d9c2c28db71b66161c2f88d35051e08ac10d8da30416369c3028db5015643bc6d6848d0e8a026a105c291101107666d780ab016e082c2f78217219a06f416a8db71b6615c40ec8da509e23cda0ecc24d078634d4147822b0436368c1348da70c0a071c0ec422b9a6a43cc1154217a19a3ef2105c0b70be243346f641d98cf236d428082c6815702ac6d290cd037a36dc2688dae837b16144cb40ab9b66133472b8da721de02ac6db82930d8636bc69a86051b6a0c9c2c381bd1e6e3ef20dece4d17663bca055c2930d8602ac77980590ac506ae0ec821082f3093c15f414f85121ada0a4c3c720d103ce6d78da5050e015487983c3001a43bc8528db707b20f6c6d88db500e20ddc0a486310c521adc7f0861520120e2c876830301e634d20a4c185011a367208dcdb707b236c41ed8db506ee01c402a90f30786003487781d51b4e0a1408d86b720120e2c876841721b1046e489818521b103d625484ca8127047c6ce408d801a420a028c2930355004e29e8280801b00bc6d780131b3e03d407b800d07860f4c1e883cd1b6e36d46d8844107320e9a006c2ed1b5e024c6ce82eb1b4a00346da80131b3e0084013805102fa368424785f91a6a36dc0468db3214636a46f8836b0f89023624780a3016e3e641a6814b037901461758da51b5e014414a829b054636a46d38db700de071c26890a70fa10146028814f023636da028c0931b3a0bac6d281491b560c0c6d7800d1b6a004c6cf8051011a43bc319862b0e52403487c817903f2429c6d485f906ce36dc48783571b4e0cb4118855b049a43a20bcc2eb1b4a004c6cf80931b3a0144046802d12121d1c6d381c3067e0b5c4878da31bc209341ac86831b5105260068db51a160bac6d28daf01263674028808d09a20c6408dcdaf05d636942688547001a36d40098d9f005e01bc03882651b4e36c41eb8441074e145c7d6400d805a046c6d2829f20ca046c6d2829f012636740c28daf082e004c6cf80f701ea023406c802d11ea190c35e82ed202a01bc038800d1b4e36c41c8833f099a3d2c10b8517063e16b20a1c4cd0421046e0a18daf029236dc26880931b3a061420b808d01b20bb408d90148287050c6d4814908c60c0c6d5836721c105260a18da9012636740c28daf082e004c6cf808d01b243bc14b82ed029e40540bc83031b420dac06a8357029206e20a7c0131b3e00bc016806f00e2369c0a78db082f30bb40498d9d030a36bc20b808d01b234040958d34828734d487a80931b3a06146d784170026367c046802f005a08740a184d11b6e05e403780711b4e36c414e814f87b21454125814f074d05e60498d9d011a06146d58daf082e0364680901502560c0c6d083690ecd050e1288e670721004e0a180131b6e024c6ce806d1b5e0234010802721de0a5c17681790172035469a8da11b6604ac1e388c121c505e60098db7012636740c0806d1b5e014404683c307b20f6c3198db11b6a1af41054143802636dc0498d9d030201b46d78051011a36a487a81430c661af40bc83d907b636c46da820b86ee105c1c541799b5243d40498d9d030202340368051028618cc37b80131b6e17e46da8daf0126367420b8181005e11d4212842d073e36c20a1c0131b6e36bc1e890e280270bac6d280931b3a06046d7808d09a20f4c00981791a69004e1768daf07a60bac6d284d1012636740c0806d00a2023431886331fc21af410581431b52429c3e48d35002600141c881131ff5050e0498d9d05d636946d58daf07a60604046806d00a218cc35e86310dea18ac326838d09a2036401790ef06ce0d5c196855b0aba050c2b884ff084a)) (q (ReplayFast.packedGroup 6 0x1bde22d8a3a8deb0dcc1e9c05507a6402a375c3f518691b1e2d686c387fe0ff401942bf8f5a0afc6e383b71d011afe57a8a7905662aba1e5c3cb0aea0fa235ec455093a15243b646a588b6167a344c1c7051608ca341c23d2065160e0368fde867b3cbc0b5419183220cf46b740939fa6160c049468188b628f233cc06f050a1ada0e1c3470a6a0ab40f281c28ce3116c1c1900f022d19a6299853716cd05562b381548cb31274551455783161a1214fc29f0aad193e22c8a4e84f30b5413c464d979a149c5eb46438c86270429389ca8c97064434246438a5a14944df42579d823b0c6b18eab1d8e0dcc02282568c6f1dfc22246318b4a16ac87b461d81e20482307c5671a5d055e0ab844a8c0f14c48674399895e0e62216c5330859110e22984428c0b115477f460380de3f1a2b6c02d0ad9097e25c825e81bb120406e40bd806a02f2285c8c50a1517ce29c88d08b3f16dc4d745938b663c1a2c2c5411fcd059629381648afb149c837456d80363d5a2b1c5330af9157629890dc8ab7034448a4099888202622acc1811ea5155e2d18ed08a1b0a7c10a43c3892e0f0a217c45913150a462d783ef0eb61a943758291085d141615585510af5140622c8d6889cb125c271c05f1f66045a079c11301e506c60d8836e87870f0c7d840ff87da16e422b85d10f2e1d2c3a487530da61b7438088f31f62106c1fb8487008605f409380ff019a18dc83344e19dea417481a41798a5e05e226fc1a3108d11fe16d8ecc886f16cc21b44799a66174223ac3ef1dba10c421dc0f91c3910b622d905287b7125c55143cd8db21fda1e2c5b70ee50f0e7d984ba877f0d0c79943a78a6242e21ccc56702aa148429e864a8723172c114438d83e23b3a19fc06f0ce1097612e8dbf1b790cb60ff832782260c2a0d5c321053e06aa18fc52708b6059218cceb11ca604ac6b8430d864a0f7207ac53b01e90bb62ef82db0e790bae1f6860e85af05f40d342d3892e16f42cf42a189be0a82163c5c908f215b42fd4193832627ac1a189e883270d1c1a28a1282af05440ab819308890afe3d68e7884bb01ec6df8e4304ba397200ec01d005a042214bc29f07f10a4e08381051971021e068808685230ea41d6876084af42dc1e3887c84a7012c024817484a308b4049414587060512127cf6b0e362a8a115c2e11a8a316a10bc33b03e201fa107c0e902a5082e41782fe841314e429e82d283b307641048d6104363aba104c21f0432357a0eccea91aba087475341d58a820d6a0e6c02d003607d20e1c6810979070629e823d04fd05e61f185788287041c0a1415f8ba20adc81b414f8b82143208bc3831b1d0456257801f003a139c1078299016e34ba06ec0dd0b7216ec5d585b50696310c08a835106a617ec23d847918ea28fc5fe88c9118e16bc2308ba30be22d0429182ad08b641da08ac5b9158103ce2eb812f0c8e1d4a06ec1150ac203740798116828707bc392411b8b5e116c75641178a8e045c2dc8caf0a4a175c3a8860d0af60adc56041178b7216ec5d5834b188504562dc85b7195903ce2dc85b70ace32b206ec59319a103562288659090e16442ac40cb80f20f5c6f740ab8156094c12b8eeb076e3bc2055c0ab04ba3cc41db8f3481573b8c1db8ee6813739cc71081291b2102660c9847e81271494857408d8a9215e203fc543099501d62a388ee80cf14f428c405f87da0e0c028c45b0811004e00d81052181003e2988549093a1412006c0cb029d001e06687648007001c181805f1b4a02346ce800300ea00347ea8da31eaa43c2006c013001d001e009807501ae017c6d28003011a367403a80071b4e3d546d181cd00a1001e02f8da5000e02346ce8d350026368409580750176003487781d500ce367c7c580391b463fdc13488fc80cf0cfc6ff82d702b2117c03f405f9b56019c0468d9d1a6a004c6d0812b00ea02ec02f8da3200a185c32d8003050e36a41b382cf049a381a033c003051e36dc14385851b51017e00182871b520d9c1458da7051e36dc03a80a304d2073c167855f0489001e0018d35000e3694143828f0516086c6d48db71b4e368c6d583670b0a09a41674007800602640034013800601d406a8f431b51003e06b80748007000c6d783d307a24072001c00f1b4a000c003d0b1011a367403a80bb014634d410782151fae368c10f8da901aa36cc6d08daf022a001a001c00f1b4a02346ce8075014634d48778003025636ac6d083131fee3432001c08d1b3a000c04d800300ce187434486150d6602346ce81851b6a06046cf800f1b4a017c08d8da900ea0c346d780931b4602ac6d381d5067e0b5c0098f4a815701d405d90d50155024e03a830d014607346d681430291000e0078da500be02346ce8075017634d40278ffb000600e43968da30606045a02fc00d21de01bc038806d1b4e36c46cf81d5067e0b5c7a581590a7a10ec2f8400f811a367469a805f0c36195c6d5800f06b20da4115400f9a6a43bc0798da3038601d405d80a301ba017c30a8fef040e0c0c049902103b236a476d8da7041202346ce800f121e214c0c08d9e812702346ce80f31b46070c06e805f0c2a3fbc1038dab00ea02ec69a804f0256024c6d0862906d2082a02fc0f31b4634d401c80dd011a367403a80bb00be04ac6d08179061903ce06e808d1b3a01d469a80f30256) (ReplayFast.packedGroup 6 0x14146e285830ab638b2004c0ad013e09dc3d685b70ba21d4c3238133025e00dc26884cf0f8206fc24787490e9616bc3d98057009a00247438e7b1d1234241e883731e7e39ac14388af018e18543598583008238c4209815d03961cf46e480df00d617f2004c0ad013e1eb408e85b70ba21d4c3238133025e00dc26884cf0f8206fc240848f09221d5435787490dba1d4430687b30936015c00b80c9078e42dc30a86170c3e408435986231fca1b341f48571198e14bc03e8505067a0afc3e8855b0206075c0e488f906ee002404741c980ae013474185831c5d040e038806d1c5d023e01b87ad023a17443a586d30e9216bc026808f0bfa07243cc85e30bd6040c30484051f61002601b800907ee03ec0eb846d11550cf6058802507420cf427f8688867b015c3e48dcb067a398a3e8c0b1015e015c2248f1f14920afa3e4c0570a1617fc0b58dbc8f831eb42e780b100ae009471f8e3908460ea471e904b073d1eb6405842110ba02b404f81bf04ee015c21183250ffa38da24dc277015a027c02b87ad037e126c19287fd0efa206c71b449b8936202a3d6c49b0842202a24dc7f104ee173c26684f1100e1ddc3fd852d06561df408e8f7d0eaa1abc2dc849b06a21f9442883431e661e941b080e30336412c3f684530fe91e0e0ce86f48eef13b43ff44298936201200ac42900291b862928f888db716dc292854908f11a0e2ee90568cff150c666442f8a6610ba1e0c5331d7509de13b83c10f190cd61a183348b1714cc79943c184ee1a0c3d782770782162c3bc80e30f223df43a586e50da61184249846108c611dc3c9864988a611d22c5c277023a066c3c88f7d0eaa1abc215836101f20d0c7dd878688573df43a587550da61abc7e688f2878312043418422853b1e0c72942778d06162c13b829d078204d442243c18856118c0108017104604241e084228857015c7bd87490dba16ec40f8423114e11dc08988ab07ea106a14ec58b00ae192440f8277104603e434185f70fce108c14e84770ba217544638749109a0fb4089842a8c93008400b858b10460424341842308c60f02310c7bf118d09de34184230d06230c22d86831186162c41180f911be23cc36b870d0042005c08484610dc207842f882771242226c456891d1d42242a13bc6831186162c41180f911be23cc36b867f0042005c08484610dc20bd408e805904ee05cc310839110cd188608e86831186162c41180f911e61b6c32486d10dba0fb42d9877700ae200402c8319009a0c0c2e08113121e340c6a7812f1b82106c72f8d3b018a067401a807d07a2188213bc07b0a46078413b883d068e0acc133458b8d06162c46f86830b16230c3d680f90f82044c09a88668f83066c09787c10c89162e056809f03721eb40ad80f9037e11840cd811d015e1f242dd85f10ba21f443a9875505c63ea41a086470d5e09b42c5812f06c614e408988fe8fa316ec2e887530c8e04bc08981b310dd1f263d680f9026a0a7442488450ba21f163a587c18da61efe22d88f28f5b02b404f81bf1f763f3c17d848f0b4a1a12341c84b0d051e2e15b81131cc91d9e0108017199a0422341c0b1015e02b404f8021002e008c27984f909f60b542e1831108c61a1481e8fbb1f520b8c2b7810903ea1a0c0b086c48d3f03e447341358b961f9a08ec11d11321d9c45285b70d3e13f445087e9015e027c16a813500b21fe40f888170a620ac47a48f0b09a211e23b3c09f0fd2047444c8135015a016402b884b108607fc2108885037e0c6208ec7670d3e228409a84f309da229444a852d023a210c2dd8f830932126c44f476d80b21fe23b3c69f026a02bc04f805903c221fc3f4469f8d3e13c444c469f8d3e04d4370c0af015a3ea41ee83568d3f13dc44a86e103c216dc4124135826a228434f86e189f6229234fc88f1efa1d2c3698135114213dc44a888f00be222a182c5270dc104d609a87e8811b149404641358d3e04d43b680e2826b0c1434f88a5111e16e419585cb0f8217ec23085470be2148c23c82b1102e04d42668836860b1a7c447830508ee224445285b9015a0084246848f0656222c2ea83510f8203e47b843058d3e229444785b90ba21d4c38083051082038a34fc305062310843f94305862222943f4830509f22252182c69f1132125c2318311114a223c81e8547064a210c3c58113154607fc182469f862213cc452431188c61a7c44c849b113e0c442a384d689370164203c4af0ace3eb2188c69f113213b444a87e90932223c296805900ae16e47c18479043e086424d84171a9104d644c8567113e14942a3802500421e2c445888f1efa0fb42dc874b0ea61c2436986470f5a210c1888767080213b423c904b112a1fa40cd8499188a3b7c10f86e1080e04d23d6c5cf0f2d1d9e18889190ecd1e5e181832a8d3f118c2db85d10e921a3436e869f0a8e17ec44785cb10861e2c4458113159e3a323b6c48108451a7e44784cd0ae202bc058876d0ade16dc2e887510c1a1d2c369817901c6222c3e0846100be1a7c44a476d8b9e118c2fd85cb06551d9e02f88948ecb16c47d1429d8b7216ec42440b7853a0e7c1ec80b70486146a14ec5190a3e0a747a7474781ee43023a2c42710f6256a396c45d080110f621e83d71f010ebe7b08f5d075e37aa394c39720c11c9e15682b716e51c6e2d885b3193d))))) (q (q (q (ReplayFast.packedGroup 6 0x124444d84b706560b84767815b091e02c42f888a908923e6c2d685b5023a0d1c1568fc31216138448b406b813e02bc00182cd0012047402b8021002e01ac3db8109055a23c2035c041023a00240d180e304ee17640268017004607d404f80af059a118444d8ecf048a03e404280631052206433884971059018e02b825d025634da026c4f7008309dc2ec832b015e027c16a84fd0082018c026882c80c7047402082770bb2245c2eb87550d5e3dfc0014041800609dc2ec84fd015e027c16a8009023a015c02082b700c601f40f082f70992131447883630d4e1aa4355867d0e9a18347e9883d0e46181c11385470a3601aa03ec0af013e0b5413b85d909fa010403180b101ea15bc035c0af0046091408e8003056e09dc2ec832b06a201ac41e891d0cf6221a035c11d00060adc2eb86db0eaa20cc3578f7e80c709dc2ec832b009b07c42a180f500c50106057809f05aa09dc2ec832b00820bdc07a804d0a86018e13d83511ef1013608e82770bb224842eb87550d5e000c7bf88388083047413b85d91242175c3aa86af015e000c04f82d50012015c020838d11e240d441c40418006047415682b709f213dc1c68838801713242f84009801600243ce8003023a13ec27987ab0f460adc0208781068e1b5477a4041823a000c00584fb0f560adc27987a3015e027c0208ded00121e7402c88370a7a1ea42a483cf1e22086c6c4404180161e4402080e30fe611942f8879308be1de2020c421001709dc001832b00121e743d7811d06a21e1c2ef83430f2216e42e887550d5e3dfc1af8781056e1eac471844f0b15002600480e304ee000c08e80af015a027c02c80570f22002c232879300821ebc275832506ae20340268781059a0ab4781404d85c6008400b87690a86200c08440418f22047413b80030b9e3df4195875506a21abc3c3834306be0adc27b87aa801700243f98422801310843c887af0f1a16e42e8874b0da6002407c87be801310843d7811d0f2216e42e887550d5e000c1c68f7f0f01000e001877c800b152430340038fe21fb40018005024e126c3d687c5001100163f6849b00061ffc08e87ad000a00243a4874b0eaa1abc3f88113085603f41f6810d0b7216bc026836106c6178c1a182870396081c33082df0e7a127c3b58600801317447be85b711a500163d685cf0846000c00284810f5a126c08e80590012049c0ce812b1aea002c20b88d3114e0f3401a400b80b2000c004812b1af2066c3d984610162027c0128d7b0be2002c6bb83a1073e14f4220835a801701641d48d728013000c00287b308c212043d6849b04ee047402c800b0082018c09480091d6e380c06482f70be23a9c2918039216e185430f86b30d9a0fa403e8eb511f20444035407d816202bc04f8059004a142c1d08eb9041215d4757406b80e23af431685b70556154423c400981620164012848f1e5a385c0ad81671d2e377c0c080e1017a18541d5905900123ca2031c0591abe123c6bd4041921a000a01ac8e708de1bc4804804107160fc4206400b816201640128f231aea3acc094848f1c263c940ad8167030a3a4c6ed80e1017a0eac30a8f2120b200263af839e800b016400283c7079235d4792812b091e3aca002c0591af23c8c09583d11d6e123c796400380b2015c0018e55000a0f1c72c400580b2015c0018d4904ee047400481a1034604b46fa82f71c8200e4031861f0d9a185c32d819d0f5a00142db85d10ea2183472c83e90ae214bc28288e90c5a394400582b303d100263d6811d000a16dc2e887550d5e1d4c32387510c1a016402b80031a923954056809f009a005c719812f037e123c01b84811cb2396c85b80c9078e185430b861f0c461b341f48cc70a5e01f42828dbb0b06156c715400589361ffa001c49b0ffe1eb402b85b70ba21d4c32380090006354c67c813109a235646ab8d51078e010c1b980f9023a06740d087ad0ba21d242d7809f00ae01343b587f10fda06f407d83ed11e2072c1438fec8007047400481a3033a06840cd82770f5a015c0968003011e001401c80351bfa0bdc725403587121fc2002c0e30f5a04742db85d10e9a1d2c03186170c46196c0358005018e00d413b80571bfa0bdc7008e4a818f027c00b8758811f16dc2e887490dba1754453838908d6107a035c5af00fa0d1c29b86830a6e0d1c2d78057006a341436083b91cf900d61c4904b118d001602b8dc5078e3722001c0e30f5a04742db85d10eaa1abc3a8860d00ae001400180630c2e187c311865b0d9a00d4035808f1b8a1344703860707d23722047c0630c2e188c312807d068e0d7a035c7ad023a16dc2e887510c1a015c7258db909a201f4727860707d100d613b87b305ee0502001c27700ae00e401a800305ee36e2002c7ad023a16dc2e887550d5e1d2c369806b0002001401d808f050e0d7c2f584110fd9023e3d685cf04ee013435b86630f2e081a035c7ad0b6e17443a486dd00c6185430b861f0dde196c366806b0c5a1dbc3b8850707da11c420d406b84ee1eb408e85b70ba21d5435787510c1a02bc02b828704020d7c2f483470a0a07a41f48e4f05ee40b46fc40098f5a04742db85d10eaa1abc3a986470ea21834056809f00ae013400b812f026600dc0048e3b037e123c2408e7d1cfe03241e490b70c2a185c30f86230d9a0fa4663852f00fa) (q (ReplayFast.packedGroup 6 0x8c089903d09f615bc27c81f511963b140b5845f073e0afa035c4210069013601a8329000500d601a880b009a03e403880e300d61f847bd874b0da61fc479c87ec80e300d43f68003009a03e401a880b0042005c08481b500e20c8c3f085bb0baa412c3fa4071800600840268017021206d423080351016023c17c8bb305b21f843fe8e9a809b108c07e804d006a1eca026c003015e027c230902f00e201342f841358b1a165c3b9411d87da10da081c7090da6040c79c88db119e373c4694103916622fc6e788b481fb108c00180fd006a02c4057809f004a005c01181030ff61ddc27b811d0bde118422e80830fea0e7c09a80651d460d241214135900e2014098c3970c15047600180af013e015c00b80230be22194264853b0fbe02141228bb302231ff412e4103806a03f421181030221043623184d68207000c086811d0646040c6cb8428823b000c7ff87b2822300d43ff8ff9021b0e0c3f641038b761f8207ec0351015037e0018021002e3ffc08440bd90822e340bc40b787da0bb202cc059016d023e00180af013e005c011808f0be1016602c8057017a086c75880c51afd02f67558efb09063be205bcd631b26120c6c8408f86de09cc04782d080c702c4012853d074100d601a8422809b09d4168404185b607ec1834035806a010447180030c320b2404f8017004611840418f8711d9010601a84f7004a0084020872d002e1184084845d0bde000c01181f517660bfc39285a50b5202dc3ed87b70f9e1eec62887d6808300d42f888ad0b0e005c01181f5015e226c122809f010a009405888a9009a008402080f900e20bfc39287cf0b56055c3db80571a6e09740f281291baa1ea41cb87928083005c01181f5015e091404f8085000601640108041021206d40ec80bd00c61ebc3c2879d18a21ea205ec83d101e207440c845b029d010602c8041017a350410c8d42817b086c10f8e0e809b000c00b8023011e2eca01ac003006a0c8c09a8035806a219c3dd804d10aa175c422842d0e95013623088630be2150c29d880f10be0ac436d84ed10b1010602c8e091a7e08747054035808200d43d78f7b0e96013423180bd092611843bc40bd86d2000a026c6e50da61e34001804d017a1e4c063c45d06d2124a05ec00308a61de423081b508e9013637286d3091e123423b879308a611d43bc40418082118c247848d009a16ec7bd874b0e921b4c37286dd08ee02f445388c708a611d43e340bd8226106c1fa83ed1155013623188df11861f6c04b847711d5010601a8041009a000c77b87c6809b3dec3a586d30006044c77b80bd092617c41b680b1013e015c01280170046020c15f83a10a1e14ec29e804d03ea097440c40bd8162027c02b8025002e11741cf8083057d01060018ef70fb500d6057809f00b2015c05e80c7006a010446f40c7800602bc04f848f091a0dbc2f882d104e6150c17c85f90b5616942d4831b09f900d67bd80af013e016402b80350083044c7298d4f043a086c7328e471ce609c473640358ea6191c3a586d30902015c45380c7008203f401a80de81fb043c73a817f025d0106001805701f218fc0da87c6806b120400180570042005c01a8e230082207a06fc00310020dac3ee40c780b2015c7298f151ae23c6c0878129006b0f4401a40bd8606016402b87af0f223dec3a580bd018e203414e40c78da61e443c680031dee13b402640bd8f5e3dec3a5878d091e12343698003015a008423b83490f26056447380f902e21de2047c8ad03e901f624b83ed0b2501c6001809f002e40bc6e6808480d70d2c001404d80be1f3a020c1b50211002600180ad004211346a3834902a1000e13b85d900060104266832b06060474057809f00b2005c011804d09da13c448582d512420adc004883d03ea3dfc38281e50d4e3bac7768ed70cfa052437e87b50d75002608e800304ee1764026804109e2248415b84ed121614b42d8832b0b9a016400486a70d561c24306857b0afe151c273849509760d4444383b320ed002608e800304ee1764026804109e2248415b84ed121614b4057809f05aa002402b836306be23c42f5834301f20bdc4438dc31186237c7b7891c809b04742eb87550d5e01343cc83630686047400182b704ee1764020832b09e20d44441404d808201ac25784d9023a002402680af0006027c16a819d034213340588057004a0e8403e80f9025a049c4788d511aa635546ac82a700e21bd203ec0410bae01ac25784d90e961b94369811d0012068c071819b0082135c825846300fa229c45c8605115501f6473862080d7047400481a301c601040cd82770bb20cac2e682e1004a00842d6904b08010136278804184ee1764004811d00820134035807d0346038c6e687c30fb61f4c80187ce80fb09dc2ec804d00fa242c2d8806b00820cac08e8351110e238c2ef8343089e14cc7f8407d8bae1d54357811d00fa0a941b1407d80060474056809f00b201f40dc81d903c21e6402685e90fa641143e7407d84ee1764020806b1b9a108a035c00304ee1764026804106560b8405880af015a027c02c8025002e008c16681f500d607640df81b9091e12442f8889b1d9e22a425b80f902b611247cd85ad0b6a01f441e88190baa208203ec023004a013402082770006176402c801703ea027c05782cd00d6076405681b9037e) (ReplayFast.packedGroup 6 0xbb23b3c7550d5e1d96159835e8ebf2e8422b8bc08e8f2ff44bc887307da1d1a3accbed17de25dc43683f50e8f044c4c480e28e8b2c34598847f12ad1cde63e8113133d1bae3758c328e5b177c2ed8a1c8e5329ec1a28a6688eb11d44ea47239566434c55845ef8bde16b407587468b270fbc2c94717947623cc52243878b7617443a586d30bd631e420585d507d60e1c655471394320d144fa46c38d862862388d02b0b591c161f682ed0e951bf662388f318711bc64738caa8ddf030c1fe46c7943e0d144fd46c3868628920a3c2c70b9211dc4c98209028e1a12191c1ed0645055e05081568d5b116c22c8ab48d3b00bc090468988ee038a343c02f074119ee5078a6113f628ac4888a1e8cc729ac6638a9e8cc3116c51b465b88b628e21f8c45b07e1191623186048c8316e42dd8bb48c77127452943f787ee0d1c1a18b168c6f3f0461e4635893a0e5c058462d8bbe176c54c462788b61154642446b88d62e82237c45b17e50ff623783fc8c4b143c79946239742326c59b89111871143e2db850e835b11640d6462193ee0d1450d460793ee0d1c51345fd868a2f8a2e6cc010c0a302a2c8c45908b62e7a2c7cbc508ae2e922c6c3830b250a1e17c8301020e0a1a2c3c017050e0bea2bec57d068e0d0c57b457d96ea0d1457c455b88b6288a2a8c2f905f6073480b432385ca0c8a2a7c45b1405144622d89d681630b6c058450f8b7216ec5d8450b95d62a145398a9708da2aa2226c45d089909f613e827a889b16842264507964e319c1168be48a0b115452544e19f1e051c23b8684899f2c1c1a28b848977177c2ed8c2c893711545ce4475868a2742237c343068e2c52236c22d104d11ae2298bb8858311dc02c845d060e0b04222444d8b4e11dc31b8058889709fc13d80d320d510be47780650ad20e7a215c0eb021110a62ef85db17d1107e4e5852b12c9104e22c845b1921104622d8459192910362a18ea2880b3dcc53b427da03e09f21ffc3ed20bd0ff6593834517c90fde594834517cd0c3e018801f03e906b622d8c8e82af06b422f8147061d03a60ab80e908950fc622a8a30879f0d1c58943cd87fa0ffc1d0818708910f0e00f8dd0862b0b8418a9049023d0e162ef838484570c1c11543bd81ce0c821dcc0e902110ebe293854e870b0d1431d437787020e1202bc55f0a72015a1b7c2ef1de90dae1b5851c816308b438b40578162015a1b6d04f0e210dae0cc909d06ad0da605280b503710d861d7836107560ea46f343619eb60edc6f44023804605d2174c56905d10cf60d187cb08fd0cee2288fb8866308b43094323803a0bfa0a9c153041e0734392431183ca158a001c0030d8d0c1e00186c2842f000c10b40cb8006032a174c0030f1d0b7e0018cb88527000c149422b800608aa168c00305d10b36001833a8587000c82642a780063bba151c0030e250a76001869c850f000c765427780062e8a11bc003046d06be00181ae84e3000c7c840b9800602e2019c003006509562af823d04a9096e38a8aa284af1c7c38a425580ae17ea125cfbb06a20caa11dc32b1f75082623b8d99130e1122103c3ed0b7a125c2c9420188be226a0fec383078501ae2af805900d6168c2e585f3121e36620f4c4970b7a261201fc03f0891077624c82ec821b151c08641d98bd60e0c0d8858f0b223c0476f41d780060b1c82641c987da05920dfc45b070614b43ba86fb0e5e21043568178837b116c1c1842f0b1e16447808d8e836310b41de41a18336412a0c2c1cf0be505de2d482e50cbe17ca0b7c49d1da505ae14d824a82d33ecc479415d85b20be2081c0430205053e16d816e8293078418640b185360774058868680af344402b85f2828712641cb83ef07061154394805f0b261b5c1988fc48283000c1a7904d058606c209cc3ed0af9044616d88dc820704e409d8fec81fb0e5c1c1825b171a1d12071c00309ae0b1c151878e81bf00b44d340b18b463e0421e8d6c815f118c77b40ad868a167a04fc3430ec9023e1a285b71e6501c600186c31a3600ca035c45d08ee169c2d084450a220162031c3fd0889016623b85fa806b050c01a4057896a361a026c73702f100d60018f090c8208ec36140258ace135a011d02902ed00861b590c2802f000c0838f0c80133cac08f40038042000c01a83291f5202b4180800901be005c12a81b508c21d9c17c809f209634743138172801300d43f98463009a00840018057002e212c1808fa904aa00240b481670be240f41b588cb0c6a1db408887de801300d401080030fe6118c02684fb01c602bc04f805706de0b4400480230fc6120c4008e3700b2105c12b4023806a1fcc071879108ca1e4a004c003006a008419482f90b56027c0128017207a00240318df70be207f413f4021800600d4194803510960084001803509e6234c42485bf0622118c81e83490a8e13e43f8886f119e125c1274021806a008400b806b01c61fcc2318465004601c4411810901fa044c41180f9006a01ac3f980e309e6078427d84f902061f8c3228483025d01c601a84f30f1a1e8c27c84e50f39008e07180350fe6119423184f3016202bc056809f002e008c0dd80fd00e2023c3c940fd806a212c27980b1015e005c011884d011f40f427d845f0ade13e476281f480e3027c05681bb006a1fcc23184f3016202bc02b8025002e))) (q (q (ReplayFast.packedGroup 6 0x78402285cf065604bc0fb83878ab642420fbcfa90f0904be02280931455011675f8481012616ec2e887550d5e1d4430687190e961b940fb8045025e190c4e0879b0f3e1e844a6899b056e216c5a1857b137a15342a580e30d12118c4d5845307de0d8c21880cd02f638a21bac14d1f5d04be1ba80450b7604bc1c3909108de0b6c3b88e9a870f01140fb8ebf0b7617443a486dd0ea21c643a586e50bd60d0c2aa8a9510f22d0c60f86890c8904be1ba80451d7e16ec2e887530c8e173c1958fbb01f20e1c84886270ee2068409743878b9e0cac7dd80f90cda3f5c23981f706ea14940228ebf0b7617443a8860d0e321d2c36985eb077e0adc5a1857b0a8e100c4798386880732641498fac877f2adc4798ac486eb01140fb80930b7617443a586d30b9e0cac64e85db0a52116c799834318463eec07c88f3197901160fb80930b7617443a587090b9e236421381e10cda011474582e58b7617443aa86af028e0adc5dd81b112ed051e0d88944808b07dc04982e50a4e16ec2e8874b0e1223640f085cf065619b417c82d9008a216c21385db028e0ecc79e4147812607dc17285bb0ba21d4438c874b0e1223640f085cf065619b417c82d9008a2d0c75f81b1068616ec2e887490dba1d2c372814717e9011629385bb0bb61bbc00ac5bb0ba21d2c38484270b5e176c24c873d06ea2364022871f0c721d243468403002a2fe2172c5bb0ba21d2c38488d903c2173c19582f905b219b417285bb077e19dc84843bf8b7617443a58709084e16bc2ed84990e7a0dd446c80450e3e18e43a4868d1fb6100c00ac47f00290b9629385d10e92176c55e8a9b08060efa0fbcebf012616ec2e887510e321d2c2ed85af03ee31a455388970a4a2d0c6328c3905ca1b04229868918a50b9644b84610b7617443a586d30bd610a417283fd01c606a423d8477091e1e22172c5cf06560b947dd44298b9e3b3c172c0f90df907de04985bb0ba21d2c38488d903c2173c19582f905b210a43a887190c622d0c17285a90b4a16ac76785bb0ba21d2c3a4868d0e3e06c44468c3b002e0df41c9895b0a8e07dc27346ef92b206c43be4677868606c45464631836230fa2c2c19306470c8c1718fa91f761614840409389ee024a311c44f115916160f983b8810707c404145078a5225621c6c32b1c6a07c41c682a30cda22b4018816d0b0902de16d832c812702dc04985070b7617443aa86af144a27d47bf89dc8a0f024c2dd85cf016e17443a586d30bb60cac75f85070d86238c22785291e79141e7dd88e301f2117451a88e7149503ce22e88e2812716ec2e780b70ba21d2c34c85db0656141c26a809301e60ff42ed8ccd0a463cf4237845b0c4503ce2dd85cf0ba21d2c369866d05c63eec6678faf01f2148c0a686271ab62cdc4738b4e812716ec2e887550d5e1d2c34c80c30dde024c0798b15152a35ac60a45558bb614a45f983431e79141e2dd85cf016e17443a586d30d320cac26a855507fa2f9428382db0665155661c866d05c63eec7d780f9029a239c62944d58a82115e6668ebe816f16ec2ed85cf0656149c05b84571b2e2d340f08fa903263cf428881e51c19115e05b85bb0b9e0cac2e8874b0e1223640f080839d9e0be47d482e50b0a011c041854101460b2c318827a816f16ec2e784d5169a078470f866d05b2115c7bd87490d1a1d2c34c85bb169a149c2ed80b71e7a100c3a2891103ca2a3226ac5bb0ba2115c3a5870911b210a40f281b1163d115e2e785bb0ba21d2c38488d903c2387c767866d05ca16140b688e2885306c454f438995f6239c57e42bb9b0a365a118c1a3036508be22c8c92840b317c061845708521e1c79942038eee2952099c1b1184103962958525165900567bd87490d1a1d2c34c85bb0b5e0b6c19a8827045e0bb46cd80e5002903ce23687a516b1024e4af891112f902363418c88800b2f3458080051791014e2168b00806f044c7bd87490d1a11fc3a986470ea2183438c85bb093a08141c480050126152436d808d09aa0aec02982030cee08c40ce867301e604cc80c8037216d154e1a189fe89a70d1c4f34389893a154c1c484d2840b12742aa82048c3b24cc520847f14310f2e3bd8688867b0d0c19e4035909e00d2067c0cf079515b6017856c88a316bc38d431d863a1872148c4510521093e2df824e828b14cc0a2479988ae3cca3cbc2e12141140e29285028f27073c47e42d38b620b4a003c17f000d1e4629e9092842f38d410b42a385460a1a326c64d0a5a14945e5478f942a0d144f64651a0ea1944090478d93f20d1450e46378c6e2c7c1a28bdc8c6f0d1c1a18b0c83c712640f140b78c6e17443a4868d0e9615f42f585e30b5e12643c680b7068a2f740f18bde816f16bc3a28b21016e2c2a3c6c637093217443a4868d0e9615f42f585e30b5e0d1c1a18745161e078e1f681e306091e1e3ac8b2b068a2fa23acc34706862c623a3ca29068e27e2322c87916fe30043a3864501c518de2dc85bb17160d0c5bc414788c2051c2f587590686223431b846301c51d663ac8b768f0b06c4752478197ee0d0c61e477d97f20d0c61f4779868628723bbc1b1147104d64ac813521791cb63968958832316ac0c88d988eeb362c4ac477188b6058a201c5af0932365c20186088edf30fc5d38ca5167a11b45fc476d9406114c503476b87ea) (ReplayFast.packedGroup 6 0x14e7bf8b6106bd011653a876515e100d600285bb0ba21d2c3aa86af0016005401a842d15ca3dfc5b1403595763dfc59d40158b9e0cac3f780050016135402285bb0ba21d543578e99002a2b948128cec802b16ec2e8874b002a10b42dd85d10e9a16bc01a8ca5056e1a0c7e181a1191101162e7832b000a16ec2e884d50bd2002c1a185eb0eaa1abc3a8866b008a2b9448289031936241c6768c21056e216c7d48fbb033a0f941ef81e103d603e400b815f044a1dcc1b881f903f6016c1f98fec808b16ec2e8874b085a00142dd85d10e9600542f4800b0eaa1abc3a486dd0ea219ac38485cf065622ec45e8781194a3ea47dd82b710b607840f58017033a3da423c8221044a0f941ef84c1097a0dc40fc81fb00b6166c3e686f5083a31f201ac7a5192500562168aba801716ec00285cf06562aac00a8b2b006a30f400582cf18de0ac42988d270235002e595800b006e14dc10240378a7e333201ac78705c63ea47dd8faf01f2053461e85d518a9005600285cf06561fbc2dd800b8ba21d2c633842d18790016005800512ce24fc2eb87550d5e00547bf8954802b002c0028967127e00544b982b70db625bc01a84ed12d9005600580051252002c00285db002a00d44b686230a0d00d62eb874b085a25a200ac541001600144b385cf065617a41c68ccd00ba25b2002c00b002a001402284d300a600dc01a4053808a175c3a5871f0cfa002c00a800509a6176c2e7832b00a6274c049852b055a256419189ff045a13a41318a0b093a0ec428440938016005400289e680a7274c4f3891b141101160058a01000b005400585cf065603942eb87550d5e057402982cf000a011415690351b0604ac09684031cc9011658382b70db613b4581400582ba014c84a85d70ea218342ed8045068e246c4ac88570ebe11ac3448004808b0b3c2eb87550d5e1d44306874b0e1220445838b01056e097c213908b0db615f42a680451e91014e29485db0126176c02983471236256422d8ba080a7175c3a5805315f505762ed8a67068e14ac4ac8035089e22b42eb874b150610b453f40e5802a002c53e8af901ca2e5c48d82b117221b6c2768b9281cb29f457c852b0bb6246c5c880938a7e333c2be862312b100d62eb87550d5e2a243b28a66802b173c19587ef0b9e0cac0058015006a024c2ed854f0a0d024e2f4855306da282201bc5d70eaa1abc8128a0e806b00540058a00802b173c19587ef002a175c3a586e5001600dc049864d006a03945e68857056e1b6c5e483cb01c62ee42318605175d03962eb874b0e12176c2e7832b0932311421381e11f5216bc2168ba716ee216c1a183b30d8100d62e7832b0069024e2e7832b0a82333429480358bae1d4c380874b0da6176c02e875f17422f044ac84df0686118c5bf80351f761a7c5dc405d8bae1d2c2ed8499188a07847d4859112b20d0c2168b76806f173c5418527093231140f08ecf01f219c453f40158016173c19580150fde2e4200ac4990a4e173c62281e11d9e03e43388b88801700dc00582e5125a16ec2e887550d5e24947bf8926801700dc00a80930b7617443aa86af0ea2183438c85cf0656039429282a305ca0b3c02e85bb001616142279090801705740058fa88547039401b80150b76173c19582e50b0a0e1a097c48f09ad039601b8015012616ec2e8874b0d32173c19582e5064619ea01bc015012616ec2e887510c1a1c642e7832b006e039429282a3025e0b3c1ba82b71686216c2bd854b1b063d248448f4686eb16ec2e887550d5e24f41a3876486c7333421142a381ca00dc00a85bb0ba21d4438c8943168613b44c6412f8a86115a072c037002a024c2dd85d10e961a642ed85cf065626440728965083e24446ad8981089e002c33640e5932216ec2e887550d5e1d2c34c854303e23ea480d8980806f005404985bb0ba21d5435787510c1a1c642e7832b01ca0a8c292812f059e00dc02ec2b7168615ec2a6819d09da09946c18f491e8e017437a419d833a0d8a01bc0151d7e0394151812f09da118401b82b306ea17c201bca6d006e29ca1bac5cf0db6142c264866c85470054276809301ca0b942dd85d10e961a641ba83bf002a176c2e7832b054614ac22d8d5a880741d470d42a390762d245b582a3022607fc018802f0426048472943bf859e173c195876f167a31fc7dd82ad022641d473243758bb6173c55e8a77080a24446ad8a9b08a619b4171837515ad0b9600a85cf03ef0cac3f740e5802a024c2dd85d10ea21c642e7832b025e0b3c0fb80e5168613b4624889d1652044c15182b10d3a3992072c015025e024c0fb80e50b9e0cac3f582a3005e16ec2e887510c1a1d2c38f85cf06560484550811309da39b46c28aa883ef0b3c2e7832b11460a8c018802f155a173c1958c4d0242044c73284ed1a9e084c10e8e52825f3afc33f8014808b3edc3c18364802b024c2e7832b1d7e011400a85bb0ba21d2434687510c1a1c645128a570a4a277415b8b430af6294c51a85470b92016430e8a4b21ca3eea00ac045012616ec2e8874b0e12173c19588d903c200544968fa905ca24e200ac5bb0ba21d2c38488d903c2011404987550d5e173c195812f002a07dc84890250a2105764ea846d13a100562dd85d10e961c2446c81e11f52149c2ed8f771e7a057400a412f8b7617443a5870911b2)) (q (ReplayFast.packedGroup 6 0x17962af85e48c9f331402f8ca28c9b0e0c2224647979e33bc612891116cd19162ee85df17c1147e28f85190ad63772321c5fd1a721d0a31ec44d0ef6000a04fc383013d164e2018ee518d62e646368c4117d631641c184970b7e0b6c2c946399a9a1a12270c5b309c2268a1e6c3cd12e9188e5d48c8117f60cf464b455788ee056c3118556879b260c16d83cc8b1b100c5d48c8d1902328c64f8bfb0b1a344c16d86a105a5016e2018b2f173231b46208beb00b6316463885bf0b6618d22c6cba9194e2cfc4888bfa89c316cc6468ca705ca0e5c68344bf88ee22042d585a509c1111625f8d81092e33ca1e6c975139226a44d185bf030f125c1f6858c80d701ac825847708ba0da41e68209088a1a1c0c346318b4217ca140c8e30a8205b41404437993e30948368343086d188e2d18d988c3b11ec1ab46138bbe176c6174245848a31aa2fec343144113862708d988bdb34ec4fe4245848a338a0e0c2e30e4a1b140b081c0808f1e4402381c08bcb0fe42fd4039807242da2eac65f085d165e2e8874b0da61c245a689011982017c650449b81da117424d458f8b960e447df8f4481bb16e42db80dd18f6158c65d4587a08e17422c2c4b71f2915fe29c855f00ae16242d08fcb0be515f647986f08aef361c1cf80b50ec515b635187428aa7175c2d785528ab7116c64342c18ef60b022aac5d7032616bc1d983f10aa71d3439d85dd0bbe0f7c5f087671621153614b80248a97177c2ee8a1680af157c02b85fa8a4b125c176452188b62fc2285cc5318ca31a42ee859e80e311dc22e841d00e1141e2ad85d11e661d2c2cb86d30816288a122c9c3179e309419e8cbe841f420410780b3816609146be44e986861b042f686a70d42406a26fcc71068630ba26ecfa5021111ae2358f7689ab41dc51044d398262fec04b8c0889830acc309446b9d4a07643614405880a273a219c46b0865126e7d290c901d111be2298a3e88db008c04280a102b111ae1a2834717d5115e654811d19951156654845319b9085610a8b39045a2fd2219cb1d06862cba168cca705a22fea182c5ab060910c6297853319e110a61a1905e884f09fc0b685f0856b0ad451e441f994e0ffc664441d88ba401a202cbdb0226332a1e5c5b11f91002e005892c873723646e78cf2858741b421b4067896a00c416183cb0ad20e6c03343cb86920b0c32f856907360f2a1c3c3df070d100e2ee85df18250f962ee85df18150f7e2ee85df18210f5667b843319e10f3e497845312610f2e25a8520877f0e0c65443b38a5e14cc29b8b6487630fb418f4395850e07ac0f78586871b2da41188b3a870f193c3638f3285e7041408382f3059a16b216fc2df15e5051e4a6814712a50976089825c86f30de426e437d86fa29d424e8a7286fb29e45368a6914ce29ac2d7850f0e0a17421bac78d0ee90dc607c82f30e210db62a4857a86cb11cc1718002867f09a479343179ace35da182c5a906f90b96640811317510b7e1cb8ad885a308b459f42b588a629320b7cf3907da16cc2e082db02dd093e24e8549049d0a8e17c82fb00963e5a073c0e714c508564e28bd102263302073c32901ce1944279834d042a283449b8a4313c221dc52d428d974a2aec0ff8ca084c719ac349425f8226394a119c1ff0631039e1948c5705c2171c3cb801d01da039c19085ad09b63dd2118c4970ce108be22a89f082a30d542e5845d06a211dc02c803f07b20e84104802f02a1089658884531619082e4ed845313ad08162e58058838b33fc16f82d08367116c24d41a189a628020cec5db12b1057e5bb8b7d037a2dfa0aec45b045d04fe39f822282370f8c29781790a0221042bf83d5051205fc33240e587de039208cc8e701f2082a072c5af0ba21d2c24c85db0e7a0b641824037806e0d0c1e740e1a0221792049c5a505ce138200ac1f10029020e31c895b062e0a340e2407f83622fc202ec56d060e257443a800306f600ca00ac8f301f2005202dcdfb0dd5014e2ed84991fc501061a08d7d041d00de2fe8b24806b07c400ac7690b5201fa005c347124d0016002800b150e2e544b885d70eaa1abc00a8b05206a068c2428bc4802b00140058a0d000a002c5ca803517060d0c2ef89710bae1d5435787530e021d2c2e78ba5090a2f142c781a312b2122c1b2857717ae0e3400a4035800a002c2eb874b0b9e0cac7d481f1174a00562168bca801700142dd85d10eaa1abc005898f12a200547bf8962802b0014005898f12a2173c195824d0f4e16ec2e887550d5e1d24346874b0dca1a6400a897f06860b6c19a81b30bca209c020830906be1b9c0fc823301c20ad43398675067e18f47fa8657023204fc0d383951ed900562dd85d10e96267c7d481f1085a26fa005c5bb0ba21d543578005001600d43a38037002901160258e04806f0d7c4f082ad13f100d600585bb0ba21d5435780050b9e0cac00a803513c200dc0418202806f1de41af82b714c100d600585bb000a173c1958fa903e2080a00ac00b000a28a2005c5bb0ba21d5435780050016005401a805b0eb2011402e803700a501762dd85d10eaa1abc7bf8b1904622d72022c7590b7617443aa86af008a00dc3d28ade80b7173c1958015006a002c2dd85d10eaa1abc00280c305c63ea47dd8faf006e03e40a6805b068e014c55d85d515a9016e59d85d516a5) (ReplayFast.packedGroup 6 0x16fc1f68052801f01640c88067009a003c52c85a5149a020459f80fd16e1020633484510d7d019e02c8191001e019c287845105b202046c585d10e961d24384814302ee0afc6918609093226520bbc1e51dea236452d41439b1628d4063ca4b07de182431d8a548103143c2e8837d0e961c7c4ee81b10cf62aea033c50f00b2064400782d902ee0ecc22883f100ce020434e85d10bc61e3c310874b092e411439e81e507de0fb45a0408187661c4c1f28f3280cf0fc41d984750d39013602c800f02ee13f2007c423001e13dc532808103c2098a007c0590322003c27b8374801f020402c82f105ea003c01e8793063a0b9c13884f70b5214ec28f806711de17c41c9839d0a8e113c0638143009a192a0a1c50f070e15cc33b40c7836e18fc49d86471272249c49580ad126902062118059001e16a4265852301ea13dc0c8837501ce27945328a4d0d0a297c689849d147a16cc35f85a2801f020406381e1028613dc0028623001d050e063808100b20b9c2d48177213214ec28f8271073a18d42878478818f020407a852b000a031c07c83310285031e1958300810301640c8808109ee1872040c38900b20bc40f0819102ee14ec2f8844f018e113c1d286750a1e0b3c0c98080874b143c1678193010202d21c4c059032203d4002909713fa155c35f425189323f22104cca7046233ca0b7d08f1b160b0c22b8b3f194608246534143800a184c6318b9918da313c5f58c4102de31c205ac52f0a6e29da032c00514c50166211806500b21542032c05900ca0be402583b9021202d40768d98816b019402c82f903da41d41e18143074a13dc84680b4828712a429d86830a3e37dc21740c793fa27943438a2d055a152a040c0810ba21d2434680c70a5e3ccc36d8644818f2c6c5b58f9d160d02060c9808111de151c29b8f3308720f7a040c5d10e9619f411383a707be14dc799405988460164032907501f20cac22480c720aa0f0c00e83f10afe19bc6c58585074a16d404089e514b228f412886d70e1a058c58e8b4b16e2050c5ab42518706103a0b1c1e504a21112040c3f108a217443a587090da61c7c34f816301020e341c48499057e348c47382ed16190afe0d88b32810307940408383057d058e2be81628d3f0fc41be89d911e62adc34f867b951a1e5455945d590f61e522d1cb0916da2c7417687151685112602c84fc84a33bd470c405980b2108a104c2b10a9215ec39787310e3e1c2c1288b43170d0166032832b0baa13dc1e19075211a0d3c46a8059074a02d61ba84e10d7e27f202cc47708ba02d410484490b460f6402c45d5803a0f0c29d83370ba9188e33d8c3117b632a416d85b30c4519ee3738b2f18da2fac33d8c708dcf423c83d82b70a951b6e15b8d26801f003c57a464395d22b3454e8abf07da177c82f462d95b606c455a433193fa0ab4198452b800a18b45798aaf14f241ec29586428d8f00145cc8c6d18e62d0c6384331944228441988a628d7f100c5268a471442297c5088a631a260e5c2de86c68c872bcc55f8a8b153a08b42d986428d47143c1f8869d8ba23ccc3a585dd0b2a177c1f28709022e2fba31aca65145a26c44f282b713fa14c42a5ca3d144216cc83b400f95e62bbc53c8a9d0d7e003a23cd0270326152c33f8f3280cb019417d4439856211e2032c0650656108c063c477018d061621c85fa82430cdc211406585fe019409084f703c228f4526856314b1048627b81cd061e048421181e1207606141d28d8b0a1e17443a587090d3a0afc1f785d10e961b4c6a587090cde16bc70686a311b22864529863514111b1e24e80b08d4706c452a42bf8d3e23640b1c163057d1a7e2428737057d1a762e8874b0e121a740d88a4a8d3b322446c8c8480cb019427e4693879a270a032c2ff03c201941ba8a6504c71a14131893a8d0b297c2de85bf176d0dd61f8850f211a17443a4868d016e143c2e887510c1a1c646c583750cea3ccc3108b430a921a144f3406585fe07b4341856b1bba10bc03286898bea1ef2131c9fd13ca291c5108a5f14220ac416d81ff02260884131830a8d0f14dc2978b72816f24e42878a45143e278c50780b714b91a162bd82b10ce91a0e32f88ee8cff14dc29789fa8bc317842f48b170b3e2c6a33dc2b1001d0136532819b14a2013428046778a5e14dc5a48b551eda2d7a1c3c3870ba21d4430684790af219d415883e313e519d623a86250bba177c5484673869a37720c2c0570afe16840c246638cc62af2325c63f1275187600282d10b660ad65168613056a17b453245fd8bfa28b2260c567210a009411c861c88ff30bc24289cd08fe332222ac2c70b92192a229c2d108aa114c5df8c1309823162332c6131732313c5f58c5918e23104328c5c1028510de21b8c6a867b30bc4e68c7119922f6419e8ce68c9711dc22e864b041119365e689c1022632f2323c5dd0bbe25e2293cf410a4e3d8a260cb571a7a336a168cbfb1752310459f8ca905a21302311cc3116e633a47128cf687ab310431189a287370e6c1ea4585878600742c245d3880611446358c2519d6327c5e7864719de41b42df82db1c4d16362968a64881f41b420745578b6628f2223c5d30e7503a62ab904a80b7425c591805b0b1a41b420586d70da21c34809864d0c8d024e23082fb0126430205ac0e90742432405a88d5088d)))) (q (q (q (ReplayFast.packedGroup 6 0x1e340e485b90b7628120e4c5af0ba2312c3a5874903c627ba0c3c0c719b21dd209cc5af1476295c52281e314c104ce276800e818f003c01684228103159c2578080805b159c01284af058e11dc01680311a423eb200ac00f09e2003c0638015026614ac1988a2c82670194007402d895e1724307865f047e3d3c0168400802b172400a8004818f003c032800505a216cc22a82b4813f07941e5408187ae0e647d640658b9200562b384af0a9a139a007c00f013e019400a88e30a820b2422784f70c32151c04086130272031c52c805302662ea45db81c917b104ce22882db02660ebc12d86d70c9d04ce6538cc919e60fb4099413980a6184c5748a8b153a0b6c0c3413383fe125c11a40c787363092040c065001e005416486190a8e13dc2a0809f018e04cc040850f0ba21d4409c814f075e28220a7cbcb174a06f45e241398a1e0b6c2e887510e921a3412783af06f9020628782c90c32151c27b85410102057a099c01509ee275c28781b113b9031e04f850f001e0054471844f00ca0b242a080f31b16186427b8547026604e40a780c707122822063c5af05b617443a8874904b20ebc06342598ea21d241d7868d1f3a32620a7c50f0b5e121416d85d10e921a340fb81b1018d04e6287813913ae064412c814f05b6274a0a7c5af029d096624c849d15c5053e34583af13b904e655d8ae515d60bd456441338a1e2754040848516f22ddc1d88b7e810317443a88719007e0ebc32c8c1e807f04cc5fb401588460054029809f0c260204032800f069e1a04821812301ce28840a7845114b20b9423b845d007e0e4c50882db04b201f412b8cc51c3204e212ccca31952095e12c82571685053e51086130a8607c419b84ab1cc213840298a5f142202de16d81ff093a08d417685490d1e101418540158846020404f80150a9e196c330828d0ded0056007809f0102053c2878015016e0aec1c38a08857717443a587490d1a3e742168a52816f027c0408015016e093e2878202802b003c04f8081029e143c2a181f1066e093c05b82bb0ba21d2c369801502322eaa15dc1f10a8617443a587510da61c6400a8119195a2d0c658428d9ef6411c5a140b78a1e280c2e887510e3202dc5a18a36816f143c2e887490d1a02da127c1f10a86143c24285d105b61d2c3a486d30d1a07dc08c8015195d07de14687370615053e287814f089e153c32d8865057607da0a7c50f029e3a6412781f713fe0aee2e8874b0ea21c6415d842d183d0aee5a18a1e83ef161c0fb424f97ee308461381fd1809053e287854303e20cdc2e8874b0ea21b4c38c814f03ee005408c8bfc83ef2fe45bb8b4317e9053e5fb8015180902064f2809f001e02042879027029e3a6415d89dc829f143c2e8874b0da6275c00a89d88103274c0078065013e2784288834f0a1e053c0fb89dd010211dc22e803f0726275c4ef811107da182c56541f786ea2a520a7c9e10a860cdc4ea82db029e064408889de83230fbc36f414f95762acc55c8ab107ea2372032c00f013e0194471844f000a17f40fb831d01c330246178c2507622fea032c09f000a014c30985fd001e019483d814f03ee1144293824f0d821c5439786c701c22f545ec8bdb056e0db2070c00520f6184c2fe80e11441053e029861315e62bbc5458a9d159a2afc57a849d05b60fb42d986e080cb027c0078065032211dc22e832b05f20bec0f784dc80cb0014821868100a6184c2fe8a3d1cc216cc0a7806514be28442fe839d05b607fc24e82350a9229921cec39d1855053e0028af315de2a2c0a78a9c873730ac5c3825b185d03862d885270d821cec34786a70e2a1c0c36380e107350e76618856d1685093e1278c248427084c7749000849f33bc6788ceb049e2f3a1c4c3af123d096e24c859d04b50aee2e887510c1a1d2c38f89e113be0aec4f1431d88a229642ef8a3d070614cc82f8ebb07da33120c3caef159a061c55f412194fe06f4540407d99ea332c1df807c813f003c29e8121013d0bc61f783ed147d0b9e23280fe84c70fbc724409f801e14f42f8844f04c60b9c228809f00ce10c45108a5905cb0b9450842d385a6268a172c2db00a6398420183cd073a0b4e0298ca319022afc17282d303fe1844185409f85ce098c007853d0be2113c1c4809f001e0c74178409f947a29640298e61080611442c68a65074a2f5404f8b98874b100c1cec2db07063f8c24b8a5e87130b9c2fe840304c61144007853d0be2113c6158c2517f60e0c1e042e784c6003c173806709f90e1e0d88a02810317443a581b105b6177c2d78a31145e020451b437d94a62904196893286eb2a3454b8a8f05eb14cc0fe42e784c6003c29e85f1089e0b9c1ba831d06fa0bd21bac2f105ce098c007853d0be2113c1be837485e30bc4007437d8bbe143c235858a86eb098c007853d0be2113c17882f58d86143c2e887550d5e142c1af8a57056e2772173c263001e14f42f8844f05ea0c7417383e50d86307c2cf8c22863b16a42d285e5047217ca17ac263001e286417382f18abe14f42c482c50bca16842f9851904d215dc1e182fe85cf11ac29986a2857f06c45f74263801e05de0f880f482870f8c19d408187ea34aa033c55f0c3101666058c0121a625f2029c053176e16f45ea40538b7e1704662400f801e108a026cb3f16122db45a58b710706) (ReplayFast.packedGroup 6 0x352c08c88e7015a127c250830b0086078409d86010442088c30b82af02520182032c53b09ee016c03a8015215a023427f806504ca20ac5818b5116b616ec7bd83e310c23ed43a882a9057211a4233860d0c6634c40bc40658a7602d457f806515f902d67bd87490d1a3e72056c53b09520fbc21a81190726147a046c5df015d014600280310a7605dc27b805b00ea00542ef90ad217601440578b3c80a342b476a8b3516660f8c19d8b30802b14bc00a80510a6e2daa028c08d215a07fc7e9874b0ea21d4c36986e50cd61c0429b8b5516be0fbc473805102320eb41da81e1086a04fc245408d8a5e14dc59e407580b613dc8568075011a30a4049cc170aba2c5a046c4f706b202340498c11180e0b9c60d40939fa61d4430680f50ce623bc2a3857b0af20ac41f18b12811b2c345fc855d17e101d629b85e080cb3f4c3a587510da6183408c81790ce601d202dc4f7016a42b42d7805b0bbe01945768add158e29cc56983e308ca0d143b04065816a42b403285df011a2b8453b8ad715960d142328290811b177c2cf834514e229b40a18a6e80cb177c53580ad1579016e1ac8a93151a2a441738a8e806316bc0078ccd0a4614ec2a1853f0a1e00c42f5855b03661d7402d828d1ef6116c3a6808c80b7362c7ed845b00c900c60078005199a14ec6c5850f0a7e150c29180310126016c07080af160503862eb87490d1a256416d834512c23b345a240af868a256202dc05b015e121424e80e1160e2ef411683970e4103864ac860b068a0e5c57e40af83fe02bc1468741022102be16d8f7b1e661d241a2868d168e0c2c089896280b7016c2428ba715f6152415883450d29016e2d780af051a127463f8c8b00b62cf2057cfa71675024e66685230a76150c29f80310a1e11840da8093184e300c6068bf517023dec1f6874b0ee61b940704093999a14fc29d8093015e12145bd8131170902be666853b0a7e150c05740e1887642fa057c26308c217443a586e5015e0a3446e8c11180e0b6485f82eb21ae04dc86340af8dca1b4c23081b5181e02bc324409397ee2fe41468b768063362c0188093016302c453940939b16143c2d7806501262a2439486a48127064416d809301630d14312409391ba29d2032cabb14d629fc5598ab1093a016e1cb83f5016100c654c8a97153604c454840198b6634ea002c13900320dac032800502ca00642c98b231b160f5407082451cc210a200cc13909e204e40078dcd02ca0194002803100b600a403b801900e639a447087b110d23f4441f81f504b900c6032800f000a0cac09c81651b9a174c84b810d04261144018830f0492387c16c85a5009a0cbc0b181e507461c1c770819d0d1a08b423f405b80ca003c002832b027205946e6828703c2073404980f900b5024e23080930092008a0b2c4f70273019400281b702720f5419e82451cc20c7a09cc1b700ca001409c866518d504e60328005036e061c2288b23208604e4491907d111104e6032816f058e0e8c0db800f199a1514002832b072a39842288b232086362c0b28bfb1752327c1a1813882cb398459190431b16076426f834302c9076616180f9060a0bea0c3cd8b153a061c57441b78846003c03280052086362c230886505a206dc07c843303af2c8c161416f89fa108c1958065000a1fbc847810d036e03e4002843308a605ba0dbc32b001e3b3c0f9809280cb003c032889b08c2108a032c0650846003c666853b09f906766158a9d170e304c61781ff072e3c5a0ccc1db02d5039658c8b11162a039458641858a920e5c1f18502821b184c5778a8b153a2bcc55f8ad905be29e42df849d0b660fbc058408389763cf201ec2b1165d005629b8b06801f003c00a803d0a3a15840cc80830c320d5a041c54101460b1414d827c807b0054007803d010604342768a47147a29641d88a6282ab0e0c640410d8b9214f42b3818502a9039e6208c6b07fe313a041c03d001e005410585c9021a17f40738083149a03f451e416597f60594612418795e62a2c5668abf0ca22b62086c00f002a082c01e84ed08a20434041413985b61cec20f870309323e242e081171901043634086132086298c39d84990e06045c51e4083801e13b452c803d801e13b401e8083204e043432084bb0271043600784ed007a3a64041819d021a28240ec8a02821b16ec2e887510ea61834380818703b228cc420810d02f1067681381b7033a053a0dbc5bb1e66177c2ed803e830b06142f8403d801e172401e80148107005400781d701061dec0db408387e20054007820b1b1613b411780830c8204e62e8874b02721d22041c1870106078c0ee83870b7228120eec5af0b76174410181dd0e95078e1788a2f07ea28c2041cd8b0b5e275411a85b90ba21d2c3a48083090a078c5bb40838b72362c2d7803f057e2d346cb81e7010508d60ec8bec81071c7c24c824d07ea078c39e886b05ba0e5c1bf8082845f362c74c895884171724257853d0ace00940aa843d0635075e2608004830f28645048a41126604ce16d81131d35031e24c876a807b12bc29e85670a360a642734015801e13c4211800f002a031c01e81b7030e04cc073803d036e398452c81c9863e28f20dbd04b036e075a0c3c0c70266061c105876d0a0a08bc84d83cf05b63a6c6288737022611ba0c3c0c71b16061c389878f08ea)) (q (ReplayFast.packedGroup 6 0x2e2118045000a0b8c0058e1f08e6118403f8dcd11360c3c7d78059002e3e6c03e407f800a002c02282e31c3e3f5c239824b09fa172414984e70bf2038a03ecf9f02b617dc249404588460014171800b1c3e1324666401994f22afc57a8019155d01061a38261136e3dfa005c00505c60164020804500ca09b4025800b0b9210ac26c84230be2123426b405984760012022c00b000a0b8c02c804109da0114032c66d0009016600580050e4a00142768059039e381403e82e300ca420203ec5c90ace045203ac23d0c620952033c14518810196059815280b30b8c1a08d7d02a5014e15b8ff10e7234a41d58cfc809b31c41cb8c5880170014171832b1f760104005804d047a3ea40f885851f520b8c7dd804104da09a42fa8588809b0014171832b1f523eec020804b09ee3812005c00506563ea400581f109f9002e002832b1f520b8c7dd8041039e012c702820f095210ac00282e306563eec0208fa9009638142da81cf041e14ec167808920ea03e410985f10786113c2fa8697073e0da400589e513fa01344e78bdb046633d2026c2b11e8e378c1db8f4c80170b3c02685d70cfe1d2c369800b00a61c5a005c1a1001608cc30340539e661b6c283404d93ae06443b940439f3e199a01fc2532181004e22f814b002500d62b58569017100b629e8802800b0014211400f8a76200a002c005001e11dc77b800f000a0cac25f80e905f500562ea8162800b108c002800f11620054016834d058e09dc23d8ef6805b003c6668dcd0a8613f200ac005001e33342918461036a005477b8463005a2e1c5d48bbf16122edc1a2803517b208b41cb860508861ba437680f90e3a1a840b88509026e0ce201ac01516122efc0078ba91516333429d8311179d00b600780051dee118c00a8e61199a148c23081b5080600d402182db005a22b429c8451007e13c4026805305a6058c383870f0dc61a3436c864900e900b60078015000a06d42308ef708c6010c01a8d4d199a100c016854521be138427682db1cc22c8c029805100b20194033849d072e04f2033ccc5012e2722032c9cd012e332202cc05319ae02dc66d4051991a32a465186bd194d00b60078015000a06d42308ef708c6010c16d80351cc22c8c66684030a7600b42288053007e0b4c349805103ca2d5c04b8b4a80a33984591807d0ac632cc0f48cd68087134c4c1403f9386335464f8097197d00d655f895315b2025c5664015806a13c401f8015006a172402885d70ea21d4c306870100860164056909f011d01662eb87530e021d2436e87510c1a1d2c02c81bd017a31fc4d090d3191501662dd85af00fe10b463b8c83018e324a021c5d70ea61c043a486dd0ea218342e4809300b2010c74780bd0c99014601280810e9d010e4dd8cb50266305201ac005002a0144021803f0a1e17443a586e5215a0d6401a815f00ca020c1c281bd15f62e745cd806708ca18140a74083975e2e841738bb880cb023c5e040358a1e17443a486dd0d1a1d2c3a890ad0b5e0d640328083011a0b6c1c281b1006a150403382c903ee0ebc2a38618811b0afc0de8bed21a625da041c05905b602340418f9d197502364cd8c8521a631e2032c06500fe0b6c046406580b20b6c03240ad837a02f45d34093979a02f45e0407f8b7601fa047c1b1173d02360d8899918ee3e34193408381fe1194669832d1355019665a8cdf065a26ca02cc0591829010e01f80150086143c2e887490dba18b40a3806503621c8a032cad121a62b12021c121150500fe00a8005001e3334458803f069a0b1c77b847b04ee00b42788544807f003c00a803f1b9a13f201fc00f000a0054021803f0a1e11840da85af00a2226c77b84630ba21d2c3a487090da61b94346805b00ca192403a848520e62ee203ac2db1f3a0c244d681131959019634c870900ca00d457d4065868a019424290711741019616d8f9d06120854199405b8062192456a907315a1014600a84fc807f143c666852308c2014444d8ef7007e1744231874b0e121b942fb805b0b9a41c411280e480b72a5454680fd15210146611875d180e2fe40fe8c28808700542b884fc806b2cdc5998b391a46149200ac4ed000a003c00a85430be200d43f7816d06ce1032018cab1157618145594015802a00c400290ad06b2010c27b908d00a2016c5b58bd3068a020a02dc5b700b60d142678b6f167a3c3c5aa405ba11a362c8568f3280a313dc1ac8043185216dc6168c1118360e5c2e8874b0dca3db460340439b1642b42d78571211a014402d804304ca02bc5b48b3910562c0c5a88b5b072e16ec16d8f7b07de0f8c06a874b0e921dcc304886108ce1ac437284a3094a0aa415c83bb020642fa021c571211a42b40328075011a2bfc582804315f902362db82db1ef607fc146874b0ea21d243a98b5316ba20d441886d30c1a1a3438088e706161404093811a80eb2cec1468afa80cb16dc76a405b8162023c5338a6b14de3c3c53a405180a2024c2b8908d00ca0a3402d82b1163101965bd81311705016e2db828d10c20f8c60c405195322a5c5498a91008712740c2401580620014856853b02ee13dc02d8075002a01440328043160e02d45b540438bbe0d140218f3d17a5010e1a285df0b6e1e646688bc711f623dc0ff82db07de16dc29d85af0bae1d2c3a887490da61b94176866b0d1a) (ReplayFast.packedGroup 6 0x12bc2b380250b5a081406f8242802b13b4001c00506a200140058015000600c421183531c2a172c17084611b9a22b418781cd0086008c17b858e8047118439a803f004610fc14e4003884600cc0188015000a002c2e582e108c233342a281ef03d606a4001810505ee3dd41c8400388c21cd40ba80031f1e00bc07b8042800711340014033884600540f681f1001600142e582e121ae11846668355098e16b42f7803305ee02fc03e403380461cd402b4031800a0d440058005002a00642114023807e008c024846c8033172c1708ccd0a7a14ec0e68019020e0bdc014c62f045100662308735007e3e3c23b82050ad60ba200ac00506a2002c00282e105fe172c00a80290032238c2a0842708be05ac06f81988033006427e40298016005429e836280330054005800505c20bfc0838105042d0056211800b000a0b842e58461003200c444d80150ef600a402e85ac802b0064005800505c20bfc2e5803108c2226c1a98247065e33342918355020a03e417c8bb3053a06bc231847721be05640b9807b0b020c4c01984950b36014c01e804d002a0dc436b86d10e1a1b8c02890730411014e2ad84970c4d00ce0198e611646013400a840b0da21b8c3388051997e33543028cee802b323464f8b3f17f60054653404d95d22bcc18f8abe806700cc01e85eb2072189c74f8c450386086410f8317071900f66c589590c6e0fdc80183fc8067175c3a587090da61b9402d403189fa006600285cb0016333429d8fdd176614fc167852306aa0b8417f8107020a03e417c83530626077c16081591b16014401982cd00621ef4052835b010a066c02c8433164600640298c73165e013401e80ab1bc9014e393805306ba332c65485650d4d01662eb874b0da6016403285eb06e218da02cc7550d5e1d2c36980590cc5014602e84c30b5900c600285cb0016333429f853b05c20bfc08283530ade17ec23181071fba0be418981df0582362c07c8bb305e60b341f5803100a217ac2198637078a0fda028c00b199a14ec00282e105fe041c2e5853f06a63f7417c831303be0b046c5852301f22ecc03281d700a101962eb87550d5e154c81c90250eb900c600282e105f20bfc5d985cb00621d2c2eb8b23003100c636986e50062016622d837080af0b34001400b800a0d4400580050b960b8402b804b05ee042421582a301da0c8426d81aa80af108c03284f1000a2ecc032800b0b960b841aa806b065e0d4c03385851a1e14e402c8057059602e2033c4f700cb002c00285cb00fe0194025842b092a12bc253834b03c2108c0a8808c80cb00141708ff300c9009625780250b5901960028bb300fe002c07c80650106019c81380811d32022439686430c26039c22b82b700e102062a184a70995019e00282e10b96002c0418bb300fe0f0c07c815109da3e6c2d68495011e3a6422883f11b1602042fe8e61086e29945318fa11dbe019c0aa82b7023a2afa047ce9908a20fc46c580811cc210dc53184d500cd020e002808300c9022623585fc80cb00145d9807f00160b84203842303260f0c0a88f9b1232019203fc00b000a172c170807f00960bdc08482a301da06aa03fc00500fe002c1708089084600742e5815102d616142a1844a81130014041cbb300ee002c1e182e10a7a172c21183550be20cdc2468f9b0bf6144c01a827b01a609fa03fc00b000a2ecc03f8089211a064c1e180f90846126c0414089800a172c005807f01d612a427e407f89fa002c1e1807f211a00145d9819301f2108c0a880839b160fc409a82c3147901de03b8073013a02a413c407fa13209c407a4029805200ac25b400b800a0d44005405d804e00ac20040458ac23eb2005c00b08450096012843d1bad002e022800b03c2001462b82e100ba1da4105815109e23a641f884511b1602042fe8a5904a2298a02ec00b00fe0734187804500ba0014200815108ee009203fc4ed008b108c047800b03c201742d383eb008a001462b807f09fa03cc2f983f10112037404185e90b2e1b0a044c08914b1023e00282e10ed201fe005805d0b4e0114002807f061e073427e84010be6054203fc00b000a315c0c985cb06aa132427b82cf066e17c481d83f1091a124406b85fb00fe362c846895914ca28f451685b30bd901fe84c803480fb169c1708f45053e0842032c15100fd0176211805d000a0b842e585ad092a315c226800b03c20194257807d011a238c246851c811b362c74c83f108a202042fe8fc914b10206235895880fb064c278807e80cb00142e5800b03c2108c17085ad089a017424a804518ae0fc4040835300fa01940418a591cc202260e48a62810703746c589590a52080a040c05d09f901fe3378d8b07e211442aa8a591cc2298c4f28fa120e20c7c59f407d896a157c2bb8d1080cb17a42fe8c450d85017600282e10b9616b462b84c51d9d01160028351000a0b8417f81cf02d6001417080450ed20bfc13682690416016427e4045800a0d4400581cf0cbd002e0028c571d9d00160028349000a0b8c239800b008a387c0a6845f10ea0d040e8825300060c1c4ae851700b901162118005008a01940f7800b08ee107419581091f7501c62288f9301cd011600282e3008a0cac2a840598abe1622022c04500ca07c4002832b06450116002806503e607b4005847300e2108a01ec7270079))) (q (q (ReplayFast.packedGroup 6 0xa941408a32801b1c940e0804680130ca4000cf130002003478b4001807e006c75880071e32033400083d7004d000678a8d710052006c75880091c22000424080990e7e3a42000c0071e323c4c843861b0cae0f1c02a802900363ac406680790002005405c828300723a44220805b074600bc00f837b006a3e3c2568084807301b40bd80648053006c7588f19019a001c013cf1b02fe120c0d380071e26195480c90871ae1006e78c8f15000e3c4c6b8908720320324027803d1bb200040138e531e7600a40c4812300363a44036803903063c6c1a980ca80730f1c03c80010d6e0a0c05c83d91e3a01641448f0504d63c2a013c3c7004e001c7898d71210e18547fe90190192013c000865d1e36123c04c80cb1d220a0c03681810d6d009e0048e1101b2036c013402981de3cea00ac007032e063472982d71d6100260048421000500460088ec880133c640148d711e26002400083b720d63762004c0071e26421c30d86570c2a41647fe8eb1019a03e400083b71bb205840b68e9100da05ec0d384831e36345c72980090ab23d4400a89a107523a72014cf191e260004438818b037500560668007000235c4027803b210e069430a861b06b2195c0d383e10c520a0c15582d51e1500260ea85f0800f3c64003801500123ac40008029092206ea003c015007200247588087000200540048eb1005206e4029808b012a0d6401c824d0be206a413a8f0b0ff20af40034029801200a47584053802a00e40048eb1010e00e46b880c906b23c541e38055035217c476c826f04ea014a014c1891ca600e46b881290051005601c80091d62059c7088d710252005472940539e161fe47428f0480531d5c70840279e76394a004c0091ae100361d48f188013066c18c81950336009a000c03f000202840148f1900123c6c0688eb1090602ec729831905ae194c0088f1480133c4c78c8009076e00346ec404d800a254a014c0f120c5002601480010b5216940508009063100a678980a50146028411b80291bb10006000803e80530edc78c4001800203440148f13001b034c7858d711e323c5405d803b00c2187c80c86cd001a15d4026400d9e32034475880d31e160f1c02a80bb07520fa478b848101323a44036817b001a01362fc8f1c80533ac40148d708003000405080a3014a3c6478d84831d6208dc01cc0391bb10006000803f9bb200f678c8039876e3c4a000cf151e3600043dc40079ae21fe401c8ed880030344758817f01a63c2c02a8f19079202ec00083e9019e15c478e803f1e0a19e401e9009000d00fe6fb83790bfd00f61b98f12800f3c640698f0b019e3c741e480bb0efe0fa42b880d11d6205fc6b880a501420e2c3958417099a394c2ff8f050c061bcc23884251f020e7c2d6802f0b960492000c0d11d6235c402a8f19079202ec364800101a63c2c0528289050a3c7478285150d120e82000c0010b0600f418c4001809e1b2c3649019000e0004030403d831e3a42014c319025a345c7084027863204b405f8e10804b16c4296874280270fe481e400f8006009c02980250d5a0ab485690270bd6004c0f081e5035a0c342c8835f0d4e1a6400780568027009c02980250d5a0ab4856824d204e113c2f385eb0026029c014859106be00fc35382270cfa1a64133807b0faa01f419a813702e6013406040298b8e0c9417083dd1f9e012c014803c80af014c0128027049a409c061815d122201f2029c00309f20ca42798413204e42b4013824d0026055c08f86ad00ce164410981ff08b6116403b825f18ed00ae15881e506dd009e01580270006014c2c8844f215a409c47184111d8a05743568329069213cc209806904ae05041ca839308fa018a029c44f00062194033402b800600ac0134029864a0b840e28029045500ae8568073089e179c2f584110d5a3b14432815d035a126401282b70056164436a8056805710443568025056e113c8138865035a3b140ae84990b86179c2f58303014e1b5425e81e1204a1aa4355870b0c1a2d0c2bd84130a8e014c083829300fe00ac2e2407f829a0b8c82d8364804b1164012407d88b2148203bc459133101ce22788e3004d01c62e3801d864a0072035c38305de235a033c3250b8e13cc00e4065818a38a202ec96b07c625ca02dc4411b0d0166037869a80af052425e40498b860122029c0030bb20c02028c52d088d013605180a106ad01260ca863880233ff4359841707a2004432e40459a5a0a5405082d4808309cc167403f855a0102019c2a100570a5c81e4029841a00aa00ec2e1003a3f3c01981eb07b900761708029003a0bf40e6803d8e6608a2014c2e107ba3f3c08381050051007600e80339eea0ef4114403187062512015c5c70b4e16ac7a2402788b2116c59a402588b630da011c535013d00862ef84e8802b065400a40198b6207a200ac3152045002e14a8020800b173c001c423000a0d4400285cb05c2005400c81ef03d618f400a800b003211840d48003058e00141a9835505c209dc3c4802700561cd417b8401072202440974019801600546e68003058e00141a98355176601dc0d7904b04ed005600a8003000a002c66684610b96008c00c830f039a151428e847708023e3c1298fea8047333423082e105f20bfc08380230a8a1474189804509660a4c2588073091e0a9a011c3530b96) (ReplayFast.packedGroup 6 0x17e473b84d10dea067c4ce40118a1a00048118d4f043a399410d8e470026397c14581c71cde0dcc7ec8011003639dc24185f91ce9004e6f08241067d004606483c700760dcc0fd81ff03f2099439581010d6a402430086b701f60fcc0cf904108150036003801f006e00840078009000a408c7ec850d000200340088013022600a40fd810b021e07e41328cbb19860f9c1f0862b0d6e40241c783771eb1004e010801307c62ed2009c021000a0044009801509ca2f4a00ac3ed0b66143400090230032102479c838101f2049c094801519f6363437c8417083220540e580170bf2365200cc52d07da16cc001850d00021b5c36886d30e1a183437d80150336068c09588cd19f636341c084190396005c2bd82a5043222dc4808b92802f0a3c00d40158912105c6c68ec300161f62009c02107c62f32008c50d004200441f18ba68023044c0148c7a801b007c2868001000e00240028031006e000c010801f0a1a00040038009000a00340ff89bd037e271a006c021003e0172002c02107c60012004c003004200dc007801f20461434003800908c640f42a38011000a00ac04d80f90026003424540138df61bfc369860d002615e479c852d1589004683f8f4d00163b1c006cce11b2239cc7af80c5007604ac0084009804200dc007801f20461434003800920fe0014015809b090e03e437d86ff0da61834006801394fe2ae455b8ab1022614b42bc8e5909a239f2006cf39158e08c45624009803e408c7a680090006002c2868ec7000233846c88e731ebe0a3c062817d06e6134413283d280133d942fc8f66800f000c2e18037000e13cc00e4007806e0084001800d06520d24009800f0012177c2d9800713660fec4b589b9002a2692003c003001a00242d983490026177c0078329004600dc0108007000a2a0456e8adb1586005600a82db092e16fc1f681e10d9e0c0436c8c60800f003401180370006001c5e0802f19bd001e00680030012408c011800700122eb401184e5178500561f68dcf00321c3c16c86d91025001e194800703fe32dc08983831cd9003600180230a1a00545528b8f18ba07fc0064015800613e400185d9000613cc001801500260d0c2ef803506b2008403890230066003c00485b3004a009c3fc81e1002d0096001802100e200541ac8044802f00040ff8bc700a22f0200ac03506b200841a88023002a00b47dd8fa901f2078401b800f0012005c0208027004a07fc5e38bc1175a05a46e74027936a33945e1878b196d005e0018023002a0b8c2398fbb1f5200dc2e185f10072169c0e9801700963fac1e183b90d8a010a00bc16d004e005a01cc0030be20b8c7dd8fa90b86012c2d680eb0856200c0b68027080100de27c8002806b00d40118adc806b000c56184f90012139456d4031933a07fc4b4402d8006012483a8fba8057000c210894b000600b4002802b006a2532016c0030842252c0188459005900c649285dd0bb625241008950805b00ac4a68533005a16c43ad86d9128e25140188fb0806b06fc4a2402d928a000c016893d068e0d1401a402d924a10844a5803712860d0c4a08947005625341f6831f037e2544002802d00e900de015894d006217ac2f1834900ce13cc4a08947127e253c16d8206806b25041a48942805713e40264005800a2bd455e8acb09e62bb427c84e515cd004e001801309f23052009c01317c613cc60b8329152612e40338b7d042600a2009ca9306b2007c5be8035182a001460e801317fe17040158c1712f6002402f811307da1b4436e90c5083500ae5ff8497005500d600284f91839007e00184f900cd004e009801e805f07fc003c329000d004e2758c150026306424c8bff0057138c00440138ace13bc015853d095e146c11c8012805700dc2758c1517c6306c15b8009001e1b5408b852d0b6216547c9401f98362f8c5be8c1700562c4c00f80051839007e60d852f056e00245be8359182e13e460a838300d600bc0f085470a923064009853d008a007a017c3db11ca235a014c1ff0001006e6e984d111261aea004c00900060c94170801b05f1009e3de836080132e7c0118f8d0012000c194802584260002004cb9f0006002464784eb1f1a1434006c5d9000100260048b350006006c00684f31921006e00d802389e6000a00dc01b000613e4038401b973e3ba47c680150001002600d8c3706960022003c213000d002600d8c3700120d14012400980423254298801b186e003c00480230e76177c012c34917e1008e2d785b1192e13e46474009803630dc5cf874d1ef6325c27983291f1a084c004402189f6000a00dc0030042325455a82ad00362e7c12684f509de323c6488f8d03ca105483c402180422ad42cc801b173e0d1c63b90250d521a44766899880430acc298857100360d1c1ac824d001e0b3c7c98b9f0b62323c2758f8d0a1a346200dc01b06a22fc200dc347001e177c0108c950a620acc35c8021192a0acc2ef8359049a003c192801a8043177c0018ab5068e003c27a84ef191e324424b802280370b3c6928d3a801b30dc25c84cd001e2ad400d8bf10bbe0d0c0068c95004a1a347ce8b9f00e2000a006c00d0005007e14d827a80373ea400ac5d90005003661b800d0686439c5f8400d986e0c345cf85b10a661504007800d00422fc2006c00f0e4a003464985db1f26)) (q (ReplayFast.packedGroup 1 0xc2ec800309e60034003801f006e000c0078009000a408c28680011cda39bc6a780c9043a086c7328e470026397c037828b001638dc2418e750022) (ReplayFast.packedGroup 0 0x30842))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28466 : (runProg 6 (evenMask 217) (s28466,get4 s28466 0) p28466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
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
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u102 := (R u38 Z1924 38)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s28466 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4171 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z930,(R Z4953 u14 14),Z930,Z930⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5553 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨Z294,Z4408,Z294,Z294⟩,⟨(R Z1128 u94 94),(R Z5095 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2454,(R (R Z5759 u106 106) u107 107),Z2454,Z2454⟩,⟨Z3534,(R Z7278 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z462 u14 14),Z4675,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5216,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2735,Z6079,Z2735,Z2735⟩,⟨Z3762,Z7556,Z3762,Z3762⟩⟩,⟨⟨(R u7 Z716 7),(R Z4823 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,Z5426,Z1720,Z1720⟩,⟨(R u116 Z2905 116),(R Z6823 u68 68),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4222,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4977 u14 14),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5573,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3372,(R (R Z7132 u28 28) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z320 71),Z4458,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2522 57),(R Z5779 u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,(R Z7383 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4722,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1391,(R Z5238 u107 107),Z1391,Z1391⟩,⟨(R Z2771 u125 125),Z6469,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3805,(R Z7612 u99 99),Z3805,Z3805⟩⟩,⟨⟨Z775,(R (R Z4865 u76 76) u106 106),Z775,Z775⟩,⟨(R Z1920 u102 102),(R Z5467 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2955 121),Z6886,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4028 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4316,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1067,(R (R Z5023 u14 14) u107 107),Z1067,Z1067⟩,⟨Z2336,(R Z5615 u106 106),Z2336,Z2336⟩,⟨Z3428,Z7202,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z337 7),(R Z4580 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1207,(R (R Z5157 u84 84) u107 107),Z1207,Z1207⟩,⟨(R Z2586 u52 52),(R Z5807 u107 107),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3672,(R (R Z7445 u28 28) u98 98),Z3672,Z3672⟩⟩,⟨⟨(R Z623 u14 14),(R (R Z4754 u76 76) u84 84),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5277 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2813 126),(R Z6735 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3839,(R Z7673 u104 104),Z3839,Z3839⟩⟩,⟨⟨Z811,(R Z4891 u76 76),Z811,Z811⟩,⟨(R u38 Z1950 38),Z5488,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u57 Z3034 57),(R Z6907 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4070 u14 14)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4356,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1098,(R Z5051 u14 14),Z1098,Z1098⟩,⟨(R u126 Z2390 126),Z5635,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,Z7232,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z398 1),(R Z4616 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5175 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u116 Z2648 116),Z5839,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3719,(R Z7502 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z683,(R Z4779 u76 76),Z683,Z683⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5296,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2856 127),(R Z6782 u68 68),(R u127 Z2856 127),(R u127 Z2856 127)⟩,⟨Z3876,(R (R Z7754 u28 28) u104 104),Z3876,Z3876⟩⟩,⟨⟨Z864,(R (R Z4917 u14 14) u84 84),Z864,Z864⟩,⟨Z2038,Z5513,Z2038,Z2038⟩,⟨(R u62 Z3181 62),Z6976,(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4180 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z4960 u14 14),Z940,Z940⟩,⟨(R Z2157 u44 44),(R Z5557 u107 107),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3327,Z7082,Z3327,Z3327⟩⟩,⟨⟨(R Z298 u102 102),Z4416,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5099 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z5764 u106 106),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3550,(R Z7286 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4684,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5220,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2744,(R Z6215 u104 104),Z2744,Z2744⟩,⟨Z3776,(R Z7573 u104 104),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z736 71),(R Z4830 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1782,(R Z5433 u106 106),Z1782,Z1782⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6838 u68 68),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4230,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z4987 u14 14),Z1025,Z1025⟩,⟨Z2302,Z5578,Z2302,Z2302⟩,⟨Z3382,Z7162,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4556 u106 106) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1189,(R Z5122 u84 84),Z1189,Z1189⟩,⟨(R u121 Z2538 121),(R Z5786 u106 106),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3616,Z7400,Z3616,Z3616⟩⟩,⟨⟨Z548,(R (R Z4736 u14 14) u76 76),Z548,Z548⟩,⟨(R u90 Z1433 90),Z5242,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6509,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3823,Z7620,Z3823,Z3823⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4874 u76 76) u107 107),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u38 Z1925 38),(R Z5471 u106 106),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2962 121),Z6890,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4334 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1074,(R Z5029 u14 14),Z1074,Z1074⟩,⟨(R Z2345 u125 125),(R Z5620 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3439,(R Z7207 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z341 7),(R Z4592 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R (R Z5161 u84 84) u107 107),Z1223,Z1223⟩,⟨(R u116 Z2599 116),(R Z5812 u107 107),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3689,(R Z7450 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z631,(R (R Z4760 u76 76) u84 84),Z631,Z631⟩,⟨(R u127 (R u95 Z1583 95) 127),(R Z5282 u107 107),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2826,(R Z6751 u68 68),Z2826,Z2826⟩,⟨Z3858,(R (R Z7690 u28 28) u99 99),Z3858,Z3858⟩⟩,⟨⟨(R u1 Z825 1),(R Z4896 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1986 7),Z5494,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6912 u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R (R Z4088 u14 14) u107 107)⟩⟩,⟨⟨⟨Z194,Z4364,Z194,Z194⟩,⟨Z1103,(R Z5059 u84 84),Z1103,Z1103⟩,⟨Z2405,Z5640,Z2405,Z2405⟩,⟨Z3506,Z7242,Z3506,Z3506⟩⟩,⟨⟨(R u65 Z418 65),Z4640,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1276 121),(R Z5181 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 Z2693 116),Z5850,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3738,(R Z7512 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z691,(R (R Z4803 u76 76) u106 106),Z691,Z691⟩,⟨(R u95 Z1638 95),Z5303,(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u127 Z2865 127),(R Z6795 u68 68),(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z3881⟩,⟨⟨(R Z885 u26 26),(R Z4923 u14 14),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2055 u36 36),Z5517,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u62 Z3192 62),(R Z6995 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R Z4138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4195,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),(R Z4964 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2162 u44 44),Z5563,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z309 7),Z4438,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R Z5107 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u108 Z2493 108),(R Z5769 u106 106),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3575,(R Z7322 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z500,Z4698,Z500,Z500⟩,⟨(R u95 Z1368 95),Z5227,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2757,Z6271,Z2757,Z2757⟩,⟨Z3783,Z7587,Z3783,Z3783⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4835 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1791,Z5437,Z1791,Z1791⟩,⟨(R u57 Z2940 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4237,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z5013 u14 14) u106 106),Z1044,Z1044⟩,⟨Z2318,Z5584,Z2318,Z2318⟩,⟨Z3388,(R Z7183 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),(R Z4564 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1195,(R (R (R Z5148 u84 84) u106 106) u107 107),Z1195,Z1195⟩,⟨(R u121 Z2547 121),(R Z5793 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,(R Z7413 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4743 u14 14) u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1464,(R (R Z5268 u106 106) u107 107),Z1464,Z1464⟩,⟨(R u62 Z2787 62),(R Z6653 u104 104),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3828,(R Z7635 u98 98),Z3828,Z3828⟩⟩,⟨⟨Z798,(R Z4880 u76 76),Z798,Z798⟩,⟨(R u38 Z1933 38),(R Z5476 u107 107),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6895,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4342,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1078,(R Z5040 u14 14),Z1078,Z1078⟩,⟨(R u62 Z2351 62),Z5625,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7216,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z362 71),(R Z4600 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),(R Z5166 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2632,Z5820,Z2632,Z2632⟩,⟨Z3707,Z7476,Z3707,Z3707⟩⟩,⟨⟨Z646,(R (R Z4764 u76 76) u84 84),Z646,Z646⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5287,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2832,(R (R Z6756 u68 68) u98 98),Z2832,Z2832⟩,⟨Z3862,(R Z7712 u99 99),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4904 u14 14) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1995 7),Z5499,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6940,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,(R Z4100 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4388 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5066 u84 84),Z1114,Z1114⟩,⟨(R Z2425 u63 63),Z5648,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3519,(R Z7251 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z427 65),Z4654,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1316 90),(R Z5187 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z5860,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3753,(R Z7517 u104 104),Z3753,Z3753⟩⟩,⟨⟨(R Z701 u94 94),(R Z4809 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨Z2878,(R (R Z6808 u28 28) u68 68),Z2878,Z2878⟩,(R Z3939 u107 107)⟩,⟨⟨(R u90 Z908 90),(R Z4929 u14 14),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u57 Z2091 57),(R Z5544 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7024,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4214 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R Z4973 u14 14),Z971,Z971⟩,⟨Z2209,Z5568,Z2209,Z2209⟩,⟨Z3353,Z7112,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z316 7),Z4450,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),(R Z5111 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2512 57),(R Z5774 u106 106),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7333 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z515,Z4703,Z515,Z515⟩,⟨Z1375,Z5231,Z1375,Z1375⟩,⟨(R Z2766 u125 125),Z6405,(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3789,(R (R Z7592 u28 28) u104 104),Z3789,Z3789⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4861 u76 76) u106 106),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1897,Z5441,Z1897,Z1897⟩,⟨(R u57 Z2944 57),(R Z6871 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4024 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4242,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,(R (R Z5017 u14 14) u106 106),Z1053,Z1053⟩,⟨Z2323,(R Z5611 u106 106),Z2323,Z2323⟩,⟨Z3422,(R Z7194 u98 98),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z333 71),(R Z4574 u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1201,(R (R Z5152 u84 84) u106 106),Z1201,Z1201⟩,⟨Z2560,(R Z5798 u107 107),Z2560,Z2560⟩,⟨Z3647,Z7422,Z3647,Z3647⟩⟩,⟨⟨Z615,(R (R Z4748 u14 14) u76 76),Z615,Z615⟩,⟨Z1472,(R Z5272 u106 106),Z1472,Z1472⟩,⟨(R u126 Z2800 126),(R Z6719 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3832,(R Z7646 u28 28),Z3832,Z3832⟩⟩,⟨⟨(R Z805 u76 76),(R Z4886 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u38 Z1939 38),Z5482,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z3021 57),Z6903,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4056 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4350,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1084,(R Z5045 u14 14),Z1084,Z1084⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5630,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3473,(R Z7222 u104 104),Z3473,Z3473⟩⟩,⟨⟨Z387,(R Z4608 u107 107),Z387,Z387⟩,⟨Z1235,(R Z5170 u84 84),Z1235,Z1235⟩,⟨(R u116 Z2640 116),Z5832,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3713,(R Z7491 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z651,(R (R Z4775 u76 76) u107 107),Z651,Z651⟩,⟨Z1606,Z5292,Z1606,Z1606⟩,⟨(R Z2849 u63 63),(R Z6763 u68 68),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3868,(R (R (R Z7741 u28 28) u98 98) u99 99),Z3868,Z3868⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2019 71),Z5504,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6961 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,(R Z4108 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4400,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),(R Z5071 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u127 Z2435 127),(R (R Z5755 u106 106) u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3525,(R Z7266 u98 98),Z3525,Z3525⟩⟩,⟨⟨Z440,Z4662,Z440,Z440⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5209,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z5963 u68 68),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3758,(R (R Z7526 u28 28) u104 104),Z3758,Z3758⟩⟩,⟨⟨Z705,(R Z4818 u76 76),Z705,Z705⟩,⟨(R u65 Z1703 65),(R Z5422 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6813 u68 68) u104 104),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R (R Z3974 u14 14) u76 76)⟩,⟨⟨Z919,(R Z4933 u14 14),Z919,Z919⟩,⟨(R u57 Z2100 57),(R Z5548 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7042,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩,(R Z4164 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4172 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R (R Z4956 u14 14) u106 106),Z932,Z932⟩,⟨Z2141,(R Z5554 u107 107),Z2141,Z2141⟩,⟨Z3321,Z7069,Z3321,Z3321⟩⟩,⟨⟨(R Z295 u102 102),Z4410,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R Z5096 u84 84),Z1129,Z1129⟩,⟨Z2463,(R Z5761 u106 106),Z2463,Z2463⟩,⟨Z3545,Z7280,Z3545,Z3545⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),Z4677,(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1341,Z5217,Z1341,Z1341⟩,⟨Z2740,(R Z6195 u28 28),Z2740,Z2740⟩,⟨Z3763,Z7567,Z3763,Z3763⟩⟩,⟨⟨(R u7 Z720 7),(R Z4824 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1729 38),Z5427,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2908,(R (R Z6829 u28 28) u68 68),Z2908,Z2908⟩,(R Z3984 u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4224,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4981 u14 14) u106 106),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),Z5574,(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108),(R u108 (R (R (R Z2291 u76 76) u106 106) u107 107) 108)⟩,⟨Z3373,(R Z7134 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z321 71),Z4460,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5119 u84 84),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2524 57),(R Z5781 u106 106),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3613,Z7385,Z3613,Z3613⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4724,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u90 Z1421 90),Z5239,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2772,Z6471,Z2772,Z2772⟩,⟨Z3806,(R (R Z7613 u99 99) u104 104),Z3806,Z3806⟩⟩,⟨⟨Z777,(R (R Z4866 u76 76) u106 106),Z777,Z777⟩,⟨(R Z1921 u102 102),(R Z5468 u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2956 121),Z6887,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1070,(R (R Z5025 u14 14) u107 107),Z1070,Z1070⟩,⟨Z2339,(R Z5617 u107 107),Z2339,Z2339⟩,⟨Z3430,Z7203,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z338 7),(R Z4582 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R (R Z5158 u84 84) u107 107),Z1210,Z1210⟩,⟨(R u116 Z2587 116),(R Z5808 u107 107),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3675,(R (R Z7446 u28 28) u99 99),Z3675,Z3675⟩⟩,⟨⟨Z625,(R (R Z4755 u76 76) u84 84),Z625,Z625⟩,⟨(R u62 Z1504 62),(R Z5278 u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2816 126),(R Z6737 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3840,Z7675,Z3840,Z3840⟩⟩,⟨⟨(R u1 Z814 1),(R Z4892 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1977,Z5489,Z1977,Z1977⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6909 u98 98),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R (R Z4082 u14 14) u106 106)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4358,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1100,(R Z5052 u14 14),Z1100,Z1100⟩,⟨Z2401,Z5636,Z2401,Z2401⟩,⟨Z3501,Z7237,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z402 1),Z4624,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5178 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2652,Z5841,Z2652,Z2652⟩,⟨Z3733,(R Z7504 u98 98),Z3733,Z3733⟩⟩,⟨⟨Z685,(R Z4780 u76 76),Z685,Z685⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5299,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2859 127),(R (R Z6783 u28 28) u68 68),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨Z3877,(R Z7756 u28 28),Z3877,Z3877⟩⟩,⟨⟨Z868,(R (R Z4918 u14 14) u84 84),Z868,Z868⟩,⟨(R u38 Z2044 38),Z5514,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u62 Z3183 62),(R Z6982 u28 28),(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4182 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R Z4961 u14 14),Z943,Z943⟩,⟨(R Z2159 u44 44),Z5560,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3328,Z7084,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z304 7),(R Z4430 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5100 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5765 u106 106),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3555,Z7301,Z3555,Z3555⟩⟩,⟨⟨Z496,Z4686,Z496,Z496⟩,⟨(R Z1365 u28 28),Z5222,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2748,Z6245,Z2748,Z2748⟩,⟨Z3778,(R Z7578 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4831 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R Z1787 u36 36),(R Z5434 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2935 57),(R (R (R Z6840 u28 28) u68 68) u98 98),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4233,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1028,(R Z4988 u14 14),Z1028,Z1028⟩,⟨Z2306,Z5579,Z2306,Z2306⟩,⟨Z3384,Z7175,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z326 71),(R Z4558 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1191,(R Z5123 u84 84),Z1191,Z1191⟩,⟨(R u121 Z2541 121),(R Z5790 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3617,(R Z7401 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z551,(R (R Z4737 u14 14) u76 76),Z551,Z551⟩,⟨(R (R Z1445 u76 76) u84 84),Z5243,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2781 62),(R Z6513 u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3824,Z7622,Z3824,Z3824⟩⟩,⟨⟨Z783,(R Z4877 u76 76),Z783,Z783⟩,⟨(R u38 Z1928 38),(R Z5473 u107 107),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2963 121),(R Z6891 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4336 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1075,(R Z5030 u14 14),Z1075,Z1075⟩,⟨(R Z2346 u125 125),(R Z5621 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3441,(R Z7208 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z342 7),(R Z4594 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R (R Z5162 u84 84) u107 107),Z1224,Z1224⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z5814 u107 107),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3691,(R Z7462 u98 98),Z3691,Z3691⟩⟩,⟨⟨Z632,(R (R Z4761 u76 76) u84 84),Z632,Z632⟩,⟨(R u127 (R u95 Z1586 95) 127),(R Z5283 u107 107),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2828,(R Z6752 u68 68),Z2828,Z2828⟩,⟨Z3859,(R Z7691 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u1 Z827 1),(R Z4898 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1987 7),Z5495,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6916,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R Z4092 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4381 u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R (R Z5063 u84 84) u106 106),Z1105,Z1105⟩,⟨Z2412,Z5641,Z2412,Z2412⟩,⟨Z3512,(R Z7243 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z421 65),Z4642,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1277 121),(R Z5183 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 Z2694 116),Z5855,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3739,(R Z7514 u98 98),Z3739,Z3739⟩⟩,⟨⟨Z693,(R Z4806 u76 76),Z693,Z693⟩,⟨(R u95 Z1640 95),Z5304,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u127 Z2866 127),(R (R Z6796 u28 28) u68 68),(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u90 Z895 90),(R Z4924 u14 14),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z2083,Z5519,Z2083,Z2083⟩,⟨(R u62 Z3193 62),(R (R Z6996 u28 28) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R Z4140 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R Z4966 u14 14),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2200,Z5564,Z2200,Z2200⟩,⟨Z3341,(R Z7100 u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z312 7),Z4442,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),(R Z5108 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z5770 u106 106),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3577,(R Z7325 u99 99),Z3577,Z3577⟩⟩,⟨⟨Z503,Z4699,Z503,Z503⟩,⟨(R u95 Z1372 95),Z5228,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2758,Z6307,Z2758,Z2758⟩,⟨Z3784,(R (R Z7589 u28 28) u98 98),Z3784,Z3784⟩⟩,⟨⟨(R u71 Z746 71),(R Z4836 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,Z5438,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R (R Z6845 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4238,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5014 u14 14) u106 106),Z1046,Z1046⟩,⟨Z2319,(R (R Z5608 u106 106) u107 107),Z2319,Z2319⟩,⟨Z3390,Z7189,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z330 71),(R Z4566 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1197,(R (R Z5149 u84 84) u106 106),Z1197,Z1197⟩,⟨(R u121 Z2548 121),(R Z5794 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3642,(R Z7416 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4745 u14 14) u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1469 u31 31),(R Z5269 u106 106),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6655 u104 104),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3829,Z7637,Z3829,Z3829⟩⟩,⟨⟨Z799,(R Z4883 u76 76),Z799,Z799⟩,⟨(R u38 Z1935 38),(R Z5477 u107 107),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6896 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4344,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z5042 u14 14),Z1079,Z1079⟩,⟨(R u62 Z2354 62),Z5626,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3469,(R Z7217 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z363 71),(R Z4602 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R Z5167 u84 84),Z1232,Z1232⟩,⟨(R Z2634 u52 52),Z5823,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3708,Z7478,Z3708,Z3708⟩⟩,⟨⟨Z647,(R (R Z4766 u76 76) u84 84),Z647,Z647⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5288,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2837,(R (R Z6757 u68 68) u99 99),Z2837,Z2837⟩,⟨Z3863,(R (R Z7713 u99 99) u104 104),Z3863,Z3863⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4906 u14 14) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1996 7),Z5500,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6949 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4392,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z5068 u84 84),Z1115,Z1115⟩,⟨(R Z2426 u63 63),Z5650,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3521,(R (R Z7252 u28 28) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z428 65),Z4655,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1317 90),(R Z5188 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z5864,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3754,Z7519,Z3754,Z3754⟩⟩,⟨⟨(R Z702 u94 94),(R Z4810 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1663 1),Z5310,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2882,(R (R Z6810 u68 68) u98 98),Z2882,Z2882⟩,Z3947⟩,⟨⟨(R u90 Z910 90),(R Z4930 u14 14),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u57 Z2093 57),(R Z5545 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u127 Z3254 127),Z7026,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4216 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z4974 u14 14),Z973,Z973⟩,⟨(R Z2212 u44 44),Z5569,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,(R Z7118 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z317 7),Z4451,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5112 u84 84),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u57 Z2515 57),(R Z5775 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,Z7337,Z3593,Z3593⟩⟩,⟨⟨Z519,Z4712,Z519,Z519⟩,⟨(R u95 Z1378 95),Z5232,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R Z2767 u125 125),Z6425,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3792,(R Z7594 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z758,(R (R Z4862 u76 76) u106 106),Z758,Z758⟩,⟨Z1909,(R (R Z5464 u106 106) u107 107),Z1909,Z1909⟩,⟨(R u57 Z2945 57),(R Z6873 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4025 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4244,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R (R Z5018 u14 14) u106 106),Z1054,Z1054⟩,⟨Z2330,(R Z5612 u106 106),Z2330,Z2330⟩,⟨Z3424,(R Z7195 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z334,(R Z4575 u106 106),Z334,Z334⟩,⟨Z1202,(R (R Z5153 u84 84) u106 106),Z1202,Z1202⟩,⟨(R Z2581 u52 52),(R Z5802 u107 107),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3649,Z7428,Z3649,Z3649⟩⟩,⟨⟨Z618,(R (R Z4749 u14 14) u76 76),Z618,Z618⟩,⟨(R Z1473 u31 31),(R Z5273 u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u126 Z2803 126),(R Z6720 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3833,(R (R Z7647 u28 28) u104 104),Z3833,Z3833⟩⟩,⟨⟨(R Z806 u76 76),(R Z4887 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u38 Z1945 38),Z5484,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z3022 57),Z6904,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4062 u14 14)⟩⟩,⟨⟨⟨Z155,Z4351,Z155,Z155⟩,⟨Z1086,(R Z5047 u14 14),Z1086,Z1086⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5632,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3489,Z7224,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z389 1),(R Z4610 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5172 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u116 Z2643 116),Z5833,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3715,(R Z7494 u99 99),Z3715,Z3715⟩⟩,⟨⟨Z679,(R Z4776 u76 76),Z679,Z679⟩,⟨Z1620,Z5293,Z1620,Z1620⟩,⟨(R Z2850 u63 63),(R Z6773 u68 68),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3873,(R (R Z7742 u28 28) u98 98),Z3873,Z3873⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4913 u14 14) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2023 71),Z5506,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6964 u99 99),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4114 u14 14)⟩⟩,⟨⟨⟨Z247,Z4403,Z247,Z247⟩,⟨(R Z1124 u94 94),(R Z5088 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u127 Z2437 127),(R (R Z5756 u106 106) u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3527,(R (R Z7267 u98 98) u104 104),Z3527,Z3527⟩⟩,⟨⟨Z444,Z4663,Z444,Z444⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5212 u106 106),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R (R Z5991 u28 28) u68 68),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3759,(R Z7528 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z707 7),(R Z4819 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5423,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6815 u68 68),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R (R Z3976 u14 14) u76 76)⟩,⟨⟨Z922,(R Z4934 u14 14),Z922,Z922⟩,⟨Z2105,(R Z5549 u106 106),Z2105,Z2105⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7043 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4174 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R (R Z4957 u14 14) u107 107),Z935,Z935⟩,⟨Z2145,(R Z5555 u107 107),Z2145,Z2145⟩,⟨Z3322,(R Z7072 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z296 u102 102),Z4412,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R Z5097 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2469,(R Z5762 u106 106),Z2469,Z2469⟩,⟨Z3546,Z7282,Z3546,Z3546⟩⟩,⟨⟨(R u90 Z472 90),Z4679,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5218,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2741,(R Z6207 u99 99),Z2741,Z2741⟩,⟨Z3764,(R Z7568 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4828 u76 76) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,Z5428,Z1732,Z1732⟩,⟨(R u116 Z2911 116),(R (R Z6832 u68 68) u99 99),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4226,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4985 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2295,Z5575,Z2295,Z2295⟩,⟨Z3375,(R Z7158 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),Z4462,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1182,(R Z5120 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2525 57),(R Z5783 u106 106),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3614,Z7387,Z3614,Z3614⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4733 u14 14) u76 76) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u90 Z1424 90),Z5240,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2774 62),(R Z6493 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3808,(R Z7615 u99 99),Z3808,Z3808⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4869 u76 76) u107 107),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1922 u102 102),(R Z5469 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4032 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4330 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R (R Z5026 u14 14) u107 107),Z1072,Z1072⟩,⟨(R Z2342 u125 125),(R Z5618 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3433,Z7204,Z3433,Z3433⟩⟩,⟨⟨(R u7 Z339 7),(R Z4584 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,(R (R Z5159 u84 84) u107 107),Z1212,Z1212⟩,⟨(R u116 Z2590 116),(R Z5809 u107 107),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3677,(R Z7447 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z628,(R (R (R Z4758 u76 76) u84 84) u106 106),Z628,Z628⟩,⟨(R u62 Z1509 62),(R Z5280 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2821 u102 102),(R (R Z6738 u28 28) u68 68),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3841,Z7677,Z3841,Z3841⟩⟩,⟨⟨(R u1 Z817 1),(R Z4894 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1981 7),Z5490,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z6910 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4084 u14 14) u106 106)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4360,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1101,(R Z5054 u14 14),Z1101,Z1101⟩,⟨Z2402,Z5638,Z2402,Z2402⟩,⟨Z3503,(R Z7238 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z405 1),Z4631,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5179 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2657,Z5844,Z2657,Z2657⟩,⟨Z3735,Z7506,Z3735,Z3735⟩⟩,⟨⟨Z687,(R Z4781 u76 76),Z687,Z687⟩,⟨(R (R Z1632 u28 28) u64 64),Z5300,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u127 Z2860 127),(R Z6787 u68 68),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨Z3878,(R (R Z7760 u28 28) u104 104),Z3878,Z3878⟩⟩,⟨⟨Z877,(R (R Z4919 u14 14) u84 84),Z877,Z877⟩,⟨(R u38 Z2046 38),Z5515,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u62 Z3190 62),Z6986,(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4184 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R Z4962 u14 14),Z958,Z958⟩,⟨(R Z2160 u44 44),Z5561,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3335,Z7089,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z305 7),(R Z4432 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R Z5105 u84 84) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2481 108),(R Z5766 u106 106),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3572,(R Z7310 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z497,Z4688,Z497,Z497⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5225 u106 106),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2749,(R Z6255 u28 28),Z2749,Z2749⟩,⟨Z3780,(R Z7581 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z740 71),(R Z4833 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u36 36),Z5435,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2938 57),(R (R (R Z6841 u28 28) u68 68) u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4010 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R Z4989 u14 14),Z1032,Z1032⟩,⟨Z2310,Z5581,Z2310,Z2310⟩,⟨Z3385,(R Z7181 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z327 71),(R Z4560 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1193,(R Z5124 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2542 121),(R Z5791 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,Z7405,Z3618,Z3618⟩⟩,⟨⟨Z557,(R (R Z4738 u14 14) u76 76),Z557,Z557⟩,⟨Z1447,Z5244,Z1447,Z1447⟩,⟨(R u62 Z2783 62),(R Z6545 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3825,(R Z7624 u104 104),Z3825,Z3825⟩⟩,⟨⟨Z787,(R Z4878 u76 76),Z787,Z787⟩,⟨(R u38 Z1930 38),(R Z5474 u107 107),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6893 u98 98),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4040 u76 76)⟩⟩,⟨⟨⟨Z88,Z4338,Z88,Z88⟩,⟨Z1076,(R Z5034 u14 14),Z1076,Z1076⟩,⟨(R Z2347 u125 125),(R Z5622 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z7209,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z343 7),(R Z4596 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R (R Z5163 u84 84) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2613,Z5817,Z2613,Z2613⟩,⟨Z3696,(R Z7468 u99 99),Z3696,Z3696⟩⟩,⟨⟨Z635,(R (R Z4762 u76 76) u84 84),Z635,Z635⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5285,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2829,(R Z6753 u68 68),Z2829,Z2829⟩,⟨Z3860,(R (R Z7692 u28 28) u104 104),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z840 65),(R Z4899 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1990 7),Z5496,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z6922 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4096 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4384 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R (R Z5064 u84 84) u107 107),Z1109,Z1109⟩,⟨Z2414,Z5645,Z2414,Z2414⟩,⟨Z3515,(R (R Z7249 u28 28) u98 98),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z422 65),Z4644,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),(R Z5184 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z5857,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3741,(R Z7515 u99 99),Z3741,Z3741⟩⟩,⟨⟨Z696,(R Z4807 u76 76),Z696,Z696⟩,⟨Z1649,Z5305,Z1649,Z1649⟩,⟨(R u127 Z2868 127),(R Z6800 u68 68),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z3918⟩,⟨⟨(R u90 Z899 90),(R (R Z4927 u14 14) u106 106),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u57 Z2086 57),(R (R Z5542 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z6998 u28 28),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,(R (R Z4150 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),(R (R Z4969 u14 14) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2204,Z5566,Z2204,Z2204⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z314 7),Z4446,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5109 u84 84),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2507,(R Z5771 u106 106),Z2507,Z2507⟩,⟨Z3579,Z7326,Z3579,Z3579⟩⟩,⟨⟨Z506,Z4700,Z506,Z506⟩,⟨(R u95 Z1373 95),Z5229,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2761,Z6377,Z2761,Z2761⟩,⟨Z3786,(R (R Z7590 u28 28) u99 99),Z3786,Z3786⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u38 Z1873 38),Z5439,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2942 57),(R (R Z6847 u28 28) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4239,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R (R Z5015 u14 14) u106 106),Z1047,Z1047⟩,⟨Z2320,(R Z5609 u106 106),Z2320,Z2320⟩,⟨Z3413,Z7190,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z331 71),(R Z4570 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1199,(R (R Z5150 u84 84) u106 106),Z1199,Z1199⟩,⟨(R u121 Z2550 121),(R Z5796 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3644,Z7417,Z3644,Z3644⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4746 u14 14) u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1470 u31 31),(R Z5270 u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u62 Z2790 62),(R Z6713 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3830,(R Z7638 u104 104),Z3830,Z3830⟩⟩,⟨⟨Z800,(R Z4884 u76 76),Z800,Z800⟩,⟨(R u38 Z1936 38),(R Z5478 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z3018,Z6898,Z3018,Z3018⟩,(R (R Z4052 u14 14) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4346,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R Z5043 u14 14),Z1080,Z1080⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5628,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3471,(R Z7220 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z368 71),(R Z4603 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1233 u84 84),(R Z5168 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2635 u52 52),Z5826,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3710,Z7489,Z3710,Z3710⟩⟩,⟨⟨Z649,(R Z4769 u76 76),Z649,Z649⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5289,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2838,(R Z6758 u68 68),Z2838,Z2838⟩,⟨Z3864,(R Z7717 u99 99),Z3864,Z3864⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4907 u14 14) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1997 7),Z5501,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6953,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4394,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,(R Z5069 u84 84),Z1118,Z1118⟩,⟨(R Z2427 u63 63),(R (R Z5753 u106 106) u107 107),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3522,(R Z7254 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z430 65),Z4658,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1322 90),(R Z5190 u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u116 Z2703 116),Z5866,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3756,(R (R Z7523 u28 28) u98 98),Z3756,Z3756⟩⟩,⟨⟨(R Z703 u94 94),(R Z4811 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1668 1),Z5418,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2888,(R (R Z6811 u68 68) u99 99),Z2888,Z2888⟩,Z3955⟩,⟨⟨(R Z913 u84 84),(R Z4931 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2095 57),(R Z5546 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7040,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩,(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4218 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R Z4975 u14 14),Z976,Z976⟩,⟨(R Z2213 u44 44),Z5570,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3357,Z7122,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z318 71),Z4452,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5113 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2518 57),(R Z5776 u106 106),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7347,Z3594,Z3594⟩⟩,⟨⟨(R Z540 u76 76),Z4714,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u95 Z1379 95),Z5233,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2769 u125 125),Z6427,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3801,(R Z7596 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z764,(R (R Z4863 u76 76) u106 106),Z764,Z764⟩,⟨Z1914,(R Z5465 u106 106),Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4246,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R (R Z5019 u14 14) u106 106),Z1058,Z1058⟩,⟨Z2332,(R Z5613 u106 106),Z2332,Z2332⟩,⟨Z3425,Z7196,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),(R Z4576 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1203,(R (R Z5154 u84 84) u106 106),Z1203,Z1203⟩,⟨(R Z2582 u52 52),(R Z5804 u107 107),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3651,(R Z7437 u99 99),Z3651,Z3651⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4751 u76 76) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u95 Z1485 95),(R Z5274 u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2807 126),(R Z6725 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3835,(R Z7661 u98 98),Z3835,Z3835⟩⟩,⟨⟨Z808,(R Z4889 u76 76),Z808,Z808⟩,⟨(R u38 Z1948 38),Z5485,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u57 Z3032 57),Z6905,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4064 u14 14)⟩⟩,⟨⟨⟨Z158,Z4352,Z158,Z158⟩,⟨Z1088,(R Z5048 u14 14),Z1088,Z1088⟩,⟨(R u126 Z2377 126),Z5633,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3491,Z7227,Z3491,Z3491⟩⟩,⟨⟨(R u1 Z392 1),(R Z4612 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1251 57),(R Z5173 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u116 Z2644 116),Z5835,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3716,Z7495,Z3716,Z3716⟩⟩,⟨⟨Z680,(R Z4777 u76 76),Z680,Z680⟩,⟨(R (R Z1627 u28 28) u31 31),Z5294,(R (R Z1627 u28 28) u31 31),(R (R Z1627 u28 28) u31 31)⟩,⟨(R Z2851 u63 63),(R Z6779 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3874,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4915 u14 14) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z2032 38),(R Z5511 u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6965,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4404,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1126 u94 94),(R Z5089 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u127 Z2441 127),(R (R Z5757 u106 106) u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3528,(R (R Z7273 u99 99) u104 104),Z3528,Z3528⟩⟩,⟨⟨Z455,Z4666,Z455,Z455⟩,⟨(R (R u90 Z1338 90) u122 122),Z5214,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6057,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3760,(R Z7530 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z710 7),(R Z4820 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1706 u98 98) u99 99),Z5424,(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R Z2902 u64 64),(R Z6817 u68 68),(R Z2902 u64 64),(R Z2902 u64 64)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z924,(R Z4935 u14 14),Z924,Z924⟩,⟨(R u121 Z2126 121),(R Z5551 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,(R Z7046 u99 99),Z3317,Z3317⟩,(R Z4168 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4178 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R Z4958 u14 14),Z938,Z938⟩,⟨Z2154,(R Z5556 u107 107),Z2154,Z2154⟩,⟨Z3326,Z7076,Z3326,Z3326⟩⟩,⟨⟨(R Z297 u102 102),Z4414,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),(R Z5098 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5763 u106 106),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3547,(R Z7284 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z483 90),Z4680,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5219,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2743,Z6209,Z2743,Z2743⟩,⟨Z3775,Z7572,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4829 u76 76) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1779,Z5429,Z1779,Z1779⟩,⟨(R u116 Z2917 116),(R Z6833 u68 68),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z3994 u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4228,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z4986 u14 14),Z1023,Z1023⟩,⟨Z2297,Z5577,Z2297,Z2297⟩,⟨Z3378,Z7160,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4554 u106 106) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1187,(R Z5121 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2535 121),(R Z5784 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,Z7398,Z3615,Z3615⟩⟩,⟨⟨Z547,(R (R Z4734 u14 14) u76 76),Z547,Z547⟩,⟨Z1427,Z5241,Z1427,Z1427⟩,⟨(R u62 Z2777 62),(R Z6495 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3821,(R Z7618 u104 104),Z3821,Z3821⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z4873 u76 76) u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1923,(R Z5470 u106 106),Z1923,Z1923⟩,⟨(R u121 Z2961 121),Z6889,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4033 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4332 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R (R Z5027 u14 14) u107 107),Z1073,Z1073⟩,⟨(R Z2344 u125 125),(R Z5619 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3437,(R Z7205 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z340 7),(R Z4590 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R (R Z5160 u84 84) u107 107),Z1222,Z1222⟩,⟨Z2593,(R Z5811 u107 107),Z2593,Z2593⟩,⟨Z3679,(R (R Z7448 u28 28) u104 104),Z3679,Z3679⟩⟩,⟨⟨Z629,(R (R (R Z4759 u76 76) u84 84) u107 107),Z629,Z629⟩,⟨(R u62 Z1515 62),(R Z5281 u107 107),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2825,(R Z6742 u68 68),Z2825,Z2825⟩,⟨Z3854,(R (R Z7689 u28 28) u98 98),Z3854,Z3854⟩⟩,⟨⟨(R u1 Z823 1),(R Z4895 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1984 7),Z5491,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z6911,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4362,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1102,(R Z5058 u84 84),Z1102,Z1102⟩,⟨Z2403,Z5639,Z2403,Z2403⟩,⟨Z3505,(R Z7241 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z415 65),Z4636,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5180 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2665 u99 99),Z5848,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3737,(R Z7507 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z689,(R Z4800 u76 76),Z689,Z689⟩,⟨(R u95 Z1637 95),Z5301,(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u127 Z2862 127),(R Z6794 u68 68),(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨Z3879,(R (R Z7762 u28 28) u104 104),Z3879,Z3879⟩⟩,⟨⟨Z880,(R Z4922 u14 14),Z880,Z880⟩,⟨Z2050,Z5516,Z2050,Z2050⟩,⟨(R u62 Z3191 62),(R (R Z6993 u28 28) u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4194,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z4963 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2161,Z5562,Z2161,Z2161⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z308 7),(R Z4434 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2487 108),(R Z5768 u106 106),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3574,Z7314,Z3574,Z3574⟩⟩,⟨⟨Z499,Z4695,Z499,Z499⟩,⟨(R Z1367 u31 31),(R Z5226 u107 107),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2755,Z6269,Z2755,Z2755⟩,⟨Z3782,Z7582,Z3782,Z3782⟩⟩,⟨⟨(R u71 Z742 71),(R Z4834 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u36 36),Z5436,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2939 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4012 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4235,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R (R (R Z5012 u14 14) u106 106) u107 107),Z1041,Z1041⟩,⟨Z2316,Z5582,Z2316,Z2316⟩,⟨Z3386,Z7182,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z328 71),(R Z4562 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1194,(R Z5125 u84 84),Z1194,Z1194⟩,⟨(R u121 Z2544 121),(R Z5792 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,Z7412,Z3619,Z3619⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R (R Z4741 u14 14) u76 76) u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1455,Z5245,Z1455,Z1455⟩,⟨(R u62 (R u38 Z2786 38) 62),(R Z6547 u28 28),(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,⟨Z3827,(R Z7633 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z788,(R Z4879 u76 76),Z788,Z788⟩,⟨(R u38 Z1931 38),(R Z5475 u107 107),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6894 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4340,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5039 u14 14),Z1077,Z1077⟩,⟨Z2348,(R Z5623 u107 107),Z2348,Z2348⟩,⟨Z3445,(R Z7210 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z344 7),(R Z4598 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1230 u84 84),(R Z5165 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2629,Z5819,Z2629,Z2629⟩,⟨Z3706,(R Z7474 u104 104),Z3706,Z3706⟩⟩,⟨⟨Z644,(R (R Z4763 u76 76) u84 84),Z644,Z644⟩,⟨(R u127 (R u95 Z1589 95) 127),Z5286,(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2831,(R (R Z6754 u28 28) u68 68),Z2831,Z2831⟩,⟨Z3861,(R (R Z7705 u98 98) u99 99),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z843 65),(R Z4901 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1993 7),Z5497,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,Z6926,Z3071,Z3071⟩,(R Z4098 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4386 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,(R Z5065 u84 84),Z1112,Z1112⟩,⟨Z2423,Z5647,Z2423,Z2423⟩,⟨Z3517,(R (R Z7250 u28 28) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u65 Z424 65),Z4650,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5185 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u116 Z2697 116),Z5858,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3750,Z7516,Z3750,Z3750⟩⟩,⟨⟨(R Z699 u94 94),(R Z4808 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5307,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2874,(R Z6806 u68 68),Z2874,Z2874⟩,(R Z3935 u106 106)⟩,⟨⟨(R u90 Z907 90),(R (R Z4928 u14 14) u107 107),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u57 Z2089 57),(R Z5543 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),(R Z7022 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4152 u84 84) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4202,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R Z4971 u14 14),Z969,Z969⟩,⟨Z2207,Z5567,Z2207,Z2207⟩,⟨Z3352,Z7104,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z315 7),Z4448,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5110 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2509 57),(R Z5772 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7329,Z3589,Z3589⟩⟩,⟨⟨Z514,Z4702,Z514,Z514⟩,⟨(R u95 Z1374 95),Z5230,(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨Z2764,Z6379,Z2764,Z2764⟩,⟨Z3787,(R Z7591 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4860 u76 76) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u38 Z1879 38),Z5440,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2943 57),(R (R Z6869 u68 68) u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4240,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R Z5016 u14 14) u106 106),Z1049,Z1049⟩,⟨Z2321,(R Z5610 u106 106),Z2321,Z2321⟩,⟨Z3415,(R Z7192 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z332 71),(R Z4571 u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1200,(R (R Z5151 u84 84) u106 106),Z1200,Z1200⟩,⟨Z2556,(R Z5797 u107 107),Z2556,Z2556⟩,⟨Z3645,(R Z7418 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z599,(R (R Z4747 u14 14) u76 76),Z599,Z599⟩,⟨(R Z1471 u31 31),(R Z5271 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6717 u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3831,Z7642,Z3831,Z3831⟩⟩,⟨⟨Z804,(R Z4885 u76 76),Z804,Z804⟩,⟨(R u38 Z1937 38),(R Z5479 u107 107),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z3020 57),Z6900,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4054 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4348,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5044 u14 14),Z1082,Z1082⟩,⟨(R u62 Z2360 62),Z5629,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3472,Z7221,Z3472,Z3472⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4604 u107 107),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R Z1234 u84 84),(R Z5169 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2637 u52 52),Z5830,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3712,Z7490,Z3712,Z3712⟩⟩,⟨⟨Z650,(R (R Z4774 u76 76) u106 106),Z650,Z650⟩,⟨(R u95 Z1600 95),Z5290,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2848,(R (R Z6759 u68 68) u104 104),Z2848,Z2848⟩,⟨Z3866,(R Z7718 u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4911 u14 14) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2018 71),Z5503,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z6959,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,(R Z4106 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4396,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z5070 u84 84),Z1121,Z1121⟩,⟨(R u127 Z2430 127),(R (R Z5754 u106 106) u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3524,(R Z7256 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z431 65),Z4661,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1328 90),Z5208,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z5869,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3757,(R Z7525 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4816 u76 76) u106 106),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),(R Z5421 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2894,(R Z6812 u68 68),Z2894,Z2894⟩,Z3967⟩,⟨⟨Z917,(R Z4932 u14 14),Z917,Z917⟩,⟨(R u57 Z2099 57),(R Z5547 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7041,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4220 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z4976 u14 14),Z982,Z982⟩,⟨(R Z2214 u44 44),Z5572,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3359,(R Z7131 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z319 71),Z4454,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5117 u84 84) u106 106),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 Z2521 57),(R Z5777 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,(R Z7356 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4716,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u95 Z1385 95),(R Z5237 u106 106),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨(R Z2770 u125 125),(R Z6455 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3803,(R (R Z7607 u98 98) u104 104),Z3803,Z3803⟩⟩,⟨⟨Z765,(R (R Z4864 u76 76) u106 106),Z765,Z765⟩,⟨(R Z1919 u102 102),(R Z5466 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2948 57),Z6885,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1062,(R (R Z5021 u14 14) u107 107),Z1062,Z1062⟩,⟨Z2334,(R Z5614 u106 106),Z2334,Z2334⟩,⟨Z3427,(R Z7197 u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z336 7),(R Z4578 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,(R (R Z5155 u84 84) u106 106),Z1205,Z1205⟩,⟨Z2585,(R Z5805 u107 107),Z2585,Z2585⟩,⟨Z3670,Z7438,Z3670,Z3670⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4753 u76 76) u84 84),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u95 Z1487 95),(R Z5275 u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2809 126),(R Z6734 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3837,(R Z7667 u99 99),Z3837,Z3837⟩⟩,⟨⟨(R Z809 u76 76),(R Z4890 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u38 Z1949 38),Z5486,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u57 Z3033 57),Z6906,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4068 u14 14)⟩⟩,⟨⟨⟨Z162,Z4354,Z162,Z162⟩,⟨Z1092,(R Z5049 u14 14),Z1092,Z1092⟩,⟨(R u126 Z2384 126),Z5634,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,(R Z7228 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u1 Z395 1),(R Z4614 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1256 u26 26),(R Z5174 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u116 Z2646 116),Z5838,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3718,Z7501,Z3718,Z3718⟩⟩,⟨⟨Z682,(R Z4778 u76 76),Z682,Z682⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5295,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2853 127),(R Z6780 u68 68),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨Z3875,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3875,Z3875⟩⟩,⟨⟨Z859,(R (R Z4916 u14 14) u84 84),Z859,Z859⟩,⟨(R u38 Z2033 38),(R Z5512 u107 107),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6968,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z287,Z4406,Z287,Z287⟩,⟨(R Z1127 u94 94),(R (R Z5092 u84 84) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2449 u107 107),(R (R Z5758 u106 106) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3531,(R Z7275 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4668,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5215,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2719,Z6077,Z2719,Z2719⟩,⟨Z3761,(R Z7552 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u7 Z714 7),(R Z4822 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1718 38),Z5425,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6818 u68 68),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨Z926,(R Z4952 u14 14),Z926,Z926⟩,⟨(R u121 Z2128 121),(R Z5552 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z7047,Z3318,Z3318⟩,(R Z4170 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28466 ok28466)
