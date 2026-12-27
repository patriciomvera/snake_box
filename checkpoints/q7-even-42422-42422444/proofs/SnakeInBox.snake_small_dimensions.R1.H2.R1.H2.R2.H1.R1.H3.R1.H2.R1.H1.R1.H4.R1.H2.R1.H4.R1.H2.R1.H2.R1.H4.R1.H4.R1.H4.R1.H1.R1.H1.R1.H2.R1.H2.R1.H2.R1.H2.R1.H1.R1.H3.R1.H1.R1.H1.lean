import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s41838 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 891813890684928012) (lf 90117)) (node (lf 30239724216359) (lf 1035947767908483083) (lf 107764488454212) (lf 30239724216359)) (node (lf 1026937276964839618) (lf 8855355984270085161004) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913040483) (lf 8634031101774372962380) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887797112474035109892) (lf 3211631) (lf 936857579513495572) (lf 9887797112474035109892)) (node (lf 792728653582860428) (lf 7896044218846057807900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495237412451287052) (lf 7896125297933001785398) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136355549880550) (lf 9150621011627589025888) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10256777031044682629126) (lf 100059182333963) (lf 6125057710773940551712) (lf 10256777031044682629126)) (node (lf 1507492) (lf 8855473069064303984668) (lf 1507492) (lf 1507492)) (node (lf 1080987069898653840) (lf 8486457139288823463994) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147495) (lf 792721498568917000) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 954868679756480519) (lf 828759099599880230) (lf 10805829783)) (node (lf 106115691405495) (lf 1026940568519524392) (lf 106115691405495) (lf 106115691405495)) (node (lf 1558297154224209946) (lf 8486484164185122619456) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195157) (lf 108859033698312) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3244369) (lf 882787994900283412) (lf 1597573)) (node (lf 1035927981531652230) (lf 1117019160485757030) (lf 7674737351848366751806) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 8486484153190006341676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 9150621000632472748108) (lf 15772442787) (lf 15772442787))) (node (node (lf 647199) (lf 3252619) (lf 1044923084546768918) (lf 647199)) (node (lf 11879702699) (lf 8633941003393546321948) (lf 11879702699) (lf 11879702699)) (node (lf 121509793800333) (lf 8412724203990356328502) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726093) (lf 747674506507681800) (lf 15906726093) (lf 15906726093))) (node (node (lf 85231410240267290920763402) (lf 136348770959400) (lf 7231916398394055458848) (lf 85231410240267290920763402)) (node (lf 100617327796375) (lf 1035927976698888232) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569923) (lf 8634085135074296856634) (lf 14698569923) (lf 14698569923)) (node (lf 2039929) (lf 127554354970632) (lf 2039929) (lf 2039929))) (node (node (lf 1297089473536073758) (lf 1053947875249963072) (lf 8191237165519779430438) (lf 1297089473536073758)) (node (lf 1441187619047604256) (lf 819749695013699628) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853205) (lf 9150639008433912496192) (lf 14832853205) (lf 14832853205)) (node (lf 3211553) (lf 101164465160204) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 999887084514967572) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1080949679992406044) (lf 127556637278278) (lf 90068884532267569981440010)) (node (lf 1477224663142137864) (lf 9150666019036560490540) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1062977070778040484) (lf 8855464092651374805076) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1695919) (lf 105562176487435) (lf 127555698081814) (lf 1695919)) (node (lf 11216124826914795126824) (lf 8486421093999130017820) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6375989319) (lf 7822284280641524072506) (lf 6375989319) (lf 6375989319)) (node (lf 13503521126143666798638) (lf 107756703088648) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1286173) (lf 1116987274648551468) (lf 882793495277371424) (lf 1286173)) (node (lf 16711622839) (lf 963875879145439272) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856248672326) (lf 1008911876090298432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16510599358) (lf 909820588183601160) (lf 16510599358) (lf 16510599358))) (node (node (lf 1335331) (lf 126450682888203) (lf 999900283755282474) (lf 1335331)) (node (lf 97322144410151951708749891) (lf 8412553061706957799468) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 12913153249393488019486) (lf 1080980466318344264) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3162411) (lf 6051252709085342334988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972292462395396) (lf 3391845) (lf 882802288551657492) (lf 1188972292462395396)) (node (lf 3020251173) (lf 6863008536317934354460) (lf 3020251173) (lf 3020251173)) (node (lf 120410416439491) (lf 8265006136212335362102) (lf 120410416439491) (lf 120410416439491)) (node (lf 128108608413863) (lf 9150639020528540401750) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403111059) (lf 85770967253020) (lf 7305631313796454940698) (lf 10403111059)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1053944574500208698) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506722107568) (lf 909809593067159560) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 120957017759898) (lf 102263910105146) (lf 882806693040783396) (lf 120957017759898)) (node (lf 104466155454618) (lf 131948912115752) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711868629) (lf 8043735284817523802176) (lf 16711868629) (lf 16711868629)) (node (lf 3260681) (lf 122058139484168) (lf 3260681) (lf 3260681))) (node (node (lf 15235113123) (lf 1026937272333533268) (lf 7674728336952530599984) (lf 15235113123)) (node (lf 55530505150531) (lf 918828887084433452) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332689952801) (lf 1035951066443415624) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162431) (lf 7305658327697637818380) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 127555697999884) (lf 155655)) (node (lf 56628003266595) (lf 1035951066443415563) (lf 127556637884486) (lf 56628003266595)) (node (lf 8412670172895966150788) (lf 8265096202707324796972) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913024067) (lf 8412697194487219961932) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552868493) (lf 3342703) (lf 936859778536783892) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 8486340029205837201436) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323595) (lf 7896161326730020814902) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630363545429098570) (lf 9150621013826612281444) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14429642899) (lf 9328721960) (lf 7305649331493499338784) (lf 14429642899)) (node (lf 65424633159703) (lf 9150666010240467468316) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933443) (lf 8043744288718243676218) (lf 5704933443) (lf 5704933443)) (node (lf 7986798647) (lf 891800691847462920) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095707) (lf 963875879145439243) (lf 1044931881713664038) (lf 12819095707)) (node (lf 12953575607) (lf 1026943867054456872) (lf 12953575607) (lf 12953575607)) (node (lf 122610379350171) (lf 8412724209487914467392) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 999913472794427400) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3375445) (lf 127553415331860) (lf 1204363)) (node (lf 26940786663433) (lf 1080992562489983082) (lf 1044943978355015748) (lf 26940786663433)) (node (lf 127008023109831) (lf 8412724198492798189612) (lf 127008023109831) (lf 127008023109831)) (node (lf 195719848542244) (lf 8412679184486756958292) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1187975) (lf 3449251) (lf 828753600967917590) (lf 1187975)) (node (lf 12819226795) (lf 954848888547246108) (lf 12819226795) (lf 12819226795)) (node (lf 8707800064226900869260) (lf 8486529194683838267446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177901) (lf 891789696731021320) (lf 16175177901) (lf 16175177901))) (node (node (lf 102815008792731) (lf 864785690750451723) (lf 855785095008075808) (lf 102815008792731)) (node (lf 135801968320663) (lf 918836583665713192) (lf 135801968320663) (lf 135801968320663)) (node (lf 46734814781461) (lf 8634103149472806371386) (lf 46734814781461) (lf 46734814781461)) (node (lf 3080313) (lf 855775192826560520) (lf 3080313) (lf 3080313))) (node (node (lf 12953329823) (lf 112159514787912) (lf 8191246172719034187814) (lf 12953329823)) (node (lf 106115288670369) (lf 8043600165833586163756) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305037) (lf 981896874993221704) (lf 15101305037) (lf 15101305037)) (node (lf 3326241) (lf 909804095509004300) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074117765) (lf 3244383) (lf 936838887815544852) (lf 11074117765)) (node (lf 129204227498147) (lf 7084324429206577840156) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979623499) (lf 7822257256844736544822) (lf 58829979623499) (lf 58829979623499)) (node (lf 1892455) (lf 8855491114249139077204) (lf 1892455) (lf 1892455))) (node (node (lf 14026940557) (lf 117656804573195) (lf 8191237156723686408214) (lf 14026940557)) (node (lf 132503030849709) (lf 8043735265026314502172) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448519) (lf 8412580091001303466042) (lf 14027448519) (lf 14027448519)) (node (lf 62129856716849) (lf 122052099080200) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15944730714125) (lf 963870384875814966) (lf 7674755349754201849888) (lf 15944730714125)) (node (lf 16711688377) (lf 1035933474257109032) (lf 16711688377) (lf 16711688377)) (node (lf 14430134471) (lf 1080969471201968192) (lf 14430134471) (lf 14430134471)) (node (lf 3227907) (lf 855780690384781320) (lf 3227907) (lf 3227907))) (node (node (lf 6644080675) (lf 136348502523976) (lf 1044943976610185258) (lf 6644080675)) (node (lf 15235326147) (lf 9150422824656682041388) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 1026938369496236104) (lf 15101321435) (lf 15101321435)) (node (lf 3326251) (lf 7231844329804901122060) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138699) (lf 3539301) (lf 127555160375316) (lf 1138699)) (node (lf 26941055082509) (lf 7822239228152575868956) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043708269824413548682) (lf 8855301946572114755638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108013067185963174) (lf 9150593986731289870426) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 945853788618670227) (lf 963856091224653852) (lf 7305658335394219212826) (lf 945853788618670227)) (node (lf 1532083) (lf 8634058096983858167836) (lf 1532083) (lf 1532083)) (node (lf 12396716473473078771784) (lf 7896125300132025040954) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 811091) (lf 82470754238472) (lf 811091) (lf 811091))) (node (node (lf 1302559) (lf 1035930175722176523) (lf 127555698196516) (lf 1302559)) (node (lf 483373) (lf 1026932871938015272) (lf 483373) (lf 483373)) (node (lf 2040023) (lf 8634031095177303195712) (lf 2040023) (lf 2040023)) (node (lf 3195149) (lf 909831583300042760) (lf 3195149) (lf 3195149))) (node (node (lf 88255274378863047984037892) (lf 1053958870366240852) (lf 8191246178216592326704) (lf 88255274378863047984037892)) (node (lf 55531042054213) (lf 1008900880974020652) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556703776) (lf 1035953265466703944) (lf 193520556703776) (lf 193520556703776)) (node (lf 3350935) (lf 1044926382410612748) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3293515) (lf 7674728317161321299980) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1035953265466703883) (lf 111063023337546) (lf 88859811084653856798556166)) (node (lf 56629748359235) (lf 9150539918246993887276) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504023779) (lf 8412724216084984234060) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 114356591919124) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 864776895194464284) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 8265105215404137693238) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207851638955) (lf 8855491124144743727206) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1319063) (lf 123154362794024) (lf 7231871362397781671968) (lf 1319063)) (node (lf 105015777091763) (lf 918828887084204072) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839151123) (lf 9150548933142830039098) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 127554086502408) (lf 16712130775) (lf 16712130775))) (node (node (lf 14966841503) (lf 1026926274868150279) (lf 909828290939273254) (lf 14966841503)) (node (lf 105015911309471) (lf 1117015860944044072) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245001371) (lf 9150593972437638709312) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 15570157576) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3490133) (lf 891797393312530452) (lf 1597587)) (node (lf 1333091880732491784) (lf 1117024658043895920) (lf 1044949475913236548) (lf 1333091880732491784)) (node (lf 1035945575865442438) (lf 8486529189186280128556) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108474425509) (lf 8634058127770183745620) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1302667) (lf 3187075) (lf 828759098526138390) (lf 1302667)) (node (lf 35737416622121) (lf 1026906483658915868) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 8634112154473037873206) (lf 1695823) (lf 1695823)) (node (lf 8855504637150434525356) (lf 127552744161288) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 120409073885339) (lf 918828891312324652) (lf 127555698163744) (lf 120409073885339)) (node (lf 9076626847213796245654) (lf 1008908577555300392) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916741) (lf 9150620990736868098106) (lf 14295916741) (lf 14295916741)) (node (lf 136905708339384) (lf 936839987327189000) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 106113677893777) (lf 117656804573256) (lf 8191291208715307974694) (lf 106113677893777)) (node (lf 106115624206496) (lf 8855256905078282829868) (lf 106115624206496) (lf 106115624206496)) (node (lf 14832738461) (lf 1080976068271767624) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 76973196083212) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3375457) (lf 882796790993436692) (lf 73735)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 8412553067204515938358) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 65427854647335) (lf 9150566962934502342742) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 936845490254913676) (lf 131950455947275) (lf 8191246163922941165590) (lf 936845490254913676)) (node (lf 132503030833297) (lf 8634031075386093895708) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972615) (lf 9150449853951027707962) (lf 14966972615) (lf 14966972615)) (node (lf 202317723467824) (lf 720658405899026440) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 2214830101) (lf 1035927979182309430) (lf 7674593222366639472676) (lf 2214830101)) (node (lf 3959775259) (lf 112155286896680) (lf 3959775259) (lf 3959775259)) (node (lf 14967038103) (lf 8043699256020504772672) (lf 14967038103) (lf 14967038103)) (node (lf 3326211) (lf 936845484885409800) (lf 3326211) (lf 3326211))) (node (node (lf 11208532131) (lf 1008918476045942860) (lf 882806693846089776) (lf 11208532131)) (node (lf 14161633475) (lf 7896071249239915102252) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 1117010363385823304) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260721) (lf 8191075021639542636556) (lf 3260721) (lf 3260721)))) (node (node (node (lf 614411) (lf 3457383) (lf 891817184522125332) (lf 614411)) (node (lf 97318390292621) (lf 8412535038512355262492) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 963870381587365942) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404901) (lf 9150621008329054142554) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10182981046450943836164) (lf 1026906483658555399) (lf 999900282681540634) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 8634085118581622439964) (lf 12282388643) (lf 12282388643)) (node (lf 132506252353741) (lf 8486421110491804434490) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023651) (lf 882790193923571720) (lf 2023651) (lf 2023651))) (node (node (lf 6375612447) (lf 1116994971498381370) (lf 7674728330355460833316) (lf 6375612447)) (node (lf 368669) (lf 1026937269984591912) (lf 368669) (lf 368669)) (node (lf 2040033) (lf 8265105220901695832128) (lf 2040033) (lf 2040033)) (node (lf 3326221) (lf 936856480001851400) (lf 3326221) (lf 3326221))) (node (node (lf 11611185285) (lf 1008923973335646294) (lf 909831590682116158) (lf 11611185285)) (node (lf 97926681079912863791333380) (lf 1116987273641525292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321377) (lf 1053968763756265544) (lf 15101321377) (lf 15101321377)) (node (lf 3457347) (lf 7231916387398939181068) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1044943974596919308) (lf 1106053)) (node (lf 127005875298467) (lf 1053968765970890854) (lf 15570763886) (lf 127005875298467)) (node (lf 56630687883331) (lf 8855401020266358947884) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772475619) (lf 8486529206778466173004) (lf 15772475619) (lf 15772475619))) (node (node (lf 7527046286980775231620) (lf 3424627) (lf 7674539171474529533974) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 8043645193033766928412) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323589) (lf 8855401025763917086774) (lf 130306155323589) (lf 130306155323589)) (node (lf 1062978719843958954) (lf 76967156219912) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1269787) (lf 128652189450280) (lf 1044926383752790048) (lf 1269787)) (node (lf 101717107859607) (lf 1026915279751708712) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 8855419042361449857082) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 855774093314916360) (lf 2023607) (lf 2023607))) (node (node (lf 53330676293661) (lf 1035933474257109003) (lf 101166210727974) (lf 53330676293661)) (node (lf 7084410014100092207262) (lf 1117021358502264872) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 999920078253801626) (lf 9150611986836148224064) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 738667307118788620) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3490135) (lf 101165807435796) (lf 872488965)) (node (lf 58827831877675) (lf 85766739132444) (lf 1044946177512521798) (lf 58827831877675)) (node (lf 44535120453641) (lf 8855473077860397006892) (lf 44535120453641) (lf 44535120453641)) (node (lf 130307766132901) (lf 8855446078252865290324) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1433735) (lf 85770966892555) (lf 882806692101259286) (lf 1433735)) (node (lf 62125695672361) (lf 1116978477548503068) (lf 62125695672361) (lf 62125695672361)) (node (lf 7449747535) (lf 9150639002936354357302) (lf 7449747535) (lf 7449747535)) (node (lf 62129856897071) (lf 87963077869576) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 8043492070650799079562) (lf 981879286095626284) (lf 7305793446681575456800) (lf 8043492070650799079562)) (node (lf 1515703) (lf 1116994970222805032) (lf 1515703) (lf 1515703)) (node (lf 52232641470487) (lf 918839882200711232) (lf 52232641470487) (lf 52232641470487)) (node (lf 2015454) (lf 792726996127137800) (lf 2015454) (lf 2015454))) (node (node (lf 15100813457) (lf 123154631229512) (lf 7305703380186586021930) (lf 15100813457)) (node (lf 5033730115) (lf 7822257251347178405932) (lf 5033730115) (lf 5033730115)) (node (lf 53332690001999) (lf 1008922871206674504) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 6125012663782550487052) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3490145) (lf 127554489204756) (lf 1237127)) (node (lf 1417261) (lf 8486276978811053899804) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 7527136373262611120182) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608643271) (lf 8634103164865969160278) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 3422724115) (lf 819740903416971292) (lf 6051252716781923729434) (lf 3422724115)) (node (lf 1080961229026328720) (lf 8265105201110486532124) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843434569) (lf 981886979388538938) (lf 62127843434569) (lf 62127843434569)) (node (lf 132506789224625) (lf 101165136265224) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 121506840682651) (lf 1080963975456096310) (lf 7305703376888051138596) (lf 121506840682651)) (node (lf 105015911276699) (lf 123151745351720) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068487) (lf 8633995066380284166208) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 107764488110088) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1035940071326973963) (lf 127555698294832) (lf 11476983971)) (node (lf 42336097181763) (lf 8486367059599694495788) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967038159) (lf 1053962166686400584) (lf 14967038159) (lf 14967038159)) (node (lf 3522871) (lf 7305649320498383061004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1663115) (lf 3441003) (lf 999906875724562452) (lf 1663115)) (node (lf 97318390243469) (lf 7084387479601361141788) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1035927976699035702) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465828) (lf 8634103170363527299168) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 47830836371475) (lf 1035913683047514123) (lf 1044942876024799258) (lf 47830836371475)) (node (lf 12416606373) (lf 8634103132980131954716) (lf 12416606373) (lf 12416606373)) (node (lf 1080987069898670284) (lf 7896161328929044070458) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1859763) (lf 127553683800072) (lf 1859763) (lf 1859763))) (node (node (lf 4228112407) (lf 105562444988480) (lf 1044943976207532068) (lf 4228112407)) (node (lf 34638576148527) (lf 1026938369496236072) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 8855401031261475225664) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 909835981346619400) (lf 3260687) (lf 3260687))) (node (node (lf 1026915284114751620) (lf 1117010364661170262) (lf 891820490707484740) (lf 1026915284114751620)) (node (lf 125908377247941) (lf 8265060173910305767468) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890896033) (lf 1117021358502264904) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 8191147079233580695564) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 909828289194442764) (lf 155653)) (node (lf 56628003282983) (lf 1080983766396960858) (lf 909835988728627270) (lf 56628003282983)) (node (lf 954875284410613892) (lf 9150503889449974857772) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181475939) (lf 9150539935839179931724) (lf 7181475939) (lf 7181475939))) (node (node (lf 9887797121270128132100) (lf 3244399) (lf 999907975236206612) (lf 9887797121270128132100)) (node (lf 1062946280693907620) (lf 8043618171436002656284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1495239061920055308) (lf 8265060179407863906358) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136355549880548) (lf 8855491120846208843872) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10256777044239291965446) (lf 102263909990440) (lf 6272631663363885400096) (lf 10256777044239291965446)) (node (lf 1499191) (lf 9150620974244193681436) (lf 1499191) (lf 1499191)) (node (lf 1728595) (lf 8634031091878768312378) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 101165807435784) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112095) (lf 954868683179196480) (lf 7231916401692590342182) (lf 12819112095)) (node (lf 106115691405487) (lf 1035947767908483112) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558295504352788506) (lf 8634058116775067467840) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227925) (lf 936859778536783880) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204359) (lf 3260753) (lf 891795194289242132) (lf 1204359)) (node (lf 8486322024707295297670) (lf 1117019159478976523) (lf 1044943977952362558) (lf 8486322024707295297670)) (node (lf 118211393151171) (lf 8634058105779951190060) (lf 118211393151171) (lf 118211393151171)) (node (lf 8634112179769926238370) (lf 8855491109851092566092) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647215) (lf 3375481) (lf 828752501456273430) (lf 647215)) (node (lf 11879702695) (lf 8855301932278463594524) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 8634085132875273601078) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 792710503452475400) (lf 15906726061) (lf 15906726061))) (node (node (lf 85232590831888008332066826) (lf 819749699509993516) (lf 7305703374689027883040) (lf 85232590831888008332066826)) (node (lf 105015642742935) (lf 1053942375476805672) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698569875) (lf 8855446063959214129210) (lf 14698569875) (lf 14698569875)) (node (lf 25233924214) (lf 765703198936973320) (lf 25233924214) (lf 25233924214))) (node (node (lf 1297089473536073756) (lf 1116998269764829248) (lf 1044942876830105638) (lf 1297089473536073756)) (node (lf 106115691389105) (lf 7527091331768779194412) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853197) (lf 9150666030031676768320) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 855760899175251980) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 747687700647411732) (lf 4630618117)) (node (lf 102816082665643) (lf 1116978477548240924) (lf 1044949476315889738) (lf 102816082665643)) (node (lf 1663051) (lf 7084387493895012302902) (lf 1663051) (lf 1663051)) (node (lf 1044961022799544484) (lf 9150611997831264501844) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 7600842271574581133446) (lf 9060286475) (lf 7305793441184017317910) (lf 7600842271574581133446)) (node (lf 11216124835161333678124) (lf 8633995046589074866204) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7449731143) (lf 7896071256936496496698) (lf 7449731143) (lf 7449731143)) (node (lf 13503521126143398363182) (lf 108856348934152) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 18143888236565) (lf 1116987274916986924) (lf 7674737335355692335136) (lf 18143888236565)) (node (lf 1581241) (lf 981890277923356712) (lf 1581241) (lf 1581241)) (node (lf 12618104422856248672278) (lf 1026926274868215872) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 936842186350477320) (lf 3162371) (lf 3162371))) (node (node (lf 2617548835) (lf 128651921014856) (lf 127555698245674) (lf 2617548835)) (node (lf 13356277955) (lf 8486340038001930223660) (lf 13356277955) (lf 13356277955)) (node (lf 12913148743045081579550) (lf 1117009263874179144) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3195179) (lf 6125039685380314759180) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188989884648439812) (lf 3424613) (lf 891809487940616212) (lf 1188989884648439812)) (node (lf 24741897609229) (lf 7084369465202851627036) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509461699) (lf 8412580088802280210486) (lf 129206509461699) (lf 129206509461699)) (node (lf 127008828350631) (lf 8412724223781565628506) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013723795) (lf 85771235688476) (lf 1044923084815204378) (lf 12013723795)) (node (lf 3959873587) (lf 9150548916650155622428) (lf 3959873587) (lf 3959873587)) (node (lf 12396644407632502292552) (lf 1080966172667084858) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 974947) (lf 936831191234035720) (lf 974947) (lf 974947))) (node (node (lf 990879889489084556) (lf 918836587893719098) (lf 891813892295540772) (lf 990879889489084556)) (node (lf 102816283967642) (lf 136347495497768) (lf 102816283967642) (lf 102816283967642)) (node (lf 1761493) (lf 8265096213702441074752) (lf 1761493) (lf 1761493)) (node (lf 3293449) (lf 15570763784) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1026937272601968724) (lf 8191237171017337569328) (lf 1351717)) (node (lf 55531042021443) (lf 954857684640268332) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556818512) (lf 1053965465221333064) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244351) (lf 7453232280287582666764) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 7305766414088694906892) (lf 155659)) (node (lf 56628540137507) (lf 1080987064931844192) (lf 108864000081990) (lf 56628540137507)) (node (lf 1026937276964839556) (lf 8412670155297269645356) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6913024035) (lf 8634058123372137234508) (lf 6913024035) (lf 6913024035))) (node (node (lf 95118293049477) (lf 3408241) (lf 999910174259494932) (lf 95118293049477)) (node (lf 1433647) (lf 8633913981795782049820) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 8412670160794827784246) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630363545429098538) (lf 8855491123045232099428) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14429905047) (lf 112159246352424) (lf 7674584212968361459744) (lf 14429905047)) (node (lf 11437512784544503578662) (lf 837764092583575592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933395) (lf 8412679170193105797178) (lf 5704933395) (lf 5704933395)) (node (lf 7986667575) (lf 909815090625380360) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579355) (lf 981890280943468608) (lf 855785095410728998) (lf 14966579355)) (node (lf 12953575599) (lf 1035951066443415592) (lf 12953575599) (lf 12953575599)) (node (lf 121510733373595) (lf 8486511185782886891584) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 127557308121096) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3391829) (lf 747682203089190932) (lf 1335435)) (node (lf 26940786647049) (lf 1080992560946429963) (lf 7674755369545411149892) (lf 26940786647049)) (node (lf 963883583311200390) (lf 8634085127377715462188) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603336999258325028) (lf 8634040113371674230868) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1302673) (lf 3473785) (lf 7231871356900223533078) (lf 1302673)) (node (lf 12819226791) (lf 963856087936204828) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898132620) (lf 8634103147273783115830) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676941) (lf 909804095508938760) (lf 15906676941) (lf 15906676941))) (node (node (lf 120407194837147) (lf 94567060275244) (lf 882806692772347936) (lf 120407194837147)) (node (lf 7010591510958326464662) (lf 954865381221548072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 186922681647172) (lf 8855464078357723643962) (lf 186922681647172) (lf 186922681647172)) (node (lf 16712130793) (lf 882796790993436680) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805813393) (lf 116557292929096) (lf 1044943976341749798) (lf 10805813393)) (node (lf 869299194036617376) (lf 8264961094718503436332) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101304989) (lf 1026932871938015304) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 936825693675880460) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3277151) (lf 999889283538255892) (lf 13221601413)) (node (lf 129205167038635) (lf 774704902646890524) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829174300739) (lf 7896044233139708969014) (lf 58829174300739) (lf 58829174300739)) (node (lf 61029808365639) (lf 9150639019429028773972) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11879587985) (lf 119855827861515) (lf 1044942875756363798) (lf 11879587985)) (node (lf 132504104607919) (lf 8265096193911231774748) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966989007) (lf 8486367067296275890234) (lf 14966989007) (lf 14966989007)) (node (lf 202317723713616) (lf 15569420296) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1946378261) (lf 1008906381149601846) (lf 1044949473497317408) (lf 1946378261)) (node (lf 1531963) (lf 1053947873035026472) (lf 1531963) (lf 1531963)) (node (lf 14430134423) (lf 1116998268757803072) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 882802288551657480) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 954875280248963148) (lf 891806192090267690) (lf 2886000675)) (node (lf 13624729795) (lf 864785691287486508) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 1035945568885194824) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 7305631306099873546252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106507) (lf 3359079) (lf 107764488110100) (lf 106507)) (node (lf 3288702989) (lf 7896026204447548293148) (lf 3288702989) (lf 3288702989)) (node (lf 8634004080183119200394) (lf 9150449851752004452406) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076843046387410583718) (lf 8486529214475047567450) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 46731190509587) (lf 963856091493089308) (lf 855785094605422618) (lf 46731190509587)) (node (lf 1466531) (lf 9150566931048665137180) (lf 1466531) (lf 1466531)) (node (lf 123709085573325) (lf 8043699252721969889338) (lf 123709085573325) (lf 123709085573325)) (node (lf 811059) (lf 720660604922314760) (lf 811059) (lf 811059))) (node (node (lf 2214846491) (lf 1035930178205564986) (lf 101166076510244) (lf 2214846491)) (node (lf 483357) (lf 1053954470104891432) (lf 483357) (lf 483357)) (node (lf 16711950549) (lf 8855392024062220468288) (lf 16711950549) (lf 16711950549)) (node (lf 3244301) (lf 936853181466918920) (lf 3244301) (lf 3244301))) (node (node (lf 10773348921001831055364) (lf 1080980467862077524) (lf 1044943977012838448) (lf 10773348921001831055364)) (node (lf 55531042086981) (lf 1026915279751938092) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321437) (lf 1053967664244621384) (lf 15101321437) (lf 15101321437)) (node (lf 3440961) (lf 7305676342096147333132) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 1044942875085275148) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1035953267949748324) (lf 999913478834339920) (lf 88859811120685952419553286)) (node (lf 47834058006599) (lf 8043744281021662281772) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772459235) (lf 8486511192379956658252) (lf 15772459235) (lf 15772459235))) (node (node (lf 7526974222789667537028) (lf 3506545) (lf 127558247759892) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 7527136358968959959068) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849485) (lf 8412679167994082541622) (lf 121509793849485) (lf 121509793849485)) (node (lf 129758144512202) (lf 9150639029324633423974) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 1515671) (lf 125353386082344) (lf 7305658338692754096160) (lf 1515671)) (node (lf 101717107957927) (lf 954857684640038952) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150867) (lf 8265123232001670463546) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 87968312459272) (lf 16712130743) (lf 16712130743))) (node (node (lf 1318945) (lf 1026926274868150283) (lf 936849888703545382) (lf 1318945)) (node (lf 12819325111) (lf 1117018059967332392) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 8486529200181396406336) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 675616911396077580) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3359063) (lf 936833390257324052) (lf 1597603)) (node (lf 1400875) (lf 774704900767809564) (lf 936856482015215684) (lf 1400875)) (node (lf 8486466157489704943750) (lf 8634103141776224976940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497681061) (lf 9150566961834990714964) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1433739) (lf 3219847) (lf 7231916392896497319958) (lf 1433739)) (node (lf 62125695688745) (lf 1035913683047874588) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436465227) (lf 8855473083357955145782) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 76973196017672) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 120409073901723) (lf 954857688331354156) (lf 101165808074784) (lf 120409073901723)) (node (lf 9076653869361651826838) (lf 1026922976333217832) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832804037) (lf 8855491099955487916090) (lf 14832804037) (lf 14832804037)) (node (lf 1941725) (lf 999890383049900040) (lf 1941725) (lf 1941725))) (node (node (lf 123705863938193) (lf 117657073008712) (lf 1044949473899970598) (lf 123705863938193)) (node (lf 106115221553312) (lf 7084387488397454164012) (lf 106115221553312) (lf 106115221553312)) (node (lf 8265136760400524181660) (lf 1117004865827602504) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211559) (lf 7231799293808627335180) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3408225) (lf 891803990382395412) (lf 188423)) (node (lf 8633913991695816810634) (lf 8043555121041219354652) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385855918090) (lf 8633913996089433210934) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13208400242012121219142) (lf 8634085150467459645526) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1204243) (lf 136348502523915) (lf 1044943975268007958) (lf 1204243)) (node (lf 132504104607889) (lf 8855392004271011168284) (lf 132504104607889) (lf 132504104607889)) (node (lf 999913480378728646) (lf 918836583665827898) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 132507057856721) (lf 738672804676943880) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214830093) (lf 1053942377423388726) (lf 1044926384021225508) (lf 2214830093)) (node (lf 34638576050203) (lf 116553870278696) (lf 34638576050203) (lf 34638576050203)) (node (lf 16577650887) (lf 8265060184905422045248) (lf 16577650887) (lf 16577650887)) (node (lf 3350935) (lf 127555160375304) (lf 3350935) (lf 3350935))) (node (node (lf 11476967587) (lf 1026932874287022156) (lf 891813893100847152) (lf 11476967587)) (node (lf 15235375299) (lf 8043645201829859950636) (lf 15235375299) (lf 15235375299)) (node (lf 14967070935) (lf 1008926169741606984) (lf 14967070935) (lf 14967070935)) (node (lf 3309873) (lf 1044923083875680268) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155211) (lf 3539303) (lf 891820483057057812) (lf 1155211)) (node (lf 130304007577771) (lf 8633895967397272535068) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 981884780365283382) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 8855491117547673960538) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1243039678052057092) (lf 1026906486007955484) (lf 127555698114586) (lf 1243039678052057092)) (node (lf 12282388627) (lf 8855446047466539712540) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 8633995063081749282874) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023635) (lf 891797393312530440) (lf 2023635) (lf 2023635))) (node (node (lf 2080595991) (lf 105557948628999) (lf 7453376408669798318116) (lf 2080595991)) (node (lf 1564735) (lf 1053958868151468072) (lf 1564735) (lf 1564735)) (node (lf 136354475983060) (lf 8412679173491640680512) (lf 136354475983060) (lf 136354475983060)) (node (lf 3162383) (lf 999906875724562440) (lf 3162383) (lf 3162383))) (node (node (lf 15369347237) (lf 1035945568885194763) (lf 936853188446388286) (lf 15369347237)) (node (lf 117111747289283) (lf 7822338316140471222316) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 1080990361923141704) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195205) (lf 7305703363693911605260) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1044949472155140108) (lf 1138821)) (node (lf 819750800901554310) (lf 1080990363466727526) (lf 7305793463174249873470) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 9150548925446248644652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007363) (lf 8634103159368411021388) (lf 15504007363) (lf 15504007363))) (node (node (lf 253963) (lf 3473779) (lf 7231844335302459260950) (lf 253963)) (node (lf 4228243495) (lf 8265006121918684200988) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 9150548930943806783542) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207784521898) (lf 675616911396012040) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 50031738724379) (lf 131950455947304) (lf 7305676353091263610912) (lf 50031738724379)) (node (lf 135802102669479) (lf 1053936877918584872) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698602707) (lf 9150566947541339553850) (lf 14698602707) (lf 14698602707)) (node (lf 16577781975) (lf 891802890870751240) (lf 16577781975) (lf 16577781975))) (node (node (lf 1297071879269629980) (lf 1053947873035026439) (lf 7305793449980110340134) (lf 1297071879269629980)) (node (lf 1581121) (lf 1117024657037197352) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 8855473088855513284672) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 747674506507747340) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 882793492458504212) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 954848888546983964) (lf 1044949476047454278) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 9150620983040286703660) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474179749) (lf 9150593983432754987092) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1695879) (lf 9060024331) (lf 891813891356016662) (lf 1695879)) (node (lf 62126769446957) (lf 7822338307344378200092) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214727) (lf 9150666024534118629430) (lf 5302214727) (lf 5302214727)) (node (lf 61030076833839) (lf 91262015406088) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 8043618172539944263818) (lf 1008900883859898412) (lf 7674728328156437577760) (lf 8043618172539944263818)) (node (lf 16711622839) (lf 105557948629032) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 954868679756546112) (lf 52232641372183) (lf 52232641372183)) (node (lf 2015422) (lf 101166478606344) (lf 2015422) (lf 2015422))) (node (node (lf 15101075617) (lf 125353386082376) (lf 882806693443436586) (lf 15101075617)) (node (lf 5033746499) (lf 7896044227642150830124) (lf 5033746499) (lf 5033746499)) (node (lf 53332690001951) (lf 1026937269984591944) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326247) (lf 828747003226963980) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3514795) (lf 91266847391764) (lf 1368199)) (node (lf 26941055131685) (lf 8633850931400998748188) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 7822284278442500816950) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608643239) (lf 9150611998930776129622) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 5570207763) (lf 837755301926486044) (lf 6125039693076896153626) (lf 5570207763)) (node (lf 8855301943827497320592) (lf 8412679153700431380508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53331750395977) (lf 1008908577555415098) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506990739664) (lf 855766396733407240) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 121506572230797) (lf 1116992772475125814) (lf 7674638258362913259556) (lf 121506572230797)) (node (lf 105015911211163) (lf 125351037042728) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976533143) (lf 8855355995265201438784) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 108863999754248) (lf 3178761) (lf 3178761))) (node (node (lf 12013854883) (lf 1080976069815566412) (lf 7305766433879904206896) (lf 12013854883)) (node (lf 46734143692867) (lf 8633941012189639344172) (lf 46734143692867) (lf 46734143692867)) (node (lf 14967038111) (lf 1080983764853276744) (lf 14967038111) (lf 14967038111)) (node (lf 3440955) (lf 7674584201973245181964) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1155085) (lf 3457387) (lf 127556502716436) (lf 1155085)) (node (lf 130304007577765) (lf 837755297430192156) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1053942375476953142) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 9150612004428334268512) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 47832446984211) (lf 1116978478555529244) (lf 7674737332057157451802) (lf 47832446984211)) (node (lf 12349489316) (lf 8855464061865049227292) (lf 12349489316) (lf 12349489316)) (node (lf 1008921229322190992) (lf 8043735281518988918842) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1728691) (lf 738678302235164680) (lf 1728691) (lf 1728691))) (node (node (lf 6375596055) (lf 918839882200645639) (lf 1044949473765752868) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 1053959967663112232) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033349713947) (lf 9150548936441364922432) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 936857579513495560) (lf 3293455) (lf 3293455))) (node (node (lf 1368103) (lf 1008926172627337306) (lf 936856486981271620) (lf 1368103)) (node (lf 117111747289221) (lf 8412634126500250615852) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101206689) (lf 1117024657037197384) (lf 15101206689) (lf 15101206689)) (node (lf 3227975) (lf 1044931879968833548) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3457353) (lf 936849886958714892) (lf 286725)) (node (lf 56628540153895) (lf 1026943869403299936) (lf 936857586492899398) (lf 56628540153895)) (node (lf 1026932878448541828) (lf 7896161321232462676012) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778806307) (lf 8634040108973627719756) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293082253) (lf 3285391) (lf 127556636950548) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 8264979100320919928860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082885) (lf 8412634131997808754742) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 9150639026026098540640) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279781031942) (lf 105562176487464) (lf 6493992592248802672672) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 8855491083462813499420) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 8855392020763685584954) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 855771894291628040) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966595743) (lf 954868679756480523) (lf 7305703377987562766374) (lf 14966595743)) (node (lf 106115691405471) (lf 1053962166686400552) (lf 106115691405471) (lf 106115691405471)) (node (lf 12765570287405265141786) (lf 8855419045659984740416) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 127556905418760) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335431) (lf 3293521) (lf 936831191234035732) (lf 1335431)) (node (lf 26940786663461) (lf 1117019160754192486) (lf 1044949475510583358) (lf 26940786663461)) (node (lf 127007486173379) (lf 8855419034664868462636) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 9150639015030982262860) (lf 1876069) (lf 1876069))) (node (node (lf 9961593105864873558022) (lf 3408249) (lf 7305649325995941199894) (lf 9961593105864873558022)) (node (lf 12819243183) (lf 9150449837458353291292) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132676) (lf 8855446061760190873654) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 101164465094664) (lf 16175177957) (lf 16175177957))) (node (node (lf 85232590957989897477251082) (lf 837764098019508268) (lf 7674638256163890004000) (lf 85232590957989897477251082)) (node (lf 135802505322663) (lf 864793387331960872) (lf 135802505322663) (lf 135802505322663)) (node (lf 8043744303020015894674) (lf 9150593969139103825978) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 25233924214) (lf 792724797103849480) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805829789) (lf 1116998270033264704) (lf 882796793812254758) (lf 10805829789)) (node (lf 106115691389089) (lf 7822239236948668891180) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853149) (lf 954875276826345544) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 882782497342128140) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3162463) (lf 792723697592205332) (lf 2483200005)) (node (lf 129204361732267) (lf 6715389547731715719196) (lf 127557308366928) (lf 129204361732267)) (node (lf 50033081294923) (lf 837769591081353270) (lf 50033081294923) (lf 50033081294923)) (node (lf 1062975421309026468) (lf 8634112170965712289876) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 10805715085) (lf 112159246352395) (lf 7453367393773962166294) (lf 10805715085)) (node (lf 11216124835161333678120) (lf 9150503880653881835548) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 7449862223) (lf 8043645209526441345082) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 111055640625160) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 18143888236557) (lf 837769595577647158) (lf 8191246169420499304480) (lf 18143888236557)) (node (lf 16711688377) (lf 1008911876090232872) (lf 16711688377) (lf 16711688377)) (node (lf 12618104419007622332438) (lf 1035933474257174592) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 127554757672968) (lf 3187075) (lf 3187075))) (node (node (lf 2885984291) (lf 128652189450312) (lf 1044942877098541098) (lf 2885984291)) (node (lf 13624713411) (lf 8633913990591875072044) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 981902372551442504) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 6493974566855176880140) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205152082650513412) (lf 3457381) (lf 909823886718533652) (lf 9740205152082650513412)) (node (lf 3020251149) (lf 819740898920677404) (lf 3020251149) (lf 3020251149)) (node (lf 129207314800843) (lf 8486367065097252634678) (lf 129207314800843) (lf 129207314800843)) (node (lf 135805189808295) (lf 8486511200076538052698) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12013756563) (lf 954848891969896476) (lf 828752501724708890) (lf 12013756563)) (node (lf 3691405347) (lf 8412697168098940895260) (lf 3691405347) (lf 3691405347)) (node (lf 12396716465226540220488) (lf 1116994970222919738) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 974931) (lf 999881586956746760) (lf 974931) (lf 974931))) (node (node (lf 120956816408716) (lf 1008908580441292858) (lf 909828290805055524) (lf 120956816408716)) (node (lf 855786745484361882) (lf 954875276826345512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950551) (lf 8412670166292385923136) (lf 16711950551) (lf 16711950551)) (node (lf 3326217) (lf 12348932104) (lf 3326217) (lf 3326217))) (node (node (lf 55528088969251) (lf 1035944471588290644) (lf 1044942877501194288) (lf 55528088969251)) (node (lf 46734412161093) (lf 963864884029227052) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556818464) (lf 1080987063388209224) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277119) (lf 7674593209172499939340) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3244363) (lf 8191210129628363997196) (lf 286731)) (node (lf 56628540203047) (lf 1117015861950873696) (lf 936859785516154954) (lf 56628540203047)) (node (lf 1630279) (lf 8634031084182186917932) (lf 1630279) (lf 1630279)) (node (lf 7181459523) (lf 8855419052257054507084) (lf 7181459523) (lf 7181459523))) (node (node (lf 112710479093893) (lf 3441009) (lf 999913472794427412) (lf 112710479093893)) (node (lf 3288719403) (lf 8855274910680699322396) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849541) (lf 8486457137089800208438) (lf 121509793849541) (lf 121509793849541)) (node (lf 1630361895557480490) (lf 9150639028225121796196) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 100615985488019) (lf 116557292929064) (lf 6494001599448057430048) (lf 100615985488019)) (node (lf 11437512784544503578646) (lf 864785690750451752) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107619411) (lf 8634040099078023069754) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 936836688792256520) (lf 2040055) (lf 2040055))) (node (node (lf 12819095703) (lf 981890281211904064) (lf 882806693175001126) (lf 12819095703)) (node (lf 12953575583) (lf 1053965465221333032) (lf 12953575583) (lf 12953575583)) (node (lf 122610245066955) (lf 8634085138372831739968) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 114356591919112) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3424597) (lf 101165404733460) (lf 1597579)) (node (lf 1333091880732508196) (lf 1117021359509012586) (lf 1044946177378304068) (lf 1333091880732508196)) (node (lf 1035941177349128326) (lf 8855446056262632734764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 195719848296484) (lf 9150548947436481200212) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1433745) (lf 3506553) (lf 7305658333195195957270) (lf 1433745)) (node (lf 1450033) (lf 981870486714122268) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 8855464076158700388406) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676909) (lf 936825693675814920) (lf 15906676909) (lf 15906676909))) (node (node (lf 102814874558611) (lf 94567328710700) (lf 891813892027105312) (lf 102814874558611)) (node (lf 9076653869361651925158) (lf 963872580610506792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681647124) (lf 9150611983537613340730) (lf 186922681647124) (lf 186922681647124)) (node (lf 16712130745) (lf 891803990382395400) (lf 16712130745) (lf 16712130745))) (node (node (lf 12953329821) (lf 116557561364552) (lf 7674755353052736733222) (lf 12953329821)) (node (lf 106115624272048) (lf 8412535047308448284716) (lf 106115624272048) (lf 106115624272048)) (node (lf 14832804045) (lf 1035940071326974024) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 999876089398591500) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 792724797103849492) (lf 13221798021)) (node (lf 129205167022243) (lf 7527046286976412385308) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979607107) (lf 8043618185729653817398) (lf 58829979607107) (lf 58829979607107)) (node (lf 56631493189671) (lf 9150666041026793046100) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14027071633) (lf 123154362793995) (lf 7453376400973216923670) (lf 14027071633)) (node (lf 106114751766673) (lf 8412670146501176623132) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 8633941019886220738618) (lf 13893198023) (lf 13893198023)) (node (lf 202317723713584) (lf 7382138888) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1946378253) (lf 1035927978913873974) (lf 828753601907441700) (lf 1946378253)) (node (lf 4228341787) (lf 1080969471201902632) (lf 4228341787) (lf 4228341787)) (node (lf 14967038151) (lf 7822338327135587500096) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 891809487940616200) (lf 3293443) (lf 3293443))) (node (node (lf 3422871587) (lf 963882479772155980) (lf 1044949474168406058) (lf 3422871587)) (node (lf 14161600707) (lf 7527136367765052981292) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 1053959967663112264) (lf 15101321423) (lf 15101321423)) (node (lf 3178801) (lf 7453205258689818394636) (lf 3178801) (lf 3178801)))) (node (node (node (lf 221195) (lf 3408231) (lf 108863999754260) (lf 221195)) (node (lf 11068262641749675245580) (lf 8043600157037493141532) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8634058124478226456714) (lf 918834384642572342) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1108013067185733798) (lf 8634103167064992415834) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 46731190509573) (lf 981870489734168604) (lf 891813891624452122) (lf 46731190509573)) (node (lf 1466515) (lf 8412724189696705167388) (lf 1466515) (lf 1466515)) (node (lf 132505178595533) (lf 8265060181606887161914) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 747682203089190920) (lf 679987) (lf 679987))) (node (node (lf 2214846487) (lf 1053944576715079738) (lf 7305766427282834440228) (lf 2214846487)) (node (lf 532525) (lf 1080976068271767592) (lf 532525) (lf 532525)) (node (lf 1843413) (lf 9150539929242110165056) (lf 1843413) (lf 1843413)) (node (lf 3260685) (lf 891820483057057800) (lf 3260685) (lf 3260685))) (node (node (lf 11611185315) (lf 981902375571374166) (lf 1044949474571059248) (lf 11611185315)) (node (lf 55530505150469) (lf 1035922479140896812) (lf 55530505150469) (lf 55530505150469)) (node (lf 123710025212113) (lf 1080989262411497544) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522881) (lf 7453250294686092181516) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 7674737324360576057356) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1080989263955099748) (lf 127557308973136) (lf 88859811120685952352403462)) (node (lf 56630151028807) (lf 8412679162496524402732) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 8634085144969901506636) (lf 15369789635) (lf 15369789635))) (node (node (lf 7527046280383705464964) (lf 3359091) (lf 7231817313704694988822) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 7822284264148849655836) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 8486466144289054965814) (lf 130305886871693) (lf 130305886871693)) (node (lf 129758144512170) (lf 9150666050922397696102) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 1515681) (lf 126452897726504) (lf 7453232291282698944544) (lf 1515681)) (node (lf 105015777091751) (lf 981879282806915112) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 8412697184591615311930) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 747687700647411720) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749213) (lf 1026926277485690944) (lf 999900283486847014) (lf 35736342749213)) (node (lf 12819325103) (lf 1117019159478976552) (lf 12819325103) (lf 12819325103)) (node (lf 999920078253867210) (lf 8634103152771341254720) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 693631310173995020) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 999883785980035092) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 837755296490520604) (lf 1044957172494745668) (lf 32438747504683)) (node (lf 44535120453701) (lf 8855464070661142249516) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 8412724220483030745172) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695883) (lf 3416479) (lf 7305703369191469744150) (lf 1695883)) (node (lf 62126769446959) (lf 1053928081825792028) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465223) (lf 9150620988537844842550) (lf 5436465223) (lf 5436465223)) (node (lf 62129856929871) (lf 82464848642056) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 120409073868947) (lf 963864887586111532) (lf 7305766425083811184672) (lf 120409073868947)) (node (lf 9076653868811560468630) (lf 1035930175722176552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960574963908) (lf 9150639005135377612858) (lf 120960574963908) (lf 120960574963908)) (node (lf 1933532) (lf 127554489204744) (lf 1933532) (lf 1933532))) (node (node (lf 123708011454621) (lf 119856096297032) (lf 1044957170481479718) (lf 123708011454621)) (node (lf 1597507) (lf 837764093523214380) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 963886874261880904) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7305586270103599759372) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3440993) (lf 936839987327189012) (lf 319495)) (node (lf 8633913990596238000266) (lf 8264916049926136627228) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 9150422830154240180278) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13208400242012121219110) (lf 8855446079352376918102) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1543675923) (lf 85770966990876) (lf 7674755344256643710998) (lf 1543675923)) (node (lf 864788446912544912) (lf 9150539909450900865052) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 954865381221662778) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 747680004065902600) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1946329101) (lf 1053942377691824182) (lf 828759099465662500) (lf 1946329101)) (node (lf 11584834533905444192282) (lf 117653516124200) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14430036119) (lf 8412634137495366893632) (lf 14430036119) (lf 14430036119)) (node (lf 3482023) (lf 96764405612552) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 1026932874555457612) (lf 936849889374634032) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8265006130714777223212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070927) (lf 1026940568519524424) (lf 14967070927) (lf 14967070927)) (node (lf 3359031) (lf 6125057699778824273932) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1269899) (lf 3359083) (lf 909834881834975252) (lf 1269899)) (node (lf 95119232770189) (lf 8855256896282189807644) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 1008906378532159542) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803303) (lf 9150639022727563657306) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1243039678521843716) (lf 1026906483658555403) (lf 7305793443383040573466) (lf 1243039678521843716)) (node (lf 12550824099) (lf 9150593952646429409308) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579089) (lf 8855355991966666555450) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 909811792090447880) (lf 2023603) (lf 2023603))) (node (node (lf 4228112411) (lf 105562176553024) (lf 7674737337554715590692) (lf 4228112411)) (node (lf 35738356244535) (lf 1117009263874179112) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 8486466149786613104704) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 127556502716424) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565637) (lf 1080981567373705302) (lf 999903583229689918) (lf 125905692565637)) (node (lf 125907840311491) (lf 7896125292435443646508) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305041) (lf 1117019159478976584) (lf 15101305041) (lf 15101305041)) (node (lf 3227973) (lf 7453277316283856453644) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 936825695689637900) (lf 1204357)) (node (lf 1035923583015338118) (lf 1080990361923141643) (lf 8191237178713918963774) (lf 1035923583015338118)) (node (lf 98531217785703672605851654) (lf 8265123224305089069100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007331) (lf 8855464088253328293964) (lf 15504007331) (lf 15504007331))) (node (node (lf 385035) (lf 3506547) (lf 7305631311597431685142) (lf 385035)) (node (lf 7449468967) (lf 8412580074508629049372) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301325) (lf 8412697182392592056374) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177963) (lf 693631310173929480) (lf 16175177963) (lf 16175177963))) (node (node (lf 50031738740763) (lf 131950724382760) (lf 1044928582776078368) (lf 50031738740763)) (node (lf 105015642841255) (lf 1116987273641295912) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134467) (lf 8412724206189379584058) (lf 14430134467) (lf 14430134467)) (node (lf 16577781943) (lf 909817289648668680) (lf 16577781943) (lf 16577781943))) (node (node (lf 1297089471455674396) (lf 1053947874981527616) (lf 7453367402570055188518) (lf 1297089471455674396)) (node (lf 35738356162593) (lf 6863008545114027376684) (lf 35738356162593) (lf 35738356162593)) (node (lf 999919527894007962) (lf 9150620994035402981440) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293467) (lf 765688905285664780) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 891800691847462932) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1026906483658653724) (lf 936857581526843462) (lf 90068884478223274941366282)) (node (lf 1477224663142154308) (lf 8855491092258906521644) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 130307497435301) (lf 8486529211176512684116) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433759) (lf 100064618266635) (lf 909828289865531414) (lf 1433759)) (node (lf 62126769446953) (lf 7896125283639350624284) (lf 62126769446953) (lf 62126769446953)) (node (lf 6375989323) (lf 864793387868880954) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143666995246) (lf 96760244633608) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 8043618171440365453450) (lf 1035922479140667403) (lf 8191237162221244547104) (lf 8043618171440365453450)) (node (lf 12953526455) (lf 918839882200645672) (lf 12953526455) (lf 12953526455)) (node (lf 65427317907479) (lf 963875879145504832) (lf 65427317907479) (lf 65427317907479)) (node (lf 16510599358) (lf 882798990016725000) (lf 16510599358) (lf 16510599358))) (node (node (lf 123708011454609) (lf 125353654517832) (lf 891813892698193962) (lf 123708011454609)) (node (lf 5570617411) (lf 8043618180232095678508) (lf 5570617411) (lf 5570617411)) (node (lf 105784551419033653416149022) (lf 1035944469373550664) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457321) (lf 7231817308207136849932) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1630343) (lf 3309923) (lf 882798990016725012) (lf 1630343)) (node (lf 3288703019) (lf 8855211860285916020764) (lf 3288703019) (lf 3288703019)) (node (lf 129206375243971) (lf 7896071254737473241142) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805324288199) (lf 9150621006130030886998) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1812127763) (lf 864776894657298439) (lf 828750302701420570) (lf 1812127763)) (node (lf 1080969475564880016) (lf 8486466129995403804700) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 62127843418185) (lf 1026922976333332538) (lf 62127843418185) (lf 62127843418185)) (node (lf 132506990739632) (lf 882787994900283400) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 121506840682637) (lf 864793392365174842) (lf 1044931881579446308) (lf 121506840682637)) (node (lf 102816351084699) (lf 126450682888232) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798001593970114710) (lf 9150503900445091135552) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 111063023042568) (lf 3211529) (lf 3211529))) (node (node (lf 15235080355) (lf 963886877818667092) (lf 7305793455477668479024) (lf 15235080355)) (node (lf 55530236715075) (lf 8855301941074556616748) (lf 55530236715075) (lf 55530236715075)) (node (lf 8265145767599913156766) (lf 1117012562409111624) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3506491) (lf 828753600296828940) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42334217805837) (lf 3506539) (lf 107759522054164) (lf 42334217805837)) (node (lf 130304007577741) (lf 7527109337371195686940) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495239061920104516) (lf 1116992771199664182) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131957033582820) (lf 8634112177562782056544) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 47832447049751) (lf 1116978478823964700) (lf 8191246166121964421146) (lf 47832447049751)) (node (lf 1507506) (lf 9150611967044938924060) (lf 1507506) (lf 1507506)) (node (lf 1080978823360118928) (lf 8265096210403906191418) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 135255098540210) (lf 747685501624123400) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6375858207) (lf 918839886160166976) (lf 828755801064947750) (lf 6375858207)) (node (lf 11732417495893935505438) (lf 1117010363385823272) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558297154224275530) (lf 8265123235300205346880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326223) (lf 999907975236206600) (lf 3326223) (lf 3326223))) (node (node (lf 25841275035683) (lf 1026940571136852058) (lf 999906881764573252) (lf 25841275035683)) (node (lf 125907840311429) (lf 8486421102795223040044) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714698912) (lf 8265096220299510841420) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260743) (lf 855785093665898508) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 548869) (lf 3490121) (lf 999900281742016524) (lf 548869)) (node (lf 30239724199971) (lf 1035951068658057312) (lf 999907981276201030) (lf 30239724199971)) (node (lf 1026937276495052932) (lf 8043735273822407524396) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181492323) (lf 9150548943038434689100) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479126669) (lf 3309935) (lf 108859033698324) (lf 112710479126669)) (node (lf 1062944631225090188) (lf 8412553052910864777244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301387) (lf 8633995060882726027318) (lf 121510062301387) (lf 121510062301387)) (node (lf 61030076604459) (lf 9150666047623862812768) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12282159251) (lf 9060286504) (lf 7010501426313609642016) (lf 12282159251)) (node (lf 34638307581975) (lf 9150638988642703196188) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107603027) (lf 9150539925943575281722) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 882793492458504200) (lf 7986798679) (lf 7986798679))) (node (node (lf 10671579287) (lf 954868683447631936) (lf 7674638259462424887334) (lf 10671579287)) (node (lf 12953575611) (lf 1117012562409111592) (lf 12953575611) (lf 12953575611)) (node (lf 122610379350219) (lf 9150566950839874437184) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293461) (lf 111058056986632) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3342673) (lf 999881586956746772) (lf 1597575)) (node (lf 22542605918217) (lf 1080992560946429959) (lf 8191246189211708604484) (lf 22542605918217)) (node (lf 127008023044291) (lf 9150566939844758159404) (lf 127008023044291) (lf 127008023044291)) (node (lf 195719848542276) (lf 9150666036628746534988) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1187979) (lf 3424633) (lf 7674584207470803320854) (lf 1187979)) (node (lf 11745452199) (lf 918820090991411228) (lf 11745452199) (lf 11745452199)) (node (lf 8117504253868195217548) (lf 9150593966940080570422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 882782497342062600) (lf 16175177933) (lf 16175177933))) (node (node (lf 85232590957989897410068490) (lf 864785690750451719) (lf 1044931881311010848) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 102259413696552) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 8486529196882861523002) (lf 1744981) (lf 1744981)) (node (lf 25233924214) (lf 101166210138120) (lf 25233924214) (lf 25233924214))) (node (node (lf 123705863954589) (lf 112159246352456) (lf 7674737338654227218470) (lf 123705863954589)) (node (lf 106115691323553) (lf 7896026213243641315372) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 963882476215304264) (lf 15101305045) (lf 15101305045)) (node (lf 3293473) (lf 891789696731086860) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630683653) (lf 3211615) (lf 891802890870751252) (lf 4630683653)) (node (lf 102815948431523) (lf 6862963500321660567580) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 7527109351664846848054) (lf 50032947060803) (lf 50032947060803)) (node (lf 1062977070777794724) (lf 9150621005030519259220) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 11879456909) (lf 116557292929035) (lf 7674728322658879438870) (lf 11879456909)) (node (lf 106114751783085) (lf 7896161312436369653788) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448523) (lf 8265006138411358617658) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 114354578161672) (lf 1974385) (lf 1974385))) (node (node (lf 2214830107) (lf 100064618414134) (lf 1044943975939096608) (lf 2214830107)) (node (lf 2039993) (lf 1026926274868150312) (lf 2039993) (lf 2039993)) (node (lf 14967038163) (lf 1053947873035092032) (lf 14967038163) (lf 14967038163)) (node (lf 3195139) (lf 101166881308680) (lf 3195139) (lf 3195139))) (node (node (lf 3422855203) (lf 131950455947336) (lf 7674737340853250474026) (lf 3422855203)) (node (lf 14161584323) (lf 8855274919476792344620) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 1008923970718318664) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 828750301761896460) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188989886728839174) (lf 3506533) (lf 936845484885409812) (lf 1188989886728839174)) (node (lf 3288703013) (lf 7527091322972686172188) (lf 3288703013) (lf 3288703013)) (node (lf 129207314768067) (lf 8633941017687197483062) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108013067185963206) (lf 8634085152666482901082) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 14161240211) (lf 954848888546885643) (lf 828753601236353050) (lf 14161240211)) (node (lf 1499315) (lf 8486484144393913319452) (lf 1499315) (lf 1499315)) (node (lf 12396716473473078771788) (lf 7822338323837052616762) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 974899) (lf 127553415331848) (lf 974899) (lf 974899))) (node (node (lf 120957017759884) (lf 1026922978950807610) (lf 936849888569327652) (lf 120957017759884)) (node (lf 532539) (lf 1008918473160097832) (lf 532539) (lf 532539)) (node (lf 1843415) (lf 8486457142587358347328) (lf 1843415) (lf 1843415)) (node (lf 3178765) (lf 882809985133166600) (lf 3178765) (lf 3178765))) (node (node (lf 55528357437477) (lf 1035944469373550603) (lf 7674737344151785357360) (lf 55528357437477)) (node (lf 55530505183301) (lf 981879282807144492) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457250336) (lf 1117015860944044104) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 8191102043237306908684) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548875) (lf 3260747) (lf 7305793435686459179020) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1035953267681312868) (lf 127556906319946) (lf 88858040197222780681601030)) (node (lf 47833655337027) (lf 8855392013067104190508) (lf 47833655337027) (lf 47833655337027)) (node (lf 106993846205060452603936802) (lf 9150566957436944203852) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 112711552966797) (lf 3457393) (lf 127557308121108) (lf 112711552966797)) (node (lf 3288719399) (lf 9150422815860589019164) (lf 3288719399) (lf 3288719399)) (node (lf 130305886871749) (lf 8634031089679745056822) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900137643) (lf 9150666049822886068324) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 7896026205551422750854) (lf 117656804573224) (lf 828753601639006240) (lf 7896026205551422750854)) (node (lf 11437512780695877238806) (lf 94562832187432) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839151171) (lf 8855401027962940342330) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 999887084514967560) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579351) (lf 1008911878707740736) (lf 891813892429758502) (lf 14966579351)) (node (lf 105015911309487) (lf 1080987063388209192) (lf 105015911309487) (lf 105015911309487)) (node (lf 122610245066907) (lf 8855446067257749012544) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 127558247759880) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3473749) (lf 882790193923571732) (lf 1335443)) (node (lf 1333088032240467976) (lf 1117021359777448042) (lf 8191291225207982391364) (lf 1333088032240467976)) (node (lf 1035945575395639430) (lf 9150593961442522431532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108474425541) (lf 8412697198885266473044) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1695889) (lf 3539321) (lf 7674593214670058078230) (lf 1695889)) (node (lf 26941189365801) (lf 1008892084880998428) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854109071898083468) (lf 9150611981338590085174) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 999876089398525960) (lf 15906480301) (lf 15906480301))) (node (node (lf 120407060603027) (lf 918828891043889196) (lf 936849888300892192) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 981886979388424232) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186922681532436) (lf 8855473085556978401338) (lf 186922681532436) (lf 186922681532436)) (node (lf 16712016057) (lf 909818389160312840) (lf 16712016057) (lf 16712016057))) (node (node (lf 15100813469) (lf 117653516124167) (lf 1044946175365038118) (lf 15100813469)) (node (lf 106115624272032) (lf 8633895976193365557292) (lf 106115624272032) (lf 106115624272032)) (node (lf 14832803997) (lf 1053954470104891464) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 127552744226828) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3342687) (lf 101166210138132) (lf 1105927)) (node (lf 6862972516324592599178) (lf 7822194192156302082076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 8264979114614571089974) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029808136231) (lf 8412697199984778100822) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14027202705) (lf 126452897726475) (lf 7674737329858134196246) (lf 14027202705)) (node (lf 132504104607917) (lf 8486457122796149047324) (lf 132504104607917) (lf 132504104607917)) (node (lf 14966972619) (lf 8855301948771138011194) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792661942320) (lf 693636807732150280) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143888187405) (lf 1035927976698888203) (lf 7305658340891777351716) (lf 18143888187405)) (node (lf 3959840795) (lf 1116998268757737512) (lf 3959840795) (lf 3959840795)) (node (lf 16577716439) (lf 7896125303430559924288) (lf 16577716439) (lf 16577716439)) (node (lf 3318163) (lf 909823886718533640) (lf 3318163) (lf 3318163))) (node (node (lf 6644097059) (lf 1008918475777507404) (lf 127554758230058) (lf 6644097059)) (node (lf 15235342531) (lf 7822284272944942678060) (lf 15235342531) (lf 15235342531)) (node (lf 15101321375) (lf 1080981565829988424) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 7674566187574735667212) (lf 3244337) (lf 3244337)))) (node (node (node (lf 352267) (lf 3424615) (lf 114361557975060) (lf 352267)) (node (lf 97318390292645) (lf 8264961085922410414108) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058123378647646346) (lf 954863182198407222) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1108012517094375590) (lf 8855464095949909688410) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1243008891726479364) (lf 1008892087498440732) (lf 936849887898239002) (lf 1243008891726479364)) (node (lf 12550856883) (lf 8486511165991677591580) (lf 12550856883) (lf 12550856883)) (node (lf 132506252353743) (lf 8412634134196832010298) (lf 132506252353743) (lf 132506252353743)) (node (lf 1666396739890462770) (lf 101165404733448) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 4228128799) (lf 1080966174479351866) (lf 7305793448880598712356) (lf 4228128799)) (node (lf 532509) (lf 1117004865827602472) (lf 532509) (lf 532509)) (node (lf 2040021) (lf 8043744292016778559552) (lf 2040021) (lf 2040021)) (node (lf 3293453) (lf 909834881834975240) (lf 3293453) (lf 3293453))) (node (node (lf 15369281699) (lf 981902375839809622) (lf 891817192172601406) (lf 15369281699)) (node (lf 55531042021381) (lf 1053936877918814252) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101321425) (lf 1117018059967332424) (lf 15101321425) (lf 15101321425)) (node (lf 3547567) (lf 828759097855049740) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 8191246158425383026700) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 1053968763756265483) (lf 114361558220880) (lf 127005338427555)) (node (lf 56630687899719) (lf 8634040091381441675308) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789603) (lf 9150593979034708475980) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046286980976582794) (lf 3391859) (lf 7305604289999667413014) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 7896071240443822080028) (lf 4228243499) (lf 4228243499)) (node (lf 121510062301381) (lf 8634040096878999814198) (lf 121510062301381) (lf 121510062301381)) (node (lf 129758144315562) (lf 9150666053121420951658) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 12349341846) (lf 126453166161960) (lf 7674593220167616217120) (lf 12349341846)) (node (lf 135802505339063) (lf 1008900880973791272) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916739) (lf 8634058113476532584506) (lf 14295916739) (lf 14295916739)) (node (lf 2023639) (lf 101166075904008) (lf 2023639) (lf 2023639))) (node (node (lf 53330676293663) (lf 1035933474257108999) (lf 127555698212902) (lf 53330676293663)) (node (lf 12819325087) (lf 1080992560946429992) (lf 12819325087) (lf 12819325087)) (node (lf 999920078253867162) (lf 8855464081656258527296) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 720652908340871180) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3424599) (lf 747685501624123412) (lf 1089541)) (node (lf 32438613270563) (lf 864776894657396764) (lf 127556503060548) (lf 32438613270563)) (node (lf 40136939708425) (lf 9150611975841031946284) (lf 40136939708425) (lf 40136939708425)) (node (lf 130307766132933) (lf 8634085149367948017748) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1302663) (lf 3383707) (lf 7674638250666331865110) (lf 1302663)) (node (lf 35737416605737) (lf 1080949679992668188) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376005711) (lf 8855491097756464660534) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929839) (lf 84664140333064) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 6862900449933387776138) (lf 981879285827190828) (lf 1044939577892519968) (lf 6862900449933387776138)) (node (lf 12953526455) (lf 1080966172666970152) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 9150666026733141884986) (lf 1761367) (lf 1761367)) (node (lf 16577716415) (lf 91266847391752) (lf 16577716415) (lf 16577716415))) (node (node (lf 12953329809) (lf 123154362794056) (lf 828759099868315690) (lf 12953329809)) (node (lf 4765294659) (lf 7527109346167288709164) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 981901273039798344) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 7674521151578461880332) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3473761) (lf 999890383049900052) (lf 581639)) (node (lf 8633913991695749628042) (lf 8412490002516081475612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416455883) (lf 864791188845625398) (lf 120410416455883) (lf 120410416455883)) (node (lf 13208400238163494748198) (lf 8486529212276024311894) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1812111379) (lf 774704907143184412) (lf 1044949472826228758) (lf 1812111379)) (node (lf 1080969475564880044) (lf 8043744272225569259548) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412361) (lf 963872580610621498) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057660081) (lf 792716001010696200) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521223397517) (lf 1080963975187660854) (lf 7231916400593078714404) (lf 88521223397517)) (node (lf 105015911276715) (lf 119852807815208) (lf 105015911276715) (lf 105015911276715)) (node (lf 122609976631495) (lf 8486421113790339317824) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 104465953177608) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 1035940073541779532) (lf 999900284157935664) (lf 15235063971)) (node (lf 1613893) (lf 8412580083304722071596) (lf 1613893) (lf 1613893)) (node (lf 14967070879) (lf 1035947767908483144) (lf 14967070879) (lf 14967070879)) (node (lf 3408183) (lf 6493992581253686394892) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1400971) (lf 3391851) (lf 936856480001851412) (lf 1400971)) (node (lf 130303739125901) (lf 9150404801462079504412) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921869) (lf 1026920777310076982) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803301) (lf 9150666044325327929434) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1237015) (lf 1035913685262712860) (lf 7674728324857902694426) (lf 1237015)) (node (lf 12550824083) (lf 8486529180390187106332) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353681) (lf 9150503897146556252218) (lf 132506252353681) (lf 132506252353681)) (node (lf 1859795) (lf 936833390257324040) (lf 1859795) (lf 1859795))) (node (node (lf 6375596059) (lf 105557948629003) (lf 8191246171619522560036) (lf 6375596059)) (node (lf 35738356244511) (lf 1008923970718318632) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909905995) (lf 8634040102376557953088) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244303) (lf 107759522054152) (lf 3244303) (lf 3244303))) (node (node (lf 15369281669) (lf 1117010364392734806) (lf 127556101013566) (lf 15369281669)) (node (lf 125908377182403) (lf 8043699245025388494892) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101304993) (lf 1080992560946430024) (lf 15101304993) (lf 15101304993)) (node (lf 3162439) (lf 7674638245168773726220) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1044957168736649228) (lf 1335429)) (node (lf 1035927981061849222) (lf 1080990363735162982) (lf 1044942878440718398) (lf 1035927981061849222)) (node (lf 98531217821735768226848774) (lf 8412697176895033917484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15772442819) (lf 9150611993433217990732) (lf 15772442819) (lf 15772442819))) (node (node (lf 385055) (lf 3539315) (lf 7674566193072293806102) (lf 385055)) (node (lf 7449600047) (lf 8486367050803601473564) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323533) (lf 8634058111277509328950) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726117) (lf 720652908340805640) (lf 15906726117) (lf 15906726117))) (node (node (lf 50031738707987) (lf 136348502523944) (lf 828759099197227040) (lf 50031738707987)) (node (lf 105015642841239) (lf 837769590141796392) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430134419) (lf 8486511182484352008250) (lf 14430134419) (lf 14430134419)) (node (lf 16577650871) (lf 936838887815544840) (lf 16577650871) (lf 16577650871))) (node (node (lf 10625756967207516225564) (lf 1053947873035026443) (lf 7674728331454972461094) (lf 10625756967207516225564)) (node (lf 4362477601) (lf 7084369473998944649260) (lf 4362477601) (lf 4362477601)) (node (lf 15101305051) (lf 8855491103254022799424) (lf 15101305051) (lf 15101305051)) (node (lf 3178785) (lf 792710503452540940) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 936836688792256532) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 1053928081825529884) (lf 1044957172628963398) (lf 90068884532267570048622602)) (node (lf 1477220814650114056) (lf 9150638997438796218412) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1062977070778040516) (lf 8634103163766457532500) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1695903) (lf 102263909990407) (lf 936849887629803542) (lf 1695903)) (node (lf 11215908654132681343016) (lf 8412634117704157593628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 7449731147) (lf 7527136375461634375738) (lf 7449731147) (lf 7449731147)) (node (lf 110620845065368920025317422) (lf 12348194824) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 8043618172539877081226) (lf 1053936879865249836) (lf 1044942876427452448) (lf 8043618172539877081226)) (node (lf 136902151184567) (lf 954868679756480552) (lf 136902151184567) (lf 136902151184567)) (node (lf 65426780905495) (lf 981890277923422272) (lf 65426780905495) (lf 65426780905495)) (node (lf 1818814) (lf 891806189405683720) (lf 1818814) (lf 1818814))) (node (node (lf 8265006124671624773776) (lf 126452897726536) (lf 936849888971980842) (lf 8265006124671624773776)) (node (lf 6644359235) (lf 8264979109117012951084) (lf 6644359235) (lf 6644359235)) (node (lf 12913153249393756454942) (lf 1053958868151468104) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522857) (lf 7305604284502109274124) (lf 3522857) (lf 3522857)))) (node (node (node (lf 40134925950981) (lf 3375461) (lf 891806189405683732) (lf 40134925950981)) (node (lf 26941055131661) (lf 9150359765465805717532) (lf 26941055131661) (lf 26941055131661)) (node (lf 129207314784459) (lf 8043645207327418089526) (lf 129207314784459) (lf 129207314784459)) (node (lf 135805324288167) (lf 8855491115348650704982) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5570224147) (lf 864776894657298443) (lf 7231844337501482516506) (lf 5570224147)) (node (lf 1080969475564863632) (lf 8634040082585348653084) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62128917192781) (lf 1035930175722291258) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506990543024) (lf 891795194289242120) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 87971467575436) (lf 102263641669690) (lf 855785095276511268) (lf 87971467575436)) (node (lf 104466155454634) (lf 128649974579240) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101255893) (lf 7896161332227578953792) (lf 15101255893) (lf 15101255893)) (node (lf 3227913) (lf 114361557975048) (lf 3227913) (lf 3227913))) (node (node (lf 12013887651) (lf 1008922874092453972) (lf 7453367408067613327408) (lf 12013887651)) (node (lf 46734412128323) (lf 9150449846254446313516) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 1026943867054456904) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7231871351402665394188) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9887652997285959254020) (lf 3162479) (lf 909835981346619412) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 7822257242551085383708) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920104460) (lf 7822338321638029361206) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136355080093924) (lf 8855473106447699329120) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10256632915856606773254) (lf 100064618266664) (lf 1044949473094664218) (lf 10256632915856606773254)) (node (lf 1458340) (lf 8634112140179386712092) (lf 1458340) (lf 1458340)) (node (lf 1080987069898670224) (lf 8412670162993851039802) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023543) (lf 765699900402040840) (lf 2023543) (lf 2023543))) (node (node (lf 10805829787) (lf 918839882200645643) (lf 7231889380094826070054) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 1008926169741606952) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1558297154224275482) (lf 8412697187890150195264) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178773) (lf 127556636950536) (lf 3178773) (lf 3178773))) (node (node (lf 30239321546787) (lf 1035947770123173978) (lf 127556503666756) (lf 30239321546787)) (node (lf 125908377182341) (lf 8633995055385167888428) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 8412670172889455689804) (lf 1859683) (lf 1859683)) (node (lf 3293511) (lf 882806691430170636) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p41838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35407f53c3806210229e0c07503164e2a9dfc18101854ef60e881f8a777134433740a5896e02923bcc77901494dd602a9374a773033c26480c2a717033c990c4cb01851e3699080828f0b22143c2477780a20294028877711421e349c580fea76f10e49dac6c909c94ece3fb875a8ea70144038875327294ec602d866108614ebe23984fca71b0eec9c65327a64e02929d6c7f9101722cc40553ab80ee0a84061446d80f211b29d4c2d101854ca6052932902011fee05287730eee22c4450875b0ff6018c003841a88e301e423853a780b60a8c06153a58876138a9d0c17500da4e829d1c30726154e8606e8307268d4e7e05782dca73b18940fc539b8072020a9ccc75f0f894e56259805107764e529cbc051272b10e420e5391a72202929c9c81d09c94e463bb875f00c91df63be80a4a71f0144080538d8d0e11529c5c303043549fe2f0927ea7131d7c410538787ea19129abc77301494bee97d8210912f22d444b86ee8f734d5c3dc53858db20b729c1c051044e00f403053818ebe1f3a9bfc229051e4c2a9bec39d05894dee2f084e8a6170144999884d0f72083c008800526154cce02887630f224cca993d32704251f9644287e4a6f31b6416c530f814a4c3c0d0537784b20b529bac0dd02e601bc1a9830702424d9c9b9d32b0f314c5600b80a5262a1d1a3e3c84d0f8d4c5e03b93168feb22843fa48018fd22002990d32101491dd63ba80a4a4ff0294274927f0ee54dc601d80510286018c9b7c78101dd4db69a4819aa63b074498e536b80a201fc03193698ebe1daa9b3c0dd01fd08ee1a9823aa6cb14342db857e911f016c447536380de08ea9b0c22d0f7a22aa9afc05102da066c07f935da6561e8a9adc8270fd21dc29acc7c726af21343b75355818e09e416a534380e6031c13c93428e9f1d3c413535383c60bfa9a8c2a304351ef644887bca69f04442ae47578eae20c2447c2a3111d4a9e28085e4907b22d441e48a79152229a3bdc77b014920ae45a882a8f831f0495382be8f031e04459875c8f8708f405293150f854d3645887c0a697072c32782148f6b22843da53498f461d7e450875ea68b01541149344a68f014c052932902094d1601d80608ed322cc3b452f5a5ea0b0297fc6ef25fe217a9a1c04901214cde037805503964cdc11e87b3268322cc3e15327a64e1ed299fc055266d4cf60b58145014a0204990c77311621d9a3d8c26905811d4e400874f814a1d4c3be47458f621ee43a2874f0eb61ffc990533b8eee0292990d32100c94ce645087faa66f072c1085335877614ec210533380c2000c07f5323a6460292998c079265f131c061532da6520292992d32501494cae450878ca6531e34993c8a10eed4c963bc929f01fd4c8e3bd82c30fa71d3c3e95321800e10723c4c8b10f114c7e029803d25e7018405292f30eb54c76155805b062a086a3cdc8850f354c1e98387b0a63705cc07f531991621ec23cbc8b30f2d4c5e0e982568fef22c43fb531591661dd2989c79f03394c460cd80a5261f4bcc3cf413b80ea04ea986c0ab05a91e3e3c788850f6d4c2e07f806126131e24983c8b10eb54c160cd930381de1e84980c8b30f014bfe45b8894a5f301dc97c529180f24a4297ec74f0f7121de45a8876a5f71ee4052874f0ef54be61548252827f01d4070813ea5ef0afc97ac0a50f9a4bce4588772a5e3016c155888f83a2086a3aac755111d4bbe03a813e8fb3138495b47598eb21f62976c1db03ba1bf2975c52d0e4f20c439387578eae22b2974c7010e454b9e0d58166a5cb03340df52e38e0e105c2a052e185ce0bf2416c5e50a0a2154416852ca5bf074c02481f88fab22dc3ea52dd85d24b6e1a382fca5b3109c1ea52d786860bf296ac2e905f94b4e2d187349133226437752d189ea1b7a416c8a910594b3e386873aa59b173496147dd9086216c3ee52cb905220ee45b883aa59320ec45b88a2a58f1bbc41f88a911314b164148833916e20ca961c2d30596030a311c02f0062188a960c5b1010e06cc0b152bf8552093a95ec2a704a14aee2d686ab07f2129295cc6a10b46117c25252b78e464ad62f18501914e22a442a44f989f202bc28052b38a0a14aa958c1d503a60d8a957c36106c64ab603b81d305520942955c38706c149ee1e5927aa55301e426683cb08e14a9e45887cca54b13440c7855b0bb91f8645887e0a5470174216871b08554a863fe929f910a1e3a94ec42d2537196432e86fca5330ba417d5297816a02ec01a529583aa075c37e529380ba13342155291899e11c2947c4cb251b06142ee484591622112945c6af0e694a262f99287899613fa942c0bd037d4a0e06583a905b94a0627187f724ff22c440e527d8e1a1c5433c527b80f2133423445f98bf21cd293cc5ed0e6949ce03c83c524e549de264927580ba0f0c2165273890a131c2345271899210aa937c51d0a3e1bec17d926d83ee07bc01a526b8d5e49a62d88734a4cf076412747258e4a18a4932c8a510c322d443052638d5e49862d48734a4bf11242c1525d8e061c9a92dc0e7027149663828726a4af495c1b3836f1519495e551836b199d303e6b5836d181d49561b7837117b92976551836d14b9494e28b85190069494615d86d0a49f07641538222a49b16dc286857ca48f136c923524b840a08b2924c4dd09c2385a923c4170879) (q (ReplayFast.packedGroup 6 0x6140669320a93f1e243b3549d829e01faa4dc291073a0deaa4cc6190d25525e148839d0ef61f9c1bd549588f2010c04154938b56059aa48c03f086e1074a47d3b300c5523615283a32709522e2cf85a90272007404945d18ba2522628d8594a90f061c0708136a90b1abc25654838b1e496aa40c7170e7551fe07282e9026d152e08794790a961652a3ec39d02de4db2a3dc179060e03faa3cc551021d51de0fc82eb05f951d6021847b0105508e34f9422827704dc09d80e70b294f5e31093d6a8e716bc39a5471879e0f3437e5307a60e08428f8c49d02ba024a85ed0bd23e151be1e48402a8db132421653e584fa4f92a35c87b107e15f2a34c5070af9519e0e19383260e083aa32c2e705f54e160679384a42312e49085463896e216aa30c059031a030aa2fc49f289d517638b85cb0e79516e01c843b08f6516603193690101515e3508698a8ab1a8493453e180924f82989c7892625514e309863ea8a31a7434b544f893a1cd29dfc059277d51363e2932b26cd512e2398080a8931b5c39a544784f61cd2a22c2992675510e06084faa88317cc0df543f83220e62a1ec5ad0e6950ee3538734a8730d4c0ba8120a86f04849c7d38f0f3150d616a82dd0d520a1aa19c6f905f950c61528191271550be3539268a85b0edc20d542b833a0204a14c7690f41509e1e4840687830f043f8542589a2156c21854238c261a62a10c7830ed5507e9a4819ca83b0f0c2a684d108554ff69fe80eea8371b1c33e541988f60202a0bc3030731505641d88510bc5504e01c8060a8230be437e540f82021e3c10a540da53e1d2a99ad4092669502e26484faa66b031499a54098da61cd2a03c27f0e69501602380eea80700cc20254018d5612929ffc1cb051a4d143ad934d04ba08f29fec7890efd4fee29d8104a7f3216c989539390b64e4a981d30303394dce080937302454fde44286c0a7eb1e143a553f3878610ca9f8c2e906c54fbe12c8094a7db0ecc1cc53eb869604829f4c75f00c94f9e1db841ca7cb127c04a53e38e2e1ce29f0c0950b6205829efc6a10e694f763559268a7b718ec20353d3907221729e2c83b0af94ee606e816b0ed61d9c3b6932b0f2a1e9407f812103360c0c9d0c34b07360e629cdc07f272f1dac9c7c78301dd1bbe3ac86eea71b18ec9bfc3c3080d1f06037825b038a1f029bec5a9037d0f261e483c70df94dee024827f094602529b8c25901214dae0bb885aa6af0184984931aa6971c5c2e58738a66f033427d533589fe4f4c27e43338aaa10aa195c32b0dea0cca3bbc05b0eed1f0614687c08f1b01ac3c652fb80aa4bea993c055264d4a7602e929c8ea712ec3a9474580ae1d1298fc16d263d08ee037823aa4ab12dc9bd4a5d85224df245bc071271922d614d93a09167015c9a548b1897a4cd2454c0d726e12286035936a913f05b49e2489d80ba4ee244dc16d271d22660b6937e912b12d49cb489180d64e6a444c295266d0196028806480c30144030406380a2018a033c05100cd04860368120841f0154107408380d6020a11ec06f0479048e0368122824f01b4093441d80ae107203fc06b00fd114603884508837015c20d442180ae108220fc057083d04960368124842b015410a421180aa0842109c0550425041602981048203014c080410380a6040a07fc05301fd113e038844e88a701c4229408180d60202443c4df08f90906037824088ab01c422a423f80de08fa43fd25514b921ee454889890df22a44374837915220da431c8a910c5205e45a88168f9722d43e5474991421d223d6c8a10f591e0e450878290b722c49ab474391621d0a404c8b110fd1fbe45888088fdb1fbc3f647df8fde1f7a3dfc7ef0f7d216642d88589087216c421483990b620e2418c85b1061206e42d881a900f216c40343c191220f0243ac89110f521c644888709033224440c480591222012432c89110c91d4645b875090d722dc43a484f916e21aa3f4c7e9111121363f4884e904f1fa4413460f909a183a442c84d110d1ebe42687ae9097221442547a5910a1e923a3c8b30e8d1fce45987f28f5722cc3d546ef913e1bba42ec89d0ddd1fc644d86ee8ea32254377460f90ba183a1e0c7f10781005e3a880168e9b1d3400b474b8e96005a3a4c749002d1d1e3a380168e871d0c00b536d80a24db29ecc35302ea0a5c1bd531b81ba014c98d53b189924ec29a8c05b26a14af603b92bca57f01dc95f527180ba49c2944c0cd251111a603c8468813301cc04c409580e6025210dc05b043511ae03c846a88df01e4237422380b6088a10fc05b043d087602d821c8443016c110425780ee095a127c077049d094603b825084a701dc129526780ee499a12ac07704a910b602e842c821f0164087409380e6024a048c0730121025e0398096a4b701d492d413980ea04e209bc075026d04f603a813c885f0174217443180ba10c2215c05d08554a4e1e59292a49f016c92747c18f8208f29b6d36d00c14f5e30f8034a7ab00ec9b79344a7a7127c2fc53d18d561cd29e7c291073a0afa9aec17526ce4d740cd536782ea01541839366a51f17cc94747738c761012052c0a5096e17843b988b10f3e20740d082bb09cd4f362fd84fe8867017421953cb8d460a123f3c84d0fcd42f68c8830721794f260bc930a90271fa440953c78ece1e564588794a78b) (ReplayFast.packedGroup 6 0x1bc146877aaadf074410e556d89760eec21093ad08a955ae02a81c30e8555a625f83bb0c9e1082ab3c64f083d559606e9328aac711ac23895618b46539aaafc071097a216aaaec29b02fa4ceaaadc0c704e20252aacc18906b604daaabc68504a1555606581830185554e0659551830a030aaa7c6d9099213f2aa6c2a104de552e0e9824eaa93060ca9355478c061c92aa2c62d2a87499439149e78a36279aaa0c6030c55274e0269426934f55044d383e913a555061f583e5137554fe23b84751f4954f6366953b8eaa22aaa9cc6010c0e32aaa9bd48f083554d634d86a108d11e06077878100c554ce06680c51f55416e147829320b554c601c8477010154be2bc844ea6b3097c9ac552d8fd21f22a95c1cb26b301fc9ac9362aa5305cc06e8120aa4f0a941cc5525854a0b52a91d36900fd512e01c94410be613ec0a0944aaa4312cc994551f8d0e1b02a8ec0770552030aa8dc6c70d8554662d28164aa2f03941ac85d325dd545606a80dd1f29544e07292eeaa231d1c3ae550f85d20e62994c05326514e669cc9362aa1b097ca85c1cb26c554260268034aa0f0a340e2825b0479541636482c4aa071554a80c18701c2043aa7fc54d29fb134421854e1899a5382a7dd0270a9a408a996c16d265a040aa7cc18906b60aa41cc54f786b64afa49ec93d0bc553d613e82df818e025216bc2df015a0b5aa79c38105de0d7aa78c5b1011e059aa77ca7f06de3302a76c6010c5153ae282852ca9d3169c39a54e78a36165aa72c373075d538e34e8734a9c30f2c216440b90c621e2200c4010042102aa6fc7550da153760648094a9b7012c24894d9878a100aa6bc6f90c89534e41588610c4e1ba429554cf8a2a14d2a62c1f305fd530e1a18300a7bf168c04793a982620592511c6f70c8218fc02683c708050cbe38f810b065d28761748a1784960d8a508c6130d2528262d1845f0b2928062d289e693e7214c2f149e78262165a4ecc5010e45270630b8034933322b43914969914a1c8a49ec85310aa20ac453852d0dca1c8a47cc6170c2a00d23efc52b07ae059c257819309aa17a23eec5150b2906ce2cf8734826723e439a81b3108221d441f88a702662844a618a1729b25312099c1b3108221d441f88a702662824038806f0d3e1ab450b893d0d1a0db437189990fbe1f7247cc1b3108220640998a0900e201ac39985ab0b52169c47c89d913ce12041eb83eb142204cc504836f06e2266449e87dd03e61bc432245858b524f7a1aac2c9275106ce0998a090b0a28741aa41a78366069c061435586aa04cc5048585299e1cd4a6986a9140224f42cb836906e225a409888f88b97229c92c458580da01c42da85c90b9628044f9850d0b090d560998a09299e534c50094d713b227044f38133141217241aa873900e201ac37f870d14461c8c452881709020fac508869f0e690d561aa8a16a9b31bfc3efc70d0e46288a1aac06d00e201bc39c873f0dfe1c341b98a2329b21f7c39188a510ee1a34a6186eb14221cd41aa86ad12d224f41c3836d133153664578722a9af04cc50485c929ae165439c86ff0e1a536451154d7826628242e48a1d8de61ce24e0c1331412172450e85150b2a535c37f870d14461c8c452881713822764a6cc45f142e253ca6193d114212706038806b08fe13744e054d782662824a6ac5c90e71534e0998a0900da01c4a5a858313ce14342af89f2a99f01b4038859f0b4e533aa68c3430765533e50094b513cd53361258694a97f07cca5cc2e905fd04cea5c873500da01c4035813311f216bc2d285b113ce28044ec94b51082206423f84db138104ce099836f133104ce09994bf255625a2a65c81910815326174835ea97f52e4036807100d60da41b5893d11f216bc2d285b113ce28044ec94b510822064a5f847f143a1354a60c2cf0dbd52e609994c1143a1aa4a5c54c783a60942a60c1332982531aa5fc07100d652faa63d4c714221ab4a5c54c7a986285ca62c6a32971530e038806f296d5306099807100d621f440d94c10d5e52e649e836906da25a44cc92ab870e1cea4a7c723114e21e2099c1330e1a288c37f807100d6253c4b48723114a205c43b94b906d2530c50e494f82661ccc38b89f30e1a288c37f86f500da01c4035894f13324aac85e8a01026223e439188a5102e21dca5c8a1d06e2530e49e86af29832764a5fc4df08fd253e38b89f30e1a288c38c894f0dea1bcc0389259114a20f49268a0106de23e409885970fb71cdc1b041338e2e27cc3868a230e32253c038813313324964452883d249a280439a85a506de23e2099c71713e61c3451187190dfe1bd403687db0266280485ed365297a20fa099c94f00e252fc4b492ab06be1cd42c58133026a493c0878343217952fe39a85a506d623e23edc70d14461c644a786ff00da01bc1b9838712d20b8c1aa87db297b229c39147dd80da01c403787390e7616d42e485cb06e60e241c38a0113e6253c4b4850d05c60d543ee8584a977132c27b80c2a97301c403786a50d3a284450b94b78c061a32a5ac5070b0552ce38b8740a96301543ff933925fa52be99d800d042152b603884bf10b552ae03980c5018552a62d1859aa94f0f0c21554a590e21fc2a14c19b285201faa51c04b012551060669440a94310749d98064a90713440bf85572906163c0d985dca643))) (q (ReplayFast.packedGroup 6 0xa3c97d53c78e8a08428ebc177029215e4a0c93c723ad56a62d28166ab37070cac8c29d04214fa69f48820a9b31fd440653c38cc255ba9b9d127045244629acc2a703b209cc95e869d05b14c1e2489201878a11a28fac0cb074e17c40df51d781ae052409151c18e321cea8dbc293267545ae2c792eea2cb4bb410d50e588a21afc44288108f3b0d4c12f879d0242000c00890e48f3b1e743cd87c70eda08ec002807ea1e301bc0368f4306b63bda872c28d26b1428e029817b0ef5401e28e83d30df9343e2c8927a944b0a5410a4a1f82f20412509c17301ba050c9b941bd837a13cc2fe49ef8ace1c0c3828c990dfe27bc6bc8a1307260d9c6874a19834e25ba509c6ff0e7527ee43a884093df32644efc3890e75277602d821d0056030a4e8c8a510c2189a4e6c6030c0e38624dcc7150e7126ce1f489718c06189a4b7c5ab0bf925ae19c92e092cf1c641c4873c92c7146c2ca94e10ab9256e1f3862692b3060ca8e495187d2534a40dc81b10cd2516320863f009a53624a1c2ed05fd24ce35986070d1124c600e93c2925b48047b284372415058e034874d02c52486793918d086e463a0b1c34300d2058c490870d02c52486ad0867d0e61058e03495a102c61d3433d491d840a23ae359919882c702cc015821b00d256841a1816312b2247446d8a1e82c701a41a1807900ee23ac4908163122e2464492c6b3243124864a88069068601e403b89212386483c39188a510c2249450c86872431249603c807300ee508c351869914260a1c2ff81e30c5124860348343016600ac10d88db12424862491c8631119248603c80770d66058c4aa48eb816600ac10d8343144a256c49088db840a465a0b1c6a30d2d05361a1807300ea058c0a688da82c701cc03a81ad02bd01a60b18069068625bc49280b3014e01cc03b890305b20ae47f78265236d22fe983806480d30d0c0b1892500d201cc03b91c304ca4022034c34302c624944a280f70166006c015821b120623ac100820512d619c44b381f903ce428c03a90e500f2459436388bf00d205ccacd916a91d7249403c8073003601dc015917d1fba464412f82632302453436a86d903f218ec2549193231a11d44b1471183760eba0b1c1630ae2248c38841639246058c388c3691285158638a873a82c70d0c05a80a700e600b400d89712b8a23ac0b185610e22167439895bf09f6100c49689df137227ec4e8850707ca14ac7ff8829107615f423b91fa925b0d0c2b089712b8a23ac0b1802d00361c4439895bf080602d405384fb06d224cc49695b3126124d60f3862c8ac325c4ad44163816a02c4039807700ea56442d7856102c624d42ee900721e247041a9825f23ea0e9c8eb48ebab8a25c41a189b32b2215844e688ea936725c44d9856911d526ceae28971068626cc2b489cd816a02c403a89ef0bba56ea4d9c34300e600b400d859d0e1a24d44ee8731136656dc4e6807d07ca100c7ff55b78b4656daae2c70d2b8716d439c55c180e601d40b255a986d224d24b8d5a90a6e02d4058870d12e2177439c55bf8b6256da4b8c07300ea16944b855bd87764c52addc11b21e156e6015821aab6f02d4053807900e600b400d95b7080e129c25686d309fd56de05a80a700f201cc355867721d556a61b495a8ab6b1bec17e55b389b60f948fd55b183760ecaac4c69d2b1156be1f58626ab5b0facad5c85d2b4f20c429555a58d4a1cd2ad1c449249940e62d884aaa05b0fac295492386d2248a801c8a50e5124e630c869a847308e48e149238686248cad38933127256a249dd039205a05147d049398e0a565449d90030a0e56942d28938a00701e403980750e462294456882b10b2568c29581930bd205942d8893108f611d480155a780e601d4ad5836b2b4d56ae2d795a986d6235aad3c16511ad569603c80750a06141c2cd8938ab4701cc03a815e8e9b01cc03b86ad0e9956860398077059e5392acfc7330509567603980750b5e0592acac07300ea5652acbc59f2b2d566e25f95998d8622143bd49518e0a1c044a8559780f201d42e48598ab2b16ac0da8162ab2711242be559180f201d42d088fcab1f141c2964971835a058a4aec6030472112434648fd8a2a166a07bc0b112ba25c407b8029021e15a41b588fcab1b16d42bf558b8d461cd2a72c6a905092366432862681ef02c4014810f01ee0dcc38b85510e791d360f9828681ef25c44ae80f70e9a539446c459d80f201d42ce54e58e0a0b8ca72558980f201dc34b55878c0618a23f5c7eb2b0b229c394474d86d62572307c60f0e99560e38294e4ab030eeca8854e5861a1c8ca2ec759115d44a60e58742a1d713fc2554ffd80e601d42d581af02c525764ae88db12e301cc03a811102bd25764a280290162043c07b811312ba15a44b8870502221c8c45187d51ffa53941864ffd85c20bf24b2c0b3014e0b620a6c14d1f42052c7dd414d82aa0534816495d92ba251401480b1021e02cc1cc8ffd12c9167628d85d30b393ff60a080b10052043c0598399014e51740df496580e643ac7fe837512c93ff67fe814522512596875807328ba25940cc8fc7029240e2875c07521ba43ac0cc837528ba2592abfc2a703b20872abed30901fd55ee151956eaaf3012c04a4b6596e22d941f38b52aaef1b8c3748540aaeb077c0f086fcaae71bf40f08362aae3) (q (ReplayFast.packedGroup 6 0x10642e9874b1dde19360b99564813b580c07d857309ae10e438b8537004e006420386710c5e100c858805b00b2045439c85470ba61bf4170874b0ca2027475d8eb51d6e19340b6956511970a74766465180b6016477e8ed11dd619340b99565041b0a74789409d85c2009c00c84070c7619c421a843909ae016c02c809d1daa3b4c32680450386194476780d7041a0a74774474b816e008c93481388ca302dc02c802302d605bc7678edb06b24bba106c04f0eea1df43a388010822194204ec05b009e03540b681010f264cac40086510822083478a809d267601ac0388ea129b63cba04ec04502da0354080878b26024a7c05b805b009e008c04e874b038a3c8c46588c714263bb41ae92ee9197011407948c78a0e14ac414883b0afe050c077420d81aa040494f82e10c9a0834994465193ca288421087290776228c41d946913fd083614d804f0822083410182090e9623fc02283111e311936038806d119e231c46594b50c9a194428392c6ac1b168439a5605809e0c1c14d88bd2659580e85888c2abb30c1c9925421a58a3ae474c81451d6d4b169628e9f02923baa962c14f02863a72858c02700321a9c31b840493570204a1080f092371a9c34e846a922701ac03888c51d4a12447ae4713a652158c4644419853a3d9207dc913258a581439780fb083215bc38948c38a661cd2389c0b90152017402d802700321c4c7ad918f23f2101c33b891b05ba5742389c0b90152016c0138019087210d47938f59080e19dc48d863b05ba576220cc72f00ba009c00c856f0ad227c438986750cee1062389c911131e02e4054805d14160b7415e8f470872474a20cca07080e105c172d1f91eb503ee38989472c0a15a44d8870b0ade26ac28289b70e5e580c461805d00b6016402780270032241c85886750cee26fc4dd8407040a18048c78f272152463420c80fb10ba00fc172960baa22018a858d2c52c0a1c4c4a389070ad226c4385856f135614144db872f12ea580c3958913017202a402e805b00b20b744e382bd230242c44ab830510ba19f42ff866eac13005400294a0ac0f01647735605868e574a507ca072be2283a514c6a70d4228a2b01c05910b217940c98116a58b0d142b792c52ba5580601f806307e21fcc3ae55fd8c02189aaeac2cf07654b8e470836b12bd4b16aea8913004e0064afe8ec1080e19cc33b856925c6138496289eaa5c701744f88a07082e41b2962ca1b13ea141497192c529d557f6aea8059136e26ac2b481171362064c41655d5abfa00ec02c8117035a064c489872b00ba013c01380192c025754339840723f2230c4db89ab00c6238448389bb0eba03ac2f2871310a6251ca6981ff07c61d1aaeac72b2bfa5804489805d004e0064ae48957080e47e4aea560180b215a401d891300ba016c02790a9231e12d421c88c31356018c4d895c90ebe141429f894701fa4b6c96e933b05c21be44af837906161f5c3379199112e192c4df55ff82da216aafec913017602dc02c8027003257f44d58569022e06b4470871325b60c0437d947f2bfe255c2038f611eb23bbc2ee89a7029252a42d18ea5092a1cd2affc0bb016e02a402d80191e663bb42ee81491d42024c04885a3280d57f6489805b004e0064afe8f271eb2101cae48956abfb244c02e84351eb53b0602e8ec12bf710e421d90729d83017476184351d8147e621c843b23f1255e4ab891b122157e601380190c6e101aafbc05d247e10e47c755f3868a574e3868730ab971ab439a491b8cee241c270891aa9234e0c3ad820d10b51c4e389833b2b95255e33986772ba657cc2708957040a286a8c2c3b72921453e02e805b1e5a453c1159184a2a3016c79891510456461aae9c6732ba557d69c082c0abe7252c1028a06abe3252c5038205122157be05d80a909f64b4caf6c0bb015213fc35384faabd708947a955e98b4a04c40b055e780ba016c33655e5892e1cd2af1c5af0b62100a9b9d3731e21578613782d4abbf169439a55dd80b63e2c8d9822722f5576e369943cabb33c5c1128f46abaf016c7939181045645328aac229044e4552aeac9072ba7251c10289beab9f1ab40f994d705f5572e02d805905ce0cc2489c70d0ade15a41a389130e71283e02e805b082e46aa4f9c05d00b618443354913817602dc2ee870d0152017401380190e62573c48984ff240a27cc50784072b96243c20b8906941f3d7c02e920523f610dc48349f39ebe01749028059217e02e4054804f004e0064114822723aa459c16c826f04f2096413d91bf200a1cd414a80390b46161c2c48403241a43bc8fd84bb08f205cc3c64913817602dc2ee95cf0e1a1cc4054805d004e006401286750cee101c4898a0f03f21aa439a85a30b0e13ec90692051ebe47ec25d83bb13e65242507c0270032101caea89f3137e279450783e91eb2089c8b049f3804e006420395d313e5575602e8f5b044e458aae9c64f00ba24b2489c0270032101c02e890f120e243448a8913082e0fa48fc55d180ba3d6c11491d293e7016c02c89b1135626dc4df89bb0e0e14141028601128e0cc4170889713e5573e3868731017602a402d919309fe13ec36992d2ab9b1c1c9e992e2ab9719cc48a55c980b601641c4832aab8f02ec01384870b1611a2adfc7610ffa10e420d95bb800e018aa4dc16f293556de14794b0ab67) (ReplayFast.packedGroup 6 0x22b4848885909860a7498f85e6a0fb016c82a80fb0c7641241139075923e4ad4394490d886e417483b805b20aa03ec7729049044e243282ec0bb015213ec27f86d900b6405c828907d20c208a482e907120e9417602d90510c9e0a742618059204202ec05484fb08e613fc36395ed017202dc0278023004a01c41dd90e50d0a1a1c82e825104b24bd439a95ef02e616c409c902ea0e3121ca04505f9f2e05b47c95017892e50227ecd1ff086e48227dfd2051f0310dc8fd4a1b807a286a772c02700324f6a49ed1552bad243648f893d1219276eadb800f0841153e02e805b231e574436c92088623017404e831120da0c4402e809d1eb647e421d920700b242ec02d918f09ae136c27080fb016e00ec06a854f0eb61d743b187890ed24c043e9947b23de276c8008ee5022e47d40ab814121da03c40b9852702023be629b85729dcb016402e90bb00b6463c054804f0032474cae8828f0582096404a80910922480c038885b02e6045c0ab90ec93b701747ad803b016e009404088910282053c0a48259225a43b4a7b91f5237a097c8e9454f80ba3d6c904805b231e009c00c938322c618ec20384050a9e230a188c09d00ba01641888ee521a10c4618880fb09c2136c04e88c50ae6045421d84d709aa02ec05b805d1df23b048419085207a14cc2ee857513b63efc009800301ba40c42c8907f089e2034409875f0ee23e040408fa69f7f017481e816d00b6414c02780270032009478c8fa71f7e4e0c7c0904700be18ec0fc877329e223527dfc57502da016c02e9053009e1d6c3ca812320621644843907f053a52b27c0c05b00ba414c00c802500c24e0c114904720c63c8e31d827903f13c66035803901021dac3b3875f2656216c030820101fd276e02e81411e323e9c0a290310b22276c1fc854f09553c6605480191e2b28a40494ef9862203ec26d809d118a15cc2938115087602dc054805d0046006401d80d51dca4514913816d0a6214cc4d590171df205040a1809321fa12442ca81389df3016c02e91a9007602e407887830f0a1e8c3b0819b27064d141cd917726aa47a24d5c14f13553b96462831101f6138426d8573087602ec05b85dd0a2a168429a89db07f2153c39a4a2989461cd24edc0270032276c2024a15942a43840a48fca942b053c0a18fbe93b71cd435586a513b5153e3538a291462285430189d10e510c4629b88c50876027426b84db00ba016c02c8027003200942b18311080e3b04861919b022a035489c889b0f164a7c3b4876127064d148b791dd1dca07e2188c3110a6e10ec02e805b00b2489c76090c32452466c08a854f0a8e035489c889b253e1d849c1916f0c625042772c25904f2224480743118a6e017402d8059062257dc8d590d3210a153c2a3811501aa451c44d929f0ec24e0c8bc863528210c4629b805d00b601643178115062242b48d4911320a6153c2a3803b01aa1bf444d878b2602016402e805b215a035405b802305d203bc0a08143026e43a276dc5a30e950c4631d862f0c4a017402c831129f6429401d8a1b8386089c9c1875d0f5607aa4ebc8bb10b50c4608a86250a6e01740278a1b1db60964772938322ee4424823854f0a8e03549a286fd113645643c5876911220c447ec916d29b6275c0389172862302e405b83110746543a772c05d009e1d6c3ae87890f560404081800b0006004406a885b208e08040f44edb817202a402e8edb0eb64e0c8849047268a456416a833d074658148b64edb80ba013c01287890202040c00580d501ba0c1c42d903120e20a54a7b905e9437045405b805d02f205cc0b6913521c245142a785472a2e1bf2501c6710e3627ca4f5c45f0d25275e183829b2659231627084db013a01747be88c500b63cb402c8edf09ae03ec05d80b7009e009c08a8ec31e1203540b689eb0a6e15cc2ee85750a2a168429a89d7264a4cec3ba877d060a202c3f48f810d821b0c3428607041657342878749089e01047bc8ea9092211aa4ebc05b00ba275c79649eb80ba016476f816d01aa016c796932913af0a747c048c580ba01c403688c511a23de477986a70b221d2a284c6af011e12ba04ec4d709c203ec21c8435013a28c439488a5115a20ac42c89d7143627ac959852b0bca142c284850714063b6c4fa80590ba63b9276dc16d02021e4c40084210c921a0250dc4db09c202744ed85ad13ae03ec21a84390ac6286c05d80b71ee614d428a85dc94370fe434149d781f6138404e8a310e52229441584391ec6275c02d805d0ac627d420b8a1b0cdb1c5433649d7886a135c26d84e101f615cc4f585370a563b6c2838a02813b136c04e89d69ddb1cd4774c02700321a9c35284049db710e476596072bee3b6c08a8f109db705b42ba80d51426040477c878b0b22202c47f8f8493af016c21c8f3509aa27fc7c886db0c9e1a9c4eb49ff8e2a579a467c5310ae5027621a843909ae138407d80bb016e008c04e8f591ee6233c4f285dd0a2627fc77881391d6f16bc29a49ff80b23b7402d8f2b009e01b40b98f77053a193cacc49e58a2a168429a491b8176009c48d48cf886a016421c8edd0ae6045429b8f071d8205b406a81010f22221446748ff8776113a467c05b1e563ddc14e86518c9e1b0a04ec43909ae136c07d805b00b2009c00c90b12c06100c2b98537013a3c9c7b08ed91226)))) (q (q (ReplayFast.packedGroup 6 0x408c4658ebb0a76177c26087ad13da1cbc2f380a52046232c75d853b02f616a4260805b21da105475e849b09224154833908900e23b1275ec05b009e3eac7cd8f9f090a3ea40389468882b130423985a91d7605ec39790ed082a1214278806b0a7605ec26086830d0218ec3248ebd00b6013ca3490430456159c4874ebd80b6013c8269065208a22c49d99382882b10548334ebb8b520164aeb90249197408c05283d70bce0164465853b1d6a409482e90289197408c2f380a5098227b41eb805911963aec82e902502f63af47d58ecd894228a2762c04f28d13af61eb905d0e5e11cc20a906721ca1cd402d905500b2409423980b7009e008c2d885a3022a04e481f92272065105601c805b20aa013c00c802504520a3c20a878d2092096431d81f89d7756dc84748cb898201647638eb5119612140bd8ec51d9602ec05484ff00b63aec02786d91d9a3af4ab49339236d408e2f380a5098227b402c84391d6a14ec3d685e123511eb646587ac8e9f1d3c27348cb80d601c474c84911d891eb646580591d6a05ec02785c10ef902964f685e700ba424484080a50bc207ae08a903c814b017476190852bce1cbc02c902302f612dc02d9053009e009c00c80a5260e4cec3be87ad104e07ac202847309ce1b1c34141eb8c4a18ec823803d044e070c0f540a580ba3b0c84295e7096e0164811805b20a6009c00c8115207a029420290270c7623348238227263d029602e805920463b0caf3817b00b6414c2da804f08e6168c0528fa7092241fc2ca955f0a2a1d6c7729383208d029602e805920463b0caf3817b096e013c03580390efa1de43c688270f4a029427381a120c61b1c1cd89caabcf016c02e9053053a421a983c0bb00ba01ac0388fa7260e41fa848d0910bea575a848c0bb01524242adbc4972bad27b6adb89ed2baf4f4439a55b780ba3afc836843920dd170642685c093db017475f906d0e66009c00c85330806168c3a5848d092e179c2da805d00b210e485f920d21de485429d85791dca0bec4f695658df61bd42ae550f8eae14aa913c0dd244d53ee260804f02f614ec464946984520a3c42d93290eb6000c030546780ba3dfaa08c1cb25f54f6e14a933ea7a302ec05484991dd213f295ac22728cd4876134889126d201828fec2ad0452453a8f1c5a9080545e600c8ec929b9105614781c304d21e3404184150ed627863da8210939702e405482dc934f269c4e583e713c1424e39a908d817602a4369848909f9422e0138019080e1aac2015083a27210e489d5079a43a52348f1505789fa1aac3415041804e006420393d1080540d68fd85ef23f93b2635487349437017402d9178921b0c1c91045e78bce017402d802700323b248298ec3121a4204760908514364104202863b206941062f38ec900ba3b0c4869081210a41b43978a1b141a233421d8ec100b6414c02790570ac60fe44f890411409415e02e8ec3210a3b0402d90531dca40d681a904694373b2402e8ec3121a42048428ec100b6414c01380190ada3b942038a1b208d41063818723114a228c43088332aee1504315850f0a2200f40e195112705409e9ed8ec0921b017476490830bde179c764890d00ba3b0c02d9053017602a427f86d92096418a764c0bb01523b2421c8437204e423c83d90930bde4242813cec9086e179c813905d2081412e1148910a08310dc21c9077004e0064012904120923b9431d81f90a664a2c202504180b6415481ac2271221409e76484370872016c0138019204e17bc82a90770ada3b9420390491437189450d502780b60164027908d20ae409c83c85fb0bea41049ed84730932121495a908b206a12ec1dd874b0aea16542278531101a3b943af938320954f6e0138019258f15b420152b581ba05b423984850936422c7d684bb244f051478c4ec99d92489c2b280faa44f3b2c2f38ec90ace2834466853700b63aec02c8eb51d7e013c9138ec7096a045475c816d077a3b32913c53722ee46a2465c05b11963aea0e6c1cf039a1d421dec64f053a4cec99c842100260efc1de934706120c148fac72323d31d4445151a9822a3ae2764cec9235217ac2f7856d1d8e3b0476595f90e6946a602c8eb500b63b242f380bb016e017407d89f10bba28342b984170a7e14542d08a070a6a1c54765872322f32294430905b8cde18be1eb85ff0c5e189c50245e7817602dc054805d00b6016402785df0622179c07d8ec71d863afc75a8ec909fe13ec23981151d7205b48bc85730bba16b42ba85150a6a1214762807109760eec765844f0db2204c75e905b0ef945e676385df0a6e3b2c8bbc0591d6a05b405d80a909fe016c75d805d1d86013c36c8ebd1d9a416c261864f22e610840078013265145ce3fe9339253e4cec0058100a2df57b439a516d910a1b0a8a2c6110c8143f6af58f34900f201c45650eda1ca1cd2874c6830d02184432250e5817202a436a86830d5a0b62858c0bb015242c2870c06d267942c6a0484fea0fb0a6c9d145e7862202ec05485e720fa10dc847907b212313ecaf695e4a0fb179c486c05d2109179e18880fb017602a402e85e72102243427f491f89163e9a486c05b00ba414c84086d920c608a483a45e78622009c00c8025086e417483b890d0a6641f420285e720924a2c0fc45e780b6415402c902501f6089c45d891f0e52) (q (ReplayFast.packedGroup 6 0x1d7c03093451d52434c36c90b49d534cac06a889f03fe1d22507c0b9016e017402c900f218643d429c80d527721dac90d932b28f52816239805d2812512401d901923d614e44f9d369268927b605d80a92bda513c27d48ed817602a427f84fb002e0174052805b11da3f8424e9409235523b602c805d00b642b406a80bb015213ec23995ed0076053c29c89ab0ed61db4293932b0f4a226c0ce85370ae603ec2db87352bde16c447648d3829e4e5c29c4807853a0a548e5453da3fa01748a7822722b10f7629e83dd0e5b17d482143dd802e029401d87a10ed2135402e805b009e524c1ee88b90ada159c2b888e511d223ec28287030e4622ac4518805106610f42a283e507b6035429c8747039a3f8229ec5df033a0f7605b81410046017405283dd142a04e42cf814f20021cd480c85ef0e5e40821eec1410152006404985a92085005e02e80a51eb6005c08a8f0907ba177c02e80591dbe05b406a810126561e8c05b80a9003206740a0814f02863aa477980930122522c94543dd80ba016476f80a51eb6005c08a8f0902da0354080932b0f461e443e9878b07ba3dec2f3819d0282053c29e8ea88bcf1784188453d80ba016476f816d01aa04043c887d3253e016c79680a9009e006404882590bce3cfc29e827109c213647a688cd051e1de22f3c05d00b23b7c0b680d502024cac3d1878b2682016c79680b7004601bc14a81cb26524d8c26b834b033a04dc0a18ef287bb017478480bb015213ec27f86c707ba179c02080471d52126c7b645e788e61da402e80591dbe035402d8f2d009e14e4754849b1eda122c29e8f791e7e0ee41a0453d81520064048825900b60174796843f04e23c6c7a68225051e0b0229cc14f010110fe054801904ea02421eec47326021da402e80591dbe03540a081eb1d52126ca028f6c868301bc0e5874683d7010404041cf804e00642d391e2802f01740f58f7b002e3d6c05280bb016e02a40138023003215b42b88115039e17ac2cf85a90b563df409c840308d2024c7798f6d1ef23aa402391d6839f029402e80171e1207ac05480190bfa1cd42da908b1eda073c0a0814f1d52024c3578090839f0294023805d00b23b7c0b680170bbe035402d8f2d009e06743d18783265603c444f850507b60c141848541106a20e444b88ad039e1ca446987488407053ca1541eba8ce017400b85fb1e1207ac052805d0bde3df405480bb09fa16a402c8edf02da016c79690430e6a3aa4020904483d727b400bc53700ba3d6c05d80a9002e13ec27f94670e5e576c2b9401780ba3d6c08a8f09004e00647bd843f0bc2005c397872d0ade0d04828840713e6283a00bc05d1ef602947ad80591dbe0454784843f0bc212dc29c853d02da14dc06a805b1e5a15cc50681eb07ae011c82887231146073400b8a0b09ba273c2d685350de61bdc02e805b0cde1a0200bc8cd009e1b1c00b8a050ce2281caf889110606080c992401787ce0f742738827002d10fe02e8537017602dc7be80fb062217742b98a0d0a2a1684381853507ae07ae3918807087d029602e85e703d640a40528ebf1d863b2c02c81151d6a3ae429d91769d7f07ac75f40a5814a07ac760505580ba414e7838f0d086a3c22828c05d1efe3dd421a8f8aa09b10d479850479d5a10d4753503f9e9610d47a8502983d602942f3903f208e3b042fd8f110e5e40a439a90498b6a4082823d03f03d6029402e8f5b1eb23c0c21a85fb1ebd410e8218734a08b02ec05c80a900ba013c01284fd08e61abc350848904a23de479f84bd052a1e3412f82d91e99410e05d80a9093e45e427e503f8bce16d40c980a503d640a439a8ecb0ae24082819c04f0efa3ce61478f388b8313040b885df0b81269e05d80a909fa1a944d350298bea3b02811c0591dba3b1e21a8ee29d833b0476350218e6640842fe4f39852a3ce220ac0591dba10d47718ee70bea1cbc4ed41eb80ba016c20a81eb20a5276e810873483d7408c81481eb123f17d439a41eb882a247c4ed805d03d5276e20a805d20d9247e81489db007e10542f38171017602a427f84fb00ba013c84295e70db2421c83184c5045201843ad955f10b641fc035891ea053276c21d841500ba4202813c30711314096a0f8060a047276c21d84152046017484090850e5e4082811c9db007e10ec20a80a50bce02ec05c80a900ba016402780251f7e3f6485d86d3211a05ec27e920308e61abc350849f097a094480091bd052a1e3412f82d923a5408605d80a90da6415a762c26901053aee2fd95ec93b71054052805d20e5232645587288d9f0a3c99e4415882a10e421b85e70982029405d80a900ba016c0278ebb02f614ec7628fbf1fb2463436784ff0db224b48e8864f0452276ca3446cf80b6463429d817b0982013c27885670ae227d446494fb13ee0ef4394953b0d9d3b162f380a5086e10e420a8ebb00b6414483d8ec50e5e16a42b390ed29f64182762d07720ba41ea75ec5bd109a1e4a75dc059204110562f380a5086e10e420a8059204214ec26080bb0152016c02c804f20ee4084828905d09fa05ec2fa86d922f241847d2806b28d127b62fa9408882b10dc83d80a5817602a40138019014a105420189ed1d9610e4847856d09f527b600c8027082a232e20286370f5b230c2014415a046232c2d484152bae423a20ac5e7014a) (ReplayFast.packedGroup 6 0x13c19591ef05360c1c45e93248fd70f0402e8017014a00ec0ca805921761dbc902805b231e16d407d8311141a24343f58373060e0cac4a547eb80ba474c0c991ef074e263c3f583a0921b005c052805d078200ec0ca876f240a16d4188805b2096463a3b7c05900ba42ec05d80b70152013c2fd876f09f613fc80084850d8e153c36c920b00d6480c03091d3052612fc3ad875d0ec6216c3b487d302f60b14903839b2895235605480270032024c201814111a9242e772852701e51dbe05d80a9003247c499a450f84d201fa225c72f004e0064772863b0a661014a1d8682878304540ca437ba45210ec91d427d817202a401380191dd20b6c35786ad0809068e05b80a90b624df20cac017014a017402d8195225a444c0d1912306f6112c13e83c104f24424113850e8a7b1cb427d450f81520064049805d01761cd448585ab09f6244426d91428783112c13e805d0e6a127425083c08897017405c80a90032024404a85b1228e0f6e39a86d505b10dee02e803b1f960dec1ed876b00fe096405c80a90a1d0f6e1bd805d00b2427406a805b222600ec3af878326564e0c078947b2212149c89a91471dca52341e0d1390876450a1bdc05d1f96016484e80d500b6444c01d80b9016e02a40118141142a04dc1a583db226a05e414d830728f64e8c3c882270fce44241bd839b05aa096413783c122350f6e01180b7026e0d2c05c80a900ba0e8caac911b26ee0f0602d805d2226072c14a806b009e009c00c93630f8a1f1c3af87490ede4e0c448910908e60f648a387732271068e052805d00b2065484e80d500b6444c00b80b700464d14147875b269a1e24a3d9135034605041e08fcb142a556409b911b069654321e0c0a5002e065402e81a30282016c88993450ec61f4c147822901520064048825906de0afa0d1c05d00b2427406a805b27aa444a0cac0a5002e00ec02e805b00b20f6c0ca844b0782027c050816d02de42ec85690cf216a10ec2f393450452430c869875b0eba1d843b2872f26324c043d587a5104e068c29e852701e2004406c820f2b0615b4506453d80b2017402d90ad004e00647728403080e429423986250386139c15d81e88783005c052805d00b6016429e91a7219e479c9a28229051e22ec1e0453d802e029401d805d00b6016421d85e7033a1e8c3af878300c214f475c9345215a466c48691aa9d73017402c91dd23d642d4486cee501aa235629380f09173017402d95d1231d112e22588ec8c1b4dec39a444b8896179c00b843b0c1a0654052803b117203540b693028bcf177c2f348b980ba016401380192186434c39795e321d9112e306819507b6005c052805d00b6016490291a7219e0354761844b07360e8c486935e8897017445c90fb017202a416a82dd0d52016c02e91a7016e008c39a923d0b4a056c14e92ef202a0d2c035844a9173016402e90cf00da54a41a588d48c1b06541ed8017014a017402d80591172045c3068eb9234e433c87d8ec32a520d2c46a839b07464d7491048d580b20174867805b234e00ec05c80b7009e3b6c3ad83c10f120a6c46a889e9db7016402e90cf00b6469c05c80b701524e0c8ba82d504f2553412c9015238e01fc9ba93b924413b0e06a803b271d3ae600b843b13da15b42b3857111ca23a447d8eb58a0a1c0c4ccd50f0e45201e415852a8c1b22e400b80a5016e013c01181390c1a10ec75a880713da177c4cc8171096e4fe275ac05d00b6466c75a91aa900f02dc011813900ba0a6c75c9559100d3ae602e921b24463ad67608a0f8e5e43b2306c023016e04dc1a588b900ba016c8d3844b05360a549109559238d112e02c805d219e016c8d3803b017202a41e0938322ea112c287c34305a9112e12c827904de4054a9591c6878305b406a803b009e1d6c3ae87610f12216c98087a5113603c40ce85370a4e177c2dc80fb0ae506561ed8017014a02dc054805d00b6016401180190282053c0a18195234e433c80a90fb02da024409b825906960f049a1827122ea471c9c181c3052a4e621e0c023016e04dc1a5805900ba433c02d91a723ce3ad49a2822927461d6c910934d2ab2542c8e34195814a053c0a0801700ba02a402d8059009e006421d8a0f078242ec8568fb52186434c049809109421cbc248825921da433485a8eb500e212cc9a282290eb61d8c42d87d3032a0afa1e0c023028202dc05280170876283c09c814f00ba02a402d801907823f848cd809309463b0439a43c182da029406a80b70282008c00b843b141e04e40a7803b00ba013c75c9001201e40643978ec121da3fcc75a9345045222649d1875b0eba0c24182900b0f12556444d8feb00de4ffc1a0885b0a1e112c30683c09d83009c00c85a31d7f14cc2014eb98152006404980910d5e02dc01192d302713ad602e8023051e0a6c14a91db2ab246e2507c143028201740548019142a43d47668092940b0a5498f49998ada159c2b888e511d223ec28287031073150441c899893db179c47748ed80b2045a46ad41724410f6e1ed816d00b201740b890d102d6425c2f7805900ba02ec05484fb2bda13fc86983dd9db650221edc017014a00ec05d80b70152017401183dd09f613fc23988ed13da28142d685b10b46125c09c8a151172239450783db1d6a1dac29c90190db23fcc11488d49d6b00ec02e8059009e))) (q (ReplayFast.packedGroup 6 0x10dc02280a5016e008c918872f032a16c42d185ad027215cc87b85371426050c47d88e50e52141ca874195808a005c21b843924621cbc02d919f02da029401d80d50176013c01381950b4a16bc2348573245614dc03884bb0776226c994878b0f261d1c4008209084106560228017086e10e4918872f00b6467c0b680a50152013c00c8093202201ac0a788ef11f61ca445688590bc6130429d83bd2465027621c8437022a02ec05b8027004602742cf85a9039e16ac2f5813908d244ec91790f7245614ec2bc8a12813b15c42b685df086e10e408a809d0686065418490ed24610c2621c80b90152016c0138019080611cc87691b322960c240a0814f2036536c0489355248609c4aee917b00e212ec50291cc861305b401d80b9204a0674aee87a126aa1da429c901a832b00ec054805b004e006489291ed23c2461c0b684071dca18948ad82272706070c812875d0282053c3d58ff726e207a204ec56d087210dc04e82ad00b608a48d991511dca467a04ec56d087210dc04e90412461027601d80610eba4c043ad85670ada10e421b811501aa016c027809d121622ec487919f2276104c14795fe813b00ec030875b26321e2406a805b208210e421b919f227645c4147889b0386105c1084045802e029402c8019004a065476c80d507ba3d7c21a84b51ec63d6404e817b0a760c247a3832b008201147528f231e2d0cae4868713032a029402c8ed901aa0f747af8017096a10d47ac809d02f614ec1848f470c5e1e2c98088ed1ec6016c793804f0656422c7728f1703861d1c1dd876f1eb90cae02c8ed901aa016c79380b70152149c07881410ada06fc1d3856306563d5c1838948921b06541ee8f5f002e10d47ac8f63004e006446547138c5e1e2c9808195002e0f747af84351eb2029402c8ed901aa01ac00089131d4a11cc46a430980b23b6402d8f27004e006414793290e26244c2398402813b23b40ca801707ba3d7c21a8f591ec6016c793805d00b23d842f8809d0612252c19587371eca0cc432786f90cde281a184c0fb141a3d8402c8ed900b63c9c02e830706123d5c39188a50e6e21847b2864f20b6281a317c8ed032a005c1ee8f5f086a3d647b180a500b23b6406a805b1e4e0174a3d8f5704fa3d842f8809d01f6283439b8f650c9e281c33786f90c5e0cc4432894b11560c243914419898619421eec0bb015223b42fd84fb032a3d8c47685fb017602a427f84191d4a41c41ee4419893a02ec99a43dd802e06547ae84bb00e211cc052890d1eb2011c1db8f6300b23b6406a805b1e4e02ec054804f127a255c7818ebb0bf613fc20c83dd1dde05cc3ba490d832a02ec054892d092e243427f94091ec5255e02d8f270172013c012880b0ed20d042288f3b0d0a094412c8082927b010403580d502da14e43b5876726561d2442d820701fd24b605d80a909f624362fd88ec917b4f4405d80a9093613ec45cc1cf0e691ebe36a87348f0f02a40138019080a025446a862504b21e1c3d781e88347009c00c84a11d7d065600b8439014a017402d8019004a06540d18fbf232648549c1934522ce4754772863b0a66511c0fc41a3814a065400b8437017602e4054805d00b6068c7ec918d27064d148b091d10fd74de436c827b0a9f247c27f41a3814a00ec0ca8061004e00649e881a3078224f431d95e508090f069e880bb01521b64af284fc834702ec05480270032068c907848503fb4b1c27d41a3802e0654052805b232e4d148ec938322d2016486080d500760184027807109760eec0fe878b28f647dc0d19131113e05b475482012675068e05d80a90bf60e9c27d84ff034651220fec0592182016c8cb80b90152013c3a3834103fe07f48e1932504de05b40bc82d522620e9c8fb4195802e10e4052803b017602e4054805d00b6016402780250eb61d743f78769032a3f648cb90c1242a23b42fd80d509f611cc242849b241e402425d83bb08a2020c1a0868504b209448e14195832a0f042a780270032232c247c48f0edf123439a454f814a005c21c8059217e035402d91930eba4c043ad803b241a01c41dd956b1216459a1e0c19511da02ec05485fb09f6405c27f427d82f614ec08041958eb61e2400b8439086e029402c91fb217203540ca85fb206a44ac29d889a832b005c21b805b231a10e48fd87630fa61d6c4049319017602e4054805d004a13fc36386d9125a4744261864f052608a4160933f0d7e0964aab91ba802f029405d80a900ba016c00b81950782463c13e91f91fb248142fd84fb09fe1b1c2a786d92416474c14993450ec61f4c162839b0346502213ec05d07824824052805900ba0f0485d80d5002e016c8c7803b04fa1d6c3bf93831216458a13ec3c1002e029402c805d2176035401d81950ede48143f585f1240e05ec25b88bd0bee22e48e983a704fa1cd245cc05d00b6463c0278229051e275a3f5c01707820174052803b032a016485d876f240a016c8c7804f0fd6481c0bd84b7121a474c45c828f268a275c3ad490d8782005c052805900ba42ec06a803b032a1dbc90287eb240e05ec25b88bd00b6463c05b80a9074e09f40df8141121a040407f85370606230c0138019080e255c2b9490d802e0f0402e80a50076016485d80d500b6463c3c5929f26021d8407893830a4e3b948b148bd80b2017485d805b231e) (q (ReplayFast.packedGroup 6 0x402104c09d008a045400b80a504124154828816d0e5e43941e081c9139643a412c839b04f2411c020814f28510f0600b809d014a0114104905107ba130c1de864f0d8e1cbc08a905502da00641e08f710bce43b4208806f00d6233479e8ea70b52556a208c29d009e56621e0c017013a0294022820920a20f7426183bd0c9e1b1c397811520aa035421a83b721da10441e0853b04fa4a8421043c1802e10d404e8f890bd60f0483a891088230064037806b00e23d0c7568f830926556a1e0c0a5002e013c1e043dd9f1a10d47bb43c1853a193c26183b7008e3aa444186c2877b016c8268f2a8413045405d80a900ba016c0e382090dae19b47c883090bea57bc27d874b0b62127496288f70c9e3cd2184d449041302ec05484fd09fe07242fa928a839302e405482d8838f02ec0548208813b011408a8017014a02ec0548019086e02740e381c9117a44fc184912127ca1b642a7432b8bea13fa184c05b117a444406a80bb01524d143ad878904fa44f42f784fb09fe1274a0441c9838e027400b8437014a00ec022811501aa016c0e4911922223f0c19581fd220211cc1e0910d045648720e4c1c7013a005c21b8045022a02ec05481c9212244fc104c72f0db243942a741c9838e02740228017014a07240fe848508e6045406a80bb015208249a2875b0f1209f418483bd1fa21b1c2f784fe83fb02ec0548027003207f2184d3450eba1da401d83090105082601d80d5009e3f148938209065644121dec03b01aa4d14114828f0eb61d743b193010fa60b041848fd31f9a242c03883bb2ad63f02184c25901aa4d143ad878928f61d7498087690076013c01180250412020412f814102920c2448590e3226e53dc88e4309a20e440caac90d88393071c04e8017086e0294022811501aa02ec0549121268a0a3c3ad8789101209f489e85ef09fe45043638418838f027400b8437014a00ec06a80bb0152013c0b681c70bea13ec27f8473092e127424383bd0c5e0c247f891df029e12ec78c41c7813a005c21b80a5008a013c0e3862f039245ba184c16d01aa1b648099237029e130c78c41c982da00ec06a80b9004e00642ef85ef0ada0c240e4840308e613c410183dd04fa51ec80f900d291a3fe21eec0b901524cac94f87a30ec206849c1839b05ba3fec7728fd6839305b406a81c926561e8c0ce81a1029e0e6c80993851fe10c262ef816d017202a400c88bd03924cac94f87a30ec206740d0938302820e6c049809109e20b74a039156839309f4a3d90792469071e0b6809d002e10dc052803b01aa016c18485ef0ada159c2b881c7039209f445e91a08393177c054805b00324cac3d1819d0282024c04884f1093e126c8d1940721d1071e2f785df02da029406a801700b6071c7ef91a1029e4c4c13e41c78bde177c0b680a501aa005c02d804f004e00642018473090a0f742088ee504063f8c7f38fd509760eec29d827d13ee1e2c3c9872910161d1c40088a5089e07240e388b10aee1c0444b441181aa3fa48da8539293e09f2184c16d0076035405d80a900b613ec2398309077a12148588fe9235e14e44d584bb07761dac3b3878326561fbc13e88c7089d0f7603580711fc50ef605d80a909f611cc27f805b009e468c7ef86d900d614e48d291830ece130c149885a861302ec05484ff09f6016c24d94092345065638980f0813b005c21c8437014a00ec02281150152016c04e819506120ef41ee91b3233e1cbc208806121da18348a84411887210dc02d919f0076035405d80b70eb61d743c487ef260209f444d88d5236214dc207841308e612442ee91ad0aea113a1eec4370872013c31784110ede1cbc1ee878721da47821eed38307b91e1e01d80d50eba4c0451488d48edf10e421b803b01aa013c91895dd22f601840e1875b0eba1e1c3c484911136490c20780710e8d104621b84390152104430692308c5f05b406a934504520a3c3ad875f0f124c6444d8417082652ba208c16d086e10e406a804f0e5e104487691e1268a08a4147875b0ebe22ec99d87890826226a208c0a90c190ef621b84390076035402d8411077a40447f2901b12161cbc3c2876121da4d147fb43bd887210dc06a805b077a46cc195919e877b053c035803b01aa013c1de806127fa05b401d80d5113e226c10081ff081e104c98a4411887200ec06a805b009e18bc20891b3041245ea317c43900b63f947ed822727061d6c3c493191136105cacd901c88231cbc21c803b01aa053c208862f00c21d6c3ae87892602226c07885370e27149c2b9462fa1da4542208c72f087200ec06a804f04120ef49a283dda1da456a1dec14f007603549b7420980d60822184c437087200ec06a805d00b6013c841911722960c247e7806b0656442c104c1c304124e0c2079510865700ec0138019004a18ec485840503f21e0c23982590ed62242184c0a906121834885430980b6445c01d8227038628a43c342098386089c03593830eb61e2498c956b0202104404f8210832b029400b8045013a10e421b803b022a035402e805b009e009c00c81952106445c8a5853303463b942018fcf221612340359383038656048a44195802e10e405280d5032a14cc0d1820904fa226c07d8ef88413009c00c840308e600ec02d878b253e1da43b0853900c23f9480d82271dca3f6a0cac0170872) (ReplayFast.packedGroup 6 0x5e47758f05091e22043288f1281e3045406a805b009e009c00c840f00d601040fe8f831e623c3425d83bb02da053c16184730806149c2b6856f01e206543bf87890e86081c44f41fd881e04540fe8473092e0fe4184804101aa016c29488d31df914a602080d5009e0b0c7808f0b051e12ec1dd841902f605cc0bc8f0f1dd63c142f780fb0ae614dc24787f92ad23c4a247c04f00461da41a080811dfe0504aac4419809e0b0c020807b00d60354011932507820c1c3b483411e0a020477f81412ab24b12161c04100d603540b682c30a71103e08a80d5017602dc02d804f081e22f40fe8eab1d3e3a84239807109760eec0b684111d460a3c1de83c10a6e14ec4058eaf089e17bc209c5750bb910460fe84970611103e08a8f0d1d5a068c2078f51141e3e2a207c1a31f0612ec038805b1e62035414783bd0a6e14ec207856d2081103e0d180a9003203ec2b983f92b96025218bc019039a009c18b8405017611ac34f87ac862f123c0e642c38ed61da499583c10202028c207893c8417010402d8efd051e035402783c10f1a4c04134890b1df508262c8813883d705b404e80a501aa005c02d804f0082053c0f582030ed2179c1e08f31051e3d420e6c09d008a045405280d5002e02ec054805b009e08241618317039a10640b6841109f611cc245820b1e563d2c753828f029e07ac3b483c0841702ec05484fb091611cc0b680d5009e0edc02384130b6a03ec10580a309860f043b485391d65082e05d80a909f6122c294820b1d6114a605d80a909f611cc0b6805b009e053c49e81951e4a10fe1498f368827011c1db805b009e10fc29d84131d5e24f4799443f82da035402d81010f161da429c8ea11d463abc14784c10779104608a8317083203542ef85ef0ada10fc1db80470822269c48f441182da11cc24584110982080c757441180b6013c2088f25127a3a8a208c16d01aa016c1018ea108223aba21fc16d00b63cac7a58f73051e14ec260932888333c44105d08d017602a448f84fb20e213fa0e6c017013a0b0c18b8209008a045405280d500b6013c0e6841909760eec1058f2b1e0e3d2c7b3828f02da5762105c0d500b6013c1058efd1e023c1414781792bb1082e06a805b009e05b41058f491e4a0c1c14d9324841705b402380d5017602dc054805b009e082c79a8f290e5e0e7414883bd07ba14dc29d81a103363ccc2ef814f09f615cc2ee8ea1093a533a105c16d01aa013c147933b264a3aa43a4820b0ac2245220cc05b009e3c2c7978f4f1ed205b41478307264a130c7c341cd802e027416183170412011408a80a501aa02e402d804f004a07347858f2f1ede3d3c0b683b7008e0a3c1e087970ed21d1c1a081c31e823c7420c94f7049e3bd41a581432a51106612c8275293a3aaa1dec16d2651073600b83bb0976011404e82c3062e082408a80a5017602a41de841909f657b427f8473095a10fc2d885a30b5a011c3a592c511ca14a41f488f30a7a07342b480fb0a7623a20e6c16d013a029406a805b009e15cc47d853714061ca408088f711461e2c38087690e8e14e40e68ea08a7b4b1402d804f1dfa3c047888eeb051e1cbc0b9819488330c5c08a85f50bde15b42b8841902da05ec78744198e6a02e4012841908e6521435082510a7a3c448248f0e8a7b016c29e89db1e6914f61dd84bb009e24f48198eaf0a76170221fc05b009e3cac783893d1d4d106605d80a909fa269ca048f74882305ec29d828f26510c5e18b83bda8be02ec054853c862f01b4038806b1d3a3aacae390931d610b0e00b809d077a082481f828f008a045482a816d014a035402784110d8e0b0c7b883b7008e0c5c20c83dd0782066c1a087470282053c7a181c3208e10fc78f441980e23e0c48d86de862f0ef414780b9016e008c1cd839d1ed61064038806d21e23e0c77b92ef0732164418b873888333dc402383b702da0ef406a804f07824c041a08f430aee03ba1e0c78b07821dd2161c017013a0ef4104903f051e011408a905502da029406a80a9009e008c00c8435096a179c161839b073a3d9c317819d0282050c77895591e7a01bc0a7874f208e11cc04942c3851e05b4027802503421e8c3d383dd26561f4c037806d28f60b0c79e8ef11ece0964a7b4411802e02741de8209207e0a3c022811520aa05b405280d5009e106420885e703420f741a188c088230ef4147811520aa05b406a80b700461044a3d83070f224cac3f387a32936066c1a58141028604dc77b44119ee2011c1db811520aa0ef47b5834302da035402788c107ba066c2bb84111e860d043ba4419813a005c20c84c3096a3e3220cc09d0412005c81f8045022a41541ce839b0832411c1de828f02da029405b80a9009e008c00c854f086a179c7b3862f033a05040a180911de2096409b955906963cf40e586d7a6c61f1cab8462f82da035402787a307ba4cac037806d113e3cf4778860d860653e22a7c11520aa0e741de828f20a21cbc0b680d5009e3dc47b583b7008e153c1ee877506823d0c2bb819d0bbe06522bbc0230282050caac8ef68a9f234415e88ba832b0354994885b0a6e1dfc0ca4419802e02741de8209207e0a3c022811520aa05b405280d5009e01ac020814f07ba06742f38f71076e104442d893d0efe0f94078441189863e321eec7a30f3e4cac42d83c18826))))) (q (q (q (ReplayFast.packedGroup 6 0xd02466c4c32acd232e067954e918f0a94aaa48c5819e4de2460c041293908ee14b823a916f12ec45b48b3853222ca458c0571161228601c88a08f7316943dc476f8b421dba328c1db0ca10f0602683c083fb12cc0fe42098316082229cc0410a7114262d88508917b16944f348bb830a510244fc053113d22e634f8a1087bb062c1ee409d8cb60272440c2a724cd201e236846b0a2a0f1429a47fb8c9e14f23dcc1310b311eb609885970df60d8a3d5c4df0bc51e9e3ab925c8f0f06d44b7476f82620c42321c6730e6219a433382ab062a13442a694a70c861d3e0e8821a865b0bbc196474b8dc61a32396c38923811c4e15182208d9f1fec000800f2a6d1946189821e8c6f0ea40df462f83a2087a2f3c6130d3e19022e0d5350d2915de368953b0e51153e98480628a8b0ba41b040978192025a29fc25b279d14f6b0493c68a53072c512450fa9de0d9c1b58a94891f0d9c1b58a968897483c90c8687238510fe1f59540883314142a2437b88720dea20ac71d0c22199a209c36304de4aba208c3eb07d22d42207d0131eea073e01c81ce87bb039c8b543c184de18ec18bc1d303f10c4628a859685871bf41e4820d8c3a00d2101c3c324e107f61dc8475089d07a60ec92bc839f548c03041c7868e1cc20d1c6a10c3e1174349419585aa1aa416e41218b563b22052c03b00c1027637886f725da0a8c10e404f8e0218044e88722808b193cac8401780b202740228017032a013c05281151da1029602c80bb0152009c00c8439014a13ec10688cb21ad029621b8439024201640528059022a125c84d412180b202ec054812109fe0454a0490a0824310e402c80a5822a427a027c19500b202740228017014a016c090803b086e10e40e784730346013c8b790af21ae3edc39790ed0a7227cc85b404f88e6016402d804f0e66168c3a581e9092e121c85590cb1f66425486281c700d612ec36790b283d316b4239805b00b2083485790d71f6e42642468ee500d614e406b90d503fa429a0d1c1cf03d2068c24e820c83d310dc02c80bb015207a427f88bd2812432a0f4ca290419073e21c803b00b202ec054805b004e006427d820d215e435c20184050e5e14cc312863b21da429c85b822703864e0c3ae87690f56073c0f493ef1f6d04860c98195013a005c05280bb01520164013801905863a6c0a7812109f60834771840313da14cc0b34121814a027402c82c31d36053c020806b00b63b540c98195008a005c05d80b90152013c01284730a721d9c3ca87ef061227b477195ed09fe080c24b85a3090e3b743a58ee1076e3b3c25d84511dce035c0b5933d02421a140e38f390696095a101c05904050c262d881668587027402c8195008a005c161820d1dc6068cb0385e70e5e43b476b8a292c0e016402d8ed5004e0064202863b1da6089448842c380b202ec05484ff09f61274101d4091dcd073e0a7850e832b027400b80a5032a073c21b803b0bea17bc2fd85df00b202ec05487350e5a4f4484d90c921963ecc0b886d3275e080a0e7c195013a011400b891f27a210520cac09d008a005c10681cf2c0e1cbc0ca8017013a22e410641cf802e02741068059008a029401d843921ae1cbc02c805b215e073c01380190896429c11381c321da42dc14787351dd218dc202867908e6128c3248fb704221ee4762420d80b2408c21b8439218d082e2d68534840f055c04941eb8d5649820e6c5070a5507262838806832b3ba431b868281e31cbc341409d814a0354022801700b6009c00c8115013a073418b80f1032a01ac03d8041039207ac39981cf0a663b042018ee50e9611cc2d892c513da020477e8f0b1df607f63b383bb2ad507ae0528017008a045404e8317039a03c40ca81c900f601ac25a84d5141e08342b6856303fa07ac780820702f6082a106c0270032100c84584aa840f029400b8045013a073418b80f10ada158c46282068393016c0278f111e6a3e1423b82c2832b005c0528045013a073418b80f1022a016c0ca8efd1e5e3a8479a85e700e2068c39781c921da3c920e4c1a300b6045477e843f02da0354054804f00320f740ce81411e2906560e681950ada422c45c4195802e0294022809d039a0c5c078811501aa072429b8563041a05b42f3810126561e8c0ca420da1163a7c0d187348393005c0528045013a073418b80f1022a072474f81a3040e0c44270853b1dda27d2103c1cd008a045404e80171e221cbc4f88a0d082e14fc3918a070e2a286a0fec027003211cc26d84dd080a27c45058671082e281a0e4c0a5002e011404e81cd062e03c401380190bce27c420b8a07039211cc26e8405141619c44ff41c9802e0294022809d039a0c5c07885e7119a035402781c903fa0a3c14e8f548393029400b8045013a073418b80f10bce273c0b684b5022a05444f6819d29e21ea40e488270d8e139a0fec16d07ba06560d0836f033903c608a8027003203c420384050a6615b40ca81fd14523ab20fec11501e2009c00c84070ada158c0ca81fd080a11cc06a80bb016e013c45e8eab1d3e01c425d83bb082205b4751828f077a0f0429d880b1d5e104c22741fd80b63cc445e8ea0832b0064013840508e6101c29380d500b601040ca89ab1df906560208019004e101423980d5017602a402782c31e1a3c2c27f84bb07761b1c106841902e6) (q (ReplayFast.packedGroup 6 0x2c461b68f83168524166008b1d10a224145888bf316270db46a64b1190a2137c5888bcf162615de15e857696230db47c18b3e920b300458e890516922f3458882e91e7a3de44978c65057a1ca445288ab105620f43aa81cd0d9a0f5c3598f4317fa04647df936517e92d2617482ff255e04647a89585107d241658e8c01120a0db459e82b9169225ac62c4b4985d23cf47bc897d18ca1c1492c94bd114a20fc446882b0d9a073435983d71aae3d0c7df811926ca353a482c449163a300426f8f0b129e0db41748f3d05fe4abc7c1812d16922d04482926d0c223f12600cc011b0a0db46124c0190a2303c71d8c0106da356a71dcb1d1cd20ba44b582ff1c762ec2734cb1d05d20db44b582ff18d238ee95787050232385ea5e883f1ea12c764288b1d1fb23c541c38f7d02323a1c7428e691c2e38ec224884110ea24cc2b08e809fb32c747ebd2dd185e0db46c84b1d85d24b5c58e4fd5a9023f4e2ee873e963b2c7496e8e25984e0db46c34b1d963a3f4c78a83871efa046474b8e2509be3ce4a408e609127224c2f14fd3a5ba30fc7e7c36d1b412c7617492d710a22c747e792dd18213f3e58e885125ba3f361b68d6c9f6b0aec15c8b3e963b3ed41748fcf25ba2f7c60184df05fe2c7495782bd1f993f3e7da92dd1f9e3f461b68d5c9f9f0ba426f836d05fe2d3c95782b91f9b04647a894df10813f2e15e8bca9f6b4b747da4fc58a3a283a7e0d53b0da13efe38d86fd0a3e147493682fe9f6f50542be4fb59b460db46204fb3899e11b27c6c7290aee2294455882b0f7a073421d82ff03c608c27c4c51d0df93e1e263846c9f07137c15c857693eb110c4fa4c079ac20db46034f7d85d20d1417e4f7b86764b827bcc1f705fd3dde3528a2305fe1bf430a926c912721644494f7389be136c6a44f7189be136c6e04f6f822a05827b6c2bb05722d1278ac3871e293dae267846a922b0d8c1b082a912293da61f292b283d34fd4077410b821607a23a5c44924be20fc42094bd10ea1d2a5a8c6a516a111fe40b887708fe09943464f678b6a15f27b0c5071ec13d962838ba1175e3d861f284db089214ac23e8819105d3d76382872703993d0e7a192af1df6191400f87331ea93d6e283857e9c77385c71d8e6924be3a127aac16102ca031404a4f518a0e497a48ac91504a23d3e00f803308053d3669f83e51aa13d2e7a192af0c81319630b86151e5122f62e988bc93331c143808c648dcf1bb437389989e9347a49744c8d8e0a1c046464f438df2185c77d4e3b9cd2141c71d4f4180e601e405380b521d53cfe215866c9e7b01d40158efa9e770a6c18393c890a321442d782e905fe18f439a4f39a6ca16dca0a4f3788da28462678ea690a316bcad282e905fa14d4ae082ff0a2e146428a81ef03ee4abc01a9297142202a408a84ff02ce4aec04a45818bc621442c04f3583060582799c35f07623cbe15080c705b13ca617a80351e4b04b477d4f23815e177278fcc2726ca306a17ac2f505ee00d278ec0712a413c6e3918f198e0a1c0c62e4f1586c23c4e37a92aa9923030405782d89417282c25643358e061c1464841e985de0e4c38c81e906693c4606085dc9e1f0e1c39e4f0d878a11aa785c5b7282a4932784c4df09b6376a783c4df09b637da710c4491c410cb61c0833d06593c1608c85829e0708cc780c2ef07260d7a77fc71505853bf630e86fc83d307a41af4efb86c60d8415482509def1a9ca1e4ef597aa2f4c9268bd09de7136c2f14ef1817e04e2777c6a50c2219c431f4eed8e361bf21c7c2ef071e0d7a775c71d05853ba62d08515009a14d248ac91504a13b9e35494c09dcb0ab436f436585de0d92771d54312e13b6676c89709dc3141476dc3e913663b66ad388669daf14147284ed587d624b2769c8850ffd3b460d681669d9f086c3374ec587d60fa46d749158c2e245275dc4c71d753b0e02684069d830faca694ebf83ce1c9275dc4f108d93ae67d3853b1f593ace11994b69d5f1804756c7010e49270645292e88c8f191c32083fd13813aae33a87309d5313c436d4ea78e1a1ce204cc04901311eb62d287ac882b19c45a8866d0dc210544474ea58e6219d46f44ea3819e0b52750c2ef07020d8274fc5ff0df93a7620186449d3701240494b518c2219c43204a298a4604d42cb4a25898e11aa50dc3eb009d284e1e584cd08d528461e880e7252e11c2507c7170df92836387866e941711c426384ae93b327642f24a07a592160a502c4e10bd1280e00b89c892eb005c4ba49ff8fbe1ca24fbc4e10d9527d608c94b493e7069406149f187a611c24edc39313b51f7e2d888a5115a20ac42c87de93db0d5436f49e78c0e1c048fa49db8e321d024ebc7150c2219ba4e8c83110cd26ae38a866e929f1c044a78932934f061c0708138931f033427f4957a00e11c24a5c0cf05b9252601a82f7127b147c37e492d8a0e52d4965852a923f39f465188db1719214641d88508a0317a428087289237105c329491583a61912489c3e925652446215866e921f135436f41f587fa07d4322490d82fe030a485c053265923ee205862891c3005c47048f78e0652f2479c1d9054e095a477c70d0e7923a60cc8da291cb05fc0df479d85221e723b9c04d0ee523560c7947891a70154aae48d189724eda31bc0cb0c6d1066381841886f713541bd434180aa) (ReplayFast.packedGroup 6 0x3ec605844d01f625ac1748c33175a4964452883d0e96307c2838f77182a1c5c17f92af0232497c7ad8bfb0b6a50bc61a874117ae2eb492c88af0fda0dcc58c82bd0aee17841d0444d9faa03ec0858c0b01f611341b68d94889b0db407d896b05d2318c382874b1afe141ca5e883f29724abc08c8f510b063554226942f1b2e0ba463187050a0e52e40f18723114a22ac41587bd0a562d1c15c8f8d2c0208c2605cc0b06da35927eac10b1f7f0ba496b80fb25ba30de61b836d1b313dde174936502321b9a7b6c7052a89222e9ad84e28cd71a0c335410b866a222c0854f6587ae129a7a5c9b90dba50c436d488b8e2e4aac4454a2390763d6a445c88b2902288c1c98f43175e4964452895117dd3d0ea5c81e310c5232643288c89d5750bc6434c5f98be3614382942f0e46354476088a494470e4c45e8a2306da0e4c63387050e4622944a88d4694470db451185071db652e40f195470e0a315a511c36d18be1c1451195469c1f210cac64c03925a300a445d2dd117a222c6138507187e3b6c5f84c018bb21ce2445d2dd1f9e0db445e8d870a0e3b6c6a542679cee50bc707426184ce222c43088772b0e0984345410b866a22f41748c01021539a60948b49a9922d24132410b9cd20cd40858eaa90c7218c3944eab85d23aac6068f25974a3c7e30187051e491b5e14686d69d573aac1b68c5a9d570db43828eab06da079c59f4e69866a4b7438b92ab1cd10cd619a8eb385d24b5a615c22928f9218e9329586866b218c1748eb31e3e25ac19a82ff03c61c8c452836d10c2561c6154f25a6a61c9278fcd8d1ae21c0c78dc723114a3c0e4308f01a6a6561a759c8631fad301e08a816690c71d2c17492dd12d60bfc0f192af0232218c7598f0105d20bfc957811903c64964452886106da3c0c2c08c069e07561c61148639e06218c1b68f1e90c720fc431836d2b0e30fa781cd871af6273c6d04f019e0216041b68ba69e030db45d44eb39e36229443082ff03c63acc2c095871aed3aceac38d829d57551c6b44e699f9a30422a2c1310a8a0ba46048737140138ee3878eaa92fb25f4aa0443f93a210fa6c0c83103993196a65847c985f4f1442f4c2d8ef2212c2de4c25805e3c9260ec08d0611304e08c816091f7180444b46cd83c60bea133c6030d9a097413388fb0d17180c3454c09aae63bea603d587182d248e49186d0980b181c38486b30cab081432a4bf9899e17725facd7f06da307a5a2d4b513f61a2258ec0330a492c561ca92ce962704649b248fd8b5e04c447e492d88920fac0e6892d105e046443a8eb306c52c461e4840494472f4c0f38b42922b3bec1b1802f1229273e301862926ca25f641d885e925f51c4219491580661494aba490587d60734453c9d10c5921461f58ed8908304c437340fb81f61d2e09882e90dcf4abc17f40fba7ba03ea2c0c7032179072605f84fa81f7241442882e9108204a417f81ef04ca072458e8851120a0ba4420812905fe07bc13281c91812214448282e9108204a417f81ef04ca072460e82e910a2210408c80fb0b022fe46178f51107e229c3a5925904663c045d54581968a3d4441f88a706da36443a5925904663c0463040fb90a20ba442081191ef23cf407d89cf0dcd09961c394c9162209420e4c85104ca07245fe447f86da30320e4c2650392308c1b68d828393099496e847f17fe30fc39481c917dd11fe132847f06da356223fc26525ba0db46d087291a8e072645283e503910996482885104ca301c23f885117e61124174884102322f8c26d85811e7216d49f18c0488ff214458992dd10a20db46b68449122a19c43948d671a76229430384db08fd24561748f3d1ef2260c632884102321a9469d8a2309b6283c79c8d5e8dcf1c3448a426584ca4b74373892f06da2fda497c2e91ef23cf41b68937184e31943948be7114a0f94415852b2566140c5078c128dcf241413292dd05d23de479e8d871316319449786710e5236047a688a50c0e1c04373882b112e4acc58a492f85d2214479e898b1ef231943528a23141e15ca132c2e9120a214442082ff025a04647bc8f3d04ca30944be836d180624bc632926d0e52229441e93651f8a2fd24bec2e9120a214442082ff025a04647bc8f3d1aba25f4632926d0e52229441e93651f8a353a612c70d122a25f41b6892e922b19dc1748841025a3cf47bb426585d2241442888410232099448282e91e7a3de44288841023203ec7a8883f114e3d845f892590e963c0c7b240fb88921a9433b892d07ae18fc63295c501f509967a8883f114e3d84132836d0e52352a420c6a51229099622482e91ef23cf435295a51e6e19dc7a5811902b624b47a883d7108218fc43a85ff18ca1a3405480b904ba099416a8ff48c871844321490585d230044824b1d98560db46c64905920a214458e8c0998120db46b14b1d920a2c7460ecc1d06da35f25a2c36d1aa52c7658e8905184a0ba45a28bd5162e0af47c68be8968b3db41b68b4505d23e346a04c25985a0db46c7490585d22414600cf15070e04a4a648b1104a22d260e982fe962303047ea474b8a0e1d2a482cb1d120a2d245884bfd981a0db46b44b4996922f6c5ff84df0aee2c6a5a4c36d1ab23e0c5a54b11987a0db46cf4905963a30044828b1117ee0db46a84b158a06283c6b74b1189be2c445e985771629))) (q (ReplayFast.packedGroup 6 0x310401a4f5782fe4bba74ed18b044e3d5a30bc6171d393f8e28e83d49f130424074471f8e3e3e227f0c28705120b2412b4fdf83ee30ea7edc63b07a93f662e294e69faf0fdc28b8534927b1c6c49e4e9d8d4a3a7278bc0791e2d3f560c883609fa304b40b24fcf815202e416a4fcd825e05927dfc6f30cd124fe097893e9ecb0a841294f3f92563cfa799c0c11e65072605581c89e7b02f49864f33815e0b52021c04328313ca60e982549e4b13ec36f4f1b83124bba0ebce5103ae398278bc3c500693a7600f80331d393c5606a81009e270b3c1444edd8d0e08f276bc3d108d138ce26d83e5090538961128b629c1f13c4a6e4e0789a210b2684c53b0c99262e2d28523025e262c7b5859a931716944c5859708d604bc94b45458a8a3b5c7194c5f8256165a620c12d01d204440b04c3b94420bf2614c71d05e21bf2613ca210df9309601d806298470f0c5104225844a3c5c8aa914c94430bac176803485e70fdc5fb42f185e20bca112c22514410bce17980349823132c27d4c0380aa51a25fec4db0bd12fde4a182ff05d600d2112c22b044a3c9a5fac12b034a05825f9cf6323b22e961149196962b059c0b281a525dd28c60f98288945b023c81c4a21a30245547a346cf80ae1b3a4f9c5051a1127c62d78c06934706ac4f9499d8b6252124c5c5a50b29260e39791fa92fb069c0618085292524fe2918596926f13847848da8925b0a8416c492b8e3619a248ad0c71dba10e486148418c06256a3dcc01712550ec611983b08edf04c42cd41cf84d2073a279c97d24bd0ec6221868c87430f0c21743838c061a22085c38706bd009e085802683af1124703410b8ada03ea013c02709e6075c07d8027021616ac39a86b101f606d41c382e92b2a0e0c78a873b0dfe0ec41af82a104ca0b6405485ab037a0944019929107420f5c3b7872929a622923b7cc0d16e6079caa244f39e2613ca0ebc2e9004e075c279c0fb2b2a06d42d58265070e0d7c1d882cb289209443c380252599075e420802701f616ac39a810b0d6203ec0da85ab070e0d7c1d8873b05420b6479986ff04a202bc2798ee3006611c47b2402785d2009c0eb810a88ff0e4c2b041d7908225aca17876f08fe075c3dc836d17fe24545d747b986da308a0ebd42f03ae24b41b68f1f1745075ea17836d17ee2ea41f581d688ff25ac23f942f06da180c5f98ba524b22294430895b17c51dbea17896b10821dbc3dc8d831ab2319c48ac3eb1eb91ee6a17896b10821ee44968bcd285e25ac4968c590e0a2d2459e47b98d8e317a3b7d42f1ad2353462d870512d2180c430895b1a75075e3828ee2804f042c07d85ab10821ee43b78027122a25ac1328f3d01f60db4611893f03ae2eba48ac76f12d609940138f3d01f6360c633899d03af141c38294bd107e0bfc95781192b1a075a3b7c96b004e1dbc78f8ba90a0e3b6c5d0476f92d603ec9a5836d1e323c6a133c5070a0a35ba013cbfd12d6009c4b58f24804f03ec133876f2696009c38a836d1acd099e1b68d6a804f03ec79e8c25122a009c39d83950dfa099439c85cd13e2260c49b83a104ce0f5c6468ee293070db44c1410b85d2042a345c3eb0d1525062e48a0092371acc48d410b821621f62b380fa8f731ac439a45c78b561cd21c2c345075d0e0e098836107060e1479e80fb02623bec96080250186115c2e387b88fdb4bfca764265872e04a41b041d783ae0994373c1af12dd1a2e1f48db286130fac184410b81f63cf42d5810b0d1606d478a8387076204a41af82a104a2009439a86b12586173439f468b82161a2c96e86e71822300c61f46e7a5ba3f3c345810b25ba3f344968fd08d172104712857101f50c261f48da883af0e5439f410b83ae042a133c0fb0c3a3ca404687390b9a069c18441d7a5ae50bc0eb870d0e2a15141338a2d128228c43b78a2084cf1b9c09481190e2a1c3407d942f1e7a099c6088c3f188230ec30186b31db22d141eb844307420e541af82330d161cfc707887c8a8b141c2868e2c84cf1c54386942f06da1fb46d141d781f621046128f3d122a009c13381d713460db44a041d781f63cf46128841122a009c39d83950a8a1bf409489371e52075c17f493787920f4c1d047ed9b421dbc6ce4545811a06bc18442678a8a005c495836d12e9042e239884104ce4aac420847304ce042c49b836d1315099e38687151cea099c6138e710edf1acc130410b81f63cf461288410216009c71285458252210479e80fb162a0bfc94a81f9004201341d08a1108e1009e09486f30a4a009c1e483d1074211361ca873a874316ac13284a702ae021c4b785cd0185099627984eb0185042e48a870d1c4903ee17483a10ede042c07d854518520bfc957812904ca11322a2c2e90fda0ba42a283a11f7e042c07d82ff255e04642b18bf4982b01ec0b34bf597ea16046b9836d182915161d085150a893efe0858fbe9f1b4b0c1d94f778e361bf4106c61b04193afe3828b489cd3180c17f81e311910cd61f9853482170cd42b1810a983f0134202803303f1302660993649693180c75f48c9919218a23b7c13106c214543b7873718110996132838703a60d7a457c5b5088615f23a5c51d0c363bb21d0c10b07420ba43a587ed9e2a0e1c0988e688e9703ec614844d86da36221d0c3a11e2a04c4094838705d22d221d0cfd50216) (q (ReplayFast.packedGroup 6 0x3fec7f48eb0a0b3032424e8c109d9741a4765822920b146d60728136a3630dbc1b38a7aa35f0d1469c51ad86da0dbc52551a9868a34ea8c1c439086a3dd28bcc9450801161e246858721a53bb677686678c221c548bc86669ddb184438a91830ccd144e2898eeca34b01cc03a9518a343137c2f4518780e601dc9e55183814e3bbc35286db0dba502c24b9448a2f70a5c80e5179816a00b49a5842aa2ef01e403b8938a2eb1bd437c8666a2e701cc03b94e4a05712ecade4fc382923f0a50aca15205545c605980b100d20e628b7c145033945ae03b807527e1459e38a86190ccd191e3558646a2c71aac31f4efd8e2a3bf285cc0310a4252a485c8594a2c3174c9f1515d87d625c28add5a100d145660dd8572a2af03540bd8100a2ab164494648738906206c31647598eb221ca8a9c34d0afd45469d99062a29f122c06484c709f9452697f8626a28f0644a8e51458eb601828a0c49b294544f63b48080a27705e478a492b8d0624aa89cc6a3226944de125824d03f119563848654a26b186434a512da5262832895c2ab25e2086c0ed82faa24f0aac8b243d187a216342385125870e0eb2891d57504a14486a698968a23b1bf43379117a5da445a88dc01f2805260e4c19230a2331a0c918511785560c7410d51138a9a4a4a888c6ad03e64512254d2cf09523a9a80cc6710d4a406436d510d8e2e176c39e510b899e52627eac18b1fa93bae38a866885e30bc477550fd8a363b5a824c20520913c8688590fd1e41442e8858229044e4572885d153045646220cfc5e1033d4426028828d0ef14336861822b2199441e38185b7256d44162cf85ab0271440e1dc845129b20fc2880c04929b930be283860307d6189c2248c2ea1bf550c4d950dd8a1a564a81fc61920413eee81f90dd1f7540fe0a78fba9f73053c0a18fb88ff7130c3fd50378e12081481f5031899210c27e4d00f0e793ef67de814902863f227decfbd029e437a815d02b1f4d3f1e7e38f9aa05740f40a290309f8f40ac0a290369f773f1c0a18fbaa1bb052486e49c58d0e271287dd5b901853fa61148fe8a18700f486150f5807a018a3e8c7a50fa143c611487b6a1db00e403f50eb81ba0402872c0dd0245438eaba824ea1b3133c2c89200a1ab15d42df50d3899e4802868d575257d43369c082bea1930a4498750c78c7603c2862d3590e69430e1158060a1830eec25d841ca17b00e403150bb8e0a1c0c6384f0d898e3c3285bc01d216d42e60c581368f833e7c7cc87c11f3942de0188404a16b01bc146825b25ed42ce30886730c8142c60ec82a7043542be26683cb086542b6007801525f53dae1e28f6aa157131425c85e2a0af1a7c82b50a780a6015418750a58d520a0a84ac30f212a014ca0650a188be52a284fc59f0b92165a84ec2ad0da1426eafa8064a13316dc2f250978966139284ac30b061e05e408050938e2e1ce42e99091899e11a2329d4a50ca542362338594a1170cdca324b61809a3c5a5aecb5d16be1acc5b050878af2439a842c17f00ea0334997507f82fe04da83cc5590aae55d283ac051272141ce976821ea0e3198493a506da5aa4afa833c03b01ae050c0918feb00c524be3288433125e00cc18d821ea0cb01dc15380c2a0c712ec1dd841a84a7035c0b5812283c3094c12781e10d2541860708208a0bb05ec9fd505b8192131c2458093004211a282bc6130d290c462d08310900720ac40150558c3240ca3edc6f50de604c43ed8a008a23035428885429363005c4d8505182364d92826cec901f5412e06f80d50a594126171830a8a8314142a0504783364d240315045886e48c2821d18f0a764652820c2e10ea140fe1718375061540e635482cf0db926de00b89b6a06b161c34950338d465332814c3372b91409625a95bea0470a4ca824fcd8b4a3f32810c69d0d292676047899c8edf16943b741f58d5e07d27ecc59f1fb124fe2d2893ea03f0154a48501d80a64c9280dc16f292d402e25992108c87014c8b944a98e1e190a253c4a90e66129a7e0c16d1e2932e621d8b23807e018a3dbc7b70ec20184002821092ab56fc21c929f1136004c00195368c9b01b432642cd859a0b1c06147a78f4e14b24a9c59f2015186e30d842a8bef3f0439145f58bee17d22fec577164517de1a1934b18f617d42b88cb90bfa325c38185ef0ada323c2fb84eb190e1c8c3abc7571ed117de2fb895512a61cfc80780cf076517d62b88cb90bea319a80cc9b90ac219c4a1886dc9e973d2c2b045f58bfa13542fa856d0ace323c63d8c970e061c8c45288ab10561d547b48c8709e232dc928928b175d17f62fb934b192e40642fe85c90ada15c464f8c8f197231ec2868703203540669a58c970b3e327c28685a7191e31ec80c88a50ae2497465c501b92d240662fb882b107a40642fe85b50b92327c0e6857d07ae0f941f48443190e500465550198b5214ac1f28c86a02b17c439c501183c618b22fbc5f10e721c3465c81bb18ce1c5465886ff0bee1c8c452886106da2ebc39a86ad0d5e32aca9c8c8712b631ea807c38d0716030a806c38b0e75402e2e485fca00306642f24ff985120a1c16382569fef1a54440866e9f130bd401a812d0a3e3e227fac61507ee18fa7f9c15f1fe3540408b4feb8f2e1d727f3c1b529253f9626384fa98830bd462042f387fe0bca620c5af24a6) (ReplayFast.packedGroup 6 0x3e8a086c4c31f6102c60b480bd1d323ebc058956f043a55fc1108f991f3a0c0c11592651f6201bc14c8f9f1f263e849d18315270a24bc7d58f97215e05fca8a901c81633ebc74c805102d202ac05e86490cc2197c7d88fa70986480c7c9818d030e3e8c7ca829f00da46143ba877b1f4a4d0444286c30d8e02c410d90b103823e7411d825905720b647cf40b1816e02c410c92650642043491e8f98a4073ebc7d886611f4e130c9d792031f5a06440c293a0a75f3a6405580bd043642c40e88f9904563e7ca1a93a39d323e841158f9f07520e8c9d0c92f1f2d480e7d3853b1f6219240b4830302061e4c4008421001e004c80e829f0532480c7d153998986131425f8fa71f5a444c7d453918606486e05e921b043524be7d78e991f4605a405f80ab017a014449783030e9e086c85882211f32007c01981dd03b63e7432486610cbe08ac37e8fa71f623e7c2619291230a1d7c7d290f508723eac29886d908060b648e3d26309fd24be7d78fa3017e02f47d08fb1053e4e447d38661043a55fc4978f9d0a6e471c0378fad098a242a9c8c169053e130c9c8853b1f5a062c7ca9515272701b480e53918c86242c037938f801e3e7421086492afd18767d78e991f4602f40e8874f278655bc7d3871d1f620a7c261861d1f2a062c3a05381a1863e629bed0b100de3e723bbc26f05b1187606e806d02d202f43bb43d18606086a1c8c88f0722553207cc6611f5d00ae0ec8f9d00de07447cc8f9326fa0aac29d8fad032207043248fb1098600ac1e88fa901f23eaca9980cf1f2e3e7c115931e87a302bc0ec81db0c3a00cc77e858d0b820f42015cf991f2614ec7d681c10056009406184cb099e3eac7d48e9901f30eec02b803d272a1d4c3fc80f90e8d4df60ec93799f3a4dd614c8fb0a6e306340875203a4063e729b4c29f1f614d768588f9ca6b703fc0b681151f2d4d662678faca6ab0a8cabd822124ca3e629a4c0cb277d4cfe25983b908a14cd632493351f560a9c7ce82a31f3e3ec4029828b018202b4ab89291110a4ce436186c50d8e1a1c7d78fa90cc23e9c21083b7267b22fc27e5335854e3e7403782a31f3e3ec4029828b09721b24acc43339f621b2425c86490516030429b83331f26014c0bc932f1f360a9c7ce916d2ae14cbe0bc8053060e4cb499d93470f6a004410a532d80160034a075327855647847cd4333884e0cca992c06f03964c8e8f195b28b8b3ec406080ad0972130c26284bf1f563e9c7d68fa9084e4c8c30c903f0b82171427f53238ba64aa2987d29d1f5d4c36140825b04562c3a983c39d10b61e7c3bd87e706060c64a4d93d91f260d2c7ca901d0336034c95d530382da05bc966cf9306463e8a857c4b3096a12dc7d48fa71f5a471c85750cd851a096c86693a126c54b2e29b853b243949fe25b927ea5933e8498e8f98a58f004410852c58d8e0b5a960c4390bde3eaa95ec34b2577050409b529782de0a4442d529180de0a5c99d526789723ec2932c2271f420c647cd523d87925422919c05b218601847cc803703a200fc01a83c91f4948be7d0922b86323e4a913c6c91f6148867cf822b05261b24abf82c104b63e7200ac01509d12896a998e99110608ac01e80648ba3085c0ed81d903a20a04143835f0ba2032c1d381948ba307640e882870d461abc39981db06c60a047ce821704321924019802f0056016c0b381390aea48847d580cf2716289487d8fad1f5217440878fb11f261a1c29d956ca443076401781d1050e3e5c35686af04b23e7410c86490696070425a8fb10532488421a911b1f49488e1d18fa0a443015c03793630f8a4d0499c8775083e05b429b921d821e3e4a90dc1d103b60bfa908c3a91f41220e21c8e98901347847cd81d1101220744419339110a130c02b843909d20054324957f2ade3e7415595711f4605e47c9821f0d1b0c647d040158872130c44a9395083e00547d485bb0d1a3eb23e4c6872a0e1f243f491b8a41f1d3c7cc423d853208f4a9686bea40f0a8416a86fb04de0bfa901d0b123fb0c547d051f5a6363e5235ec357015e0aa4137841305b61a1436386bd1f6147c60379410a3df0c0c8f3cf9d23b753e47ca458f809a05a40b8816f02da05ac7d68fa31f263e5426585ef0aa2016403a80e10bba540439b858f063e4a548ed514584264c9c98c80012289478e1148e98a3c33a648efc29d045210e43fd4f0d890a3c3245fc4851f4921ae147805525f61dec97a81c10396221412c8f9d0d7e53dc95f868506ae3bea40ac17d02ea3eb42c88f948daf000400688be8d1b12d436b888310124ce440e841d276a0edc239868d1f491b5e14986c9096a1b0a346d0d30b223e540b983bfa3ba3e4a00ac00f05261b2425a80570efa4e4c3f480150d8109761158f98802b0eec1db83bf002a003c25a805709022054435868d04ba4c8c1b386d6a3bb044c7d051db879200d28ecc64f076e130c21050e98d5a43a28ebc08502cd3eee061873909961b7a49dcfbb1275472e2a985490df9471e2ab855925d9317e2d28c5ea113471c84484791f55471e23d84751f5147069f49096a2f701bc8bd45cd8b9a1ce28dec4c510b510260268408903f11d484b8687103e202c228509788ea425a8ddd57f2af60a1a8dcc2992a3d45a6994864320d3004c20d4ffba2d2465c1138f629fd30d8c0c4835e9d63)))) (q (q (ReplayFast.packedGroup 6 0x3e54074806d0a3e4bec3bd81c3110a3e6435e842a84af0e440b485c50c923a6411491f11f3a47747c98105060e3e8c3db83031f623ebc12b886b058a01b41cd91da84af171432e86591f6200c400e8023005200bc36386c91f5649c428f894921a2095c9a586a30e6a13e42439498858b21ac162800d13c21f3a3dbc2a505523e7c7ce822923e1199607c85c482d33a640b485c5020a47747c98faf0cc23e6c7d88307045212e47d18f9f0cca3eaa0b4c0a10962171432491dd1f260e440698031085614dc080929f0f6e05a2326c03f238213947d484731a1d1716018842d23ba3e4c1c880d3096213442668fad1f5205ec0389329006214dc2174105820a13447d691dd1f2612c40bd80d3072213347d480712039041674c85c51f3e00c4215851f0a6e10b48ee8f9301a615347d6817b020a4a7c32491dd1f260e448788f9b0cc603947d88f95098a19322e2d3f11f5600c4216842b004600a405893e9019e22749d585c4a7e300c421593f127eb15347d653f1806210b4324842b0a3e14dc8ee8f930722034c0bd84b7268e01b49968f951f36039433153efa0e23eba9f4d1dd1f26034c01893e905460a941508f9b1f463e74215842d0a6e192450f878f8f1e14a29f4d1dd1f260e440698031004600a405880c301963e5c0b6901d00da3e54987c0e501ce4c3a9f2d34727ab0c0c10f53d1800a4bca9e7c8830ff63a622e1c5c30ef14f262678fa88ccb3e84a468fae8b2f11c423585a30b2d198e33186650df94f1e32d8fae87234f14145802f04364f147d8829f07214f169db8f9aa77f14dc9dcd4a71f4d4ede14e8fb0a7671ce437886928b87212c2e151cb88e649ea0eed3b303b607748e553b3806610ba9d7c17124fd4e8e3438f9ca72712e426184bf1f563e9c7d4807911394e06ab79380a6db05b406980032a2a4aec9b6539182f2014c9c993a10eb61d7c3c480ff00164e429d0ccb91f4a0f2403184391f4e3ebc04e8661239610ba9c9c17900a6000400180ff26564e467d8938389720a7c99d535580aa3e74037875b10b63e84932cfa302f2486e0898f92a407193c20e48c58542231219ec33d1f4146f68de91f582f605c47c981111f2d46f621c84c300ae0a64037877910b61df494f875b100247d48de864f1f3655ec3898f99060600f403293551f2614ec834905ca37b01bc14c84c300ae1df4400885b0eb610e48de51f580ae1df4400885b0eb610e432491bdab7622521c0c2a305b20b7425a84cf0c863ea49ca87ff110a0e047ce8299218f1a1c3624381854609642678fa9272a1fe49a090c710021d9421c826f216207641398f9922163fe401e838100ca3e8c932829f1f2605e43a950c7aafe087476ecf9d03821f3614c8edc8c87192430e8f9b05461c4c16e82d923761ab433d833f1f4118763278fb08a9f190c20d416981f23e6a058ce9902d218747d587cd1f4e02c47cd80bf08763e9493a94a7283a192429b85551f5a3ec47c9892f053a4cbc3268fa303123e520b4c61d1f5605a42598fa9096e3eb43e691131f4d05a674c80b11f3605a4036800100163e540c381891f263e8c2a7947a82d33ec430e8fab0f9a3e9c0588f9b00aa05a405f829d26761d7c65c80631f4a000c1e1842b0a6e4ca4813c5551f253426031800708391f360588f9b0f9a3e4c0c68fa3053605a40c38f9500da18747d581811f2e063c7d680551d3210e493f86c7096a4cec99c8d090a7a107411383b71f323e847d790c71f49342630e8fab0f9a3e4c0c08f97030e3e54036816901623e6c02a818d1f460a6c0c78fad1d3210e493f86c70c923ebc4778680916b10d4a1647cd8c3a3eac25a80b11f3605a43e6853b1f5a06440c58fa31f2a545414d830727251f3630e8fab0f9a3e5c25a87eb92aa3a623e6c61d1f5612d40588f9b02fe06140c18f951f5a3e8c29d88b48c3b3a640588f9b00aa05a47d7861d1f46060c0c6818903223e5c7c98f952a2a3eb403687cd1f4e24bc3f5929f11363e8429b948d04063e7c7d2828f0452297601f92f28fd73ebc30e8fa303223eb40c4892f1f2a01b40588f9b00aa05a43b093831f321de40588f9b017a0a5414791f48f9b18747d181891f2a01b40c88fad031a3e4ca8a8faf01623e6c0b480bd098214ec13e8c031a124a7c7cf82950ec23e749c188c51f3118767d780b11f3605a405f80ab017a0a6c30e8f93030e063c0c08f951f5a3e5c03687cd1f3e1b643f58a5d0f3e06842ef84fe94bb02c47cd805502d2216c497c4c51f611fae1cd93848f9b18747c981811f2e061c7ca806d031e3eb40588f9b02d202fc0558229073a1fac0d085df09fe02c47cd829b00aa05a43638a5d1f6246f43e647eb8c3a3e4c0c38f9500da063c7d680b11f360a6c02a81690f3e1e9442d87b7098219244978fa68c3b02c47cd830705363ebc05f80ab017a480c30e8f97204e4ad47cf87eb1f31480e0588f9b060e0a6c7d78169017a1e443f3920304523e7c9c2837f87360dfa901c0b11f3605a483e51f59f3a3e7c462c26f118942beaba8256925f12f4346d4e11f5118760c0817f23ea3e4a058c0b10d1a486a1c8d1fd1f450c86330821c81633e4c7d88e9902d24e649c880b10002000c01e901d1f320a4c14c861d1f3e0e447ce40b181624e440b4832100c2002cabe432180a202c40b4939126ae4bcc7ca829f0312) (q (ReplayFast.packedGroup 6 0x3c5c8388fa909763e9a194c39d0eb60ca43f087e38696526a1b2c437125e3e9c7d6866129fd0ca601180b10eb61d843f087a527b2066c95d8f9485df4c0c1818f9f004602c48fe8fa3073a0ca41778fa106320c6c1898f9324664db4abe43299f463e7403a8f9506ca0d4c48142efa6060c0c011834b05de526c3f187e70ebe4ccc91983291f251f3e38980cf1f5619967d0831586060c6418a831b06263e4c9c88fa288e35384a3688b9079e19f4369869287a3033c30c80c1098e0b64a4c82730d350e46309864486ff55647ca4257819e1cd435782d884470c0c36c832312960dfc7d1421d8cc207760ee821c82d31a8c1444105a5de3e5207ec1712abd00a61898fa0804704147d3810d1f62088c7d6847101fa05a47ca81051f4e47747c9802304ae3e7c9e08fab00521fac7cb40298cca11c41118fad004605a47ca82571f3e4f047d580fd23ba3e4c1e88f9b072204147d3864f265e3e8c0149553074e032c4418e99099e3ccc16e88cd044e3ea436387ff1f32221413793a30d7d199623882231f5a008c0b48f9504ae3e7c9e08fab020a3e9c1e88f9b07224f3a12bc1051f4e0f447cd864f04463eb423880fd23ba3e4c1c880230052478c12b816d1f2e4c8474c91df1f5511c607e83d11f3604147d391dd1f260e442388fb10c9e4cbc7d182a505523e7c7ce91e3264e4f6c7d587bb100255a48ec8fa924e63e92238cfb102d23e541118fad0b223ea42ba80fd07a23e6c0828fa723ba3e4c1c8864f265e55b47d1868705523e7207ec1051f4e47747c9853707a23e6c1118fad02d23e540698023005211c40b6817901fa3e5c7d185f11d320b147d88fa90c9e0eec33293211f5622543fe929f26b63e82332c5f1015a0304946838b025e2392238c3d11f3604147d387cf1f4611c415282a91f3e3e747d8806f0396193c99144718cca11c47d84665a3ba3e4c1e88f9b0cca3e8418187cf1f4604147d381691f2a014c1c880b10efa1dd43f493410c3a21ac0ff91e31f3e0e8c7d894f907323e741a593630d860964962486b87a23e6c0b48f9523ba3e4c0298391005e47c497d8f9d03860d6ca7b94f91f32553412c839b25ee3e7a3e7d1dd1f260f447cd83070ccb3ec48ee8f930722034c80e8471820a3e9c1e88f9b0c9e088c7d681691f2a00c4037807102663e747d484cf0b2211c434889aa87a3088c7d691dd1f26014c1c880b107a2030415382ab1f3a3e8c7d8806f02f21df440987cf10d63e5c33285370be21772332c66523ba3e4c1e882ab1f4605e499a486b87a219941118fad054e3e747d8806f07220a8c7cf91dd1f26014c1558fa302f21df440987cf10b61e7c06080b1073a21ac99a466584463eb41e882a71f3a3ec4037839105463e7c8ee8f9300a60aac7d181790efa204c3e7885b0f3e0304069802f016219947cb839d27ca21ae0bc85370bba177c0d047cf82d23e540828fa70aea164445b8fa88ccb0f441538f9d00de0e448ee8f9300a60aac7d181790efa204c7d880c104463eb40b48f95020a3e9c33285370be20b149468fa90aea22da332c3d123ba3e4c1558fa302f20a9c7ce806f0722034c01793e487a305a47ca80e7006200740118029005e086c10e93c718510b162679154844700bc1628f9b0cca0aac1e882c51f36199415591dd1f2605ec0828fa70a7605a47ca80e701ca0e44069802f20ba1e4c400934700de01c40078f9d1f5210841ad864911e6088c34883250df91e3e324821c8ccb3e8c0828fa701a647747c9866520ba1e4c400932b058a3e6c0bd853b00a60e449a39291271d19961628f9b060647747c9817b020a3e9c29d802f043e4cd410d42c58cca3e7c0828fa71f62193c3c791dd1f2605ec29d81691f2a0e4405882c500de4cb47ce932f06063e8c7d083a306b60e623c7c1051f4e47747c980d305420a947ce8fa3060e1e3c82e46658cca3a623dbc64f23c6095a332d1dd1f2605ec0828fa70a760e44114861d04ad0b168ee8f93072205ec0828fa70a76034c9944257a96242b421041699f6205a47cd91dd1f2605cc0828fa70722193c2618257058a3a6418387b71f45095e0828fa7098605a47cd91dd1f2605cc036805307221dec97e82571f3e478c02293d11d31095e8ee8f9302d23e6c1628fa1060e3e8c0828fa7098605cc1c8806d00a61df4400877b110a1dd43cb82570c9e034c01880b107460e641a586c30d8a049c36386850aea3a6416e894b015e3eac23893951f510b1608282c51f4d095e0828fa7098647747c9817300da0e440698303203905a60b48665005e4f5412b46bd899617bc2ee4665820a17160868fa682d300bc0b482ab23fa086a0b4c6491f463ebc32d8169020a3e9c7d882c58986095e8ee8f9300da05cc0698391203905a60828fa71f62130c8ee8f9302e601b4029839101a600c40178303043642c43ba877b01823e743cb888506a6049c2ba85c108e2431c7d44105a3ba3e4c018810502f605cc7d68f9509a24c3a082d1dd1f2604143328f9b1f420c1c7d18e9902d21714324830300a60e44018801d004600a405887b704ae3e7c1d183990e2a0bd416282271f5e3e6432c86fd1f62039c7ca806d0ef62214362868508250b160188029004600748ee8f93020a0c1c7d183910b8a19240b48e990f6e0c0c0588fa104ae3e7c1d1839905ea014c8f88f9d29f2) (ReplayFast.packedGroup 6 0x1c4acd829d25fa095a111cfa100523eac7cf801900ba07747d780b11f3a01bc14a93db0f6a4bf41198223018612c42688fad04af044c8518f9284473e7403c891704463ea2119cf9d00de3a6402882a51f623e8c93293828447196434d8fb10d0e246210cc0291f563e7c00c805d1f5e3a6405893ab004a0f0426686c71f4a3ea401f843b238100a67cf8faf0db200642648fb1016201749d58f9d05320cac465847303ba1cd424484991f523e9425f86870772114440888850d8900660ee8faf1f4e00a400c86d91f6213f4195821904ae11cc2618e9905423e7439a848909323ea47d28687086e11449d6841c84330eec1db933d1f5102ee8e384fc813b121427e401980523e9c0ee8faf1d3202c47d58439096a00647d493952672208404e8f9d00ee4eac9d38f9b0176088c36384e51f6254fc14e93cf0782089c7cc40bb80b23e4c74c80bb0ea60a6c19e40bb82da05e4163409d9f4e07747d580bb013a3e6c10c83be813b02ec1198fa703ba3a647d580191f524e543fc880b00523ebc058805b013a0a8c87d93a70d3653cc7d8807505321a1c45b8f950ea604744b640bb846600647d48fa71d323eac21c80291f5e02c405d8f9b013a4e9c34d89c51f6102ee0ee8e99272a1fe49a081cb052a1d4c7d08fb124ca1f34152937680333e9c7d584b51d3210e401481dd00a2008c0588079274e3e6c00c80bb04463e7416e8fa1054a3ec47d1926525224ce43da841f116614dc18183072439088e05889cb275502ee01480b100f24e9c7cd8fa701763ec210cc4b51d3201447d083a31f46499418392910f6a14a205dc4b51d3210e40ee8051053a4f3c1138f991f420ea41d18f971f4605bc0128f9d26aa4a4499c8d08804b0a843bb4019805202c403c93a71f363eac7d381dd1f5e3a6436a8fb1053a4f3c1138f991f4202ec16792c30746009400c80591f4607e47c98307082a0cdc4a640bb9f5e3ec47d586d50e6a3a6414e93cf044e3e640228f9d237a3eb425a81dd0b0e46147d2404585425782014cfa703ba3ebc74c80c109620114399829701764e1416e8fb11f561b1c10c8f9b013a46ec1b2865f0ce2088c7d484cf1f5a46f47ce920700521bf2111ce9908724e5499c8821212e13947d284730a66100210cc25909623a6414e93cf044e3e641378f9d237a072c11140bb852e077410c8f9b01763eac18a8fb0867b488c7d143159d320a749e782271f323e8413783a31f3a49948de875311c902ee74c92111f2e12c406080bb016a014401180b12716131c9db8fb11f5a3ea40b8807126764ce4ab4833d2595086614b82cf0e6607742588faf23763ec418a8fab07a208641b2d0b1111e0a1a10cce990e66008c0588219230a3e9424b84f9220a169c75084010c763fe218acfaf1d320e047d691bd1f3a1994858429783ba03047d782d91f623a6436c8fab08721b1c79984b100a20a5c7cd82731f323e841d483a31f2e3e8c18a816f21623e7487a875f25210a5e74c843909620a747d083a907463e5c7d1816f0ea63ea42678fad24aa45b441242738e5a223a022cfa701823ebc02283db096203047d78e9900a2008c05882590e6a1b540ca827304f63e747cc806f038a089c7cd8fa125060e8c7cb81671f4605bc17782970ef61c4c9a887c70ba208ec44e4223847a3eb434393c8808b12c47d38e9903ba088c7d584390e8a58247d880451f360d947d484cf1f5a46f48628f9c86cb12c47d381dd1d32088c7d584392c121d147d880451f363ebc22184d30f5e0e02111c1dd0962030405d80b51f5e02c436c938b098e3ec416c8fad1f5209641118f9b0c863e644628f9d0d0e2222111c3bb103e10843fc87fd26824a7c3f2890b06060d9411181031f25242e9a890b11db9088e1b2822306460a7c7d1481f804602c44f0464384b2566c0e187b326821f3439a82731f390df621c8064858f242c7d141dd83ba3e6c3248faf058e3ec43278fa729c20df47d586d9119649dc26482d7065652121bec2c71f6207747cd864f1f4e1924a708fa9097e01c402e829d1d320144058837d05424eac16a84d104de3eb47cc8227007a47d4979437d9f5e0b1c7d881dd1f36193c7d3864929c23ea425f8071053a3a647ce81cb05963e941e19275085e381c7998fad04b21f343e390a3204d0b2e34384d5097e00fc21d90890772440c40f862528350b1e0ee8f9b0c920b1c36382cb059e3ec414e864f1f4e02c49c9839b1d3201444ee94e109a23ea47d6807124463e8c0be87790efa1f943f4837d0d8246e41a586851eca3e72163c6491f5e0b1c16c82a5259e1a02163c2c71f5e30a43218fa698533ebc3248681016227742688ea693bb0174061802d085907763248faf01620a8c4ee81dd1f4e190c36a8c2923763cca614d57b21161c4a4f0cfa10a7648ac96541dd85460772497d22f2595242e1d38f969207096c16048e5a6b23ea23f1c7e3026d23362aa8fa6913b04dc7ca486b896a10d49f347eb9f3647847d847e182e23e5a1b2c17b02fa4b32177cfa105de3e7c151829700de4c0c181805b01620c6418a8f931f560d94485917b2a2a01d49e0889d1d710d96151832981624e4c7d842ef852e08cc03793030606016c028802301620ab4177822b1f423ebc7cc930703a212c419487eb00c60d947d2804d0fc11fae258805b004600dc01f8fa50fc3))) (q (ReplayFast.packedGroup 6 0xfc21d90750dae01c4324868c843300dc7d383c3043a3e7403b81051f5600dc7d3805d003202c410c842d2a3a030c21583331f45086601b8fa7099a3ea40388223085e192410c4223803200547cd828f1d32014410980371f4e13347d480710efa1fa411481051f563ec436492f504b2030410e8f9d0d821a142a48553224508760828fab042600dc7d38019002a3e6c1478e99045201448f895710c922214a708fa91f621a1c36486c0842f00fc21d8064820b00dc7d38e99003200547cd8229020a192493b8fa5007e085c406875f00c1085e01b8fa709920414324842d076a40c410b8fa91f6202c402e8223043a54747ce86871f5e084c228847309fa502c369823d1f5a05c42fc8f96847b156c2f9905e846705b47cb4105842e3ea47d880371f4e1324058805d04460874a8e8f9d0d0e00547cd81cb042600641478e990452008c9ed87b30f764d0440587e904821afc1a586c709fa11cc2298575023a0412111c2171f5201c410c8019002a3e6c14782171f5201c474c8051042600dc7d382290c9249dc52e8fa48433084c00c80151f360a3c74c822900a2086210ecfa302f205f47c98fad0ac2509210bc0371f4e53843248015006e3e9c00c82171f460f2c26482131f360a3c94992a30a6e4cbc7c9855b0e81085e01b8fa707961324109805d003200547cd80b12a3a3e7493894e10c924c942aa91131f2605ec7d64213a7323ec201bc223004602c410e80370606084c7c9810f0aa204443f08fac842708740b68216806f00547cd80371f56187474c801904520a3c10987bb0fd208747d8853d086e3e9495a8f990b1e3e5c0888f9302f63eb4a8d9288843b00547cd861d00320a3c74c8229004602c410e82330a6e043c1819144846708cc111c4bb09823ea41118fac8467006400a8f9b051e1edc7d84223806e3eac2658e99044610dc96088bf09f5088e00c80151f360a3c74c82290ff63ec210ecfb1043a192474c8019002a3e6c7c980371f560a3c11480b10ff6130c3db801723e214ec7ce8fad099654742b0421d803200547cd828f1d3208a40288fb10c9e130c0998219a7a24bea01bc019002a1faa014d1df1f61005600c8e99002a0a2c15382ab1f623e747d180291f5612e436482191f4e10e401b8f991012087432486c2843b00640148faf055a3e84397867f0d021a9436f421980523eac00a82a71f3a3ec40608e991f5e41c43308fa529c20b2c7d4403780de014401e822b04b60714032875b0ec64d343e9950726c6009415f83770d6a216a014cfaf002a0a9c7ce8fb1003200a47d38661276251b4a7083cf1f521a6c34380370c5e1c7c3288fa0806f3e741568e991f320a041158218805300541538f9d00de0aac7d18fb10516006474c8051098608740148fa91e1a0f1424292730d0a415c2028815009a1dec7cc87c72a0d00a600a82a71f3a3ec4343821d006e130c1558fa3018202cc00c82ad0052088c7cc87c10f920e7436393cd1f2d088e31d862f1ef619fa014c05b1d32008c1158f991f420744317831b0051087674c8fa5086e00dc00a82a71f3a0064156821d0c5e4c347cc421d9d3200541538f9d05563e8c17782179f2e077608a8fa0806f00547d884c3054e3e7403782ab1f460a2c06080b300b6006474c86490cbe196c10b81dd1f5208747d2803f076e10dc01b94a0843b027481f8f0c83bb3ec47ce806f055a3a64221868707761a6c01b8b5f086e3e940ee8f990502086612d8b1a83bb008c0148fa0806f19242618e9900a2008c1158f991f4200a47d28437083a4ce4089933b02f23e4a014c2f92479005602d80191d32014405880151f564cc47d48071006e3e9c01484bb077608ac7d78f991f423ec4ab7931d0e9e0c64189831b0526192432d8fa31f261bf40bc933b2672107421088b1086e14dc7d68fa525821cbc4674037802a3eac02d80b10992030c0168faf0cc251b2014c0151f56016c058844300523eb4265906501863e747d88687006e132c74c84ff2582242201bcfaf0da61a5c48c402980323ec48fa8293077612ec0388e9900a2008c058933b267200a4458892f084100a61498e9900a252b43ad8649270100567d780191d3208747d384b5005219247d882930d92005401b822b1f32202436140379d320df401b8007007e00f444a8fa51f321ffc31d81d10fa607e412c82c0802b1b2425a8e9908721d6c3b287f7104e0052014c21d1f4e00641568e992ade3e6401e822b06fa1d8c3e992211f610096146890280333e7c7d78019004a3e6c151821c804b00a47d592671f623e7c0ee80251f3a0a5474c8051044601bc99d87b50a5208647d0801900ba02c41198fa900f2030c1528fa3060e486a119cf9f03ba00947ce82951d320144111806f0efa1fa48634223843200947ce81cb1f423e7c00c805d03ba02c40509265054a0e8c06182dd05aa01e47d886c704b23ea4343823c843300947ce81cb052a3a647d08f9f0032077402880c1096213442668fad1f523ec410c811302f63e4a10cc68700de1df43bd87e90f8e1afc3e686c704b20b62012ce9904323e841138f9900523eac7cf801900ba3ebc02880b12756009402283c109a2133436383a907463e947d68fa91f623e5c7d1843b00e20a740b7927e84333e7c00c805d03ba02c47d082232756086425884d1099a3e647d68fa91f62) (q (ReplayFast.packedGroup 6 0x3e7c0058015015a02c4861875b0ec64d343e980291f3a14fc01b8fa28053002c002810d1f4e03e49274007804a3e7c0028e99000e0972012c005002a02b4194400b800a0c0c0058f9b24ce47747c980151d323eaca9980cf1f2e22647cf400b860604347d380a123ba3e4c00a8e99000e3e649338fab019e3e7c861875b0f12040c29b93b11f5d001e00a80ad1f5e4f0c2e24005801600147cd8007001b47f48ee8f93002a02b474c821b04424bc47cc822b1f3e3ebc06780cb0cc23eac7cb8fa700562552003d1dd1f2600a41198029020a1d8c3e9875b0fee47747c981731f2a002c0028f9b000e00347cf80152a66026c18e832503863e9c0e28f99004a3e740ec835b29ee05a44794025a44e00920e2c0152a6602b405480a70046074410c8fa50f1e21aa0e1c01523ba3e4c0bd8fad02e63e54a7f94830cc5026e00a8029020a1d6c9a691dd1f2605cc7ca800b000a3e6c003800d1f3e02b474c80230162026c7ce80372591026eaac81b129f100de0e290cc8053002c0028f9b000e47747c98e9900a24bcc001803d203a3e641818212800f008c058806f00e201b47ce8fa91f2a07641ad94f711e64bbc351858b0e69001600591dd1f2600540568e99004602c400380291f32070c002875b0ec24d3498c87a5041e0c0c7d080371f3e43347ce809b07360e947cb816d03364c7c0a0806d06fd026e74c80b100523e640e18015015a002c00380050eb64c641078303269a00dc7cf90cd1f3a08448ee8f93013653e480f81731f2900a6003800b23ba3e4c01b8f9f00520e6c00287610ec6076c3d287d31f2e0afc0b68371033500160038e9900c20414000800483b70e947d04029806e3e7c003800b23ba3e4c00a8e99013600140b68f972a6604143ad87652632209c0ed80291f4d076e00a91dd1f2605b47cb953302f63eb40b98f95000e02bc05480a71d32008ca4181db042a3e94913864c842b01341e1803503824a5410885590c924fca0edc01523ba3e4c0b68f972a6605ec7d68e99087650747d24105802a47747c9816d1f2e54cc0bd8fad1d3232e40338fa5110650747d34005806e3e7c00391dd1f2600540578e9900a2216c99d92f318061d6c3da80050a6e019c10884170c9210c47d3409ba3ba3e4c74c806f00da026c7ce8f950c1a4c2a01bc007001647747c980151d32032c7cb816d26163e8418183a3001a01bc03691e6801b47747c9801501963e5c0b680cf1f5602bc74c805110b64bcc3ad8003007e019c9948fa508724efa003c00b23ba3e4c00a80af1d32014411482271f3e3ebc7cc8fa1019e032c1d18fab1f2e05b401b885b26761d6c99c8cb9001a3e940038003203a4ca41028537112a4ee201bd1dd1f2600540658f9702da01bc03691ef006d003600a80af1d3232e40318fa5087218ec0268fa726fe158ca53400ba3ba3e4c00a80af1d3201447d18179001a3e7c0678fab00163e6c18392b51f5e04147cc400b801a3e7c0058fa31d32223c7cc803d002a1f3c8ee8f93019e3eac0bc805126a242c47d781db1f3a197c948875f274100360058e99001a08ac11482151f3207447cd400d9d3247747c98fa302f2003483e8f9a801b002c74c800d007a3e64109c1d1002a02b410d400da3ba3e4c7d181791d32014400692f281ff3a6401f8212801b002c7d191dd1f260054056806f000200347ce80ff1f32074c10a82130eb64c6410b874f1f35085e183820e842b00540568e990452086c7cd421380c23a6207fc00b23ba3e4c7d18e99045603fc7cd8307120103fe9be800ba3ba3e4c7d18179002a02a474c80230606084c7cd821700de01c40058f9d1f5207641118fa516c23e6410a8fab019e03fc7cf4215804601bc7ce81d900e23ea400a80a916c23e640368f9500160c0c8ee8f93015e135410a8f9f01a208743ad8789143e14dca538fa720ba3eb411ec5f10589087600a80af043903fe07f93092185088e10b800b00020c0c8ee8f9302f2005474c82231f3e033c7d5843b2afa018a111c21700da3e540388fa900de3e74005830323ba3e4c0bc80151d32008c05882232a663e5c1ce80ff26be1e440a087e70fc5088e11187f71f5e076400a80ad2afe0c8412042239d3210ec00a80af103a3ebcabf8fa10cb61c741898fb10dfa4ed42c984731dad085e18191dd1f2605e400a80ad1d32014442d933b0eb61e7c99c932b047a08541118f9f1f4a085c1158faf1f324f0cab782419f4e1924435423da3ba3e4c0bc80151d32014401180b11f5654cc0678f971f3e4c6c1ce901b1f2a4af40cd4223a3ba3e4c0bc8e9900a2005442d875b015e02a4053802309aa08547cf80d11f420c4c18d82191f32087651293ef1f4d08660e8923c842b199474c4213860647747c98fa302f200540578e9900a241f495a82291f323ebc7cf80cf1f56041601b885b267640743ad87b50006004465c8063042a3e9421c864924ea3e9a01bc015019e3eac8ee8f931d3201bc0058f9d01fe0f0494f8fa50ec232e200cc63b0cf9005601b8fa70426005426891f51f59005674c8019002a3e6c1148fb1020a3eac364828f04321d8c3e9902306da0b0210cc219020a3eac01b8fa71d32006400a8f9b0452085ca538fa48433084c01b8fa704323e4c0bd93f4843300dc4664213820a3eac10980371f4e006400a8f9b051e3a6411482191f4a) (ReplayFast.packedGroup 6 0x1340fc863b24290f3e7af906f217e03543c042efab5204fa030c0d5008203bc3bf87830f121dac03f825f237e2204868919328f647ca02fcf5f002e0bf418081f125c24b5407b8a21076a0bb40f680110a4e07cc837803b00be481421b91fb1e2e100490684730046521c877806101eb04448974061a0de035c0a188d501de484c3bf87ef05dd017e01d801714420ed417685550636540c1e5810f022247ec877920d031e44bc1f280d72426050c17780ef0f0a203a008d06f1ebe00ec00880f501e6050406a80d7217e521c877401184b23d7c01d87830f0a1dac3b0805f225e0044802807f0282052483f90ee802309647af827504f246fc8ea80110149017e3c287610f061dac12c8f5f00762304030900504ea09e48df91d50023005c02f8229242a464c978821f23e6485c3309205086e130c8fd8f17241a1a1c008817502fa05e48779213217e1544a80401180a20a343e483cf0f0a0044079481f80de0a3499d4815819e13fa401c08f0d5e282a21ed2b3100610f2404c8090c024bfa404c60112b51ffe190866e8bcf1a042f347fd8e2e0f0c600842c8ff7290c15e8b088ff334bc0278d2a8fa301349c642bf857e1f440d047eb9d0e23a458447e992c61544a4394e68fcf1bd437d90ae8b37038c9b84137826e166a3f2c0e502791f8e381850d0b6e20e2082c5b709b604123f0c5b709be0412178c563085613444dc842e820f041c17847dd82d645ba1f9c61907e51836a2a860c8f9f05ac83347cd8ce23bb2333c6710ccd116e22d90b88f9301bc8844741805e1d023e3c6f71f7d009e31280268f3b05d43ce47c3897623fa3e0c475267d1eee25a88b486471abc969431386460c4a3dbc2711e5d1ed613a92de866b16b419a47b38c323baa3d7c2cf2149019601c806484a7050c12947a78d523c4a0dec5a903791e462d087dc8f1f1a7ca2947778e2e30023acc69d293104fe0c3813e8ea703248a0474f8d523f823a2c70f12211d0600e898a8e3f16945fa46d787860f3429a46c189920efa35fcebd1e2912ae949820309551a3606294a2840f031410341c38b22070a332c17321d5198e13c80148cbf097c8764255849e068c12a80c11e7e10b2172c04b078a1244202409d898e0272155c2e52409088615582208b1718042c5465ba6a618b232cc3eb224114061cf85008ca316b4945464d855a135436846438c02026c4e895ae8c4f1694826461d8d5251ca306d26b01f517e638584170c02175e10286568ba306c41d945c58e1241222c9d2a724b9163e2ea87388b1712649594587a6ca051c84c45438a0a1c0c39189d9114a228c415883329d64acc2a18511008e156e0b693048ab31b24899453fa2961cbc89743d187a23b9a29ed53d0e4514a62838c130afd134e84e83b2893327443134489840a46aa229c5c91d4d095612a824f0c32030421644158bae10542cc859503121bcc3a044118186175420884158e664eca208c5990b2a04ec37986f71e1e276c3a094f90d350fcea4c869b0d4622021edc5a502623d521e8d2790e6a416414443cf80de1f0a1dfc5fb266d0ea62b48be486770ceca3243a58d5650f21d1c83d10a605442f243918d3e0e421c0c1e306010dfe171889686ef174c28d8a0886cb22344378654867b14143d34337896a2552199c16d03390cbe38a85cc86570cac5248367148d0cae1b6836914f10ca61b8836f17a90c961b8836b17910c6e02e8c22826f04dc09e818b0b290c6618c831b16d10c86a38842a863b0aaca1f431b96ca0c641f28b5a863310445b243158e2a1cf2189c18d05560e62177c4bd2a5d0b2e0248164858f01c4815423b8396513411d42c5a0921d6432a42a78d525832151c8f903e603e2150d471085d0a5e0f9873305e60a3ea6b82fe850324dc7848e0c84bb1a844f541a38066068c12a425b88be514212bc6751e9509067a391d508764742119c02f003a07e2115c1910ac1089e351824b050d088e26f86ca843b441439a421b840a0866772822c842f1a9c930421583ee52e2109cb850c062e02108c723057a4d82107c3fb041507761738339065d076e8fb91c306a643ca0ecc1f1297107461b783671505071603c84cf2aa1070e0c58bf882d30b3c1d6410d8d521abc27e41058892319486e4103819e4a1a07fc6b30d9503e6356864481a304b41b1827502bd00de37886f5049600dc4fa836281631bd43798eb701470bfc1eb90108137141481640378d46092c34c402b9dd252e2014c1f105fd009601a925307e63ada011c6af145900560638049012a49a49a1400d8546223c39682d48017129c35792a90b4612ba003c04b1e2d001635094988007001418180071f36000c9ba935c800b000c0028f9f05263ec2002c00326f200347d180071f3600148ee8f931d32077400a8023016207640058f9526ae00f47cc931d04de41b2006d3690005002e1ad955929ee4bbc2d291d6800f4edc001400580064f14001800526d23e8a002c00301460032001c015000a001c00192672a65001e0128f9f1d3208a40038f9a800700140148fa91f2e04347d391dd1f263a640058f9b00061d6c3c493192526538429b8649258e226a014c4bf1f61000e7cb800b1f3647747c98e99004a00540688f9f000a04347d3806101fe000c7d292770406192429b90f1253e226a005c00b002a02b49078e99004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43dc0a4907686f70dec8c18f7e90df13e4006880f901e334c26f8ce2901f136c2708cf480231e741a192d5029a4b5c37a856f29860bb437c86fb0f0a013418d880f03e6220c19a801119ca33dc26d800d09f20b3c0b486a90dba447433f401186864b54a6192e1101e07cc1eb81e3002231147b68cdc80231e741a192d529861e1497092d70df60bb40a6804d101e220c19a81f307ae078c293886f0e0a1c8c45688592a8a33bc26d8bfd0022064caea84f890df3144aa287030ac6312a407d4c3009a0d0c96a814d25ae0bb43c2886f101e220e01a80171105203ea61804d25ae1bec1a192d5066a0fdc4078bc106e22a1a441c95f006921bea618785009a4e72407c34325c216bc2b18f55035a3fc23cec7850f3a0f5ca6181e306864b5496b82ed136e4b840a6804d006a0fdc68e856f1a4a18b443288ab24b2313a3cec34325aa4b5c37d82ed136e4b840a694c3189e15bc6928cdb0f3a00d419a8ced0e0a078c40795cf1a3a20e61f39544901f0d0c96a92d70df63adc5428371177d1e7610781f703e201340248ced1a3a2efc75b83e7150a01f47ff478585d64b5a35ac0e71ea9136635a84d90d9503d635980f50d951e0e38b844d29021b6c36e8739072e4e2a3c0d00f29011b3e1ba904928ba4ba2344c1c50d25102e23b8890870725c420583828cc306444dc462180ea24322c6c4cd21fa4a4a2a7cd851b1e16dc6bc400fa2d2003c2a745598b1a133c76b454b80de01ac0388fec85770af415d8a328a47494c29a45218a1a3582233c7032a8d119637e83cf8a460f3a230c1af0b5605821e7c52100690d4e2ac911e868312e436484e885b7032c1d382da86631284a51431388ce0bd2183c0bf08d1092627b86de847f094c7f580a484771a8c31082490d2907a62f784f8831b092c9e5412b826a148c074412780da4daa080c18906b246d207bc0ab017e13fa07ac4750d1102463808ee280bf48dc8e28687245900562328410801b41bc00a92d5001a521c87780d700da0164970830105fa03dc0ea82ed00be47549a1954d111e40148df9193008205240e58055012203d41da8035009a47ec1db9205020215540874101831a06041d78f3c81eb035c03681e88123010402c825903e228841da87490ed601fa02fc2fd0602003496a92e101ee0054a4390ef00b241bc02f91f3012207c49788a2123260ed407a906f00763d7a07ac25901ae03bc8028275237e0d043ae93451ebd03be06b812a81230bf4006805f23e61bd437d830120de005496a948721de035c04890d1200a46fc020814904be4e6a02fc30120de005496a800d290e43bc06b806d052205d402f8091200a01040a4879d237e22048c98055242e03bc3bf87830f2a216ca56876b0246130c90680810aea472c902405f802a4b54006906f00be521c8778f5f115203d2006c01525aa41bc85f805301aa045c0068073018a0c1c8ea92e106020bf402480911d361be40ea82ed04b209d413f80b7237e43bc037828d02e63d7c189823b06a6464c02d862f0c92485c34a81270f161dd408084c3097e14dc90292932419049e9a08797047e049c3438575241a4aa45b0920523f6130c8c2431380760a348f992f12326072c9a2875b0eba4d34980936306d603ba183c00d002a4d0c180400d860241bc8028041022e42fc06a801525aa003412c82fd05da41fc877812b82924e6a006d06f200a010408b90bf01aa005496a812b23aa032c0069193030647cca3d878b260203bc0a490ef02fe0bba0c1c183074e0a941cc82e70e320cc2095d06f200a010485f92d50256074c440954b257e464c05e91f3060e0c4c877814901aa4ff498d4313802a0bbea3f82fc825740148378117002a4b548df812b029243bc83f80e505f904ae12f906f008242fc06a939a81230054024831301210186177815e802b0bf4176830103aa018489792e102824b548378f5f007600548f9816f079e198485f878101ee04fc2d2816700920c4c510807302b604fc46a92132a02155490284c10a6e3d7c095854b16c211848fd80c3086e0a2c367466182de035407793050efe0e743c491d528f6223c8c943cfa0de3d7c01d8059002e0f3a00ac06105fa0bb496a801508b7057c0b385a51e350056970830125e2464c8378f5f00760bf41768141062600548ea93450eba4c0407780d501ae42fc877950111aa4f8a1ecc1ad07650056024827928ee0254355801486274b5483780ad0156031c06291d5225e3d7c01d831302824b8417e86fb0dea45948c98c2b27da47ca189c0c5225e41bc7af803b018e475496a83d9217e521c87780d7028605ac07793050f0a0e6c1ce876123e64d14189919287b30314897906f1ebe00ec06391d5015602b40b6906f01aa4b5497082fd28fe43bc0a1930507360e741cc91f2879f05041e740b7a36a1f9405b85a308b62882030c11120de3d7c01d830125c2050496a90bf01aa01840d680ef21de1dfc3c287890f2a1d841ec919326ce4d148f9954923a90f6697890b123e650e48df4061a0de00ec0a080d501de1e143b087830ed61dfc02882fd0dea1bec18092e125aa055c802806b217a01fc040825900c219848ea91fb2a9a223c1ec91bf2252464a3c0d06f0076050487780d701de1e143b092e105fa0bb4180806300be19848fd8437240a155408781111fe602ac9f0466183aa) (q (ReplayFast.packedGroup 6 0x73441788652bfa337c1b48bec91b32364470c36906ce2f2a46ccbb506da32f2467cd43119b0d1433e95d28537339450d8cde803f007c967958b0536231666988bf86d22f8214dc01f2b160a6c362ccd9088f0da45f3429b8ac2100433c88b70536111666a836917c50a6e440868507d6487c91683db23461114223829b0e7648dc38b94fd2452193c9018ed30d8922de2c98cdc803f007c386958b21a1007e00f82a9117e562c12781df1dfa22dc1b58cd8916f0aa4200867921c61cdc1ed88b706d6335245fc36b19a522de1f5836b19b9007e15484010e6a1a8c871824f24fa1cdc00f8f55155a2aa45588aa707d60f6e91a922d0af243e2189c2f7021204aa015c01100561454098831321420f6a320c6810c811a2e6e1868b1bdd22d600883cf211a00d2443cdf3110e36b2459c01127ad0d8639d94810e7e1bd4378836103861a4a458c61f21211b7634e86dc913b1a8496947ada4d62ed222cc0110f5a280412383ce808b0044354808f050e0a2416482d10b6253c40b2862109da008c22c8457008a52e43a74045805e091c7ab40178c321a8c34d8881141900460228011068a005a231c437233d005e23180451d66005c971489b8c0e246a388c3430e21226608c8f6e90df11244a740598b6a26e2008ca03002201140dd886f11d900460088ef91362011400b8899136e01141a1870511da064c4ec85b500b20bf244cd029128d0046022834308c600441b588e0912b22b442c95c30f552226282837e815302a417f487385fe1bec75b486f8686011202ec0412851016602e80592ac91ee6a7180fa893310dc8a14463808a01640d6811687970fa430084991225042e174810a832b16cc39a40b9a6e6053c75840a98df614d202dc70110dd0116231833908c6005c02283471391011600b894712ea1c8438287b91f9e0f2c3dc8fcf017202a40ca801700b6251c3828723114a22ac43087bd111226ec43982ad002e241c05481e3008a492cac389bf207e270a439c01710e625d2444c1f30c821be4a6247b992ea1ee400b805b128e1c144ba872111060f2e39188a510c221cc00b897503c607cc4dd867f2b0e270c82a83ca91071aa436e486f8d6614f202dc017138e251c382872112ea02e4054805d00b621bc4dd89070d060b7415e8f2123d646247a985f703c612d410291852a8921be4ba801710de21cea5c83ca90df25d40f987b986da1ee241cc11529e10a2604786af0511202635685c68f0b1694764466b905e180446c453382e20672291d5b51d6d118e4ba801725aa0f2e1b3895e86bb44dca6443258c3226aa189c131064a285c189876e864b1bec1e7824d06c50986a43832d2a01084e37e835d21c5060e2ea8310826f403c39d40b3820a02cc96b82ed0df61e14a618343026e14d402680351fae51da09bc137020a158c96b856d0ade1be41a1878529864b5439985ad0b4214cc31f81f900420bc48ba834325c2530c31786f90c7e078c37a873b257e166c09e811717e6064c36e84f90d2a076c5b18b5d0305076e1bd8f8b208a48ea0c1c1830e021c145904183830620240ed8b8f123e098458b41db93b2551c2db8b7a83072e041098b831d5a2e1a09bc1050166158c96b86f50ade0bb437c86fb06864b84a6192d5026e4bc42cd813d030614d439983b307160e340db80c31f761a0c340926d084a26aa0c1c04d0c7651da09bd2d70dea1cea082c0b30ac64b5c2b782ed0df61e14a61834325aa07c40f98035066a041436b83cb0b5e060c0b48683026d060e39983430df24b84a6192f10b3604f41d981b71d361a4c0a6959e827b060c08b413786864b5496b82ed01661e14a6181f1006a041436b85af0b4204f400883250759041696b86fb05da530c1a181f300221bd42b786f925aa19ac082954d04f204dc231907f074e076a231c34325ae1bd417692e10ac6045c9b8873a826f16bc768410586864b5c37d86f50df215bc05994c303e619ac97091750c5e0bb43c281f10ac615b496a94d1036e06b45f9873b0df600d419a8e9b03261be408286a30d261a542318958820b1bec01a833503c61bd40a6959f0a460f5c5b081370e7216d408288090c5a217c433883b10b217945c68b7716ce43745bf410597222e645be8b63170e04145b7480997122d6c5b48b8116f2136c883466b8d0619fc88e816881674b5c37a856f0df21bec1a192e125aa00b4059806905e245940b1874d2b4219aa3f3c04d28ed1e761b4836b1495164e1b48bea864b55340ed414d85521f9a008c56d25ae1bec00885350b42158c75b879d06864b540a6856f05da1e14a61859303ee573c441832510122a0c1b88bbc901320245408371177520263818723114a20f437c86fb0fc64934206844307a90c961928a8e8b274b5c37d80110a6a16842b1820b0f3a15bca6181e305c20d0c97092d510de164c26a88391a5a31546728cf71a22346c1f3870b0a1a041431688091a6a217c698883b0eb2110c926483990e620e468a91071a1520e64448c4b19d21c1441c48898e06441c41c8cea90e7335c8838cd88b270d0c96a92d70df6004475b82ed0a6a168409e856304161e742b794c303c621cc4448a7b19ae33642db8581028e164a444c5350b42158c1058eb725aa003426d8a7d19d233ac2db87e30b02164c21a814320d521ce6968ce519ee2a3c26d83e710e6) (ReplayFast.packedGroup 6 0x5c1a683db8e2a18643ac856124f6225488e434d86a20d341b381e88703004434e86db0dba56249d9869328621bc439d435183d20c261b38d4283d3005c66e8ce519b2335428383eb03d233844288cd483d3336466a81cd106222b4974925919be311438a86190eb2007e17388950df9005e00b801f19a60d9c69c89a90e1a0da41b589190e762f8455395d3071219f48958ea7023e1344a1989aa823f004439d838d026e0b342e84017802e007c79b840106a2047c0f48db70612376400889b50e1a0da41b38be71a7e0d14ae98ed90a06141418082fd1b8a19f494a81f10df20bb496c803483d3007c08f8381069e37044d68449002e0d4479b836706d6243469d8aa92ba619f40f484f907b636e21c0c11f002e007c1c0835083d30044197870d0b8e07a435843819b7e0d9c6a383450702241208fc017003e0d4479b8dbb1bd600446ea84491bda26f4386836906ce0dac5f58d4315620d14396873b18ee0e341c5811f1bd219ac197897c8cd737b427c8ddf07b7137c906411f8c0e1c2408f435199c2337466a8cd9069f5714617401f802e007c6d48db319a636bc6d28dab0a0e0a6e30183671a721cb4636870502b30dfc4b4411f8d66141c4998b4510f20d3c43d401f802e007c66a8db71b7e36ec6e1844902b236f438a83671a76277c63782e30e0a047c2868db51b8236dc6df84490e724d2c7d984f91b72137c3419242823f180c22487f110ba21d442194b706a2497a08ec11d023e4c520acc94f1b81007e00b801f02b20a6c38a83db1bba0d9c69f89df0ab7111463943db802e007c0ac829b06ce0f6c38a855b0af7570c617455b8e2a37e44ef844798f61116382865883d307a4806897d0156062c7e443db8a0e21446a3429b9baa37ac1b38d431bda37bc38a89df18ee1c1470b871506d62ac42248507023207a46ef84df2b863eda0f4c5ab036a05820accce119ba3364017c50710a1007e00f83eb005e37740278dd6805f141c48488511be1007e6ea8deb1bde37b44378de8802f005c00f802f02b2246c0f48017003e00bc48b815883d3005c00f802f080207a41f5829b10ce376a14dc017003e00bc46681e907d6005c00f802f110e007c00b802f03d20fac46c86a302b210041b3836b1522171c27c8d410cfa23b20f4c159002e007c01788ce82b3005c00f802f11fe334a017c70d1d4e18641ee818b2a261bf200fc57b120e19e400b813f08020a6c00f8dc11b760d9c1b588f3155216ac0ac84f91b72137c91890d7211e452c1f680d50ab5007e00f83eb005e375c6fa88c52b5e1b8c32c402f87d657f443288ab118a4ba46ee401f8536111c3624017803e1bcc37b86fb07b622540178ea729320fcc2b08939002e1a8c95f947120f213443a2402f87b6247c1ed88ff122e007c1ed8895005e23fc28188cf07d607a46f9866b0a5507a646688ff03d22442017c3db003e2254222958b005d24461b38d3e805f4b3c75392bf0a8e00bc58e48ff99ba244466a43db87b615ee341857a916f3b04801457ba2ce1ecc93d83f287b7007c28183db1b66334c6d588ff1b590f6e33c801f05360f6c6db8dbb1b8636f447988950af50f6e00f86f707b61ccc34988958de6156439c4447912a37521edc01f0536140c200867906d20f6c39a86a3116e2fb41f5844721f10f6e1b38d43069b352c50d8d448537337414d8cd4803f007c399834d07b61864a4c927b10310f6e1a683db123f334c48dc67d2ba624661b391ae87b70d341ed8cd5122f19f4ae9890d86ce46a21edc90d07d60f6c4438dda87b70d3448683eb08020f6c433cdd72bfa219c41892b31b8a159427c8dd309be260a1edc507003e0d3448683eb03d2110c0e6882910763d9c75341e987d6100433e83db03d217ac0e69231105e137c43295fd1bc124461f588e991d23362486c34d19ba233e1b388ce869b007c399834d0e2a1864a4c873b24f644721a6c34d120f36a46d98cd31b4a36ac6d6850711ff180438083671a721a3e97488a506fe193e3968c6c869b19e400f868f19aa36ec6de83671a7623fc93d8dbd1b820dac55485ab09f236e426f90ff24760d441a691cd244a0e24922924f0c9e46ca47fcdc31b6e15ee30087011b820dac55485ab09f236e426f924321fe15ec1a78f488d1f19e4200890d07d643e447f89070a0e0fac347490d9baa337444acde91bda37bc1b58ab10b56377c26f910725d2372438b8894920f37ec50d8df28d1f0a6c08d868f088e2acc2d584f91bc223b626f9230888f1804afe844710bd1a3e1f5868f11cb0d9c6a2468fabfa0d9c4328d4b11564ba2223c34f069a1d4490f87010e120e2463e401f803e49ec3478a1108d20f4c40c8447120d206638686fd141a445c9674447888e562c5f1836d119a34ea223c81919b2562c2234819888623b440c890a910f23946f9481987d6141cac588d91daa073408d882f1052219440c883b2bfa221c23e857d1566378426a85b50f0d242eac5859291db23b466e490987d62392347c68f120f334c1b48903ab162f82347c01f24f61a3c34191668d1f007c3478dd5120336dc47fcddd1436375a347c68f19aa23ce1b487350d462f8a347c68f0cf2100436283eb21f247141a888ed87d623a666f88e5abfa23166c088668d8b562c45b468f8d1e1cd200fc01f2b162314222d58b0d8a24e445b844507d6))) (q (ReplayFast.packedGroup 6 0x259c45b8c6d154e1c140da87870e461354455875502b1174600f85d1084a007c1b386c59a7222dc6a5466b86ce352232ac9711bf1109600f82870849114e6a18367003d109600b801f06ce350c6d58def1bda1cb463b8705084a377c391836b115622b4558875510b2169411187ab121616d46f589b90d6637a2212c01f06ce350c6f68def002e17243968c770e0a007c39188ab06d61d5455881b50f0e13540acc34309a5007e00b842503d210940ac801f19aa33742008cd307d61c3459383452ba61cb439d8675188a337c102912b2319007e66e842502b2005c229801f19a5114e66a8cbd08a6336c7538ec110a616d42e9900119ae29ec28285a510a2538c67045658a0a2142212c15919ba005c67184250022258466a856519a6168c386834506461cec5da8ea70baa403c0db83b306e2031c9738a7a8acb114c66d844787d6534c42995c50f55109600f8ce319ba056466a80170802334c21284f919b6137c1f58982884b334c1f585c90aca335c04d882f10ca57f44dc8cde83d31a9c969415999ca337400b81e902b210943968c44884b0c8c44e8bb5088e33820f4ccbd0caa056666e8ce519aa22dc669401783d2005c0ac866b084a1e72347c6f50df20bac39d92bf204119ae5da942f0d1d07a600b815903d20d0c00895a1059e1a9c0b495d5036e403c27686de884b005ca1781588747023c4ce816508863c12168cec90d4e0e0416886df090e1d6433f42d180220b4433f89b90ac21d6481f84cf228d0e063538381090e1b6a1a8c6191fed056600b8351002e05640f483a30cd61c3439d838d084a1e72335cbb50cd61a3e1b88a7a8cd71c3439d838d084b16c40d692d72a2605821d1c01702b207a41d1836b068a574c935870d11c615a433e80110e5a1cec89582fd06021bec37c859b03e230ec09e83b3036e403c212911c87471abc9308cdb19b249ac53d856919ae051e2db83a32b1e20b4414814714450e8e0a583a31eb519568d8836d0f59056600b815906a3335419fc36906d62f8c9358aa882b307a400b833f06a205641e8c36906d62fc49358ab882b3005c0f4833f06a20da41b5815917ce49ac5564159802e1cb4283836b06d20f4432787050caa05645f746558e0a0dac9358ab502b3180c0ac464f974249ac53243d18a0e0dac350926914ca1c1439188a5107a0dfc3008ab3293222bc4dc435199ca3364283835107a23382223cebf164d0f463968c450e0a551c0f194c286a31cb462287050d4249a49308a7b19b64bac3918151114a276443094c30b6a078c4dc94ed19bd0cfe00b8cdd050f0da41b58beb24d62ac212bc6af011e0a1a0f4c01703d2024647086af012107a600b801f997a007c357836d176902461b3836b24d22a4200fccbd24d246c200bc01701221c3400f81e904ae36bc6d48cd31b4a36ac19f89df18d90cfe283833f0d1e36b219fc3510e120f4475342578122005c00f81e91e6e0cfc6db8cd51b7636fc396801108921c345a989ad18de095c281850d1b6a1ddc3c080ad22ca111c6de89b90cea172e2a6866c888f08141a2919084af004422489ad0c9e095a19fc091002e007c0f48f370e1a100433589df0022111c19f8dd90c061c345ab89b507d631cc3478dd70b960814afe85030a0a217c8398dc5109e46743bb87810caa02b434390af22fd0cfe1f5834f16be1b1463d833f071205a448281e717dd1b1628385cb1be21a3e33a95f28cd71c346ea8cdd1bd6141c224866b0c9e1cb463b466b868a3a92327c6070c9d07a6386869d2b121cec753838d07160d342ad958b1dce17342d984cb068a047a00fc01f03d234e22e6c0110b9a52ec4f6455b8552078444a90d0803f007c2ad42579b7a095c4dc86a90b6a2f8c2be89fb12b9193e17187092b8a51aa2adc5d119a9007e04880170612007c2238911069e0d9c6a3444799b20d3c670401f87d61c3434e83db0e763a9c0c8834d05520e64474801f118a244200fd5af0bfe007c3494309861233721a6d45111624082048c017012236a46d98cd31b4a36ac28381e91a720d441a689b907b61cb46d78c6d0e0a0f46301875110be561c0f1836917c21aa416783d086a30b8c327434d9b6636b43808dab0c02141c34741e986ce334a048c01703d202441a8834d0e2a26e42b0872d071611142238db70ab63772223c0110ac20e2c1c689b90b6a1cb42238dbf135a370c63784490c060b8c382946b0a1a36d43bb878125860da45f186a91dce03243d393170509111e37f872d0e2a15ec22344458d3a18643ac910b24f619ac234434d86a224041a884450d8a0da41a68be28d8b1b1437fcdf90c06141c1f589710af6217c37f87190ea20b8c63e46c58a0e214450d8df0888b0044ac484450d8a14346da87770f020b4c371c67f0db91b163968c6f05c6370c6de8601191a1fc443294ed0cfe2d4c81c81e717c5111639683eb0a0e11146fa8c7d0b9718041718709229111163968a1b088a31e21a8cdd51b7637bc28383511bd611243628de913721cb42da8c770afa172c41f46c58a0e37bc30387010e5a056463b43518e5a0d4438a861913721d642b0909124f60e2c335c0331d9d0d461b48beb069b19fc81c409183d224440f48351069a174404889b90b6a0d9c6178d4681230fac1b38d4b1a8e02446a2438388920e0a1a6c1e9069a17461b38d3a869b) (q (ReplayFast.packedGroup 6 0x70c39c44538d4e49a452582d1156910462b981fb8ae207ea206c87710d907ee00f801703f6350c10b8d3907d6159c69e85d10b1620a46a2883b0e2a26e42b0844d29aa16d41c98d3f21ba11146a341fb881a07ec00f841103d100de6ee8655049600dc223c34d0e7110561b68bf08823085c2b3836f15562a9c3818658881b07ec00f801706ef16ac09094e3004d07ee07a801f0b563b24048401f803e34ec00b92dd1b8236ec6e1801712d631bca5c868316a61c140f18eaf0e4a08446de860303f61ecc6df434986de2aa214dd0551a8d089e17483971faa23ba0eec61f1f89007e00f81bda5ba005a00fc349003e005c0de81dd18ad06f600b8349044e0ba414d8d4b037a007c3828723114a218441e83771e02351a1bbc2e904ba1c5c1bb8a171a7e046428395c30afd0d2611381e9044e007c00b836f069207745324349844e005c174825d053606f400f87170e0a0d242d184110496285ca5c8fe903c6496c74f88c88693089c1a481bc8537350c11380f483bb0e4c0ee41bd844e10343628227082a103427c8401053622dc0de422788a616c42d584eb08a616c42d584470d8a007c00b85b1116e0db44d48be105d2056c7348dae82b700440ec82e9142e056c0968227116607b47e28f8888a7105400b860d082a100427c84470d8a114c14d44eb880213e414d4453802e22dc2298f431b5d114e45b836d1205111e6f78ded1a8600be6ef802f1b5510562b3801f803e15ca12dc19903c3426447b8854803f105412d801f0b5210540f0840c882b007c2d5857288231c8c4528f031a8e0dbc55a440d81ea350a00fc01f0ae500be26f857716b5007e017801f06934a2c12ed1ad15220dc45e5401f805e007c0f0825b9a7a0dbc55541e183c2352c0f4c36f1571078638186591a7206f61b78aa6805f007c00b802f023f4a2ca2a8026805f005c01787db29a900be00f811f1b8a34f46d3802f1b9a1cd4351836d17c9047e0088017003e0ba48b5873504ca06f4358811f0e2a0cbc22681a723ae030a08fc11f1b6636bc6d68f03138106f600b82e90d46047c69c836d17c1047e1f5809b105e219432d401f9bde350c6e4801f01eb0dbc558401f803e36ac945809186da2faa00fc0170e0637b44de8735297a20fc43c836d17d607643518deb003e37542e48458803f437422485b5126626e46f4401781ea1cb400880170122007c07a870d0b1e456c1a48137015606dc7c6401f802e02440f4801e802b0044353958908be096c00a811f082a09141aa92d10821047e353845f04b609740f086f105521cea00fc091003e005c08f81bd06d62aa20dec5a506d21cd43548be2823f005c8b081bd023e03d400f840d06d62ae45538aab156a1cb4282809b0e06180c532882905c61d42206c36b156106f608f80f50122005cac49161002a06f42b943f3a93218641d4d2930cdd06f600895890b921cfc0de84f7201d047e00880f50122005c2d2811f0a361c5c2e9859d0eee26e462f8fc912c606c40898f8c823f005c04880f50752007c1f9811f06d22fc45f08bef17ca1cb41f586030a0a1c0c5d082e32b550fce3c2859287531694a7140f5803e03d419fc36706d62a4200ac011018202bc05f8014850f1c5c3f4411f802e1e1404840f58122005c2d2801f1d922382048c01f023e0cfc00b811f0122168c945879d003d024608f80f50122515400b85a32516007c1b4828717de0d143968ba105c60ea430185050e161d44180885f03c6561a048c11f0122007a1e8c6010e0e1fb208fc0f5003e114c275811f1b8236946dc8f7107a216d41a285e310ae0dac3aa86ff1551047e275845301ea007c00b83d10b6a174c2ea8719068a0fcc32789a90e1a047c45f43f38b6a0fac7608835088e373c282809b10a220bc6fb88652b5e57f42ff95771be6103450683f31031111e7608853106a0fac2da870d088e16546e3882f0a0a219442895af2bfa378c2ff95771bc210349678a0d223a0fce2ac83f28e3337b46d58ddf09be0d242f1885706d61d5455886ff835a134a327c36b154d13ae2b880f488a7007c335845301ea007c00b83d10b9213aa2e8cd39013634f22cac09b0f56371a275c3671a7634e42238d4087a33a9c07a415987d6141476c8d4681eb007c07a815907a110961b38d4a836b180c1bf415981ea109400f8017036a05642ca85b50ba60da419f84eb0e5a42ec1b583690e46229445694d310b20f5c2f184d525720c8c3278bef17ca180c444459592ce0da419f85950e0a0c8c5d0459586d20dac39188a50646193c44e8bef0c060dfc282916117c913ae1918be8836b005c07a85c92b2e05640da81bd8376254a0dac011037a13ac807873e82b3005c00f80f50646238207ac425003e005c2e881591b8236946e181b51b720dac554872d0b4a31bc47987051b7e1c8c3018ee3114a22ac45688770eaa216407a87ab00b236f20dac1591b8637042128da50ba2007c00b85c90b3e259c63787050e4622ac3aa88a510ee23cc6df89b90c063b8c07a8dbc82b310040ac84f9036a0a6e6d98dfb0d16379c26f9118836b109400f801706d20dac45b8be1154e169439a86a31b5e0a6c28291611b4d056621281591b6237ec4f7865882b3005c2cf85c90ba2109400f836906d605646d98bf115721cd43518df90f0e167c42885030b2a453c7f341598b92) (ReplayFast.packedGroup 6 0x14d65eb836919910d865ec836919950cae195836106d60dc45d94519806600840fc45139cae53ac71e44eb88221bf21eec36f15010ea61b68bbe871319b433484d10c350d861b7832a869b1a9c75443498a3a20b219cc3d703c621ca0f4c3a9293103d6a38929c81231a741a6873a803f26e41a48560802f005c2b7801e80571a741b0402585a64b4200fc02b0712007c6a58025002e15b407a81e8803f007c048838881eb18741ee40919a86005c17492d529720ce40f18eaf18ae3514382871513721584392931d0bfe19bc28984d10641007e1c48091003e009400b80f507ba097207ad16b05d2009400b861d005252e44b581e303da10441b78eaf14ca2acc38287151d3e1c92048c0f501210f762d787b881eb009400b861d01e90e2600b802511b21874184434d8ab60d3214dc0911a85009600b80b3004a005c1c483dd1a8615bc6a58729114a218412e94b903c63abcac3829b1a890f7600b856f06de0f741c48025002e2ae455b8729114a21842b68aaf11c6097417480292972196c51c81ed07ae15dc208820b08ff137c55344258e2a083437e43dd804a03d21c4c02506110dde074820f00690d260c88f1107310cfe29a80a90a32145c0f881ed00690a1e2e98286861346c419f8cbc830702b494241598bb2030a058c38922e21d62017cf1b25de173c39e4025804a00ae0598016804b056496e801702b200ac012856d01f60c242b185af005e352c69e8d411a7e1c0c2db872313b222940c9883d181100ae0ac8025002e15b407d85af2b82158c0178d411a9634f469c8f73220e00ac69f402f82b200940488683082a005ca5c81e325aa15b407d85af1d5e04540b38049277a1ecc1b68bec804b05640128dfb002e02c46f64025802e05642b685630b5e00946a08d4b1a7a1c0c39188a5107a00bc04793df02ca2c4c69f402f9a72060c7b991071a7d009600b8159005e16bc0478165025a57040ec94b903da0092017c01702b2060c00b856d0ac600bc6d98de71bba374426f8f0b1e72112408c8a1d1bf100be00b856d005e02c639488a510c202c20c1c5af026223f40c1958b100d02c62d795c105d20764a5c80b1069207b4208402f805e37ba184c45f11f90996326850882b305642b7801682b3005c0ac85af04ca1bec1ee8f6f05f909960ac8265084a3392132c309002e16bc29a941d07ae1ca44528861009e196c341917511ca337a113c08f1629056600b85af003e158c13286f30dea14d417f82fd1ede27c408c82e50f6a1e440ac88d9002e16bc379853505ca1bd417f81e30de209fc34c8227016221944558729084905660ac8dee869f0be43f3426584ca1cf21a4c5af0a6a0bfc17e83c9252a01344f881f9011e1012132c96b002e16bc01b8399015a0992168c04d13e20c02132c5af0e6a1ce437986f50a6a0bfc17e937b13e1089e66e8ce510c633820d3c6f70df61ffa0c4c831034e030c0649492806f062479a401f8ada005e00b801f1efa00da0fdc139046652e20dec7770f0105666ef8dc90b02375201bc017003e00dc38b92aa806f15cc00b801f070e1c4200fc1bd03f6005c01b8d3b003e18341a4401f806e07ec6dc8017003e34ec6e18159114a20f46d2836f06da2aa45f186a904ca13acaef8db51b7e568c6db41fb802e007c01b8dbb1a760ddc1a44159a4b24ba4637847f1b7900de01b8159003e0b4400b943b0b4634fc0fd8d4316760d3c54882270e1a11346a0897904ba051c69e87770d12030a0acc017003e07ec01b8d4305a22cec1a7825d006e34e400b801f03f6350c16885691a7a13ac0ac434f8c1a0d3c31395de869f34e41f58d3f069e07346a3882f10a2219449a8bca85a300dc0fd8d4b1a86007c00b82e9116e34e43068855114a3c0c6a382d104b9215697492591a8a11fc62b485184960d3475346278d3a189a344c4f50d4e45ac1aa86de806f06f401b401180221a22310c0110c4104de008813688cb004423243cf80220f3a3c1c0110f05041600881048167004405941078022041a14bc011052d20d60088bf68547004415141c580220712418c01114310836008820c905b00447bb48198022309a3c0c0110f011fc60089330800f004400347ed802248f23f4c01116c1009600880248f5b00447dd47a7802223e23cec01112911e1e0089018859b004416647598022403a3a8c01121091c660088c3a8dff00447c446c58022268a32ac0111881193e0088f168c8f00447ef461f80222882179c01105e517560088f8c85eb004417a45a980223bfa2cec0110c8d0b0e00882c28b2b00444ac45938022554a2c7c0112a39162e00888c686ab00441aa4559802252aa0d3c011034d114e008926c888f004493740c38022030a01ac01100691046008925282b7092c2234037806e005c0fd860d03d2005c00f81fb006e183412e80170c1a03d412c836f05d239a4229403783f6104400f803704ba3b248b085b2806f005c00f8411117a056c2ac868b1bba07341b6882f10522fc4432883b006d15660ad841104ca0db445b8be084cb004400f8777002e45ac38b844d05d2099406186a906aa021414289a309ef057c1ad873a82b702440088411002e22f46ea85071b5637bc00f877722d61c5c22682e904ca030c764808502b637ac22489a312d6057c63b8119140e4962275d03304961be4378945106c6)))) (q (q (ReplayFast.packedGroup 6 0xf940c98d6f0906169460a497b8e4622b442c88ab0eaa229441581412566150c2db85b91e9a1694ad289731ed225fc4bd8d5b13ef27dc27086b7140526060a08d5f130a260469d8a231a9a16c4ad28a2d1ad5288e69d8981130a050426d8bfd1de6441c2dd85b91ac21694ad28d6b1446088a519c0fb11c7238c5ea4899998a0da45e942578e0a11bc12b88990e462294512c82b144a28c66b28d731a863da46aa4a259056218451089b70ba128866a688411a75095e3828723114a21dc4308d631ae2362432c85050c0625c4ac38d5306fe0f5c0f18cc704ae009a50fc08f13fd226639188a3114a226407d890b136a25f4661836917a1226639188a510ee220404786af1aca35cc28289fe8c8f0b8c8a4446f8e0a28846b88a1f1462350439188ab10e216bcad28d8f0c8e362c38a8fd7114a20f4ace8d5309f213745128d7d08de1434224925f11324832512c5af1fae145430a89e507fe0bc401a92ed13ad287e50f8d88944316bc51095a5144a28c61fc82de944b1c1439188ad10b222ac3aa88a5102e05044b98a2512fe353c4bd8d5b145b136427087d90d9617a42dd8a22944b16bc5fe8f730326059c03d848307ae0b7a4b9c97312ee352469c91a104461eac0b890ab14471adc9884a218e0a1c8c45688590b5e005c50f8d73121618746cb84e10fb217a488385b5032635fc0b389e505ca1e4250fc7050673551c19c8ee2943b1c145e78d6516922cfa1c1c3eb070528660f194b8942330146ba47e78a461f9a505c503213d28260f181f32b0e318a503c1eb1525280e2f492b7140305c498849fb83de0bfa4facb0d06d22c92291c5232b3a0fdc1d849ef86de28f24f6cdff09be38d24f5cce709be33f24f0c36712aa196467a49df946e0dc458649dd8c0e081420b865693b70d9c1b68b0a93a316c4ad249cba5e242c4a6449c98b3e3b224e3c36719fd008e284864f00451f9e18087e70a45271638289b50cb226f2144c28903ce2f3c32c8bcc85132cfc32c8b3c84cb099414449c380620d22311c623141d251e4a38af8938339b445b8e0a937f137424140ff9ac635ac6b38d3b09c203fa4dec36706da2eda4a1cbcd06d232fa02dce1900b638720acc5db02b10c16282870506092206aa386031dc6078c1eb8256905b0db43fec36717751f361b78ad288330dbc1b68a4e860b181c4f384170cae0c1420c470186de0d9c53042a386de0db4522402992860a8c07c86f900510e1e6cb86471ae5083e37d820e804b1a9c01240b1870e02c208fc5b1023d1b3e38086ce8f0f1ff41d0459d8b361672179c2f305bf567416f42db854a0b6a3a0c7cd0f0d199e33387868c2b00c43a0459b8c2a20b20a6c3570299145e18f859a866b145c19a425591020952162c709058926ee02892f2858f015c16342f79dde43a2068c2f701a1226e0b89462833f05c40cf42978e9a0a5a151c74d0545191e383889a8763191c180425784ae0ec44ce49838c4a26dc00b448f891e0f744c149b7a1be1b9476d49b593622f3c1b48cc093630db41b38bb8935b298c1b88b9e86530ca454d49a997a20dc454b497d8c0625f24d1cc4306d6298a4c5ca9b06d6331a4c1c48f19850bceace82f292fb14148208f0292f325e45ed8369199925e61b68367178925d65e78371152925b64b48a9306e22f324b4c36d06de29324b1c96317b6259e1b88aa092c70db41b78a5a92c30f947b481cd1c9d257e38187051e320d9c625495d929a1964287495b9a060d9c6b4494d929a32fc1b58a9292b3253c666836b1541255668283671ad51bce39188a510c23b8c4a88841123e0d9c6a641a78de6069a4a7c36f06ce2a2a4a6c36f06ce29f24a4cabb06de35324a3cac30cb22b4249bd235247e10dc7c7491b8e361be448d861e89d71c54275492f80522c4248fc3e907ce339a275c20d09d5246e213866e923314341bf420f841e187a48bc3971faa0c52290c5211abd215638187051912320445b8c928eb3215451a837116151766a4085d90eb11ad639986b50df92446094821d84fe087222cc5a52bd24ea40c9808b0bca16d422c490392062a1c1b78cc8921b03ec43a490b81f614d2484cd5506de2afa483caed06de3622481c36706d62a7245fc07b09050b7e4398eb703ee22fa13cc27905bd240626589b891ff365c1b78afa91fb1c0c3828c988bab0ba42ea48f98e0232a23d7cd150b6e342a30dc6a90c361eba47bc26f299117561aa826f1fd106c63bb81bd015606c42ea436186c20db41b38bc290a33f1c7dc8fc321b514d6428853491e70e5c88648cf8e02233a44ac55b112a2a72477c863146e23b61b68a3291d3239452c836d153d23961b7837117b104ae17b812a8203040417e48e386d2331a470c8e106da0d9c5ce48e198860da45cf48cf8e061c1464a48c78c360a0a462c715065e1bf42159174917f07bc20848b197420db462b48af81923a6a44ac37117ad221e38a946e90f35354017487590ea0d9c1b68bc690eb2f741b48cce90df1aac969486da2ea16a2433c51f08a5218e1b8836f161921561b58369146521461b3836d178119360db85d48c6b18d4326482d87ea458a403c04902cd1ffe51b8b2502362d0a3dcc5d329111e063568a308d132f4c1b88a988c9b14c437e462783924b9230dce9b050913b627a84ed018506fe05780bf037d156e1b6836f14ad) (q (ReplayFast.packedGroup 6 0xd9c41583dd03d6140a1eec1f3005252e41ee45038f9a0dbc4a48a3b0aee1374554448184ae0a6c0f9818904da2d443828723114a07cc41585210052199a14dc59d24c6062438282570e46229441588a306de0a6c28184811211140e4be865915790a6e12b870506de06241368723114a21843e583f9002d06262ce818903d616740d785ab02c20624a178c1d29e2095c136829b0e0a1c8c45188a5105a26d44be853485370ba401395e9297204b40fc80330a4a1c1439188ab10e20db458c8c35180a3bf4618418984ae1674136829b101206243828614831316742d5829b035e05847fe94931012046438282570e46229441e82e9297257a410a8129025a440404a84530f4e02b405794c729921cd40c486390c7a16d439b86fd28e2140c0ed836d0afe2f9a14dc2570b3a09b4419829b1082260c29a429b8b3a06bc419826d0e0a095c39188a51056009caf4836d0536302c4b08bfa906716740d785ab02c2524c41985ab280e20e2431c9e11a55210638281af0b5605844e3954703c620e617f86f505da21e2419c59d106306bc2d58161292652e40688910805307cc01447d98ab61c1439188a3114a0db41b7841912fa29423e5c36f15991f1e2c0924d220e046422184d506c609d425343f58d560bfc37c82ed05d619141fa83fd00691bce2708bb48c2b1c8c452882b06ce0db44da89bd105a3da45da45d789be15da2cec26d0b39174607d89c51215166e4ae890289032b6c7b48ab087ff0ba478f43f9a1be210455d43f78de6005a19cc6f5029a1cea182c615079e1dbc3ed846507a600d2136c56d04ae1c1439188a5107a09b4182829706de0db419588d714a2295417494b9255e0464a80936514a6168409583fe860b0a5c382872311561d5445288172b3a148c16f82f30b5e03ec7b7811507ae0fdc1fc84532b4a04bc0b3836700f60c14240836d08922ef2136c257067217442d6870506de166c5768ab10ab63b241368afa8ba30ce412b836f0e0a1c8c456885911561ef42cd8ab1157e241c4818a3d17fa3bcca5c839f0b6a078c92589b915ed0ce638283390ba2242c107d59d066a083c41c82fc8ba31c1412b85af2b3a0ce4485833f07ae1c8c452801706ce205c2e885d70d9a0d9c6958cef1a3a137413346cd8b5e4b54a0389f08baf0c04a5c89f11a5633bc03d89be8ba31c1412b85af0e46229443080171d92242c0138841137914863828723115621c41b78acf147614845638acf082e2aa2194c4df04cd0c166768cf5176e203c928426d89c2099e28085f684af1c1412b832904da099c2b68723114a20ac18289a90ba225d412e83711ed207ac5e645d18e4622944158a9515223da450345098ba21422182c7050e4607cc35683050c2219141eb85d71d6a199ea5c848e8baf143c35681f30c22191417481d903d6221a182c8ab10e21b3418245d190fe218c60288e4860b35e45088b4084cf175c194826d04ae199c13389a90e0a1c8c4518833115621c42e8825d060a23a2133c7050e46272413386cd1aea279c17094c48d9b07cc4558871114a20ac38285d100534acc1eb80288baf09b435294e90651148630385d688af180c43088972b0e0b84366426d84da1f1c12b87050e462294194889524c62892136c60304ae1c1439281e304da52e4195426d8e0a1c8c45287c70652498c415886108ae09b2133c2670a411f1e2b683288ddb180c8a4438783e60c02194c38704ae1c1439188a5065216722e8cd3b1ace277459f4329852e20f44d4829706560ca48b582e929724abc08c93650d12168409a83ff9fae114a14bc2970e9a07cc01494c51fae0ffc30f4387870e16763908572870f1c1412b82a7854e166c44a42a78b3a0a9c3908683002e167439188ad10b222ac43888a5107a166c6c48995153a0e1c4818d970b0e364c17494b903b2272c3ec8d7f0f8e16d42d089e5145216a22cec59b1ae50a9e39188ad10b2229441e859b1b122a742c382a71afd166e39188a510c2180c77188c907ae078c05494b90b5a0c24420894c8b072864ac3453d85c20bfa294d4eb02a24682284ca371546301454f446f8b36114c2ce44578a4e28c44d985d084db28846b2425784ae16ac0d787051ffa1c8c455875508ae09b4ad2880908de34f46bc8bd116820ae436884dd03d6353a237c1eb114a20ac95985ab02ce20f423794b92bd208548808f4d012a14a405680af0b6a20c2237c8d91ed2250a132c1e304c909b62b687050e46229441e87cb0b5606bc6af95a51ad6059c0b0807b023220244da8bcf297257a47da81e31ac214f4136850d0d0e160a22bc7050e46228c41988ab10e2229412b8ffd0b5606bc390856d08ae0584512801729e230744db8d730a6a085c18294b92bd204b46c981f9041a1a0c01985251189115e12b87050e462294430856d10ee35945108881004e26d212bc46f0e0a1c8c452882b107a095c3768d631ae235047b48d530b621414ad292b307ae28cc2d894f1074614244ce81ab1afa115c27f46ed84ae1c142378723115a216445187d511561d540a0898112f616c435595a50d6e023c4ff86ed0a0a429c4c48d3d1af213644fb46b78e4622b442c88ab0eaa050407d890d11b2136427086cb0da227d435b82b9124e24a4501497b8e0a11bc39188ab0eaa22b442c82571302229440b897b1a7a353c26d8bfd1ec2) (ReplayFast.packedGroup 6 0x1c8c45587bd06de23a447694b9040a078c10c425da97e086e011818904360974147c28f0655097643e83ff0ab5086e10d818900b6008c93585630646143c382890303a2141c170421b8312016c2b181d905d245ac38b942707f1008e01183dd06560f7412e80230312086c174916b0e0a1c8c4558871297214240fb81ef0e36184449e83490f39086e12e83dd0046062402d87050e4622ac3de89df22d61aac38b874111e652e422688e903c613b410d43dd8312159c02d802304ba0f744e887050d6e03fa1eec1eb01f509761ee81890ac6008c38289750e46229444a895104b90f760c4856707ba008c38283f512150f7601181890ac62872147d42f00b5008e02d802303eb07cc35782ff03ea1be49c341f583e61d3417f88350df207d2132c1cd07ae0a3a011c05b24c6062402d80230ac609941ee80230e0a1c8c45288ab105621c422089951b2e362448182e903b22d1c6028d9329721d2c0f68035062635fc00b83f72b1d110638283f5a1be005a1eecd650c061c143928a190a1d09960c4805b00460992170c72305c22292132c26507b90b8630182e084cb1c141fa826487f30c8c3bb871705d223cc2268957018613b404484a684cb2654132890287eb0c8c39188a50c060fd428382e1912e0b8478143f5953226341b5826519890f762b189870a1e099638b877711e611341ee40238b62570401181f307e9008e10e856300461c1410e94f10326099212bc72304ae22921d4c4e1002d099639188ad10b2229443b8881002e365c5028d88808b0f5c1324023a9e2064c382804503e607b40f8808f07521c8c7e688a5115a008c12b885909aa17a46c443f78e4622b442c88ab0eaa138426c85f70d9617a4149815111be237450143dd8d4e0d5427686de87531a9c39188a504ae36246bf8d650503141c50f425790ee220202dc1890ace016a07fc8e306ce0ea202dc1890e0a03fc92c88a500b6095c41e882b06de0d9c1b689690656235c17485630832196417b889514a652e428d81f7255e04d43d38a0e84af016c07f818901f6158c2e8856302824964452883d10561c141b3836d137a26c45df82f706522ef443a80d18b4a569202dc0ff24b2229440b870500b603441b381f306de0a0412b94b91299095e1b781f30652095ca5c9256850352e4542425783e60a5c30b94bf090229fa068c05b031203fc92c88a50ac60344382859b05d23c0c48440d18e0a096492c88a51056205c430836f04ae241c12b8acd1562136c1f2848301a214ba12bc3f90cb22aa2068c52b008201fc285939680b7062407f9259114a20ac382856300b61d340f9829b298a0d9c18094b90df203e41eb80d104ae073466c8d191a26099c26e8cea84af25544f5826719f9034637c80f90dea1bec3568b510eee1e1c08983390aba0a0c2ed835480b706242b180ff24b2229441e882b0e0a0d9c13680d100b6095c4ea8cef05d20764a5c81ed0e961bfa12bc25706ce0504140405b8ac6095c1b3814124b2229441e882b0e0a016c140c2f707ba22f47318b811cde0a042bb405b96d2387415e805a87bb0d9c431839f8652347212bcb711c8227b42bb40d186ce49644568859115621c43de88a510561c1412b80d11c2227545b48cef05d20764a5c845903c607b470486ff039a00c41a489cd1c32081492580170cae10d428040d1828249644568859114a20f441582f7073e1e147318d1513fa375417481d929722ff40f681930dfe03441a4439f8ac61c843c28b811a2a39aca5c82050802005c33f89cb07ca468a17bc5072b1e07347a884490afa011c06b8177286d095e2b19259115a216445587bd138e278c6ff8e3516e20ba40ec94b908b2078c0f689cb1c5e1bfc2248031069238f4102924b0e2e1ddc226839f200e1b1488a40ff8312095c07f82f707ba1c144b6832b12ea1c8c17488a5107a0bfc19582e922d607dc95781191ea21a2409a84530f4e3f121eec56303110bde38280ff01f606242b182570e4622944158817136a250c17b890d11b21adc1f284dd17aa120c13585f685ef158c4da88d92b4a0f942d281cd113103fe1fb82570e0a1c8c45288ad10b222ac3aa882b102e07cc12c87210a06110407f94b91316495c184805d23420f941ee40ff852e07cc07f850f22220bdc17481d9110d140ea5f894c88830a5c0f98617088252e44c584818e9e0c2403d8e32888307cc14b94b90a1d0fde0c482570e0a05042b181f305fe52e437c82eb0e4603e445288ab115a0f5c402875510b20a6c41588170513096414481cd1aa235f469f805d09b622fc3a7429b83e60bfc37c80f90602158c2d287b929b6301a144cd631a9a34ec77984db17fa11042418171007250a202ec9731ee6017212bc18904ae0a24485889485131c142b182892a8d095e12b81890e0a1c8c45288ad1056216414d8d89153a35542b18d651a860f945fe83dd82a214ba14dc7052a8e078c2b194b912b9095e0c48563028209643828723114a22b440b882b10b209b412b8d6484db1c8c45288610ac6561c0f194b907ed095e6c48d431aaa136c02ecbfd1de60f94241817100ba14ba10ec1af29e104a6a5c8129025a08720c4c3dd053606242ce826d04ae07ac20c87050e462294415836d06de25a48d68f6914a10f7614d818904da1f6412b429b831216741368257053612043828723114a))) (q (ReplayFast.packedGroup 6 0xba4095836f1e0229c2095c2e910c2282417f40eb8d5e287c14086e504ae318c64e836727be3142068cc5b19160d9c07595868147028c151405b8052158c107812a80531ca402d8023005231841b3836d189e52fc5d5402980b6008c01482a3297e097202ecc5b06de29a2014c8a510560a3c02d802301461ab40f994b900ba0d9c62482650052313414d8c4a80bb016c01180a303e6531437c80f907ae0baca5c8259028222b442c88ab0eaa2014452882b102e0a3c62c8c5b0512034402e428f80b6008c147829705450a3e01182970145097638089a280b7016c011825d051d0a8e15189ac851f0a3c1b782a794ce29c445b8a68851f316463188b718b5097602d85630257008c095870106de52e45358a7103c6119a095cf19054d016e011805b014703ec470405b8046016c1b380a304da45ac0ec82e92972078c0f6812b117a1bfc018834900461ca44528861105620f4ac388f904b904ae13682e922d60504182812a84db312462888b7188d09760a0802304da04a4642412b8e52215445288a310c220ac41e812918fe32144be8c80825304a464582f7193904a6ac3865901d7078ca5c8c488147008c02d959d0ac616bc19f83d70c3a1ca4452886112e2324c6508c85195a1c0c194405b98b2318c45b8c5b0ac63c6477183e718ad008e05180eb03d61c140948723114a20ac075805b0046159c2b6836d17fe303460b8f6917dd04a607580a303d6008c075856d1ad21c142b38d591aee1c8c3ab8d4681d7016c011896300b6008c07d89788147016c01189630146016c011812901460d9c02d8023004e03aa094c36d186503ae1b68bc48147008c02d8bdb12ce008c6ca805b004e25e202dc12903ea04a4357926100b6008c051894f0146008c094805b01d60dbc57c8ad115e20ba40ec916b0e0a1c8c452883d29a60f5ca5c81e303da3abc3928aff0bfe1c542328ae90f8e2b7c7e2879c81d70ba40ec916b0046028c094805b0ac64b54a5c833503da104401a811306ee04ac08c836f15e22b7c2c08ae88147008c094805b1b2a2a846c6899f1342266c382895905d22d2c39188a51156228c456886110561ef43ea8859014635a4a6983ef07c609740a880eb297217a44ec81e3096e1c9437586050e8e1d243ae8cb9045e08043ba88d302f60c3212ecd690a5a1ba450c8628814716b4051833e8253008c02d812904ba0d9c1b781f329722a2a12ec1290046016c3828723114a09741b7886115862be456883eb0c5a078ca5c894e84bb0dbc3828723114a2184561894f052e2be4174865b07ce2ad210cc727005104a6094805b004652fc4ac4129804635646ca80230e0a016c5508723114a21841b58ccd05d2196c1f38d4680b749ac01181290432016c3828723114a11841b38cf30262382c41588091c3615b47008ec5039904a610c88090432159c02d87050e46229410c802308c20d9c0d79493105615b409488311a1a026c69441298252340a10cc25d0d5a08642b1802300b61c1439188a510560a3c0f9829b297e0d9c1328d16851f52fc4ad425d8046097410c85631c02386c3828723114a25446d7425d8432008c02d870504ba19641b38d29117a27047ae826787ca005a12ec5630e0a1c8c45288611c7e256c2b189e929720ba40ec81e303da53b437f89c31c89086610c825d00b6008c3828723114a20aca5f802906ce343212ec2190046097470287050e4622944158e1b122636ba12ec21900461c1439188a51056196472c8f69002d086602d802304320a5c71b8e011c56097472484df0aee2dca12ec7412b4a39142d28e310fc6105c6df42198e0a1c8c4568859114a20f4430802304ba27a471b8e011c5638fc10c845912b50866718924d220e256c23a821884bb016c011861d04ce3854711825d16d5099e2d7959d067e0f5c30e870500b61c8c45288610046099c73c865b06ce0ba469042678b5e0cfc1eb805b00461c1439188a510c20d9c1948e8b1a660866174865a80b708642b380230432158c6b4805b1b3e267c4cd81410e0a363439188a5115622b43aa885904363564357808f0fbe1ba402281f51b29011643094d3008a18a210dc4df044646843d586d121560a4c5004219804635dc10c8d8d043a008c6bb82191b1a20240118d591aee08646c687051b2a15b432c8d688433008c02d8d9f133e266c0a087050e4622ac456875510b2086c6ac86af0431086e8d084df0f56088c0b886d10b720a4c988405b8046016c9358d5880b71c14011805b0ac635a439188a5105619646ca8d472b4a0f942d281cd1b05016e35480231aee171c35480230e0a3634391805b1ab20866047820f1ad2062628287de80b71c140118723114a20ac30e8d69116e00a46ca40238312159c10d805b0432008c382887f06de0aec2fb836d14aa13848d6421b8312159c02d8219004603ec486870506ce0db407f86f304cd016e10d81f500b5086e0c4821b051e158c287870507ea240a147c21b00b61abc10c8023051e498422088ff120e09744f7428f8436062401185630e0a1c8c45288610b061f2a10dc05b03120864382802304ae086c10e83671a563474599825d875215da10dc08f0b6245ac7e882e903b252e40f68717006a1fb4803899c84330864147805b03ea086a10cc18900b6008c10d825d13a245ac35387170e8223cc22684ed0e0a) (q (ReplayFast.packedGroup 6 0xa267988f2b086a3cb2140c2fd0a2e045a13fc40125161284acf4265a5e21c3ca3b80210e8a095e4dc84d1223908e611c843b0872466a11cc463234d08de01d8039000508d621d8437219d088e0268300843b3e147a286871f2108665be841717290736197842a8313490491c8687239104a690a8f63087647fa075c2ab01d63e047af411b9ec6485421c920881a353f475340b781a215c438883432b6206ec08d80b71571046e388838d06863acc177872d031215c4ad8811b02521c544dc85eb0e6a44ac1c48639060104a62b88343037656c43888129016e2b8a094c571068606ecad8871103123acc396838d05de046c0f5872d1d660d0c0948505039a29dc5478b03158a1c2c171860707ca56aa0e6c343016d04a67238e030d66105c26e92192416232c90b411b871a046c197812913f23444166868325f208e460d4129843214140e68a77151e2bf43858128839b3b6c0e6421995aa0dac683421595fa07361b58d2c823719e487981cd1c5a344472d8ae302363b6c5058e50839b24947238ee11d1106262b88b091d660dac69b40d181a215ca095c9010201047626d8e2681a31cb40684101902a263c1d940eba3f210d47ac40d19d66034409580eb155e2bbc5378acb15b22bcc54286070d661c1c1718505082e194a075c70d0e720d0cae98eb30e1a16d4a7f88cd02c61cec1c5838d02020ecc15680eb015e17744378189023a138423f418994ea2adc5708b01151a2b4c17185050c0e5732095c70d0e721c3475983432ba603440c481cd29fe23340b1873b06e60e2c1c6912b02020ecc08180eb015e1774006886f042a13746f08b5918ea04ac66d421596ce384c48e8c82839b329473f8e551bca348c71c82e30c0e1414ae195cc83130d0cae98eb30e1a3a9ca7f88cd02c61cec1c5838d02020ecc08180eb015e1774006886f06d6203a080c343036e0bf418081c5020104ae30386b3058903ae07582d882031bec37c82ed1fb6114a075ceb30686573cae586ad03e607d47a783311ff103461a195d31d6619cc00b80eb020203445378acb15b22bb4542870b0a0a04a630183e90c8d047644986d082032bec5708ee115a503ae1a1870d13720bf407586fb0df206dc02e84d1085600b409b40eb870a02dc1d940d18686574c339801709c2034442b87550da20ab44dc83b325120032068d5d30ce6005c27080590bc5017688e873a80b702cc1a1805b00ba37e474b8a2f01d603442b38e8509c20bf400682ed08de13e2075c34300b6017458380eb145e111c34086110e361bf4174836b1a6903ae02d80d1960e0d0c2b981bb2b621c4405bc30102024d0c49d405d80b637e45838e4b1d1a254442983e91d2e0d0c34191ff080201742b38e8509c248542f481530936402202ecdf91c963a341f48e610ae6244c930882f0d5e219461f862d03ce2e6202dc56f0686574c02d80170e5a016c33e85710e5615a41a192dd05fa0c0437d86f905da078c02e800d016e3a0c5828e5f172e3a2c7248d331e0e0fa44898e23105e20a4432883b126a414461e83231ce502de2708e531c6e39e4051c3e9114e244a02ec0f7021e045c4c780c109924594337405b8e5a016c55a92dd06d6338202dc6730ae215a41a1805b14e62bc45828adf15a228fc57f870b09c2105c21e83d707ca573c5618a5b0d564b4c15c8ae90da216dc44688370a81016e33985710ad20d0c96e82fd0602058c37d86f905da18ec0fb863903e618bc22987351e520ed402d800d00ba3a0c5158a27196e3a445cb8e49187a34cc78384d7040a388c827917d25a602dc0768237046a39cc08e90e680bb058c27084dd171a39f46518d211c2a081496980b721ce046c733405b89f240c424383d4808b0d94111402787ca105c21e40238046009c633802906de29ca014c027004617d401180a30052009c011805d03ea321a014c023004e328c0148c970ac6323c02e8c8700b632dc65580a30d5e1ca450f88a511561ba43aa80448053008c0138ca30e061c8c02e8c8700521abc047820f0312323a02ec023004e016c65b8ca318ce137c2fe405b804e008c7558023004e016c2b18c8f116e32ac63d83e50e8232c497488a5105607348b08c9e80b7009c0118c970e061c8c452882b18f6016c6478f691d55016e0138023192e31ec6518eab0e061c8c45688591156201426d8ef3220e16d464f89e513720f5c9238cb080532ebc07d836918a5009e01485670046009c02d80d10546017409480eb0e060862094cf1904323172068c05b004e00a401181af0b5605840b388090e5223844528215026220ac41e81eb29ba22c4068896f06da16d45d18ba721ba2ea2068cc5b18ba3da462c40278052159c06880290046009c631836f06da29c410e8bac804f03440148023004e498c1514027843a009c47040d180b600a401180d118c63214649836f06ce1c0c3948a7118a222940d78861105620f4af4812881a3016c011812b01a21c0c78c80eb86de29aa068c7231dc6229443080eb01a20dbc1f58a668257016c0148023035e16ac0b3812b12be171c013827f297104ae30187231dc61c9445281e310c252e4075836701a20fac62340eb98b2457462d405b8ada00a6011802900b607d4051405b8052008c051805b0e52229443080eb18c232841b395871432313a075c729114a218406880eb04ba) (ReplayFast.packedGroup 6 0x2a7a0d8c723004b229444a802511d106a66d083671a6902ce28780b3120505a66d0836f160d02d605a8a5e82c705a40b141a3a0621b6a0b4c36906da33420b1cbc906ce2f7a09ecda306ce34da09bc9bd128504ae1b78a5e825304a472183e507d2387a094c3e707d2380a08dd2490689040e2cf8a28820310644ba40bb86e202d61b68aa4816722dc4a6407785d2187c0d186f90c3e1174a2b402590c253b2008c96b02d24d2c008834302d20094059838700ed02cead081b080ef05a42b4802500220d0c0b481ad0166045ca7886830aaa13e40944069860207c438c40259d6600440d6834307660b640088343004a0ec4010803100d211bc180811704f20182034c011068600941808639022e198c0304025804a00441a183d8804b00940b482d900220d0c0d8402586860bf4a6180bb069e223c37c8025027a0c6202ece3507ca3842012c2ab0d06283433e401b87ce0fa46fe40118022159c0b4401182d215a4396811b00360174034816900220e241a183b3004a53840de84f5018a129a012c1690236006c02e802500d345ac8b98068804b00944dc405d859e006e008811b068605a400d805d00ee538405a830105fa1bd437c831b094e012430f84230d02458ca3b8089026d02d6264810080ef046c00d805d00220d0c0b4842706024b5417e86fb0df20bb4175831b0c3e114c0f880490d0604ac2138429094e15542a6811720fe165cab082550b81017603b807322d601a4acf816280370044059811b06860a6c00d830105fa223c9a1831b094e04f4a70401b803601cc03c916b00d2129c3a6937e802302cc08d834302d202d4008805d07660f8c012c0250bb1017605980b500220f740b4401180ba0d0c0b486812986004402681f703e2005c0ed80bb0351004605980b500ba1a0408d834302d20bf4176846f020600440d4c3b325120f8a008c0b3016a017434094c30686046c17e82ed08de0bac0fc86af0206005c0b486f50df2076c39d827f07660e2c19c81b700220f8a081c34305fa1bd434081a902061ce20d4c343057502ee6488814816b006c01680a7016a45ac034915b0e9a02ec3418407055501761a182fd0df61be40b4871b00b9058e8b580690d5e3d0208dc72d02d215a408d412988020aaa08dc28905a60d0c0b480b307ea1a04389830125aa0bf40b1954d0df20bb408d94e1063606a40f9942304e61a0409441a986864b540b182fd060205a418c81f10c3e1554211811703520b3208dd54d0e261a041c681f703e6114c143828f2846046c139c273089637c446d8c7a850f3244340878f1fc618fc2368733050d0e36200838c87eb0a24169834306020bf444783f522ea04f61a192d502d215542a6813d06290fd61a1830105fa05a4447868303ee07cc4b2891a8633324428c842c851302cc169834306024b5414486810c5e2fcc18c81f30eb1046e340811a85130d0c17e86f50df60a24893873a851305a41a182fd06020b4c059828903ee07cc16c891a851313e434184010511046e27c811a863313e4200801706320d9491843ef88a63fd43998fd685a71cb416943e385fa1bec37a934e841b1c6c106866e8637088c18d42d387c60b3e1698169059e0b640de429d853a0a548e743e38e5a0d0c1d981b702d244948ad81bc87bb0b4c0de43d591561ef4116837117da08145d043a9941e3f1443340b981723b2a001ca15284210dc7de8003075205148174349927a0d2401a43adabf641dc21b9080875340ec21b903c871b19fc27c82aa87131a9c39a84970dbd0e1625294e103b50dde1b28f8b244a435c79d91b286cb0d9426d84e116d90d965c784dd16cd05a60b4805a868b37ec6d984df1bcd0cc621582fb89a226e217bc5af0b6210020b4c1ad02d1016e059805a85df4a4c75d81da85c33bdc20241c78d42071a094c4f902510b16858905685030a047934235922a08d416242d9a2d601a2162cec71dbd0aee08d8016851304a400b41c78b5a12b20ddd2930d3502c681f90570cfd016e02d81c70376530c2b88169036e538c34e92db25ba1be434986950162553436f41c7838e530a140d18f0872464a139ca3906e22c3a12bd2931171071e7598257038d099634a869700f222ca12bc16922b205a41398345075a016c12b81ef03e618c431c92bf0d29095e395827300b619f430c8345075a06dc39692db0df6095c13285950d4607c446391870d32117430f427380b6553482b86830e5a4b6c44786f920ae1a6c896867c84c71a8c34a4239840a214202dc05b038f0d0c17e86f5038e06ee8ac816986860a041d740b1890e3f9202dc343016206ec1a1816905f6016c36a87350dea02c42b985eb0e7105a60588343037602c41a1827325c24b5417e82ed05761c442b940b1868602c418040b7a29a3f74131917c8163016c33b867506861cac0b492db28ee0d3c010842f016e0ecc1d681b7002e02c439c84cb01d502de02d867702d20d0c96e872b0e5a02dc11982bb0e7505a61a1805b059e57543548169036e4b6c0a68ec90c360a1424e8ee6831308e4144405b8686062402d42bba6e204f205bc88f25e20eb202dc0b700b5087632e8320837756c42b941898e4215cc38881bb050102de05b872122b20aea02fc21d00be10dc0c442bb816e0d0c390857305021c42155c1db002d0a6e2648814851f1fa41e281ef080d))))) (q (q (q (ReplayFast.packedGroup 6 0x6d4452426789022b1c2868ac884c733e445b8ce884b70c1c01140b38852005405982578e2a07a630c86a30d2a42c40f4423b95a62bec570897d1609085612b868283ff2dbc5c38b9317320e0c5ba41d19266103460241b786d62b4200ac0110029052e6888d351a5a341c2b28cf6820b2ce41b38b4e802b0054076c02305b101167468e8f1cf63a2465780451c3d02ce0828022802b004416c842901661a8c0db8ec904c6074400a814b0d0a233c11d80ed071a07fc467844a83ff110463f40ed86e6233c07681ff0e4622941b5821483ff07fc39188a30faa17141b58ace83ff0dac51d40ed919e096c13f925905c62294451882b0faa0c2c2e2830d214e07fc0998af71c32395c289904b0a0a3ad4076889707be183a131c73b0e7e1bc481a425b96e238f436780111ac908ee21481d1016606dc00a823b0296233c39188a504c6005a11dc14b19fe342c67782671d69052e02d8245298902ce0a580b3085206dc0e88459064608ec12d836b15c62c0c3218ac484b70dac57e423b86d62b520a5c429036e0744059845906460e2a059c42903a206dc22c80b302960c8c46784530719052e05988cf085207440db86a3036611640a583230e4622b442c88a30faa22ac3aa88a506d6085411d8afa842b3b0455e8215158108ee17190a7157e28f457688f515ee40dc10d42158c0222220a5c6a303660c8c171872311461f5485388ad10b222ac3aa836b14762aec5658acf11ce2b4c367821a816710a40e881b708b202cc191826c8167074421481b7119e11643918215016622945438ec1064629f2059c42903a206dc22c8215119e1c8c452832301660cf46858ec119d102ce33d80b30602052c0f8815502a243cc8048207226102ce1a180b2842b19ec5958d010476087c46d83430a1d06de0e8842904b60e0422c81b7042a0e442a2843706d62bac5218af515c62c0c53b85b70c020b8c1bf887b0fae20fc8a985c487232a3c68d8d111a4a051c68341b78852074412d838108b211740db83910736233c39188a5088e0dac231860109020dfc5378a6d08de29aa240c5070a0a2b5a231caef15ba11bc573444786d62b245348ac7088e2b3a1c8c39b119e1c8c452883d07220dac5728aed08de2b6a1c8ce351c5e2b348288e28836f240c4678723114a143c467848f04ba0d9c282837f0c0206da1c0c25b03a210a476485b3070219fc0f988b9091a0e4222ec25b03a2233c21484590cf6117439188a5115a20f442c8461073611fc233846288ff2a0c5428a8108df16dc2a144678a0e27ca231d2eb02960d0c17e87e521e5118667d8cf914fe161c67e445f99fe347468a8d0b150e14143d789d925d6050c2c0445d885211640e888cf12061c8c452850f08ba180475781e3091e141429e889688bb2a241b78cca88b307cc2f3425b80220b64008825a8883196422044538882112e32c836b14cd11061b58a68887b141c47d438d86d629c213fc36b1479091637c86f505760914810425b84b616140e880b284c7247c1c6425b8852184c13182450022531437a82ba83a310a4351960d0852074408282d883a310a414b843d020a1a8ca74825d119e096c4678723114a0744171827f06ce0dac54b8a9f0a1a23ea13fc36706d62a620e8c8cf04fe1c8c4568859114a20f40e8844114f2161c6614441919e1c8c455887106de2a0454485f9002d07460e88cc484ff233c39188a511461f5413f844106ce362c6b884478c022462220cd7d206e399213fccc706de2a1212dc27f08822cbc5928b2d04b628d2220c44106ce1ffc2c08b4088830d9c5a1427f96fe2cc45bb8b8b25d2143413f443d88520a5c0828902886f10dc64d8707196910de384870b1cb910b61b38b388853004419541999cf62bf40cc8d988847307c4f2441993ca307c88d821f1e4110460118162859b31ac6ce82cd1af50d366988c551a220b3620b8488817b0dbc52140918dba1b6c7998f3d019e54947e940338d3a024437890210d260b3439f84cf2122177401980bd049d0aae155867f06990aae34e80910de20aac810831705fd0e266c38d99169e2f7c6358d9d1af6334428681e707110ffe27c811b057a47b205cc11501710ff61b38d06808b1acc303804487f32ea41028c2084732e446538e8104722bd21fbcfd70a310f661ec8d6c860f44e44dc8561048a0c1a1facc6b1af6361c6d0870b0a1a1bb21f1c2890f650f7680a887902c10f661b78ad487a301dc17f43cb85c61bba03bc6a10b621be417680770d26023422f8b1485b30b64668836b15490ec635586f90c3e0ff4322438d90c22544afe8d00825304a4345438b9a62344467b8d2d0c86341a1c4c2e307a10df627c80ea86e336641b38d2c86d32c0c5718ad507962bf21a7c51f0c450b4e2e4893f0df61bd416943458c5655043008e9286370fac27943198de24082183c5cf07310b661b78367151d0b4e43c909e859f3c6c977818b0e7d0aae01086f105564ecc34a873f059b4afc154839900660c1a15dc73b287e1ce201ec03d06f90aae848869285370e5c2c7428f8a6a53b41b0427384e634aa144c71513720c7439d42878e2e4584048c0910e7109fe171860123d109ce67a86591a0904ae2e4859f020622d2080c8e912da225450d8100817702ec5ef80bb02550956829908308761262128c0bd04a23fa20dbcccb06d6) (q (ReplayFast.packedGroup 6 0x2c7c5998705037900ce00a8037009e0054017942f07b600cc34782aa809f00bc352804f298a07cc37a824506720a0c16482ba809f00bc3528015285e171c01980378052058a019c287006500be00a802f0e2a013c01b85b12b820234047820f044e059400e803105da039c41a86fd0c323b0c4014037802a00bc38a804f00ee00dc04680df020a02a407f8da31b0e35746cc8d911ada368426f844907d611f440d915c81ff04f415e8367035233dc6928d071a5a137c491915c8153186435180a881bf023401b8015005e1c5402780770ac656742d78257067e0f5c09e80df19a231ac6cc82e307e9037e1b381a919ee349468d87e11a2102ce5cd8b6f17222e1c5be87e1173101de2d581af2926058443c82ed05fe501c119404f806e013c0fa8162809f0054017871500ee184401b804f0166361c6ae8d911ada058c3568d4b01523d846d040b3806e005401787150c22013c03b808d0d5a02a41fe83670352078469240a98e2a0a24a4c927b0cdd023601b816280ef0bcc29182df05f218d2027c5ab0b8e572c1ee801d05da1ad2017c037002a00bc2d8804f011a36746c38cd118d6366430082e30e1201dc6b6850710ba452442183d70746058a046c08d015234dc65d8b9b1cee3a547268e8f206e1c242838601079502a62d895c102c6089c00e8031106a078c216837101520d9c69840a9857a53b443483670f7e492c62a408d841e058a017c037002a013c0178d9d1b0e33446358d5d1b32180438482e300ee35b428395ac80ef36646358cd105c6367438486011b0e26942b185af1af60e24286833f07ae4522017c04f006e0054017808d085a04f415e83fd06ce33dc6988d251a5a0fac03b408d82c656742d7833f07ae04f421682bd06ce33dc6988d251a5a01de26f89232bf900be01b80150b5606bc7fe816702c2058c0459407106a0bfc01886f5005d013e01b81630d5a53140f986f90c8100de00a8023006e16c4ae0807705fe013c14487b30d0618641d4821480ef16c4ae082ed044e01da027c015006e16c4ae0804f29e2089c00e8031022a1c62027c015004600dc027867b0b62570435083d104662c5404687b51166515c2458491070a005a027c015006e16c4ae080230d4206d40a081f50c260e941e8807703c61a4c1d48443119e1c8c45288ab107a1ef40278ef5015227d415c822d06c2081447040a99ad6363c6bc854f0a85013e4ed80ff10ea233c39188a5107a08441b683f9249a1ff201bc023002a013c38a8619051219bc93d89390ac2526415483990e6600da027c1b5002a050409b80a90166266439188a511461f54099821b047622dc6b38cc118b635840278eaf0c02081417183e107da07941bf830f01be26142869094847731646ab8d511a9a32fc171843c84372cf445b8b3e826722b442c88ab0eaa264411d8d9681670d9c059826d0e0a1c8c4528133037a0af42fb89eb12a2005a0decb2b0cb22ca2099c367073e33ba054c1410ac656742d788cf037a1c8c452886101520cfc1eb81331b36013c6cb4133915a2164455875504b6013c09989971aae086c6c5425b915a21644558755132208ee6aa8d891326086a054c53506c20a3c02781e307ae02a20dec563119e16bcace81bd067e0d9c1eb8723114a21843fc823b057a17dc4078d1f2bfa347211dcb33009e2cd209bc015004611640da8141047627d407f813710ea1ca47c188ab115a24a4493875510b2086a11dc02308b206d44ed80ff026e175c43a41bd81fe04dc1948874836b008c00a85c70ada161434f86a3136a14d445b813681db18743f3405b983a51da00ac01500b603b43bb915b037a0d0c055864c81db06d407641e199ee346c7b08ce4836b016c00a8717057652040da82a9207d06de34e86de836b016c00a87170576520415282a920ae1b8a02dc01100b503e620482fe816733d469588b71a09016e16c805b002a1c5c0118619051219bc4959057117202cc0da82a9073202ac16e80f90a92434207cc1f301f212443c041b5884e45dc30c8717062a155c507881903ee0ec2059c4272125016e16c80230656005422c856304ba496445289030a1e25441844059997e330432c8cc8802b0054214805913721584764819100b600441cc405b8d5202b416482a9118e0a1424e86de80b3016400882d880b30054214805b04fe06dc19180b300b223f439188a5114608ec1b5827280b30054214805b04fe06dc191825b01660164136836b054d0166011839b0e0a1c8c456885903c2098c1b581b500b222dc2828abc80b32aec56580590f55098e39188ad10b222ac3aa826304ce339c4f58cfd068646840c984d284cf1c8c45188a5116e25f467941e1915a2164455875503c20dac57688f511e2086c55f41e1915a2164452882b19fe34746858a870a5233ba0dbc0150852016c12d80b304fe008c1cd82c5068606dc0f0836b04ce29cc53587030e46115c45241e1860e313a0dbc02307360b141a187050e4622940f0836b04ce115c0db8af115be11bc57441e18e0a1c8c4568859114a20f4230846708fe4bac22b81511a42345c0f08d0c860f31246268c4b028e2982162c2c5194232745388c8b028e324a162c70508be0dac5768acd15b611bc572427f802a1c540f4842880b7444402d8023042b085416289d684b70054214801104b506d63828723128e) (ReplayFast.packedGroup 6 0x7e00f802f00520054a5c89cb03c6007c174804520aa1abca5f802324c200ac328805506c6046482a816906de2bf457a8ae3139e2baa015c6af24c252e4a5f82e922d609d4027802b00ab2a946bd8d871ada051c6c8402ba0aa151448b89b90bba132c26784a707b205a41b783d70055013e35785ad067e12ac341866c808b1c5400a94b91396011402c81d3009e1a841f94029803e00a4017cef7042e15ca015ced915f900a600f80290d5e49842b9801f0ca200a600a94b903c600a401780ba8053007c0f58573002a52e44e581e325aa007c1d285ad066a016433d8017085e074c3da8317009e0fec2c286a1095e071c1bd811501ee110c0fd8003005e00ac11c401f802a007c04c905500461c54174916b25aa52e4a6281e3139607b40f8808b1d921aa42b089b9089a245c7d98029002e17742d9808f015e12c40df84d10996149c275892f01261eb412a8ecf0312034c156826f033217fc02a81130a9618a411a886902da1efc1188237075a03cc3bf878910b6080444f408b802a007c04c905500460ba4a6294b903e2096405480bd0ae61c5405894b905d245ac1978917089a030c0dc854503c6005c0948321227e41ec04590130082053c077808c817b52e40f881ed05d253148b584eb0ada00c405e801709f20cc40ed40bd85d2531438a892e815300540548098816736641b78afc81630ba48b5893101f20f1c16140a985d253143414099803e1c5400a94b901321d042b089b9089a016422292ac813300544e5804500b2074c027805f8d061eca027c2e9009e3bea022c01513961c54174861103de1bf402282150f65011677d825124b500a635487370b99007e00a802905d245aca5c94c5003e1aa402280230152026405880170346076c7c388830baa09bc265805f126e39d473085b71d0902c6a5c82e9298a0114174916b216e220c2ea8ef10825026604c801481530054014801f008a008c35482e9298a15b405480170802068c094922901620bbc91640b183ae105c7388e211d2502a600a802901330ba4a62867e811b2bf45758ac515aa0c6c583404584960c640ad401f808a00541748029298a19ec04680230132007c00b836f06d102665cc81ff17361acc5ca408d85d25314a5c81d90496285c1ae8fe902720e540188931002e10bc045818d1296076a045c8af03b5011600a82e90052531433d94b903c615b40458023011a005c047801f008a0f9c1b78ac481230ffc3f59372811f02f45a7408d804602cc00f8045068a217c0b4836f109e2c2453b8c051605022ea5c81d905d253141258a170d460d747f48395027200c404682dd1296022a046c031050a231c457808b815e10cc00b90b703b5013e12881fa805300a405d402b95c63c2c575402991de0054a5c81e30052008c46794e3005616cc02782ad0e4622ac3de808e80570054011802901161a7446788ef2972026431781e325aa15b40158091072e0d6c04680b10dbe18dc79983c10bba4ecc93d80a88163233c01180990c5e078c23886270cfe18ec054c723115a21640548a9115362a6454b8a930b6e3bca054c00310a2508411483d4811b00a4011869d002a15b446788ef2972078c39188ab0f7a0db404686df055a023e11682a3040a23a2046c4d506de2954529910714a1022e82b8058809f1a7436e86df049213bc2f680b105361cfa014c04f0052016e01180ba803f008c6ce801f1b45013e00a94b9009e02ea02cc2e906c63fa40fd404f83c600be46781b0805300bc014869f032900be340869f0c26230c31f40298d3e53a4340869f0c2618fc8bc88b8803f368463581d11aba36842248d86802b00a400f83230052007c00a802f035a0d0ca61886f00b500be2088029113a007a014c01f22c200540178029009e15cc00a801f0b4a06bc1699493280e0bfa027c015003e169401780291d9246942b68515052e0cfc34190b72236016401a86d7009e008c4368683002e13e410f8077069a0d9c166407786ca086491d405981160b42014c411005215cc00a801f035e0b4c4a9949322020bfa01bc2eb13f500a600a801f0b4a538c16b871f0ada14543f38eb7022613e44f88029015a0e6401b8683002e446c1f1821f08320dda01bc015003e16943f38f6f025e538c8d2803705e61a041f7404f8d46577a01bc7150d3e52649498350803f005400f92d7035a530c01782eb183a53c49ee81f880670ea417f4029812a55e4014402fa5ae06b41a194c305da0ecc1d7845b009209e2014c04910e5007e00a802f285e013c01986a90242187401b802900b226e42b0801f03221ddc1cc80ad054a3c9202cc0591b3a361c6688c6b1aba36646b686010a0e1c2417195ac80b30d9c0a58cf71a0e346c6968d350e2e15ea01bc02f0066005430e804f285e091417f81e3006e01646c38d5d1b3224146b6405986ce33dc6838d1b120a34b201bc015006600bc12282ff03c650bc054804f0c3a00dc4cc807700b202347578d571d5e19646b3408d933235546c9899118c635fc4c98d65040a1c8c1718507114a22ac451837f10561ef43ea86090c1614b4295822f061e011c06a83e52c1501de10d8b46806f0054019802f048a0bfc0f1942f0152013c30e81210d5200dc1b3826d0e0a1c8c45288ab10c21ef403b8eaf0cb634041f58cf080ef349c68e924b055a243c280403786ce))) (q (ReplayFast.packedGroup 6 0x465485484c502e226ec1de822501a64a5402740ef8e1a3a9ca1f873a81d3000c38686a31d4e44d482a910b0e763dec33080b30b1d023e38687390e760d1c89595d30cfa18640f48325011e4eec19092d503be4afa073c5912121037e037944480bb017400140558e1e015202ec05d25ba338a02ec0110cd5008e0018347002e000c0088d3d16aa037c6e595d30cee373c15e92e118e20174102918105ae07cc94c8cd701320dd401140df800612a400b40c1887202f611b806281771bf494a80e50fd102e602b807109764cea05ac47b250221aa024c049280e07e2059c0ad01560e62058c4b308ea4e92054c3592a25028e3f781fc81371e243fb853b098241a413e4099aa4e0a9405582dc812309ec16b408f92724a4c192408da59e0c74753408b81824e7a044c0ab28fd01de056944280bf0db4587405d84424b3a02dd4fd0e7101668c784c1232901563398730804f136c013404f809a00d2022c1e7014500de08d8e87023a37ea015c5a5127e00aa019c56f000500be2b88002805700ac45a401b80360172015c07500f21662014c291073a0afa012c7210005008e74e915e803f05ec35f400392d6000a00ac0ab1e45000e00a916b05d2007c38b80031d66158c17e82ff139600a41b1835f025a0e5401281d9298a07b43f686ff0e9614740ee900728e2008c4ce8717022a044c00b867f025215740ed91a3238a432c83d8f75227e48b4914815901920a740e580d5046e05b41634025802a45ac174801f00060bf42b380fb004a077401482ff0ac6045400b8ec300561bdc2a38549204226e433d81db0c1a13e2015c1dd06c604b445e87170dfa22cc60e88070e661ddc23486968053007c001801505d23acc17f89cb0ac6050438b916b03a600a412c81d9298a092c13782750dfe008c3a5900707922674094867f234647947ba8229081d00a60018015003e0ba417e856705fe45ac01480fb004a1ed438b8547022a057c1ad873c80530ba417e87170dfa4d2c07d86130f6a045427b4003803e0054001802903b252e40f685d30a361c5c174916b25aa0c4c01a947102261572014c0030052007c00a82e922d600ac1af8fe9072a00bc3bb8ec90d520d5406182850112158c2d9402f802a0ba400f8717000600ac7f4836324b6042c96a8139006200741af839522ca53144d382590a6e0d2c01780230d06005c2b1840701660f641f491a3238a432c83d81cb052a4d8c3e2932b1f82045489f402f802a00ac08582e906c6000c7f481390062007400f925b298a0d7c1ca89a722d6415433d85630d461c5c00b8407005e15740ed81590192252c142402fa9c21a5a015c0150006090c1258029003e1c5c174916b297253140f88275005623cc3bb8ec912ae00bc1e48563080d00be2b185b309da129a015c003002a52e40f882e9298a091c858801f22d600ac3a58349006a1bdc08480e90d060d6c2e594b2805700541748003298a092c7598023297209bc13a81f103c64b5412390b1003e45ac1a78035011e3f142ff867b1d963ac401580b915f900ae314886902aa1efc5528b0314ee1fec9254003802a3acc02d80150006007c8b082e922d6009402c4003802a007c38b844d0006531ca5c4003802a007c001916b0e2e42c4174869d0f061ce4012867f0c3200dc2ab89aa80070054759805b2162007c00a82e922d60094001861912550096309803280070054a5c81e3049a00bc015835b1d66007c38b92d505d245ac2a38551022a153437e80e90c261fb400b87b5000602d40128728805f4f8c00f402ba902007a014c567003f0054759801505d245ac00f802905fe04c42d287db06c64ac41658465079e25043b786910c1a0c12014c029008a15ca014c04f0ca2005496a804f003e16847648045002a45ac01481f103da0f3c4e5802f004600ac174833f002e1a0c27c90b70fd21fb42d483a1022a01dc3c882cd0e6e23dc0484045802a4b54015802f0046007c02783230052078c2cf85c9002a0ba40d981ed03e245ac08183cf1392109433d856d008a09eca0389cb01720da400b404f805e016a022cb9916de2e4c5ba8b7d087e026a017c02b003e00541748045142e1a8c09a94b903e200ba022c01f113a02ec022869d005200544e5802b00be00ac080801f0056108c0144045817600ac00f8015005258344e581010e2a0fca017c015226e0992015c02b004600a40f980ba8057005401481f703de007c8b5812b0d3e58342b94029a972005200fc01f002a0ba417f802900561b342b94029802a00ac00f802928aa03ea014c02b002a0ba400f802905fe03ec0178572806f18643d9929b135500be96a8519046645ac2d7802f062e22cc7aa803702ce025405785c0806f055c4f8402f8b5e0454403402b802a0ba400f82ff005200ac0908519046616ac0d7856d2926201c2928e0f0f6a07e494a86e70e6e0d7a015c01f005200ac00a926b023e16140118c368057005400f85ab05d20bfc01594070b5606bc0b3402b802a0ba400f82ff0052171c3588519046616ac8b592d5035e524c403840501e2005c88087b5116606ec0ed4029803e4f7400a802b003e0ba417f81f322d600dc7bc80290ae500ae00a801f05d20bfc7bc81f31396171c0d7869f0c7218cc31e94930046440404a896f015a531c1af87370cd20a840ed84151a9500a62d783f70ca9) (q (ReplayFast.packedGroup 6 0xae06483f08003042c7ee802b231e000479380f1007a029c05780ad221e164c8c08109819e42f43ae876904d6224201ec0a7015e0004056802b231e042c078910f0b2646047938fdd019e013c8c9847308ee11ec8c8918d078a04243af811f0ee600f2084c4730002042c7ee804f232611dc8c8847b231a3dac05380af015a00ac8c780f1221e164c8c080cf1042042426f81b700b903c67ee8f27009e464c25a80cf023604a43b587990f462084095918d01e2138c3ee847308ee049687390d9232103c602791930bbe00542ba80f108ee46442c890e7028a05ac0cd8367024904ae0a9945a8217033c793810b0243018c01d904e8217013c8c980010056463c07a918d096a033c3ad87630eca1f4c413810b09d204848cb41298a6e154419b90a88243031488780c72302013c8c980cf00ba4664090919105ca18ec01286771c4904861498057295a065c8118017023b18ec112410b818e4604027810b2325044e1b9839d252e0eac4bb40f5818e4604793804f2326463c067803f00c61d6c3b2875f104e03d4085c6c9233103d602791930fee1eec29b80c5221e031c8c084b500ae033c84b84e92322177c0e190e700da05ac03ed1b7233100ae00080af232e153410e94fc800302bc0008019231e465c0158431034e4a6a015c5530a9203d200cc0ab015a02bc0279193232a178488785591fba3c9c01c80cb2302033c0859191003211cc26f847b231a46641e29201052611ac015909b174a1dcc112402ba32611ec8c6918104b209a412f807d229a45f402681d3062e00ac31d8bf30dc2290200cc0ab015a02bc02791930bc2443c2ac8fdd1e4e032c8c084b700320964134825f229a45f4a6391990d0a0a4c36488d127ee209200cc0ab015a02bc02791930bc2443c2ac8fdd1e4e00e402880cb230212dc06788910ed61dc499c875f104e047c032803d09ca1b1c159878d0b761eec20f918d0c920062085c04f2326178488780cb230202ac05680af0ab23f7479384b7019e0eec23b810b08161dac3b393390fde418c2db844e8217013c8c98477019e02b412c826904be45348be94c70d0a114440687ef0ebe207403282b909c900068ca810b231e000405a8fdc81ff046c79340b5809e464c25b80cf1e4e02d48c8847709c6046c41040b5a33203fc8c08f270196443c02b80cf009e464c08980b524aa046441040b581fe4604065910f02e23c9c0279193096e033c05786b9016a463408d88211092138c2df84730aea480208dc0cf02331d7c85e41139e4e443c035804f2326033c44d875b217903fe0279193019e0d0408e8820800300048ca403d9e4e089401e914c8003031c8c0804f2326033c07f80c5221e3c9c0279193019e0464000410b8216044c08d411d8ebe03da089d19502163c9c0899191013e013c8c984b7019e04743ad8765108a209c271847321aa49ea08ec0cf2179044e0279193096e033c08e88210ebe044c8c080c701ee3f7208fcba500c90476067804f2326138c23b811b9fba04660638115a302044e14991988217013c8c99195019e03cc7ee80c7018a460407f8f27221e013c8c980cf00030144410881d0ebe226c00080628213033c02780ff232503ce0279193232a12dc06780af00d603cc854805302f6216c3be881d109a138c239847b08ee46348c8927b0aea16f429b94a681e702bc05680a701e6443c9a48f272302033c0279193217a1d94082c82701ff0d048cc40f380d6013c8c99195096e03cc29b80ff1136040e0288f2681ff033c0279193015e2074271847b294e4632079d19502e201ac0279193096e033c07f885b185a20742ba84e308e611dc07940ff819e15544d740cf819e465a079d27b2321033e06780af01fe03cc8c692750cba1ce2080c14f26263f02079c04f01e6464a07fc04f2326033ca0e918d01e710ec79340cf8502013e0279198819b0c5c8be40c98c4a005a027cf2701923f7401c804f020224840318101231e130c07f9195019e46041498f2700a203247ee806b019a443c3ad80f310b605ac873410181fe4654027918d019e46041498f2700a203247ee8039019a443c05780ab0a9a53fc21586bd252619241da8575232212fc23c90e1089e439c408881301e622143b894130d860ae4a4a40ff819e46041498f2700a203247ee803900d6033488784c502e21dd442d87690f3e26ec827814f11820adc0cd40f7a17a3c9a079c75d0ed21d6c027918d019e46041498f2700a203247ee803900d6033488780f3252e216c8c5816d2152038407b847923221644830813f0282197c07cc35b22f903de041808104be0504aac917c81e703247ee80cd221e1d743b484c3097e463c8c880f31a1d013e027918f0986033c8c082931e4e01440648fdd007201ac066910f01f203fc3ba8769020226ec0268ba50c7603dc28c82591182413a080c06b1e4e00e411289ba81ff033488780c9015605c40b7816b02da46548c590e721521af4a80858907264b9ca4340f9819a443c07c817102da465407dc551215103e6027918f0986033c8c082931e4e01440648fdd007201ac3ba876913763c9c0648fdd019a443c0679181014e2e94112863b009a03dc018820d0ad219fa07bc40501e711cc078c539209d013e067918105263c9c0648fdd007201ac066910f015e029c1e18203254614dca0e85550a92) (ReplayFast.packedGroup 6 0x2be9498537099a11cc242849123263f7425b806700ee42a2033c06b209e000406a817b26523c54145878b0c421da429c910e806f3c9c88992930a6e413c01d90e7006e11cc242849100ee3f74854814900ce020201bd4e1078a133494995630c32000493d8fd90622539ca05840308021ccc8c9804d216625140128671006d020e827814901ae1d6c3ae87950ed2020c09140aba09e439c0a48f27231a516c8c984c7077d020e8278149000205dc0ba91952316133c2ca858b0105027e000940b1822410a04bcf27013e463c263904f000202ac3ad87610fee1e940578141029e3f74049905b0ea6025c0108591231a2484235919500b20edc04d841b215214dc0c394872a021fc4125838e815f131c00084fb015b177c2f7819d02e24652055d04f0076131c00080a500c6248427e83c5232e1dcc36c8224813f413c87380d7028605ac793803b01561e8c3d0875f0f2e018c091809f124102ae82790e702d6050c2638001033a177c27d40a9a09e11cc24580a78a723f7204fc57524e500a601483c3039a0e82044d04f031e06140c590a9221e439c0a18332805346342ef91931e4e00a4043ccb9271202c2042c5ef269626e48184039a17a00e43b091950f4a14ca041d17d0cbe460203bc555050101be0b987890f2a216c98d952905160de4181834b0732462a01cc039217a1d743b087690f4a0204a9887dd08e60492033d49f0cc901967fd937b0cc5013e000847308f2072403b87f12321010e3419196807f19dcae9403d8d0219fc36c811c80534a4c8c84019a812465a007c39b0e6a012c000937b09464534abc94f504ee460411290b522f9001e2498734800300f47ee8f2700a2031c8c08007232a00648878171009e464c2f0800f096e000406780ab008645f401f825904ea089403380290eb61d843b2918b0f4a209c05481a124aa439c15a8126808701440b885e1096e01bc14687c9103e4ebc3d2875f03420af4033403f807a3f747938051018e460400391950032443c0b8804f2326178425b80010df21bd437d80ad03be093c109835721ce462c036839d219100f6827804f2326001c8ca8019221e178425b80cf0082053c021918d007a222c040403d801e013c8c980af08e611dc90091908033001c8ca8001015e02ac056855901963f748c0904f00321e6401f825904be00f48be90e702ee077c127814901ae4faa01fc0190ed602ac05680af0ab23f747938039001e013c8c994750816020c8c6919108e6480200cc0ab015a02bc2ac80ff1fb9003e2ba800f0032439c01f811f1fb900fe2ba801921ce003c0628087221d0066000800f02820222007c04f2326001c8ca84b7019e003c7ee803f221e032c7939181010a006408890a900ca439404f90e680cb00e4028806b0f321e6c3af876d0ef20194157807e813f032c8c08f27019e00f44504019800e00648c79195000205dc0bd817d21ce42a48c5831f2a0502160078fdd000e4654042809f01e602d48c74085809e464c0678007232a12dc0078fdd007e443c79380cb2302029c021918d0b7a021406ec1112151029e01c8849108e212c3af87691046019403f82b909d102160039195015e14dc29d94a7231d010e23d888b008500fe003919502e2013c8c985e1033a001c8ca8171009e464c2f084b70f3e005642285be801f013c8c98007232a12dc00080cf018e03147939181221e01442f0800f002a462c1ce819f02261e7a00ac1710a2e14dc2de884d0f520672007c04f2326001c8ca80c5221e17840639181019e42a419981050f51001e00080cf009e464c00780a7221e0424003918d1e4e2c8c01f875b0eba1d843ca87690f4a021487380e50086411c0ce8fdd0bbe031c00a91810aea0e74091918b01ba03c2072c0a7221e021487380878286413a042c007231a033c0278f2716461d6c3f780850002464c05580e5027208240854085810a439c0a08007231a000400780a7221e0424067804f23263c9c591803f28b61d6c3b090471fba1e543d280c7033a46042ef839d002a462c2ba85170246037485440858282001c8c68001001e029c88781090df21bd437d80cf009e464c0568f2700a22c8ca2d875f1fba031c07a8085010e46041098d0f22fa4644259881e800f001c793410982de05b48c580f18a2e42a2071c7cf21cd001e053910f01c642a40b680510002013c8c9941d231e12d407880c7230204243af881f22fa077c087807100da464487380e5000d043e053910f283a463c07880c72302014407190a902da013c8c984b502121d7c03e4109819e0482071c001001e02ac07182e7021d029e08d918d014e02bc0568593230202ac2ac8fdd1e4e033c0279193021211cc23b9191078a039c8738129023e2282094c001015a029c12c826904be45348be81d5009a0bd4127411b815e02b405585591fba3c9c02791930236439ca2d811f8292413a08dc0ab015a02bc2ac8fdd009e464c23d80a70b264604793800f007a22443b387ef0be200540e1810b8aea042a01ec0010df21bd437d80ad04b2097c01e410b83fa4642007c04f2326003c25c9198807b084c8be400f8a6e000402791930156003c2a68551231e42a47939025253e1994a8b90e6801f462c05380af015a00f4887859323020a4429b80cf0a9a15448c790a902f2003a01ecf27009e464c2a68129231d)))) (q (q (ReplayFast.packedGroup 6 0x4654793803b00c61d94413875b0ebe0074009918f232600247ee804b002a42a40b6804c802b465400e80091fba012c0399193002a008c009918f000e464425d83bb209e3c9c01d80630eb61fdc20e87070eca209c3af805700e201340b5810902de439c8c580e12a020c9c8cc83c90c9600d40e0874301b2036c9e98510809b001c8c884bb07761fdc20e805700e2216c03e91812332037c35c917d00d61392004d04f029e0022021c0631e4d007600391910026463c1dd918d008600743ae8b231e4d010e8c680072322177c2f791930063021c793401d8fe6413c02380072322000400e9193099613ec239802a803b1fcc23a802a802b004c8c780072322413c29b855120c60134854401383260004009854d005253fc0008013232650748c6801500aa007200ac54d283a15cc4f28014803b3c9c21d8016802b4a9408b40138a9a13442f784fb09fe10aca7f80830b461b5c71d8572800f001c00a91132329001e0038fdd0086443c827814f0012004c8c68047012e11cc793892128b10056021910f02e2001c7ee904f029e00242638001252614dc2aa80b121521e2c08087690bbe02a427d4007802a125400340158086443c009918d209e00040279193006202fc25884cf232a01640b885e1033a05040a1809321ce3c9c00e8cb9002a04e2018c04f2326010c8878013231a413c03b80310a6e15342a8918f215212d421a942d009b4a847e04031809a3c9c027919300d201dc021910f209e00c42ef81c31152439a018c04f2326004c8c68cb90ec21e9425a805700ee010c8878079209e000404480c3051601b4873859101ce11b4018802107a60b3c819809480db01b40b5814327f101de021910f009e464c009918d0002465425b81710bc201640ce814101263c9c0108cb908d200563ad857500290166009918d0f461d7c02c40698026463421a804c809f010c8878001012e0214a05404380863f7402784c709160efa027d193009e013403480dc80d711ccaad4069896a013c0348013231a3c9c65c875b0f121d7c028800104fa46542f881c3038a439c145806d02e64cea034d04f01aa0372027c013231a013c3ad805999723c9a027c537002646343fb87890f76463c2a680b12329010e021853700f601ac8278001009e05248738059099a15342aa8621232a42a414580d502f64ca4262919880b33c9c29b8013231a413c8c78921017a1d6c3fb8789285a028402c8f1501f5013e793904f0026463402380090bf601a4490804f28b101a60048043209e004c8c680470d82153423991950102527c05840438026010c94989208087004c827804321ce0524793918d008e516423980aa808701ac82781112152035411e919502f6010c3a8828b2526463c02c853b2651010e08890a9047a465482780d5002646348c98043009b4a4c8c74043886a12d401bc27d0a761e4c400942c8027413c0348fdd00264a4c8c780370012053c0a4910f21ce3c9c14080bd0eb60444854809b047a465201bc0691fba004c94980368083413c0c0818701c6443a01cd15100c5007e793801f229a000436386d909e2460411291990526430c3b187d30f620b047ee82592af1007e000863b007213bc369801f0e6900e631d8039080215ac0214039800202748278473092e126c7ee80390282053c0a4910f21ce4a240bf92d5027500e6827803b01021db43d280ac803f125c27d85a7080100268cb800923023c9c05d80af009a413c06080d721ce0354854863b003e228412c825f0199007e0268075050201dc1e187d1085e540429881068013413c06080d5215202ec00f808b04b2002414080770786324421540098116096479380bb015e013482780c101ae439c00480d3003e464c0209459217a11cc23b875f23220f1432780e703a646548be84b70072443c16d9199231605f406f40af803e02bc05b808b9e4e413c06080d52152035c87380bb003e01ec450828100ee0f0c217842b2a02044438e808b065a018413040b784b201ec00080af125a02da060d193209e010479380c123224e5ca9840c19e4e02ec8c9904f008201ec0099293231e4dbc06040bba3264634a2d8f26810753fc268822b0bb9007e3639193209e0104793945b231a007c85e94590eb61d9423984770f2a209c8c8807900264a4c8c784b509d2177c05d91950386434c873857504a6020c88740bba4aa026c06e910e803f464c793945b231a1b1c140801f283a465c8c8900b232a54c423b876b0ee24cac41384e70bbe02c41d08675016b0f0c17885728163413c29b855522ae42a2056c5fb015a443a057cf27229a460411281ce80d300042488079078a01a4abc40138a6e413c009801f222615548ca90a902f63c5494f876101ed004e0099193006f131c2428097077e443a009cf27006e463c25a904f00820f1429b80630eb61d943fb88270836004c05790a90aa2465401c80b1221d00e6827814f0bc200e2058c537078a463c01b904f0082018c3b28827096a1d6c3fb841b00260374057d025253e12d48278001066e199489d827d221e439c8c59195038a039c152847323324ed48c0403789aa0a0200fd113232a00dc1e284cd254653849498001015e49ec509858d0aea186405d801f2326027427d8b510abe100200fc537209e000425b85552152007c2f084db00ce443c7ee81572945) (q (ReplayFast.packedGroup 6 0x5407580031c761c340114021800638ec3868021004715a402d40218a4e000cae986770e1a004400f8005004a0084011402585ce274c19d40238006149cae98677003e1004353890f0039008696782a501dd007e001801d09aa03ac00a401d800615a4967801d0a2e4b6a00ec0032ba6003496785691d4e064435e86d32bbe004445d8116800300041148f58800b0ba494c82230792001200cc011169a00945cd834725aa0d9c59b4013802e000c1a3801300222cec94c8367164d004e00880131675005601f8016802707cc02f400f9e8e1cbc7a940098e7a145c37e4007840a0002002c2e11d8500067938009000a443c003919100e2413c000800f231a004c29b8015232a12f400e843b232e464c2aa84c90bf642a427f80d502f60064994401d802a4654009904f1e4e0024058929f0ec2309200ac0130a9a0022009c01523260024009842b079a10c40078005221e00048cb85fb0d8213fc105801c802b001c8c8800f231a0ee4793843b08ea0324b004013801e46347938009000e464426484d12326465421d8cb9010e008c3ad85b70145003e00483c3001e14dc21583a105f60022007d04f1e4e01440048005221e001c8c880710002466425f800f2326004ca0e8555232a42a405880d502f61e2c9958f1d2706037c3b4828b0526462c8be9181074e0b5412c827108163f72009c01300120f0c21584d11d4e02d2009c00f00124d2c014400fa32e002400084c9001e502c00f84fc801f0024239800f006a42a2007c0010012003c7ee84c9000e46448cb9199097e00540099194802b3c9c827803b02f6019c78a90e70f16052489e400f8936012c01e4009800a443c088918f000e46448278f270076005401c8015001e413c00490a901aa001c8c8918f077612ec0388281232e4664009919502f609f43c587931016200422884210d764ca2009c005221e00040099017251100560078f27001242a40039191231e12ec002910f0a6e14ec8ca80150502105c944928f232e1b1c2ba80190f8646648b68810802b413c01d80072322463c1dd84bb002a464c031875b0eca1fdc3f788272182114447584e4802b463c002910f000e464494780150aea126c3e18fdd02322032007d04f1e4e00ec00490a901aa001c8c8918f077612ec002910f231a248401b800f232a14dc0109193251e15d43e1880d0fea00aa010c007232212ec65c875b0eca46143f788270f8223ac84b4015800a443c0008012801f011ca47942c801342a4004919308e6003c8c740138be63042007d04f01aa001c8c884bb000a443c03880010bf613e4608809f232a05ec9948019232d0026239800723220014887800108ee11d47ee918d00961a34abc8207028205748738173231e001c8c88009265602e48cc829305324604138917c801305cc26a904f01aa001c8c8918f0976015c002910f00e209f48ca81851e4e0a0401d8063001e01bc3ad40058206004c00291930bc2001c8c884bd02e201c4827800902a24fe2004d1990526460400280091fba00548c6804b053245f4766955a802b001400991930bc2001c0189190800b001400a918d0026001c8c8904f00423f7423c85390ece040c07e4021802a00848c789210059008600280072322004c25e817100e200040108555016242a494f80530ef100b6002904f002a4634023801302e2001c8c880b90ebe010a010d27100421324016944f007b1324016940b0b8e024a016c49f021a537200ec6750ae50016793801d0a6e00540038001005a24848cb84c90862006427e865d23320014190829f0532462c0a6917c805b005400e8537051646340098193000201048c784c924e200b4061803d022d01060039191097a46148cc86b9232e006402e403d800e46440c39087008100768278015231a011c0039191003a42a4793803d231e248401c403d85160004264855524e200b4a30918b053e466200ed04f1f823c9c94f876126561e8c145904f002a4634023801302e2000403180a51242465c264801909fe177c0d0839b05624e148c040198db2045200ac193022e00540039191002612f40b88071209e3c9c028803b003a439c8cb80350032463c2ba83bb134e04fc02689bb27f202e42ef85b726721084324803d0c1a13e4a04867705ed01368cc829f053203e48c5401980323c9c8cb801d21ce014400a80072322004c25e8171032601c401a918f009e105c02693f90eea1dec2ef880b110a1f0c23984f90d8e1b0c8cc404fa32e00748738193009a001c8c88f2700a2004c25e817100e2170a026c0e123320a4c14f82992302462c8be86d906b655643db8060806b1554101401d9e4e413c01d8051002a001c8c88013097a05c403880010af208fc129879b0f2a1db43bc879f0516066c1cd82b123024e14751806504b201fc7ee4019802a007487380750032061c79380072322004c25e8171209e0004028803b00c61d6c3b087f70fde03f43d2828b033a030c2649199231e0eec83190c10b6e1aec22a40198026413c8548f270076018c3ad87890136006200ec013000e464482785790f9e3c9a00ccfc1231e14dc1014015a09e05040a787531fb9004e8ca8013002a0a0400a9195002624848ca84cb0bde000427d84ff092e006200ad195209e000400e8f270076018c3ae8769002a132c2f784fb08e6126c0534015a09e) (ReplayFast.packedGroup 4 0x25ac00c818325aa03ba00cc01905d2001c0018347002200149678ea70166026494383530a7d006696d8002800f25ac002801900060d1c00880150036007402a80231762001c61c4023800a000c1a3870d0ad2004400c801b05ae007402a805b002a01740138c6900460092013c3470032001c1a3801125ba01546cd83671a5d009615b91d2804732cc20b8c98803b006c001800500ba006400885690ade007401080250046303a012c36d1831008e282836d186a3b6c61e4021800a000c2b4808e803b35ac6bc8bdd008a365a00dc003068e001402e80112ba615a42b7801b1b1e35ac6bc8505003a19f46cb80e91db6367a00ec34703ea01546ad80271b35006e0018347070e000c96e801b0039002608b801f0df61be4004401f85fa045c17688d4803b001400892568037000c1a385690e1a4b6c93586fb0df20bb400d811711aa002200dc003068e1c342b78401000a574c27c92db0df24b74180867d0022005402e80190ad2064c0d287390b6a4eec2ee95df01220074000c01b000100762f2836710a634ac4a88d048027004c02e82b91f950056001808d13964a62002c003068e000c2b48004800300041204005800a03b4a1780032ba619dc2008e3b01a2007a002c03300061c34ae98677002a001401080110a1d005600e84d50006))) (q (ReplayFast.packedGroup 2 0x1ce494393bb251a577c2d2809100921d144d585190fa2002c00684e100020d92009c00f000600641a383010ad2574c002870d00aa4f7431d805b06f9003e00c8003068e0c040a080112ba6001400b93dd0c7607cc31c84f905ae004c39a800d223e4744007815d28b63fba00dcea70005006600183470022) (q (ReplayFast.packedGroup 1 0x25ac00492da8003000c1a3896b0002007c00d4001800a000c1a395d3002619f400c896b0042003c96d82eb0df2004400a8301000e15a4386856f0356) (ReplayFast.packedGroup 0 0x1780010326000c1a385690e1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41838 : (runProg 6 (evenMask 217) (s41838,get4 s41838 0) p41838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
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
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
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
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h52 h54 h64 h68 h74 h76 h84 h90 h94 h100 h108 h119 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41838 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z6994 u28 28),(R u1 Z4 1)⟩,⟨Z922,Z4631,(R (R Z7747 u28 28) u119 119),Z922⟩,⟨(R Z1759 u100 100),Z5265,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2509 57),Z5713,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z269 u8 8),Z3820,(R Z7153 u74 74),(R Z269 u8 8)⟩,⟨(R Z1123 u94 94),Z4970,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5455,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5845,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4131 u84 84),Z7398,(R Z515 u12 12)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5048,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2082 u100 100),Z5546,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3020 57),(R Z6782 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4429,(R Z7578 u28 28),(R u71 Z736 71)⟩,⟨Z1580,(R Z5166 u84 84),Z1580,Z1580⟩,⟨(R (R Z2319 u46 46) u61 61),Z5627,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3413,(R (R Z6868 u68 68) u119 119),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,(R Z7045 u74 74),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),Z4702,Z7777,(R Z968 u84 84)⟩,⟨Z1791,Z5287,Z1791,Z1791⟩,⟨(R u121 Z2551 121),Z5745,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3854,(R Z7200 u52 52),(R u7 Z315 7)⟩,⟨(R u71 Z1158 71),Z4987,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1968,Z5488,Z1968,Z1968⟩,⟨(R u126 Z2806 126),(R Z6718 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z620,(R Z4184 u84 84),Z7436,Z620⟩,⟨Z1381,(R Z5097 u84 84),Z1381,Z1381⟩,⟨(R u121 Z2126 121),Z5568,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3071,(R (R Z6804 u52 52) u68 68),Z3071,Z3071⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z4456,Z7609,(R (R Z783 u8 8) u12 12)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5210 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),Z5648,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3470,(R (R Z6891 u28 28) u74 74),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R Z7079 u74 74),(R u1 Z40 1)⟩,⟨Z1049,(R Z4918 u84 84),(R (R Z7832 u52 52) u119 119),Z1049⟩,⟨(R (R Z1844 u44 44) u52 52),Z5310,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2608 u122 122),Z5776,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3923,(R (R Z7255 u28 28) u52 52),(R u71 Z332 71)⟩,⟨(R Z1205 u8 8),Z5007,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨(R u7 Z1995 7),Z5511,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2849 u63 63),(R (R Z6740 u68 68) u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z652,Z4246,(R Z7467 u119 119),Z652⟩,⟨(R u76 Z1430 76),(R Z5118 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2210 u44 44),(R Z5591 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),(R Z6823 u68 68),(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z811,(R Z4495 u100 100),(R Z7649 u28 28),Z811⟩,⟨Z1680,Z5229,Z1680,Z1680⟩,⟨(R Z2426 u63 63),(R Z5669 u100 100),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3517,Z6932,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3776,(R Z7120 u74 74),(R (R Z162 u8 8) u12 12)⟩,⟨(R u30 Z1081 30),Z4952,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z1908,Z5436,Z1908,Z1908⟩,⟨Z2649,Z5812,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z424 65),(R Z4074 u100 100),Z7300,(R u65 Z424 65)⟩,⟨Z1235,Z5026,Z1235,Z1235⟩,⟨Z2047,(R Z5528 u100 100),Z2047,Z2047⟩,⟨(R (R Z2929 u119 119) u128 128),(R Z6758 u68 68),(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4376 u100 100),(R Z7523 u28 28),(R (R Z701 u74 74) u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5135 u84 84) u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2271 108),Z5609,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3355,(R (R Z6845 u28 28) u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z856 65),Z4566,Z7707,(R u65 Z856 65)⟩,⟨Z1718,(R Z5247 u100 100),Z1718,Z1718⟩,⟨Z2463,(R Z5688 u100 100),Z2463,Z2463⟩,⟨Z3606,Z6964,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,(R (R Z6999 u28 28) u52 52),(R u1 Z9 1)⟩,⟨Z930,Z4655,(R (R Z7752 u28 28) u52 52),Z930⟩,⟨Z1763,Z5270,Z1763,Z1763⟩,⟨(R u57 Z2521 57),Z5726,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z289,Z3825,(R Z7158 u74 74),Z289⟩,⟨(R Z1128 u94 94),Z4974,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1953,Z5464,Z1953,Z1953⟩,⟨(R (R Z2740 u54 54) u61 61),Z5855,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4144 u84 84) u100 100),Z7404,(R u76 Z523 76)⟩,⟨Z1361,Z5054,Z1361,Z1361⟩,⟨(R u57 Z2091 57),Z5551,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3033 57),(R Z6786 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4435,(R Z7586 u52 52),(R u71 Z745 71)⟩,⟨(R u127 Z1586 127),(R Z5172 u84 84),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2325,Z5632,Z2325,Z2325⟩,⟨Z3422,(R Z6875 u68 68),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R (R Z7051 u52 52) u74 74),(R u65 Z28 65)⟩,⟨Z976,Z4710,(R Z7801 u52 52),Z976⟩,⟨Z1808,Z5292,Z1808,Z1808⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5755,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3861,(R Z7217 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z4992 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1973,Z5494,Z1973,Z1973⟩,⟨(R u126 Z2813 126),(R Z6724 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z628,Z4203,(R Z7444 u28 28),Z628⟩,⟨Z1387,(R Z5104 u84 84),Z1387,Z1387⟩,⟨Z2145,Z5573,Z2145,Z2145⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6809 u68 68),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z790 76),(R Z4472 u100 100),Z7615,(R u76 Z790 76)⟩,⟨Z1649,Z5214,Z1649,Z1649⟩,⟨(R u126 Z2388 126),(R Z5655 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3475,(R Z6895 u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3753,(R Z7090 u74 74),(R u65 Z67 65)⟩,⟨Z1056,Z4924,Z1056,Z1056⟩,⟨Z1879,Z5421,Z1879,Z1879⟩,⟨Z2613,Z5783,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z364 71),Z3939,Z7269,(R u71 Z364 71)⟩,⟨Z1212,Z5013,Z1212,Z1212⟩,⟨(R u71 Z2010 71),Z5515,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2888,(R (R Z6745 u68 68) u74 74),Z2888,Z2888⟩⟩,⟨⟨Z657,Z4334,Z7474,Z657⟩,⟨(R u76 Z1439 76),(R Z5122 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 Z2217 108),(R Z5595 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3321,(R Z6830 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z821 1),(R Z4506 u100 100),(R Z7671 u52 52),(R u1 Z821 1)⟩,⟨(R u65 Z1695 65),Z5233,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2430 127),(R Z5674 u100 100),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3525,Z6938,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z194,Z3783,(R (R Z7126 u52 52) u74 74),Z194⟩,⟨Z1088,Z4956,Z1088,Z1088⟩,⟨Z1919,Z5440,Z1919,Z1919⟩,⟨(R Z2661 u119 119),Z5821,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R Z436 u74 74),Z4086,Z7325,(R Z436 u74 74)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5032,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2055 u8 8),Z5533,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z2945 57),(R (R Z6763 u68 68) u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z705,Z4403,(R (R Z7529 u28 28) u52 52),Z705⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5142 u84 84),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5613,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3373,(R Z6850 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z887,Z4576,Z7715,Z887⟩,⟨Z1726,(R Z5251 u100 100),Z1726,Z1726⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5693 u100 100),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3613,(R Z6969 u52 52),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,Z7011,(R u1 Z15 1)⟩,⟨Z940,Z4675,(R (R Z7758 u28 28) u119 119),Z940⟩,⟨Z1768,Z5275,Z1768,Z1768⟩,⟨(R u121 Z2535 121),Z5732,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z3830,(R (R Z7166 u74 74) u119 119),Z294⟩,⟨(R u7 Z1137 7),(R Z4979 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,Z5474,Z1957,Z1957⟩,⟨Z2764,Z5863,Z2764,Z2764⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4162 u84 84),Z7415,(R u108 (R u76 Z579 76) 108)⟩,⟨Z1368,(R Z5062 u84 84),Z1368,Z1368⟩,⟨(R u57 Z2099 57),Z5557,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),(R (R Z6791 u52 52) u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4445,(R Z7591 u28 28),(R u71 Z751 71)⟩,⟨Z1591,(R Z5176 u84 84),Z1591,Z1591⟩,⟨Z2336,Z5636,Z2336,Z2336⟩,⟨Z3428,(R (R (R Z6883 u52 52) u68 68) u119 119),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7061 u74 74),(R u65 Z32 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4722,(R Z7810 u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1816 u100 100),Z5298,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2590,Z5764,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z324 71),Z3866,(R Z7238 u28 28),(R u71 Z324 71)⟩,⟨Z1187,(R Z4996 u100 100),Z1187,Z1187⟩,⟨Z1977,Z5499,Z1977,Z1977⟩,⟨Z2821,(R (R Z6729 u52 52) u68 68),Z2821,Z2821⟩⟩,⟨⟨Z635,Z4212,(R (R Z7451 u28 28) u52 52),Z635⟩,⟨Z1391,(R Z5108 u84 84),Z1391,Z1391⟩,⟨(R u108 Z2164 108),Z5579,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z6813 u68 68),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z798,(R Z4478 u100 100),Z7624,Z798⟩,⟨(R (R Z1656 u94 94) u128 128),Z5219,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 Z2394 126),(R Z5660 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R (R Z6900 u74 74) u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3758,(R Z7099 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1072,Z4928,Z1072,Z1072⟩,⟨Z1894,Z5425,Z1894,Z1894⟩,⟨Z2633,Z5794,Z2633,Z2633⟩⟩,⟨⟨(R Z386 u68 68),Z3963,Z7275,(R Z386 u68 68)⟩,⟨Z1224,Z5017,Z1224,Z1224⟩,⟨(R u71 Z2021 71),Z5519,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6749 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),Z4352,Z7496,(R u30 Z664 30)⟩,⟨(R u30 Z1455 30),(R (R Z5127 u84 84) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u108 Z2222 108),Z5600,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3327,(R Z6834 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z840 65),Z4528,(R Z7689 u28 28),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5238,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,(R Z5678 u100 100),Z2438,Z2438⟩,⟨Z3548,Z6943,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R Z7138 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,Z4960,Z1105,Z1105⟩,⟨Z1923,(R Z5445 u100 100),Z1923,Z1923⟩,⟨Z2693,Z5830,Z2693,Z2693⟩⟩,⟨⟨(R Z462 u12 12),Z4097,(R Z7359 u28 28),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),Z5038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2070,Z5537,Z2070,Z2070⟩,⟨(R u121 Z2955 121),(R Z6771 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4416,Z7541,(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5151 u84 84),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5618,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3380,(R Z6858 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u90 Z907 90),Z4594,(R Z7735 u28 28),(R u90 Z907 90)⟩,⟨Z1735,(R Z5256 u100 100),Z1735,Z1735⟩,⟨(R u108 Z2487 108),(R Z5698 u100 100),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3627,Z6984,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7020 u52 52),(R u65 Z19 65)⟩,⟨Z958,Z4696,(R (R (R Z7768 u28 28) u52 52) u119 119),Z958⟩,⟨Z1779,Z5282,Z1779,Z1779⟩,⟨(R u121 Z2544 121),Z5738,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z298,Z3837,Z7183,Z298⟩,⟨(R u7 Z1145 7),Z4983,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1962,Z5478,Z1962,Z1962⟩,⟨(R Z2770 u125 125),(R (R Z6713 u68 68) u74 74),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z599,(R Z4176 u84 84),(R Z7421 u52 52),Z599⟩,⟨Z1375,(R Z5067 u84 84),Z1375,Z1375⟩,⟨(R u121 Z2119 121),Z5563,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z6797 u68 68),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z774,Z4451,(R (R Z7596 u28 28) u119 119),Z774⟩,⟨Z1600,(R Z5188 u84 84),Z1600,Z1600⟩,⟨(R Z2345 u125 125),Z5641,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,(R Z6887 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R (R Z7072 u28 28) u74 74),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z4909 u84 84) u100 100),(R Z7821 u52 52),Z1032⟩,⟨Z1825,Z5304,Z1825,Z1825⟩,⟨Z2599,Z5771,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z328 71),Z3899,(R Z7249 u28 28),(R u71 Z328 71)⟩,⟨Z1195,(R Z5000 u100 100),Z1195,Z1195⟩,⟨(R u7 Z1987 7),Z5504,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2832,(R (R Z6733 u68 68) u74 74),Z2832,Z2832⟩⟩,⟨⟨Z647,Z4224,Z7461,Z647⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5113 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2202,(R Z5587 u100 100),Z2202,Z2202⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z6818 u68 68),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z802 76),(R Z4488 u100 100),Z7636,(R u76 Z802 76)⟩,⟨(R u1 Z1666 1),Z5225,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2406,(R Z5665 u100 100),Z2406,Z2406⟩,⟨Z3505,Z6919,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3762,(R (R Z7105 u52 52) u74 74),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z4932,Z1076,Z1076⟩,⟨Z1900,Z5432,Z1900,Z1900⟩,⟨Z2642,Z5803,Z2642,Z2642⟩⟩,⟨⟨(R u1 Z395 1),Z4064,Z7293,(R u1 Z395 1)⟩,⟨(R Z1231 u84 84),Z5022,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2036,(R Z5524 u100 100),Z2036,Z2036⟩,⟨Z2923,(R (R Z6754 u28 28) u68 68),Z2923,Z2923⟩⟩,⟨⟨Z682,Z4360,Z7515,Z682⟩,⟨Z1485,(R (R Z5131 u84 84) u100 100),Z1485,Z1485⟩,⟨Z2232,Z5604,Z2232,Z2232⟩,⟨Z3339,(R (R Z6840 u28 28) u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),Z4535,(R (R Z7695 u28 28) u52 52),(R u65 Z849 65)⟩,⟨Z1713,Z5242,Z1713,Z1713⟩,⟨(R u127 Z2444 127),(R Z5683 u100 100),(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3579,Z6952,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3805,(R Z7149 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,Z4966,Z1114,Z1114⟩,⟨Z1931,(R Z5449 u100 100),Z1931,Z1931⟩,⟨(R Z2713 u100 100),Z5839,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨Z506,Z4103,(R Z7375 u52 52),Z506⟩,⟨(R u90 Z1316 90),Z5043,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2077 u100 100),Z5542,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u121 Z2962 121),(R (R Z6777 u52 52) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4424 u100 100),(R Z7550 u52 52),(R u7 Z722 7)⟩,⟨Z1564,(R Z5159 u84 84),Z1564,Z1564⟩,⟨Z2310,Z5622,Z2310,Z2310⟩,⟨Z3386,(R Z6863 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R Z913 u84 84),Z4616,(R Z7741 u28 28),(R Z913 u84 84)⟩,⟨Z1755,Z5261,Z1755,Z1755⟩,⟨Z2495,(R Z5703 u100 100),Z2495,Z2495⟩,⟨Z3644,Z6989,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R Z6995 u28 28),(R u1 Z5 1)⟩,⟨Z924,Z4638,(R Z7748 u28 28),Z924⟩,⟨(R Z1760 u100 100),Z5266,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2512 57),Z5715,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z270 u8 8),Z3821,(R Z7155 u74 74),(R Z270 u8 8)⟩,⟨(R Z1124 u94 94),Z4971,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5457,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2718 u84 84) u100 100),Z5847,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4136 u84 84),Z7399,(R Z518 u12 12)⟩,⟨Z1341,Z5049,Z1341,Z1341⟩,⟨Z2083,Z5547,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R (R Z6783 u28 28) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4430,Z7580,(R u71 Z739 71)⟩,⟨Z1581,(R Z5167 u84 84),Z1581,Z1581⟩,⟨(R (R Z2320 u46 46) u61 61),Z5628,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3415,(R Z6869 u68 68),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3692,(R Z7046 u74 74),(R u65 Z25 65)⟩,⟨Z969,Z4703,(R Z7780 u52 52),Z969⟩,⟨Z1802,Z5288,Z1802,Z1802⟩,⟨Z2556,Z5747,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z316 7),Z3858,(R Z7205 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1161 71),Z4988,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1969,Z5490,Z1969,Z1969⟩,⟨(R u126 Z2807 126),(R Z6720 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z621,Z4196,Z7437,Z621⟩,⟨Z1384,(R Z5098 u84 84),Z1384,Z1384⟩,⟨(R u121 Z2128 121),Z5569,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6806 u68 68),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z4462,(R Z7610 u52 52),(R (R Z784 u8 8) u12 12)⟩,⟨Z1637,Z5211,Z1637,Z1637⟩,⟨(R u126 Z2382 126),Z5650,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,(R Z6892 u74 74),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R Z7082 u74 74),(R u1 Z42 1)⟩,⟨Z1051,(R Z4919 u84 84),(R Z7835 u52 52),Z1051⟩,⟨Z1871,Z5418,Z1871,Z1871⟩,⟨(R Z2610 u122 122),Z5777,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3927 u100 100),Z7265,(R u71 Z333 71)⟩,⟨(R Z1206 u8 8),Z5008,(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨(R u7 Z1996 7),Z5512,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2850 u63 63),(R (R Z6741 u68 68) u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z653,Z4248,Z7469,Z653⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5119 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2212 u44 44),(R Z5592 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R Z6824 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z814 1),(R Z4498 u100 100),(R (R Z7650 u28 28) u52 52),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5230,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u63 63),(R Z5670 u100 100),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3519,Z6933,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3778,(R Z7121 u74 74),(R (R Z163 u8 8) u12 12)⟩,⟨Z1082,Z4953,Z1082,Z1082⟩,⟨Z1909,Z5437,Z1909,Z1909⟩,⟨Z2655,Z5817,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z427 65),(R Z4076 u100 100),(R Z7305 u52 52),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5027,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2052 u8 8),(R Z5529 u100 100),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z2939 57),(R Z6759 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4380,(R Z7524 u28 28),(R Z702 u94 94)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5136 u84 84) u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5610,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3357,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3357,Z3357⟩⟩,⟨⟨Z864,Z4568,Z7709,Z864⟩,⟨Z1720,(R Z5248 u100 100),Z1720,Z1720⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5689 u100 100),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3609,Z6965,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,Z7002,(R u1 Z12 1)⟩,⟨Z932,Z4662,(R (R Z7753 u28 28) u119 119),Z932⟩,⟨(R Z1764 u100 100),Z5271,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2522 57),Z5728,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z290,Z3827,(R Z7160 u74 74),Z290⟩,⟨Z1129,Z4975,Z1129,Z1129⟩,⟨Z1954,Z5467,Z1954,Z1954⟩,⟨(R (R Z2741 u54 54) u61 61),Z5857,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4146 u84 84),Z7406,(R u76 Z529 76)⟩,⟨(R Z1363 u28 28),(R Z5059 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2093 57),Z5553,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3034 57),(R Z6787 u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4438,(R Z7588 u28 28),(R u71 Z746 71)⟩,⟨(R u127 Z1588 127),(R Z5173 u84 84),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2330,Z5633,Z2330,Z2330⟩,⟨Z3424,(R (R Z6876 u52 52) u68 68),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7055 u74 74),(R u65 Z29 65)⟩,⟨Z982,Z4711,Z7803,Z982⟩,⟨(R Z1813 u100 100),Z5294,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5757,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3862,Z7219,(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z4993 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1974,Z5495,Z1974,Z1974⟩,⟨(R u126 Z2815 126),(R Z6725 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z629,(R Z4206 u100 100),(R Z7445 u28 28),Z629⟩,⟨Z1388,(R Z5105 u84 84),Z1388,Z1388⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5574,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3105 108),(R Z6810 u68 68),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u76 Z795 76),(R Z4474 u100 100),(R Z7616 u52 52),(R u76 Z795 76)⟩,⟨(R Z1653 u94 94),Z5215,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2390 126),(R Z5657 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3489,(R Z6896 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R Z7092 u74 74),(R u65 Z68 65)⟩,⟨Z1058,(R Z4925 u100 100),Z1058,Z1058⟩,⟨Z1883,Z5422,Z1883,Z1883⟩,⟨Z2625,Z5784,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z368 71),Z3943,(R Z7270 u52 52),(R u71 Z368 71)⟩,⟨Z1217,Z5014,Z1217,Z1217⟩,⟨(R u71 Z2012 71),Z5516,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z6746 u52 52) u68 68) u74 74),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z658 30),Z4342,(R Z7481 u52 52),(R u30 Z658 30)⟩,⟨Z1447,(R Z5123 u84 84),Z1447,Z1447⟩,⟨(R u108 Z2219 108),(R Z5596 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,(R Z6831 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),Z4514,(R Z7672 u119 119),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5235 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2433 127),(R Z5675 u100 100),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3528,Z6939,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3784,(R (R Z7129 u28 28) u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1090 30),Z4957,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1920,Z5441,Z1920,Z1920⟩,⟨Z2663,Z5823,Z2663,Z2663⟩⟩,⟨⟨Z447,Z4088,(R Z7353 u28 28),Z447⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5034,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2058,Z5534,Z2058,Z2058⟩,⟨(R u57 Z2946 57),(R Z6764 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4404,(R (R Z7530 u28 28) u119 119),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5144 u84 84),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u108 Z2280 108),Z5614,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3375,(R Z6851 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R Z888 u26 26),Z4578,(R Z7716 u52 52),(R Z888 u26 26)⟩,⟨Z1729,(R Z5252 u100 100),Z1729,Z1729⟩,⟨(R u108 Z2481 108),(R Z5694 u100 100),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3616,Z6975,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7014 u52 52),(R u1 Z16 1)⟩,⟨Z942,Z4676,(R Z7760 u28 28),Z942⟩,⟨Z1770,Z5277,Z1770,Z1770⟩,⟨(R u121 Z2538 121),Z5733,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z295,Z3831,(R (R Z7170 u52 52) u74 74),Z295⟩,⟨(R u7 Z1139 7),Z4980,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1959,Z5475,Z1959,Z1959⟩,⟨(R (R Z2766 u119 119) u125 125),Z5864,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4166 u84 84),Z7416,(R u108 (R u76 Z582 76) 108)⟩,⟨Z1369,(R Z5063 u84 84),Z1369,Z1369⟩,⟨(R u121 Z2112 121),Z5559,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),(R (R Z6792 u68 68) u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z758,Z4447,(R Z7592 u28 28),Z758⟩,⟨(R u127 Z1592 127),(R Z5181 u84 84),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2339,Z5638,Z2339,Z2339⟩,⟨Z3430,(R Z6884 u74 74),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R Z7063 u74 74),(R u65 Z33 65)⟩,⟨Z1023,(R Z4904 u84 84),(R Z7811 u119 119),Z1023⟩,⟨Z1817,Z5299,Z1817,Z1817⟩,⟨Z2593,Z5766,Z2593,Z2593⟩⟩,⟨⟨(R u71 Z325 71),Z3868,Z7240,(R u71 Z325 71)⟩,⟨Z1189,(R Z4997 u100 100),Z1189,Z1189⟩,⟨(R u7 Z1981 7),Z5500,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,(R (R Z6730 u68 68) u119 119),Z2826,Z2826⟩⟩,⟨⟨Z641,Z4216,(R (R Z7452 u28 28) u119 119),Z641⟩,⟨Z1392,(R Z5109 u84 84),Z1392,Z1392⟩,⟨(R u108 Z2173 108),Z5581,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3207 126),(R Z6815 u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z799,(R Z4480 u100 100),(R Z7625 u52 52),Z799⟩,⟨(R (R Z1658 u94 94) u128 128),Z5222,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2396,(R Z5661 u100 100),Z2396,Z2396⟩,⟨Z3500,Z6909,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3759,(R Z7100 u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1073,Z4929,Z1073,Z1073⟩,⟨Z1895,Z5427,Z1895,Z1895⟩,⟨(R Z2634 u52 52),Z5798,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z387,Z3967,(R Z7276 u52 52),Z387⟩,⟨Z1228,Z5018,Z1228,Z1228⟩,⟨(R Z2024 u119 119),(R Z5521 u100 100),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2916,(R Z6750 u68 68),Z2916,Z2916⟩⟩,⟨⟨(R u30 Z666 30),Z4354,(R Z7499 u52 52),(R u30 Z666 30)⟩,⟨Z1461,(R (R Z5128 u84 84) u100 100),Z1461,Z1461⟩,⟨(R u108 Z2223 108),Z5601,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3328,(R (R Z6837 u52 52) u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z843 65),Z4530,(R Z7690 u28 28),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5239,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2439 127),(R Z5680 u100 100),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3550,(R Z6944 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3792,(R Z7145 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,Z4962,Z1106,Z1106⟩,⟨Z1924,(R Z5446 u100 100),Z1924,Z1924⟩,⟨Z2694,Z5832,Z2694,Z2694⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4098,(R (R Z7360 u28 28) u52 52),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 Z1277 121),Z5039,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,Z5538,Z2071,Z2071⟩,⟨(R u121 Z2956 121),(R Z6772 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4421 u100 100),Z7546,(R u7 Z716 7)⟩,⟨Z1553,(R Z5153 u84 84),Z1553,Z1553⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5619,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3382,(R Z6860 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u90 Z908 90),Z4603,(R Z7736 u28 28),(R u90 Z908 90)⟩,⟨Z1743,Z5258,Z1743,Z1743⟩,⟨Z2489,(R Z5699 u100 100),Z2489,Z2489⟩,⟨Z3633,Z6985,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7029 u52 52),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),Z4698,Z7769,(R Z964 u84 84)⟩,⟨Z1787,Z5283,Z1787,Z1787⟩,⟨(R u121 Z2547 121),Z5739,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3839,Z7194,(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z4984,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,Z5479,Z1963,Z1963⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z6714 u68 68),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z609,(R Z4178 u84 84),Z7427,Z609⟩,⟨Z1376,(R Z5069 u84 84),Z1376,Z1376⟩,⟨(R u121 Z2121 121),Z5564,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3058 121),(R Z6799 u68 68),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z4453,Z7605,(R (R Z779 u8 8) u12 12)⟩,⟨Z1606,(R Z5190 u84 84),Z1606,Z1606⟩,⟨(R Z2346 u125 125),Z5644,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,(R Z6888 u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R Z7074 u74 74),(R u1 Z37 1)⟩,⟨Z1044,(R Z4911 u84 84),(R Z7825 u52 52),Z1044⟩,⟨Z1831,Z5305,Z1831,Z1831⟩,⟨Z2602,Z5772,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z329 71),(R Z3903 u84 84),(R Z7250 u28 28),(R u71 Z329 71)⟩,⟨Z1197,Z5002,Z1197,Z1197⟩,⟨(R u7 Z1990 7),Z5506,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2838,(R (R Z6735 u68 68) u74 74),Z2838,Z2838⟩⟩,⟨⟨Z649,Z4228,Z7463,Z649⟩,⟨(R u90 Z1424 90),(R (R Z5115 u84 84) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2207,(R Z5588 u100 100),Z2207,Z2207⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R Z6819 u28 28) u68 68),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u76 Z803 76),(R Z4490 u100 100),(R Z7644 u28 28),(R u76 Z803 76)⟩,⟨(R u1 Z1672 1),Z5226,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2408,(R Z5666 u100 100),Z2408,Z2408⟩,⟨Z3506,(R Z6922 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3763,(R (R Z7106 u74 74) u119 119),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z4933,Z1077,Z1077⟩,⟨Z1902,Z5433,Z1902,Z1902⟩,⟨Z2643,Z5805,Z2643,Z2643⟩⟩,⟨⟨(R u1 Z396 1),Z4068,Z7294,(R u1 Z396 1)⟩,⟨Z1232,Z5023,Z1232,Z1232⟩,⟨Z2041,(R Z5525 u100 100),Z2041,Z2041⟩,⟨(R (R Z2925 u119 119) u128 128),(R Z6755 u68 68),(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨Z687,Z4364,Z7517,Z687⟩,⟨Z1487,(R (R Z5132 u84 84) u100 100),Z1487,Z1487⟩,⟨Z2233,Z5605,Z2233,Z2233⟩,⟨Z3351,(R (R Z6841 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z851 65),Z4542,Z7698,(R u65 Z851 65)⟩,⟨Z1714,Z5243,Z1714,Z1714⟩,⟨(R u127 Z2446 127),(R Z5684 u100 100),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3593,Z6954,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z247,Z3806,(R (R Z7150 u52 52) u74 74),Z247⟩,⟨Z1115,(R Z4967 u100 100),Z1115,Z1115⟩,⟨Z1937,(R Z5450 u100 100),Z1937,Z1937⟩,⟨(R Z2714 u84 84),Z5841,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z509,Z4114,Z7378,Z509⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5044,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2078 u100 100),Z5543,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z2963 121),(R Z6779 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4425,(R Z7559 u52 52),(R u7 Z723 7)⟩,⟨Z1574,(R Z5161 u84 84),Z1574,Z1574⟩,⟨Z2313,Z5623,Z2313,Z2313⟩,⟨Z3388,(R Z6864 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z917,Z4624,(R Z7743 u28 28),Z917⟩,⟨Z1756,Z5262,Z1756,Z1756⟩,⟨(R u108 Z2498 108),(R Z5705 u100 100),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3645,(R Z6990 u52 52),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3656,(R Z6996 u28 28),(R u1 Z6 1)⟩,⟨Z926,Z4650,(R Z7749 u28 28),Z926⟩,⟨(R Z1761 u100 100),Z5268,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2516 57),Z5721,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z287,Z3823,(R (R Z7156 u52 52) u74 74),Z287⟩,⟨(R Z1126 u94 94),Z4972,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1951,Z5458,Z1951,Z1951⟩,⟨Z2719,Z5848,Z2719,Z2719⟩⟩,⟨⟨Z519,(R Z4138 u84 84),Z7400,Z519⟩,⟨Z1355,Z5051,Z1355,Z1355⟩,⟨(R u57 Z2086 57),Z5548,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z6784 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4431,Z7581,(R u71 Z740 71)⟩,⟨Z1582,(R Z5168 u84 84),Z1582,Z1582⟩,⟨(R Z2321 u61 61),Z5629,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,(R (R Z6872 u52 52) u68 68),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3694,(R Z7048 u74 74),(R u65 Z26 65)⟩,⟨Z971,Z4704,(R Z7789 u52 52),Z971⟩,⟨Z1803,Z5289,Z1803,Z1803⟩,⟨Z2560,Z5748,Z2560,Z2560⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z3859,Z7208,(R (R u7 Z317 7) u8 8)⟩,⟨(R u71 Z1163 71),Z4989,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1971,Z5491,Z1971,Z1971⟩,⟨(R u126 Z2809 126),(R (R Z6721 u28 28) u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z623,Z4200,Z7439,Z623⟩,⟨Z1385,(R Z5102 u84 84),Z1385,Z1385⟩,⟨Z2131,Z5570,Z2131,Z2131⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6807 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z785 76),Z4464,(R Z7611 u119 119),(R u76 Z785 76)⟩,⟨Z1638,Z5212,Z1638,Z1638⟩,⟨(R u126 Z2384 126),(R Z5653 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,(R Z6893 u74 74),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,(R Z7084 u74 74),(R u1 Z43 1)⟩,⟨Z1053,Z4922,(R (R Z7848 u52 52) u119 119),Z1053⟩,⟨Z1873,(R Z5419 u100 100),Z1873,Z1873⟩,⟨(R Z2611 u122 122),Z5779,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 Z362 71),Z3931,Z7266,(R u71 Z362 71)⟩,⟨(R Z1207 u8 8),Z5010,(R Z1207 u8 8),(R Z1207 u8 8)⟩,⟨(R u7 Z1997 7),Z5513,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2851 u63 63),(R (R Z6742 u68 68) u74 74),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z654,Z4316,Z7471,Z654⟩,⟨(R u90 Z1433 90),(R Z5120 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2213 u44 44),(R Z5593 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,(R (R Z6827 u52 52) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z817 1),(R Z4500 u100 100),(R Z7665 u52 52),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),Z5231,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,(R Z5672 u100 100),Z2428,Z2428⟩,⟨Z3521,Z6935,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3780,(R Z7122 u74 74),(R Z164 u8 8)⟩,⟨(R u30 Z1084 30),(R Z4954 u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1911,Z5438,Z1911,Z1911⟩,⟨Z2659,Z5818,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z430 65),Z4082,(R Z7310 u28 28),(R u65 Z430 65)⟩,⟨(R u57 Z1250 57),Z5030,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2053 u8 8),(R Z5530 u100 100),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z2940 57),(R Z6761 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4396,(R Z7525 u28 28),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1499 u125 125),(R Z5138 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2274 108),Z5611,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3359,(R (R (R Z6847 u28 28) u68 68) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z868,Z4570,(R Z7710 u52 52),Z868⟩,⟨Z1723,(R Z5249 u100 100),Z1723,Z1723⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5690 u100 100),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3610,Z6966,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,Z7006,(R u1 Z13 1)⟩,⟨Z935,Z4666,(R Z7754 u28 28),Z935⟩,⟨Z1765,Z5273,Z1765,Z1765⟩,⟨(R u57 Z2524 57),Z5729,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z291,Z3828,(R Z7164 u74 74),Z291⟩,⟨(R u7 Z1132 7),Z4976,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1955,Z5468,Z1955,Z1955⟩,⟨(R (R Z2744 u54 54) u61 61),Z5858,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z531,(R Z4150 u84 84),Z7412,Z531⟩,⟨(R Z1364 u28 28),(R Z5060 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2095 57),Z5555,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z6788 u68 68),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4440,(R Z7589 u28 28),(R u71 Z748 71)⟩,⟨(R u127 Z1589 127),(R Z5174 u84 84),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2332,Z5634,Z2332,Z2332⟩,⟨Z3425,(R (R Z6877 u68 68) u119 119),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R (R Z7058 u28 28) u74 74),(R u65 Z30 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4714,(R Z7806 u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1814 u100 100),Z5295,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5759,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3863,Z7220,(R u71 Z321 71)⟩,⟨Z1182,(R Z4994 u100 100),Z1182,Z1182⟩,⟨Z1975,Z5496,Z1975,Z1975⟩,⟨(R u126 Z2816 126),(R Z6726 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z631,(R Z4208 u100 100),(R Z7446 u28 28),Z631⟩,⟨Z1389,(R Z5106 u84 84),Z1389,Z1389⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5575,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3107 108),(R Z6811 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u76 Z796 76),(R Z4476 u100 100),Z7618,(R u76 Z796 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5216,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u126 Z2391 126),(R Z5658 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3491,(R Z6898 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R Z7096 u74 74),(R u65 Z71 65)⟩,⟨Z1067,Z4926,Z1067,Z1067⟩,⟨Z1888,Z5423,Z1888,Z1888⟩,⟨Z2629,Z5786,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z369 71),Z3947,Z7272,(R u71 Z369 71)⟩,⟨Z1222,Z5015,Z1222,Z1222⟩,⟨(R u71 Z2016 71),Z5517,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z6747 u68 68) u74 74) u119 119),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),Z4350,(R Z7491 u28 28),(R u30 Z660 30)⟩,⟨(R u30 Z1450 30),(R Z5124 u84 84),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u108 Z2220 108),Z5598,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3325,(R Z6832 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z825 1),Z4520,(R Z7680 u52 52),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),Z5236,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2435 127),(R Z5676 u100 100),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3545,Z6940,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3786,(R (R Z7130 u28 28) u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1099 u54 54),Z4958,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1921,(R Z5443 u100 100),Z1921,Z1921⟩,⟨(R Z2664 u119 119),Z5824,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨Z458,Z4090,(R Z7355 u28 28),Z458⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5036,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2059,Z5535,Z2059,Z2059⟩,⟨(R u57 Z2947 57),(R Z6766 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4408,Z7532,(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5145 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5615,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3376,(R Z6856 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z895 90),Z4590,(R Z7725 u52 52),(R u90 Z895 90)⟩,⟨Z1731,(R Z5253 u100 100),Z1731,Z1731⟩,⟨Z2482,(R Z5695 u100 100),Z2482,Z2482⟩,⟨Z3619,Z6976,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,Z7017,(R u1 Z17 1)⟩,⟨Z943,Z4682,(R (R Z7761 u28 28) u52 52),Z943⟩,⟨Z1771,Z5279,Z1771,Z1771⟩,⟨(R u121 Z2541 121),Z5734,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z296,Z3833,Z7180,Z296⟩,⟨(R u7 Z1141 7),Z4981,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,Z5476,Z1960,Z1960⟩,⟨(R (R Z2767 u119 119) u125 125),Z5866,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z4170 u84 84),Z7417,(R u108 (R u76 Z591 76) 108)⟩,⟨Z1372,(R Z5065 u84 84),Z1372,Z1372⟩,⟨(R u121 Z2115 121),Z5560,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6793 u68 68),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z761,Z4448,(R Z7594 u28 28),Z761⟩,⟨(R u127 Z1594 127),(R Z5185 u84 84),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2342 u125 125),Z5639,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3441,(R Z6885 u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7065 u74 74),(R u65 Z34 65)⟩,⟨Z1025,(R Z4907 u84 84),(R Z7815 u52 52),Z1025⟩,⟨Z1819,Z5300,Z1819,Z1819⟩,⟨Z2596,Z5768,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z326 71),Z3875,Z7241,(R u71 Z326 71)⟩,⟨Z1191,(R Z4998 u100 100),Z1191,Z1191⟩,⟨(R u7 Z1984 7),Z5501,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2828,(R (R Z6731 u68 68) u74 74),Z2828,Z2828⟩⟩,⟨⟨Z644,Z4220,Z7454,Z644⟩,⟨Z1393,(R Z5110 u84 84),Z1393,Z1393⟩,⟨(R (R Z2187 u74 74) u122 122),Z5582,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z6816 u52 52) u68 68),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z800,(R Z4484 u100 100),(R Z7630 u52 52),Z800⟩,⟨Z1659,(R Z5223 u100 100),Z1659,Z1659⟩,⟨Z2401,(R Z5663 u100 100),Z2401,Z2401⟩,⟨Z3501,Z6910,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R Z7102 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1074,Z4930,Z1074,Z1074⟩,⟨Z1897,Z5429,Z1897,Z1897⟩,⟨(R Z2635 u52 52),Z5799,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4050 u84 84),Z7278,(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),Z5019,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2030,(R Z5522 u100 100),Z2030,Z2030⟩,⟨Z2917,(R Z6751 u68 68),Z2917,Z2917⟩⟩,⟨⟨(R u30 Z669 30),Z4356,(R Z7512 u28 28),(R u30 Z669 30)⟩,⟨(R Z1473 u61 61),(R (R Z5129 u84 84) u100 100),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 Z2224 108),Z5602,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3335,(R (R Z6838 u68 68) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z845 65),Z4532,(R Z7692 u28 28),(R u65 Z845 65)⟩,⟨Z1706,Z5240,Z1706,Z1706⟩,⟨(R u127 Z2441 127),(R Z5681 u100 100),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3572,Z6946,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3801,(R Z7146 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z4963,Z1108,Z1108⟩,⟨Z1925,(R Z5447 u100 100),Z1925,Z1925⟩,⟨Z2697,Z5833,Z2697,Z2697⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4099,Z7370,(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 Z1279 121),Z5040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2072,Z5539,Z2072,Z2072⟩,⟨(R u121 Z2957 121),(R Z6773 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4422 u100 100),Z7547,(R u7 Z719 7)⟩,⟨Z1554,(R Z5155 u84 84),Z1554,Z1554⟩,⟨Z2295,Z5620,Z2295,Z2295⟩,⟨Z3384,(R (R Z6861 u52 52) u68 68),Z3384,Z3384⟩⟩,⟨⟨Z909,Z4610,(R Z7738 u28 28),Z909⟩,⟨Z1744,Z5259,Z1744,Z1744⟩,⟨(R u108 Z2491 108),(R Z5700 u100 100),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3635,Z6986,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7030 u119 119),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),Z4699,Z7773,(R Z966 u84 84)⟩,⟨Z1788,Z5285,Z1788,Z1788⟩,⟨(R u121 Z2548 121),Z5740,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3840,Z7195,(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),Z4985,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1965,Z5482,Z1965,Z1965⟩,⟨(R u126 Z2800 126),(R Z6715 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z615,(R Z4180 u84 84),(R Z7432 u52 52),Z615⟩,⟨Z1378,(R Z5071 u84 84),Z1378,Z1378⟩,⟨(R u121 Z2123 121),Z5566,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3059 121),(R Z6800 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z4454,Z7606,(R (R Z780 u8 8) u12 12)⟩,⟨Z1614,Z5208,Z1614,Z1614⟩,⟨(R Z2347 u125 125),Z5645,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3447,(R Z6889 u74 74),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R Z7075 u74 74),(R u1 Z38 1)⟩,⟨Z1046,(R Z4915 u84 84),(R Z7826 u119 119),Z1046⟩,⟨(R (R Z1839 u44 44) u52 52),Z5307,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2605,Z5774,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z330 71),Z3915,(R Z7251 u28 28),(R u71 Z330 71)⟩,⟨Z1200,Z5003,Z1200,Z1200⟩,⟨(R u7 Z1992 7),(R Z5509 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2847 u63 63),(R (R Z6737 u68 68) u74 74),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z650,Z4235,Z7465,Z650⟩,⟨(R u76 Z1426 76),(R Z5116 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2208,(R Z5589 u100 100),Z2208,Z2208⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6821 u68 68),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z804,(R Z4492 u100 100),(R Z7645 u28 28),Z804⟩,⟨(R u1 Z1674 1),Z5227,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2423,(R Z5667 u100 100),Z2423,Z2423⟩,⟨Z3512,Z6924,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3773,(R Z7110 u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1078 30),Z4934,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1903,Z5434,Z1903,Z1903⟩,⟨Z2647,Z5809,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z398 1),Z4069,(R Z7297 u28 28),(R u1 Z398 1)⟩,⟨(R Z1233 u84 84),Z5024,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2042,(R Z5526 u100 100),Z2042,Z2042⟩,⟨(R (R Z2926 u119 119) u128 128),(R Z6756 u68 68),(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨Z693,Z4372,(R Z7520 u52 52),Z693⟩,⟨Z1490,(R (R Z5133 u84 84) u100 100),Z1490,Z1490⟩,⟨Z2241,Z5606,Z2241,Z2241⟩,⟨Z3352,(R (R Z6842 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z853 65),Z4556,Z7705,(R u65 Z853 65)⟩,⟨Z1715,Z5244,Z1715,Z1715⟩,⟨Z2449,(R Z5685 u100 100),Z2449,Z2449⟩,⟨Z3595,(R Z6961 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z267,Z3808,(R (R Z7151 u74 74) u119 119),Z267⟩,⟨Z1118,Z4968,Z1118,Z1118⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5452 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2715 u84 84) u100 100),Z5843,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨Z512,Z4116,Z7380,Z512⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5045,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2079 u100 100),Z5544,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6780 u68 68),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z725 7),Z4426,(R Z7568 u28 28),(R u7 Z725 7)⟩,⟨(R Z1577 u63 63),(R Z5163 u84 84),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5625,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3390,(R Z6866 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z918,Z4628,(R Z7745 u28 28),Z918⟩,⟨Z1757,Z5263,Z1757,Z1757⟩,⟨(R Z2504 u128 128),Z5710,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3647,(R Z6992 u28 28),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3658,(R Z6998 u28 28),(R u1 Z7 1)⟩,⟨Z928,Z4654,(R Z7751 u28 28),Z928⟩,⟨(R Z1762 u100 100),Z5269,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2518 57),Z5723,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z288,Z3824,(R (R Z7157 u74 74) u119 119),Z288⟩,⟨(R Z1127 u94 94),Z4973,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1952,Z5460,Z1952,Z1952⟩,⟨Z2735,Z5850,Z2735,Z2735⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4142 u84 84) u100 100),Z7402,(R u76 Z522 76)⟩,⟨Z1358,Z5052,Z1358,Z1358⟩,⟨(R u57 Z2089 57),Z5549,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),(R Z6785 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4432,Z7583,(R u71 Z742 71)⟩,⟨(R u127 Z1583 127),(R Z5170 u84 84),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2323,Z5630,Z2323,Z2323⟩,⟨Z3418,(R (R Z6873 u68 68) u119 119),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R Z7050 u74 74),(R u65 Z27 65)⟩,⟨Z973,Z4709,Z7800,Z973⟩,⟨Z1805,Z5290,Z1805,Z1805⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5750,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3860,Z7210,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z4991 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1972,Z5492,Z1972,Z1972⟩,⟨(R u126 Z2812 126),(R Z6723 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z625,Z4201,(R Z7442 u52 52),Z625⟩,⟨Z1386,(R (R Z5103 u84 84) u100 100),Z1386,Z1386⟩,⟨Z2136,Z5572,Z2136,Z2136⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z6808 u28 28) u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z788,(R Z4470 u100 100),Z7613,Z788⟩,⟨Z1640,Z5213,Z1640,Z1640⟩,⟨(R u126 Z2386 126),(R Z5654 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3473,(R Z6894 u74 74),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3752,(R Z7088 u74 74),(R u1 Z44 1)⟩,⟨Z1054,Z4923,Z1054,Z1054⟩,⟨Z1876,Z5420,Z1876,Z1876⟩,⟨(R Z2612 u122 122),Z5781,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u71 Z363 71),Z3935,Z7267,(R u71 Z363 71)⟩,⟨Z1210,Z5012,Z1210,Z1210⟩,⟨(R u71 Z2007 71),Z5514,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R (R Z6743 u68 68) u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u30 Z655 30),(R Z4322 u100 100),(R Z7472 u52 52),(R u30 Z655 30)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5121 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u108 Z2216 108),(R Z5594 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3319,(R (R Z6829 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z819 1),(R Z4502 u100 100),Z7668,(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),Z5232,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,(R Z5673 u100 100),Z2429,Z2429⟩,⟨Z3524,(R Z6936 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3782,(R Z7123 u74 74),(R (R Z166 u8 8) u12 12)⟩,⟨(R u30 Z1087 30),Z4955,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1914,Z5439,Z1914,Z1914⟩,⟨(R Z2660 u119 119),Z5819,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u65 Z431 65),Z4083,(R Z7322 u28 28),(R u65 Z431 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5031,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2054 u8 8),Z5532,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z2941 57),(R (R Z6762 u52 52) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4400,(R Z7526 u28 28),(R (R Z704 u74 74) u94 94)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5141 u84 84),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5612,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3372,(R Z6848 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z877,Z4571,Z7713,Z877⟩,⟨Z1724,(R Z5250 u100 100),Z1724,Z1724⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5691 u100 100),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3611,Z6968,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3666,Z7009,(R u1 Z14 1)⟩,⟨Z938,Z4674,(R (R Z7757 u28 28) u52 52),Z938⟩,⟨Z1767,Z5274,Z1767,Z1767⟩,⟨Z2530,Z5730,Z2530,Z2530⟩⟩,⟨⟨Z293,Z3829,(R (R Z7165 u52 52) u74 74),Z293⟩,⟨(R u7 Z1135 7),Z4977,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1956,Z5469,Z1956,Z1956⟩,⟨Z2755,Z5860,Z2755,Z2755⟩⟩,⟨⟨Z545,(R Z4154 u84 84),(R Z7413 u28 28),Z545⟩,⟨(R Z1365 u28 28),(R (R Z5061 u84 84) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2097 57),Z5556,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),(R Z6790 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4442,(R Z7590 u28 28),(R u71 Z749 71)⟩,⟨Z1590,(R Z5175 u84 84),Z1590,Z1590⟩,⟨Z2334,Z5635,Z2334,Z2334⟩,⟨Z3427,(R (R Z6881 u52 52) u68 68),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7060 u74 74),(R u65 Z31 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4716,Z7809,(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1815 u100 100),Z5296,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2589,Z5762,Z2589,Z2589⟩⟩,⟨⟨(R u71 Z322 71),Z3864,Z7222,(R u71 Z322 71)⟩,⟨Z1183,(R Z4995 u100 100),Z1183,Z1183⟩,⟨Z1976,Z5497,Z1976,Z1976⟩,⟨(R u126 Z2818 126),(R Z6728 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z632,Z4210,(R Z7448 u28 28),Z632⟩,⟨Z1390,(R Z5107 u84 84),Z1390,Z1390⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5578,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u108 Z3117 108),(R Z6812 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u76 Z797 76),(R Z4477 u100 100),(R Z7621 u52 52),(R u76 Z797 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5218,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u126 Z2393 126),(R Z5659 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3495,(R (R Z6899 u52 52) u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3757,(R (R Z7097 u28 28) u74 74),Z88⟩,⟨Z1070,Z4927,Z1070,Z1070⟩,⟨Z1893,Z5424,Z1893,Z1893⟩,⟨Z2632,Z5790,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z370 71),Z3955,Z7273,(R u71 Z370 71)⟩,⟨Z1223,Z5016,Z1223,Z1223⟩,⟨(R u71 Z2018 71),Z5518,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z6748 u68 68),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z663,Z4351,Z7494,Z663⟩,⟨(R u30 Z1453 30),(R Z5125 u84 84),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u108 Z2221 108),Z5599,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3326,(R Z6833 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z827 1),Z4526,(R (R Z7687 u52 52) u119 119),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),Z5237,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2437 127),(R Z5677 u100 100),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3547,Z6941,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3787,(R (R Z7132 u28 28) u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,Z4959,Z1103,Z1103⟩,⟨Z1922,(R Z5444 u100 100),Z1922,Z1922⟩,⟨(R Z2665 u119 119),Z5825,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4094,(R Z7357 u28 28),(R (R Z461 u12 12) u26 26)⟩,⟨(R u121 Z1274 121),Z5037,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2064,Z5536,Z2064,Z2064⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6769 u28 28) u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z713 7),Z4412,Z7539,(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5146 u84 84),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5617,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3378,(R Z6857 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u90 Z899 90),Z4592,(R Z7734 u28 28),(R u90 Z899 90)⟩,⟨Z1732,(R Z5254 u100 100),Z1732,Z1732⟩,⟨(R u108 Z2485 108),(R Z5696 u100 100),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3620,(R Z6982 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7019,(R u1 Z18 1)⟩,⟨Z956,Z4695,(R (R Z7762 u28 28) u119 119),Z956⟩,⟨Z1773,Z5281,Z1773,Z1773⟩,⟨(R u121 Z2542 121),Z5736,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z297,Z3835,Z7181,Z297⟩,⟨(R u7 Z1143 7),Z4982,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1961,Z5477,Z1961,Z1961⟩,⟨(R (R Z2769 u119 119) u125 125),Z5869,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u76 (R (R Z593 u68 68) u74 74) 76),(R Z4172 u84 84),Z7418,(R u76 (R (R Z593 u68 68) u74 74) 76)⟩,⟨Z1374,(R Z5066 u84 84),Z1374,Z1374⟩,⟨(R u121 Z2117 121),Z5562,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z6796 u28 28) u68 68),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z768,Z4449,(R (R Z7595 u28 28) u52 52),Z768⟩,⟨(R u127 Z1595 127),(R Z5187 u84 84),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2344 u125 125),Z5640,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3443,(R Z6886 u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7069 u74 74),Z35⟩,⟨Z1028,(R Z4908 u84 84),(R (R Z7817 u52 52) u119 119),Z1028⟩,⟨Z1822,Z5301,Z1822,Z1822⟩,⟨Z2598,Z5770,Z2598,Z2598⟩⟩,⟨⟨(R u71 Z327 71),Z3881,Z7243,(R u71 Z327 71)⟩,⟨Z1193,(R Z4999 u100 100),Z1193,Z1193⟩,⟨(R u7 Z1986 7),Z5503,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2829,(R (R Z6732 u68 68) u74 74),Z2829,Z2829⟩⟩,⟨⟨Z646,Z4222,(R Z7459 u52 52),Z646⟩,⟨(R u90 Z1421 90),(R Z5112 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2189,Z5584,Z2189,Z2189⟩,⟨(R u127 Z3256 127),(R (R Z6817 u68 68) u119 119),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z801 76),(R Z4486 u100 100),(R Z7633 u28 28),(R u76 Z801 76)⟩,⟨(R u1 Z1663 1),Z5224,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,(R Z5664 u100 100),Z2402,Z2402⟩,⟨Z3503,Z6912,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3761,(R Z7104 u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1075,Z4931,Z1075,Z1075⟩,⟨Z1899,(R Z5431 u100 100),Z1899,Z1899⟩,⟨(R Z2637 u52 52),Z5802,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u1 Z392 1),Z4056,(R Z7285 u52 52),(R u1 Z392 1)⟩,⟨(R Z1230 u84 84),Z5021,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2035,(R Z5523 u100 100),Z2035,Z2035⟩,⟨Z2920,(R Z6753 u68 68),Z2920,Z2920⟩⟩,⟨⟨Z680,Z4358,Z7514,Z680⟩,⟨Z1484,(R (R Z5130 u84 84) u100 100),Z1484,Z1484⟩,⟨Z2226,Z5603,Z2226,Z2226⟩,⟨Z3337,(R (R Z6839 u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z847 65),Z4534,(R Z7694 u28 28),(R u65 Z847 65)⟩,⟨Z1712,Z5241,Z1712,Z1712⟩,⟨(R u127 Z2443 127),(R Z5682 u100 100),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3574,Z6948,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3803,(R Z7147 u74 74),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1112,Z4964,Z1112,Z1112⟩,⟨Z1928,(R Z5448 u100 100),Z1928,Z1928⟩,⟨Z2703,Z5835,Z2703,Z2703⟩⟩,⟨⟨Z493,Z4102,Z7372,Z493⟩,⟨(R u121 Z1280 121),Z5042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2076,Z5540,Z2076,Z2076⟩,⟨(R u121 Z2961 121),(R Z6774 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4423 u100 100),Z7549,(R u7 Z720 7)⟩,⟨Z1556,(R Z5158 u84 84),Z1556,Z1556⟩,⟨Z2306,Z5621,Z2306,Z2306⟩,⟨Z3385,(R (R Z6862 u68 68) u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u90 Z910 90),Z4614,(R (R Z7739 u28 28) u52 52),(R u90 Z910 90)⟩,⟨Z1746,Z5260,Z1746,Z1746⟩,⟨(R u108 Z2493 108),(R Z5702 u100 100),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3642,Z6987,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R Z7034 u52 52),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),Z4700,(R Z7774 u52 52),(R Z967 u84 84)⟩,⟨Z1790,Z5286,Z1790,Z1790⟩,⟨(R u121 Z2550 121),Z5741,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3841,Z7197,(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),Z4986,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1966,Z5484,Z1966,Z1966⟩,⟨(R u126 Z2803 126),(R Z6716 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z618,(R Z4182 u84 84),(R Z7434 u28 28),Z618⟩,⟨Z1379,(R Z5088 u84 84),Z1379,Z1379⟩,⟨(R u121 Z2125 121),Z5567,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3060 121),(R Z6801 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z782 u8 8),Z4455,Z7607,(R Z782 u8 8)⟩,⟨(R u30 Z1620 30),Z5209,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2377 126),Z5647,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3469,(R Z6890 u74 74),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R Z7077 u74 74),(R u1 Z39 1)⟩,⟨Z1047,(R Z4917 u84 84),(R Z7830 u52 52),Z1047⟩,⟨(R (R Z1842 u44 44) u52 52),Z5308,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2607 u122 122),Z5775,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3918,(R Z7252 u28 28),(R u71 Z331 71)⟩,⟨(R Z1203 u8 8),Z5006,(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u7 Z1993 7),Z5510,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2848,(R (R (R Z6738 u28 28) u68 68) u74 74),Z2848,Z2848⟩⟩,⟨⟨Z651,Z4238,(R Z7466 u52 52),Z651⟩,⟨Z1427,(R Z5117 u84 84),Z1427,Z1427⟩,⟨Z2209,(R Z5590 u100 100),Z2209,Z2209⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R Z6822 u68 68),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z808,(R Z4494 u100 100),(R Z7647 u28 28),Z808⟩,⟨(R u1 Z1675 1),Z5228,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2425 u63 63),(R Z5668 u100 100),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3515,Z6925,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z157,Z3775,(R Z7111 u74 74),Z157⟩,⟨Z1079,Z4935,Z1079,Z1079⟩,⟨Z1905,Z5435,Z1905,Z1905⟩,⟨Z2648,Z5811,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z402 1),Z4071,Z7299,(R u1 Z402 1)⟩,⟨(R Z1234 u84 84),Z5025,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2044,(R Z5527 u100 100),Z2044,Z2044⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z6757 u68 68),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4374 u100 100),(R Z7522 u28 28),(R (R Z699 u74 74) u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5134 u84 84) u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 Z2269 108),Z5608,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3353,(R (R Z6843 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z854 65),Z4564,Z7706,(R u65 Z854 65)⟩,⟨Z1717,Z5245,Z1717,Z1717⟩,⟨Z2454,(R Z5687 u100 100),Z2454,Z2454⟩,⟨Z3596,Z6963,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3818,(R Z7152 u74 74),(R Z268 u8 8)⟩,⟨Z1121,Z4969,Z1121,Z1121⟩,⟨(R (R Z1948 u46 46) u54 54),Z5454,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2716 u84 84) u100 100),Z5844,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4130 u84 84),(R Z7390 u52 52),(R Z514 u12 12)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5047,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2081 u100 100),Z5545,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3018,(R Z6781 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z733 71),Z4427,Z7570,(R u71 Z733 71)⟩,⟨(R Z1578 u63 63),(R Z5165 u84 84),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5626,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3412,(R (R Z6867 u52 52) u68 68),Z3412,Z3412⟩⟩,⟨⟨Z919,Z4630,(R (R Z7746 u28 28) u52 52),Z919⟩,⟨Z1758,Z5264,Z1758,Z1758⟩,⟨Z2507,Z5711,Z2507,Z2507⟩,⟨Z3649,(R Z6993 u28 28),Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41838 ok41838)
