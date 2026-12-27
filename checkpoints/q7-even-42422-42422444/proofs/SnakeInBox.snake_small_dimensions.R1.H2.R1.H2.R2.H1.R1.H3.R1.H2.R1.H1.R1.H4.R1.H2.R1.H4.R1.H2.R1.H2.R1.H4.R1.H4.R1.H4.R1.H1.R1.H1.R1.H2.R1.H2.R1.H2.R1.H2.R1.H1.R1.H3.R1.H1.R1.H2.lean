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
private def s35561 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211615) (lf 828753601236353050) (lf 90117)) (node (lf 56628003266595) (lf 963856087936204828) (lf 56628003266595) (lf 56628003266595)) (node (lf 1035945575395639430) (lf 9150666024534118629430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 130307766132901) (lf 122052099080200) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 95118293082253) (lf 774704907143184412) (lf 7305766427282834440228) (lf 95118293082253)) (node (lf 11879702699) (lf 918836583665713192) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 1008911876090298432) (lf 5436465223) (lf 5436465223)) (node (lf 16175128751) (lf 936845484885409800) (lf 16175128751) (lf 16175128751))) (node (node (lf 84023517546408279781031942) (lf 918839886160166976) (lf 999906881764573252) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 8855256905078282829868) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 1080980466318344264) (lf 1761367) (lf 1761367)) (node (lf 16712016057) (lf 7305649320498383061004) (lf 16712016057) (lf 16712016057))) (node (node (lf 14966579355) (lf 1080992560946429963) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 9150593961442522431532) (lf 106115691323553) (lf 106115691323553)) (node (lf 8265136760400524181660) (lf 9150621005030519259220) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3162407) (lf 891806189405683732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3539301) (lf 7010501426313609642016) (lf 1204359)) (node (lf 1333088032240467976) (lf 8043735265026314502172) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 99740291233317385855918090) (lf 1008908577555415098) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16577798375) (lf 747682203089190920) (lf 16577798375) (lf 16577798375))) (node (node (lf 647215) (lf 105562176487464) (lf 909828290939273254) (lf 647215)) (node (lf 62125695672361) (lf 1035933474257109032) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412361) (lf 8043735284817523802176) (lf 53331750412361) (lf 53331750412361)) (node (lf 202317723467824) (lf 891820483057057800) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 85232590957989897410068490) (lf 116557292929096) (lf 1044949475510583358) (lf 85232590957989897410068490)) (node (lf 2039993) (lf 7896071249239915102252) (lf 2039993) (lf 2039993)) (node (lf 14967038103) (lf 1053965465221333064) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 8191147079233580695564) (lf 3350935) (lf 3350935))) (node (node (lf 12953329821) (lf 7084324429206577840156) (lf 12953329821) (lf 12953329821)) (node (lf 13624729795) (lf 8412553067204515938358) (lf 13624729795) (lf 13624729795)) (node (lf 15101321423) (lf 8634085152666482901082) (lf 15101321423) (lf 15101321423)) (node (lf 3408183) (lf 909835981346619412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 1044931881311010848) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 8634058096983858167836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921925) (lf 8265096210403906191418) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093924) (lf 936836688792256520) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7600842271574581133446) (lf 918828891043889196) (lf 828759099868315690) (lf 7600842271574581133446)) (node (lf 8855301943827497320592) (lf 1026937269984591912) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008921229322190992) (lf 8486484164185122619456) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 679987) (lf 720652908340871180) (lf 679987) (lf 679987))) (node (node (lf 1946378261) (lf 1008918475777507404) (lf 1946378261) (lf 1946378261)) (node (lf 855786745484361882) (lf 1080958476085690412) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2040033) (lf 8634040108973627719756) (lf 2040033) (lf 2040033)) (node (lf 3162383) (lf 1044943974596919308) (lf 3162383) (lf 3162383))) (node (node (lf 3422871587) (lf 7822239228152575868956) (lf 3422871587) (lf 3422871587)) (node (lf 55530505150469) (lf 963870381587365942) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321377) (lf 9150621013826612281444) (lf 15101321377) (lf 15101321377)) (node (lf 3342663) (lf 7305649325995941199894) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188989884648439812) (lf 3416479) (lf 7674755349754201849888) (lf 1188989884648439812)) (node (lf 130303739125901) (lf 864785690750451752) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 8412724206189379584058) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726117) (lf 891803990382395400) (lf 15906726117) (lf 15906726117))) (node (node (lf 14161207443) (lf 1053942377423388726) (lf 1044939578966261808) (lf 14161207443)) (node (lf 12349489316) (lf 1117015860944044072) (lf 12349489316) (lf 12349489316)) (node (lf 14295916739) (lf 9150639008433912496192) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 6125012663782550487052) (lf 2040055) (lf 2040055))) (node (node (lf 2214846491) (lf 1035947770123173978) (lf 2214846491) (lf 2214846491)) (node (lf 12953575611) (lf 8855392013067104190508) (lf 12953575611) (lf 12953575611)) (node (lf 120410684874907) (lf 9150639015030982262860) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 882793492458504212) (lf 3326231) (lf 3326231))) (node (node (lf 88255274378863047984037892) (lf 8633913981795782049820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 891789696731021320) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 7453367393773962166294) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 155659) (lf 3342687) (lf 936849887898239002) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1035913683047874588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 7896071256936496496698) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062977070778040484) (lf 738672804676943880) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 112710479093893) (lf 85771235688476) (lf 7674737337554715590692) (lf 112710479093893)) (node (lf 11745452199) (lf 1008908577555300392) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 1080969471201968192) (lf 6375989319) (lf 6375989319)) (node (lf 15772475599) (lf 107764488110088) (lf 15772475599) (lf 15772475599))) (node (node (lf 7896026205551422750854) (lf 981890280943468608) (lf 999907981276201030) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 7822257251347178405932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65427317907527) (lf 1026938369496236104) (lf 65427317907527) (lf 65427317907527)) (node (lf 2023647) (lf 7305658327697637818380) (lf 2023647) (lf 2023647))) (node (node (lf 1318945) (lf 774704900767809564) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 9150611975841031946284) (lf 106115624272032) (lf 106115624272032)) (node (lf 53332690001951) (lf 8412697199984778100822) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457321) (lf 936845484885409812) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3457383) (lf 828753601639006240) (lf 1335435)) (node (lf 32438613270563) (lf 8634031075386093895708) (lf 32438613270563) (lf 32438613270563)) (node (lf 129206509478091) (lf 1080966172667084858) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805324288167) (lf 909811792090447880) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1302673) (lf 117656804573224) (lf 7305793449980110340134) (lf 1302673)) (node (lf 11216124826914795126824) (lf 112155286896680) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 62128917192781) (lf 8634031095177303195712) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175145137) (lf 127556502716424) (lf 16175145137) (lf 16175145137))) (node (node (lf 120407060603027) (lf 117656804573256) (lf 1044946177378304068) (lf 120407060603027)) (node (lf 3959840795) (lf 8486367059599694495788) (lf 3959840795) (lf 3959840795)) (node (lf 118211661586583) (lf 1080989262411497544) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 891813890684928012) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454621) (lf 7895981168451274506268) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 7527136373262611120182) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 8855464095949909688410) (lf 14967070927) (lf 14967070927)) (node (lf 3309887) (lf 936859778536783892) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221601413) (lf 3506547) (lf 936849888300892192) (lf 13221601413)) (node (lf 3288703019) (lf 8634085118581622439964) (lf 3288703019) (lf 3288703019)) (node (lf 1495239061920104516) (lf 8855392020763685584954) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 58830516477995) (lf 101166075904008) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 11879587985) (lf 981879285827190828) (lf 127555698245674) (lf 11879587985)) (node (lf 3959873587) (lf 1026938369496236072) (lf 3959873587) (lf 3959873587)) (node (lf 1080987069898653840) (lf 8412724209487914467392) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2023603) (lf 792710503452540940) (lf 2023603) (lf 2023603))) (node (node (lf 2214830093) (lf 1026937272333533268) (lf 2214830093) (lf 2214830093)) (node (lf 532525) (lf 8043699245025388494892) (lf 532525) (lf 532525)) (node (lf 52232909840411) (lf 8634058123372137234508) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293455) (lf 882787994900283412) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 8412535038512355262492) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311491) (lf 1116992771199664182) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890896033) (lf 8855491124144743727206) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162443) (lf 7305658333195195957270) (lf 3162443) (lf 3162443)))) (node (node (node (lf 221195) (lf 100064618266635) (lf 7674593222366639472676) (lf 221195)) (node (lf 130303739076749) (lf 963864884028997672) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 8634103149472806371386) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175177933) (lf 127554489204744) (lf 16175177933) (lf 16175177933))) (node (node (lf 46731190509587) (lf 1116992772475125814) (lf 8191237171017337569328) (lf 46731190509587)) (node (lf 1499191) (lf 1117021358502264872) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 981896874993221704) (lf 14430134419) (lf 14430134419)) (node (lf 2023639) (lf 6051252709085342334988) (lf 2023639) (lf 2023639))) (node (node (lf 2080595991) (lf 1053965467167572064) (lf 2080595991) (lf 2080595991)) (node (lf 12953575583) (lf 8634040091381441675308) (lf 12953575583) (lf 12953575583)) (node (lf 990912328639266970) (lf 9150548947436481200212) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277083) (lf 747687700647411732) (lf 3277083) (lf 3277083))) (node (node (lf 11611185285) (lf 7527136358968959959068) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 8412724203990356328502) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772442819) (lf 127552744161288) (lf 15772442819) (lf 15772442819)) (node (lf 3473749) (lf 7453376400973216923670) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 1044942876024799258) (lf 548883)) (node (lf 1035927981061849222) (lf 7822338307344378200092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1477220814650114056) (lf 8486367067296275890234) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 56631493189671) (lf 855766396733407240) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 7527046280383705464964) (lf 1008892087498440732) (lf 828755801064947750) (lf 7527046280383705464964)) (node (lf 1433767) (lf 1116994970222805032) (lf 1433767) (lf 1433767)) (node (lf 1712335) (lf 8043699256020504772672) (lf 1712335) (lf 1712335)) (node (lf 1892559) (lf 122058139484168) (lf 1892559) (lf 1892559))) (node (node (lf 12349341846) (lf 1053947873035026439) (lf 999913478834339920) (lf 12349341846)) (node (lf 12953526455) (lf 8412553061706957799468) (lf 12953526455) (lf 12953526455)) (node (lf 12618104422856248672326) (lf 1008926169741606984) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16510599358) (lf 1044926382410612748) (lf 16510599358) (lf 16510599358))) (node (node (lf 1297089471455674396) (lf 954848888546983964) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 4765294659) (lf 9150666019036560490540) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393488019486) (lf 8634103164865969160278) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244331) (lf 114361557975060) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3457387) (lf 7674593220167616217120) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 8265105201110486532124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 8043699252721969889338) (lf 120410416439491) (lf 120410416439491)) (node (lf 9076843046387410583718) (lf 747685501624123400) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433739) (lf 126452897726504) (lf 7674737338654227218470) (lf 1433739)) (node (lf 132504104607919) (lf 128649974579240) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473473078771788) (lf 8265105220901695832128) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 132507057660081) (lf 127556636950536) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 8043492070650799079562) (lf 125353386082376) (lf 1044949476047454278) (lf 8043492070650799079562)) (node (lf 105015911276715) (lf 918828887084433452) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101255893) (lf 1117019159478976584) (lf 15101255893) (lf 15101255893)) (node (lf 3293449) (lf 7305766414088694906892) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454609) (lf 8486276978811053899804) (lf 123708011454609) (lf 123708011454609)) (node (lf 46734143692867) (lf 8265006136212335362102) (lf 46734143692867) (lf 46734143692867)) (node (lf 1843297) (lf 9150666044325327929434) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 127558247759892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3408249) (lf 1044939577892519968) (lf 188423)) (node (lf 3020251149) (lf 8855464061865049227292) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082885) (lf 8634040099078023069754) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630361895557480490) (lf 936838887815544840) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1204243) (lf 1116987274648551468) (lf 1044949474168406058) (lf 1204243)) (node (lf 1466531) (lf 1026940568519524392) (lf 1466531) (lf 1466531)) (node (lf 5704933443) (lf 9150593972437638709312) (lf 5704933443) (lf 5704933443)) (node (lf 135255098540210) (lf 891789696731086860) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 121506572230797) (lf 1080980467862077524) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244535) (lf 8855355984270085161004) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224209946) (lf 8634085144969901506636) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 747682203089190932) (lf 3227925) (lf 3227925))) (node (node (lf 15235080355) (lf 837755297430192156) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311429) (lf 8633995060882726027318) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 76967156219912) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 7305703369191469744150) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1269899) (lf 116557292929035) (lf 7231916400593078714404) (lf 1269899)) (node (lf 1062946280693858444) (lf 1053936877918584872) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132676) (lf 9150620990736868098106) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 891806189405683720) (lf 15906480301) (lf 15906480301))) (node (node (lf 1243039678052057092) (lf 918836587893719098) (lf 1044943977012838448) (lf 1243039678052057092)) (node (lf 11437512784544503578662) (lf 819749695013699628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 1080976068271767624) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7231844329804901122060) (lf 16577650871) (lf 16577650871))) (node (node (lf 6375596055) (lf 1035953267949748324) (lf 6375596055) (lf 6375596055)) (node (lf 12819325087) (lf 8412697176895033917484) (lf 12819325087) (lf 12819325087)) (node (lf 14832853197) (lf 8412724220483030745172) (lf 14832853197) (lf 14832853197)) (node (lf 3211553) (lf 999889283538255892) (lf 3211553) (lf 3211553))) (node (node (lf 1026915284114751620) (lf 8265006121918684200988) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217785703672605851654) (lf 8634103147273783115830) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 195719848542276) (lf 91262015406088) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424599) (lf 7674755344256643710998) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 6125057710773940551712) (lf 1138821)) (node (lf 22542605918217) (lf 8486421093999130017820) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829174300739) (lf 918836583665827898) (lf 58829174300739) (lf 58829174300739)) (node (lf 13208400238163494748198) (lf 936831191234035720) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 385035) (lf 1116978478823964700) (lf 1044931881713664038) (lf 385035)) (node (lf 35737416622121) (lf 963875879145439272) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 8633995066380284166208) (lf 14966972615) (lf 14966972615)) (node (lf 24696987728) (lf 909831583300042760) (lf 24696987728) (lf 24696987728))) (node (node (lf 50031738707987) (lf 1116998270033264704) (lf 8191237178713918963774) (lf 50031738707987)) (node (lf 136902151184567) (lf 9150422824656682041388) (lf 136902151184567) (lf 136902151184567)) (node (lf 14430134471) (lf 1080983764853276744) (lf 14430134471) (lf 14430134471)) (node (lf 3227907) (lf 7231916387398939181068) (lf 3227907) (lf 3227907))) (node (node (lf 10805829789) (lf 1053928081825529884) (lf 10805829789) (lf 10805829789)) (node (lf 13356277955) (lf 7822257256844736544822) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 8855491115348650704982) (lf 15101321435) (lf 15101321435)) (node (lf 3244337) (lf 891820483057057812) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3441009) (lf 828759099197227040) (lf 2483101701)) (node (lf 129205167022243) (lf 8855401011470265925660) (lf 129205167022243) (lf 129205167022243)) (node (lf 8634058124478226456714) (lf 8855355991966666555450) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136905372803301) (lf 855771894291628040) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695879) (lf 136348770959400) (lf 1044946175365038118) (lf 1695879)) (node (lf 132504104607889) (lf 1026932871938015272) (lf 132504104607889) (lf 132504104607889)) (node (lf 132506252353741) (lf 8855401031261475225664) (lf 132506252353741) (lf 132506252353741)) (node (lf 974931) (lf 127557308121096) (lf 974931) (lf 974931))) (node (node (lf 18143888236565) (lf 128652189450312) (lf 1044957173300052048) (lf 18143888236565)) (node (lf 104466155454634) (lf 1008900880974020652) (lf 104466155454634) (lf 104466155454634)) (node (lf 2040023) (lf 8265096220299510841420) (lf 2040023) (lf 2040023)) (node (lf 3244301) (lf 7674728317161321299980) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 6863008536317934354460) (lf 2885984291) (lf 2885984291)) (node (lf 46734412161093) (lf 8855301946572114755638) (lf 46734412161093) (lf 46734412161093)) (node (lf 193520556703776) (lf 9150621011627589025888) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162439) (lf 7231844335302459260950) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3506553) (lf 1044942876427452448) (lf 1368199)) (node (lf 97318390292645) (lf 8855491083462813499420) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 8412697184591615311930) (lf 121509793849541) (lf 121509793849541)) (node (lf 15772246187) (lf 792724797103849480) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812127763) (lf 963870384875814966) (lf 936849889374634032) (lf 1812127763)) (node (lf 12282388627) (lf 1026943867054456872) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 9150611986836148224064) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 127552744226828) (lf 8121147447) (lf 8121147447))) (node (node (lf 990879889489084556) (lf 1080981567642140758) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732412989545260630046) (lf 8265096202707324796972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 121510733373595) (lf 8855464088253328293964) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 936833390257324052) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 8043618171436002656284) (lf 1351717) (lf 1351717)) (node (lf 1026932878448541828) (lf 8265105215404137693238) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181459523) (lf 747674506507681800) (lf 7181459523) (lf 7181459523)) (node (lf 3178833) (lf 891813891356016662) (lf 3178833) (lf 3178833)))) (node (node (node (lf 42334217805837) (lf 126452897726475) (lf 882806693040783396) (lf 42334217805837)) (node (lf 4228259887) (lf 1035927976698888232) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 918839882200711232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175161551) (lf 855780690384781320) (lf 16175161551) (lf 16175161551))) (node (node (lf 47832447049751) (lf 1116994971498381370) (lf 936853188446388286) (lf 47832447049751)) (node (lf 101717107957927) (lf 8043600165833586163756) (lf 101717107957927) (lf 101717107957927)) (node (lf 186922681532436) (lf 1008922871206674504) (lf 186922681532436) (lf 186922681532436)) (node (lf 25233924214) (lf 8191075021639542636556) (lf 25233924214) (lf 25233924214))) (node (node (lf 12819112095) (lf 1117019160485757030) (lf 12819112095) (lf 12819112095)) (node (lf 4362477601) (lf 9150566939844758159404) (lf 4362477601) (lf 4362477601)) (node (lf 15101304989) (lf 8634103163766457532500) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 891803990382395412) (lf 3326241) (lf 3326241))) (node (node (lf 30239724216359) (lf 8855301932278463594524) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044291) (lf 8855473083357955145782) (lf 127008023044291) (lf 127008023044291)) (node (lf 128108474425541) (lf 107756703088648) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440987) (lf 828750302701420570) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 7305658335394219212826) (lf 155653)) (node (lf 56628540137507) (lf 981870486714122268) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035945575865442438) (lf 864793387868880954) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108474179749) (lf 15569420296) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479126669) (lf 819740903416971292) (lf 7305793448880598712356) (lf 112710479126669)) (node (lf 11879702695) (lf 954865381221548072) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 1026926274868215872) (lf 6376005711) (lf 6376005711)) (node (lf 1974479) (lf 999895880608120840) (lf 1974479) (lf 1974479))) (node (node (lf 12282159251) (lf 954868683179196480) (lf 127556503666756) (lf 12282159251)) (node (lf 105015642742935) (lf 7084387488397454164012) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641470535) (lf 1117009263874179144) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905708339384) (lf 7674584201973245181964) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 12819095703) (lf 1117021359509012586) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 8486529189186280128556) (lf 106115288670369) (lf 106115288670369)) (node (lf 1826911) (lf 8855491114249139077204) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 882802288551657492) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3359079) (lf 7305649331493499338784) (lf 1335431)) (node (lf 1333091880732491784) (lf 8265096193911231774748) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 99740291233317385788735498) (lf 1026922976333332538) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 101165404733448) (lf 15638257863) (lf 15638257863))) (node (node (lf 9961593105864873558022) (lf 9060286504) (lf 936849888703545382) (lf 9961593105864873558022)) (node (lf 62126769446957) (lf 1053947873035026472) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 8265096213702441074752) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177961) (lf 909834881834975240) (lf 16175177961) (lf 16175177961))) (node (node (lf 102815008792731) (lf 116553870278667) (lf 8191246189211708604484) (lf 102815008792731)) (node (lf 16711688377) (lf 8043645201829859950636) (lf 16711688377) (lf 16711688377)) (node (lf 16577650887) (lf 1117015860944044104) (lf 16577650887) (lf 16577650887)) (node (lf 3482023) (lf 1044931879968833548) (lf 3482023) (lf 3482023))) (node (node (lf 15100813469) (lf 774704902646890524) (lf 15100813469) (lf 15100813469)) (node (lf 14161600707) (lf 8633913996089433210934) (lf 14161600707) (lf 14161600707)) (node (lf 15101321375) (lf 9150593986731289870426) (lf 15101321375) (lf 15101321375)) (node (lf 3522871) (lf 936857579513495572) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 855785095008075808) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 9150566931048665137180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535388921869) (lf 8412670162993851039802) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355549880550) (lf 999887084514967560) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10805715085) (lf 918828891312324652) (lf 7305703380186586021930) (lf 10805715085)) (node (lf 1080969475564880016) (lf 1053958868151468072) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1080978823360118928) (lf 8634058116775067467840) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1666396739890462770) (lf 738667307118788620) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1946378253) (lf 1026932874287022156) (lf 1946378253) (lf 1946378253)) (node (lf 532539) (lf 1116987273641525292) (lf 532539) (lf 532539)) (node (lf 136354475983060) (lf 8855401037858544992332) (lf 136354475983060) (lf 136354475983060)) (node (lf 3211535) (lf 8191291194421656813580) (lf 3211535) (lf 3211535))) (node (node (lf 6644097059) (lf 7896026204447548293148) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021381) (lf 981884780365283382) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025113761) (lf 8855491123045232099428) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408201) (lf 7674584207470803320854) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 1044949473497317408) (lf 9740205152082650513412)) (node (lf 97318390243469) (lf 94562832187432) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 8486511182484352008250) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906726093) (lf 909818389160312840) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013756563) (lf 1053942377691824182) (lf 7305793455477668479024) (lf 12013756563)) (node (lf 1507506) (lf 1117018059967332392) (lf 1507506) (lf 1507506)) (node (lf 14295916691) (lf 9150666030031676768320) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 828747003226963980) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214846487) (lf 1080983766396960858) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372703) (lf 9150539918246993887276) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253867210) (lf 9150666036628746534988) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162395) (lf 891800691847462932) (lf 3162395) (lf 3162395))) (node (node (lf 10773348921001831055364) (lf 8855274910680699322396) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47833655337027) (lf 9150548930943806783542) (lf 47833655337027) (lf 47833655337027)) (node (lf 15772475619) (lf 909804095508938760) (lf 15772475619) (lf 15772475619)) (node (lf 3375445) (lf 7674728322658879438870) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286731) (lf 3375457) (lf 127555698114586) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1053928081825792028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 8043645209526441345082) (lf 44535120453641) (lf 44535120453641)) (node (lf 1062975421309026468) (lf 747680004065902600) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 112711552966797) (lf 954848891969896476) (lf 8191246171619522560036) (lf 112711552966797)) (node (lf 12819226795) (lf 1026922976333217832) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 1116998268757803072) (lf 14027448523) (lf 14027448523)) (node (lf 15772475567) (lf 108863999754248) (lf 15772475567) (lf 15772475567))) (node (node (lf 1319063) (lf 981890281211904064) (lf 127556637884486) (lf 1319063)) (node (lf 9076626847213796245654) (lf 7896044227642150830124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232641372183) (lf 1053959967663112264) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023615) (lf 7453232280287582666764) (lf 2023615) (lf 2023615))) (node (node (lf 35736342749213) (lf 837755296490520604) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115624206496) (lf 8855473077860397006892) (lf 106115624206496) (lf 106115624206496)) (node (lf 52232909938767) (lf 8855419057754612645974) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 127555160375316) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597579) (lf 3359083) (lf 7231871362397781671968) (lf 1597579)) (node (lf 58827831877675) (lf 8855392004271011168284) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410282221763) (lf 1116994970222919738) (lf 120410282221763) (lf 120410282221763)) (node (lf 128108608413863) (lf 936833390257324040) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433745) (lf 123154362794024) (lf 7674728331454972461094) (lf 1433745)) (node (lf 11216124835161333678124) (lf 116553870278696) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192777) (lf 8855392024062220468288) (lf 62128917192777) (lf 62128917192777)) (node (lf 16174948529) (lf 909835981346619400) (lf 16174948529) (lf 16174948529))) (node (node (lf 120409073885339) (lf 117657073008712) (lf 8191291225207982391364) (lf 120409073885339)) (node (lf 3959775259) (lf 8633941012189639344172) (lf 3959775259) (lf 3959775259)) (node (lf 135804653068487) (lf 1117018059967332424) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211529) (lf 909828289194442764) (lf 3211529) (lf 3211529))) (node (node (lf 12953329809) (lf 8043555121041219354652) (lf 12953329809) (lf 12953329809)) (node (lf 8338874188302428700867) (lf 7822284278442500816950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967038159) (lf 9150621008329054142554) (lf 14967038159) (lf 14967038159)) (node (lf 3350935) (lf 999910174259494932) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3539315) (lf 127555698163744) (lf 13221798021)) (node (lf 26941055131661) (lf 9150593952646429409308) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920104460) (lf 9150539925943575281722) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 199018786078794) (lf 855774093314916360) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 14027071633) (lf 981879286095626284) (lf 1044942877098541098) (lf 14027071633)) (node (lf 3691405347) (lf 1053959967663112232) (lf 3691405347) (lf 3691405347)) (node (lf 1728595) (lf 8486511185782886891584) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 101164465160204) (lf 1859795) (lf 1859795))) (node (node (lf 1946329101) (lf 1026937272601968724) (lf 1946329101) (lf 1946329101)) (node (lf 532509) (lf 8265060173910305767468) (lf 532509) (lf 532509)) (node (lf 50033349713947) (lf 8855419052257054507084) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326223) (lf 891795194289242132) (lf 3326223) (lf 3326223))) (node (node (lf 15235063971) (lf 8633895967397272535068) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182403) (lf 7822338321638029361206) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101206689) (lf 9150639029324633423974) (lf 15101206689) (lf 15101206689)) (node (lf 3195211) (lf 7674593214670058078230) (lf 3195211) (lf 3195211)))) (node (node (node (lf 352267) (lf 105562176487435) (lf 1044926384021225508) (lf 352267)) (node (lf 1062946280693907620) (lf 981879282806915112) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323533) (lf 8855464078357723643962) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177901) (lf 792726996127137800) (lf 16175177901) (lf 16175177901))) (node (node (lf 46731190509573) (lf 864793392365174842) (lf 1044942877501194288) (lf 46731190509573)) (node (lf 30239992635415) (lf 1117024657037197352) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 1026932871938015304) (lf 14698569923) (lf 14698569923)) (node (lf 2023607) (lf 6125039685380314759180) (lf 2023607) (lf 2023607))) (node (node (lf 4228112411) (lf 1080987064931844192) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 8855401020266358947884) (lf 105015911309487) (lf 105015911309487)) (node (lf 999919527894007962) (lf 8412697198885266473044) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293467) (lf 792723697592205332) (lf 3293467) (lf 3293467))) (node (node (lf 15369347237) (lf 7822284264148849655836) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 8634085132875273601078) (lf 56630687899719) (lf 56630687899719)) (node (lf 15772442787) (lf 82464848642056) (lf 15772442787) (lf 15772442787)) (node (lf 3490133) (lf 7674737329858134196246) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 7674737332057157451802) (lf 548899)) (node (lf 1035927981531652230) (lf 7896125283639350624284) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1477224663142137864) (lf 8633941019886220738618) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 65427854647335) (lf 882787994900283400) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7527046286980976582794) (lf 1026906486007955484) (lf 828759099599880230) (lf 7527046286980976582794)) (node (lf 1564847) (lf 105557948629032) (lf 1564847) (lf 1564847)) (node (lf 13893198023) (lf 8265060184905422045248) (lf 13893198023) (lf 13893198023)) (node (lf 1892527) (lf 15570763784) (lf 1892527) (lf 1892527))) (node (node (lf 1269787) (lf 1053947874981527616) (lf 127557308973136) (lf 1269787)) (node (lf 1515703) (lf 8486340038001930223660) (lf 1515703) (lf 1515703)) (node (lf 12618104422856248672278) (lf 1026940568519524424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162371) (lf 828755799320117260) (lf 3162371) (lf 3162371))) (node (node (lf 10625756967207516225564) (lf 963856087935942684) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 5033730115) (lf 7084387493895012302902) (lf 5033730115) (lf 5033730115)) (node (lf 12913148743045081579550) (lf 9150611998930776129622) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309867) (lf 15570763796) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 1044926383752790048) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 8412679153700431380508) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 8265060181606887161914) (lf 129207314768067) (lf 129207314768067)) (node (lf 132506789404901) (lf 765699900402040840) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1695883) (lf 131950455947304) (lf 8191246172719034187814) (lf 1695883)) (node (lf 106114751766673) (lf 136347495497768) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473473078771784) (lf 8412679173491640680512) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132506789224625) (lf 936859778536783880) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8043618171440365453450) (lf 125353654517832) (lf 1044957172628963398) (lf 8043618171440365453450)) (node (lf 105015911276699) (lf 954857684640268332) (lf 105015911276699) (lf 105015911276699)) (node (lf 1761493) (lf 1080992560946430024) (lf 1761493) (lf 1761493)) (node (lf 3326217) (lf 7674701295563557027852) (lf 3326217) (lf 3326217))) (node (node (lf 8265006124671624773776) (lf 8633850931400998748188) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55530236715075) (lf 8412580088802280210486) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332689952801) (lf 8634103170363527299168) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457347) (lf 7231817313704694988822) (lf 3457347) (lf 3457347)))) (node (node (node (lf 319495) (lf 3424633) (lf 7305793446681575456800) (lf 319495)) (node (lf 3288703013) (lf 9150611967044938924060) (lf 3288703013) (lf 3288703013)) (node (lf 121510062301387) (lf 8855401027962940342330) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726091) (lf 999889283538255880) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 1116987274916986924) (lf 855785096081817648) (lf 1543675923)) (node (lf 1466515) (lf 1035947767908483112) (lf 1466515) (lf 1466515)) (node (lf 5704933395) (lf 8486529200181396406336) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 909804095509004300) (lf 2023543) (lf 2023543))) (node (node (lf 121506840682637) (lf 981902375571374166) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576148527) (lf 9150503889449974857772) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558295504352788506) (lf 9150593979034708475980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 101165404733460) (lf 3277077) (lf 3277077))) (node (node (lf 12013887651) (lf 7527109337371195686940) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182341) (lf 7896161326730020814902) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 675616911396012040) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 7674638250666331865110) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1400971) (lf 117656804573195) (lf 7305703376888051138596) (lf 1400971)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 8855491099955487916090) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855504637150434525356) (lf 909820588183601160) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1243039678521843716) (lf 1008908580441292858) (lf 8191264192615101841456) (lf 1243039678521843716)) (node (lf 11437512784544503578646) (lf 7527091331768779194412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 46734814781461) (lf 1117004865827602504) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7305631306099873546252) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 1080989263955099748) (lf 6375858207) (lf 6375858207)) (node (lf 7084410014100092207262) (lf 8486484153190006341676) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832853149) (lf 8634085149367948017748) (lf 14832853149) (lf 14832853149)) (node (lf 3244321) (lf 792724797103849492) (lf 3244321) (lf 3244321))) (node (node (lf 1368103) (lf 8412580074508629049372) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 8855464076158700388406) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 195719848542244) (lf 96760244633608) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490135) (lf 1044949472826228758) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 6272631663363885400096) (lf 1204357)) (node (lf 26940786663433) (lf 8633995046589074866204) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 954865381221662778) (lf 58829979607107) (lf 58829979607107)) (node (lf 15638257891) (lf 999881586956746760) (lf 15638257891) (lf 15638257891))) (node (node (lf 385031) (lf 100064618266664) (lf 855785095410728998) (lf 385031)) (node (lf 62125695688745) (lf 981890277923356712) (lf 62125695688745) (lf 62125695688745)) (node (lf 1695943) (lf 8855355995265201438784) (lf 1695943) (lf 1695943)) (node (lf 24696987696) (lf 936853181466918920) (lf 24696987696) (lf 24696987696))) (node (node (lf 85231410240267290920763402) (lf 112159246352456) (lf 1044942878440718398) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 864785691287486508) (lf 16711622839) (lf 16711622839)) (node (lf 14430134423) (lf 1117012562409111624) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 7305703363693911605260) (lf 3260675) (lf 3260675))) (node (node (lf 123705863954589) (lf 1116978477548240924) (lf 123705863954589) (lf 123705863954589)) (node (lf 13624713411) (lf 7896044233139708969014) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 9150639020528540401750) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260721) (lf 936856480001851412) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 7231916398394055458848) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 9150548916650155622428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8634058123378647646346) (lf 9150503897146556252218) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117024664621465828) (lf 882793492458504200) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433759) (lf 819749699509993516) (lf 8191291208715307974694) (lf 1433759)) (node (lf 864788446912544912) (lf 1053954470104891432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556881) (lf 9150548936441364922432) (lf 123709085556881) (lf 123709085556881)) (node (lf 974899) (lf 127558247759880) (lf 974899) (lf 974899))) (node (node (lf 18143888236557) (lf 131950455947336) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466155454618) (lf 1026915279751938092) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711950549) (lf 8412670172889455689804) (lf 16711950549) (lf 16711950549)) (node (lf 3260685) (lf 1044942875085275148) (lf 3260685) (lf 3260685))) (node (node (lf 3422855203) (lf 7084369465202851627036) (lf 3422855203) (lf 3422855203)) (node (lf 55530505183301) (lf 9150449851752004452406) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321437) (lf 8855491120846208843872) (lf 15101321437) (lf 15101321437)) (node (lf 3227975) (lf 7305631311597431685142) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3539321) (lf 7674737335355692335136) (lf 1630343)) (node (lf 97318390292621) (lf 9150638988642703196188) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 8634058113476532584506) (lf 130305886871749) (lf 130305886871749)) (node (lf 129207851638955) (lf 101166210138120) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5570224147) (lf 1008906381149601846) (lf 999900284157935664) (lf 5570224147)) (node (lf 12550824099) (lf 1035951066443415592) (lf 12550824099) (lf 12550824099)) (node (lf 6107586579) (lf 8855473088855513284672) (lf 6107586579) (lf 6107586579)) (node (lf 7986798679) (lf 7231799293808627335180) (lf 7986798679) (lf 7986798679))) (node (node (lf 120956816408716) (lf 1117010364392734806) (lf 120956816408716) (lf 120956816408716)) (node (lf 106115691405495) (lf 8412670155297269645356) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066955) (lf 9150611993433217990732) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 999883785980035092) (lf 3227927) (lf 3227927))) (node (node (lf 55528088969251) (lf 8264979100320919928860) (lf 55528088969251) (lf 55528088969251)) (node (lf 1026937276495052932) (lf 8412679167994082541622) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15504023779) (lf 792710503452475400) (lf 15504023779) (lf 15504023779)) (node (lf 3211601) (lf 936849887629803542) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9887652997285959254020) (lf 131950455947275) (lf 891813892295540772) (lf 9887652997285959254020)) (node (lf 3154468903) (lf 1053942375476805672) (lf 3154468903) (lf 3154468903)) (node (lf 8707854109071898083468) (lf 954868679756546112) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175161519) (lf 882802288551657480) (lf 16175161519) (lf 16175161519))) (node (node (lf 10256632915856606773254) (lf 105562176553024) (lf 127556101013566) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 8264961094718503436332) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916741) (lf 1026937269984591944) (lf 14295916741) (lf 14295916741)) (node (lf 3080313) (lf 1044923083875680268) (lf 3080313) (lf 3080313))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 8412724198492798189612) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832804045) (lf 8855464092651374805076) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 936839987327189012) (lf 3195173) (lf 3195173))) (node (node (lf 56628003282983) (lf 9150449837458353291292) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023109831) (lf 9150620988537844842550) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474425509) (lf 108856348934152) (lf 128108474425509) (lf 128108474425509)) (node (lf 3473755) (lf 7231844337501482516506) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 855785094605422618) (lf 286725)) (node (lf 56628540203047) (lf 1008892084880998428) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 7527136375461634375738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497435301) (lf 693636807732150280) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 837755301926486044) (lf 7674728330355460833316) (lf 112711552868493)) (node (lf 12819243183) (lf 963872580610506792) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 1035933474257174592) (lf 5302214727) (lf 5302214727)) (node (lf 1974447) (lf 127555160375304) (lf 1974447) (lf 1974447))) (node (node (lf 14429642899) (lf 954868679756480523) (lf 909835988728627270) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 837764093523214380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641470487) (lf 981902372551442504) (lf 52232641470487) (lf 52232641470487)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 14966579351) (lf 1117021359777448042) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 8634103141776224976940) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 53332690034775) (lf 9150639019429028773972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 891809487940616212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3408231) (lf 7674584212968361459744) (lf 1597575)) (node (lf 1400875) (lf 8412670146501176623132) (lf 1400875) (lf 1400875)) (node (lf 113813212455107) (lf 1035930175722291258) (lf 113813212455107) (lf 113813212455107)) (node (lf 15638257831) (lf 882790193923571720) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187979) (lf 112159246352424) (lf 999900283486847014) (lf 1187979)) (node (lf 62126769446953) (lf 1080969471201902632) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 8412670166292385923136) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177905) (lf 936856480001851400) (lf 16175177905) (lf 16175177905))) (node (node (lf 120407194837147) (lf 116557561364552) (lf 1044943978355015748) (lf 120407194837147)) (node (lf 1531963) (lf 8265006130714777223212) (lf 1531963) (lf 1531963)) (node (lf 14430036119) (lf 1035953265466703944) (lf 14430036119) (lf 14430036119)) (node (lf 3514795) (lf 855785093665898508) (lf 3514795) (lf 3514795))) (node (node (lf 106113677893777) (lf 7527046286976412385308) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 9150422830154240180278) (lf 15235342531) (lf 15235342531)) (node (lf 14967070935) (lf 8486529214475047567450) (lf 14967070935) (lf 14967070935)) (node (lf 3244351) (lf 999907975236206612) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 882806692772347936) (lf 4630683653)) (node (lf 1417261) (lf 8412724189696705167388) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 8486457139288823463994) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549880548) (lf 127554086502408) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11879456909) (lf 954857688062918700) (lf 891813892698193962) (lf 11879456909)) (node (lf 1080969475564863632) (lf 1117009263874179112) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8855446076609906966672) (lf 8855419045659984740416) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023651) (lf 747674506507747340) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 1026932874555457612) (lf 18143888187405) (lf 18143888187405)) (node (lf 483373) (lf 7822338316140471222316) (lf 483373) (lf 483373)) (node (lf 1794139) (lf 9150548943038434689100) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 1044949472155140108) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 8043600157037493141532) (lf 11208532131) (lf 11208532131)) (node (lf 97926681079912863791333380) (lf 1026920777310076982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305041) (lf 9150639028225121796196) (lf 15101305041) (lf 15101305041)) (node (lf 3457353) (lf 828753600967917590) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1188989886728839174) (lf 85770966892555) (lf 828753601907441700) (lf 1188989886728839174)) (node (lf 130304007577765) (lf 918828887084204072) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 8634085135074296856634) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 936839987327189000) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161240211) (lf 1080963975187660854) (lf 7453367408067613327408) (lf 14161240211)) (node (lf 1458340) (lf 1117019159478976552) (lf 1458340) (lf 1458340)) (node (lf 14698602707) (lf 954875276826345544) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 7231817308207136849932) (lf 16712130743) (lf 16712130743))) (node (node (lf 4228128799) (lf 1026943869403299936) (lf 4228128799) (lf 4228128799)) (node (lf 12953575607) (lf 8043744281021662281772) (lf 12953575607) (lf 12953575607)) (node (lf 999920078253867162) (lf 8412679184486756958292) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195163) (lf 936836688792256532) (lf 3195163) (lf 3195163))) (node (node (lf 11611185315) (lf 9150422815860589019164) (lf 11611185315) (lf 11611185315)) (node (lf 56629748359235) (lf 8412697182392592056374) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007363) (lf 936825693675814920) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 8191237156723686408214) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 7305793443383040573466) (lf 548875)) (node (lf 819750800901554310) (lf 1080949679992668188) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 8265006138411358617658) (lf 44535120437257) (lf 44535120437257)) (node (lf 1062977070777794724) (lf 792716001010696200) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 6346382602072256233604) (lf 963856091224653852) (lf 1044943976207532068) (lf 6346382602072256233604)) (node (lf 1433771) (lf 1035930175722176552) (lf 1433771) (lf 1433771)) (node (lf 14027448519) (lf 7822338327135587500096) (lf 14027448519) (lf 14027448519)) (node (lf 1925327) (lf 111063023042568) (lf 1925327) (lf 1925327))) (node (node (lf 1515671) (lf 1008911878707740736) (lf 936859785516154954) (lf 1515671)) (node (lf 9076653869361651826838) (lf 8043618180232095678508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907479) (lf 1080981565829988424) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577716415) (lf 7674593209172499939340) (lf 16577716415) (lf 16577716415))) (node (node (lf 53330676293661) (lf 864776894657396764) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115221553312) (lf 8855491092258906521644) (lf 106115221553312) (lf 106115221553312)) (node (lf 105784551419033653416149022) (lf 9150566962934502342742) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 107764488110100) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3391851) (lf 7305658338692754096160) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 9150539909450900865052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 7822338323837052616762) (lf 129206375243971) (lf 129206375243971)) (node (lf 15504007367) (lf 127553683800072) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695889) (lf 125353386082344) (lf 8191237165519779430438) (lf 1695889)) (node (lf 106114751783085) (lf 119852807815208) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502292552) (lf 9150539929242110165056) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057856721) (lf 936857579513495560) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120409073868947) (lf 119856096297032) (lf 1044949475913236548) (lf 120409073868947)) (node (lf 34638576115755) (lf 8855301941074556616748) (lf 34638576115755) (lf 34638576115755)) (node (lf 122609976533143) (lf 1053968763756265544) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227913) (lf 936849886958714892) (lf 3227913) (lf 3227913))) (node (node (lf 15100813457) (lf 8264916049926136627228) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 7896071254737473241142) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 8855491117547673960538) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 999913472794427412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3252619) (lf 7231979448788838760480) (lf 1105927)) (node (lf 3020251173) (lf 8486529180390187106332) (lf 3020251173) (lf 3020251173)) (node (lf 1495237412451287052) (lf 8043744288718243676218) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 199018786078762) (lf 891802890870751240) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 14027202705) (lf 1008900883859898412) (lf 7674737340853250474026) (lf 14027202705)) (node (lf 1499315) (lf 1117010363385823272) (lf 1499315) (lf 1499315)) (node (lf 5839167571) (lf 8634085138372831739968) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 855760899175251980) (lf 1859763) (lf 1859763))) (node (node (lf 88521223397517) (lf 1035944471588290644) (lf 88521223397517) (lf 88521223397517)) (node (lf 368669) (lf 8412634126500250615852) (lf 368669) (lf 368669)) (node (lf 1558297154224275530) (lf 9150566957436944203852) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 936831191234035732) (lf 3178773) (lf 3178773))) (node (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 125908377247941) (lf 7896125297933001785398) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714698912) (lf 9150666050922397696102) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244363) (lf 828759098526138390) (lf 3244363) (lf 3244363)))) (node (node (node (lf 614411) (lf 9060286475) (lf 828755800930730020) (lf 614411)) (node (lf 1062946280693907596) (lf 1008900880973791272) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121509793800333) (lf 9150611983537613340730) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906676941) (lf 101166478606344) (lf 15906676941) (lf 15906676941))) (node (node (lf 1243008891726479364) (lf 102263641669690) (lf 7674737344151785357360) (lf 1243008891726479364)) (node (lf 34638307581975) (lf 6863008545114027376684) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 1035940071326974024) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 6493974566855176880140) (lf 16577781975) (lf 16577781975))) (node (node (lf 6375596059) (lf 1117015861950873696) (lf 6375596059) (lf 6375596059)) (node (lf 12819325111) (lf 9150548925446248644652) (lf 12819325111) (lf 12819325111)) (node (lf 15101305051) (lf 8634058127770183745620) (lf 15101305051) (lf 15101305051)) (node (lf 3326235) (lf 891802890870751252) (lf 3326235) (lf 3326235))) (node (node (lf 125905692565637) (lf 7896071240443822080028) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 9150593966940080570422) (lf 56630687883331) (lf 56630687883331)) (node (lf 8634112179769926238370) (lf 84664140333064) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3359063) (lf 8191246163922941165590) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 8191246166121964421146) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8043699236229295472668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 1612353544697692230) (lf 891795194289242120) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 7527046286980775231620) (lf 1035913685262712860) (lf 7305703377987562766374) (lf 7527046286980775231620)) (node (lf 1450033) (lf 918839882200645672) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8412634137495366893632) (lf 14966972619) (lf 14966972619)) (node (lf 1080992568866095278) (lf 882809985133166600) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 50031738724379) (lf 1053947873035026443) (lf 7305793463174249873470) (lf 50031738724379)) (node (lf 16711622839) (lf 8633913990591875072044) (lf 16711622839) (lf 16711622839)) (node (lf 12618104419007622332438) (lf 1035947767908483144) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3187075) (lf 7305676342096147333132) (lf 3187075) (lf 3187075))) (node (node (lf 1297089473536073758) (lf 1008892084880736284) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 5033746499) (lf 837769591081353270) (lf 5033746499) (lf 5033746499)) (node (lf 123710025195735) (lf 8855473100950141190230) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178801) (lf 891817184522125332) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3285391) (lf 7305676353091263610912) (lf 872488965)) (node (lf 102815948431523) (lf 8486466129995403804700) (lf 102815948431523) (lf 102815948431523)) (node (lf 8043708269824413548682) (lf 8412634134196832010298) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835916005) (lf 792721498568917000) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302663) (lf 131950724382760) (lf 1044943976341749798) (lf 1302663)) (node (lf 132504104607917) (lf 954875276826345512) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709085573325) (lf 8486466149786613104704) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085497268139327664) (lf 127556905418760) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8043618172539877081226) (lf 126452897726536) (lf 8191291228506517274698) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 963864884029227052) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950551) (lf 1117021358502264904) (lf 16711950551) (lf 16711950551)) (node (lf 3178765) (lf 8191210129628363997196) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 8855211860285916020764) (lf 1335331) (lf 1335331)) (node (lf 55530505150531) (lf 8486367065097252634678) (lf 55530505150531) (lf 55530505150531)) (node (lf 193520556818512) (lf 9150612004428334268512) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195205) (lf 7305604289999667413014) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3449251) (lf 7674728328156437577760) (lf 581639)) (node (lf 26941055082509) (lf 8634112140179386712092) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 9150548933142830039098) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772442827) (lf 127554354970632) (lf 15772442827) (lf 15772442827))) (node (node (lf 1812111379) (lf 837769595577647158) (lf 882806693846089776) (lf 1812111379)) (node (lf 12550856883) (lf 1053962166686400552) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 8634103152771341254720) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 936825693675880460) (lf 8121147495) (lf 8121147495))) (node (node (lf 87971467575436) (lf 1008923973335646294) (lf 87971467575436) (lf 87971467575436)) (node (lf 96111964126363120197550110) (lf 7896161321232462676012) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350219) (lf 8486529206778466173004) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293461) (lf 882790193923571732) (lf 3293461) (lf 3293461))) (node (node (lf 15235113123) (lf 7822257242551085383708) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839618) (lf 8412670160794827784246) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6778806307) (lf 693631310173929480) (lf 6778806307) (lf 6778806307)) (node (lf 3457357) (lf 1044931880639922198) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1663115) (lf 119855827861515) (lf 7674638258362913259556) (lf 1663115)) (node (lf 3288719403) (lf 963870381587218472) (lf 3288719403) (lf 3288719403)) (node (lf 8707800064226900869260) (lf 9150639005135377612858) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175161575) (lf 936842186350477320) (lf 16175161575) (lf 16175161575))) (node (node (lf 1237015) (lf 1035930178205564986) (lf 1044949474571059248) (lf 1237015)) (node (lf 11437512780695877238806) (lf 7822239236948668891180) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 186922681647172) (lf 963886874261880904) (lf 186922681647172) (lf 186922681647172)) (node (lf 25233924214) (lf 7453205258689818394636) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805829787) (lf 1080990363466727526) (lf 10805829787) (lf 10805829787)) (node (lf 1581121) (lf 8634058105779951190060) (lf 1581121) (lf 1581121)) (node (lf 15101305045) (lf 9150593983432754987092) (lf 15101305045) (lf 15101305045)) (node (lf 3277089) (lf 101166210138132) (lf 3277089) (lf 3277089))) (node (node (lf 25841275035683) (lf 8486367050803601473564) (lf 25841275035683) (lf 25841275035683)) (node (lf 98531217821735768159698950) (lf 9150611981338590085174) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603336999258325028) (lf 12348194824) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 6051252716781923729434) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 6493992592248802672672) (lf 1335429)) (node (lf 26940786647049) (lf 9150503880653881835548) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 963872580610621498) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 128108608643271) (lf 127553415331848) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 385055) (lf 100059182333963) (lf 882806693175001126) (lf 385055)) (node (lf 62126769446959) (lf 1008911876090232872) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827023) (lf 9150503900445091135552) (lf 1827023) (lf 1827023)) (node (lf 202317723467824) (lf 999903577189629960) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 85232590831888008332066826) (lf 112159514787912) (lf 7674737351848366751806) (lf 85232590831888008332066826)) (node (lf 1581241) (lf 7527136367765052981292) (lf 1581241) (lf 1581241)) (node (lf 14967038151) (lf 1026943867054456904) (lf 14967038151) (lf 14967038151)) (node (lf 3318163) (lf 7453277316283856453644) (lf 3318163) (lf 3318163))) (node (node (lf 12953329823) (lf 6715389547731715719196) (lf 12953329823) (lf 12953329823)) (node (lf 14161584323) (lf 8043618185729653817398) (lf 14161584323) (lf 14161584323)) (node (lf 15101321431) (lf 8412724223781565628506) (lf 15101321431) (lf 15101321431)) (node (lf 3309873) (lf 999906875724562452) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 7305703374689027883040) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 8412697168098940895260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 7896161328929044070458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 891800691847462920) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695903) (lf 837764098019508268) (lf 1044949473899970598) (lf 1695903)) (node (lf 1080969475564880044) (lf 1080976068271767592) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 132505178579089) (lf 8265123235300205346880) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 675616911396077580) (lf 811091) (lf 811091))) (node (node (lf 2214830107) (lf 136348502523976) (lf 2214830107) (lf 2214830107)) (node (lf 104466155389082) (lf 1035922479140896812) (lf 104466155389082) (lf 104466155389082)) (node (lf 1843413) (lf 8634031101774372962380) (lf 1843413) (lf 1843413)) (node (lf 3293453) (lf 7674737324360576057356) (lf 3293453) (lf 3293453))) (node (node (lf 6644080675) (lf 819740898920677404) (lf 6644080675) (lf 6644080675)) (node (lf 55531042054213) (lf 918834384642572342) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025212113) (lf 9150639026026098540640) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 7674566193072293806102) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134925950981) (lf 3187075) (lf 8191246169420499304480) (lf 40134925950981)) (node (lf 95119232770189) (lf 9150666010240467468316) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 8855419042361449857082) (lf 112713566560397) (lf 112713566560397)) (node (lf 1062978719843958954) (lf 855775192826560520) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10403111059) (lf 1026920779927552054) (lf 127555698294832) (lf 10403111059)) (node (lf 12550824083) (lf 1053965465221333032) (lf 12550824083) (lf 12550824083)) (node (lf 14430150867) (lf 9150620994035402981440) (lf 14430150867) (lf 14430150867)) (node (lf 7986798647) (lf 7305586270103599759372) (lf 7986798647) (lf 7986798647))) (node (node (lf 120957017759884) (lf 1117010364661170262) (lf 120957017759884) (lf 120957017759884)) (node (lf 106115691405487) (lf 8486457131592242069548) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066907) (lf 9150621000632472748108) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 747685501624123412) (lf 3277079) (lf 3277079))) (node (node (lf 55528357437477) (lf 8412553052910864777244) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172895966150788) (lf 8486466144289054965814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772459235) (lf 101164465094664) (lf 15772459235) (lf 15772459235)) (node (lf 3244369) (lf 127555698081814) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9887797112474035109892) (lf 136348502523915) (lf 936849888569327652) (lf 9887797112474035109892)) (node (lf 4228243499) (lf 864793387331960872) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 963875879145504832) (lf 1695823) (lf 1695823)) (node (lf 1974503) (lf 891809487940616200) (lf 1974503) (lf 1974503))) (node (node (lf 10256777031044682629126) (lf 105557948629003) (lf 891820490707484740) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 8412535047308448284716) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804037) (lf 1035944469373550664) (lf 14832804037) (lf 14832804037)) (node (lf 16712130793) (lf 6125057699778824273932) (lf 16712130793) (lf 16712130793))) (node (node (lf 10671579287) (lf 1080992560946429959) (lf 10671579287) (lf 10671579287)) (node (lf 106115691389105) (lf 8634085127377715462188) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 9150611997831264501844) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 999890383049900052) (lf 3227941) (lf 3227941))) (node (node (lf 56628540153895) (lf 918820090991411228) (lf 56628540153895) (lf 56628540153895)) (node (lf 963883583311200390) (lf 8855491097756464660534) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 125909316706469) (lf 111055640625160) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 7305631313796454940698) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 891813891624452122) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1026906483658915868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453701) (lf 7822284280641524072506) (lf 44535120453701) (lf 44535120453701)) (node (lf 1062977070778040516) (lf 720658405899026440) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 95118293049477) (lf 85770967253020) (lf 7453376408669798318116) (lf 95118293049477)) (node (lf 1450159) (lf 981886979388424232) (lf 1450159) (lf 1450159)) (node (lf 6375989323) (lf 1053947873035092032) (lf 6375989323) (lf 6375989323)) (node (lf 1925351) (lf 104465953177608) (lf 1925351) (lf 1925351))) (node (node (lf 14429905047) (lf 954868683447631936) (lf 936857586492899398) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 7527109346167288709164) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 47834326425623) (lf 1008923970718318664) (lf 47834326425623) (lf 47834326425623)) (node (lf 1933532) (lf 7231871351402665394188) (lf 1933532) (lf 1933532))) (node (node (lf 14966841503) (lf 1117024658043895920) (lf 14966841503) (lf 14966841503)) (node (lf 106115624272048) (lf 8855464070661142249516) (lf 106115624272048) (lf 106115624272048)) (node (lf 53332690001999) (lf 9150666041026793046100) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 909823886718533652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3424615) (lf 6494001599448057430048) (lf 1204363)) (node (lf 32438747504683) (lf 8486457122796149047324) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 1053944574500208698) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288199) (lf 891797393312530440) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1187975) (lf 116557292929064) (lf 127555698212902) (lf 1187975)) (node (lf 11215908654132681343016) (lf 1116998268757737512) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 62127843418185) (lf 8486457142587358347328) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175145169) (lf 999906875724562440) (lf 16175145169) (lf 16175145169))) (node (node (lf 102814874558611) (lf 117653516124167) (lf 7674755369545411149892) (lf 102814874558611)) (node (lf 4228341787) (lf 8412580083304722071596) (lf 4228341787) (lf 4228341787)) (node (lf 122609976631495) (lf 1053967664244621384) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 882806691430170636) (lf 3547567) (lf 3547567))) (node (node (lf 123705863938193) (lf 7822194192156302082076) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 864791188845625398) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099679) (lf 8634103167064992415834) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277119) (lf 127556636950548) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3473779) (lf 891813892027105312) (lf 11074117765)) (node (lf 26941055131685) (lf 8486511165991677591580) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 8634031091878768312378) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 747687700647411720) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 954857688331354156) (lf 936849888971980842) (lf 14026940557)) (node (lf 1466419) (lf 1008923970718318632) (lf 1466419) (lf 1466419)) (node (lf 1080987069898670224) (lf 9150566950839874437184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023635) (lf 765688905285664780) (lf 2023635) (lf 2023635))) (node (node (lf 2214830101) (lf 1080976069815566412) (lf 2214830101) (lf 2214830101)) (node (lf 483357) (lf 7896125292435443646508) (lf 483357) (lf 483357)) (node (lf 52232909905995) (lf 8412697194487219961932) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260687) (lf 1044957168736649228) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 8264961085922410414108) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1053942375476953142) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101304993) (lf 9150666049822886068324) (lf 15101304993) (lf 15101304993)) (node (lf 3490121) (lf 7231871356900223533078) (lf 3490121) (lf 3490121)))) (node (node (node (lf 106507) (lf 9060024331) (lf 7305658340891777351716) (lf 106507)) (node (lf 130304007577741) (lf 954857684640038952) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 9150593969139103825978) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177957) (lf 999890383049900040) (lf 16175177957) (lf 16175177957))) (node (node (lf 945853788618670227) (lf 1080963975456096310) (lf 7674728336952530599984) (lf 945853788618670227)) (node (lf 1507492) (lf 1080992560946429992) (lf 1507492) (lf 1507492)) (node (lf 14430134467) (lf 963882476215304264) (lf 14430134467) (lf 14430134467)) (node (lf 2023655) (lf 7305604284502109274124) (lf 2023655) (lf 2023655))) (node (node (lf 6375612447) (lf 1035951068658057312) (lf 6375612447) (lf 6375612447)) (node (lf 12953575599) (lf 8412679162496524402732) (lf 12953575599) (lf 12953575599)) (node (lf 999920078253801626) (lf 8634040113371674230868) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244315) (lf 999887084514967572) (lf 3244315) (lf 3244315))) (node (node (lf 15369281699) (lf 864776895194464284) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 8634058111277509328950) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007331) (lf 999876089398525960) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 1044942875756363798) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 7674728324857902694426) (lf 286739)) (node (lf 1035923583015338118) (lf 1116978477548503068) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1477224663142154308) (lf 8412580091001303466042) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1892455) (lf 101165136265224) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 981870489734168604) (lf 1044949473765752868) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 1080966172666970152) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 7896125303430559924288) (lf 14966989007) (lf 14966989007)) (node (lf 1925295) (lf 114361557975048) (lf 1925295) (lf 1925295))) (node (node (lf 1515681) (lf 1026926277485690944) (lf 127556906319946) (lf 1515681)) (node (lf 9076653868811560468630) (lf 8264979109117012951084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 1117010363385823304) (lf 65426780905495) (lf 65426780905495)) (node (lf 1827007) (lf 8191102043237306908684) (lf 1827007) (lf 1827007))) (node (node (lf 1297071879269629980) (lf 85766739132444) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1597507) (lf 9150638997438796218412) (lf 1597507) (lf 1597507)) (node (lf 12913153249393756454942) (lf 8634085150467459645526) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 108863999754260) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3441003) (lf 7453232291282698944544) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 8043744272225569259548) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 7896125300132025040954) (lf 129207314784459) (lf 129207314784459)) (node (lf 15503777959) (lf 738678302235164680) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 125353654517800) (lf 1044942876830105638) (lf 1302667)) (node (lf 132503030849709) (lf 125351037042728) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716465226540220488) (lf 8043744292016778559552) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057856689) (lf 999907975236206600) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 6862900449933387776138) (lf 123154362794056) (lf 1044957172494745668) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 9150449846254446313516) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076798001593970114710) (lf 1080990361923141704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 127555697999884) (lf 3260681) (lf 3260681))) (node (node (lf 15101075617) (lf 8412490002516081475612) (lf 15101075617) (lf 15101075617)) (node (lf 42336097181763) (lf 8043645207327418089526) (lf 42336097181763) (lf 42336097181763)) (node (lf 8265145767599913156766) (lf 9150639022727563657306) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3522881) (lf 127557308121108) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3375481) (lf 7305766425083811184672) (lf 73735)) (node (lf 24741897609229) (lf 8634103132980131954716) (lf 24741897609229) (lf 24741897609229)) (node (lf 1495239061920055308) (lf 8412679170193105797178) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 199018785882154) (lf 909817289648668680) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 936845490254913676) (lf 1053936879865249836) (lf 1044943976610185258) (lf 936845490254913676)) (node (lf 1532083) (lf 1008926169741606952) (lf 1532083) (lf 1532083)) (node (lf 6107603027) (lf 8855446067257749012544) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 882782497342128140) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682651) (lf 1053958870366240852) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 8633995055385167888428) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275482) (lf 8412724216084984234060) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 999881586956746772) (lf 3195157) (lf 3195157))) (node (node (lf 12013854883) (lf 7084387479601361141788) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289221) (lf 8412634131997808754742) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 9150666053121420951658) (lf 1859683) (lf 1859683)) (node (lf 3260747) (lf 7231916392896497319958) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1155211) (lf 112159246352395) (lf 828759099465662500) (lf 1155211)) (node (lf 1062944631225090188) (lf 1026915279751708712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 8855473085556978401338) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 882798990016725000) (lf 15906676909) (lf 15906676909))) (node (node (lf 10182981046450943836164) (lf 102263910105146) (lf 8191246178216592326704) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 7084369473998944649260) (lf 65424633159703) (lf 65424633159703)) (node (lf 8043744303020015894674) (lf 1053954470104891464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 828750301761896460) (lf 16577781943) (lf 16577781943))) (node (node (lf 4228112407) (lf 1035953267681312868) (lf 4228112407) (lf 4228112407)) (node (lf 12819325103) (lf 8265123224305089069100) (lf 12819325103) (lf 12819325103)) (node (lf 14832853205) (lf 9150566961834990714964) (lf 14832853205) (lf 14832853205)) (node (lf 3178785) (lf 936838887815544852) (lf 3178785) (lf 3178785))) (node (node (lf 15369281669) (lf 8043645193033766928412) (lf 15369281669) (lf 15369281669)) (node (lf 98530627489893313900199942) (lf 8486529194683838267446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876069) (lf 87963077869576) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 1044943975268007958) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3375461) (lf 1044949473094664218) (lf 1106053)) (node (lf 26940786663461) (lf 8412634117704157593628) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 9150449853951027707962) (lf 58829979623499) (lf 58829979623499)) (node (lf 1612353544697692198) (lf 909809593067159560) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 253963) (lf 1116978478555529244) (lf 7674638259462424887334) (lf 253963)) (node (lf 26941189365801) (lf 954868679756480552) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695947) (lf 8486421113790339317824) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 891817184522125320) (lf 1974385) (lf 1974385))) (node (node (lf 50031738740763) (lf 1053947875249963072) (lf 7674728344649111994430) (lf 50031738740763)) (node (lf 12953526455) (lf 8855274919476792344620) (lf 12953526455) (lf 12953526455)) (node (lf 14967038163) (lf 1053962166686400584) (lf 14967038163) (lf 14967038163)) (node (lf 3195139) (lf 828759097855049740) (lf 3195139) (lf 3195139))) (node (node (lf 1297089473536073756) (lf 1026906483658653724) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 97322144410151951708749891) (lf 7527109351664846848054) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025195727) (lf 9150621006130030886998) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211569) (lf 936853181466918932) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3408241) (lf 1044928582776078368) (lf 1409359877)) (node (lf 129205167038635) (lf 8634040082585348653084) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634004080183119200394) (lf 8633995063081749282874) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803303) (lf 101165807435784) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433735) (lf 136348502523944) (lf 7674755353052736733222) (lf 1433735)) (node (lf 132503030833297) (lf 1008918473160097832) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595533) (lf 8634040102376557953088) (lf 132505178595533) (lf 132505178595533)) (node (lf 974947) (lf 999913472794427400) (lf 974947) (lf 974947))) (node (node (lf 1286173) (lf 128651921014856) (lf 1044949476315889738) (lf 1286173)) (node (lf 102816351084699) (lf 981879282807144492) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843415) (lf 1117024657037197384) (lf 1843415) (lf 1843415)) (node (lf 3195149) (lf 7305793435686459179020) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 9150359765465805717532) (lf 2617548835) (lf 2617548835)) (node (lf 55531042021443) (lf 8633941017687197483062) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556818464) (lf 8634112177562782056544) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227973) (lf 7674539171474529533974) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1237127) (lf 3473785) (lf 8191237162221244547104) (lf 1237127)) (node (lf 3288702989) (lf 9150620974244193681436) (lf 3288702989) (lf 3288702989)) (node (lf 114912724082829) (lf 8265123232001670463546) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772442795) (lf 765703198936973320) (lf 15772442795) (lf 15772442795))) (node (node (lf 3422724115) (lf 100064618414134) (lf 891813893100847152) (lf 3422724115)) (node (lf 12282388643) (lf 1117012562409111592) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 8855464081656258527296) (lf 5839151171) (lf 5839151171)) (node (lf 8121147479) (lf 999876089398591500) (lf 8121147479) (lf 8121147479))) (node (node (lf 120957017759898) (lf 1080981567373705302) (lf 120957017759898) (lf 120957017759898)) (node (lf 11732417495893667069982) (lf 8043735273822407524396) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350171) (lf 8634103159368411021388) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 891797393312530452) (lf 3162391) (lf 3162391))) (node (node (lf 8338730055520019054755) (lf 7896044218846057807900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 954875284410613892) (lf 8634031089679745056822) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 720652908340805640) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 882806692101259286) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1155085) (lf 123154362793995) (lf 1044931881579446308) (lf 1155085)) (node (lf 3288719399) (lf 1026920777309929512) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 9150666026733141884986) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974507) (lf 101166881308680) (lf 1974507) (lf 1974507))) (node (node (lf 47832446984211) (lf 1080966174479351866) (lf 891817192172601406) (lf 47832446984211)) (node (lf 105015777091763) (lf 7896026213243641315372) (lf 105015777091763) (lf 105015777091763)) (node (lf 186922681647124) (lf 981901273039798344) (lf 186922681647124) (lf 186922681647124)) (node (lf 25233924214) (lf 7674566187574735667212) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805829783) (lf 1080990363735162982) (lf 10805829783) (lf 10805829783)) (node (lf 35738356162593) (lf 8855419034664868462636) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305037) (lf 8486529211176512684116) (lf 15101305037) (lf 15101305037)) (node (lf 3293473) (lf 882796790993436692) (lf 3293473) (lf 3293473))) (node (node (lf 30239321546787) (lf 8633941003393546321948) (lf 30239321546787) (lf 30239321546787)) (node (lf 118211393151171) (lf 8634112154473037873206) (lf 118211393151171) (lf 118211393151171)) (node (lf 195719848296484) (lf 104457765552136) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391835) (lf 6125039693076896153626) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3506533) (lf 828752502127362080) (lf 1597573)) (node (lf 1333091880732508196) (lf 7896161312436369653788) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 99740291179273090748661770) (lf 981886979388538938) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643239) (lf 720660604922314760) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 647199) (lf 102263909990440) (lf 891813892429758502) (lf 647199)) (node (lf 35737416605737) (lf 1026926274868150312) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 7896161332227578953792) (lf 1712209) (lf 1712209)) (node (lf 202317723467824) (lf 127556100014088) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 85232590957989897477251082) (lf 116553870278663) (lf 1044943977952362558) (lf 85232590957989897477251082)) (node (lf 16711688377) (lf 7822284272944942678060) (lf 16711688377) (lf 16711688377)) (node (lf 16577716439) (lf 1035951066443415624) (lf 16577716439) (lf 16577716439)) (node (lf 3326211) (lf 7674638245168773726220) (lf 3326211) (lf 3326211))) (node (node (lf 10805813393) (lf 6862963500321660567580) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 8264979114614571089974) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162911) (lf 8486511200076538052698) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359031) (lf 127556502716436) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3506545) (lf 7674638256163890004000) (lf 2483134469)) (node (lf 8633913991695816810634) (lf 8486484144393913319452) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 131957033582820) (lf 909815090625380360) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1695919) (lf 94567060275244) (lf 1044957170481479718) (lf 1695919)) (node (lf 1080961229026328720) (lf 1117004865827602472) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1080987069898670284) (lf 8412697187890150195264) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 811059) (lf 693631310173995020) (lf 811059) (lf 811059))) (node (node (lf 15944730714125) (lf 954875280248963148) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816283967642) (lf 1053936877918814252) (lf 102816283967642) (lf 102816283967642)) (node (lf 2040021) (lf 9150539935839179931724) (lf 2040021) (lf 2040021)) (node (lf 3326221) (lf 8191246158425383026700) (lf 3326221) (lf 3326221))) (node (node (lf 2886000675) (lf 7527091322972686172188) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 954863182198407222) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321425) (lf 9150666047623862812768) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 1044923084546768918) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188972292462395396) (lf 3219847) (lf 1044943975939096608) (lf 1188972292462395396)) (node (lf 130303739125925) (lf 837764092583575592) (lf 130303739125925) (lf 130303739125925)) (node (lf 121509793849485) (lf 9150566947541339553850) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177963) (lf 882796790993436680) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013723795) (lf 1035927979182309430) (lf 7305766433879904206896) (lf 12013723795)) (node (lf 12416606373) (lf 1080987063388209192) (lf 12416606373) (lf 12416606373)) (node (lf 14698586323) (lf 8855491103254022799424) (lf 14698586323) (lf 14698586323)) (node (lf 7986667575) (lf 7674521151578461880332) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 1026940571136852058) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 8634031084182186917932) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245001371) (lf 8855491109851092566092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 101165807435796) (lf 3293463) (lf 3293463))) (node (node (lf 10773096719422698307588) (lf 8486340029205837201436) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1026937276964839556) (lf 8634040096878999814198) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369789635) (lf 882782497342062600) (lf 15369789635) (lf 15369789635)) (node (lf 3260753) (lf 7305793441184017317910) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9887797121270128132100) (lf 85770966990876) (lf 127555698196516) (lf 9887797121270128132100)) (node (lf 4228243495) (lf 102259413696552) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 981890277923422272) (lf 5436465227) (lf 5436465227)) (node (lf 16175128783) (lf 909823886718533640) (lf 16175128783) (lf 16175128783))) (node (node (lf 10256777044239291965446) (lf 105562444988480) (lf 936856486981271620) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 8633895976193365557292) (lf 135802102669479) (lf 135802102669479)) (node (lf 120960574963908) (lf 1053958868151468104) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130745) (lf 6493992581253686394892) (lf 16712130745) (lf 16712130745))) (node (node (lf 12819095707) (lf 1080992562489983082) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389089) (lf 8855446056262632734764) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832738461) (lf 8634112170965712289876) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 127554489204756) (lf 3309861) (lf 3309861))) (node (node (lf 30239724199971) (lf 954848888547246108) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177349128326) (lf 9150639002936354357302) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307766132933) (lf 114354578161672) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162463) (lf 1044923084815204378) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p35561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ec90645c988d61722919c66d0e0d48a613c8377054d1e9e0b5858b0e8348a40c7458b82d6014c176923286b3180c1ec40a38146120c2d9874110ba1dbc3ec8195054612c2080c58b02021d7c3d483588b17162c3d38358a50f172c263440580b61012942c66504d91ea640387a8a50705bc8f147d18f561f42940c7350ec721743b151d3a3a6082a93fc0d301f549f601783dca4f705dc06040a38906028a3a3c7470145490e0299242a4f3033424780c08f031e0403f4753906a1d4a92ec7b90e511c86027806d0e42497293bc0590c56100a93ac43f0985473e13d91cea4e7033493947cb90be1f2a939c0730502030221cc075087149c602780a30e8221743948063000a488a8fcc2b701811eee05191f901f91d1605187410e8a217442687290f76018400383ee887b01d421e526f80b20a0c060526d881a12b2934c16b00d249a2935c2ed23c549a606c82ed241d499e05682c2a4cb17bc0f85263806a01fa930c72d0f21497623f804f072a497292fc04f24bb102c1f8525b8fb212ba3a5c74b0145496602780fca2d716cc8b552578e5a1f7292ac3c90c15494e3a080a2a447474c10447a78f4e028a421c86110861b0a3c3d2230f0d494635982c2a49f013c10c803900bd1e663968798a49b086c13b91e2a4970c4c18452498b6612ca900c3750585478e0279201100e1e1c103800f000a478a900c04f0e621d7c90047a78e8e20d43d352478d660afa8f3c0a323ce0652922c2450575490e06c816900d60cbc176811b246649063ad8766a3d7005405191eb0e2d1e4e40387928f6f21343db47c18f561f0291fc37d0d520b0a3c0c78101451d0e3a180a2a2d7028c259916b0e8148f601b804f0272018491dc74f01d948e6908818ea3e307148f85237809e01ec03092358e5a1ce2919c0d901f508b6197822ca46313542c2854ea39301648e4522f80d608b2916c21f0f12215a915c04f02c6063c07d92298eb61dca913c7e10f561cfa912c7932447201c39e5221818a098c15d520b80de0314131920a8e3b1c743f0521f83b20b9290ec28304191e2641e8788a437042c29747258e4a1faa8e4c2832391486626485b68fef21843fb485390aa214a3a4c7490145485e18883888fcb21843f2521583520e2a3a7c74f10be1caa909c49101811e3642e878c8f0721343c152118ee61cb6426872ca41b014c10d920ca41f014405191f90201483601b805e8e6f217c39b51d78d86475c40b520b808e02323c7c85f0f1d48260d4838ca3eb058409d80a300fa1e063a0885d0e691c863e0871d81461c843a547158f021e1c38a871d0e521efc8fa52078e8a028a8fad1f500c5481642687baa4070e5428583f4a403017c00180fa8f2f01ec153873710be1e5a8ffc07523fb122c06051fba3f2028a8fbd1f701451d6e426875aa3f31d6c4268744a3ef1d1c3ae80fa8f3b1c743ce51f5800e0fc23abc85d0ead47ce0288039239b017c05191cd0e5147c6147805905f608323b4c8350ed1477e8ef8780a3df05a407d51ed90ba1e023b2c85f0ec91ee642e87b8a3d7217c3a151e98ede06428f3d1cd0edd479605482baa3c703ec02f91e18eae477e42e8728a3bb063c8edc0ed0ee2476642f874ea3af218c42051d180e647428bec07522f9475638e8786905b218441651d38f0e028c38e8748a3a30a2c11f413580e204d28e7c1bf040d04d606e81348f2b0a9c0518795239b21743a051cb80b20a3c8e4c1c5041920ee02c828f038a083a391c7231075471e03881348f4712ac8c947278e4e1e8a8e2c1cf03a21b428e1c4f70df31fac37c87258e4a21628e0c6d50de946fe36d83eb0a2146f616682e28fcf16dc266880f0fce13da8ddc1c7008e07c23cfc8630f3d46e616791b786420b8a8dac3f9075546ce18e82e2a3630b3c17151af8ae21c1a422c8450d851f9e42a87e6a35b16848d051ab8fc61fd643187f4a3531fd4431884ea34f1b0c3fc8855108946963f187ed90c61fb28d1c33b067a0b6c11e45ed8bda1b428d0c2b9056203022f6c02d005e17b28cfc57f0106069c0ac519d83aa0a3411e519b851608ea8ccc2890479465e2bd866d079a11c28cac6630ae210bc23851938dea46462da84c990a6215440744bf897e02b4264518f899a13d28c6c1c9038e0cfa8c5c33b067e462603981c7051608f28b4c3a122d114b624c81850a5a16ba8c3c05b07fe1bb41fe51858f7a1d7641a875c8c3b0ffc30e86270da1460e16782e0a30302cc05c8032839707240e586d0a2ff016c24983fca2fb125421e517b893a03028bcc57708ed45de0bd85aea2eb11fc25847ff90ba1ffa8b9c57708f545c633887068b87170c24784c6a2df0b0c8b6c0bb036545ae42e87d8a2d301d424984348b93172438345bd8b7a1c1a8b1c0750736458a8b3c48d22cb016c1cc83fea2c711442458434a2c312341fe515f89ce13a436782e122bb07bc0f38032a2b719c48acc57f0e0d455e0e6823a8c9f105c32746f78dee17cc8aac8511033218440c51538ce245462bb8706a29f105c2a9514d8dae1be28a5c0e5026127e636c86f893c727e41a1834b13c527e64fc834718292d86655834916c145261a5834d165926d64fc83491369451e27084e30065451615186a0a28707341448214a283161426a854ca277129489d513f83fa087a89ec4a70956354a89dc3eb081d) (ReplayFast.packedGroup 6 0x4de62b99374a6ef20342da5375825615929b9c4c90de94dc62f08032a6df216437a536d90a21bd29b5c80d101e1f9442984f70d721bd29b4c5e10bbe00ca9b3c4f5075a057423d8189093e16e29b2c4df0ac54d8e2b68706a4ff15dc93f51f9855e47e29b0c179035a03020d3c6850181066e0d3819b01814d7e42989f8a6bb07ac9adc2cf05c94d663ea87faa6af0b3c19c5355859e4d4e1b0833905ca4d46146934f838e08f29a6c6f510a620ba9a5c70d06754d2691887f9268f214c37a53458ba619429a1c4cf0aa51efe02987bf240a47549a0d2070016082299fc06f0186030299ec5710ad14cee1cc83fc8f67185c41187b2a5ab063c96a807aa67301240475173887210f41cd9172a66f0fc492e8062a66b1d5c39a5333828a01ea998c27906ee0d52997c27906ee1d243d48354a65b15e40ae532b807610241f89329a4ba0182993c28506fa4942992c56d0aee04c400d808ea6470a1c35584910d294c862728562a63f05f406e812ea63b19c423c531b8aba452a98cc0e3059e04ba28dc1092626146c2b1523986ee059491c53178626042298ac16f05da03ea989c52102114c460f882d105c54b46020844700fd4a2e33092d08bd717ac945530f8afa1c1a986c3a507461b42985c39f07ad4a661339298a613133c2a651df836e493c8ef8206a60f0b341705251819a4942975c48125d64412982c4830f914c0e02b818301814c0623592f0a5ff1ba42ce8710a5fb00d4206844725f7018491a807ca5f3198c32e52f78cc6456294bc047252d47a63ab91e8a5eb177430352f3850e1aa415f52f188d21c1a93dc05724f54bbe3c8875b0b154bb61cc92eb8c460ffa358c6b10e0d4ba61328706a5cf15ec38352e58cd21c1a971c32f02d6046a970c11b249349243b352df84ca197436682e2a5bb19a48ac517b830e45ea96dc39107dd19e633c80c0a5b31994137528f8306015c94752d7832201f496ac7370ee14b4e1cf83da872f0e5c3d9517b852645ea968c5dd0cb94b3e3a88738a59b495c25652cba4220642964c3990a3a12641fe52afa55e03b2963c44700f94b16174837290171fd440585b4a58700d402f52c185be1b4295fc75d0e35172695d85c8a57b123426045c98186172295dc6ad0e0d4ae61348706a56f011407652b580620f62959c66d08e14ac60df8275241a1ca43c68249045d4abe3ab874ca55b1f248f4525b8f92496a8edd1db0321490607e924102394aae3a9871aa5530b3c19f52a7848a0242952c38d06e54a8e192811aa5431cb4031529f8936459294ec29306e54a6e1c883f0a53311ac0485297812215fc0ab52958fb212b293fc6630e0d49a63369158a4c7180c1ed525f81b2058439c87350e761d6c3b1877501f6046c0c782e924b30c941ba8372a4a701ec926c73924931d4407646c38e4e1b0a91ec603246f0e641ed52238aee06ca1cfc39f073a1b42901c04704d211bc04851f3848a02328b7c16d0f911e5e02f91e123dd00fe13b8217007e09543cb5149819613024dac7010c85172626385c909850c1618286c9061904060b981008f2f019c3cb478180ce1e02431c0532445187602d861c8e431214390471580aa1c52430c16323e508b6035822c90bf120c924485d84fe49a242ac4872405213606a923c9097019c91b4849819245ba423c16324fd21160b19258907b058c92648358902497a418c06724c5018e027806280bf013c02f4061809e0182032c04f00c9046e034811a840f014c103407f80ce01fa117c06b045d0476034811c824301a409043f180aa0fc203dc06700f5107e036841e87df01541f743f580aa0fd21f9c05507e5047e034811e8417014c105420980a6082207ec05101f903fe02880fe81f7014407d441d80da1072210c06d084101f6033807c846301ac118442380da108a415d1491369209e42a88449037215441347f190aa1fc240ac85510351f4e43087d28e33213438c477d909a1df23a8c84d0ea11f2642e92528e27217438947b190ba1f223d7c7b10f5d1e2e3d8878a9027205440947fd902a1ff23f9c8150fe51fae40a87ea8faf20543eb47c7902a1f1a1cbc83d072d20a641e8830904720f441447d5907a1f523e2c83d0f89207641e881c8e3f218c38f480990c620aa403c86310451eae3d588088fc31eac3f0477f900e1dfa402c83510091dd641a87748e2f217c38b47b590be1ed23bdc85f0ef51b0e42586c29083212436147b3908e1b0a38fc8410d850e5e3d98396802b1c7c00a471b8e36005238cc71900291c5e38b80148e271c4c00a5239809e48e2949c32f02d609f41aa5291851619dc1b08242a39f014c8e751ef81b201448f7528d82c24a3293bc48d24ed487602c921ca33b01cc8ce519980e646628cdc0732335458602d91608b87032c2e1443580ea10d204ac06f012902460378090841b0164106443780ea10da21dc0750875085602c821484230164108420f80b2083a109c0590425090e0398242847701cc11d423d80e608f211fc073047d455e0399156848301cc12043ff80b60ffa084c0570211023e037808e811b01bc046409380de024a8a5c071229504c60388130825f01c4097413380e204ca200c05b0801100e02d840287fb016c1fe517f874245fa8a1c05922854a3e1499212a47348e402f528d80d2035409c811aa51717a40195289806e)) (q (ReplayFast.packedGroup 6 0x314c16a8d990a8a25644ab83390676089408991731a86453ca26c64f22f320a43fd5173818212ec8bc823d010a19c48b95179818200b4098819b01064cb28b9d17322f1485e5f08d9506ca25c42d186930b4225644ab80c10362485aa25c059041e00a4060543990a220642f853d38ba6175c6aa5393877a49f62e985f092f715e42e64977862646f24b8c6eb06ca1c4247bc4e50ac64e6c29748f5877617c2474c17927a5239e1de938e91bf1f5c40f48dd8c12181c025939291ab0b4c17248bd8bae192a45cc01b24f922be44f8727115d22d672d909d0812427a457c31d113e22bc45a86e1115d22d6a18863f0e0522be44f9431115e1c9c31e48af816200a4106889f28620c7445788e7116a22144bb48af913e50c403a806f00e622e445e88d52516199432e88af04da09bc2e7829503b21a6c45d85f291ab02cc0588694917b237c44f9431016602c445e86f510a2206434a807500de01cc94586650cba25c413785cf03b217ca45ec0b10052083444f9431063a02cc442869500ea01bc039928b0cca2374136826f052a076434d93a71177205441c48b9816200a4106831d12f623a445c888583fa429a0a1c31d00de01c445d8143110922ee03780710342055244fc8bb11aa0c7447b88bd016202940378073113e0afc1508f1704a24302478cfcd21260bb486948d5863a22ec45e88d500de01cc86482511e5d235618e88bb11aa02c4014820d113e23c40fe867d11e923c645e807500de0064039802921223c14850824b049e424c83286af0d6607c430184752146427422088f091a706bc1c448bb917650e41a288d29e27095478954498456431aa23c1dd0bed5116037807102b5510e2538698a87350e418e80a50dc21c0c0d092f30719510635384c6a8730d14a1c543f8d9e0b8aa1ec1af071950ee1df85f0a86f0efca1ac84128671fac27a4f5f8cce1c1a7a9c41722813cae2bf8476919b0efc27a48bb868a22ea463c8510df5230e11590c891770c7445d9437118e230ca1c48cb9ebe3d4c09d8eca91871b640ac88cd1186133ca1a85731195230e03a806f00e21bd442888590fca204ca1984f5031216e40ad857f1186111c2208f2aa86f01bc038943b068e50daa1dc57d28730d1c440543782b62202a1ac07500e2132c2678569119550ce037807102a91c9e03780730cde1c9aa18c06f00e60ad4441542f8e0a09b2a16c06f00e215f40ad415980de01c40ac542b8ada50aa46fc6d90daa237aa15c07500e216642b341598af206a40ac5429882e1532479c4cf09ed23ae26f856891331c140ac40f5815e23ac47980f5004e042429c83471131509e2c1854e8c37186c36854218cca1c1a441c66b04d903d60578027021203d41a786e90a421c42393c1eb04dd03d647988eb01ea50843938882a00b01d403890048e4f1b641648726a84b174c2f947ad8f5a508e42986faa8430d1c475541f8db21c9a9cfc39527911c9e17986f50e4e216a821c1bf0e253c96263847691f301bc038857903460562475c8eb110a23ce037807102160552475c8d5004e02bc08480f5021a23ac29c88f90db2042c37a884f0f3e23cc9cf82f291e70b1c171414382863b2c0a08ee28287052c0a18f5291d723ac46a8027015e042405883731e4a23ca802c4e50b4a15aa792c137015e009c08480b106e6029497f81b291e701bc8028f2506a223ca792cf250276410a479d00500de4bfc479818d1dde04fc7af500580e23fe4802818d06a24bfc479541d85120734107541b838a46f490e54198506503aa0bc04901212ad65608ab507762aaaa0ac6b70d7a14420eac1d303aa1b42a09c6d103aa0cfaa08c06b04ea1d22a07c1c5041d503602981b70e25502e06c87baa81310dc21e85712741501e03684870f91501613f8173240d077e10c81b703bd500e0bf8335025d500606493ff82f203029fec0c927f705ec06053f98936100a9fbc28104b24fd60e3823aa7af05e49eb53f38ba61bda9f8c5f727df455437a537589ca4dd29f6c5d30be94fae02592d292874f4c0608071067d246e9f5891b077a250a9f5c3bf077224c29f4c44308823b3a9f3c69b27cb1c8c42b53e38ba2175c5f85329a6520fba3a7c0ed0e9e01829f0c0cb01863b521d2c3a50c5a0ffa9efc035088601f29eec549083948961259224a7b706fc912c07b244a48ba9ecc16901b2046a9ebc28506e54f5691a807aa7a701cc14580c0a7a315cc0ad53cf81c60ccc2d291c6a79b034c06c8ebea797038c8e353c98e2e1caa9e3c2cf06e51eee02887baa4c3498491753c584964f0e0df922ea783012c01953bf84ea06e4123822ea77b14949ddc17d01ba04229dcc51d276f1264201539b89264e6a9dacf4f0a3a3d2a9d9c16323f603fa9d8c17f066a0a2c1b953af866a466a9b5d36b0b694eb613382c5818a024215ec2c501560af29d5c57f011605729d4c9d50696301a9d3c5d10be54e9626684f6a74715d438353a189ca15929cfc34f07114e7632f8706a7370e841ff43df902a20ba1eac3d5003e0f7a9ccc7230d414e5e0638090a72b012422e939387360f5a9c8c6cd0c154e3e3f288190be21af427a538d89be13fa9c5c1eb05c94e2618e82e6a70f15c404593858256056a9c1c6cb0c12181c025839d07ad0c26378810706114e06167937f846e0cfa9bec1a907114dee2b8842f0ac5) (ReplayFast.packedGroup 6 0x1f8c3fa854f027203b2309c0d301fa1d7416386110c261eea438c94d12f20fd437d8395109e1fd498489608c2709fc02683e5040a07ec100871b1136010c17b8e4a8c2301b4034887910e221d49a186110c26133c8d34e5380b2015c0268e671c36390c70086a902c6034c7418e5301fa09dc43391faa91f15bc383546f809a0bb413f886927654b3e49088ac9ca701647338e53042e3a0a86dc2ed23ed434e7e68def1ba204ec6f64fcd9f9a375c09f8e1e9f9b051409c8dd49243009400b86690bfe0f62459c189102616da436c07d259e03ba1f6c06700da21bc6ee845d1d190c363dd853310e503e613b86a91ced03de18680f9292a1c0407b83ed0a7e21b2456c4fd0e0d21b605b80a700b60164012801710da3a2c84f90fd07b618e445982c328e121b605b80a700b2009400b840b080e396c74483db0c7222cc30182c328dd0fb6380805b004a005c29f853912aa21b431b863907d921b6455890d016e029c02d896b05860a9473b840b21ad0fb64b383db07d60b2e87e8e8a81ef22b446b94950a7224a436f853f124213344978701291e21b402d805900ae0134012801711463f3431b8639126a24c41ed81fd0ba2427c72d8fc5213a0fb407b884100760b2c9e480609f9b03e4a4a88ad11ae228c38088fb016e029c02c8057058624ec15290931f9a436c176870f21a54cde0098005266d525e02b8e1ca92b0c849bb455792ce521c2ab497f8cd2198c4bf548f80ae204c2db8189022103e618f853f01f24ddaa35c03b00c20f143da872aa37f17442f851a5856a0e324bac887068e23b207cc0f9061a009400b946b1bf20f6c31a86390a724694255897512a1469602d895512ce0fac7c7497592ea255c26691bf234a4e92a35c0f900ae24bc4908539022224a40c487e681f3523c01b8057022206840c4830d00b60134012801701f251ac31a83db21fa21b4497892100c2221c45189310e5603a42db88ad101a235c9c781f7076e1c5aa35d48f01f20c3402d8025002e519c47283db21fa51aa07cc0570a7200dc186805b00b201347e2909f214a1204205886d00c224a4a33872d11ae03e48dc920711da0d4ca49c70f213552460b187c8a91f0c3405c80b500ae009400b948f124214e408881a1110e22b48db82e70d9e4c64a4888e507b63a447448e230b5e246c09f933d0ae237742308706a92302e405a80a700b2005c7338e210b5e04fc6ec808f011a15c495c548f861a01640128017291e396c74483db28ce2392a47c30d00b6101c7454df980b637e4205840d1f3137e602d8dfb080e37e287ec40b081a43f2472c8e5116622aaa46c025002e17fc1ed46e58dca0c64381548b80b644cc75dc40b1d75522618f93778dc21c0a995c66f0e0d22ce31c88a3095622ca456c6e5062a22b2472c6350c724ddca4484ab11ca07f44ba509587224caa833c05b00b23984833821d212941a602c8e6520d2087484b53778c6a4ddaa44c8db03fa259aa43c8db12ce07f445554858172029c26091af290702e405384c70cd2130274ec0571c360bb474e5481842e3a12a3fc5730256055aa3ec4630e0d51ee2be857f07ad516ea2d8e44a8f315cc383547780b2015c1b682d5061d51d602c8eb9217a086484754738d5a4b9aa37ce49042e39daa36c0591cb6424c10e9064a0df086c10c906ea8d7228c9bbc8d703fa24d24b7c66f03d64e4417048ad80b2015c166830a861b1b8429f853906421c0c186946a8aaf016c02c83eb2169155602d80590bb618c2186c0b9016a16bc37080a700b6009400b870328de0c3426391070aaa155c1ed946d11520fac45145579d1e016c88390ff0812228a2aace8f00b6441c02b8fdb016e029c0268025002e086c10c90d920fa0afc12c8263048a09948638f2d0e0e09ec01a85710aaa155c1eb910d201243fc242844502d21e02186c0b9016a16bca3786e10e06029c02d8025002e008c31b863907b622b44b781f10cd61c1c2b88555098244348838e8f21fe12141ca830d265525be012801707b651cc1868935129a25bc1de8e89043241e2186c1fd061a4ddaa39c05b1d16086483d430d80b2015c1f5870f061a2362456c025002e0f6c02d88a91146229c45888ad07d60ef487e547180b63a2c10d90d6a6ef016402b8929124224bc49a89310db613340fe85d111ae0c2c163884326ed51be37087030172029c02c90a3098e130435691aea8db18d4458546ba22251a605c80a72881519e02c805706ca0c12a32c0b9004a114c2ac8434a8a71cbc3de840b07de001c030533182ca4cc238ac7150411075e36586cf03ad4a060b6813f0a924b1c9409452a8c715cc0ae52a1895a4a843ee5461a3020ffaa2fc49b07fd5176315940ea8b7410410d9032a8b31174a2bc39b0869515606483810b8206caa29c0d5027e04722aec55d238d51468e2820ca44b0cbc12594510236000c0079224a8a31dac3b487930e7608b4002807aa89f1524090524180d601a473a83351c55489613a9224a42f139c8b9c3a90da136562af91689b1705a406c8139248106c60d884bb0b99256629b895898a7125c32a83a9086d256636b86d90da62f844ac8d8b0b321c444b8836d18a632e24acc6d50dae1b645f09217197225641b68c538686314a6a1c19b12f5256636b86b90da61b6436a9217197236545f087110b46168434986870686))) (q (q (ReplayFast.packedGroup 6 0x3a2c87e840d2212015c7ec8059213e128425284ab01ee02d401b80d305ee1ca439587310eae1cdc8ec879d262a43dc28f8f29128e0444a2a814d026e401c077816909e203f470dc5010a85251e02b805b1fb2016484f80a7009a005c86b947104ee0aa41228091011a1174882806d0f9205a4088814d200d147e02d8e8b006e02d4011807d106204dc0a2813f048a411c80393af28aa431412590d685ef016c745910b00b2427c0128017249e41ec30183db07b2147c456405d89a2016c02b805d1c363fb202ec2f701ee12ac25284d10c22150c087840d0942127c05c80b500b638b46fc8fa51f4e3d8c27e85af0a8a251c02e8011000603647ab855f1f4210743e687d10e5a1cfc729807d1da1017602d8f6302c601647bc804d004a005c0118e471da2395c9278e531eda017430181f106b24eac43f4e5780b2016c7bc87290eae4c543878f949ca7016402d8f79002e008c02f924f04363db47c28e4b8c06098c0f84e4780ce00d403e87390e6a1cb43ad87c900be07e407d494780b604dc7238ed102763d5c2af8947079a147c23b4e47814e005c4bf808e9c5b0bdc07b84a509a218442a184f1021e103405a80a700b6008400b803701a6386c82e912302c613ec27e886d1e7e38b409b8139011e405422e8563026138b602c805b216600dc05b80ef0ea21d4c3b9872f031e493c906837521164884877486d828a21b270dc61105ee03dc25584a50a86103405c80b50b5e137c2b784ff128e0f3428f870692ff11bc3834947804a005c4a383d892e725cc7fe813f1de525ce0a281391dcd258e3ab80fa928f1c1c3368667128d147e334897f130e25cc2e994390df50bde2808611081a134425084a500b6016402b8025002e008c29982f707b637e47ef90a9021e034c82988450eb21d7439b872f249e483484190e312c607c217bc2f70a02103402d805900ae448c6fc8fdf224a42a4087851f0a2e034c82988450eba1cbc92790830bf64b024b1c24504c620c479b42f78a02016c02c805705ee522c85a8fef1f4e147c28b810f01a6417c422875d0e5e493c84685fd25810bde280805b00b2015c2fc810f05ee3f24859902d1ef2147c28b803701a61b44422875923b2015c02d80591f92034c05a8021059e03b409b8139025e400a4a8c57111350bde30185f90bde016c02b82f7276a3f0401b894d836e0864927872b0ef6078a490c8670f910bde08785ef0a02016c0268921129a09144a8924f2116408c7b6851f0a2e034c90686d1108a41cc3ac873710620bdc7809081272a21bc036908685ef02dc05a82f706fa4f1a4a8c05b009a1ca439587570ef603f407f80090006003c06987c91eda07e40f0494d816e029c02d894d0e52493c8118f6d241a41cc15d831706fa51bc840494d80b60134011875701fa03fc00480d301b20bb43e48f571f2a09ec9d78f809243043c05a805b02de05a40b1904f1ffa417428f8517279e1b4243cc6330dda1552437c2ed04fe4eca308c4ab094a134402d8eaf0c22016473080571c2a1284026810f1bf638f4069816310f247dc176886e90f3016402d8e6104fe21be3878e968c23016c036806910de21ec7558e270cd2157c44d44dd8ce2022c23d44d1894212ac07b840b080e13744c386fb10a221643f288130c2221e44a8918f09ea16dc26984d1099e258c490895700ae169470d492182c603f43b087c107ea183c3214879894a12ac26e89470af6184407b8407081614cc43c80b9016a3a9c27f84df0b5d21e61e686448c2312ac26e840b0942522c74994971c06034c02c840b1cd2525c43d810f1c8a058c490827f0c211376203840b0942129407b8059004a005c26e948b1d26525c7348ea910f214047088e4707ae253444d870f1c5a217474f4e478816101c75484fd1c431c1c708c025002e19a433383d8929b102c7019497291625340878e44929b058c2a280d31b1603f471687590abe1f2c4b08eb490f301642058e69292e150c0878e031c8a034c0b1867d0c220134176827f23ee0c341f5887892430164734804d23ee0bb4308c70f1d3d1376203840b0942129407b80b9016a00843088e891d4e24844bc85af0a0213744a68e25026237b62be84fe929b015c7098059129a397a4bcc4df0ade13fa490c40700ae102c7098543021e140428f8e3b1bf2058c06980fd0eb21f2c49085451b1638942af8ea312c30e5420e492180ae384c02c8e5f016a00844a68e25238e51dca378920929b2174490c70f1d29184620584a1094a03dc02c8057004a005c49092cf07ae150c28086111cb63a4470783ed01f2169444d8e230e3705a4a054611a59e03dc2a184a108161ba42808025002e0f6c30185f907ae248402c8057021e394c28b85a50da2226c38d86111be237ac6f6885d10e31c3c6fb471b80b2015c7188e071c3e2174309c70f1c7118461638025002e0f6c3018633080e102c250805900ae184c7058e090c22010c0db88711c0a035438d82770d52383244dc0b5004245640984871816a015c010816102ca38147088333238d1c6e02687430e961c5c3e083e510e1184e02c804d01a6058c07e87610eb61f0443883e50c26391c38d920700ce01b46ec93951cc51c6e021816301a603f43ac91d90eba02d402c804d0042026438d81b91cae226c43a8d8b1c420cdc8e3489b808603c243ac4cf09ea) (ReplayFast.packedGroup 6 0x37ac2bb81e322023eba0f1c2f70146254c3be8deb1bde142c2d8848903c6254c38082f701461df46f58def0a1605c42bb848900b23e041f48dfb08ce11747bd8f891f5201b46f84dfb80b2013476a8ec51d921144769806d21190fa6244843f0aee37bc0b887011f020fa422884b900ce142c0b884890c8a190c301860f1bf60164026908d1ed2087429b88a89bf701640268f731f0e3dac42a925d249d0fa61f48f889bdf15dc02b91011e9937ae3be82f7014612244a98057200637aca348f4d02e237bc76a8df388da25fa6f8c04d211937bea348701087e0fa47c48f010e0e01647bd80571e9a10fc05a804d004215fc2b8810f02623d946f78f5887d300d402c8f7b009a005c011821b04ee0fa43c08f6f048a180c0f84deb9f1e3eba3bec2f7014612244a98057081637ac701850b03c616cc82e41e38efa078a38ec71d09611df6033806d1ba211746fe41e39be6015c6f58171009a43bc3a540a392a60bdc02d8e9f1f46028c2d9810f1ec5028e02d8dfb1f4e3e5438080571e9605c424180591ef20134012801701464464903874b0efa1f840f183d9087e12c434b864483c717bc3018f6d007208640db81e28147016c6fd8fa71f2a120c02b8f4b00b23de40128017021e3d8c05183d91be2180c43b8f6d04322182051c05b00ae3d2c6fd8f9502e201647bc8583009a10fc2b880a31da211747d08563280e137c39488a7249e3db2051c05b00ae3d2c6fd8f9502e2120c0268067006a1d2c3a387810fc21dd405184b1032a3e1434b8375127d3e5602c805b1ef209dc13f8f851f2a46461be91238d5224fa88cc0b900b6019c0368ed128b23e8274fce9f0b8a440274fc0b9014e3a7a7c7c4632201254e7c78953220311943834f8f80b637d66fa8f8f08163e42877c7ab0b21254e02d8df51f1e1c14012801709fa0f5c2b8889b08b2118c17b858300b6015c2058fdb221a4024889850b0a92229c170895321d31b3c364852ea1671c9427a4def81b237ba439c489009a05c42858873211b086c13b87c90f761ca4001805ea117016c7585087837e218a232c0b9014e119470884c2a02b08648ef4fb184aa20c491a805e9f5b0a5410d90669f5715dc1eb4949802e22dc9cb43e984ee06dc12a878100fe0fa439c8783041124fe05b80a70585246e48d893f077625227d2c7071f3b02e405386ad08aa130a7bec025002e0f6c33683d69ee3412420590469eb7414c20590549e9f446499390e89c03130c336864492d3009400b83db24660f5a4a3d0ff0b7e440245bc66b0e0d17e61d6885110ae20643e285f908261b4433e8687058e25ac4b48843094e174c4a083cd12c921c6176911c85ef0bdc02d8059004a005c4388f791bf622dc7d18df91f4e251c70083d90c063d3a700c2f710e2016c6fd88b71f463e9c7c78701128e25b443b840d1bf201647bc804d1eb614cc1e689551c0225927adc05b1bf63e9c6fc80591ef2229c7a7cf4f1ed9251e438805b1bf622dc7d18fa71bf201647bc8025002e14f445383db128e3db2700c6d70dea214442788190fda505428885f509ae136401c81b72792493a6f8ce011bf122de02d88711f4a16fc17b8871116e016c6fd80591ef202e405384c70d663d9c7c248718172029c438840b081237c47d78f9f1f6216fc74f4df190e20bdc6f894691eb53d9e10d88aa9eb710242058f9b004a005c0118f5b1ede229c30181f109fa45c41ec4f5b80b23dec7a7c219115537c643884090816016401280171be216fc7bd8f9b0a7a229c1ed8f6f128f17bc4a34df180b2015c0268fad1efa3d3c7ce85cb0b8a3d9c700843f08ca11446f88fab1eb612141ca889b0a8a158c20e84fb0f9a229c396924f1ee1380601280171bef14f41eb4df181b2058c21f845108ce3eac76b84851bdf04ec72348719c060bdc70090150a6e21dc28080591be2015c6f58df5009a51a46ff8481021e37bc43788709be701646f880b7014e09fc13b8df7247e37ca0e0c1c303821c7a841c6f521031c7c42750159bea405482ec10f1bdd405670090150b7616fc29e8dff1bf2380ca468706a02b015c6f5816300b237c470082f7017202d402680f710ee25542d7896d0a860fac283850f07ce137c2b7896709fe1b9c70186f510a220642fc86d1058e1c3c4218df7038609fc17691d28bf30eb42e785f90be2259217bc5b100ba0bdc801cdff1ffb51a470147bd8f7a48143ae9207001203f27cbd4830e0d3e4ea408e688f8f1f1c42c4f819e021c1a79fc6450c86176c3054f01816e029c35786450cde0afa773c0b9014e4aec2634e8384fe49aa17bc05d0172029c17b8e8308123ebc7cf8e9f8982520ca3e4e8385ee22de02d8fa685ef017407b80b9014e016c17b8fa3098e016402d8f791f461acc7c2821b116d0bde741805d004a005c011840928d23e6c17b84fd1d3e0f647738f6f22e207c2773c0f71dce3e2435486449dcf3eb402c8f7b04ee086402b8f4d021e3d940b1926b0e1e3e5a74fc0591ef603dc3018f6f043222de45b91910df50bde20494691f3601647bd80f7114e3dbc10c82f69d2f114c95d4e8380ba02e4053805b1f223e3c26384c108123e347c98e5788c64aea729d1030812442a716d107129b102487f494780722532453c025002e498a28fd06f28d90bde45b936b114d017602d84d100ba3e3c02e805b09a2)) (q (ReplayFast.packedGroup 6 0x223444b84cd0dae1fce28887f326dd21f628688908f8f015c08846ffa58a44721d8c3b102c6015c02d81671fda05847da85bf00ae016c05c80a70982520c2638fef0823254495d43b18386028c01b80b9016a029c02d802108221304263843f0dfe1f1c43e857b0afe15c4231813112e62194445888f0762254c39c85051e821acc78d821b10fd254e01b805b00ae0134396805f241a25247f786b31fa125263ad80d3108e07dc38c488f816e02d402d80571e6e3f7c806850501a6497c39c91150eb64c5243ec43f00b64aec35880371e8243c428287efa46a48323e3c0b9014e520c97884c08dff02e405384c70982070c02d80a300b21bfc7848469257642d237fc05700b601647e480d30172029c260843f290600dc0a2850510da1ce439d84f10eb61dd442281910a02150c07b85850e0e52142bf888e8aaf0514926850489473eb402d9067043241ca208c4a3082215562e289488823070c05180370ee21cdc24f805b00b20134996841110ca14f429b85411116223444b84cd0dae1bd442b884f0f8a1fb4207851507720ec406985050e2e070478444a38b620644208c0b5026e008402d80a3082225cc098856d028a3ca43838f410b7e1c047004411826e029c00b808f0aee25220e1c05b01463a2c0e1810f1c7a10442d8805b00ae38540b180d301fa1d6c3b980b5014e005c0c88137028a04e46f08e27011e023499291708823016c02b8e1501463a2c0e1810f1c7a058c06980fd0eb61dcc3af879d0eb21044756850d032204dc0a284a31bc114362d9805c8947016c02b8e1502c6034c07e875f0f3a1d7402c8e61014e013400b808d048a1554738850d04b612ac2518e7d10ee09dc3a3455580b6015c70a816301a603f43ad87730eb21e3c02c8e61016a0084035827b037e1eec91784a1064a064409781391c4d104602d8e3d0172029c26084c70d2e10442aa803d008a37842338ea08aab10fc39b805b00ae385406980591cc201342828de108ce3a8422b850d1d5639c41c983b28a1b029c00b808d048a016402d8e6108aa096c7268e7d042e09dc1544505828a01f222ac0a7002e09740464411887e476439b805b00ae3854069813705ee378423392b71d410ece03581bf0e2d0bde01e807c83c7009400b85751f55070e02d82f71d5a078c74580a3017202d405380250042005c29e8541021e070c2dd856d0aee15e4757813107ae10d40478e271d423aac6f080452501070e051805b03c638f417b80a7002e173438385831efa3a840e18137028a378404786710119070e051804500b6015c70a816303c616c406980591cc201340c887730ea21d6c0778847099a0ec417582ef0a221fbc3f9884310b2070c37d887d0e310c6e0a292d685ef422c02d81e30b9638f417b80a300b616fc75780a70172130c2bb80571c2a058c02c8e6112921c1c6f0803d08a90bde4a981e38a02016c74580b9014e078c26084c721161c04a39854283c7016c745810f1c7a009400b8ead05ee16cc0f187010dfe14fc18d8f7907b615542ab41e380b63ab40518e8b00ae38540878e3d05ee16cc24185050a1a058c28080d300b239842a1896d03c60eb40228f790dea213c0e083b312d6129c4a0857b09fe137c32280b9004a465c21e86870c850ece43b804d0d2e0ecc4b2863312ce521c45582e903f647da1d9c3bb076612c43f0801485ef016c28080b9016a3abc07b805d0b5e150c4b684df0ade1b5c27f83ad03c71bd43e384108147078c17b8ffd0146078c6fc4f8380b63dee71d8e41080e38f27bcc05b1d623aa42038eb89ee7101c7324f6f9bca101c6ef4f659cf6101c74042f783c6028c17b8f6f1ee637e42e58e450e023d943838f778b0638027b9cf6f03c6028c02d8e8b1d1238dc20385cb1d1d25264a4870688ab02e405b80a700b6013401184c3087e19c43318455047a3aac738848704f61e0412582bf1cf9252605c80a708d625242614f6f85ee160c0c480a303c63d943838e030a8238027b6c04d0e9639ae13b8e6a9ed712240b385b121dd246e05c80a70986199c48d4f658b8a37e26ffc0571c26101c70c4df99bf237fa700c7051c021732735c27b1cd537c602b8e13080e386470e85c50e023d2a0f1c05b00b2078c6f88f789e9738043834df19e9637c47b28f698b8a1c1a7b2cdf103c6016ca348fa69be337c420681e300b63e8a7acc2ed10793d36965805e9e9737c420681e31e96016c7d18fa70e0238027a5cdf1007610340f180a305ee02e405b80a700b6015c02680231c5a394c7ec86ad1f3a05c42619105087e19c4331846b090e08f479490c504f61e0412582bf21ad380605c80a70d5a38027a4c25500fd37f62e594829be3078c051805b1f3137ae42b86fa90e709dc8fa41e383c6102c20482f70146016c6f58df11c5a394ca348059213a142c25c85370a82255c439895b1bf71bec34fd3e50d3d37c617b80a30812102c0f18deb00b23ddc7cf8df10e0215dc29b8f8110e63e0a6f8cf9b28d23e7a6f7c58d0f561d826f5c0571e91078e17b80a30812102c0f180571e92142c24480b9014e016402b804d1f363d247bb9469098605c42e286b312923e0c76780672119254e2e292ba83c710247cf80a38172029c01280170146078c1eb89531c06102c7d7853d0981254e00b802503c61df61ec85ff07d322b41eb41e38efa) (q (ReplayFast.packedGroup 6 0x35c160819721fa394c2519106832f016c160910b0146015c02d82c11fb2034c0e18059213e00dc0cb87290e9a493c1cb907a832f0b040e180a300ae016c7ec80d301ae128c88386af0b8244240b884830e7a171c3d390d70702065c38347a780b6016484f804d043609dc49046af83860b0402d80a301ae015c7ec84a3220e016484f804d0d5e44240b884830f5a435c3d38277241a248439447ad8582028c02b805b1fb2034c06b84a3220e1abc884817109061cf402c909f016a029c1c08197036604dc3d680fd01f6140417488ad004a005c1ed88e50a851eb60e182c100b6028c01b80571fb2034c02c909f0eb21d748ec872f01de493c27888a720f51cf602b805b1fb2016484f804d060a43dc13f82ed10d247da357c2c100b6035c02b8fd90946441c02c909f0b0603dc02e896d0d5e1cf41a782ed060a236a39ec05b21ae062487b8381121a1eb41bd46af8386016c16080d70946441c2c1805d00b23d9c84f44a38b9651a220cc0a7004a005c04783d7026e21921cbc8a709e203c21aac25500f50bbe3808025002e229c30184fd07b24b9432242c1821e035a133d125081a44c20cbc0b7014e009400b8e11058219c433783d8831702d4053857f2445035e0e180a300b6016406b9047205a062c81e819706aa099c1778263204608641cb43b18aaa13021cbc0a7002e023c02d80b90e0e22942bc84c11156129482d42ef86aa099c02d870708d211b4177435580b602dc0538017011a02442bf905f0e0e1abc15f419780b600dc779819706aa1ce403d8245016e029c20c4355832e016c02b8fbb01a6016481680370e5a1d443ad924f01de4c5481184f1209e417c453932705df414c206905a832f016c77980571f76034c02c902d006e02dc05a80a7004204dc4b9812f064a0bbc827816f04fe0bb498a926b0ebe08643d4902306aa0dd415d824504b2065c81a42ef804202d40978325016e029c02d837d280640d4922819780b2016c81681bf04f6019c0268025002e48bc3c887930e5a1c6439e924f1062408c21f83af20be0d64829418b8146016c02b80d71f76034c02c902d038602d4010920d04ee1ca43c68757262a413c0c58137032e3bcc4b99403025e40d419293c4832f028c0e180d700b6062c09b8059205a4834398879d04ee086c0538017011a09141a582a68317016c02b8fbb01a60164944902c81af028c0e1803700b6016402b83b103160e5c177809d013e058c0b28fd91f923fac7e8840d0a1a483410d8fdf1fde1ca4395872f0e661c048f691d90ef61dd43f08197094613c4077800f01ae081ca0f853d12d9128e02b805b00b23f240128017114e0f5c1ed8fc1087e17bc0db84b105460782177c1c30146016c02c8057094642c47f590ed241a086c13b886705dd128e0e180a3006e016c02c8057081a14340c887730e5a1d4402f84a312a248347e490a910e242d24a8c05b00ae438c8788fd110e3229c069886589e203ba3d3c05b00b251c484f4397872e1f1a37fd2030e0d0e5e37f850d038610341cb818b014600dc3d380d302c6476a286c5b10a191e9e02d8057004a005c7ef8fef0e0251ec7c046ff83160ec40e180a300b6016402b910721623fac06986ff06ea0df4438922a8dff016c05b80a705861aa4898439783160ec40e180a300b6016402b886502220e5c4a890b11fd6404c4a993d9064a1bfc1ba837d0f4e447237fc05700b63fac02c90b1006e02dc05a804d12ca1ca4177875704fe1bfc423496580ae016c7f58059216202dc05a80a7249e422415d826327ee091479e90cd00f6490c92f911c92a7034c01b924892a3070c206887d0a7a14dc2a0888b111a225c43fc4cd0dae176685986f48b0f1f9427a439790ca070c05180b5009a00840988397081a161c2ec887d0b6221fc0b384832559161e02d80592152161c85a45d9816a0084098805b04fe09ec2ec940306fa448c86745d980b6445488f85879bf2135e3808f80872f008405a812f064a219402d805921620e5c13f827b223a500c866439780ae016c7f58059216200dc05b80a705de493c844839708330c7415d4397848a098c12c8f3d27b64332177c16301a600dc02687290e561cbc3ab87c923b21dd442280ef0322140427885b10b0e03dc2a1418b8762070c05180b5014e016c02c80570042005c09b81450272062c8588feb1e7a404c0b1808d025e091419282ef2416096c84490cd249e06dc13d926085df008405a812f064a015c02d8feb00b242c48768953241a086c9358729223a1e34a0193c32199062e0518145026e070c02d80a700b2015c0268017081a25441778fd91f923b747ef8fef011e0234236870108ba09147c08fe91fa2254c036847f241a086c39487310f921e740c582a685df008409b80b50146070c20689510262051402d80a700b2005c1778f092152023c2378df90e0d0bbe0b180a301a602d409b8021038610344a88131028a00dc02d804d12ca3ca479b8f410e0237e47c08f1b12a6483410d883d24d61ca439582ef05d63cc43ab9403108a3c5403592b107661f2426b84190bb20e5a6fcc025002e15c46f9c4fd07ad37862b8847692cb029c00b808f011a19c405a8021235e04c24a9c05b004209dc13f827b21be500c8614951827204dc02d80a7002e25cc8068df3011d223e13d886090ff14f429b85411116) (ReplayFast.packedGroup 6 0x1bfa0fbc409081600dc0698059082207dc79c8f0d1e8a0e5c38087530e5e3e049068f1e83ef102c20480d300b207dc85e830d215507de0a28067006e034c02683e500be4abc0b1803701a6211c42281f903ee0f8c1f391ea8823102c01b80d300b201342688411217a080484744d1881601647868f03249e1ca43ab81c3262a3d0c3878f3288231c04205803701a6051420884d100be1ca4395875723b2211407785010b9313c42a144d19f0241a2208c701081600dc069804d04020f9490683ed9f0241d21f2c145006e034c91d420180ce0802182c409081600dc069805b00b201347ad903120c60c1477b8067061a4094100c1b70402493c1f193c8861b00dc01280170046180c1cb83d903e21d4421f82450e7220c2182c0a7060a1bfc812430580b240c401b8219036e25fc39e4201836e0864033924f0e521d5c8f6940d01fa0f9404e82088317028c06b804301f2102c2048037021e034c02d8059009a009400b818b1eb640c483184fd032e229c1eb8ef7204a1164033924f036e4e7c830418b81ae102c05180d3031613f40cb82010386211407b8e1a8403009400b83d7087e00dc02c87590eba1cdc397850500be3c347a28219114e3c0a0c5c0d70816102402180a3016a00848968701031615fc2b8857b0262150c80785011b1604e444b888b0df6133c859418b8086035c204840b225a1c0402c90ab02c6028c01b80d301720134012818b0ae615f421a8543224e14040368485072a21143dd87590ec21c5c3e0820107e9062e02180d70812102c896870100b242ac0b180a3014e013400b808f1e72019c0a28891112e1bec42c88130b6a1224285886f211a445c8c890e681f3102c204810f017202d4012802101f215b42bb81e30af216ec098843520aa44ac80791270a1615246c540f98a8214f42d884090816043c07c831d03160c147c0912c860b102c05b80a700b2009400b83d7087e3e0485e9063060a04dc0a28f45272a0234910913704b651d4847806d090a223c868430582c600dc05b8f4d032251d43b892210e6e14147a2418b806e029c02c8025002e40fc87a90e7212e058c1ed88a70bde41d410c924f036e3d343958137028a1dec78f91f303c103e629e840b081203e414a8059043642f483488a7215503e629e840b081203e44b4912c81f300dc02f872b23b21ca429b853d0816102408780d300b2013407c839710ce22a4855905507ce09dca4840f9806e017c39491ed0eae034c02c8969081610248559055210a09dc42281b707d60822021c0d70146015c00b80230316383c06980f91d1e101c2408e931d1213440b8850b061a39dc182803d008637747258e48860b17241f6818b0146015c70780d301f23a3c06b8481080e3a2426881710a160c3473b84110eb247643e38e9300b2396c02683051efa229c72481b70e2e0e543578e8c860b015c70780d300b2396c05a80a709e203bc09b853d03660e0429983051d0e0bb446c45c9831603e474780d7080e3a247498025002e1df21f6c4110eb247640c580d701f23a3c2038e890146015c70780d300ce00041f68ddd087e1062186c0571c1e016472d8025002e09dc3dd830d07da10fc1eb44d18f8e062c06b80f91d1e016402b8e910b8213442e488db0e1e0c122e4ce9100ae383c02c8e5b05da1c3c74344118316035c05180571c1e034c02c8e5b262a3a1c0e1870f1d2103e605c80a70f8e172c260818b1d261f1c2e580b9014e131c2088ddd1d2e03e2208c4690172172207cc0d703163a34242806d087e028c3d38e89008a0e4474980571c1e034c02c8e5b0172029c026886510d238dc6fe85cb098e03e42088e2302d21d0a3d3c18b0172029c3d684630f4e131c95d8e9290d3016472d80b7009a008c3e587370766107c7368647047a091403f4865807a019c06981630a0a1ce439a875b0e321f240ff80fa8f5b02e405384c10f4f172c3e3477f88ca02e4053846709821d560f187068e7b029c012801707b2024420c85ef048a1d543bf81e0832f009400b846d1be5062e06b840b0146016c02c80170046065c0c58e2d2146444c927920d20fa4364453860309fa4ba40f8418b8146065c06b8409017202dc053805b00b2062c729909d249e483483c90d50a3f491c359826509473da4263418b814600dc0cb805f004a005c232818b0582147c301947d07b10b0623280b9014e1acca3e84c2831702e40538025002e062c887845103eb37dc260418b81ae065c0518059214e483486e924f20fe015c7ee80d3006e017c026806d090a0e540fa8759262a43ec0c5904b108e058c4a481f9240d062e05c80a70b960e0426084c703161ac20fac0571fba016485380b7014e013438b83b303ee07d486491f704b2058c0b782bb20960e0487d419781ae102c0518037017202dc053805b00b2015c02680230e521cac3d88737032e394c8538fdd22261f1c2e580d3098210fc2288467221e3cbc2428395083e01fc1d98647048a08f48644197832e0b042518025002e1df422dc45b0d5f116438344a38146035c20580571fb6034c02c90a30e5647643948037221a01b41ca940d072e41f2160c1970f8e02e405385cb0982395c26341c382e2142c07e41978e521d5c06b840b0812028c02b90ff1fae034c0cb85cb128e41142858844832f035c204840b28d243fa06bc05b0386))))) (q (q (q (ReplayFast.packedGroup 6 0x3daa1f6c059009a397c71d88651bbd0f9e05c80a70986246c95d8ea887cb05c428582770f750ec602c8e8504ee39a2155c2ab061b4c0405c80a707610aae034806d00ce37546f194651f4a37a2154c0d701f20aa40fb8f6504ee010c0878f8302c6028c069804d061a1a5c1558ea5072201141f283e7060a0b040c783b30e2e04dc0a28e75036e3dbc22a8e5087cf008c035886b1cea4a441c543e5855209dc05b802306ee3a6c1f2806b248239d433b824287cb3a94022839102c60aa4069804d058247641d98e75082203b2160c75905821d0a155c0d701f20aa40fb8f6504ee010c0878f8302c6028c06980a7009a008400b840709021434155837506ee3a542518191026e04e471294031cde01ac0a2871d1ede10fc04742ab84ee058c0268023032a1dcc3bb83050eb61e740358069262a0aac7378e251d2a09149d7430d81ae03e415481f71eca09dc021810f1f06058c05180d3009a0c341f2850d032a0c1418e886a87cb0aa413b810f1f06058c06980b500420f9498a82ed0ebe1d6c3d487732662063c1928137027204bc71543e59d4a01141c8810f1f060aa474d831d02c6034c026886b060a063c20883e51cea0ecc3a1430d81f207dc06b8f650086043c7c1837707ce1204244830d1d350f9e07c81f701ae3d94021810f1f060ddc1ba83e71ede0aa413b8163014602d4053804d0042005c1f684070a1a3a542518191026e04e40468e25048a04bca0183251cde06fc268d22f0f265042251c16301a601343b983050eb601ac03488471cde389420cc2e927610fb60878f8306ee0aa413b8f790e02058c069804d1d4a3a6c1c8804507da0c143a183b31cea10440c885b10315104601081370272500c71543ed90f60a94433418b81a61eec3e485010e9a062a1f3c0d701f20aa40fb8f6504ee010c0878f8302c6028c069804d00ce00f40a283050322063c28683771d4a3a6c1c883e50f9221943a683b901dd0f96244830d8e1e3ada182c7730ede1d6c3e482c187ce03f20fbc0f90086043c06b80a303ee3e0c7bc81630e023c0416081bd127e3cfc122837504c63dbc01e814525a90b0607c81f70d523de2154c0591ee6397a0fbc6ab03ed080635881f78172029c26184c7037a17148b841bd816e029c15f41bb8172029c0fb40f98086043c06b80a30172029c00b840901f206ec0de877f20b2080481d92990d66128a100c0590efe40ac06980b9014e483439487570386415c2df84c1098e11a495d41bd837603e406b8409014600dc021810f01a601640de903320563bac18681f5203210fc1609027043a3ec20dec1bb01f2035c2048043021e02e405381bd1d3e41640fbc7010d663c0425141bd837603e402180d7014606f40fa8451087e043c06980b9014e080490687290eae070c0fb82a91df21a5c2df84c683eb02e40538025002e07d20fbd20d0e561cdc01b81f700fd080601b80d3009a3bb48208201061a4072154c03701a6483410d82770e521cac39891d90f3a0aa40fb8efb1dea0e5c0368395281a3ba20fbc24501a648343948757262a1cac8ec8737006e01340108023040201f41258137027e07dc1cb8fff20a24ebc81b41f7a042406ca018ff4837b06ec06b84090146010c08780d320764834394875703864c5482b870f209906ee07c80d70812028c06980b9014e01340b181bb0b8a1304263843f08c611a4229830508221aac78c90e5028a121472341bb81f2035c20480a3008601340dd84111f2e058c01b80d3016e009400b85b10b7e14f40fb81bd07ae10fc25c831b07ca070c98a8f471e6a4c9c79043e5816e029c3ad875d0ee61cbc0ca924f06ea0b0c79188a71dfd06f60b180d3037a1d6c3b98191032a05141ba8f3b24a23c620fbc5b102c602dc05380170efe06f43ad875d0ee61cbc0c88195249e04dc1ba808f011a12e416192b920e106f60e193151e9e44ba0ddc16301f2035c20480a3006e034c02c81f70b7e14f429b8541037606f40e1877f215906f62d880a700b2005c3ad8773032204dc047808d097211ac23390af25723cfa0ddc5bf0b62058c05180d301ae01640dd8f07215a05148f481c2837716fc2d881630146034c06b8059009a009400b83d7087e11441f283ed114e0c6c7858f0f1dfa12141ca850b0386256c3ac87610df61f2c38b87c110a210740de81bb10aa151c36a884287db034c78890bf0a0a4cd40e141f7806e034c05c80a700b2130421f81f7060a11447738f11217214144368485072a1ce439a87510eb61ec40e1887508390f96033806d1e150c1602c9469215d07de05c80a7098e130402c8467257642ba0c5c5c901dd03e606b840b0812028c01b8043021e029c02c80f903160c140fb83e5217a42ac38083ed00be3e0437f906887db102c2048059215600dc06980b9016a1ca439587570f6247640e18845083242ec28083e307ce10fc22e85af216e151420e43e58812102c026841107ca134438083ed0d5e3e0487343eda49e0fb2357c03701a61cac8ec897f083113462058409006e034c026912d28ea423c02f81b70e521cac39e875708ba211489b83e300da1c5a1f2c4090816029c1f286ff225910460b180d3241a086c13b87290e5a1d5c8f6884507d60f9c9a043e582c6102420580d3009a1c041f28f8121ce483410d82770e521cb443392070eae0f9c42243e5814e) (ReplayFast.packedGroup 6 0x15c05c80a70e0e15542328fb91fca3f9c76d81670d5a49d418d41e381ee017402180d71ed211946f840f780ba010c06b81ff03c6525c38080f701ae01743aa81fe83c7035c02e81ff00ae010c051803708163fcc380805700b23f2c0f18025002e0bbc7e18219036e3e047e982770e0e38442ff83d90c7610fc237860f1dbe08243c38f4883ff015c6ff840908163f8a0fbc57b09fd07d60a6808e838319b48a8418b899e13d207cc4cf0b0d03de70885ff0c8903be380864480bb028c069804301ae01640128017021e03e40e082f701de01740338077007a03dc0c5870503c613f46fc83d7114e226c21f857f1f9a21f403e8e311c7e38bc0dec735072a50320c5c0a301ae010c08780f905ee0704077805d01ee01dc0338481093e135c0fa853d0a6606f40fb8e35031605c415441f5804a005c1eb8f7d08ed062e05180d7008603e40e082f701de14f4299861103e903de02c804d1c8a39a475a8443055501760e0805d0a7a3df43aa405d81ae028c02180f903820bdc077810f01a60174280853301ee058c28680fd0eb61dcc0c540f79efa375c0cb870680bb035c051804301f2070417b80ef021e03dc6eb819703ea0174255850b1c42255a0fac1c10086043c07c80d71c8a1c042a184fb12aa25b41f5850f0a0e1bd40ff8966837b009400b843f094a129c1ec895512d618cc1f5896681ef028c06b804301f2070417b80ef0a1a25541f5850b0a1e141c4b380f70a8606f4253867d12d506f606b80a3008603e40e082f701de143427d896710ee034c02681bd03ea03dc4b686f5076207fe31085f8837b028c06b804301f2070417b80ef0a1a25040b18481021e051c43e819127561de40de87e10d2e12c20fac163060a062e0ca834b032103be0878025002e03bc1ed83d909fa14f40c581f512fe37920fac10f01de009400b83db0a7a14cc0c581f507b210fc06980b9016a01343bf8de31bae01b4242839507c6058c6ed8277061a0b0428587cb1bce0f9420e41f580b239943bf8dd88317005c01283d9087e0f6c27880d300b200f40c5886d1c61062e00b802507b210fc05c80a7009a0aac7208e3f098e12141ca818b07ce05c40b786131c85062e13b86ab1c6903be08780d300b201340128017072e019c01e81f51d6639947208485072a058c0a282ab087e0f5c278853d0a7e03bc0c5874d0eae1c4c0ff884683eb0e5c08781f5087e118c100803d01a601641f485571c610fa602682ab1c6a38fc13b8485072a0f9c0b88e430b7e51a472243e7809a0aac01e807700ce034c01091f705820bb439b83b31c7201f4719813728063f32155c03d00ce034c0b182ab0a090e5e08780d3017202d402c804d072e1dfc0fa8de31bae376421f806d090a0e540b183e31bb609dc18682c10a02142c3e58de7083a16fc1f2c5450b5d0f8e0fa846304010e5e0878e411bca065c1cb8e8109ae3ae21cbc1971d66121403680591cca034c13b830d0a02142c1cb853d12d10e5e0cb80a7002e03dc2a183cd2656024217bc0170382009417b83d9017210dc33083e885ef116c0e042ab8e721cdc3ad82c101fa02841f18864855300f402c8e3104ee034c02682c10f02476412a83971c5d080e2af813083ef058c07c80a301a6035c02c804d007a051417b831b0e6e14341608e6504ee3a020e0c0f90086043c05180d301ae02e40538059009a07dc15482ab03820f9c0b183e5098210fc22b82031cbe39ec6ef8277028a0bdc39b82c0840702e405384c108ae10fc0b180d3009a0e44022820301420b0439b850528d237a2101c0b9014e130422b83ed040637a21f6c0b9014e130421f8059009a2194a348e6887cb043c15583e701a616c42df853d07da0e4402283e512363da21f2c163087e115c1f284890636379a1f2c059009a0f9472c88651bb50f960b180d300b20c6c6ec83e51bcd0fb60b180591cbe39ec75382770a1612243dd43e79c8a080e7ce80b9014e3da42608e97098d070606b80f905520aac0fb8043021e028c0698059009a07041f38485072a080c72f8e3b1cf63a5413b816321b5080e0698059009a080c7188e351c7209dc0b790da8407034c02c804d02c6080c73c8e5905da09fc8fb420382c6011406980b9016a029c02c804d040639a472e870106ee09e418683050a02142c0ca818f1cce16c40a284c10a8616bc6ec84692719080e0b180d30172029c0268277240e47dc18689490e32080c2858e9d0b7e131c33e88b087cf01640268e3f1cc639fc74c816304ee0ddc75a8305032a16c4a3441c181ae03e415482ab03ee010c08780a301a602dc02c804d0046070471f8e631d4639fc0b18391008a09dc16087650e6e1c5c1d981b71ce6393c1f393af047638a4192813927b10f9e122825d2666378a186c1630f75070606b8395090a010c07c82a9055607dc08780a30172029c18683e70982520c263843f08f20fb42bf85710af6011444d8fcd111613cc1de88930822070429c80f70a1622320e0c16301f2028c0698059009a150c44b850110f21bec07e8895109e1d6436a87370e2e14140e08dd888233f3402c804d1c6238d47228e1f04ee1c040b4818a87cf0aac08785c50b7e14f42a083e702c605c472143e78e0e02dc01183e7087e4c74331823d082239147bb8e42882301642088f4b1cd110461ca8485009a21947b68de70a16)) (q (ReplayFast.packedGroup 6 0x1b062f085df1c15161e2d285868d771b6436a8bb48bb31b0435d85d89c3f42048e04e1d8d9a17846ea4d759b46133c6ba4e1980de01d405280b31e49385e03880291ba9385613f82ed2505224e449857d059e0b943028706901748c42c2880a9c27125c21c48938afa3d7c16782e309fe511417284e109c6137c0f381ef231600cc8c08893014e043c263815d232e024223bc41708ed38460bc81569c1f0ce41c58281018a0afa706c07100e60cf2705c2db006638260938dd49c0f02b42d74e0596f248c45b642db85b60b740194e018dea37fe36c86d717590c3e19e8073061d2f6605f80ad057d223e4478478861f0d848d1828d06790b5636b86d917b106ee16a836d0dd606ec1874dfd905a193a6fcc3390abb15743684df786c21c426f9c585101645026f8c4a9094a34626f3c4a9094a34ca6aec4171ab911de252913486b706941c5431786b60c5c23b4de58c62378e24d83fc9bbf044c2a94ddb844a376616a836d0671375e37382008bcf179c36841bb83760ce26eac33f06760a2c11e4dd38cd24b9a6c5cb25164645045904b55894a16d2554c0bd026125fe37686d086d70b541b5833892db1bbc100496b8ade137c02584fe8efb1df411e496989aa2d524b3d3ef24f9255e4ab927c92cb13344adc3bd2726255ea19881e92ab13346c64953877e0ef4677477d8bc21df249fc48b127d254602583da92930efc9c7494783ba1bda49fc4b908712486112934492371744486c6d50ded23ee42891c08c1b183430483d126e115862b086d091cb18dc3814095808e025228ac5730a29236e1d3917291b31c0c31b8d249163033415d48ab8b9e1b42454c3d70c15229e023808e914b176c3198608913713b40968564912f0efc02148958742124c21b4893874e03948c0843c91231ba4368488f887a122c23d488da6e616da445d1a90aa5221e25585b8910b005c49e487d802e23ea43dc8750df521e6255869890ef066406048758afe214442c87e510264d9a439c49f0d3121c62eb86d5210521be3f5881e90db1b549a688bc90d705f406e813090d3032c263486582620cea42ad2170879212e41688370d31211e06682c28fdf00cc16e87ad89d21b423d3c4cf268646ac27a47879b6e2fac4428adc899316e426486fa8eff0fac30a477d838e182a3bbc3bd231d07b61e881ed0c151d560ba80c08e8b0f7c2f9473d802e221a38ec6d7268d1c560e6828904851c4e37087108dff063467146af84f248921acc04b06b11ab60c293128c3f014ca0243558dae0d52133c49f04cd0ece02983b28c2705b4a2741df8072077a308c285280117fe06692468bf300f4999422d84fa08b22e4c0351095151e2b985468583012c16041e188fe078207bc28301ed080e0c082028a0b00f428244dd8afe13722c3c57326e90bbe0c082ee809b187c026456783024c6a2aec6572339155e14491568aab10e421b84df073613fa2a3c12b0acd1456095850f8aca1b3c19f450d851a0302283c4a90b6913ce392914c89af06a44bd44a3838a083223bc2d5060d11a635b865088cb0a0c109445b8e8a0004006932888b3071410844558bba19843044411a3c201821f6c2cf0675024e063809287d3091c91443e7892e0a3432c869487cb4cdc38a43e3a7520d0c1a389ea87630d0c1a389ec872f0efc9f64355899a1452133c40b04cd0c6e19f825923150c361df83bd15510c1679d8ea9023700d408d42f791761a6a177c0e50ab90b0612c86030553071c0f8425f89be1592100c6d1073e07fe2f3803283c70e648b041e18726110420e41bd8c46517a0ddc1cd2331065e301804b03e2097c7b4870708c612fa08dd3d500bd03de312821281af0c8438140b9857619ac16140a38af222da02ec03700bd013636286cb238a0a0c10740438daa1744a1c86f4802f015c02e804301ae03dc0268017021e381a00bc0570172029c01280170816028c26081ff0efa3fca051c4090816046c02b80a300ae043c2318fb88237015c05c80a70236131c08792bb1f7d046e20580570147043c7de404d81ee015c02e804301ae028c02c811b006e102420581e1087e065c0268f971f963fcc76f87011f0214143f78fd2809b10fc02b8059009a1c142b8889b037a118c2298fc71fce3b6c7d98fe10376019c24288731f9d06f62bd843f00b2015c0ff8fcb1fe63b7c7db8459114e019c28280d51fe206f47e1419783c2078c0cb846903fd078e20480570172029c0f184c70efe4aec7f341e392fe07fa0f0c40b006e015c05c80a700b2009400b84c103fe3f2c7f983d707b21c0427e85ef0c063e047e18fd3043206dc927872b0e6e1dec0f181e1254e3b7a08dc18901ee017406b80a30172029c02b8025002e0aa46e98145023613040ff8e1907ae21f427e815c8237028c02e80570552374c0a2803d00ce0164705818901ee010c06b80b9016e029c0268023087e141439a87630f620aac43e8e192906131c10084630ae2114c709889b1c2e0e447028485083e387406a816123ea046c32381bb1cd60c94121420180ae0802155c57f02b90aa602e805701ee010c06b82a903fe38640cb94970a1a1c047c08e0d12fe525c02b80591c16009400b83d90c06382410b88aa8553015c05c80a7098e13042348201a57638720f1c14506a903de02e80d7014603dc0f18409006e17142df85cb0b62) (q (ReplayFast.packedGroup 6 0x509465b4ddba84a330a6ecd3f31951368e7278b6296ff04ac1f682cf16fe1c349bc48e58dc62392480c90127d90d6e34291a106b603021cbc86f072d35d63f5818a99834d642244bb58e8e20142c642f7854a0bdca124b81805a38225abc71316ae16ba155c08905551d16089815684a7174442142498ba61a6c12482530e8a19362e9864c96ff504c6ea4b77a84a2da25b7c8bb0d412d962eb8cd296bb175c5acc6dd03fa185a5abc49d0e252d2e24a85ae968f32fc1a48b70953b125c46d843c94e34d0c535d1790c9524861b7828d26ad23ae0899230905315f409588ea8f4f105c1df818b0f4e1fa4089882912420cfa532c39f07b1250659181dd153523166ea833f005a2312481c5d30be648c4480c7f5102d231601884ef03a923061df818b112721bc2fb486d877e255a429c29128a120fe095877c81f303e43fdc12b059e1df68c582e481f349a407c45d98dae4d22234c0bd098103e616782e503ce094407c886d11260b3c17281e704a203e454e883f059e0b940f3825101f229c416788930efa044c2ec87fb16962e0471087f910a611a44fc82251bb22bea3fdca651c421fe4429834919a211a44fc82251bb22ec22ecc893059e1df408987fb12821762128c36126ae0a3411e40f99126094407c8b508d830d245af40f984a203e45ba8349198503e612891b90d822d3c5c786fb01f22cfa360c2510d820d2464c46c184a246e41a48ce10df6321c07cc851077203e2128c83f112609445ab91b90d82224c5a2841716c6230431986fb16ba21442eb882d0c9523061678e171c82224c46288c08d83224c5bb91b911260d2465684170d8218cc37d8ca718f621442eb84a51c591b061678e171c82240c360877d0226199c63d9383094a22444058c9e8bb31b845ac425184a246e42ec890106922d22480c2cf1c82385c1a488c916f21b0437d8b3710a20ee43f284f5231e132c4488b648bb320fc12891b9059e390470b8cc712121b0448086330df6330470588510bae1b542ec87e51086463c5354901859e224c70b89091c8223063608667270622442a14251859e20fc449877d05ca049c0898e411c2e09445b7890106922d4c46086c122ba1bec42887f72462392c5a34901859e20fc449877d05ca049c0898e411c2e327448086c122ba1bec42887f72462392c6474b6f8dc22d64480834911812d6631c82cf0efa049c70b8e3e84a30b3c41f88930efa044c128883f059e224c3be81130ff638843fc88530faa2d0c4fc84691bb638aa3fdce210ff620a420b86670c721e9c1d686070b9e192a128ce210ff2214c3ea825106921bec645477d8cce1df2128c417059e390470b86671ebe384c31c8bb5022605443d38e21075a1fec30388290b9e1b0432880a7016e092412882bb1e3920fe1679353107d21b65be8349199920fe4368893107e2a765ac8349194520fe436883f14e32dbc1a48cbc94cb0d24649483f907e21b453282cf14e22c9453682a51c8e2ce2538ce3506922a741678e47190129965bf8349199d21b6167935310d911a6267846890db20fc4368a7114c92d465af8349195129c65a88b2b169e12a45508a7096a30d2464c8e45154529965c6834919bd21b641f8b5110da29945a48349192129ae2658891195d29962548a6516462a845354a658692391454d486d96a220fc449886d14ca2d145bbc3491919299644984a914ca2c7c5338aa1854a37ea532c3491c8a2a5a436cb51107e21b45508b1d14ca0a949f386fa95430b3c172918b02263884a1187f890db20fc5a8886d06922a541508aa112ee2ea2550c6d911434d1c41c869a90db105c41f8b51095237cc4368349059e385c172918b1c8a049c5508a99114245742ed8e4a96a32d44662834916ed2d464498b611aea2d441a48c9a9aeb20fc6d182cf12ee0b946ba8b009b4720fc167834912ee0b945dc8d75a3161b640898d53a68e1fe4710483f912620fc72c830f06c2390c08993571b7a368c6a98d75044a513272cc83f1ac346e46b04e57893a16ba6b0cb810692334241fc2cf236620fc8dc8a7396f20d24663483f94e6395c1878e4315d2044c6e78b8f1ac20a84254880b1b361ba46fb85830d3b1a7441f85b49caf46e45c78e5186923382539c2cf2366224c5398e5123722d8a728ca73112646e4727c34919592e4615182a1152d29ce5c882cf1ca246e45978b5309520b94539918b054a393a728cb9123723944729c3491939394616784a906920b94553918b0542393e0898e2127321fea726c2a516352e468dc8b909c97139c4484b9199c60d245c84e478df637ec42888570fca1e240c5840d05ca07641114e4589520a846fd4b5799420d245ab4e43859e0c7c1714e4183de0b9271fc66727060b9436885df22b920fe409883e9c7b12a42528c889c7712a42528d009c73043c0ab4e3585460a8454e430f86c20c3a719c495086d1df619f833b05161df2718c3b9231d37962728de49c5f089432641bba55603b2083c107037511a620b914f0ff21fec9a3882908d1229633388a49c5b1f4c416844b04a219423eac4cf0fa938ae2678af115fe1f561dc84a5082e13d422487d50fd138a636c86f90315389e267854e9aeb354c6ba8da3229e36f2712c15702b6030c0484e21899e453a3bec77d047a387600e803107ad382e63f83b919212ed670e918b0c11) (ReplayFast.packedGroup 6 0xa1c16147a7895637c4674428185020afa360c5d311e91a9600b88be86bb08941ae4651825615a208dc255023512ee480914e86bb1054328430f87321002158c5d30c95041e1b083388047041c0114251882e3512083c53d01f1008e36082b1004603e436081070af21c1c33980f903520d84167815917020d744c3830f168e37e4369838b06720a0448482bf014e15e40d8823d006245f412883ad09761bec9c7885089772d7c56181dd27e10ac607c81a90af21a943834023859e1b0425d80f902b206a42bc890906c20ce41c582b10d6208f426b8023235912ee41f86c101f215e438381070ce62e0407c8159035215e44c3830f06c22d1c19c838b1bf20a0415f8e0f0da608f405684bb12ce00c421e8e2c8d830b3c4678107107e25dc96e89130d821e9c4688349169e2d4457f48d186922dd23d3d2dd11a21e9c1a48e0915e5234696e834916922be41df88d08d8325dc36092dd0692174c5a28af513f2214440c88f51665244e96e8977107e244c4b48cc319322edc5a8c3bf1c5125a696e8977107e25a43d38b1d25ba25dc3d38ba90db21fec54a49698d2e2eba489d2dd195232345d586d926da174c40c88f518f5234636c8966919f041c07c8579107e25a45b18b51122625dc4848e1701f20d245ba88cf11a22bfa489cb6312ee24245a88e1701f2330c5db891311a3133c36c93470ff20b948c58113284e23425b1c97716a22d8c7048af9099e256c5784b63849203e44ac8e0496a7133c2668cae96a32d445a989771c552d4e12483491955041e16781068efb0efc3be46a586c21a941c54a738b324de24c3c36125fd041e08389838a6e03e24b4c6730e0d165e2bc870686bf0c7c1c4435d82560cec1ae835f1c2e03e40958dd5233e008c06084270b2e151a490d1d7274d24261b88123067523461bd8223118b068c4bd477d877a33ca2d0c3bf0b41041e07c8579020e1df40d4836107161c1c35286728efb041c3be91b9118a2d8c5a98b8e918b46e4728877d020e46e472787a71ca51df641f8a730a8203e22d0c3bd19d109362678968820f041c8d992dd049a1b8446485a11306234412489868b431df409181130dc203e470b88c516c62e3c2e9895714e20eb420a85a09193133c26a8d68918b1b8496e83491192338a126c0f9107e2e0470b88c5168e0932464c24919c109364908017117e0d2443e4107887e20fc07c8b811c2e09344628107168e0d846fc4107907e10fc126810711920d24484424d8dc236bc126824916f1041e07c8e17170220fc0838b471243048c41f8e1701f2248417281cb03e2007c0258251092e10f25a3c1230d8e13bc012839f074e1686128837b86de0a3419c42518af2088c239814d010625ec2d080c0844712ec25a80c0820f23143708a7281f30b3c08380f904462dec172825106f5088e1679353059e2dfc1118e47020e03e4172918b022614cc5a34b6780ee05725a3cb470bb232cc1a48b6696ff088c26f8b7e9c8f041c72c4dd9a3420e322a8c64b22f215422f2c6ed0da207fe2f281fe96e31b643fd4a9f8ba60b940ec87ae85ab0f1c27f410785aa14cc083497f80960f644a3c03103e1216e3a292308ff7174c4a347af9bb217ca128c25106c2071c19c441b89ce17944bf4223820e088c167935301f22dec1bdc3491991088e9aa8e5d020e03e45ad822301f225dc1678b8515fa27e442887f70ff62dc426782e52316044c8a78e27169a4b745c38a9f164e2bf44fc885b0f5e0d3c53782a5154216cc1bd42239cba03e40838b5b01f2088c1a48cd484470d2407c8977059e2ecc36c87fb197e133c9a387f926b6462c0898e210aa6325420d92dd0446335a54fd35126ad088e1678bb30db2133c9ad81d90dea214442b87e50f1213d454f82a11c8e51ac1114b5b96b60d246524e5d820e396616791b301f246e45c4cb890692336271fc6d927e138d691384ac92831914318410785aa25040834e2d875a11ca4a0c6e9059e25041b08df70a2e37e26a6c7f51c4d25066a6894126ae4d449ad494192820db46f58aff13f221444738b3e9bd74d6c0ec8b769bb320746f54da3a5ba2f425d7cbaf198a1b6496e86f519222524428494186da161c4a0834906da2edc36c86f510a2239c643494186922504267895b26b607649f986d9174d25061a48baf0db225049f94b538f4e2d4a6a6d1b90b0e35345bc84cf171e256c5a14d4da37239441a48587198e133c4ad8c8a849b36c496e8d4c8493092441b8819105a5094126864c820f0b3c9a98da305aa041c6ec4b7796ee1bea6ecc2cf1bb22d7c715caf51c13174c36c8e2a89a309d42684dd99bb20d245d54dd986921b646ec834903ba2a5a6d1c2d52372161c6b78d850dd2368c167830f06c237dc08993570b0637e411284cb0c9a45e42a742d585aa358616791b296fb086c91c4b77a2aa509216acb77059e3584704897705aa0b940ec86f510a20d2440c942516f938ae90f86f69c13333465886d71c0b1bd44288e01903237ee90f94249ac32ddc6b04ddb821e05725bbc7fb059e46e44bb82e503b2462c0898e011bb637ec16782e52316044c0ec89f910a220641a48e050bb22dda702d42516e938067008e0906923812704c7f9102a0d24a128b8e9c03331c65d890319c137ee6fd85d906922bda6fdc34915f1376e700885110320b940ec8ddb0bb2)))) (q (q (ReplayFast.packedGroup 6 0x3dae1b083869ed34e3c9b6443b8c8e105c21d9126803b007495a48d191a244b27b3c64522593d9628e917e9d171274745496d8dd216b4388433b83020cea16bc2d712d93d762728e329d4307f47504e559eba3e4c72a4f5d9eba086c10c90769ebb41ac10e9098832716cc0c94f57809e09d43a347999e2608743cc436386c60d941c28f518356069a7a7c6d70b0a464a7a6c56d0af204c27a5c047272d3d1e9f793929e731354a1445618ac20cfa771cf471e723b8a7a4c6a907cd3d1e0a28ee29dc3051409c8ee09e8b1a5424e87109e870a3412143518dba07f41a84f41891a100a778ce870e213b96772813f02723bc2772cee5028a3fea79fcf3f1da13cf679e8ec49e7f3d8c09d8f569e7b3d4409d8f5c9dc73bbc09c8ee29e7304fc7fc4f1184363c42789c0391e253cde01c80608f371dd43cd4f3584361c92799c03500f53cc606c80fc9e57036408e4f2583aa08ea790c4950abe515a78fc5450b1d3c7624a94569e3707548cd47998f320a9a78cc27923cd3c5630180ee9e27087402f4f0f806a01825e0c6d90dae2f02786c0a9017a130a784c01b1e113c2e0c0812e9e1300bc1ec479580d609d412387949e0f176c31a860885130734144820c90c7124c1d084048027003400988629e0719ac13542f185ea0bc402892be9e0310bc99e4eff8ada16642b24efd8522084a77dc2950d413be62c285b69def11fc25742f185e20bd40b780fc9deb125421a4363833a0d8c1c24ef38866158a776c31123793ba618893069097212c3254ee78096394257ac5a515e93b7e2a490009dbb05d403880cb23f93b6e0ba812e9d7718ac8b24eb7a362466a75ac03701aa04e408e8e7300c13ace242839507dd3abe06a816102393ab6063848b08ae023c00f843484bf15bc12f47c38fca1f0a755c6c90d8e04ac9a5937889b3034c26c85129253005c4944ea78cb210da752c11524613a8e45b80f89d430b241784511899a144274fc18f2422018274ec40922593a6e163871e9d33142c34f435185920d441784e97903220b49d3864d03b20894135492f802e24ba74ac31128cd2e063178b809d1b1204a294e5d8ae63972489c08b122519462b9865083db19c40f645958ada165245fc573117d040602881009cff01448fb4bff82ca4cba53dc47f25d51ef612c92de88eb01443de447388ea1c1423948e382c6393a470c40d0f0b00ec03047258f0a1cbc02f800504111a7ea29840b0eba2114008800326510ab615982ad018113ce27984f68b8f15b473f44b98d3e1bd2111c223097115d65508a7a84470c742ba85c711c6238425c872504462f1a392d2ff06d20d9c2488e950181088e25c854117fe15d45ef86d70a7a2f5c1118e8d096a2f4437a85c58e4a38c2111c6d70b8e238c47085c506d20d9c37a822310a22f443f28e309d1b171c47188e11d1a3a1c74ac0cd07193a3699183848b8b1b9c38883850d26168c93c44b98a822ffc5db8575093e171429e853717ae2f1c5ef86d70dea214442b87e50e4638c45e884b917fa45148b88afe8aeb3a342ba92ff17be1b5c29e8bd7178e13349b685c70fca1fdc74a85cd0b0616645f3818b0a9a0eb41dc83bd082a2f449598bf09d2b15dc27a83b917a115d62e3870f0b9a15d42bb8bc70a8214dc5eb8bd117fe2f7c1dc887e8b8f171c746c54117fd1a6e06592128b8f171c74a89ca8b8f3a345fe85c70b821c4414981af176e238c470819b0d222fdc8e088570e461a6c1528a7a9d2b06bc1a58bb6867b0a341bd833d01c604c2748c1d90bed3a362e085c711c62384388868305264d822e3c6e117fe06bc5db86e717ee1b4c2e386f510a220641a48aff0e0e19bc3388bf127c62f4447a8bc6834f1a0c0d34e8b850e4ff2743c36906ce0302740c367050e485273fc5990b9939f6138826f055a090a736c2db0066049c2748e6c9cf7177c1e586069cf3055473ad3bb022139ce3b2872a9ce306a49964e4785b6391a5d7c3d3175d391e2be91471c8e00ca454c175238d17862f088a89cdf139c1d54e6d820a039a735c26f04e20abc1214e6983de38b2733c603075516562ca93a09ccb0f2c27084fe8f5b1bb43d648a98cce22a2731d0c11e2641b2728c0751ca10cee0c3833a9cc3049c0ad4e5f814e02dc15d4e5d8252056a6f2c6c71bc922fe09488be88d302a42344e5981764792020c041258d09060e382409ca705fc8e342519b1a09446cd4e51873600ca454c01d006222a2727c0d301f938ce1d384349adf12941dc844e92ab12e49cb471b8a161c6a480cf711c6d15a62b984ed025224047198568920315cc4808565086e04a48c048c9919225546b74e49824a1592723c12701ce042c0ab4c4d989a1ad2716cd4505c538ae6a286d09c2f00dc0304e0f8732351210bc2171c9241bc8324e05a2663aec89c46f18de21eb26d7c6090d9a0b926a2c2d105a600ca5d7c3cb16f10b5e16b8bae95eb13944804217842e2bd2626c49109812ebe16c803297030a441074b7f80a642325bdc4a50b712de646a82e505a200ca10bc21d042e396a5bac1250332055a5b1ce9321ba2d4610d90a6969305740ad8199238d2d1e0458f2a968b0c841734af5a12641bc73b445b80aa116a4c3c4cd189925a62be8dda90ef067c43b49138afe4c72480c5730ac5234638090fe919f066c0608081265922fe2768564907f) (ReplayFast.packedGroup 6 0x3b4c2418ed70bfe3d9476840fd9ba203f4762815f00d200040048ebf02fa05fc75e8ecd08224c520afced9040a3b041a08ed50bfe3b4407e8ec5017a188c8b28ecf02be09fc13d82771d9a3b1c76481871e923b5c4708fa90b664b320afc5ff1da2188c0fd80fd1d8a057c938821b1d923b2c35489b4840b03f4762815f02ee05d40bc87251d7907ee6e8860f0bfe3b441a08ed501fa3b14029815f017a07ec1ff939b071e0e647698ecf00da4fa401d920724b61edc34b83c51d963b642f780ee83f703f4762827f040a07ec7668fdf1fa117fe07e8ec50bfe3af40c18ecd04fe057c0be8ebf00d20d0476a81771d82061476b80531ba2102c7fd86970902481c902885d07ca0fc410c83911d863b2c76c8f151d9d21761a08ed50bfe3af40bb8ec102fa3afc034815f01fa3b1402981831d9a09fc0c28ed71ba2102c7fd86970c1e3b6438986428ebf101c96d45ff86823b5424080fd1d8a057c2ff850b1dae061c0c087259d9a3afc9e6827f05da40c22ffc3411daa17fc76084810d3e37422ffc3411daa120407e8ec502ea05ec0bc8ebf1dae3b34285885c8a3f12243928ed08683374407e8ec500a6057c76c83411d9a05e40c1817f030e3b0475e8ebf279a3b5c034851f1da21c942ff875d108a3b2c280932703c63b247678277043600ec8e645ff9db20d0476681871dae05fc28f8ed10e4a3afc03480fd1d8a014c0af872f249e3b0c2ff87468e4b121c3af8ed28bff03f476280bb04f609dc819451f86823b340bf8ebf00d2061c76b81831d7a4f3476c80fd1d8a057c05d84890a16070c5bf871b0eba3b2413d872f1d8e493c2ff8ec286833b6407e8ec502be02f405480bb04fe0d0475e817d030a05dc75f8ed71d8201a428f8ec90d661c947ec876f032a16c42634fd981fa3b14029815f280e1f2476984891da21d7e1d081bc8e4b0dd4928451f86823af40bb8ec11db203f4762815f017a02a410d83770a3e06542d894408a3f0d0475e817d1d7e01a40c28ed701fa3b1413f805302be1dbc3ba87c90e4a12243078fd91da10d0607e8ec505da09fc76c80bd015202ec3af83411d823d6480a8ec90a3e3b0a3afc0fd1d8a0bb413f8ed902be02ec3af87a92076086c764925106ea0d5a81dc0fd1d8a057c74150339d8e3b242ffc2590bfd408e35584c69fbf478403241d583aa090a7ecc48727363b4a1a0c17702ea0d027e8c18302fe0d067e88ebc81fb03f47ec8fde81fb3af407e903f1d8205e476681751d7e40ec05e80bb016a02bc0e781cd1d8e0d041978877033a262c1a58a7c81fb374481d903f038a07347618ec70072017c39487310eae1e7407e90331d9903f60af817f20464f3407e503b817637447fe940f207540fe05d903d9ffa083a819c3e9206540ee761821d20673b648198ec89fbf02ec7ef820ca06f0afc81ad153098d40ce05e80a901761aa431292f30d2a507496c503180d239fa816cf131d8540ae144806b1d8d409e3158ed8a04b3af4811cffd0a0200c420088611da1149e13a8ec91ffa149a810c1830211407613c8ec9019a1244937501b85123b1a80cc0c924f5403623f8393083d3cde1818ecc90c3142c80145279ba2032476080cd1daa02ac4308ec51e6e149c1074f379ba2033476a80c91d82218476280ab1e6e3b44806820e9e6f03247608dd102c6013c0668ed508161a7c2858f371dae1cb413e90138e1e3b32806cdd1019a3b540648ec110c23b140e781d1006202b429584048a4f11fc24084831da63b4476b852710c52186035816304f608644308e8309063b34801c70f1dad3ffe13a82470f3249649174fe18a02142c7f04fe982ce3b047f48dd09ffb189476c4ffb890645aa7fcc00f04113fd61928137025d3fc60b282790f9109f6035827d240d3fbe13b827b1d9249cc7634fed890211fc7688ed31f8e218a7f5c39f27813fa67ee8ec9043a00e403187290f72127424b8ed71da63acc285810b1d793f961238ec69fc74f846e88fdd043a00e40314fe182123af27efc1c5039e0b927eec40b1ba13f6617e8eca9faf128c7614fd385f63b2a7e8d1ef1d7d3f3e03590869f9b0ba47e5cec727623afa7e4c21b1ba13f1e3118ed89f87188475e4fc1a83a3b1a7dfc21d1d8518860868eca8c37188430d4ee381020572465cee3119514ae29185190da1149e293852b238939262b98e489f533efc7d484451da93efe22384411da52e0624d8b810c5e00c420243dd80960f7277bc4411ded3ef622b88949f771eec23a8f7f80220fba791d07f214e08647494f11867e05fc19c4de99e463c446f44e039f16380c10d8f7e9f73038c0974fb786960d0c4e84fb5863e31e27d9c3490696268a7d8c31f18f53eb620584071d513eae037807127a13e9e25485b89e7f01bc039928494d7105c535854c910701bc03988829dd704fc775497392e63cfa7d2c31526ed3e8e09d81909f4301cc03892a88c1b19b43064f9d8cda181a2f3c6e70bcd3c2e01784eb267a3c2c2b14f9980e601d49454f97877e49f27cad23510613e4e20a82b09f1f50c444f4f89835e150a7c3c0d302e203f27c2c55f22ed3e0e22788df0bed3e06193854e9efb49747594f7988ae031c24584c29eef475c2f84f7388ce4ce27b8c16f1c9d3dbe06386b48aa3105c2a84f6d846e08e40f84567866e159c6fc42e1851e472c10681cf05c1)) (q (ReplayFast.packedGroup 6 0x15423e802101fa125c24e8ed31dae01b41ca8fdd040a1d243e4920723aa1ca490283ef1fc20ba432b8dd083e70a5424b8ed3093a3b5c7ee839500da06d402a847d004203f40f981c5039a3b0c7638275048e3fa43a4920709a21e4c90293bf07de0fc43248fe10a12140c28587b31d7a0cb479b42fb88ca033476a81d19d960ba417e82fb05fe0be475e85ff1d99004e0098dd103a23b2476c86a71d96108c1ab8ec5043609dc21e860f0c463b44380864508220f942048ecf0c063b0c0db820923da1ca478944118a3e3b5c0148410887b3b6435389b51d950d5e055862504260bf41ab8ebc8027124476c80fd098a074476482771db210f476584231d821a9c248802101fa1c0426386430b7e183c3118ed71da2147c0b380130a02142c98b8ebc887b124407e843d1f923b12262cec5087b0a44312944a8847032c3538491250d090e1cc81bc83a33b64090c6a7092203341439037098503461418b80813718ac0e8820e8133059ca0340299d82374401480991d921aac809805b1da2121476980a100b23b1405b80a708fa0bb480a8ec3057e099438385bd08a61312014c02901fa026c1439278805300840148019005601d47698ed9090a3b4431194608133016404c8ec481373b046e88ec9004e11f407e80c101323b1438783571d9a0ddc6e880270142128c76c8ec30c4a1e648a18fe481333d64809402785220a4c7628f591d990086017876b1da2008475f80e301ca009c23e8489090a3b5c769855f084610f2013c6211d7a009c76b824301323b3401390028133188475e809b1d8a026406882ed0b22048473f45918b2201ac1468ec68b2318843d48ebc81370a4404d424382de404a118c4951f090856148820c8243008475f802f005a01ac0368ec702423b4a013c0211d7e00bc016802700d601b47638ed3051a048624b8659048604b421e40278c423af404c81710ed63b4428580d10f75004e3df801307e9008609082151d8a188475e816900d21dac768809901a2008401380fd050e08c406080cd1daa120438d8e7f0eda3b5a118c6211d7a05a4034876b1da2014404c847d092e1274248874b1da63b5c76a87c1046104863108ebd02d201a43b58ed100a2026432a874b0f82048424b849d09223b4c76b8ed504630e542858fdd07dd048676486211d7a05a404c806900a219543a587ab0e861e3c10a8ec50c263b2c1768ecd05d204843878ed70fa23b1c10a8ec5037e1dac76886211d7a142c0b48099005e03f42c985910a8a1524769843d086a191c3298231064a0dcc1bf8ec10e0e16cc2298ed48fa31dac76886211d7a184c10a8ec505da3b343878ed70a1605a404c806900a219543a587ab005e164c2a285491da6196421e46558c423af410a8ec50c260bb4766876b1da2122480146139d92048410a8ec50ed63b443108ebd0042009c07e861308fa120406093e11ba220f476046139d92184c76686211d7a05a4034876b1da202640688861241d184e09082151d8a1f443b58ed10c423af4010802701fa11f424080c127c237447ac8ec08243085476286211d7a05a43b58ed10132034401780bf05260a347668ec705da0cbc30987d1024212142a28ed30d1e10f210acffd042a00b432a87d08d37123c2df85ae842b1dac76886211d7a0084013802d01fa11f424484811dae3b54148869b24f2085406083571ba12e067e9820c8fa3188475e806902d21ea606880991cfd1dae7e3876a8edb0bb4809476b805e0ffc3108ebd0132034423e849909263b5c769817100da1eec017850108010d0606683408e13147476b46f19d763b6232bc063000a081a32ac2e90421184e3b587a90f261d9c3c181bf05da08b4103829f2525159621e84370ae21592211c65508431c243684099813209cc04dc02d2079026613980d1005e006c0108027005a03f4762827f04ee09ec7668ec91d8e02646e8809b064a0b6c19a8ebf084208f418d91f91d861c3c34a8ed7084613b421e8ed3249e39cc30944238c363b62210cec504fe3b348018ec504f63b1c32c8ed30c8e09fc766809b066a3afc19282771d92009c04c80210c223b045c08ed50142027406885b30a92184c3b687d10f56108c210858d072a4fa416cc50101c34cec768409b9d8a09dc76480fd004e09cc04c8dd104fe3b3401086111d8203045c08ed504f63b1c050802f005a090c8cd865705660dcc16c86f10e1e14ac3438ed701c2100475e8e991da1026676284971da6126c7688395093a3b5c13d8ec704ee3b2413f8ecd0136026413980d1005a1a3411e824304b20c9419a8ec31d7e06dc30987670e3200e46e84b8181fa12447f7452b8e16195c36841d19702073c0e8852a970300c420047a582ce3fea1abcec102c60ba40528ec9052203f40678ecb05f63b3480e837706ae3b643d286250e5a503c816485d82de1cb4028827d1d8e1ca400487c904fe3b14392cffd283917fe0b7805108ea0134394872d0f721d5c07f80fb0a0200445c08ed1090220d413e860f1f8101364708ecf073e01842058ed11db20134315852b080111d60b78007000600e407d8ec30ec250643e0860f106a18bc7684411821a3af21a0c287242508160b881671d7a042c76041fb88ea0fba07ecdd101fa0d0476a85ff1da202f42068ecf25da3b620afc47f1da60e840de8ed881fb0d0476a80fd08fe) (q (ReplayFast.packedGroup 6 0xdf435482590579001600180a1004e02946e880fd000a3b3413c901d1d923b540e8804c800b000c050800e8007009c00280291da2001c001815f27c1001e0708ec91ba2086c0038ec4800700140708027019e002c7698ec100523b443108ebd1ba2002476280030e521d5c8f6917f273614043078ff91089002e3108ebd090e002a001cec100123b143108ebd1ba2038401380cf1d9200140148ed100be08140018ecf22ce078c30785011e6a1d744224009812e009c0558fd71ba203847648097004e02ac07e8f130e521cc43c6879d01fe3b1c1f480091d9903fe04b800500523b448139142800f03847648dd1000e3efa070c00500523b4401380cd02be3b5204bc00505d2025c76280e109063b5c0148ed10a3a3fb2070c6211d7a009c6e88ed527c20334760883d1d91025e17480291da2027c3108ebd004e37440038ec3012e3b540668ec91e261ca43ab80ff0a0249dc76c409780523b442418ed70c5e4ee2014c6211d7a009c24084891daa4f84005c0291dad001e0e28027015640f2002c00b000a3b14003800f9fa6188475e802701563744106821323963b0c10e8ec91db20334064862b1daa3b0476890250d3d001e0708006801306e47ff40078016001476280070c423af46e8804f239a000c01c8e7f1d860ba41034007804203f4035806d00d23b1c7698ebf039a0cd49d78715238e19942ac8706800b001c00586211d7a0024764800f06ea00143978731039e1dd43ce8ec1054e058c1a6818e800b001c6e8805f012e000400241cf86fe3b2a007c0070016188475e800f0a060012070c6211d7a05c476b870f0015025e01386211d7a058c76093e102e23b5c6e888e100ca3b3c7ee92c91da100160048ec9000e188475e8027015a374402787c9240e47345bf87290f060014280806504120fac30784031da1003e3108ebd1ba201ac03480971d8e3afc20c91e28013001c00586211d7a009c6e880c91d82058c8f18ecb05d20df4004806b00d23f2a004c6211d7a009c0648ec102c6033476a80ad1ba2013c3e491cd0e52000c01d80650f763b3c20582d8800f002c3108ebd004e02b46e8804f043608647648ed91d863b2c06680c906fa3b54760816300121f249038729240a23840078ecf000e000c73f87bb03fa140441a80e08013188475e802701923b040b1806b00d23f34004400f804e02b46e888e100c23b3c205860300963b4491b85332675002e3108ebd004e02b46e8804f1d9a05bc0058ec9019a3b540e78ec505da405476c800f1d85073e0058ec903e63b34026cdd123923b0c01c802705f6188475e80cd1daa05bc027921d05123b640e78ec70c5209f4396804c801707cc6e8800b043a086c1238ec3038a3b12005cdd10c423af4766816f00163a0c762400b83e6374400580391d86081e0e2802701560832005c6211d7a3b340b78dd1009e002c8e642059ba200ec118400b83e63b343108ebd004e02ac035800100163b1c1028ec3038e091c118872923da081c2518ec4840f0bb41034247804e02ac6e8821b041a3b12118c05f1ba108160f986211d7a3b346e8821d040a3b14176889c840b40ac0f9cecd03e60814762420b8b8208c2102c20500d61c94763420585d2188475e816f004e02ac6e8804f0f92481c394876f240a1d6c123820504163b24767820f043a3b64761945d281e3b4430782fc848f188475e816f004e3744027802101fa3b549f080cd1d823b248f7837717fe3afc7fa818e8417188475e816f1ba2013c01387c90e5202b405380a50042127c1028ec9019e3b2c17c82ff04163b0c7f186f11da1082e0e28fea840b07446e841f385d2188475e8ecd02de009c0568dd1009e3a0c80a821b1d863b6476480cd1daa003e00487c9240e39fc39487830006003c470806104163b3c205860f22ca3b42004c027019a3b543108ebd1ba201ac0048ec701f60b043ae8ecf0e5e238204dc6030c7d009e0f98ed1004e026c24c82051dad026e0f98ed1004e026c75e816f1d9a05a475f807100b605c48bd8ed68137091c0f98ed100b60d5c04d8ec51ba2086c01080fd02120ba4148872923da473c76380730a190a4612380131daa07cc7688dd106ae026c762821b041e4cec7674247804e07cc76882471d7a05c4384424783e60cb2013c0271d8e01cc0f98ed100b603f428681f309363b42013c0131daa009c0f98ed106ae026c76282771ba2086c027806b1f9e481c307872d041e4a7c767420f8076103403140278c423af423e81f31da2016c1ab8dd101fa083c76b8483090e3b5476991ff2736009c34084c4841f07cc768851d1f8e4fe20f9c20f07c20d5c04d8ec504ee374410d80fd048e102c24082911d8e01cc14680c100ae3af4268886703e513460b785031d990a4604d8ec51ba20d5c10d83e1048e0a44766829309a2140c75e930300e23afc0b690028a0705c480144d181363b1403584811ba2102c1ab8277043607ce02781f28523026c762806b09023744205835704ee086c027829103e71f240f9429182de3f0a04dc291013513169438ec088cb043c765409b8136083e0098ed483e71ca4032409b9db2189404d8ed106ae03f410781f328950d5e7658ec91db20c741ab443da06a130a208c45109850fc63548ed887cb102c03143578d5220fa196c5251da10bf624084072535091e7688ec504ee) (ReplayFast.packedGroup 6 0x2d67dc87f3016a15c42158d4481e7042c7c88e8f006e0b9c8de813723623f6c06980f3034203b4804874d0ea61d5c3b1872f075e428c2c5920d21f24f5c86c43afa3960a2487c92e3218d03ce7c88037026e034c07687530e5e1d4439c874d009e0b8c36486cf05ce46f48d8814d1e5a019c787807b00fa09140798b4721b243fc9fb91c9075e431c82190a296973e4401b81372012035407687530e5e46f417182d305ce01840788b4721fe102488385250212042c73c80a9252d2d1e0e4804b03e2180c889474f9d1e3e447ed80d30e9d1f3ea31813481e7034c01e80ed0e9a1d443ab873900f6092c86385571e36428c98a90f881e33a3c00b82e305ce07a48de91b101ea35141c782d303ca017c27881eb1f2200dc0789107081243fc72883d5221a10fc009931f201203cc197c10b209103ce7c880d502721ab407691110e9a1ec419740f1806e005c6a2838f05a614941bf93bd0742042408590ff201244340c29049077203548888139065e03b43a987ce80bf3e44747803700be03cc078813701a603547ed931f2011017e1228e8f006e1d443a987390e5e017c8248b471e5a01ec09b813f1db640225a3ce8f04c643645a3805c80bf1d4c39787510e72091474780370bf2017c796826321b22d1e10d911308ea428a447c06b04ea481a232c0cd098d0c464b88365062211923e1c08b0ce2223a207d18f0f86103a47ac8f50ba2475a47ac5d111e92b563218454942b280c5bd8a14956b05e41ab479b98de010c63545ed809648f2153c2a70f360652097cfb90bda04ba37fcdbf0dfe297253dc8f70a424c7c9d041d58d921b3c0ea49b581be40823f9c0e3026511de36b84d50b0a1fca21dc4a508ee10ec2c283bb1b2503f62c284a501f926862c284a901f90b5e2998de28207040c16b499f82c23e8a324c0cb0c911c6e97b871a92d7058475a442b88563c2a4b1c06b1ead15a601685688f7f1b2c3df40238bde008a357c16b0d5d25862428960919b11048064629819a18a23afc4810ebd0c0e33891ae851f0c0c147489d84ba46ea16ac57b05a921be15a8f0290cf00d4031486182723aba0d8c577036121762b79364908b198497a413582fa04d241fc0c71ee5065e0e38196867b0dbc19e483d8cd639aa3e8c47d14f515a600d85688f7f13ac6f247b38ae62dd21d1c399074613fa3d4cdef1c9d143632e849b0a191e9e061933883eb030c0fa41b98abe06e23cec1691e611e6613180088f2f092c799479380920e6c22e83d88823122c2084783851a19649a742cb8596441a33dc5d10cf51dee90f85f68edb0efc7b444c986f213223b5c57b22e11d2614a849f0d411d162e8804d10de50ea398c5731d451c96335930e8e37456c07c47158dbe0fac2e8870983fa1862378c1a507191a7e36e8ea08d0348648a6467b8c5e463a289d231027a3be226cc4cd0dae1bd44468851109e1f943f693a5231e144c26c80450cf3058c8ee4657899e1d142a746559df60e32329c5d116b11926248800a8c5f21bc2f8462b83fa42d2314c4912045169e2d38e488c4b15cc0958e248c43172c8a4461396c62b822ffc53916690c5618a93068b7b19b497345938fee20340a385b683a30d940e8459188ca1c422acc36108ca37da293c1d905cd147e16488428a131694272937a8a0720e440d8b5889e7133427944d189021a7a262c1630321128e743896d034d11d63128efc88cb0e247458386883310644d08343133d10661a48345139d0fc61a6834b16490fa61a6834716310dfe02d8e0e861b0c341bf8ab8878f4c341fe437f956a0c341dc8aae861b0c3455a437d8dce1c421abd29d0e210a3e0c1828f06e50cbe24393dc865b011c0ad422d837e4bbc116430982f206cc0558372860f029405781b285ff19aca4742fda6d207ac07042fb83d61c145d782f9a7220b9216cc4ed09d64572160c7a71be2352a15dc031051a08ea148ce7721b2103486a4283805a006c0f842778cca08dc137424789521a62118cf4d0e0d08663349150842707bc9ad420d95aa174c56842098dea0a9491642078cf619e2102c3cf03ed07ce16683130611077e87d90c9065e402a0e8c2cd1dd20c441c3941b060d073e0f4935a839b0d2c1a189d8838b01d424a93fa837306045a5415f856a0e1a07fc66b0ce2130a07ec41719823ce2070c66f0c150346093833f04ba0552050c6c90d8e37b404bc2e5075a3a42026c4cd119900a64b5935a804f07a417240218066451c1e38dec802719c45a3400f890605cc3e4400b85264ffa004c0c5008e02448ac920a800f0a0c8e48eed057500160248e508007001417480071d8a188475e8003004e00248e48ec30a4e406a004c4650012009a002c465004e0014004c013019d00160038ec50006188475e802700163b340028ec70a4e3b0c0e280d0800b002c76680071d8a00143108ebd1ba21194013802101fa07340048ebf0f2e00e476191f104b23ada005c027019a3b540038ec5000a188475e8dd10006028404e847500be1ca442e896280130cd4a0193af238e15cc77140079d9600246e880071d86493c395877b000609fc76682771d920df415e824503bd0026001827707e23b22003c00304fe3b3413b8ec906fa09ec7638027015609640e382bd0cee08f2002c0031ba20014762827704fe09ec10c8ec91d9a3b1c76c8ec31d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50c44a0468180964c421f0c345068e268a146c34516750a2e32e828d1e49077e9fb81de83ab17dc40e834710ae27e44de407985160752012c53d23661b3c01284ff0ade14cc6f68079063a46c40a1853f05a633049c4868103de25bc6f288f507c227641a68b0c87c30f844eb834d16150f8636b86f510a21fdc36686cf08ee45041f08415075523d61f489e48d0346cc367802509fe15bc29981f700f214fc9c481d9058e0c748de91b1198a1a0424f8d4b18da2e946158c3b18aa317c1dd86df09aa03f447a8c750cea31c26a5cdd11a9631647a78c4e9a9737bc5cd8c2f0db2352a6f7c6d71e9e352c6184dd1983a3d3c60f4681863a46c48d986cf004a37b416984ff0ade04cc29981f700f214fc9c481d91ba237bc4e88c1d183e16142ec813d0d0137be27f856f0a6607dc6f691b1000e12944e98c2f1862161423b85d90d02101c09c8f8c9ba331b46158c3b13ca12941dd8f83201e04fc7cd426784ce3eb47584cc5897e001c02fc05f183212a4614405f894a12ac61c402580f20c748d88143236614fc9c482d30d9e33040258cc51bca009416a805f185630ec2528007097e4694324815e80bf0c748d89389237a33140f583ad03b2017c5ca8e3f1845017e03c831d23624e2466091bd23661b3c1698143009633146f282d503d60eb40ec84f11ba21b6437a885910264fc461a84a516f6017c0c491a5097d37465d093f10dae14cc5cd4cc5a712012c18e91b1028646cc1698cc11ba233146f2c033002e3792662d389009646cc367831d23620b541e58cc516220d344ee4de591da00ca6e8d3891982012c932467f8cfe002a662c31d237a15f42998e25034239d203cccc100f20eb49c481d9063a46c48d982d3125e46f40a1804b00660f2c630853f18ce17dc40e885713f22e7a03cc31d236246cc36782d3125e46f40a19389173e14fc6338c2100f200cc16a8c330db20764662896f18c2352e1dd93f0998b0c748d891b30d9e37b44ed834d161d01e610281ef03d2012c0238c3318c22c3c6f683bb13b601e47934cc185a246ca34cc0e51c4903b6076869897ff110c41843dfa4fa0f7c158475580e21d525c0c4931eba45fa5bfccc5199e161465c41fb9f7600340fd455b8ab6125471942158b6608525bec47f088612b4913807e85470a94151898896eb0b349254b4b89aa32825a3c6d727e51f3e18e85908ea71b44276c4ed0ea51e360d1857902ad1d4e27580328e9f00f40ba474d908e02fc23246af88da4ce22abc43305b5146e4308e7300b9116e2df84be876708dc942432f892e3a9a147c12d09da039a116c06922dd085623f8099252906ee0bf83331f71060e05480bd098d03c61c3838d0356002a076c4410c95014e36a8966801300f41258174800f3e4400491b1000e4c7c80480d500d2015c8de82e705c603d40e482d301da436490593f723923cb486390a3007a04fc0df805301e206ec1c78033009643fc1c89107030614940844183830605dc1c48e588377035403481ba81e300f402b824503d235141c787190e7201ea076c2e305ce001c8d891bd01ea002498f900900ae3e4407690f901e207a48e58d4521460e3c10a8f91006e3a3a10ac24501aa05d4796825d218e0ecc395920d1d1d05d606a817481e30b8c00380ed21f21b2436782e71f2200248d8931f201203541478f1b1e5a431c01e813f0496494a076c2e71f2200248d88007263e4024076828f1e5a04fc35790c7051a4fd2076c0092362001c7c880f1263e4024747884d065d001e00491b11f223f6c0698111000e01bc061845b21b246f417382e3008e0a3c45381c9048a097405a90c720123a3c076822d042a428a076c03704ea43e48e590a3037e4834394872b0f1a4764917834701d9116e003800924160b9a1d7ce8b0e21001e1738f911e5a00f40888fdb01a600248d88007048a0b8c1698edb201205d609f9252800f3e44796803d02223f6c069800923620ebc86c80c9000e428c1c090f9262a1d648ec80ed027e40240ba8430870305e41c0828506e60b34375830a875f3e44796803d1fb646c41d781c70aae4fd48cd90a3017643e4176845b201204fc06992af23dd116e0048431a6320b8a1d7cf2d1f22044400491b1218e0ebc09f90091db6038c17143af84963e4401e8fdb01a6494a147c009008e0a3c04640f38f9e0552004c2e305a60b9c0e480f3209246f409b91b11f223a3c01b800921f205941d7874d1fb62d2c07a81350ae60574023828f1a8a01bc0a881350d5a44449dd8525220e12242808e8f024a146c773843121fe0304204827308b51d360b280d301da47743a683770eae436498a91c921450ebe7c88e8f006e015c00b83ae801303cc17182d305ce46c43a8874f00111d460aa815d0ae6394a004d1b1237a0b9c8e590a31f223a3c01b8137051e002486c920d0e56476407680d301aa3f6c804817d25391d3e14780090b1706841c64009808e098c98880910cda0022147d1b11f2202ac05480c5018643648248e8f006e0a3c09b91bd05c61b3c364945121462df495290f8851f030c8248f911d1e00dc06290d92362162c7ed931f2012035409c816101da47743a9837506ee1cbc87c920d051e428a2c5c0c320923e447478037018a436405480ab02c63e4406991b1237a0b8c98c9009027247741ba837706e643e21d7c1370e9d) (ReplayFast.packedGroup 6 0x22ca193c687118e30620a7c6870a9618ec193813507aa116c3178d0119f60d0c1a3890d13fe15e40a784bf19f212a48968ff31f5e418c1e080d30cf118be31783bf12523454698877f28761adc3b64929877e46fc40e88570efe470468d462f88b624f431748f5868631fa463cc2311ea306a442c949118d116e611888518350c9e343832708b63064468c63f26ee207e1a18fb488b70c9c22d8c1b0efb18fc9bb862586863ec222dc929077e116c4298d1888b70c9c49483bf07aa116c2ddcd15237e207c3f5918f1a0a14d425f8d110952234222dc77d125223d41df83d508b618fc808832b0cb2432a22dc3bf07aa18fc312845b0b76062c89687e9095220748df8d1e91eb0efc47a8c1e92530c9c61188b3868622ca193c687064e152e6748cf3183233946758ced099e174436a834318f24704428851f1dda2ef2193c63b0efa0c9c60d8cfb19fa152c680834713fe15e425f8cf90952405c195865921a1152e6818cf70ba21b54680834713fe15e425f8cf9095244dc80b854b0652387a193c63b07aa25041df9011125224d426783bf064d2506611893d9a4a34a46958347140e15e468e88ed238124d669b88971a5d0c9e4428115126a0c9c5048579097e347c49dc4a922590c9e2e891bf064e205a49ac3bf126a24de1a18c84926b46fc1a1881d1916215c8e0432786520c9c38f911b0daa1b741b28bc890a7214c6974931a8422cc2497ccf71253346c44b8d14921b0d143838665166523d66128853a37e1dfe6ba881e8c5f5084317477da842214ca10877f0d0e18bc3be83bf03161fa440e91bf184a0d1459e48d391a6235e1a283431635234e5828349180522ce64188a9863e18fc9bb48859856225c612485398321f1e1a28b308eff307c1a28b368efb306c1a28b328c5f0a346114625a25e44a42a49010820b0b74082828e8473005c01484df025608e478086248c13190c30445eb9a061df46954515802e13b4779803289d7005c2f5442989d60cba1c5c8a10dea0a5442c88b307150ade33191ae855f456c5824235824e055202cc0170a2a4de411a84ec805b005c335808b04de19fc15782b70afe4eac0ad8755096e004c2148427005a4d6c41e402d805a08d445440258dea4f94a21401780b2009418f862f00b2358400b89748e7b175c3bf4057863a234a012c885004a01640d788530f8d00960128e1b1252016400b873d125e016418e86d90f8e0624446858300ae0b8a39ece9511ad009602c831d0c5e00941a3873c91db215c39182469147133428f40b7816e0b9243ec2e50d9e37b2429c31d00b1016e01e92d480af016c02b90e88f9f4e7407c46a58812416a317c05900ae0684088450d877a17443178776820f0b3c08344fd8b021c1a189d45b028a37a205cc48107dd02de36784fe814f1b5445040598a1a0c4c286801700b20c8449e4059802e235c43e86f30db21f3c02c8e5f11da016472f80b7014e02e400b87cf11ae1b6437a885110ae20643c486a5126213f414a80171146076489f942510a624d227ec01709fa21f2352c1eb0c121b349c5405990fa1a9400b88a30f9e235c36c887d0de60164476c6f510a2206427e801703b207ac4988641284a214e33a893680b3005c46b86d900b239540ec81eb12621bd44288819284a19dc49b47cf802e24ec46b86d90de621f405b80a700b601643e789311146191416182a51caa43c484c8e850972076424081fd212a4fc23e7c87d002e1f3c27ed35b09f91f3e43e81eb0d4b0d243524787821e4eaa33fc08b0ce209c2324c66f0b2d184e2b988b68ab3059c0c84557a87e37b2286c87d002e46c427ec34311d910ee7b69356847304ac11c937f0aae194211cc6cf09da08e419f4381a63e0c5c9dd43378da20cdc792420d86c238342ac41d58b52097a07ece870b2102c600580b123660b4c3678cc127120c7407e84ff009600cc732931081fb03f400580b10a6646cc29e853f0d9a0c748de8cc1271246c4382857b0ade13f430381f1003e0b5c318831d237a4e2422c86cd0c0e07c400f81d90d9216444da8133022206240d58c4d03aa3a1a0efc2671d723a7489841d5897e2d8c8bd84970d1a075410681df0daa1b6453c420d96c6184c5748ab308762afa0efc1d511ea077c56f8787049229b20efc88d27e6161456541d595a20834569890d15ad03f60588533236614fc18e91bd271246c407e91cb136a04cc1c6836706d206ac06081a70d22190a07ec0b123661b243e7400b816214cc8d9853f05a61b3c6609389063a46c40f481eb00660b5400583a3074215f40ea815f0c8a03f20eac705063a1b348de9389239626d4099838d03560674453850d00f250ba099c381022103f618e91b123660b4c0588cc1271207a4019800b074615f42b78133004a077c1c3400b863a002c15981ab0719002e18e91bd271246cc36786cd0a7e02c40f5867f0c6211641698cc103d200cc16a85330a7a00940ec91b110a626d48bd8111070206240d08edb0c92002c5b1825f0d1a125c1d583ad03aa2b845748acd15662b5c07e8abe83ab075447acad9155e2ae45688ac9094a3d3a0eac5f703aa207c1a38e051026265450a85851325214e36485908c631b3436486cf10a618c233fc6450c8246940af81ab0cfd02c68d986c90a7e1b34367831d237a46c401580b1113e0b5ca2888af0e4e)) (q (ReplayFast.packedGroup 6 0x20dc12341d1877e14d460e84cd231e1fa440e91bf184a1a1c4368c26817300540e880b9055f19a48d741d19856308c00a8c2903a202e41578b9506ca25c42c185990b4a308460e86d707150abe18182b7160a0d6c61341d198060abc05ccc231856306c4428c18802b02e400a81d10b260ac41f04593960a4b7430a40b983a202e418e80172862057c8d283691ea10ac600a92dd03a108ae045891302b610546ef41d1802a0ac400b8015045602e42c985bb0dc20c7c0e8889f0b220da42d083e08b772c142dd8615869a27422ddc01711de1b8418f859106d216862bf81a123664f2c0ab4593802a08ac05c8593068e0c7c9bb915b0dc2222429c863f002e0cac2c882e105c626d4099838d03561a4474345938ce245446108c1f22b6274429c8c1d027b16142c988f30fce1f8c09e8d4c8b2705042c98e268a9734cc293c6871a5d0abe7db8349055d08ae00a822b0563306c137c345068e2ccc8ad89fe845702e400a822b04de0ac426dc345068e2d0c8ad8a0e8563005405c822b04de0d141a382b1166e456c50142b1802a3bb42678347068a0ac41ef86d90a4e136c59f45278db20d1c8ad8a0b09b7174c2a543df95e2456c4de42b1899e0d1c3319159137a1b6437a88510a3e17443438a0884df30ac13782b1184d0d6e5b88a7e856323bc1958b950db24fcc0ec938884df23bc1958b950db21bd442888192712076434393a7184908ae00a8c23029f0d141a38b3b22b6281a08cc671011609ba05cc0150172014e46b867100a502e600a803f980600fc33883491609014e1a1834722b2279a01fcc0322b23eda00ac017023200fc37080530cee00546778ce9123a30646728ceb017216845de40b9899e02e41ef8cec8173053c2e986dd0171005601f811900a619dc709822b19ee306c67d8cff0ba60ac437289710c6e160c67e8a6b0d720052158c017082e1b845558925177e0ac426584d519ea1a0c25180ab28a2112c0fe831f21410ac620b82b1089508ae00b803f0232014c33b86e106b608ac26d892d0a4e168618c83650b21149e11584db1a2e174c55683bf17860f7c68a91bf102e201c5ac44db877e0c9c55884db178e0c641b2815f1182077459f44db899e19e469683df8c6e52221adc6e11a26308c69384cf082e0d6c2c183df0bae29aa1efc31f11b10d6e33e89711a4a2f14158c5d707bd014e158805318f10ac6158835a889719f467e43df85921b74413882f0c950d6e35b8c1a856304640db8677045623d41938343190d08ae60f8327184d06de2938c22807f046401f8ce9183233940298c790cfa053c2678ceb19e633b42e886d50cee02e4677414f923a0b241958bbc8173209c38f882f102e1934a128225045607644378b3080a70d0c60c403f8232053c029867d0b4224bc2d086770de2340c67e86d5002b005c67f85d3082e247c492892306ea1a0c1ef82b108720ed41e0882f1066205440d87d7274e185430b81b70b76135426d8cf5002a128c3e080a905720fbc05c84890896154408a89ff007e0d6c38790f28b7716ec53546f18de20c9c69a46f1899e21b444b8d2c8cf3174416486dd1eed16866898cfb0cee349c2d0867d1a4916862678d2b0bae1b5420b8a6b0c96160c4178971104e0b245e24053829e04642d086790d6e19f41df83431916321c0298c848d6f0d0c63d46798cee04622d0c14f0a4f0d0c641414f8232308c6158c1f1836133c1df814f184e21b460d414f983e306c0c587eb10b2470433a8c248233005c0a7811918320d0c63c891d0dc20d141a3881f0b222cc44fe93770c7e1c3c22d4329802e16441b4832901f9116e00b86e10b220da43488ef106530ab4378414f829e046470983d508b60ca42938cf70b42345c00b892d0dc20d141a18b3718fe0c7c9bb89570996133417382e31a0a18fc0e581e90d9a0b4c8da80328b77209c2c182c912e22efa293c1190652149c1938d01124a105c0a7845b1c260d0c1a3862518f627fc9bb863f0b7612fc33c8cf88a4f0ca40a781190a4e116a2ddc0170d221b842cb85bb0ce5149e67f8343190e0c7c29388c08653053c08c845b1c2633ec69380171a26105c49986e1068a0d0c1a38b3b1906281c18f832b0b222f141b483670652349435b8691119d1ade69484bf1a3a19e6254910c8653175c36e832888b7309c611845b183504660a7811919d233cc60c8cef19ca33ac267862f8ba624741a18c7906562ef436c854b8a3e4db2195c01706210ca626788bd14e220bc19488268233053c2a58c1b19ee33fc67d8d03068631ec2e9834713fe046420b8d011096154424f8e3b0b06135c67c4119802e249463d8311177e105c195934526be20ba08bc117023247aa2a5c017029e152c3178679125a346c1a18c7f06221adc5e14679829e152c31783430cf20efc3be83df882e0f7a3bec017127234d41888bc70d6f1b643b645bb8b763a0446780a903023bc233cc4cf10da321a317cd131a4e0d0c6418d2b002e24cc1888bc50db2354c00b893306222f1436c832b0dea37f442845bb8af206a40ab454b984e308c22dcc1f064f133c436414f829e1a1c19388d108b6053c343877d064d116e0a7868707aa116c1df854b0b7634622a5c14f0d0e22a422d83bf0d0e214c343845b077e234c332832707aa0d0c1a389e70b2e12fc640863f1275116e193814f0d0e) (ReplayFast.packedGroup 6 0x16841b1862e86cb0f5425f862e86c7005444283631bd633ba1b1c885069224c2158cd2b1a52320c07bcd1d01ee33aa146c537007f00fc2a1418d831a3be438e880e807f0d8c158803f0aee0d8c146832886c700fc2bc854286571bd44288e01190e0d2c50543298172320a01fc03f0a8503de2548aa1155d00fe07b803f064745c418ccfb313ce0d3458d403f81ee00fc14682b198fa0d2c500428d851a322c157c34b141d0a3636b876d18f2053e1a589fc81ef00fc00a80f7025f45c497b802281ef005407b8599025629cc2a384290a1d03de01f80f71a0a31f467383271a161c1c3328349166903de00b8015007e0b3c7d08707121204bc33980f70d220dec0cd8ee3018103de07b8cf319de33b470088fa825f0054167866501ee31e41a48b3081ef0efc02687e9103a1dea01fcd2b1906342401f80b98696281a01fc03f19d645c4029c349167500fe00a86d7099a24cc1678707268e1fe441783491676073c3328d27007e344c2cc8058807f453c089833f044a193a00ac053007e03dc29c8015124a1a0c097401580a600fc07b8683051a053c00a80b90ae2014c01f80f70cee1a0c26682af1f1e04ba05cc05325ca014c01f80f70d0602e4146c92b025f005c370812e8173133405c8053007e03dc0a7828d055f005c37283190d520d8c48e886d12710a3600b8053007e03dc37086831f1e04ba0a7c017126603dc029803f0dc21a0c097c32301fa02a40d58dd8807f005402982af00a600fc00a812f029e0d1c4ff414f8ae60d14383866b166504be00b8053002a03dc0a7828d0562139437485a5200a1a0c3888ef10cfa0da415c812f0ad62254297810d01e10ac6146814f01ee014c01f83e128620ac41a38a0f13fa2804505832b099a013436b85d3137a1f8c164871e85630d1c503428d8cee014a0a7c01701ee014c00a8573029e139437485a5200a1a0c33e8e491de223dc0d2810d1bb1053e00a805301ee0ac401f828d029e0d145a18b31167e2cd477683bf0ba6133436b8af1059250d2146c61305190ac62b9939c81ef00fc07b826f86860d1c4f342498dd229ea0a7c0150c26014a07bc053002a15cc01f88b711ad02e69ce8053807e03dc137801501ee014c2b8917107c200fa029c0f70172014c97b80150ae245c401f8345029e2cfc18f8eed15e20b242ff85d3099a1b7c38f82e7102e0764a12405381ee014c01f41d18ba21b6c49040f7817200fc0e8838b01ee34046728cf91c7609242c1831f0b6a20441a3872306ca27fa124c0f7124a074405c803f0c4a4ddc1a2834716660f7c4ff40f78716074405c803f002a03dc2c185a50b52116c18f824909b6247437083290f8d09261df82491a1a1334026886d0fd234cc40e91bf0a4d09264a4880d077e160c15882491a0e1fa4266881d10da46fc25a445b9a5233ac68e84a9064616d440883470e46281c1b2c1a10ca903de05c853908b6074405c871306d225c41c5803f002a0c8c9bb836501ee136e1a389fc81ef22fc0d08109071a03dc099436586ca34341588d0686cb0efc266804d10da1fa440e8365237e0ac425acd1f0d0e348222dc1d1017200fc499832326ee0d141a38b3b140e0f7e22d863e8717150405c41d1807e07442c9436590da46fc2a54311802e02f47868d4285c331e40268c7c849301342838d0683a30b8405c803f002a15041a188d7068e31ec63c8c8113ce0efc2b987070cca321c2e985f11176091a076c3bf099a255c64340b9807e02e407684da83630d0c64540ed817200fc00a80ed068a0c0c5a040ed8172074401f8015036203b425a85830b4a005c1a2826f04920f7c1b2838b0dae24ac18843df97820d1c1a286f510a221649c78813075a16d424f919506060f7c59f8b350ba6228a25ac971068a12d436c830315e112d61a283470dea2144416857106060f7c15b8b3f0ba6147c2658f930ac509261818b388363005c00a80b90b3250ac07681b1049212d44398ef110721b4c9a34249835e171a076c015007e02e418188d6817316ec05c8d0119ca340c0768cf9124a0cac5df86d9049103b605c8d031a02074467285bb007e00542cc856d12e22efc36c86f510ae1c8c428882d121a33fc2e980ed12cd02e61ea80b9097e1854317ccf31a6e17ac69184a91ecd18562dd81d1007e00541a28347110a2cc448e89fd065615cc3838bbd0cca1b6467786f50c5e2144266882d19ce3e4c57a40b983a202e46788d3712b21db205cc0150ada16642dd81d1007e0d141a380b919e62d0c50787070cca34d426b856d10da132c2b18f791ce102e62cc8971110a2ef44fe86d90352135c37a849f10ae1c8c05c45bb807e1adc0e8803f0686168663c88851915164e1a18c8886b749f469a41d1807e053c0e842e199060d0c01f41d1807e0d0c6418ceb1a5634a4499832b178a1b640e88d1d049323b437a41d1807e0d0c6418d291a5600542cc893306562f1436c803f0dea215c1a38723140e06a426b849f01730c7432a403f802a074415781d1017200fc60d8c2307aa30641df80170dc229fc477831f26ee0cac2c88637172a30940fe82e1213900fe61181d101720054124803f1831092660d8c031292209453f8249172a3e9435194791f6d092633e86531849074605c8c23002a30a460d81d1183246bc1818663160a092461341d183a23084158c3bf271e))) (q (q (ReplayFast.packedGroup 6 0x814019423989fe02dc27184e103d2079401941d58b4a09220dbcfb704de300a0d8c0ab22d903de2d580c081db394c8e385a30e21008601080a181620052010c0ed2372005407680f7004214f407c81b10a6615f40508c8b18fa320463f86d70b0a1bd4446885103121fdc42d40f781da008400a853d01f215f4a228533014232046458c7d18f238f47a7823918fd0286076802100a60d9400a935b03b214f407c891b0d0e0d2459e402181da008469b8015014234a2010c01501da14f4299857d004232046458c7d0dae1bd442887f701ee022c9c3815b11d631fa07bcc79036e38f47a78c7e8043005407680f70afa022c0ad8127288a073c9ad81e5004103de00a80ed036e005429e853301ee33cc6918d1b1a1e12a46f9880b082e044c9c08d3481ef005429e80f701431bec4288819014106de2be812b10520754a108554814315f4a2282cf039e4d6c050827103ca0d6a07bc0f71a5506c6217882883371d2426e40ed81da14fc00a40ed802a03b42be819b0d9e0bbc71c82e2833703b40cd81b11855066e0db80150afa13fc96483ad0df6214440c80430ef60b343228631126e30920a7c08b169103b600a857d007e14cc07686c70d9213fc17282e31c7225a40898793113a21740a788d3002a15f436384ff0f261b2417281d90d8a09a432e819b0142207442b86fb0361053e0a78d2a84ef0b7c34040ed81da1c42138c57d09fe0b94171839f0396012c4b481f101160f62076c977002a15f4076929c846b012c4b482e68337308c6158b77184d05fe317819b0182031c99640af815e02ec05e817f02f20c44317846b113103b60bf8e10807f14f400ac015007e390c076420d82620a0c9ad41518d06128a0a7cd1d1a12176468940ed802a00fc07686e9063a0832076c543002a00fc1b08056807f053c138801501da31ec01f871b056100fe076827119f200fc67d8c7b1a0608d442887f719ca0d2c1a489ff166619ac0a8867728f233d467f8f5319ed09c600a803f01da33ec63d8329056108d68e0844a81db08d4076803f0cbe005497285710646320c32982770dc21a1447f83190d0609c406040ed846a31e401f8c830cbe14e463e867701d9194e38d86550ca651e232acc7918fe0c9c32a465f846a322c641803f002a0cae167832b10a2380432ac677190d0cae8e0832a8ca7197c3984271897a19a47d082cf08b6021413883b3153a07a49698472846b053c11a4017802e1d5207ec01701f9193e00b875289db005c276420d802e0832078c01701e1002e00b800a8163005c05843af802e0eba081c0170205164600b859085f7005c17d464b802e2de216cc01705b10bf600b82fc838b005c0e2462f802e350a0ffc01703fd179600b85e48c4b005c7154207802e081a251c0170945185600b91fe800b005c0024611802e3faa306c0171dcd0d0600b83408043005c01045ff802e4da22f8c0170fdd0ab600b82ac8bd3005c76e45bb802e38b20d3c017034d16d600b8e6c8b53005c43b45a1802e391a2bbc0171ca115ae00b8e688aa3005c6a2454b802e2eba2a3c0171bb10b6e00b82da8a4f005c6eb450f802e1832100c0170401141e00b88e889b7005c9fe44b5802e184222dc01723f110a600b933e8337005c0cd43e1802e45ea1efc01723410e2e00b915c86f7005c8af40c1802e0302019c01700650d6e00b9146846b08d400a83230e360abc01f8323046a005438d80b906960b3c54f838a846b0c8c1bd803f002a08d418c80171f420b3c37486850d0619ac45b85810b4a139433e871111220dc44a18c5323f215ac19a826d0c823dba11ac015007e0dec2c383df046a17ac68d818b0fd220741ad423587be0dec0a88349110a2cc20a8c017007e1a0c00a8fa10dd21a1416789090182161c1ea866b116e073c8fc808102a2384c138826d03b2079443b8e6d02aa08d49868e6f09ce044c19a85e51236173c3888ced1a2a34b42c1855087bf014c00b837b002a161c68984cf19d634ac01f86831f421a141678909018222dc04081511a4e105c43b897702aa2f14089888b13f10e2e33491590cee282a1bdc54306471504191436d904a2d621b1c82d10490c8e01f83231906086463c83bf0a6e31f433d832b8cfa3212191c32b064600fc1b182ae86b719dc1ad436586922d0a1b1c2190a6e0d2c50089fd0dae1db2195c323007e0054194c57901464e740114323817200fc2bc88b700a500fe01f8015237233ec681801512ee2efc9ad86d903b2246c37b8cfd0ba61a1c67f42b1869627fa146c687190d09de167837106761c4a0f9c5e91c9500fe01f814fa372005201fc2b1007e00540a781f3174d053e00a82b104ee0b3c1468c8b029e00fc36c86f510a220643fb83231bf6321a191c2cf06321ba4284823726fe31fc4358f110226133c2a7914b0262160c017868728be14ba158c277055e09dc01f801506960ac40f989bc856309dc00a82cf06320a340a7803f0dd21b641588571065608dc9bf935b1e2207648a588ab0f5d0ac613b8323029d0a366418277017107ce1b681f2829f09dc19485a104ee0a3419484bf07aa18bc442814e84ef0d8c2bf857906ca0d8c2bf85790562168401f80150afe22141a4891d16620b3c0a88a9f19dd054600b81cf059e4dfc0a8812704ee13ac0f28e4b1cd90d8e14680150e360a341ea84bf0562) (ReplayFast.packedGroup 6 0x32cc6418e31192925b63f2881912b223441704959991a1b0463d41198db21bd4428882d1032328c6588cc90eda13342e9927d284a324c28f83ad03b2303408c80229287022c43d493d8dea213c428893d01f21f5c467889918120d14590493d8dea214441688d5011619c46528cb3099a21ea3c9c2c91eed009636c8793127a2564640857d1ebe333c0128c92927b24f466447938afa1e4c7af894312b30f342b849438db21bd442c881310ae1c8c42887d31282250c4abc8791935250e2be8b7b1c7a06240ae8077089e0eb42b849419912091c63c47938db21bd442c88130afa005449e8cb30fae1c9466b84ab0f4616e47a78583031232fc0ae89790f26217249ec6d901434fcc05089668ff71b6458f8ca50ff62a5a49dc1d926b524e65ae8cb48d03155c340493789963bfa49ac1d903d650945d94933838227a2498c1e705c924be530834514f9155e2ab942d07960d72496c34b132d24ae69d84a91ae124a661684a9188124961a1882f0eda30e2491c98d069a2982490c5d703fa0fac30c491f86860d2452f491d8afe3d7a486d1cb05124d5a484c56d116d23fe1a18c42802713742bb80128d030b9c340855691f71b64467876d11d119fe33f81dd163e1db458e467f952e1db454a419b833619fa47bc02f017123d66d388851a9123be253844e91d7328c655887918f523a61a18349160d236658e83451809029e6aa80a71ab103de2d680f685d7133436c82ea91af19bc6d748d5a7e6174c4b381d9075a0462438c3490d170d0c58545df869628aa1aac34b0692269a175c5d710e20fac30c82eb06a915ae1a5834313710bf61a583491339009e46a82fd01c21b34013449b8ad632ca1d2c49b074908163678204825f15fc097450f8b56143a2a5c54b0ae350b4345442b8ae210aa2b4c02f0ad116ae2ef85aa80f30cc403c44e1860226d216ac4e105a90cf602791cc85bb02ec19e40d185ba034239ec1672609064e0b3819285f71c9c17d42fd8e4e0bf22b5c6db0e790d762b582e6823304641ae8912914f17bc468801487630ec417788a691a33d1c35c895a919f231c58f8345180d231e1a48343161123064dd834d15dd0fc61f889f091772c841a689ec9133174c44c48b397260d1c4dd48ab93e20d1c60648a7876230222a5d42d0a9522662668e9b1c01222e4458b2b068a304a445c34906862c52444cb1f069a27aa43bc87313d20d3458e487386920d2c4d2486d90da2cac437c34d13ed21b61a4834b1365216e1dc8e3103163622429c6d70db237fc1a18b9a909720943b683e2906f311c1a18ca8904b2094602834713d120ce4148c13068e27da417cc49068632aa408c6f510a220644b388e70d8220441a18c8c90530d2c1a189e0904b0d2c1a189d2903f28441a58c8c86231b9c188481b804e299240ac69101f920461de83bb18590c460ff8310901f135428f43718e1e37e2102c2050aa10cee1b8833b06f9202e5a58c9e90132ad438847ef8dae1b645e98bcd110a2f6a2fec5fd13160d3452f46998e0a1a6436847eb824608c6134823080b315cca3f93850312021c2db858300b11dfe3bf89dd0696303a3f3c0f90ca91f5e07c83608f9f32541a58a168f8f29141a58cc88eff0d0c1a389f28efb01dc227468b90fa37b40f7868a858b098c162475599ae0d2c5284749859e1d2236ac6d517dd128e33584a310dd1d4e12c93568e93116c12c8f108a8f1a0c0a880a9034a151a195c32b06920d0c58945e59e7a3b847758ff686c317941b04323864616941ab473186e225b2362c6d50d8919ce1b2867313e51c7e1a489888e3b1bc44d8834913e91bc61a5834d16510a3e16e828e837706ec17146e5868a3032363c6c706920d0c57646c797260d1457746c58dae1b645ee46b7894609aa351c6e70d221b441fe86308d17079c1ad467b95e20d245d34679818e229a339c34d164d197e373930a824b03b4092859906ad195632a834306922c5a32acb2d068a3052329c66d235d1936318852689d313a41c5461d869a0d2c53045fd868e0d144c445e586860d2458845cd8356151a25bc5fd096d16ae1e48f9c8b4f011c0ae45a3931a29f408a8a9a8b3b16742e645558b4a4c8227fc4ed0ac5138e591834d13dd12de27d86d08947229c136444b897a12dc0604419815a02f40d9436586920d2c4d74361964e0d14607432b96520d14608428d88320a341a3834d16050ca6018801f03e10c8e27285a686230d6c36842ef8696275a158c349161d0abe1cc8de2851b0d2c20c426f8d261a4406040b989ce1792050c3ad03b221f2029c6890d16030201fd30d0c3900862d78356802b005429f80a104de00fc6458021002a14f405c82ae807f00fc029826e81731c94146405399060cac010403f84de014c01f8021002a02e4146831881733e841678021002a1c94013935b12ee07640f2835b0696246c4de8a090db21b9c45586f680a702e4029428d8afa1f3a05cc021002a1c9405c426f802a00844698725036d09260298c8280430054058802083ef205c404864c804300541248021190614fc64586fb10a220649ad81d9123650941468c848043005429f834b04de09240108015141e283437d8851103214f4502888906320b3c013935b0ef6263c0f283ad15420d6c0fb84a913f909c637381ff0da109be01080b8849300840db40e781ce)) (q (ReplayFast.packedGroup 6 0x9612481ff02fe15a4050802503820d5436c86f510a21f941a4834b10e63ecc71889a8849307fc0bf80a10cbe00920ffc17f0ad20284012824903fe1b6437a885106861f9417781c107e10bbe0f5802726b60bba1f8c5df0696207c4c88aa1094e27fa0ffc025049207ac0bf80a1114a1b6437a885103d61f940ff80270d4509262b4915302fe1b6401286f510a21f94427834b0492132c1f887ce899722643b68a128493009436c834b02fe028437a88511032182c1e6801482ff15a40bf81c10ad2068c2bc815702fe0aac9d580250142092436c86f5109e214443888cf11320d82124c2cf004651fc9ad812703e200c427786d90dea215c411834914de2d742f38b8282ff00942b480a1049219240bf86d90b5505fe2b485790492068c0ab88f9265a192408986d9004a1bd442887f7059e4d6ca3f82130246049c7a58091071617fc05580ad269e4d5c383817f0c0218142c1870d0da24c3426581df0692153c59b4249804a15a405086f104921ebc4538360849315a40d186f101421b6401286f510a21f94011947f069209245ad885b16991bc62b481a30af2055c99686f10af24ae43c347bf924a31aa3d7c6d9034615e40ab88ff27e607643c3c2e50d920b4c09246f18ad21b060d1857902ae4cb49ad80d10fd5009e0f580268cbf0d9436c86f5109e21441a4834b06aa22644d4460b869628921e8c5d922823d3c0898415093e0cfc12e8472879319b417286cd05a60b4430583c907a200ca30ec4ab160916ae37a88510fca0d0c1a488cf11d221c47188b048ad302842d5450f81f223ec3eb444d90961dfa1f8ca331c62281a1e9c2cf1c110f367a386c114210f2e4088014875315a427686511d56193c1d48032814314f401286d90dea21443fb80a107960bec1a58349051a22044d489ad059e4d6c8c58113277648c44d5856f051e0f4a1e5c2fb0db21bd442b872310a21f4ca1685570ae2152c2be80f91c72043c1d683cb079a0e2c7af812902ba0d0c03b861d089a0d2420b8b0c81430094050865f0af61b641a5850f148a281c1b288b707e2294232fc0a1004a0d2c36c86f510b2204c42b87890a1e281c50b87c70efe265c5bd84a526b60de408c875503b244fc33e8a4c81431b64050865f0fae0816a1682d5040a1e1c171465f8db200942be942d01421f5c11c83ad0dea214400a83430fa6197c3788709068631ac61a8c61094e0462384c57d23624ae44b446f185ce4d6c4b48c6b186a01dc477465f8db200942be86f510a2206400a88b70fae008c36088e883ff1b6437a885710460d2c513899103fe287c51383eb13fd18be25481188c3b30cc61c8b0700be45121f8c4ab0233132425c40258db200941f881190a7a1bd442887e50c5e22ec30e888906320d3471881c11639187637a88510fca27ac4f38e3112650bae30e82ea8c5f1b6437a81eb0cde18bc2ed860b075a197c43f86a3a6b60ec232fc3e30cde07ac2ed860b059e073c0e0865e8c5f215c411862f0d45187630e8b5d0de11a8e49c8a988c5f07ac42b882310a21f9436c862f004f463c1d6802683ff175c384411982321a8c01286d90dea21441f8867322a625b208cc5d3004a1b6437b81d902324d6c14641198db21bd442886a307e2454c3f2881903fe04623d1cb5310151a8e29e83f08caf174c7bb449b83d60b9a1f8c49b004a1b6437a885107e216aa317cc7b194e248454b43f185f61fdc45d82fb051a0fc47d082cf26b6462c089923109c615bc09683d39cca0e2a17dc2fb0e4e07ac013938b1cca0f4c2a8449b893616ae379854289371b6401282ff85fe143c33942ff8b560bfc3798645002a16ac37a88591026215c41188510fee143c664890f13e6126c3bf8cd70a26334c167935b039e24343d18cbf0f7e160c2b789791136149a2d5c50f19650bfe37a8859102621443fb850f199227cc28982ff197d143e37a88511032174c4b387af075a076405b935b0af606dc360882489bb24eca124427858e0b92175c98d16ba27d2170c5ab0716143a0ffc4f112e24e4c170411992b23292012c0250af2068c36c88f90dea215c391811903fe3d7c32482eb18fa32e45908a9905421a8425381c1191d0bae0e088510fca463c2bc815d0fee0bac9ad947f04263d2c70580910cae02ac05685830c5d0bae4698e3111b1066e0ec819a83ff14f436c85791ebe32ac3248b1f1722228208cc6d90dea213c3f688571046214401288f90af2068c379853d0232055c4b6801527560aac4688cb306c20864175935b28fe049c66981f103fe191401884ef0d45046601286d90dea214440c853d105a32944ac88d50046233a012c0250db21bd442887e50fee046443d8ca3196232047188c930afe13347af918f075a25d42bf93ab04561374489819f197a109c263487b82321b6401286f510ae1c8c4c489570afe19b47af8993011621ec2668c7d10f232e24c9c6f510ae1c8c07c87e710f2234a4abc6d9004a1bd442b872310b2204c08c898910a21f4c4ab8c7d191e12945bd87d507720624657844f0ae62d9a4abc6f510ae1c8c42887e5026e463c26c85851c1615cc7af89411c62255a4c4cc9f18f62624646857f1ebe21e4655498998f612947a78ca10ae63d7c1238caa92eb03e4372c6e5164924f660583451645046636c8025023224f437a885112db1f944b68971994a) (q (ReplayFast.packedGroup 6 0xbac0f680a685d7009417583190a660f8c36c83cd0efd0c6617580a70ce20b1c009831922a211343aa87c705f224b218cc2eb004a004c29986d90dea214440c84dd0c150bae0538025058e1b6400982b105d6048c1a18c6b18c22a2c17cc3cb15410bae045857f1f42398416781cf26b6079437480330c22485c48942c785d60be405381ed058d0bae0538013058e0bac48e867d0db21bd442b882306961c745ae871e85d74d74163c013004a0b1c17582f985f20a32175c98307a60d92163c2eb004a029c009915b0a660c0c1f186d90efe073426782c685d700940538533039e0b3c7d086e925a6104a009c01307920a341e48319002600941678fa10db21bd442b882326b60bac0f781e70dda176c3d680b90be10f260128537014e004c18c83c9123a1b644c981268793070407c43198792009429980130db2222437a88510ce6239c18c43c9804a14dc1e480130db20f343eb43c98026009429987fa85f34b740534013814e004c0f6c1eb0ce20b940f686cd24a907b60f5872705ca192c36681ec8337062c1d682f88027029c8a98025014e004c299819b07921b642268cd719920fc400a444d8db20f367a38014879332942e986d90dee24ec1f1419b804a029c009819a858f1bd4163885083371b6437a885103360f22163c5d3058d066e36c86f510a20f340cd441386061a0c37482cf0e621a1442a80c108960214239419b921e20b43bf819b0cfa2d921e6c3030dea21442e983cd099e0b1e42182c71c010f362e9882d13de242c1a3819b18150f264168533120e32942e983e303371a0c39883cc802715fca22801303d60f22009c1230a66004c36c8123275606240cd42b18dea0ac442843cb895600520cdc6f510b2204c428882d11aa005466b8887199100b61d6819a80274eac0c486d9005a07ac0f281e901160f2c37a8e5d10a2216400982b11026127c2dc8cc887e31bd442b872310f10c8e3748322879b19a422d81a7010a38bc13643cb8cd21bd442882b1199232fc65282c1899e250a158c82d11a9029e0128537014d049e37283430561029e01286d9024e27e442880a705821fdc3f2834b06860d24439828d11020b3c29983550eda0bbc33989ab26b613940f7918b025a17fc44842c1814e049c01280f90a66143c299813713f221443fb87e50db20d0c1a488e9118e2c3c177862f161a1954068c5731ebd029e09389f910a21f4c36c80a701a20d0c0f5834b07960b049ad882485830d2c0f5862f05824d6c4f143cba6b6276a160c1eb05f617849ae83f113a903460538025024e27e4428853301a21b6422682cf1c021f3a068c6d9048a27e442887e50fa620641a582c10f8e0b045128a07094a0ee422780d109f10b061e6876d13fd08c6374871081a313d401e807b09a64932053c025024e27e442887e50db214cc053872703d609249c5834305ce4d6c36682d101c20eb406882310316307c62e8c570232129c6184231905e24a408c8c4081a31b3407086c90d9e19bc4528683253e04347a1852f04d616b422d40a7804a14cc09389f910a21fdc3f286d9068605fc06880a70462251461a82cf039e4d6c0f2841b0b6908c61188343026e0b02053c53304620d0c09b89f910a21fdc3f286d9014e0b0617783cb0b0e36745688da905822a82053cab91ab20a9405343cb86861efc1bcc62f18c108c65608d7b12562a82068c34313f22164409885710461e2442887e50db208c40688d4f128a2ae461a82cf039e4d6c02c81d903ca351c2da818b005e02e49e98d5503fa44fc00a8619080e1322068c13713f2216440988510fee1f9417783790c26367462c895f1a260b3c0e7935b16f607940c485b501a202e21bcc5330de6184c5688c591b4a4d6c0fe83d5002a190448683b9215d0bbe26788f30316388420b854d008a03540b692e0846314cc4fc88591026215c3c488ff129634ec6b88ac1059e073c9ad805903b207944868d6b0b6a105c01780b91aee07f489f86e90d061a141bc92170b5240ba093c025024e08c417783cb0db221dc14688890dea0b3c42887f705ca0a341678fa103de462c0898e2109c604b41c585ff1c950f2e299802485df1b6411880f9004a14cc09386f510a21f943e988cf11b20bbc3f388d313260ee42538b25089e095c25c42ef8a66233c4698f5f077215cc0c5893c84630bbc09386d90dea214442c881310ae1c8c3f287d303d6091420983cb09964d6c45589e3036e016c7d383b90461132e17d88ea88274d7441243cb85f607ac2f083cb26b622ac1f8c83d036e01dc6b743cb83d60bec9ad83e285df009409386d9026e14cc0f582e526b61b3416886f501c2214442b8859075a1f14391881304921f943e981ff848a07fc0c58c91197a31fc02d84a50efa20f2124c1eb05ca1b3407082e70a6615cc2aa93951bb507fe6518c8d18f62d542528b7b0826113c0b3803525a9016e4a08e3d00b5049e012812703fe1f5c33941ff8db214cc33f93f2824f049c01286d90dea214442c87e5102607fc66489f3192a14cc6528c8307722dec118c14709f107fe36c93f303b214cc9ad884a824f00942998137048a1b6437a885110b21f4c3f2881302fe049c652417f8dea214440c8533284a07649ad83ca824f33246418c95094a016e5bd8b550772113c0b3805b09f1048e0d193aa81434d6c09181270461) (ReplayFast.packedGroup 6 0xd2c1a489c902462bf2011c097004a004c011915303f1008e09180230d8d025e01380250026025c5d98bcf17b60d2c1a186d70df627245d08851034620643f287f728fe039a04bc0270026034404b86d71bfe02e61a589c2812f1bd44b38851103202e404b834b077e26fa068c027004a004c0d1857902ba03444298597004609a49ad40d18ba61bd44b386f710a2076440c935b01720d0c04b83bf172d02e65d48f971755009e29e80258026009401381ed00b1009e012801300b2009c37d8851103202e45d88be90686509449d8b9e81731bec4288819012e02e407482cf01a20d2c6fd89c881a30b3c40c893505c902e6338894305821ae41588bb317ca0d0c9c38ba0812f2eac5ea8343012e509202cc05903f1009e0128533040a02e2012c6fb004a004c0138bb106860d245cf935d15f5009e0128013004e07e49ae80e880b72eac1a589c0804f21443f28119004a004c02c866f03d64d6c02d83431732066c0138b9d04922e6a02dc025002601640f5938b0d9a03841d682d126b6091409b88591026215c39187c510a21f943e9811917522eac0ff80d100b50466012801302320bec0fc411980260bec02c40e98ad622ca012c025002603a408c41f985fa230208cc119069626fc4e48885138104665d48bb3110a2eaa074c0250a6602e600980b90ad60d2c9ad89c3139207645a340b99bfe0bfa012c013004a016607c86c6804b004c012834300b205fc7d081cf059e4d6c0ec81e501d2161c2da802f0172004c37d885110321f943fb94250daa0462074c17f059e3e8409b83a901d105fe5cc8ba1110a2e5a08cc137002605fc0738bce81d31bec3f78851109e20643f287f701ce2f2c5e788991799039e0738bd505de2f92073d4250eda025e0ec935b173101660098025285a14cc2be8239075a1c9437d8851103249f45ed8be9179e2fcc36b862e804b2ea45d98885175614cc6ff896707762e9a009c059012e070436c80e70dea21443f28097004a004c29b853d06922d3c5af8b691c622cfa073c09700b2070400980970a7a32a436c8537193232dc37a85c5190d025e012801310da009400980f911150166012801310da0164012801301ce01641a180250026008c04b40e786922e1204bc349162901660098025165621bc0098cd5004a008c445402580b207b402c867122a2009400980971052025c0098059004a039c1a58a4f1452292416781cf1f421b6437a88510fee4e3c1d6935b03b2079448d86f714aa173c373864f14820f4451b8e4b0be1039e16781cf1f42004c04b8059004a14cc8d8935b05aa07941ad8033021a039c14781130696292451b85d91481025e0098059004a33544fb8ccd122a245c48886d910660b3c55186f510a2215c427885910321f943c4879f1026025c654938f07860edc08c814701d24d6c2dc888d03b2120c37b86bf0baa1c5c38c872b11c208840fc87430c3e05c41794119995213dc35e893b0be5025e2bd809704710166009802500b204641a1834b03d64d6c4f0411980b2004c01286d90dea214408c834b1032286c5278a29077e17dc0ec935b105104661a586d90dea214440c8a1b10520bec52782cf0ef60eec50540a18df2009a02cc059004a004c9ae883280b3004c64c8cd500261b6401289f70dea214440c834718260b3c3bd83bb190d00968ad80130142016401286d90dea21443c68343186e04ac6a487e50c92355c29e8d3d12a6062a050c0590c92016429b80250db21bd4428805900261e341a181a3265a1f9429e80a10d8231440268c68814302846234059823219bc02c85330026009436c86f510a21f9415181eb04924d741a1819b18b50a8e9ae88368233004c08c80590a6634f46ab86d90dea21444738cee8233016400980250db204643b6834318d2161c47a8e290772005208cc5330db21bd442888191af220dc299894f26b60b3c0e781d903ca4e9c2da88f71afd016602c8119004a004c36c86f510a21f949ae80270686314208cc059002604646a086d90dea21443f28d570eee33ba08cc05900261b6437a88510fca1db46c88e3100290166012801300b20bec6b98d3d1ace04646c184a915422b0a08cc67d1ebe35fc2b98d6d08ee0fac67f40598db21bd442c881310a21fdc40c80130546253c6b98d3d1ace35e408c8059106d04666b691411e9e20dc2208118854700940098725054635446af82f915750a8e2be942d04720eb439286d9004a1bd4428881900260a8c6d9877b06860b3c63242a38afa08e41d6802500261b6437a885110320d0c3178dc318e60466167877a804b046429b8013023214cc654802519be1b6466686f510a2215c3918247193219c404588750d7a00b40f68cd4805b20649c7802d0be504660098cb7023233340918013196e046466686490026326465b8119199a1b6466a853d0eda32a208cc013004a337c36c86f510ae1c8c1238c990ce20462012c013004a456c64c40258db2004c012853319521bd442887e50eda33546438f5f077215cc0c58cc2804b19ac0098cb70b2e19ac00986d9199a1bd40128c990233022c1028ca9014f133443a40258db2004c37a88510fca1c946548885004e3352009c0250a6e046405382c700261b64415834b054612e41a489ad09563eca08cc0250a6e029c163801301f21f9c36c83430692049c30e8118814f))))) (q (q (q (ReplayFast.packedGroup 6 0x9a62728890800725cc86984091dca000c134813b1ea909a67b084091ec5093e32084bf03fd0926334870708c6090c35a424188e24e6c0ef4229805e0f6a113c0af1d7244847f98e15217902be05784a509562af2057cadf094e2ada03cc187015d00b603c802c844734dc67984a91a4508862be857f07a901e60d08078805b02c40164207a2fe24fc0ef41af9ba60f6206bc66301ad069e0d38e5a83173e8444f40a7814e0052068c0d10029035e2bd8478805b00b406b818b00f206ac0ce8eed23723e3c10340d781ae4e220d3d09f0816428a08cc98f069a298a06bcd6101ae01e408c8f8882470e9c30d411980f2069c18f8387005a04647cc81e703d617ec300919b0cba125c07841198dfa069c016863f0bc60c7c1c381ab1dda46dc09181190a0e19940f486b71e7e19742168550834f00b40648383033a4bcc0f587bd0c7e01d434482ac833707f42f2402d805a035e18e82e30d92035c0c5cf8900f30c740cd8388805b0c7403c81af0d5200b20afc60300ad01e618e807905cd02868328f05049e424203cc02d063a3bb48dc8f8f00f20e340ce81ab034d01e601686370c7201e418e91b90dfa3bb47c780a1050608841d7835e80f30c7401682b5286246940f4866b02be06ac2dd91b70d9e1b3403c88b70946062c136845f27f20eaa02bc94707b500b618e8057005908868108132814347248e58386805b028401642138c4e0f1a0d7d43d0a85015e379854300ae06bc0cd40a181421bcc7c480a1063a1bcc2a1819b00ad07fe0ef801481430dd405041f9891a11920ddc60d0736079c1ed419b85c61384088418b87aa45c40a1c46d285d048e059881482331b8c44f8814822f00dc01a8002822b012c17340e1959a0fac57240d1a2263a4c206910281730b2c070894d1d1d029e74991130816442a050c0a70a82015c18e943d035e02e40508a0e8173015c1b4831d1ac210c477681170a8250f406880b923a2227c0e0836906820fa44f28a1d136e129ca2440d186d2045434880d112ba3154156864523a2230c5b640d18246133408c89cd13ca294c36f80d08233256c08c4123945a0d1c625412194a604661a38c6c822b18ec80581191ad231546c98a3b022a256c49b8d8c823304641f593f9221504666c089651b81045e2a08a5d1ac20d1c63b40b9856602e2053c0a70a8503d624880e681d712946b140a79dda029a073c46510d20e32070d0fd080e3a22053c31d0dc2358405380f50b22138417140a79ac2029c45488af0dc20c742c8836726ee4fe434a849705c60b9c36786cd05a6399c1c540b99ac20c744b7932b0cde07ac0f68e1d0d5e39f2053c31d26ee358431a80150172038405389c7144628c452289db0dbe1334068c5d3077a1e4a053c31d26ee18d400a84ab01a2029c1c68583002a12ac14a869c81a30c749bb871303760342070ca511472259451540d1863a0344211800681a3188c1c68121209244447ed9009220e05b406c8741038502e618e8d610dc203440d580b9102903461af80a1071902e61a38142814f170c0034059850e1a52016c0b1063a00b402c8d351b9e261405c80a70a6e36f425582e3000e0b4c17084be81730c74016805914b602e44c2837b0c86176c37686d1059e0d1c63a40b9805a029e52d831d0a8606bca1e805701430b9c0dd920b119501660168d3514b636146e288e7101a0ef46e7831d0c8a440c1ea80590a6e36f425591130b7205242338f2e80b334d46c28dc5077a366c2a1877722a21fa4338881d171e17dc0ee8ae8805b14fc18e9377005a0054776802d0a8214e418e91b905c60b9c16981d900b2001c0508dbb14b236645738dc31b0631cc6f383bd0eee357c3f487e3103a1fd4a238ea5171a0c0c6d640a18956363c6b98db3012f0ef4449877680b3060c0848423022100b6776802d141646e41a38c26805b18d42a08539063a00b44e58a4914b228dc514899914aa1b7c25583eb081e0eb41dc896f143626cc33691af05422904350858510721fc4288402d8c6a150429c831d23720b8c17388af0d9e1b34169860303de18040f5845907161c1c120838f005a001c02c8dbb130225f45fe8dc915ce360c5c68c731bce12840fe8d5f1eea42448d780b501d608a41138dad022e400202cc8af0956129c56e8db717d631946a881fd235e02d480081151b4100b625f8f4108a60eaa013c503048d008e1dc83eb081d004e0098023176e00941a589ca804b008c00982230026016401280230026025c0f68bd0804b004c0118beb004a2f7c2998bd7012e2f440138bfd17e2016433886fb1286214442b86bd0e4600b2012c01300462fac36b86f5012e2f440128671011608140538bd6812f004c011802717fa2fac5db84a90ae9009e01180131b46004c01180270a662f5c5e383b90cfa2fdc8e088510fca062c5f3805b8b0e0c8a013c02300262f7c36b86f510a21f945e3802717ae38c46d140278046004c5ef8bc717d6368c36b86f510ae1f142528f4f17ce25e433e83ad22762fda012caff01f20d145d14023804a14dc0098023004e025c0fc805b01a202e436b80a081a337fc0508bac812f009c01180250026068c2bc815702ba192437d86c710a2084c09587e50fee07049cb867b012e25ec1a4858315e62bdc79c8af8812f2eac5d68e311751008e0128537012e009400980231766) (ReplayFast.packedGroup 6 0x7361a389c8831b063493f800b0129063618681eb08aa19dc321400b861a1994a47830d031a002c11e418d861a0bec18f800b0cca4e8c07486c5031a1b1437a8851039a0b240fc8343068e27b44fa84d504a507e61a1834713dd073636281f90dea216440988510fee073419189cf0a263022191c6c50dea215c411834b13ae277c38a8014839b073460541f98d8a1bd4428884f0f3e07e41918343199632c41a0c5d1101d0c8e65e83511b3d07e6606834b13b506360fc8323150e29f4542818d13150c8e19183430b46176454c432386862a6a0fccacf15122b1c56d91c109aa07e218fc30d05f6002c3bf431986322f8c36d8bfa86331b7436f8d9686270d0c548430d80320a3217fc97f12f10bf64bc897f003a084472a42f9802604ca177cbbb19ba0bbc65d42f398e22e9462a82ef87d618aa175c34b133507466638cd9154e2cbc5dd8cdd1976305c26a81dd03a10b8625f80d1054a43d2147c10f051d0b1e1a18c4a804f175c01342c195f207f45b9419b95c22fb46dc819b14950afe732832885730ae465642bb977632ec6638ce10dbe135432b424f849e04940ab42b9869628b215ac05305c90a2e16486c280a7198c2bf86cf0d921b341698053051602242178b48847b08f460b834713f5039e07385ea856731c462a8c3b18da1d1462541d185920742158c4bf01710ab666c834318d90a8e52b8a3b145a143452942938cba1a3c9fa42238b3222fc36786c904450a162fa93ed0ba2372a13bc3bf0975093e2e0880884930dcc7a2423d86960d0c4f24223824a3bfa01cc03907c903c627680f083ff0d849d3832a83f30b242e8908083ab16642b680cf0a2903d638e88770ce6225c05840a7814e2cbc05380f483573dec7ad840d0d4902ee05d823d1e2106a6608834713e9069637a802d90a219cc016871c833b33841a18c74812b0f8c04a877e82b333841a58a5a82670564099418b883221a203cce3700f241120acc3450692305a099cb1906862cba08ccce3068631da07ec8e911b103d61a589b681e310cc1d540e781ce35f41dc83bd1ab5039e1dd83bd1a7d034689e8222819f15b444d40b186aa2222053c34d069227ea04ac885104901e6204904680a70b3c2a882bb0d9a154421692f8805b20649d3401992ee006401680a70a620c749be92090a6a15e40ac8597054601e40589153016a0acc99582ad0c8a0fdc02980948163056490482a326fa0a142bc81a9057e03342ce40a780320c7401680a7019e126c05840cfa862151a058c02d0a72029c00c831d005a068405881112756191429284bf012902d617381e90b75029e6b0801903420c741c6818b00320c74053835d003e00bc05a82e105ce044416280f2816b006418e80a705ce1804088879901e5029e0538019063a162a053c0a7005a062c00c831d0a8d029e18e82e3271203c413b82d103e2011c8e482d3059e029c08c80ce816735c41dc8d4e814f00640ff864525e606943a8835e80b30eec1de8d3880a712442614019803214dc0164019805a14e477680590032014c059802d014e092418e838d016a4e6c0a884bd018611ca05ac67d003102ce7d08883113d014e15a8019814e016418e802d003202cc029939b016a0b9c17186c90d9a0b0423980470aa20fdc3218f9d2622021407e40b5891a039a029c059003202cc053831d005a0fe417391b105c61b3c16982c10aa2011c07a83f907f611cc292851d0222067476d81ab00a61592059c07300de3e8444f942f01a1006605380b100b20c740fc801905ce0b8c8e4920b058211cc08c939a8033006403780751f42227c2398727246d029e18e802d014e0e341c3870f058d029e05880b3014e0ac401640a7816202cc05a8643063a016417182d305c2029c01686c90b220e340d583e1058d029e3218629063a029a078cbd908c902ce00c802b014a02cc7d0889f1f1e1c9c21e864507b607fa05ac31d016a0b8c01680f103560542078c6310d520e3205ac31d05c60c7402c9389005a1b3416982cf0c6219140f681ef0c060e2c05a8e6f084a03c423286310c8a180c90592f3035602e446589a3068a2742068cfa1113e19c470c40599dda00b429c8058812b0f540ff4059812a0ae418e802d0162034417391b105c622bc9fb86cd05a604cc9cd81d503d64a2c5ec805883ab0c748d888af05c60b9c01680cf03d2154429283f7022206741564133a7ee04cc0f781eb07162f640ea81bb251601620eacbd90c862114737860708721c140ea413387aa093a068c09505720c7417382e3239203443188119863a46c401685250a3a04cc1be40d1863a0b9c171920b097e191430181eb0c464bcc05481ab263202e408c84bf000e232c11189a313fa28147228a0c819f2f6419483fe812b02c415c831d05ce46c404a864308b22d8c17781eb0bf90256016831d05c61b3417382b901621b2406881ef03d6062c2a883f905d6057c7378095097e125c06781ab01f9033e1c280cf02220a4c98140d1897e19141ea80d085df12fc1ea8015061a02bc89642eb87f218c2165c38b1cf61c1473242b99dda0ae2163c2e30d9e1b2490d42c1822a0dfa15cc2c1056b0ae401682b503160542160ceed063a0e340d5802d1ed63e3c0a842a38af21ac415184d685630ae40a842a38b3e166c1ef40578096015a14ac8911c9613a2147c3131c05)) (q (ReplayFast.packedGroup 6 0x30ec6258c5f18da0c9c63a40898cee010a02fc0430cce014c9c581eb05a219dc7a188d70d5209aa029c043001619dc01281328087002c02986e700be010c2bf9445016e022c102814f02b6006c01782d301ca192c36885e312a21f0a021c00b00a61b9c02f8089008603b40a0868701fa338c6638c9d19b233446568ce10952105c1df844911be3e5a07ec119054a0d0c0ce8c3b18ce312c63684a916de3e5a076c0b70086002c02986e700be0224299942d0afa1a1c11c83ad023203b460b8bbb19b20b2415d40ed8686067461d8c6718be268462a40db95d62afc5708ad7159a268457440898af2068c9968157024a0b4c17292b90505017e021805f03da04ca02fc00b00a61b9c04485db0086017c06d8cc7193a33446568c8b0d0e1f5467040db8086002c02986e70bb6017c0448687058e0d0c0ce825318cd02de02181328113152c2ab857105be12da02fc5790b2e4cac127801b05a61a62029c0430016017c2bf8053016e33746638c17177633642e882c90dba022465684cf10823ddc3fe83ad045604ca05bc0b701b631dc6008aeb1b6237346c38dc706a21b7426785d10515036e2bf94450266053c00d802f0c96076418982ad01b60d0c63840db854a4e9c41083430f1644fc5d240b7840a04ca02fc0430016014c02f8cdd198e305c5dd8c9d19b2174436e82c9011232b42679436811333645dd8c170592337436e85d1198e2464299857d1976074426a8239075a3dda02fc0530086002c02f80b70626046415282c7068630ec6388c6718da0efc04440b7826650b42be8239075a046418982a5068630ec6388c6718da02262548b6f237d017e021800b0af2068c47c815d02ae04cc04392b90c960b9401786c901d9014e02181330cde4e2c0f586cd0c11010e00986870016010c2bf944500a64eac0a7801b005e043c2dd40538016004c02180530c7a15fca228663056a0a0c5a48089113a13ac97c845708ba090400a40538016010c2bf94450026198c0a8813703da17742de82b500a607641498295082a1b1437a885110ae1fdc3c4805f1b1602dc49782a1043e0cac0fe86c6816f32ac6678cb916fe136202fc91f024e195436286f510a21fdc104834905824504345404380261a1c0a8800b01fa017c05b86bb0dea2144427879f02fe06a40fc8885194e301c5d58ca10086246c2e881fd05920ed41e081db0a3e0bd406d890509aa0bc20fccba9192e32446468c05059207e20d4ca95110a2a5a0bfc8570e4607fc66b40b7868606a40bf86d90dea214405b823d054a12e449488e7002908f6541876d150102de1a183791869017e299942d0afa1b1402f86f510a2206405b8239075a08f466d804319ad08f642b8723047a010c64b8247199508f642b872303ff32541238cc8816f0d8419581ff008607641d680b680bf14cc362857d285a08f411c8343075a1bd442888190f360a3415284b900be318c8df8c60851b2a2c0218a8c81fb004c18f8151024e03f432a88ed0df508f609380fd0c5e19520a8c0130016165c29e927f0cc219944678361110a03f2090c7250d0103a615593108017002c07481210d063e3c0a8831d01521732090c23d0241094e61d8c5f0faa30aa11ec67701d3006407441cd87ba0b920d4cc3918d6221462440e9847a06a411e8013051a002c18f853301d227e4428877f07c6239c0db400b8016006411e400b801600640d4c6870025063655f8ad715c62ba41938ac4829722f41b18b5c80170064005414195220d0c553400b80160486009823c804f37146e38db51b822fd40138d5a812b174c74b836c801719dc0a08095061a0484005831f0606052c0c683471476295c3a28a1c831b0d1c529414b868e28b20a0c30d0242002c04a831f06060aca04ac30d0016048418f809502820c0c36282530399050604a86c5061a002c090866526c60c7c0a083030dea215c3918851068e052c0c68a5082972524509814b1431063650b82471489052e2e888a2828319949b183030dea215c39183471422288c1238a2a812b0c340058121063e0254181817e812b002c18681210d8a0c7c37a818d012a21444ee89490606274a04ac30d0016048418f818d0d8a1bd44288303012a13cc6278949185d025631e809505ce05040f4814b028e402c79781f52095025618e8094831b1b1437a88571046310c5418c4503fa174430b412180160c340c68677063e06a4090832311920c641a38a431336292c51d8a57139a16142e882c90a3e209c3d087f91f021a7a191c9e518be3154633813d189506a6186800b031a19dc18f832303520d141ba86c50dea21441a08347069a17441aa851f138e27141ad89c286ab133c2668a2e869b291c51a835b147d0d061a38a211382287c1a08a26868b0dd436286f510a21fdc1a28347147a29141ad8a32868b35c46b58a251d4a35920d4c77f0d8a1bd442883e30d8a0ec40748343099a147c2e881a88647063400586c5061a0c7c31e83230dea214442c87f710260d141ba835d06aa0d321aec9d913b6275c1adc58509b10d562678986869b470c0a0831d05c61fcc8054345987e30f44ea851318810c8e186831f00161b143bf86f510a20f8c19185d1123607641d884cd084e210a191c9df0696304218fc1eb15a9063600c823d00320632129c2530eda0d1c4df4253868e27020fcc4cf04a5) (q (ReplayFast.packedGroup 6 0x29cc328865b0e360ea200ec01d009a150a00ec0870ed6002c8d88087000615bc45b804d00163e8400e81e903ca13b448680430026009c1678239002a191425f8f090c1a1844293830f021e02bc42e82ef0e1a1d4c070404d801646c401380430026000c0438303003a07642b6859900160b3c9b181e503d23e8406784ed121209c431e853d009a099495c890d051e0a8c00a40878086017a026cae9157e2b8c5628acd072e0132021c0270006002c167808726fe1994096935b03d2010a043c003056e029c343802701ea000c01382ff0039010e00582cf1f423db427583390cba1c2c2b04027804e004c00e81eb014d009e005801d03de079c0018fa103aa1984a478542803b4d6c00540038006002c16782e5003a009c3848542803b009c0058003003a19dc07c401d8016009c001801d25ee03e200ec02700160b3c001801d05ca03e42a191b1065215f40218e25010e05747a58091015a03bc3438405002a25fc0ef4087829a25a2021c57d021e169a013c00b059e000c172801d004e028c19482830af2068c29e932d0b4e13bc4aa889d03e2072c462870d0671009e001801d004e002c8ad812f24fe004c5c440278016000c2bc82cf05ca009c95c857903460572013c00b059e000c172801d065215e48d881a3265a169c1ec80ef002a3d2c07e401d800649a400e40258e16236a00ec00b004a000c16782e503d63e840448e41003a150a012c00b00060b3c1728e4103d6165c0d18661265a3d2c048897b01564d3c3878338803b15f415f85a080070074013800300164d6c48681d9003a0b3c01286870ce24d74009915100861dac043833f02261a1c0ac834b14a6292c51d89031485010e343935b26ba07648d8825d04b2010a043c9fb1976331c656813d19a1011e0728a528087191406d828f02b2294c52e82f713f5000e00e8003004f374c10c854280070074001867122a2150c00e876b0007002c9ad81d90006010c0534003803a07042a1800b26b624340ec91b1003a16f42bd82d500b618f400a8401038e22741548087079e49fc331847b01ae099c0878183082a08340018043008e066a00ec01d0cfa002c00e80950d0e004c167938b26b607a412280b701da150c37380bb26b60b3c7d0869106760b7406081ad1192076400a80e7078e41647cf80b11e7600f40a28175004d03b69ad81e903ca0b3c9c58fa1062214f401780ed002a12fc07ecde303bd03b6167938b0dce206a05bc00b016e0252074ccd90696294a072c1f7284902ee1678fa1117207341ce8200816f0b3c9c58644812b0074012c00b26b6002c012805b038e1a1c043c2cf010e3752012c00b0dce0b3c2ed81e70da21a1c6ea80bb229500760058025059e46c49ad938b08b2007433b801301ca02dc074801527f2077c05880db0c5219ac1478a53139a295c04a8a5a81d34d6c167938b0cee0b3c7d08f09103603a43a48aa9063503a633586b50e1611a443240b7816e002a072c00b004a007433b8013059e4e2c29e80e5002a0f549fc80e7224a03a4103912881d309441f58dab1aba372a072c00b004a02de167938b0c81009e5298a43143a28b413b8a5a803b009c00582cf004a4e2c31e80b70026063400e801506960a8a05bc2cf27164d6c0e7823726fe10ec788813106de00bc45c8015080202c41d9884703bd02c633c81de804f002c1678025271618f49ad81d90a7a02c400980b7002a036c00e802707760d2c50e40e185c21bfca2d40db85d62a9a05bc01301b600740138285102e05641a58807139a2d7452b40b1a6b6073c167938b046e4dfc332843b1e220dbc098802f016e0b0c42380b0816f00bc13686b70cf202c60568405002a3c240ef408781760832012c025014d011e51d8df3148500960098677008e009402fc013014d0076009801d19b9011e005935b008e029a02dc2cf067e3c44106404783b2010e36281a4804b010c012866109f9010e32186610bba22b430340258c8619849d19383001619849d186430bba181c1d682cf0da21b4c38580a726b6076419283ed022621ac01287a30dea21443f284f50161009602182bd10561bd442887f7054a082401283491faa3e2c87082c100da0934069827f05da04042a7404392461bd442887e5069229a48c78a66804b08241a482c1049a154a00ecce11776052c64e8ce1082e331a005c01d004a0c0c00e80250016010c0d0831d2712194c074404385f2007415b8024803b002c012804700b6002c0238043003a150c0058047004a15cc0d18223265a4ae4172401d801600942b98047008622dc7d5853d09be0bec11c86451e12007404380330746017c009864d0c8a005425f8211015e0bcc1a182ee815f02bc0709130810f021c11a404385f2010c2a1800b004a068c11185c7265a3d2c172408b8d1e1a34060408985a224c2021c00b004a15cc9ce82bd0f6614f426f86811bda043425f8969008602ac1b980890c8a005400e868704220bf41134089801600942b986811c7204a49ce8fab0d0e152c32182ca80bf1994a3c4025801600948d981a12712011c16882ab275649a40f84053852a0b92021c091282e010a023d1b303420c749c482d3071a0e243a880470589010e023887c804b002c02192dd00be014c3928089004a19f40458cdd198e305c5dd8c9d19b232b42e884cf0dba0b24a1b408b8686) (ReplayFast.packedGroup 6 0x258c402858f0a8a38cc21a86d1005e1bac0844001818640a472d80c7214603f400080c5212602b413c82752136424432c8085004a10da042c0c5212609d48488e5b018e02148514063818e428c85284830202043c85083a102563c140628e5b212609d403190910fba0cbc3968085810a11743c1909d042e083a095d0a50202396c08790a1013a031c851848301fa04ac39487330ffe1f84256843f1e3e45a2095c0fd1e1d043e06390a3090603f408787dd0fb61cb43db87cb0256424c06281131e0904ae13a812a825f2d44433412b9cb6429c07e80c72146090c84e803b0882083c1c988cd078a0874072410f81fa031c85184ad088204aa080c0c721464294241800f1e0a030c72d810100c6429c850824301a24272080ce5b2052031c85180fd0001018e07e80c7214612b421f80628003013c3ee87d90e5a1cf4000806080c745a4853862318a609a4431400f818e428c852848301fa02b4033800f1f8a01440b887c90e961f643d584ad087e111c221909d214245a42a2858d0a024cea007c067018e428c852848301fa02b405580a5020240a480c8e5b2126013c01a8063045a003c800909b021e4a84223812ba13a046612190a6821f037472d8035212603f406390a316a23c3c39587370232043a031c03501fa031c85187290fb2018c2568b510233111c121909c820f396c01a804f2126019c06390a3090603f4055844316fa12b4950824504961f6410b9091045a003c9fa9001066a426a080c067018e428c852848302021404083873d022f013c72d410781fa031c85180ad0fb212b4223933b21390406852816700ce031c851848301fa041c3e48bb50fb21514256843f08860402083c0fd0a4a249a07ec0fd214d04068b490a081fb03f406380ad0c46040207ec0c7034d03361cd832f086e0f6484886470c064efc83240cb853a0652063c0cd018e032c8498f052052396c0338035009e046478980612586419408b8b510d4e04ac84f88b5020e180c0cb87370c8a424407e8275214212143a1412b819a424c72d80c71e0a04649618b510d4e032c8148117015a02ac095824301ae188c0de90a5213a1404292939b0d2a0e3c7e290a10c8e1114243841f1eea1f343ad8e4e825b0aa4848412b8a3a035c8534129a14e090c84f41278f064242092c5ef002904660659029018e3c1406690931eea1cac39b82570bf1045e0b3816529264292089cf0f1cb5043e03f807d049604dca019090820f012c5a88603020e0ca412285f91ee904362908fc4820f0f6421f81058a0a3dd2080ce5b2146069c20691652139004e009869481fb114425f853b07a903e630183d481ef157c77a40f581ea000a043c6e3010d03d607a91b9185103d600c859281df102c076c11700c103ae16c862481d31b440e580e30c19039e02a806d090a481a070cb450005036e34286930c7d035e31193f881a311fc220926c819f0ccc9e540bf8eae1ee428584891efe070a05dc17902f61c4a05bc265057902ce05f92668163006c11440af83061a6c1ab40a781524c62051c34914c5025e71190090816401a04acf291bba102c7964089a13e122485240878c6a1c0a011c4a50045017e0ee809680b30b3402c8b7480b703446df80eb1a6d016641d830a80a7074c7a1404d8a7e000a023c5410005010e02c80b2806715dc27f402d9f2a4b0a014c27906ee0a9a013c6f3000500760b887a8800725dc00140139f32022a005c0a91c0d000e0058fa1059e000c374801d05c60b940098339004e073c0f285b509ce4c34374810d0e1e14ba013c00b1f420b3c001801d05c614dc07c802d03e60b94299810d002a254401385190cee1a1c31e81df0e3612fa013c6e90da20e941b8852e8027000c00e800b059e3584172890d0a6604dc3748fa1038e009c12281cf271608dc12c825d0b6a004c20d9217073e244c0738641215e43ac754821b0609009e00e800b00060b3c171853705ca3e8401380f9005a22743748517021e055419a8710804f0b3c374855c803b000c0058027003a073c9ad81e50b4a139437482cf1f4246c40828033261a0434297401d804e0074001800b059e3e8401483391e220dbc0218683116e19ac22d80c104da021429985808087002c16780030dd2009c0148f11067e452c08391b1026200bc00d833906de51449c5886b048a140419280430026191400a853307b603a415c83bd215e432c7f38f9f037e09ec91787910eb6238c08790588087002c0148107059e0cfc0138f11026200bc00d800322964e2c19c836f10d63e84343863d0a661994374801507b6517c29781df01ee031c423826c8053002c0138233046e007400186e9059e3e849ad938b03d2097401487310d0622dc42a8043073e14cc1ed40438a66160422584728053009c00582371ac2004c9ad825904ba0764167938b23620a24112864501b60a3c0238a5a804f002c6b0805f00160b3c013833f003a000c3748fa103e6010c272812d0a121b4434384eb0bba00a40e686770c7a142400a84bf28be077a021c2cf1f42016c016c5dd00a5009e013800b005a46249ad402d8d0e002c7d082cf000635849ad81d900861b2c02980a7005a1bea021c00b059e14ac013c00b07da000c37485670462000a00ec5370007002c6b0800b059e3e84001801d05ca04ac2b98eab067e4634196864f09da)))) (q (q (ReplayFast.packedGroup 6 0x396c8499029009e16cc017803b21360ddc0c980630edd00ee0b384e10a0216343d58779032100be06390a3000a429406190290b66396c07e80ad1f8a13143b9876f0e5a02fc3c280e5213e4bb484e4005800203f406390a30136029481480df000a427472d878500761ca4395872f0ec61cdc3ba803f2002020c0208e9f03223c142d880c50016424c2a28377023a426c06c802e81070294814803f2002020609c8f74807f001484e80fd018e396c3c287290f6200fc00090a30152038c0988203024d00fe01f9001026e001484e80010136029481480df01fa031c8518e5b0f0a00ec97e87290e5e3a7c78287630eea03140c890930b620ddc005909b0a8a138408e80d91f8900fe09b8005213a000404d80a52052037c36686c90d9e03f406390a30156396c027878525fa1cb478280c5007e02040419093066e365484890a108fe223a002c0051cb5037e0b28163213600be2708fc4804b25ac8004005814a40a406f8fc502c6013c00080c721464b2484f8481005e031484981010e5a223c84881d3004a01b403490a12002038c0024025804a524a080c0fd0201009605290292592427c01780c52126031c8518481009e03f47f88729004a043c07240df8002026c05480df059a0422052c129213a029405680ab09b6424c05484291e0a396c07e80c72146048c21f844321420e6c07b9001025e04ac2e4412f800202ac052824504aa092c83290910392012c16d823a825302b405580a908523c1472d80c7214604a480092fd025704fc7ba4129815202ac05684291e0a031c8518447014a136c8498e5b0136041441887350f62170400581b9024f1514094410580021b3436486cf0156091412581048137031c85185010136427472d88e10e521ee43af81268253078485041278a3a427a04dc0c72146026c2408128820b0cdc84840e59cb603f478780651e0a03145b1409b8a02000406390a30152026c28e8521213e3f1472d8e8d0eba1e749e790008137426c05280ad0156026c81484db212609e428080fd0a3a148484f8fc502de07ea04dce5b018e428c28e80e5213d00e609283c48003026c7828039213e000472d802f020a029405680ab2052136c849812381fa3c3c395873704ae20c2087c6030029041621f809b1e0a031c8518001088642842ad8c53084100be7828e5b018e428c24080fd005e039439c87670ee61f74087909d020a12b44cf843f0886047e8008f212141041606390a30b62002c2a28105088642842af9001027605840c78343023d043e0a492fc813703f472d809b0203018401b8f748137000401c909f01361ca2072c5010a4213447e2409b818640a40629093018e026c85140cd8c06085a04dc48100aa03f4a498063869e0ddc7f8838511f900fe06190291cb6031c851909f0902015407e80ad015600ec84a80610c1e1ca4399872d0f621f8401f86970e1e1a5484d864702ca09f446690910cb2428201fc0c721461ee43af8501018640a406290930902015407e8ef7096642842d881b9200201a47f894928073000405690a70a3a084c9db4001815a0004006909f214e035c2918519007d003605480ab015a031c85190a50b6640a42148f05007242840068039214202a405580ad018e428c2d9902908523c14064909300c6091412a824b024e4192031c0a9015602b406390a30b6640a42148f051cb600d402780c92126120c07e88310e721cfc902872d0fc204bc4338025095e1a5c14d87810b121d7c1f9909d0c1e026a01cc0c7214616cc81480c9212602a405580ad08523c1472d848301fa0e54221803917fe1ce439a92050f623acc2c2841c8073031c851844301fa02ac122825504964194848934f0c8e107c3e687b10e5a1f6443382a1095d000606390a3214a120c07e8063213e000478280392052032472d9093006a02148508443020e2df414b92a0810b396c01a80c92126031c851848301fa003425692a10fb6085c39b8831048a092c093400d8192424c72d80c72146120c07e80ad087e111c042909d21220e6c21b8647019a00343c840cd849609d41cd8055045e4efc0da90650c1a0334447816d02e2400406e8fc4819b1cb41ac812e819700bc72d40398072396a042c43f088e0cbc1cd909c8073059c06390a3090603f4056802f0fba200c256843f0886111c850909d1e3e515a017c0fd001b1cb4787400180c6427c852800121420e540619029018a424c72d8055018e428c85280fd005e003484e402f890600ec068844125421f743ed8215043a1edc3e58275078a0394466400da14201b4061902902ce03148498e5b00aa031c85180fd015a02ac006909104ea1c843d2860f0d2e1a549458014801b012485080c32052031484980c721460034012825d0552180c85340259cb6085c01c9064801b059c02a80c72146120c07e87290e5e1ccc04c87750fc2032c2594001818640a40b380c52126015406390a3090603f400087290e661cb43dc87e1111e00942569091071e10fc1974001818640a40b380c52126015406390a3090603f400084ad096610fc34b90a7005e424413a888f001a4814012402f865e048c1f3400d818a424c02a80ad001a0e443a1909d0f1e0124066402581fa031c85180c52126120c256843f18a612cc34b80c32052059c72d80ad01520fbc41a85010a16183c7e283e72122) (ReplayFast.packedGroup 6 0x7401ad17f213d007620384810386142c3b087c125b500467ba805b1e0a00448bf909f003a00140a2813f2052400472d81a701da1ca40858fc5017e082c852401d80b63c14008917f003900967ba817702fa009481440179efa0182002d0a7000a424c72d80ab00d6012c7ba80ad01aa40040698fc50c06005c2e48245049604b200bc04b00e2069c04083990bda10049dd84fb020500167ba80ad01a63f1405580170166091400281a701020e645ec83fc800b396c0558f75015a0354800807101a63f14851803d00024bec21f844321420e6c07b90a5006a0014814406b802e01ac05080b39cb63dd405680d31f8a035480080ab002e01dc2e481a701020e6420083fd2776042c37780b3062e03cc1c040a1848a01dc000806b05020282056d0a31eea00f472d80ad214249349ef40ad9cb602ac8518f75007a01dc008917f213e48ec07740aba146427497e8e5a810719f49dc40178d2e428c7ba803d1cb64bf484e80171e1e4bec3948733087e110c3b187e1214201d4008917f213e120425985b1015642940dc8f1d200215144308083205102ae42f80bf013640a200bd0a31cb64bf484e8697034e005c1cc92c9214e42843e890a527be110c39c873f0eb61f8425885b100fa0c3c31b839905ae150a03ecf750a0214947c38fc480d7396c8329093042e046a02dc00108ba01d41cd80b5282d00462808f750022005c7b28525214a3f140b88e4f0eba1cbc08940118022428c00ec48b08a2024c31090288023396c00e909f09023dd401e850100c21ca43dc83ef0022016c7e28521214a00d40359028806b3dd40a285b3006901ae280909f003a3dd401e806109021ca43dc83ef0022026c02dce8d0eba01d47ba80011ee2070c84d83e12149007624f81a6802f3d94852805b0736124c8c3939b22fe00040359169112a2e042a285e301d2005c85184110982229429883d4802f14047ba8001090614947e2801d0b66129400b90291e0a053499c406ba2fe1404249843f08a211748518f050906005c0408fc4802f019c7ba800101a605c43dd8e4f04e61d6400b87370a0a40a202dce5b1eca45fc2808f75006e400402d843f08a211740408f051f8a04fc035807c80b74e6c1cd849322fe50242f1800122d2165412f93a1257a0f5c1ea87052146012c78388dd004e18cc02d40839eea04fc06a87290e561d8c39b80830239029e7ba9001027e396c84e92fd2146122c31040839eea04fc000816d02d6429484d84950a0e12d404140939cb6029c84f848b1eea000405587290e5e1ee43ba80ad026e0514782808f1d5a20fc049801f0abe427445a8437214a02241c880bf07de3f14280817d263e4eec30a823706d502b62458001098216c42df819102ce4292055cf75006e122c000805d00c222d4261839b214e0d643598216814f3dd480080d50272058472d803701561dcc3b8872d0eca018408e80a7116902ae7ba900102c204e42458001032216c426040a98a0a3c12053c54522c500be157802e814b10fc22183d700923c1204ecf75030a05ec0c08fc52052400409c84c4805f42742d890a31cb600bc042c8e124ae034201acf0f006a1cbc85287750ab1020e84887972125020629281a680ff05a43ab87630f9247bc9ec827306a60ba41928373213500d601a8f0f0e561cbc39b877500fa4f7c4cf843f023d01ae99a879c80cb0f8484d40639e46480c3cc40418c724dda01fc6430c821acc066402fa2fe4282016c255005900a695d90a6801f0dd438380490002480c2379065282e4eb41309093042e1e54848400d88be1c1a002c287092e49ea000c02f1e0a396c02780c521260014852800f2052059c06390a30b660034241800101fa02a40209091007e091412e821700ca00a4394872f0e66426c3ba87e1019e065442f9001053a08b2020c04f02ce16cc241806b04ea258c44787a50eea1cb40ca82a500c900fe0178f051cb6013c0629093000a4294007902902ce031c85185b30906000436686c90d9e02ac0e9823b066e0cc4800909b00d20ddc78c402f9eea031c8518005214a003c81485b3090603f401e8145008242740178e3500f900be00680c7214602b421f844328ae4282007c005214a000405680a9015610a40648f0521263dd40078767005e09141258105212240040b681d3047604fc06a92a2805f003c39c80a9015602b42148f051cb600d400680c721464b445ff807f213a428421f9456801f02a405580ad0852032c782400d8a8a00340079001005e04ac782402f8a8a003c800800d01860204814400f8002003409b80a6801b031c8518005214a120c07e802f1e0a00fc81480c91cb6424c007800d02163f140418f2b00c64002041c035009e019c3b387690e5a1cec3a38867052e01ea031c0c92126396c07e81050b910036002800d213e4294000816d02e205cc8008fc521360c049de400f807e40a4064802f1e0a00148528063013a003c083909f010a4282031c0c7214603f400290a5090600bc782803f2052396c06490930106010484e858d00c6026e0858fc4810700d44018801100a1cb439b87df10ce01ec15084b280c7001485280ad0a02142c99d909e8083111c71a8040807f00148528167018e428c2d98191000a42940b380c7214616cc241876f00771ffc2c7402f818e428c00290a50906000407e80c50186)) (q (ReplayFast.packedGroup 6 0x18439487b112c2151472b400f9f8a003c851843f000a40a42e584bf0d4e429a007c43f001a4284002902908861104782909d00921e9c0fa813702a640040b48f7501a6427c0029029001a428400787590eb61d94073811d04e61524852817b093a10a2007c169093e3dd4069800d2142427c2428055000a40a403681c3214a05ec72d81a7006e0184007807f0e510016000801102ce004c85180050b663c1400d909d003a10fc99c813703221dcc015801321460014782801b213a000400e843f26720124048800d21420e6405283d90afa4caa00ec1170022004c85185b3001a4284243816700da3dd400e81472559007600980051e0a006c84e804900de00747e2801f005200ae00981a70e5a3dd470b8e5a80530e6494f8de30dda18b42948624803f004c0028f0500364274024806f0022428c2d981670b0600348508f7500021dcc3ee8191032a45d409b8139053a023435790012126096c13180dd10d600cc0eb8562803b09cc0098011214616cc0b38001003a424c0148697003e1d6c3b992010329007e7ba80d30036427400f801080533dd4069801b213a004c00890a30b6600348508487005100767ba80d3003642740088013214616cc00690a1090e0074014c4b10fba1d6c00fc8e303861404157909e803b3dd4069801b213a004400990a30b66059c14e90a7032a090c3b9909f0eb6070a00dc0130022428c2d9800d003a4282009c01300364274008800d21423dd400f8f05088a141439a81170131007e00d801f213e22d4014401f802600348508011090e059c0368001003e149403e8fc50eba01443a3402980263dd400d909d008a00440b3800d2142039c396802e803f458400f848d00524bc42468029257a165c047402988d603fc9cb40139cb600a4280801b002622d4012d0a7091a188c2014013803600a42808273213a00440c480010026427c246916100560304012811080273dd402280610e5209cc00690a1090e000484a80bf0c1e3f1401a9093004a124435580130029009600690a102fa3b7c01240299eea006c84e8045001a42840148fc51cb600e484f88b5002d00e624685250806188c8534035800209e413a909b212201cc94740299eea238c72d875d0e5e1d6c3b982731eea006c84e80450022059c000806100ba22d4853848d0d4e131c2d8819506ea0a64928909280370624088801b001a4284008848702ce01b47ba8e5b009e00dc01a900102fa429c01c803b213e15141ca886b026a00a419e92ad01ce16c42c2920507ea183c01f871b097e4aec31c82208077396c85380352002013c00d800d21420044243816700da00e484f803b255a1d0c2d887cb12c210fc35384be807705f4014c071000200a201cc52503c500d672d8f75006e013c00d800d21420044243816700da00042a4851b10c21da43b1873b0e8e1dbc139818f06ea0a6484992511162018c122807b1e0900a613984910181006e7ba8137028a20fc7824011a14a004400d81a70036429400888b5214a123c2df80010982131c2318028803742947ba80010036396c01b80610e561cdc01a848f0b7e130421f8467015100d67ba90a51cb600dc03087290ec61d5c00690a10022427c242805500da001478280391f8a034c0b180fb0f9200d40c081872002426c1a9928c807342940028f0500de004484f8f751cb600dc03087290002061401a816500c900d6037800d2142121402a806d00021f24139849d018100167ba8145000900be0308e5a803700348508011213e0e5484e802f00361cac3c28e5a805f427400690a10b6216fc851801d810a396a00dc7b51eea011400690a10002006c851848f098210fc01c401b8f6a110401c401183120004008851d005e4ee4000801121464b2484e801b010e007200dc51d2592150c4bc801a803b396c2068014803714b40884011893216fc04184c6801b016c0068f05003a40a47ba8145000a004484e8045012610fc72d88b525f5003600d84610019006e00e9029002242747ba8001007a428c01a80bd08fa1254852806702ce16cc0c881370272023c8008e5b0036238401d8130806b00f4851801d2052004484e8f7500ee00d4280851d0a42427c7e28481080e4b6c8c288e2806b00d472d803d214601ac03b801d20523dd403485b1037221348004069807a428c008909d11c21cbc3ba848100aa01dc00e902900ea3dd4000809d018209cc03490010abe022c21c406980d2058409c92ac80ef0074814803d2146004484e8001214a120c0b385b300ce064409b808f1cb6007c470843500771ca42a2803a80cf004484e87730e5a019a035c011213a101c01a403d803a40a40498fbd273619d47bc401d803a3c1401e848b08ae188201ed0a3007a00d404d8481007a01ac008909d1cb6238439487570e5a013c00081c3214a17040dc81c5200209cc0348169240d01ae7ba80d3013500f6008909d007a1ca4033c8e11cb500f62808011213a1ee43ab875f213e147403e90a4803b007403b803d00b70e840de90a6807b396c2808011213a3dd484f88b501da1ca43dc875725b6027c0448e4f02190076008801d22fe22d200ec0111eea0074800813f1cb6427402292fb087e029a00ec0671eea042c7e280d3041642940b8801d0bd209cc8bf909f0112142c3dd401d82163f1410590a51eea034c008909d2146) (q (ReplayFast.packedGroup 5 0x1e2000c97700010036190810b00b20c52000c005004e000c190801b000200840438023160200345c54023800a000c19085390032009c00082bd0042021c9fc801b01ea00cc5dc8023006100ce1908027001a0c8400c91b9010e336c1a18c6e80630a7c86b402397f20fac5f040218002000c00280f5004e006429c853f0042008c019803116c100ce1a48b6a806313341a48b8712b62e32011c00500060c849bb86870c7d00866558cb9165a017c66b400180060c8400280f500324ddc29c853f0002333c6558cb9099a008431f8cd70d0e256c66f4021864207b40438c9b0046336a000c0030642126c00191b900020082007c111005e1b3c366800e805f0b8c08882d30d590086002801913c5000600183210a721b848db915b0d9e1b34169800102221ab4007400180060c84370853f07aa001425f91b905ce006400d80f5004e14e40c4819906ae160c24e85af28f202dc0108043000100862db8343101a31ac4738c48802f005c07a82a11c9900764a880e08037000c23a937680131b84010400580060c840018539000900060008290800b001409092dd00064ddc31c83d511ca4fe40184005809a000c37093770c72006c002800900320f8a00dc02f093e000c00d80b90006239400e400980062394004801d8a724fe2004c4f100064ddc31c88e50dc200c400886a9003a3bf410b80470011007600186e126ee18e400286a90cee0f5402b93eb116e014c0a14011859a4fac18a4009800613c4370801926ee18e4018800507aa19a4017849f11ca006c33b868301b625dc2788011000602c41ea8033001240843568712801337d4001811101760c2476d842911e22d5c04b80951bc20c0c3a78009003a08fc731403394ee29e42868a748063000c017849f0172006a017c00326ee1a9c00340018002086c7444005859e460c08a839f000900ae05d81b2804f0064552802715d60c848d88343151d00a62bf8157022214e49dd4025806203c200fc04b02bd007602581ba802f00540018321002e00645499183068629fa00bc019002e2a4a00dc0410029005e0f580a2802739dc3808e84802314e4001400f8e221384368400d83fa0002002c1af12a1000672d800f000a40a40008011213a003420690a7214612342e59440801b004c852800d1eea396c007807d0eba1cbc70b4013801a1474007400d801a428c012800e801b00348508011213a0e4c72d840d08820494a3540118232003e00290290216427c00690a11eea396c01b800f002e00140099028801f396c0078fc5213e001481485010a1642940088013834e108c8534011800a40a42e0817b1eea00dc00690a1213e) (ReplayFast.packedGroup 4 0x11c000818900060c8429c86e112ee003c8db400180060c8429f800112ee46e40038009000a00a401783d500210016002800306424ddc004863f000225dc00c91b90a721b840cc819f06ae12748bb8fab04dd0026003800300020c84173853926ee001404392690c064fe415840078002000c19082e7026e00649bb8005002a49a430181eb0c0212fc15e80170e0e001c81c90d50026054c97e8f168003000c1908019000200549bb80090c06460c0db400980060c840008015010e001400c85390dc225bc15e8017207202ec20c8307036200348d880e1001207bc005401180060c8400c853926ee0014370835701ae060c0d5400b80060c8429c93770032035c00286e1010e17ec0758025049100060008003064200649bb86e10a7e00140108023003a02ec0858849031600ac8d880070956129c0058357001a18d4008400b80060c8429c93770dc214fc005870f16ea006c0138303003e0382013c0f9042e2ada011c24326ed007601080030642006429c93770dc214fc002802300220f5400e839f059e10ac0578900804700641908603203e240425f874d08ce10fc81c8e371dde0874016402180060c8400c8539000a00849fc8079031602e2010c003064200649bb80050042062c31180b88043000c19093770c46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35561 : (runProg 6 (evenMask 217) (s35561,get4 s35561 0) p35561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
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
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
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
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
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
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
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
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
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
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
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
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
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
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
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
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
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
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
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
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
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
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35561 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R Z7322 u28 28),(R u1 Z4 1)⟩,⟨Z930,(R Z4993 u100 100),Z930,Z930⟩,⟨(R Z1815 u100 100),Z5506,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2599,(R (R Z6745 u68 68) u74 74),Z2599,Z2599⟩⟩,⟨⟨Z287,Z4056,Z7532,Z287⟩,⟨(R u71 Z1158 71),(R Z5104 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),(R Z5591 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z2858 119),(R Z6834 u68 68),(R u119 Z2858 119),(R u119 Z2858 119)⟩⟩,⟨⟨Z519,Z4426,(R Z7745 u28 28),Z519⟩,⟨Z1379,Z5219,Z1379,Z1379⟩,⟨Z2189,(R Z5669 u100 100),Z2189,Z2189⟩,⟨(R u108 Z3117 108),Z6952,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z746 71),Z4711,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,Z5296,Z1640,Z1640⟩,⟨Z2396,Z5781,Z2396,Z2396⟩,⟨Z3498,(R Z7111 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3783,Z7402,(R u65 Z25 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5013,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1895,(R Z5525 u100 100),Z1895,Z1895⟩,⟨(R u119 Z2644 119),(R Z6766 u68 68),(R u119 Z2644 119),(R u119 Z2644 119)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4138 u84 84),(R Z7591 u28 28),(R u7 Z316 7)⟩,⟨Z1195,(R Z5122 u84 84),Z1195,Z1195⟩,⟨Z2035,Z5609,Z2035,Z2035⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6856 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z625,(R Z4474 u100 100),(R Z7789 u52 52),Z625⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5238,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u108 Z2222 108),(R Z5689 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3328,Z6989,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z796 76),Z4924,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1698 65),Z5425,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2435 127),Z5819,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3574,(R Z7152 u74 74),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R Z7442 u52 52),(R u1 Z42 1)⟩,⟨Z1074,Z5032,Z1074,Z1074⟩,⟨Z1925,Z5544,Z1925,Z1925⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6788 u68 68),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z333 71),Z4210,(R Z7633 u28 28),(R u71 Z333 71)⟩,⟨Z1232,(R Z5151 u84 84),Z1232,Z1232⟩,⟨(R Z2078 u100 100),Z5627,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2947 57),(R Z6886 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4526,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z1499 u125 125),(R Z5255 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5721,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3382,(R Z7020 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z825 1),Z4956,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1731,(R Z5445 u100 100),Z1731,Z1731⟩,⟨(R u108 Z2487 108),Z5855,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3651,Z7208,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3875,Z7474,(R (R Z163 u8 8) u12 12)⟩,⟨Z1112,(R Z5060 u84 84),Z1112,Z1112⟩,⟨Z1960,Z5566,Z1960,Z1960⟩,⟨(R u126 Z2803 126),(R Z6811 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4354,(R Z7703 u52 52),(R u65 Z428 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5176 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2117 121),Z5648,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6919,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z707 7),Z4630,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1583 127),Z5274,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2339,Z5748,Z2339,Z2339⟩,⟨Z3430,(R Z7074 u74 74),Z3430,Z3430⟩⟩,⟨⟨Z887,Z4975,Z887,Z887⟩,⟨Z1765,Z5478,Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R Z6724 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,Z7266,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R Z7357 u28 28),(R u1 Z12 1)⟩,⟨Z940,(R Z4997 u100 100),Z940,Z940⟩,⟨Z1822,Z5512,Z1822,Z1822⟩,⟨(R Z2608 u122 122),(R Z6750 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z291,(R Z4076 u100 100),Z7547,Z291⟩,⟨(R u71 Z1167 71),(R Z5108 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),(R Z5595 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u119 Z2863 119),(R (R Z6840 u28 28) u68 68),(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z545,Z4438,(R Z7751 u28 28),Z545⟩,⟨Z1390,Z5225,Z1390,Z1390⟩,⟨Z2206,(R Z5674 u100 100),Z2206,Z2206⟩,⟨(R u127 (R u119 Z3254 119) 127),Z6964,(R u127 (R u119 Z3254 119) 127),(R u127 (R u119 Z3254 119) 127)⟩⟩,⟨⟨Z758,(R Z4904 u84 84),Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),Z5301,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2408,Z5790,Z2408,Z2408⟩,⟨Z3512,(R Z7123 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3789,(R Z7413 u28 28),(R u65 Z29 65)⟩,⟨Z1028,Z5017,Z1028,Z1028⟩,⟨Z1900,(R Z5529 u100 100),Z1900,Z1900⟩,⟨Z2648,(R Z6773 u68 68),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z320 71),(R Z4154 u84 84),Z7605,(R u71 Z320 71)⟩,⟨(R Z1205 u8 8),(R (R Z5127 u84 84) u100 100),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2044,Z5613,Z2044,Z2044⟩,⟨(R u119 Z2911 119),(R (R Z6861 u52 52) u68 68),(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z632,(R Z4478 u100 100),(R Z7806 u52 52),Z632⟩,⟨(R u30 Z1453 30),Z5242,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2230,(R Z5695 u100 100),Z2230,Z2230⟩,⟨Z3351,(R Z6994 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z800,Z4928,Z800,Z800⟩,⟨(R u65 Z1704 65),Z5432,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2441 127),Z5825,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3611,(R Z7158 u74 74),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3840,(R Z7448 u28 28),(R u65 Z68 65)⟩,⟨(R u30 Z1078 30),Z5038,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5548,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2738,(R (R Z6796 u28 28) u68 68),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z368 71),Z4222,(R (R Z7650 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z5159 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2082 u100 100),Z5632,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u121 Z2957 121),(R Z6890 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4566,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5260,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2310,Z5728,Z2310,Z2310⟩,⟨Z3388,(R Z7045 u74 74),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),Z4960,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1744,(R Z5452 u100 100),Z1744,Z1744⟩,⟨Z2495,Z5863,Z2495,Z2495⟩,⟨Z3661,Z7220,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3915,Z7496,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z5064 u84 84),Z1121,Z1121⟩,⟨Z1965,Z5573,Z1965,Z1965⟩,⟨(R u126 Z2812 126),(R (R Z6816 u52 52) u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z447,Z4364,Z7709,Z447⟩,⟨Z1341,(R Z5188 u84 84),Z1341,Z1341⟩,⟨(R u121 Z2125 121),(R Z5655 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z6932,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4658,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1589 127),Z5281,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2346 u125 125),Z5759,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3446,(R Z7082 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u90 Z907 90),Z4980,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1771,Z5488,Z1771,Z1771⟩,⟨(R u121 Z2550 121),(R (R Z6729 u52 52) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3712,Z7272,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R Z7375 u52 52),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),Z5002,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5516,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2629,(R Z6755 u68 68),Z2629,Z2629⟩⟩,⟨⟨Z296,Z4094,(R Z7568 u28 28),Z296⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5113 u84 84),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5600,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u127 (R u119 Z2868 119) 127),(R (R Z6845 u28 28) u68 68),(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨(R u76 (R (R Z593 u68 68) u74 74) 76),Z4453,(R Z7760 u28 28),(R u76 (R (R Z593 u68 68) u74 74) 76)⟩,⟨(R u90 Z1421 90),Z5229,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2210 u44 44),(R Z5680 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z6969 u52 52),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z4911 u84 84),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u1 Z1663 1),Z5310,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2426 u63 63),Z5803,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3521,(R (R Z7132 u28 28) u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,Z7418,(R u65 Z33 65)⟩,⟨Z1049,Z5022,Z1049,Z1049⟩,⟨Z1908,Z5534,Z1908,Z1908⟩,⟨Z2663,(R Z6780 u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z325 71),(R Z4170 u84 84),Z7613,(R u71 Z325 71)⟩,⟨Z1217,(R (R Z5134 u84 84) u100 100),Z1217,Z1217⟩,⟨(R Z2054 u8 8),Z5618,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2920,(R (R Z6867 u52 52) u68 68),Z2920,Z2920⟩⟩,⟨⟨Z647,(R Z4490 u100 100),(R Z7825 u52 52),Z647⟩,⟨Z1484,(R Z5247 u100 100),Z1484,Z1484⟩,⟨(R u108 Z2269 108),(R Z5700 u100 100),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3357,Z7002,Z3357,Z3357⟩⟩,⟨⟨Z804,Z4932,Z804,Z804⟩,⟨Z1714,Z5436,Z1714,Z1714⟩,⟨Z2454,Z5835,Z2454,Z2454⟩,⟨Z3620,(R (R Z7170 u52 52) u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R Z7459 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u30 Z1084 30),Z5044,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1951,Z5555,Z1951,Z1951⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6801 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4246,(R Z7680 u52 52),Z387⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5166 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2091 57),Z5636,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6894 u74 74),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z687,Z4578,Z687,Z687⟩,⟨Z1554,Z5265,Z1554,Z1554⟩,⟨(R (R Z2319 u46 46) u61 61),Z5734,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,(R Z7055 u74 74),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z853 65),(R Z4967 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1757,Z5460,Z1757,Z1757⟩,⟨(R u57 Z2509 57),(R (R Z6713 u68 68) u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,Z7241,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3935,Z7514,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5069 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1971,Z5579,Z1971,Z1971⟩,⟨(R u126 Z2818 126),(R Z6822 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4380,(R Z7716 u52 52),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1363 u28 28),(R Z5210 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,(R Z5660 u100 100),Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z6938,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4676,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1595 127),Z5286,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2382 126),Z5768,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3470,(R Z7092 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R Z913 u84 84),Z4984,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1788,Z5495,Z1788,Z1788⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6735 u68 68) u74 74),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3719,Z7278,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7398,(R u65 Z20 65)⟩,⟨Z973,Z5007,Z973,Z973⟩,⟨Z1883,(R Z5521 u100 100),Z1883,Z1883⟩,⟨(R Z2637 u52 52),(R Z6759 u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4116,(R Z7586 u52 52),(R u7 Z309 7)⟩,⟨Z1187,(R Z5118 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2021 71),Z5604,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z6850 u68 68),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z618,Z4464,Z7773,Z618⟩,⟨Z1427,Z5233,Z1427,Z1427⟩,⟨(R u108 Z2217 108),(R Z5684 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3321,Z6984,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z785 76),(R Z4917 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1689 65),Z5421,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2430 127),Z5811,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3547,(R Z7145 u74 74),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3828,(R Z7434 u28 28),(R u1 Z38 1)⟩,⟨Z1067,Z5026,Z1067,Z1067⟩,⟨Z1921,Z5539,Z1921,Z1921⟩,⟨Z2703,(R Z6784 u68 68),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z329 71),(R Z4184 u84 84),(R Z7621 u52 52),(R u71 Z329 71)⟩,⟨Z1228,(R Z5142 u84 84),Z1228,Z1228⟩,⟨Z2070,Z5622,Z2070,Z2070⟩,⟨(R u57 Z2940 57),(R (R Z6876 u52 52) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z653,(R Z4500 u100 100),(R Z7846 u52 52),Z653⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5251 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5710,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3375,Z7011,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4952,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1723,Z5440,Z1723,Z1723⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5845,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3642,Z7194,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R Z7466 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,Z5051,Z1103,Z1103⟩,⟨Z1955,Z5560,Z1955,Z1955⟩,⟨(R u119 Z2761 119),(R Z6807 u68 68),(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨(R u1 Z398 1),Z4334,(R Z7692 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5172 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),Z5641,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3022 57),(R (R Z6899 u52 52) u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4612,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1579 u63 63),Z5270,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2330,Z5740,Z2330,Z2330⟩,⟨Z3424,(R Z7063 u74 74),Z3424,Z3424⟩⟩,⟨⟨Z864,Z4971,Z864,Z864⟩,⟨(R Z1761 u100 100),Z5474,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2524 57),(R Z6718 u68 68),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3689,(R Z7250 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z267,Z3955,(R Z7523 u28 28),Z267⟩,⟨(R u7 Z1137 7),(R Z5097 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,(R Z5587 u100 100),Z1975,Z1975⟩,⟨(R u119 Z2854 119),(R Z6830 u68 68),(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨Z512,Z4416,(R Z7736 u28 28),Z512⟩,⟨Z1369,Z5214,Z1369,Z1369⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5665 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6943,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z739 71),Z4702,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u30 Z1620 30),Z5290,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2390 126),Z5775,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R Z7100 u74 74),Z3475,Z3475⟩⟩,⟨⟨Z922,Z4988,Z922,Z922⟩,⟨Z1805,Z5500,Z1805,Z1805⟩,⟨Z2589,(R (R Z6740 u68 68) u74 74),Z2589,Z2589⟩,⟨Z3737,(R Z7297 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,Z7325,(R u1 Z5 1)⟩,⟨Z932,(R Z4994 u100 100),Z932,Z932⟩,⟨(R Z1816 u100 100),(R Z5509 u100 100),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2602,(R (R (R Z6746 u52 52) u68 68) u74 74),Z2602,Z2602⟩⟩,⟨⟨Z288,Z4064,Z7539,Z288⟩,⟨(R u71 Z1161 71),(R Z5105 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),(R Z5592 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u119 Z2859 119) 127),(R Z6836 u68 68),(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨(R u76 Z522 76),Z4430,(R (R Z7746 u28 28) u52 52),(R u76 Z522 76)⟩,⟨Z1384,Z5222,Z1384,Z1384⟩,⟨Z2200,(R Z5670 u100 100),Z2200,Z2200⟩,⟨(R (R Z3119 u122 122) u128 128),Z6954,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z748 71),Z4714,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5298,Z1649,Z1649⟩,⟨Z2401,Z5783,Z2401,Z2401⟩,⟨Z3501,(R Z7120 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,Z7404,(R u65 Z26 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5014,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1897,(R Z5526 u100 100),Z1897,Z1897⟩,⟨(R u119 Z2645 119),(R (R Z6769 u28 28) u68 68),(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4142 u84 84) u100 100),(R Z7592 u28 28),(R (R u7 Z317 7) u8 8)⟩,⟨Z1197,(R Z5123 u84 84),Z1197,Z1197⟩,⟨Z2036,Z5610,Z2036,Z2036⟩,⟨(R u119 Z2905 119),(R Z6857 u68 68),(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z628,(R Z4475 u100 100),Z7800,Z628⟩,⟨(R u76 Z1439 76),Z5239,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 Z2223 108),(R Z5691 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3335,(R Z6990 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z797 76),(R Z4925 u100 100),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1700 65),Z5427,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2437 127),Z5821,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3579,(R Z7153 u74 74),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R Z7444 u28 28),(R u1 Z43 1)⟩,⟨Z1075,Z5034,Z1075,Z1075⟩,⟨Z1928,Z5545,Z1928,Z1928⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6790 u68 68),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z362 71),Z4212,Z7636,(R u71 Z362 71)⟩,⟨(R Z1233 u84 84),(R Z5153 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2079 u100 100),Z5628,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6887 u74 74),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u30 Z660 30),Z4530,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5256 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5722,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3384,Z7028,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z827 1),Z4957,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1732,(R Z5446 u100 100),Z1732,Z1732⟩,⟨Z2489,Z5857,Z2489,Z2489⟩,⟨Z3653,Z7210,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3881,(R Z7481 u52 52),(R Z164 u8 8)⟩,⟨Z1114,(R (R Z5061 u84 84) u100 100),Z1114,Z1114⟩,⟨Z1961,Z5567,Z1961,Z1961⟩,⟨(R u126 Z2806 126),(R Z6812 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4356,Z7705,(R u65 Z430 65)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R Z5181 u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2119 121),Z5650,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z6922 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4638,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1585,Z5275,Z1585,Z1585⟩,⟨(R Z2342 u125 125),Z5750,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3441,(R Z7075 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R Z888 u26 26),Z4976,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1767,Z5479,Z1767,Z1767⟩,⟨(R u121 Z2544 121),(R Z6725 u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3707,Z7267,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R (R Z7360 u28 28) u52 52),(R u1 Z13 1)⟩,⟨Z943,(R Z4998 u100 100),Z943,Z943⟩,⟨Z1825,Z5513,Z1825,Z1825⟩,⟨(R Z2611 u122 122),(R Z6751 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z293,Z4082,Z7549,Z293⟩,⟨(R u71 Z1169 71),(R Z5109 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R Z5596 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u119 Z2864 119),(R (R Z6841 u28 28) u68 68),(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z4440,(R (R Z7752 u28 28) u52 52),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1391,Z5226,Z1391,Z1391⟩,⟨Z2207,(R Z5676 u100 100),Z2207,Z2207⟩,⟨(R u127 (R u119 Z3255 119) 127),Z6965,(R u127 (R u119 Z3255 119) 127),(R u127 (R u119 Z3255 119) 127)⟩⟩,⟨⟨Z761,(R Z4907 u84 84),Z761,Z761⟩,⟨(R (R Z1656 u94 94) u128 128),Z5304,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2412,Z5793,Z2412,Z2412⟩,⟨Z3515,(R (R Z7126 u52 52) u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3801,Z7415,(R u65 Z30 65)⟩,⟨Z1032,Z5018,Z1032,Z1032⟩,⟨Z1902,(R Z5530 u100 100),Z1902,Z1902⟩,⟨Z2649,(R Z6774 u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z321 71),(R Z4162 u84 84),Z7607,(R u71 Z321 71)⟩,⟨(R Z1206 u8 8),(R (R Z5128 u84 84) u100 100),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2047,Z5614,Z2047,Z2047⟩,⟨(R u119 Z2914 119),(R Z6863 u68 68),(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z635,(R Z4480 u100 100),Z7809,Z635⟩,⟨(R u30 Z1455 30),Z5243,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2232,(R Z5696 u100 100),Z2232,Z2232⟩,⟨Z3352,(R Z6995 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z801 76),Z4929,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1706,Z5433,Z1706,Z1706⟩,⟨(R u127 Z2444 127),Z5830,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3613,(R Z7160 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3841,(R (R Z7451 u28 28) u52 52),(R u65 Z71 65)⟩,⟨Z1079,Z5040,Z1079,Z1079⟩,⟨(R (R Z1948 u46 46) u54 54),Z5549,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6797 u68 68),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4224,(R Z7665 u52 52),(R u71 Z369 71)⟩,⟨(R u57 Z1250 57),(R Z5161 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2083,Z5633,Z2083,Z2083⟩,⟨(R u121 Z2961 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4568,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5261,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2313,Z5729,Z2313,Z2313⟩,⟨Z3390,(R Z7046 u74 74),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z847 65),Z4962,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1746,Z5454,Z1746,Z1746⟩,⟨(R u108 Z2498 108),Z5864,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3663,Z7222,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3923,(R Z7499 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5065 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1966,Z5574,Z1966,Z1966⟩,⟨(R u126 Z2813 126),(R Z6818 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z458,Z4372,(R Z7710 u52 52),Z458⟩,⟨Z1355,(R Z5190 u84 84),Z1355,Z1355⟩,⟨(R u121 Z2126 121),(R Z5657 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z6933,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4662,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,Z5282,Z1590,Z1590⟩,⟨(R Z2347 u125 125),Z5762,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3447,(R Z7084 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u90 Z908 90),Z4981,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1773,Z5490,Z1773,Z1773⟩,⟨(R u121 Z2551 121),(R (R Z6731 u68 68) u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3713,Z7273,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,Z7378,(R u1 Z17 1)⟩,⟨(R Z968 u84 84),Z5003,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5517,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2633,(R Z6756 u68 68),Z2633,Z2633⟩⟩,⟨⟨Z297,Z4098,(R Z7578 u28 28),Z297⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5115 u84 84) u100 100),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u71 Z2016 71),Z5601,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u119 Z2869 119) 127),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z599,Z4454,(R (R Z7761 u28 28) u52 52),Z599⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5230,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R Z2212 u44 44),(R Z5681 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3317,(R Z6972 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z782 u8 8),(R Z4912 u84 84),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u1 Z1666 1),Z5418,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2427 u63 63),Z5805,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3524,(R (R (R Z7135 u28 28) u52 52) u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R Z7421 u52 52),(R u65 Z34 65)⟩,⟨Z1051,Z5023,Z1051,Z1051⟩,⟨Z1914,Z5535,Z1914,Z1914⟩,⟨Z2693,(R Z6781 u68 68),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z326 71),(R Z4178 u84 84),Z7615,(R u71 Z326 71)⟩,⟨Z1222,(R (R Z5136 u84 84) u100 100),Z1222,Z1222⟩,⟨(R Z2055 u8 8),Z5619,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2923,(R Z6869 u68 68),Z2923,Z2923⟩⟩,⟨⟨Z650,(R Z4492 u100 100),(R Z7830 u52 52),Z650⟩,⟨Z1485,(R Z5248 u100 100),Z1485,Z1485⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5702 u100 100),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3359,Z7004,Z3359,Z3359⟩⟩,⟨⟨Z808,Z4933,Z808,Z808⟩,⟨Z1715,Z5437,Z1715,Z1715⟩,⟨Z2463,Z5839,Z2463,Z2463⟩,⟨Z3627,Z7180,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,Z7461,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1087 30),Z5045,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1952,Z5556,Z1952,Z1952⟩,⟨(R u119 Z2748 119),(R Z6803 u68 68),(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨(R u1 Z389 1),Z4248,(R Z7688 u28 28),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5167 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2093 57),Z5638,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3018,(R Z6895 u74 74),Z3018,Z3018⟩⟩,⟨⟨Z693,Z4590,Z693,Z693⟩,⟨Z1564,Z5266,Z1564,Z1564⟩,⟨(R (R Z2320 u46 46) u61 61),Z5736,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,(R (R Z7058 u28 28) u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z854 65),Z4968,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1758,Z5464,Z1758,Z1758⟩,⟨(R u57 Z2512 57),(R Z6714 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,Z7243,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3939,Z7515,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨Z1972,Z5581,Z1972,Z1972⟩,⟨Z2821,(R Z6823 u68 68),Z2821,Z2821⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4396,Z7720,(R (R Z466 u12 12) u26 26)⟩,⟨(R Z1364 u28 28),Z5211,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2145,(R Z5661 u100 100),Z2145,Z2145⟩,⟨Z3071,Z6939,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),Z4682,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1600,Z5287,Z1600,Z1600⟩,⟨(R u126 Z2384 126),Z5770,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3471,(R Z7096 u74 74),Z3471,Z3471⟩⟩,⟨⟨Z917,Z4985,Z917,Z917⟩,⟨Z1790,Z5496,Z1790,Z1790⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6737 u68 68) u74 74),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3722,(R Z7285 u52 52),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,Z7399,(R u65 Z21 65)⟩,⟨Z976,Z5008,Z976,Z976⟩,⟨Z1888,(R Z5522 u100 100),Z1888,Z1888⟩,⟨(R u119 Z2640 119),(R Z6761 u68 68),(R u119 Z2640 119),(R u119 Z2640 119)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4130 u84 84),(R Z7588 u28 28),(R u7 Z312 7)⟩,⟨Z1189,(R Z5119 u84 84),Z1189,Z1189⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5605,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z6851 u68 68),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z620,(R Z4470 u100 100),(R Z7774 u52 52),Z620⟩,⟨(R u76 Z1430 76),(R Z5235 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u108 Z2219 108),(R Z5685 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,Z6985,Z3323,Z3323⟩⟩,⟨⟨Z788,(R Z4919 u84 84),Z788,Z788⟩,⟨(R u65 Z1692 65),Z5422,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z5812,Z2432,Z2432⟩,⟨Z3548,(R Z7147 u74 74),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,Z7436,(R u1 Z39 1)⟩,⟨Z1070,Z5027,Z1070,Z1070⟩,⟨Z1922,Z5540,Z1922,Z1922⟩,⟨(R Z2713 u100 100),(R Z6785 u68 68),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z330 71),Z4196,Z7624,(R u71 Z330 71)⟩,⟨(R Z1229 u84 84),(R Z5144 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2071,Z5623,Z2071,Z2071⟩,⟨(R u57 Z2941 57),(R (R Z6881 u52 52) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z654,(R Z4502 u100 100),Z654,Z654⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5252 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u108 Z2280 108),Z5711,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3376,(R Z7014 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z819 1),Z4953,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1724,Z5441,Z1724,Z1724⟩,⟨(R u108 Z2481 108),Z5847,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3645,Z7195,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,Z7469,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5052,Z1105,Z1105⟩,⟨Z1956,Z5562,Z1956,Z1956⟩,⟨Z2764,(R (R Z6808 u28 28) u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z402 1),Z4342,(R Z7694 u28 28),(R u1 Z402 1)⟩,⟨(R u121 Z1279 121),(R Z5173 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2102 57),Z5644,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3032 57),Z6909,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4614,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1580,Z5271,Z1580,Z1580⟩,⟨Z2332,Z5741,Z2332,Z2332⟩,⟨Z3425,(R Z7065 u74 74),Z3425,Z3425⟩⟩,⟨⟨Z868,Z4972,Z868,Z868⟩,⟨(R Z1762 u100 100),Z5475,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2535 121),(R Z6720 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3690,(R Z7252 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3963,(R Z7524 u28 28),(R Z268 u8 8)⟩,⟨(R u7 Z1141 7),(R Z5098 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1976,(R Z5588 u100 100),Z1976,Z1976⟩,⟨(R u119 Z2855 119),(R Z6831 u68 68),(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4422 u100 100),(R (R Z7739 u28 28) u52 52),(R Z514 u12 12)⟩,⟨Z1372,Z5215,Z1372,Z1372⟩,⟨(R u108 Z2164 108),(R Z5666 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6944 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5292,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2391 126),Z5776,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R Z7102 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z924,Z4989,Z924,Z924⟩,⟨Z1808,Z5501,Z1808,Z1808⟩,⟨Z2590,(R (R Z6741 u68 68) u74 74),Z2590,Z2590⟩,⟨Z3738,Z7299,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R Z7353 u28 28),(R u1 Z6 1)⟩,⟨Z935,(R Z4995 u100 100),Z935,Z935⟩,⟨Z1817,Z5510,Z1817,Z1817⟩,⟨Z2605,(R Z6748 u68 68),Z2605,Z2605⟩⟩,⟨⟨Z289,Z4068,Z7541,Z289⟩,⟨(R u71 Z1163 71),(R Z5106 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z5593 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R u119 Z2860 119) 127),(R (R Z6837 u52 52) u68 68),(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨(R u76 Z523 76),Z4431,(R Z7748 u28 28),(R u76 Z523 76)⟩,⟨Z1388,(R Z5223 u100 100),Z1388,Z1388⟩,⟨Z2202,(R Z5672 u100 100),Z2202,Z2202⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4716,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1653 u94 94),Z5299,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2402,Z5784,Z2402,Z2402⟩,⟨Z3503,(R Z7121 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3786,Z7406,(R u65 Z27 65)⟩,⟨Z1023,Z5015,Z1023,Z1023⟩,⟨Z1898,(R Z5527 u100 100),Z1898,Z1898⟩,⟨(R u119 Z2646 119),(R Z6771 u68 68),(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4146 u84 84),(R Z7594 u28 28),(R u71 Z318 71)⟩,⟨Z1200,(R Z5124 u84 84),Z1200,Z1200⟩,⟨Z2041,Z5611,Z2041,Z2041⟩,⟨(R u119 Z2908 119),(R Z6858 u68 68),(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨Z629,(R Z4476 u100 100),(R Z7801 u52 52),Z629⟩,⟨Z1447,Z5240,Z1447,Z1447⟩,⟨(R u108 Z2224 108),(R Z5693 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3337,(R Z6992 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z798,Z4926,Z798,Z798⟩,⟨(R u65 Z1701 65),Z5429,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2439 127),Z5823,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3609,(R Z7155 u74 74),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,(R Z7445 u28 28),(R u1 Z44 1)⟩,⟨Z1076,Z5036,Z1076,Z1076⟩,⟨Z1931,Z5546,Z1931,Z1931⟩,⟨(R (R Z2718 u84 84) u100 100),(R (R Z6791 u52 52) u68 68),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z363 71),Z4214,(R Z7645 u28 28),(R u71 Z363 71)⟩,⟨(R Z1234 u84 84),(R Z5155 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2080,Z5629,Z2080,Z2080⟩,⟨(R u121 Z2955 121),(R Z6888 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,Z4532,Z663,Z663⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5258,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2295,Z5723,Z2295,Z2295⟩,⟨Z3385,(R Z7029 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),Z4958,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1735,(R Z5448 u100 100),Z1735,Z1735⟩,⟨(R u108 Z2491 108),Z5858,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3656,(R Z7217 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3899,(R Z7491 u28 28),(R (R Z166 u8 8) u12 12)⟩,⟨Z1115,(R Z5062 u84 84),Z1115,Z1115⟩,⟨Z1962,Z5568,Z1962,Z1962⟩,⟨(R u126 Z2807 126),(R Z6813 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4358,Z7706,(R u65 Z431 65)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R Z5185 u84 84),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2121 121),(R Z5653 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3048 121),Z6924,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4650,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1586 127),Z5277,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2344 u125 125),Z5755,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3443,(R Z7077 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R u90 Z895 90),Z4977,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1768,Z5482,Z1768,Z1768⟩,⟨(R u121 Z2547 121),(R Z6726 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z7269,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z7370,(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z4999 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,Z5514,Z1831,Z1831⟩,⟨(R Z2612 u122 122),(R Z6753 u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z294,Z4086,(R Z7550 u52 52),Z294⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5110 u84 84),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u71 Z2010 71),Z5598,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R u119 Z2865 119) 127),(R (R Z6842 u28 28) u68 68),(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z4442,(R Z7754 u28 28),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1392,Z5227,Z1392,Z1392⟩,⟨Z2208,(R Z5677 u100 100),Z2208,Z2208⟩,⟨(R u127 Z3256 127),Z6966,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z774,(R Z4908 u84 84),Z774,Z774⟩,⟨(R (R Z1658 u94 94) u128 128),Z5307,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2423,Z5794,Z2423,Z2423⟩,⟨Z3517,(R (R Z7129 u28 28) u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3803,Z7416,(R u65 Z31 65)⟩,⟨Z1044,Z5019,Z1044,Z1044⟩,⟨Z1903,Z5532,Z1903,Z1903⟩,⟨(R u119 Z2651 119),(R (R Z6777 u52 52) u68 68),(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4166 u84 84),Z7609,(R u71 Z322 71)⟩,⟨Z1210,(R (R Z5130 u84 84) u100 100),Z1210,Z1210⟩,⟨(R Z2052 u8 8),Z5615,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2916,(R Z6864 u68 68),Z2916,Z2916⟩⟩,⟨⟨Z644,(R Z4484 u100 100),(R Z7810 u52 52),Z644⟩,⟨Z1458,Z5244,Z1458,Z1458⟩,⟨Z2233,(R Z5698 u100 100),Z2233,Z2233⟩,⟨Z3353,(R Z6996 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z802 76),Z4930,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1712,Z5434,Z1712,Z1712⟩,⟨(R u127 Z2446 127),Z5832,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3616,(R Z7164 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z7453,Z88⟩,⟨(R u30 Z1081 30),Z5042,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5551,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6799 u68 68),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4228,Z7668,(R u71 Z370 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5163 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2086 57),Z5634,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z6892 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z680,Z4570,Z680,Z680⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5262,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5730,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R Z7048 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1755,Z5455,Z1755,Z1755⟩,⟨(R Z2504 u128 128),Z5866,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3665,(R Z7238 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3927 u100 100),(R Z7502 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5066 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1968,Z5575,Z1968,Z1968⟩,⟨(R u126 Z2815 126),(R (R Z6819 u28 28) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4374 u100 100),Z7713,(R (R Z461 u12 12) u26 26)⟩,⟨Z1358,Z5208,Z1358,Z1358⟩,⟨(R u121 Z2128 121),(R Z5658 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z6935,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4666,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1592 127),Z5283,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2377 126),Z5764,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3449,(R Z7088 u74 74),Z3449,Z3449⟩⟩,⟨⟨Z909,Z4982,Z909,Z909⟩,⟨Z1779,Z5492,Z1779,Z1779⟩,⟨Z2556,(R (R Z6732 u68 68) u74 74),Z2556,Z2556⟩,⟨Z3716,Z7275,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z7380,(R u1 Z18 1)⟩,⟨Z969,Z5004,Z969,Z969⟩,⟨Z1871,Z5518,Z1871,Z1871⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z6757 u68 68),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨Z298,Z4102,Z7581,Z298⟩,⟨Z1182,(R Z5116 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5602,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u119 Z2874 119),(R Z6848 u68 68),(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z609,Z4455,Z7769,Z609⟩,⟨(R u90 Z1424 90),Z5231,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2213 u44 44),(R Z5682 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3318,Z6975,Z3318,Z3318⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z4914 u84 84),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u1 Z1672 1),(R Z5419 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2428,Z5808,Z2428,Z2428⟩,⟨Z3545,(R Z7138 u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,Z7427,(R u1 Z36 1)⟩,⟨Z1054,Z5024,Z1054,Z1054⟩,⟨Z1919,Z5536,Z1919,Z1919⟩,⟨Z2694,(R Z6782 u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z327 71),(R Z4180 u84 84),(R Z7616 u52 52),(R u71 Z327 71)⟩,⟨Z1223,(R Z5138 u84 84),Z1223,Z1223⟩,⟨Z2058,Z5620,Z2058,Z2058⟩,⟨(R Z2930 u128 128),(R (R Z6872 u52 52) u68 68),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z651,(R Z4494 u100 100),Z7834,Z651⟩,⟨Z1487,(R Z5249 u100 100),Z1487,Z1487⟩,⟨(R u108 Z2274 108),(R Z5703 u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3372,Z7006,Z3372,Z3372⟩⟩,⟨⟨Z811,Z4934,Z811,Z811⟩,⟨Z1718,Z5438,Z1718,Z1718⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5841,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3633,Z7181,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,Z7463,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5047,Z1088,Z1088⟩,⟨Z1953,Z5557,Z1953,Z1953⟩,⟨(R u119 Z2757 119),(R (R Z6804 u52 52) u68 68),(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨(R u1 Z392 1),Z4316,(R Z7689 u28 28),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5168 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z5639,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R Z6896 u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4594,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1574,Z5268,Z1574,Z1574⟩,⟨Z2323,Z5738,Z2323,Z2323⟩,⟨Z3418,(R Z7060 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z856 65),Z4969,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1759 u100 100),Z5467,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2516 57),(R Z6715 u68 68),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3675,(R Z7246 u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3943,Z7517,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5093 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1973,Z5582,Z1973,Z1973⟩,⟨(R u119 Z2852 119),(R Z6824 u68 68),(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z493,Z4404,(R Z7725 u52 52),Z493⟩,⟨(R Z1365 u28 28),Z5212,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5663 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6940,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4698,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1606,Z5288,Z1606,Z1606⟩,⟨(R u126 Z2386 126),Z5772,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3472,(R (R Z7097 u28 28) u74 74),Z3472,Z3472⟩⟩,⟨⟨Z918,Z4986,Z918,Z918⟩,⟨Z1791,Z5497,Z1791,Z1791⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R (R Z6738 u28 28) u68 68) u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3733,Z7293,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7400,(R u65 Z22 65)⟩,⟨Z982,Z5010,Z982,Z982⟩,⟨Z1893,(R Z5523 u100 100),Z1893,Z1893⟩,⟨Z2642,(R (R Z6762 u52 52) u68 68),Z2642,Z2642⟩⟩,⟨⟨(R u7 Z314 7),(R Z4131 u84 84),(R Z7589 u28 28),(R u7 Z314 7)⟩,⟨Z1191,(R Z5120 u84 84),Z1191,Z1191⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5606,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),(R Z6853 u68 68),(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z621,(R Z4472 u100 100),Z7777,Z621⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5236,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u108 Z2220 108),(R Z5687 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3326,Z6986,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z790 76),Z4922,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1694 65),Z5423,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u127 Z2433 127),Z5817,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3550,(R Z7149 u74 74),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7437,(R u1 Z40 1)⟩,⟨Z1072,Z5030,Z1072,Z1072⟩,⟨Z1923,Z5542,Z1923,Z1923⟩,⟨(R Z2714 u84 84),(R Z6786 u68 68),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z331 71),Z4200,(R Z7625 u52 52),(R u71 Z331 71)⟩,⟨(R Z1230 u84 84),(R Z5145 u84 84),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2072,Z5625,Z2072,Z2072⟩,⟨(R u57 Z2945 57),(R Z6884 u74 74),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4506 u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5253 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5713,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3378,Z7017,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z821 1),(R Z4954 u100 100),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1726,(R Z5443 u100 100),Z1726,Z1726⟩,⟨Z2482,Z5848,Z2482,Z2482⟩,⟨Z3647,Z7197,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z157,Z3866,Z7471,Z157⟩,⟨Z1108,Z5054,Z1108,Z1108⟩,⟨Z1957,Z5563,Z1957,Z1957⟩,⟨(R Z2770 u125 125),(R Z6809 u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4348,(R (R Z7695 u28 28) u52 52),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),(R Z5174 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2112 121),Z5645,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3033 57),Z6910,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4616,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1581,Z5272,Z1581,Z1581⟩,⟨Z2334,Z5745,Z2334,Z2334⟩,⟨Z3427,(R Z7069 u74 74),Z3427,Z3427⟩⟩,⟨⟨Z877,Z4973,Z877,Z877⟩,⟨Z1763,Z5476,Z1763,Z1763⟩,⟨(R u121 Z2538 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3691,(R (R Z7255 u28 28) u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3967,(R Z7526 u28 28),(R Z269 u8 8)⟩,⟨(R u7 Z1143 7),(R Z5102 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z5589 u100 100),Z1977,Z1977⟩,⟨(R u127 (R u119 Z2856 119) 127),(R Z6832 u68 68),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4423 u100 100),(R Z7741 u28 28),(R Z515 u12 12)⟩,⟨Z1375,Z5216,Z1375,Z1375⟩,⟨(R u108 Z2173 108),(R Z5667 u100 100),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3105 108),Z6946,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u71 Z742 71),Z4709,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1637,Z5294,Z1637,Z1637⟩,⟨(R u126 Z2393 126),Z5777,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,(R Z7104 u74 74),Z3491,Z3491⟩⟩,⟨⟨Z926,(R Z4991 u100 100),Z926,Z926⟩,⟨(R Z1813 u100 100),Z5503,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2596,(R (R Z6742 u68 68) u74 74),Z2596,Z2596⟩,⟨Z3739,Z7300,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7355 u28 28),(R u1 Z7 1)⟩,⟨Z938,(R Z4996 u100 100),Z938,Z938⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨(R Z2607 u122 122),(R Z6749 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z290,(R Z4074 u100 100),Z7546,Z290⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5107 u84 84),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u7 Z1992 7),(R Z5594 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R u119 Z2862 119) 127),(R (R Z6839 u28 28) u68 68),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨(R u76 Z529 76),Z4432,(R Z7749 u28 28),(R u76 Z529 76)⟩,⟨Z1389,Z5224,Z1389,Z1389⟩,⟨Z2204,(R Z5673 u100 100),Z2204,Z2204⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z6963,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4722,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5300,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2406,Z5786,Z2406,Z2406⟩,⟨Z3505,(R Z7122 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3787,Z7412,(R u65 Z28 65)⟩,⟨Z1025,Z5016,Z1025,Z1025⟩,⟨Z1899,(R Z5528 u100 100),Z1899,Z1899⟩,⟨Z2647,(R Z6772 u68 68),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z319 71),(R Z4150 u84 84),(R (R Z7595 u28 28) u52 52),(R u71 Z319 71)⟩,⟨(R Z1203 u8 8),(R Z5125 u84 84),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨Z2042,Z5612,Z2042,Z2042⟩,⟨(R u119 Z2910 119),(R Z6860 u68 68),(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z631,(R Z4477 u100 100),Z7803,Z631⟩,⟨(R u30 Z1450 30),Z5241,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2226,(R Z5694 u100 100),Z2226,Z2226⟩,⟨Z3339,(R Z6993 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z799,Z4927,Z799,Z799⟩,⟨(R u65 Z1703 65),(R Z5431 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2440,Z5824,Z2440,Z2440⟩,⟨Z3610,(R (R Z7156 u52 52) u74 74),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3839,(R Z7446 u28 28),(R u65 Z67 65)⟩,⟨Z1077,Z5037,Z1077,Z1077⟩,⟨Z1937,Z5547,Z1937,Z1937⟩,⟨Z2719,(R Z6793 u68 68),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z4216,(R Z7647 u28 28),(R u71 Z364 71)⟩,⟨Z1235,(R Z5158 u84 84),Z1235,Z1235⟩,⟨(R Z2081 u100 100),Z5630,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2956 121),(R Z6889 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4542,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5259,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2306,Z5726,Z2306,Z2306⟩,⟨Z3386,(R Z7034 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),Z4959,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z5450 u100 100),Z1743,Z1743⟩,⟨(R u108 Z2493 108),Z5860,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3658,Z7219,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3903 u84 84),Z7494,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z5063 u84 84),Z1118,Z1118⟩,⟨Z1963,Z5570,Z1963,Z1963⟩,⟨(R u126 Z2809 126),(R Z6815 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z436 u74 74),Z4360,Z7707,(R Z436 u74 74)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R Z5187 u84 84),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R u121 Z2123 121),(R Z5654 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z6925,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u7 Z714 7),Z4654,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1588 127),Z5279,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2345 u125 125),Z5757,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3445,(R Z7079 u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u90 Z899 90),(R Z4979 u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1770,Z5484,Z1770,Z1770⟩,⟨(R u121 Z2548 121),(R Z6728 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,(R Z7270 u52 52),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z7372,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R Z5000 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5515,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2613,(R (R Z6754 u28 28) u68 68),Z2613,Z2613⟩⟩,⟨⟨Z295,Z4090,(R Z7559 u52 52),Z295⟩,⟨(R u71 Z1172 71),(R Z5112 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z5599,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R u119 Z2866 119) 127),(R (R Z6843 u28 28) u68 68),(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4448,(R (R Z7757 u28 28) u52 52),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1393,Z5228,Z1393,Z1393⟩,⟨Z2209,(R Z5678 u100 100),Z2209,Z2209⟩,⟨(R u127 (R u119 Z3257 119) 127),Z6968,(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z4909 u84 84) u100 100),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1659,Z5308,Z1659,Z1659⟩,⟨(R Z2425 u63 63),Z5798,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3519,(R (R Z7130 u28 28) u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3805,Z7417,(R u65 Z32 65)⟩,⟨Z1046,Z5021,Z1046,Z1046⟩,⟨Z1905,Z5533,Z1905,Z1905⟩,⟨(R u119 Z2658 119),(R Z6779 u68 68),(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4168 u84 84),(R Z7610 u52 52),(R u71 Z324 71)⟩,⟨Z1212,(R (R Z5132 u84 84) u100 100),Z1212,Z1212⟩,⟨(R Z2053 u8 8),Z5617,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2917,(R Z6866 u68 68),Z2917,Z2917⟩⟩,⟨⟨Z646,(R Z4486 u100 100),(R Z7815 u52 52),Z646⟩,⟨Z1461,Z5245,Z1461,Z1461⟩,⟨Z2241,(R Z5699 u100 100),Z2241,Z2241⟩,⟨Z3355,(R (R Z6999 u28 28) u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z803 76),Z4931,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1713,Z5435,Z1713,Z1713⟩,⟨Z2449,Z5833,Z2449,Z2449⟩,⟨Z3619,(R (R Z7165 u52 52) u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,Z7454,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1082,Z5043,Z1082,Z1082⟩,⟨(R (R Z1950 u46 46) u54 54),Z5553,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z6800 u68 68),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨(R Z386 u68 68),Z4238,(R Z7671 u52 52),(R Z386 u68 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5165 u84 84),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2089 57),Z5635,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),(R Z6893 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z682,Z4576,Z682,Z682⟩,⟨Z1553,Z5264,Z1553,Z1553⟩,⟨(R (R Z2318 u46 46) u61 61),Z5732,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,(R Z7050 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z851 65),Z4966,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1756,Z5458,Z1756,Z1756⟩,⟨Z2507,Z5869,Z2507,Z2507⟩,⟨Z3666,Z7240,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3931,(R Z7512 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5067 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1969,Z5578,Z1969,Z1969⟩,⟨(R u126 Z2816 126),(R Z6821 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4376 u100 100),Z7715,(R Z462 u12 12)⟩,⟨Z1361,Z5209,Z1361,Z1361⟩,⟨Z2131,(R Z5659 u100 100),Z2131,Z2131⟩,⟨(R u121 Z3059 121),(R Z6936 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4674,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1594 127),Z5285,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2380 126),Z5766,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3469,(R Z7090 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R u90 Z910 90),Z4983,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1787,Z5494,Z1787,Z1787⟩,⟨Z2560,(R (R Z6733 u68 68) u74 74),Z2560,Z2560⟩,⟨Z3718,(R Z7276 u52 52),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3775,(R Z7390 u52 52),(R u65 Z19 65)⟩,⟨Z971,Z5006,Z971,Z971⟩,⟨Z1879,Z5519,Z1879,Z1879⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z6758 u68 68),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z308 7),Z4114,Z7583,(R u7 Z308 7)⟩,⟨Z1183,(R Z5117 u84 84),Z1183,Z1183⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5603,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z2878,(R Z6849 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z615,Z4456,Z7771,Z615⟩,⟨(R u76 Z1426 76),Z5232,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u108 Z2216 108),(R Z5683 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3319,(R Z6982 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z4915 u84 84),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1680,Z5420,Z1680,Z1680⟩,⟨Z2429,Z5809,Z2429,Z2429⟩,⟨Z3546,(R Z7140 u74 74),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3827,(R Z7432 u52 52),(R u1 Z37 1)⟩,⟨Z1058,Z5025,Z1058,Z1058⟩,⟨Z1920,Z5538,Z1920,Z1920⟩,⟨Z2697,(R (R Z6783 u28 28) u68 68),Z2697,Z2697⟩⟩,⟨⟨(R u71 Z328 71),(R Z4182 u84 84),Z7618,(R u71 Z328 71)⟩,⟨Z1224,(R Z5141 u84 84),Z1224,Z1224⟩,⟨Z2059,Z5621,Z2059,Z2059⟩,⟨(R u57 Z2939 57),(R Z6875 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z652,(R Z4498 u100 100),(R Z7835 u52 52),Z652⟩,⟨Z1490,(R Z5250 u100 100),Z1490,Z1490⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5705 u100 100),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3373,Z7009,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4935,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1720,Z5439,Z1720,Z1720⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5843,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3635,Z7183,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,Z7465,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1090 30),Z5049,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1954,Z5559,Z1954,Z1954⟩,⟨(R u119 Z2758 119),(R Z6806 u68 68),(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4322 u100 100),(R Z7690 u28 28),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R Z5170 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),Z5640,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3021 57),(R Z6898 u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4610,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R Z1578 u63 63),Z5269,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2325,Z5739,Z2325,Z2325⟩,⟨Z3422,(R Z7061 u74 74),Z3422,Z3422⟩⟩,⟨⟨Z859,Z4970,Z859,Z859⟩,⟨(R Z1760 u100 100),Z5469,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),(R Z6716 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,(R Z7249 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z247,Z3947,(R Z7520 u52 52),Z247⟩,⟨(R u7 Z1135 7),(R Z5096 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,Z5584,Z1974,Z1974⟩,⟨(R u127 (R u119 Z2853 119) 127),(R (R Z6829 u28 28) u68 68),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨Z509,Z4412,(R Z7734 u28 28),Z509⟩,⟨Z1368,Z5213,Z1368,Z1368⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5664 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6941,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),Z4700,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1614,Z5289,Z1614,Z1614⟩,⟨(R u126 Z2388 126),Z5774,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3473,(R Z7099 u74 74),Z3473,Z3473⟩⟩,⟨⟨Z919,Z4987,Z919,Z919⟩,⟨Z1802,Z5499,Z1802,Z1802⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6739 u68 68) u74 74),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3735,Z7294,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3782,(R Z7401 u28 28),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5012,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1894,(R Z5524 u100 100),Z1894,Z1894⟩,⟨Z2643,(R Z6764 u68 68),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z315 7),(R Z4136 u84 84),(R Z7590 u28 28),(R u7 Z315 7)⟩,⟨Z1193,(R Z5121 u84 84),Z1193,Z1193⟩,⟨Z2030,Z5608,Z2030,Z2030⟩,⟨(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R Z6854 u52 52) u68 68),(R (R (R Z2903 u52 52) u55 55) u64 64),(R (R (R Z2903 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z623,(R Z4473 u100 100),(R Z7780 u52 52),Z623⟩,⟨(R u90 Z1433 90),Z5237,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u108 Z2221 108),(R Z5688 u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3327,Z6987,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z795 76),Z4923,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1695 65),Z5424,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2434,Z5818,Z2434,Z2434⟩,⟨Z3572,(R (R Z7150 u52 52) u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3831,Z7439,(R u1 Z41 1)⟩,⟨Z1073,Z5031,Z1073,Z1073⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z6787 u68 68),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4206 u100 100),(R Z7630 u52 52),(R u71 Z332 71)⟩,⟨(R Z1231 u84 84),(R Z5146 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2077 u100 100),Z5626,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z2946 57),(R Z6885 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z657,Z4514,Z657,Z657⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5254 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5715,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3380,Z7019,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z823 1),Z4955,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z5444 u100 100),Z1729,Z1729⟩,⟨(R u108 Z2485 108),Z5850,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3649,(R Z7200 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3868,(R Z7472 u52 52),(R (R Z162 u8 8) u12 12)⟩,⟨Z1109,(R Z5059 u84 84),Z1109,Z1109⟩,⟨Z1959,Z5564,Z1959,Z1959⟩,⟨(R u126 Z2800 126),(R Z6810 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4352,Z7698,(R u65 Z427 65)⟩,⟨(R u90 Z1316 90),(R Z5175 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u121 Z2115 121),Z5647,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3034 57),Z6912,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z705,Z4628,Z705,Z705⟩,⟨Z1582,Z5273,Z1582,Z1582⟩,⟨Z2336,Z5747,Z2336,Z2336⟩,⟨Z3428,(R (R Z7072 u28 28) u74 74),Z3428,Z3428⟩⟩,⟨⟨(R Z885 u26 26),Z4974,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1764 u100 100),Z5477,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2541 121),(R Z6723 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3692,Z7265,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4050 u84 84),(R (R Z7529 u28 28) u52 52),(R Z270 u8 8)⟩,⟨(R u7 Z1146 7),(R (R Z5103 u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),(R Z5590 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u119 Z2857 119),(R Z6833 u68 68),(R u119 Z2857 119),(R u119 Z2857 119)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4424 u100 100),(R Z7743 u28 28),(R Z518 u12 12)⟩,⟨Z1376,Z5218,Z1376,Z1376⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5668 u100 100),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u108 Z3107 108),Z6948,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z745 71),Z4710,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1638,Z5295,Z1638,Z1638⟩,⟨(R u126 Z2394 126),Z5779,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3495,(R (R Z7105 u52 52) u74 74),Z3495,Z3495⟩⟩,⟨⟨Z928,(R Z4992 u100 100),Z928,Z928⟩,⟨(R Z1814 u100 100),Z5504,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2598,(R (R Z6743 u68 68) u74 74),Z2598,Z2598⟩,⟨Z3750,(R Z7305 u52 52),Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35561 ok35561)
