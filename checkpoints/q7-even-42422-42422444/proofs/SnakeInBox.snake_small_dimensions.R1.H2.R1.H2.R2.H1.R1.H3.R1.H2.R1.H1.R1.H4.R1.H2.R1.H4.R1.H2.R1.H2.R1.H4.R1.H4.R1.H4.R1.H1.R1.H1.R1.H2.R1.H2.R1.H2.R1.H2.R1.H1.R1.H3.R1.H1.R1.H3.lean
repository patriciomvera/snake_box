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
private def s9655 : Store4 := (node (node (node (node (node (lf 1409392645) (lf 116553870164008) (lf 1409392645) (lf 1409392645)) (node (lf 62128917192781) (lf 1053959967663112246) (lf 62128917192781) (lf 62128917192781)) (node (lf 1925351) (lf 125351037042752) (lf 1925351) (lf 1925351)) (node (lf 3473785) (lf 891797393312530452) (lf 3473785) (lf 3473785))) (node (node (lf 2214830101) (lf 1117019159478976552) (lf 2214830101) (lf 2214830101)) (node (lf 2040033) (lf 123151745286202) (lf 2040033) (lf 2040033)) (node (lf 25233924214) (lf 1053958868151468096) (lf 25233924214) (lf 25233924214)) (lf 85766202376220)) (node (node (lf 4228341787) (lf 954857684640202796) (lf 4228341787) (lf 4228341787)) (node (lf 1843415) (lf 954875276826345530) (lf 1843415) (lf 1843415)) (node (lf 3375445) (lf 1080990361923141696) (lf 3375445) (lf 3375445)) (lf 1116978477548388380)) (node (node (lf 55531042086981) (lf 136347495383094) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803301) (lf 1035951066443415610) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424613) (lf 9150566961834990714964) (lf 3424613) (lf 3424613)) (lf 8486421093999130017820))) (node (node (node (lf 1543675923) (lf 136347495383080) (lf 1543675923) (lf 1543675923)) (node (lf 6107619411) (lf 1053965465221333046) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 136347495497792) (lf 974931) (lf 974931)) (node (lf 3383707) (lf 5368971284) (lf 3383707) (lf 3383707))) (node (node (lf 2214846487) (lf 94562832302124) (lf 2214846487) (lf 2214846487)) (node (lf 120960977551514) (lf 131948912050234) (lf 120960977551514) (lf 120960977551514)) (node (lf 1933532) (lf 1008923970718318656) (lf 1933532) (lf 1933532)) (lf 1116978477548355612)) (node (node (lf 532525) (lf 1053936877918748716) (lf 532525) (lf 532525)) (node (lf 23623114784) (lf 1117004865827602490) (lf 23623114784) (lf 23623114784)) (node (lf 3490133) (lf 1117024657037197376) (lf 3490133) (lf 3490133)) (lf 963856087936139292)) (node (node (lf 56630687899719) (lf 117653516058678) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177963) (lf 1080989262411497530) (lf 16175177963) (lf 16175177963)) (node (lf 3441009) (lf 8486511200076538052698) (lf 3441009) (lf 3441009)) (lf 8855392004271011168284))) (node (node (node (lf 1786011) (lf 1008918473160097832) (lf 1786011) (lf 1786011)) (node (lf 14765695172) (lf 1117019159478976566) (lf 14765695172) (lf 14765695172)) (node (lf 8121147479) (lf 1008918473160097856) (lf 8121147479) (lf 8121147479)) (node (lf 774704901438930972) (lf 891797393312579610) (lf 774704901438930972) (lf 774704901438930972))) (node (node (lf 1876141) (lf 981879282807029804) (lf 1876141) (lf 1876141)) (node (lf 14832853149) (lf 117653516124218) (lf 14832853149) (lf 14832853149)) (node (lf 3195157) (lf 1117012562409111616) (lf 3195157) (lf 3195157)) (lf 954848888547131420)) (node (node (lf 35738356162593) (lf 954857684640268332) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542276) (lf 1053958868151468090) (lf 195719848542276) (lf 195719848542276)) (node (lf 3440987) (lf 1080989262411497544) (lf 3440987) (lf 3440987)) (lf 1053928081825726492)) (node (node (lf 58829979623499) (lf 136347495432246) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177957) (lf 1080992560946430010) (lf 16175177957) (lf 16175177957)) (node (lf 3391859) (lf 891797393312530444) (lf 3391859) (lf 3391859)) (lf 9150566931048665137180))) (node (node (node (lf 2214830107) (lf 1117010363385823272) (lf 2214830107) (lf 2214830107)) (node (lf 1843415) (lf 112155286831162) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 1117004865827602496) (lf 7986667575) (lf 7986667575)) (node (lf 7527046286976412385308) (lf 655408) (lf 7527046286976412385308) (lf 7527046286976412385308))) (node (node (lf 3288702989) (lf 1080958476085575724) (lf 3288702989) (lf 3288702989)) (node (lf 14832804045) (lf 126450682888250) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 1117015860944044096) (lf 3408183) (lf 3408183)) (lf 1026906483658801180)) (node (node (lf 1613893) (lf 4295442486) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 1117010363385823290) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490145) (lf 8634085144969901506636) (lf 3490145) (lf 3490145)) (lf 7822338307344378200092)) (node (node (lf 1495239061920055308) (lf 1026937269984591926) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676909) (lf 116553870278720) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 5368971276) (lf 3375481) (lf 3375481)) (lf 9150620974244193681436)))) (node (node (node (node (lf 4630683653) (lf 117653516009512) (lf 4630683653) (lf 4630683653)) (node (lf 62128917192777) (lf 1117010363385823286) (lf 62128917192777) (lf 62128917192777)) (node (lf 16108044518) (lf 126450682888256) (lf 16108044518) (lf 16108044518)) (node (lf 3506553) (lf 84667764260884) (lf 3506553) (lf 3506553))) (node (node (lf 1946329101) (lf 94561892745260) (lf 1946329101) (lf 1946329101)) (node (lf 136354475983060) (lf 125351036977210) (lf 136354475983060) (lf 136354475983060)) (node (lf 3080313) (lf 1080980466318344256) (lf 3080313) (lf 3080313)) (lf 918820090991263772)) (node (node (lf 532539) (lf 981879282807078956) (lf 532539) (lf 532539)) (node (lf 1794263) (lf 963882476215304250) (lf 1794263) (lf 1794263)) (node (lf 3391829) (lf 1117019159478976576) (lf 3391829) (lf 3391829)) (lf 85766739329052)) (node (node (lf 14295867589) (lf 4832362550) (lf 14295867589) (lf 14295867589)) (node (lf 1117024664621465828) (lf 1053965465221333050) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457381) (lf 9150566962934502342742) (lf 3457381) (lf 3457381)) (lf 9150503880653881835548))) (node (node (node (lf 1243008891726479364) (lf 117653516058664) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 5839151123) (lf 1053967664244621366) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 954875276826345536) (lf 811091) (lf 811091)) (node (lf 85765799608348) (lf 655380) (lf 85765799608348) (lf 85765799608348))) (node (node (lf 4228128799) (lf 918828887084318764) (lf 4228128799) (lf 4228128799)) (node (lf 15101305051) (lf 136347495432250) (lf 15101305051) (lf 15101305051)) (node (lf 3482023) (lf 1026938369496236096) (lf 3482023) (lf 3482023)) (lf 85766202408988)) (node (node (lf 532509) (lf 1080958476085624876) (lf 532509) (lf 532509)) (node (lf 193520556703776) (lf 1008922871206674490) (lf 193520556703776) (lf 193520556703776)) (node (lf 3359063) (lf 1053954470104891464) (lf 3359063) (lf 3359063)) (lf 981870486714056732)) (node (node (lf 15436792007) (lf 125351036977206) (lf 15436792007) (lf 15436792007)) (node (lf 15906726117) (lf 1117018059967332410) (lf 15906726117) (lf 15906726117)) (node (lf 3457393) (lf 163852) (lf 3457393) (lf 3457393)) (lf 9150539909450900865052))) (node (node (node (lf 1286173) (lf 1053954470104891432) (lf 1286173) (lf 1286173)) (node (lf 1540295949585891350) (lf 1080992560946430006) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8121147447) (lf 1026932871938015296) (lf 8121147447) (lf 8121147447)) (node (lf 774704901707366428) (lf 84667764310042) (lf 774704901707366428) (lf 774704901707366428))) (node (node (lf 1867948) (lf 1008900880973905964) (lf 1867948) (lf 1867948)) (node (lf 15101305045) (lf 119852807815226) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 1026943867054456896) (lf 3227925) (lf 3227925)) (lf 963856087936090140)) (node (node (lf 4362477601) (lf 981879282807144492) (lf 4362477601) (lf 4362477601)) (node (lf 23891583074) (lf 1080980466318344250) (lf 23891583074) (lf 23891583074)) (node (lf 3473755) (lf 1117018059967332424) (lf 3473755) (lf 3473755)) (lf 1080949679992602652)) (node (node (lf 14698520779) (lf 128649974579254) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 1117021358502264890) (lf 16175177933) (lf 16175177933)) (node (lf 3424627) (lf 84667764260876) (lf 3424627) (lf 3424627)) (lf 8412724189696705167388))) (node (node (node (lf 15944730714125) (lf 1008926169741606952) (lf 15944730714125) (lf 15944730714125)) (node (lf 2040023) (lf 116553870213178) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 1008922871206674496) (lf 2039929) (lf 2039929)) (node (lf 7822194192156302082076) (lf 655422) (lf 7822194192156302082076) (lf 7822194192156302082076))) (node (node (lf 15839109290) (lf 1116987273641410604) (lf 15839109290) (lf 15839109290)) (node (lf 14832803997) (lf 128649974579258) (lf 14832803997) (lf 14832803997)) (node (lf 3391821) (lf 1053967664244621376) (lf 3391821) (lf 3391821)) (lf 1035913683047759900)) (node (node (lf 46734412161093) (lf 112155286782006) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 1026940568519524410) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 8634103159368411021388) (lf 3514795) (lf 3514795)) (lf 7896125283639350624284)) (node (node (lf 1062970472097464516) (lf 1053958868151468086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906480301) (lf 117653516124224) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 655372) (lf 3408249) (lf 3408249)) (lf 128649974431784)))) (node (node (node (node (lf 106507) (lf 125351036928040) (lf 106507) (lf 106507)) (node (lf 5839167571) (lf 1053962166686400566) (lf 5839167571) (lf 5839167571)) (node (lf 24696987728) (lf 128649974579264) (lf 24696987728) (lf 24696987728)) (node (lf 3219847) (lf 107756703186964) (lf 3219847) (lf 3219847))) (node (node (lf 1286298) (lf 94562295398444) (lf 1286298) (lf 1286298)) (node (lf 190221619183690) (lf 126450682822714) (lf 190221619183690) (lf 190221619183690)) (node (lf 2040040) (lf 1117009263874179136) (lf 2040040) (lf 2040040)) (lf 963856087936057372)) (node (node (lf 483373) (lf 1008900880973955116) (lf 483373) (lf 483373)) (node (lf 15034171606) (lf 1026932871938015290) (lf 15034171606) (lf 15034171606)) (node (lf 3424597) (lf 1080992560946430016) (lf 3424597) (lf 3424597)) (lf 918820090991345692)) (node (node (lf 15369674949) (lf 112155286831158) (lf 15369674949) (lf 15369674949)) (node (lf 131957033582820) (lf 1117015860944044090) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506533) (lf 8634103164865969160278) (lf 3506533) (lf 3506533)) (lf 8265096193911231774748))) (node (node (node (lf 50031738724379) (lf 119852807749672) (lf 50031738724379) (lf 50031738724379)) (node (lf 186922681647172) (lf 1080989262411497526) (lf 186922681647172) (lf 186922681647172)) (node (lf 203417570787410) (lf 963882476215304256) (lf 203417570787410) (lf 203417570787410)) (node (lf 85766202261532) (lf 655382) (lf 85766202261532) (lf 85766202261532))) (node (node (lf 53330676293661) (lf 954857684640153644) (lf 53330676293661) (lf 53330676293661)) (node (lf 14832853205) (lf 112155286896698) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 1117010363385823296) (lf 3514795) (lf 3514795)) (lf 85766739279900)) (node (node (lf 368669) (lf 1116987273641459756) (lf 368669) (lf 368669)) (node (lf 6913040483) (lf 1026937269984591930) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 1026943867054456904) (lf 3359067) (lf 3359067)) (lf 1026906483658850332)) (node (node (lf 44535120453701) (lf 126450682822710) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726093) (lf 1080990361923141690) (lf 15906726093) (lf 15906726093)) (node (lf 3482023) (lf 108856348934156) (lf 3482023) (lf 3482023)) (lf 8412679153700431380508))) (node (node (node (lf 18143888236565) (lf 1080976068271767592) (lf 18143888236565) (lf 18143888236565)) (node (lf 1761493) (lf 1117021358502264886) (lf 1761493) (lf 1761493)) (node (lf 7986798679) (lf 1035940071326974016) (lf 7986798679) (lf 7986798679)) (node (lf 774704902110019612) (lf 655392) (lf 774704902110019612) (lf 774704902110019612))) (node (node (lf 56628540153895) (lf 1026915279751823404) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101305037) (lf 123151745351738) (lf 15101305037) (lf 15101305037)) (node (lf 3211553) (lf 1035951066443415616) (lf 3211553) (lf 3211553)) (lf 981870486714007580)) (node (node (lf 1630405) (lf 1026915279751938092) (lf 1630405) (lf 1630405)) (node (lf 15638241477) (lf 1117009263874179130) (lf 15638241477) (lf 15638241477)) (node (lf 3408225) (lf 8634031101774372962380) (lf 3408225) (lf 3408225)) (lf 1116978477548437532)) (node (node (lf 15772377291) (lf 1026932871938015286) (lf 15772377291) (lf 15772377291)) (node (lf 16175177901) (lf 1117024657037197370) (lf 16175177901) (lf 16175177901)) (node (lf 3506547) (lf 107756703186956) (lf 3506547) (lf 3506547)) (lf 8855464061865049227292))) (node (node (node (lf 1946378261) (lf 1035951066443415592) (lf 1946378261) (lf 1946378261)) (node (lf 1843413) (lf 117653516058682) (lf 1843413) (lf 1843413)) (node (lf 25233924214) (lf 1026937269984591936) (lf 25233924214) (lf 25233924214)) (node (lf 7895981168451274506268) (lf 13153992772) (lf 7895981168451274506268) (lf 7895981168451274506268))) (node (node (lf 62126769446953) (lf 94562832351276) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832738461) (lf 131948912115770) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 1080989262411497536) (lf 3457357) (lf 3457357)) (lf 1053928081825677340)) (node (node (lf 55530505183301) (lf 116553870164022) (lf 55530505183301) (lf 55530505183301)) (node (lf 15571148998) (lf 1117012562409111610) (lf 15571148998) (lf 15571148998)) (node (lf 3375461) (lf 8855491109851092566092) (lf 3375461) (lf 3375461)) (lf 8265060165114212745244)) (node (node (lf 53331750395977) (lf 1026938369496236086) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974507) (lf 119852807815232) (lf 1974507) (lf 1974507)) (node (lf 3424633) (lf 1900556) (lf 3424633) (lf 3424633)) (lf 4295442472)))) (node (node (node (node (lf 9887652997285959254020) (lf 126450682773544) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 6107603027) (lf 1026943867054456886) (lf 6107603027) (lf 6107603027)) (node (lf 202317723467824) (lf 131948912115776) (lf 202317723467824) (lf 202317723467824)) (node (lf 3416479) (lf 108856349032468) (lf 3416479) (lf 3416479))) (node (node (lf 1802397) (lf 94562295431212) (lf 1802397) (lf 1802397)) (node (lf 190221619183642) (lf 128649974513722) (lf 190221619183642) (lf 190221619183642)) (node (lf 1941725) (lf 981902372551442496) (lf 1941725) (lf 1941725)) (lf 1053928081825644572)) (node (node (lf 483357) (lf 1026915279751872556) (lf 483357) (lf 483357)) (node (lf 23623114832) (lf 1080976068271767610) (lf 23623114832) (lf 23623114832)) (node (lf 3473749) (lf 1117021358502264896) (lf 3473749) (lf 3473749)) (lf 954848888547180572)) (node (node (lf 125358554316997) (lf 116553870213174) (lf 125358554316997) (lf 125358554316997)) (node (lf 136355549880548) (lf 1053967664244621370) (lf 136355549880548) (lf 136355549880548)) (node (lf 3457383) (lf 9150621006130030886998) (lf 3457383) (lf 3457383)) (lf 8412670146501176623132))) (node (node (node (lf 1278107) (lf 136347495432232) (lf 1278107) (lf 1278107)) (node (lf 186922681647124) (lf 1053968763756265526) (lf 186922681647124) (lf 186922681647124)) (node (lf 8121147495) (lf 981896874993221696) (lf 8121147495) (lf 8121147495)) (node (lf 1116978477548240924) (lf 882790193923620890) (lf 1116978477548240924) (lf 1116978477548240924))) (node (node (lf 1297071879269629980) (lf 963864884029112364) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 14832853197) (lf 116553870278714) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 1008926169741606976) (lf 3244301) (lf 3244301)) (lf 918820090991296540)) (node (node (lf 35738356244535) (lf 918828887084433452) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 1035944469373550650) (lf 7181475939) (lf 7181475939)) (node (lf 3391835) (lf 1035953265466703944) (lf 3391835) (lf 3391835)) (lf 1035913683047809052)) (node (node (lf 1663051) (lf 128649974513718) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 1117019159478976570) (lf 15906726061) (lf 15906726061)) (node (lf 3359091) (lf 882790193923571724) (lf 3359091) (lf 3359091)) (lf 9150548916650155622428))) (node (node (node (lf 18143888236557) (lf 1008923970718318632) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711950551) (lf 4832362554) (lf 16711950551) (lf 16711950551)) (node (lf 7986798647) (lf 1053954470104891456) (lf 7986798647) (lf 7986798647)) (node (lf 774704902646890524) (lf 127556636950566) (lf 774704902646890524) (lf 774704902646890524))) (node (node (lf 1917099) (lf 1053936877918699564) (lf 1917099) (lf 1917099)) (node (lf 15101304989) (lf 125351037042746) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 1053965465221333056) (lf 3359031) (lf 3359031)) (lf 1008892084880883740)) (node (node (lf 13557612740) (lf 1035922479140896812) (lf 13557612740) (lf 13557612740)) (node (lf 1612353544697692198) (lf 1026938369496236090) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3440993) (lf 8634040108973627719756) (lf 3440993) (lf 3440993)) (lf 1026906483658915868)) (node (node (lf 1495239061920104516) (lf 1053954470104891446) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906676941) (lf 112155286896704) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 108856349032460) (lf 3252619) (lf 3252619)) (lf 9150611967044938924060))) (node (node (node (lf 18143888187405) (lf 1080987063388209192) (lf 18143888187405) (lf 18143888187405)) (node (lf 2040021) (lf 119852807749690) (lf 2040021) (lf 2040021)) (node (lf 25233924214) (lf 1035944469373550656) (lf 25233924214) (lf 25233924214)) (node (lf 85765799723036) (lf 127556637032518) (lf 85765799723036) (lf 85765799723036))) (node (node (lf 1396180759832092710) (lf 918828887084367916) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 1843419) (lf 136347495497786) (lf 1843419) (lf 1843419)) (node (lf 3490125) (lf 1117018059967332416) (lf 3490125) (lf 3490125)) (lf 1080949679992553500)) (node (node (lf 55531042054213) (lf 125351036928054) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835916005) (lf 1026943867054456890) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391845) (lf 9150548947436481200212) (lf 3391845) (lf 3391845)) (lf 8412634117704157593628)) (node (node (lf 62127843418185) (lf 1035945568885194806) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974503) (lf 123151745351744) (lf 1974503) (lf 1974503)) (node (lf 3449251) (lf 882790193923571732) (lf 3449251) (lf 3449251)) (lf 112155286781992)))))
set_option maxRecDepth 524288 in
private def p9655 : Prog := (q (q (ReplayFast.packedGroup 6 0x2e00e800b0043010c02381c28017008400580b1003a0e440994021804202dc00e402f819a04540c24021803a025c010801d001602fc01740ed85ee06c417d402f80860be417b802f05fd03a60218308812f010c183402181da007615b8021003a002c04b81490559025e1578297012e0ad41ee815501860d8415881ad010a02c40b280e90575025e07e809705760ac40428164805f01840858155025900860a482bd056e0abc0058067055a02fc15a808100c20e7200ec297005e0adc15f82af028e0ab200cc01d077605140a080190299007600e802107c1002e005814b016f04cc07d80b68297002c0a4c297005f00bc07d8049045102de0218047074e070a017c297074e065a005c02f016e002c07c80fd0296058c0a4414b8566001c15d400b805e02dc005814b0292002c0a580ed02c7010c04381650609052e15d82b7000e0aca0a4c04305f9051e1ee83be8017040400580e5024903e615b80ed80860c02005c101001600be156804305ed002e005802f016f0abc02182f8805f00bc15b834f06a20d4c02381d7016e0d3400f83b2805f03e4030802f00a3010c181402f87a2010c0b1830903020eca005c3b901da0ee40288101001600bc03083d7028e058c1e882b9008a095a097c12f02670114021823c825f08a4024829681f30afc1ed82b881db0ab4022824e80a30acc0228252805f0abc02282508017002c15b402b81da0ec200fc18302b204b200dc08502e1005e07c8128802b02c41c8400b808a0952004c009055a020415e400980fa020c1634005800a006c00b8388800b0dac00a837880030e2c1c6839500560dec0048001003e002c099812f036a0012015c38b00260e541c6837b00020e6c0158009005e01441cc40c185da0e8417440a981020302039c073015102e607d83b080c702e403140f580aa0242065c06102ed014e02980ca81b303340d881490789024e07a81728117046403480cd006a036201fc117007d00a60b580190191000e0428111023a05f40bd8179026a052c0bf83ab0126022c0018029005d065601a83968043053c0aa802101910236042808c832706d40ca8043032506d6024804503550416040810482a7012c02181b4818301c40a980c0836302141e041978096010c0d641318092012c0cb408f86e2023a054c00f0151029e03083c88083010405340d1826203420bbc10b02ed00fe01a803e800f021c067806101a201c40034121874a0f2a060c0890779013e08b8035009d02d605a801b002a0dd205ac36f003e0e3a047c08f06d902961bf80170709023e1c380170701022e004808b0125013e027803e811b0484047407b83620472037c1c703f5017e14a80c10502044404e827b04e602140bb8135029e023405f828507ae029402c805b00be01bc13b807b0515023605a808d00b609da14ac0a105290d8601680c886bf0d7c1b18360878f033c1e34129816e04a20c2c13103090d7e043808906bd018e031809081a70f54069414d829a0f821eac16307a90576079827682a7054c03b4007800e05720adc0cd02e1041e0ad810682cb01840b241438222050a0e3c03d038d06c60d8810687c7016c1d5413d810e016c03e8071011a01dc09e814687c3021c053426d8226043c13642698226044413440c780fa031a1efc3a5079105960b283c88787017c1e58165878605921b1c08506c50f76030810a823f0334087811e87b701841d0417d82fa03221d6c083020905260a481648197032c1d6812287b3017c1d540af822202ba096c081018d04860968120838f041c0d88122830f061c0218047038d0f36021804703910e8608780cd079a047207bc0f707410f5e043808c87ab0604091439181ea04a21bbc16f02f10dc61b8839100360dda1b8c01f002a0dc21e9c0bb012102b6056812887a3033406843cf816204a21e6c17b02be03421e5c05f0793033c06843c780ba03420b4c05f021504fe09f816482b7056c0b443c580c20342086c061021a0f0e0a4808c81e303c409443c180c202321dfc17b0245049e093803a877b01c405243bb810e023a1dcc0ef02510ede06780d286e7007c00a8372876b033c08f43a5874a04720d8c12b0301062605e8026830f06c4025829a830b0334069417f810a023a059c0b3025103a60748128821704d40af80d1021602320bec3ad023905de0bd811c815702ac094416d816a05b20a9c13d02a5050e0b58151015f050c08e40a9815e02a20bac0b7004d05ce05d812881e703cc1d3407b81ee01ea0b6c0ed0251001e0a680a4800b0014003416182fe05ca0adc17f02c104ee0c3813a826705dc099415982b605620a4c15b029104fe0ad813e82cf05b40b3413d82da04f20b1c16d02c505be0c4816e821b05d4086416f82de04320b8c18702e204320b5c089014d04b60968148829f061c0a7414382fe05f209ac187028504c6086816b02b900be017800b026a0614098416b831205ba095c12b02d50ebe04183ae825b04b40c143b3821e04720a2c0c9010a055c0a2808e826f062409b43b1815e04a20b9c173021905160bf8144829b06240a6414b8312052a1d7c11d018e0eb60be817f02ad0eae042808c875303ec1d3c0bd0251047e08f80d3074b05ec0afc18702bd0e8e07d83a1816a04a2090c1110241074e0898120837f074c021804b037d074e0e980470551) (q (ReplayFast.packedGroup 6 0x2d4052836a80f3012c02181c080eb03341bb406f854a011c0e7405d868e010c1794049830e0174057404580de011402482aa80df08ec021824c80cb0d2402182f480bf05fc0be405780ea015a02ec147021d016e02d807d0106085202dc21f00fe0842029c0d50065014610c80690441004e0fb804705d5000e001801304de005402581a6802b004c001805f0006004c00a818904ed00560018013002a0a4c144826f010201ba00ac013000605740018013002a025413d827300b603fc14783b302f604d41eb80c3050900560098003050209cc144815d022204740c18159018d004e0018013017a014a009c01301320144009800303120e8c00a4051800601740328003017a0144088826900960692028c11d07be05ec0af807900a2012c03081a2817b05d4009407984ca029c1334065813a004e00980030312013202ec26b0086097a028c3b704f1004e028801280a700c400a4051800600c4064404d82de058a00ac1570099004e05e80030192000c0098043002a005e12e825f028e096a00ac0030026025405d809100b2024c091817b02be0f2413e828704ea0a3408880d280270994135814704ce025413483df00ba098a001c003029a004c001813280270ea40ba80310006004c00a809506aa0d6c089811d02f605a41a54013802a000c0098113002e032c02182e6802f02540a2401580620054001801706ae044c08e817b026a0d6c1ec834a802f00540018113023a05ec09a80cb06ca0f8c00540158062000c0a280130006024c00a835906ba014410940158126004c001801500860b8a00ac0130006044c02180d305e1004e0c4800300260cdc00b8003062e004c19b81130676027406583208027000c0098345022604740c18159025a0052009c003002600560c483168027000c0498321028e00c419d40038006026400a8065002602dc0898043009200e40cd8052802b00c40018015012a01e40c3401583120052028c051038d0196067803100ca033e076802c80cb000c00a80130752025405c8187022602bc0a9808700c9004e074802d0006026400a80e9019e06440898013007103b6079801481d300c4067c003002a02540cc818900f302bc08981210015019608e817b019e05c2028c083001500560018099002900e6074804300a1005600a802d002a00e40018095030a02540e9817b029e044c021804902fe0594119806501a608c405b80b101e100560188015000602540898148802b00c400180950072044c02183b5002a0b14021814100c7034c16f40158086018c16281d302f6053c032801505b5019604383bc80c702540c6403980ca00b4089806500060254031811d02f604d409d816b02fa03b405b812f0026016c03f824500f200e403d40ed812a05ac09780f100b602c41eb810880cb00c4031c113023a060c0ac83b506660c040638312800703e403281a101da018c00180f702e6044c08e817b026a0124025814b02620f8c0ce40f982ee019601880ed074606840898003023a05ec09a8179009601940aa813d01f105560aa80cb03b50196001811300960684031811d02f6057c0cf8065001505de0018063022604740bc817702d6055404b41a182ea03b20a0c14105d1067e02581e68337020c11440ed80c603b20c2c185012d05260a480ae827b07b41f181d680cb04841e381d880c7027403180650235018e05e80630226000c1da800b027a010c17482c505be01fc029413d8226000c05d811d02f6057c0058391012e0f1c0bf40d38102014e029807a81a3033c068400381a6000c08dc031005903b608d80a281a7000c05ec0af019e034a001c1750336044c08e817b026a000c18d832905fe0f8c0c48310800706240014013823a060409580b7075a04ba001c113033604740c1815901da02f400182fb061a04f419380b1004d000e0098002817b0be40cf830b017a03c41d78322833f031c17c40e981d20912084c29f008a090a076c1130336062408e817b026a03b418e832b06020f8c18940ed826a057c0cf810901d9067e18583c705f1066e05d80268333044c1da831c832f00cc032c06507a5064e160808105950506021814101960b1a0c8c0bd01e1063602182cc830b044c0b580cb02ff010c024822a82fb08fc022829882ef0124021822e82e7012c024819a82df012c021819e82af012c024819080ab0f3402a81568213048408483c282d705941208045053505960248043045901360d0804d04490556067815482c7096402381a082af0f3414e4155810a05ba0a6c14d04920114153414d8092010c11b414b8092012c0cc4149821e032c0c3414585a2010c190410f821e0a6402381c4826704cc153804703a105061698043064504ce02580430379043e0258043035d042e0448170815f02bc0dc804b054503e6189804b03bd02be02180470399025e0578096817f043c05f40e9808a0a82064c0c90092010c11140c984b2011411240bf8222044c13f40b7816e010c0248238816f092c02282a8815f010c0248234801b06340fe800d0419025e1238045054500b60c9802d008e01341134055809606ca028c049046500b602581928017002c016812f01260082016c02d0043065c0108296805b00b404f800a805b00b407482be805b03e400580bb0122015402c83a101ce037402882b8803b00b406480af02ad) (ReplayFast.packedGroup 5 0x41c1e8401982ea003200bc00900620112004c00d0312000c080801b001a0074004801704da04740bd8019003e051c08f831e803f0c541878029061500660c0812b003e0cf200bc0430032005c089811d02f60084011803d00f6064c0b4800a8047080406581fe8043010c03182c48013025405d80bf00120474048805900420d041d0833c80430604095802107420c54082833480430604095801f862604141994009812a02fc05d80910086016408e817b02be030400f803d00f6002417083d105bd007e10283a1040d0076018801b0072017c05b801f0245006e001800d025202740b680eb01de05ac04b814700bd006616382e9028e0b4a006c079005a00340188095009a074c0bd80af030e05a4010400d80f20034080800280270824021820e801b00340018078801b03f400d8019005a004c006803101720074011804703de07e406c81e28047011c0fb401d808e07aa00dc02d0026003400c80310172020a00cc019017e00b4006801301de02ac018801d017204740c0812b02f6011c00d802303e9006e1ee81db00360782011c1df020a07ca00dc0cd0035007607780ab017204740c0812b008e07640f2810503d10066016800d002600c400c80b9002d0066006802d002602fc018811d003200740bd81b907ba02e40d7401d805a00340098031003202fc08e817b0172007404682d707ba0b0a00ec0e300460df200cc0bf023a06040b382cd04020b3c01a80cd01ad004e006802d003a00c4024801300320d7c064804703e2063c0fc81a9019a05c40b0813902a2010401f401983820b7416c82e500320b52024c02d001a00c402480af017e04740bd8187017e0154021808502e203340374049805a00c4057811f0376012c152401d803a01e2014c08702b5007608d816d0092003601680ef015a01e40168031019e03bc059804d017e003405f811d02f600740148043008e072403a81ce8053010c02381ca803b02fc00e811d030605640bd814f009e02240d580290539022605f811d0302059c02581b30376022c005404f82a60a7a00ec0bf023a05ec0bc8137003a013c0218335065201d6066810a809f0cbc0278368803b0a8402581b6801b01d400681fd040600740c5400d8112010c006814304150226021820c80eb086c10b821d0766022403a40cf805a00c405740c981920a0c08a82908193045c08c8366818f010c10440bd80060112034c271068601a419640b585de098416c806980d20652017c331067e0d0c1968089005d029602182d4813309c41968331068e046404480d080f301e4155804703a9020e17782d905920bac06c82d480ff020c03f81dc80fb))) (q (ReplayFast.packedGroup 4 0x26c092800d002a002402b81028033000c09280d500a6006407d80370075006600a8003024a04040724017802200540df4011804e00940588010802b000c09280e1006603f41c88037024d004e06a8066801b036c035400981be0492002c07d011e01b40028393000a0dcc1c140078142000e0018007017202f4001802b000d000e00380c3002a003400380b100260e4404e803101ce03d4004800301ba039c0058017016a010c034401780b601441cf40138026005600c80a28027065c006400981de0f3a003c00d001203cc00b80130126006c00a80ff000e0d0c198827106320cfc19280cd010e045c086400780860b2416a82dd05d6001c179401b81fa002200bc0310027002400680fd002a0112004c00d0312003400d801702ea002400e80130202007c1a4833106320cfc19c8325068e0204038806100ee04fc053401f80ca00f4021805d05920b9416a82eb0102041c053401d8012003400d801702ea025405d810101220164032801d01320cfa00ec04300ba0b2417282dd01520b6200dc00d0312002400b801b06860cc41388319067e033408b801d064a021c086401d812a00ba00dc0170012003400c801d018e019401e80a500860b2417782e505d6018400d401d8176024402c8065018e00f402182c905de0b94175801b8102) (q (ReplayFast.packedGroup 1 0x26c00b8011000a00c40058013001e0314039800d0001001600181250136014c062800900650006002807f0001004e0018125013e006400940098006) (ReplayFast.packedGroup 0 0x38003024a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9655 : (runProg 5 (evenMask 217) (s9655,get4 s9655 0) p9655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h52 h54 h64 h68 h74 h76 h84 h90 h94 h100 h108 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u68 Z581 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z590 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z592 68) 76) 108)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u89 := (R (R (R (R u90 (R Z1337 u74 74) 90) u92 92) u94 94) u122 122)
  have u82 := (R (R (R (R u90 (R Z1340 u74 74) 90) u92 92) u94 94) u122 122)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u72 := (R (R (R u68 (R (R Z190 u66 66) u67 67) 68) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u81 := (R u89 (R u82 (R u65 Z845 65) 82) 89)
  have u18 := (R u82 Z864 82)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u96 := (R (R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94) u128 128)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u83 := (R (R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87) u91 91)
  have u95 := (R (R (R (R (R Z1600 u79 79) u87 87) u91 91) u93 93) u96 96)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u47 := (R u111 Z2401 111)
  have u55 := (R u119 Z2825 119)
  have good : Claims4 f s9655 := ⟨⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5105 u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z2044,(R Z5477 u91 91),Z2044,Z2044⟩,⟨(R u127 (R u119 Z2862 119) 127),(R (R Z5592 u96 96) u100 100),(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩,⟨Z3862,(R Z7061 u74 74),Z3862,Z3862⟩⟩,⟨⟨(R u30 Z664 30),(R Z5185 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R (R Z5514 u93 93) u96 96),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5613 u96 96),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4953 u91 91) u96 96)⟩,⟨⟨(R u30 Z1450 30),(R Z5237 u96 96),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u127 (R u111 Z2433 111) 127),(R Z5532 u93 93),(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3707,(R Z5644 u96 96),Z3707,Z3707⟩,(R Z4977 u93 93)⟩,⟨⟨Z1729,(R (R Z5429 u91 91) u93 93),Z1729,Z1729⟩,⟨Z2703,(R Z5567 u93 93),Z2703,Z2703⟩,⟨Z3778,Z5766,Z3778,Z3778⟩,Z5007⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5113 u84 84) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z2095 57),(R Z5490 u91 91),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2940 57),(R (R Z5596 u96 96) u100 100),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3881,(R (R (R Z7077 u74 74) u80 80) u104 104),Z3881,Z3881⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5223 u93 93) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R Z5518 u93 93) u96 96),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5618 u96 96),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,(R Z4964 u91 91)⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),(R Z5243 u96 96),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R Z5540 u93 93),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3713,(R Z5650 u96 96),Z3713,Z3713⟩,(R Z4982 u96 96)⟩,⟨⟨Z1773,(R (R Z5434 u91 91) u96 96),Z1773,Z1773⟩,⟨(R u126 Z2800 126),(R Z5574 u93 93),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3828,Z5818,Z3828,Z3828⟩,Z5018⟩⟩,⟨⟨⟨(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R Z5141 u84 84),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z651 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),(R Z5501 u91 91),(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,⟨(R u57 Z3021 57),(R Z5601 u96 96),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4922 u91 91),(R Z7300 u80 80),(R Z4922 u91 91),(R Z4922 u91 91)⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5227 u93 93),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u126 Z2384 126),(R (R Z5523 u93 93) u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3413,(R Z5630 u96 96),Z3413,Z3413⟩,(R Z4969 u93 93)⟩,⟨⟨Z1614,(R Z5248 u100 100),Z1614,Z1614⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5547 u93 93),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3737,(R Z5695 u100 100),Z3737,Z3737⟩,(R Z4987 u96 96)⟩,⟨⟨Z1879,(R (R Z5441 u91 91) u96 96),Z1879,Z1879⟩,⟨(R u126 Z2809 126),(R Z5581 u93 93),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3835,(R Z6925 u70 70),Z3835,Z3835⟩,Z5034⟩⟩,⟨⟨⟨(R u30 Z655 30),(R Z5163 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5510 u93 93) u96 96),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u57 Z3034 57),(R Z5606 u96 96),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4926,(R (R (R (R Z7692 u28 28) u88 88) u92 92) u104 104),Z4926,Z4926⟩⟩,⟨⟨(R u30 Z1090 30),(R Z5232 u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u126 Z2391 126),(R (R Z5527 u93 93) u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z5636 u96 96),Z3574,Z3574⟩,(R Z4973 u93 93)⟩,⟨⟨Z1712,(R (R (R Z5418 u91 91) u93 93) u96 96),Z1712,Z1712⟩,⟨(R Z2637 u52 52),(R Z5557 u93 93),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3762,Z5734,Z3762,Z3762⟩,Z5002⟩,⟨⟨(R (R Z1950 u46 46) u54 54),(R Z5467 u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R (R Z5588 u96 96) u100 100),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,(R (R (R Z6941 u70 70) u80 80) u104 104),Z3858,Z3858⟩,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5106 u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z2047,(R Z5479 u91 91),Z2047,Z2047⟩,⟨(R u119 (R (R Z2874 u87 87) u103 103) 119),(R (R Z5593 u96 96) u100 100),(R u119 (R (R Z2874 u87 87) u103 103) 119),(R u119 (R (R Z2874 u87 87) u103 103) 119)⟩,⟨Z3863,(R (R Z7063 u74 74) u104 104),Z3863,Z3863⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z5208 u91 91) u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z5515 u93 93) u96 96),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z5614 u96 96),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4955 u91 91)⟩,⟨⟨(R u62 (R u30 Z1504 30) 62),(R Z5239 u96 96),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z5533 u93 93),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3708,(R Z5645 u96 96),Z3708,Z3708⟩,(R (R Z4979 u96 96) u100 100)⟩,⟨⟨(R u97 Z1743 97),(R (R (R Z5431 u91 91) u96 96) u100 100),(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨(R Z2714 u84 84),(R Z5568 u93 93),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3780,Z5794,Z3780,Z3780⟩,Z5010⟩⟩,⟨⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5118 u84 84) u96 96),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z2099 57),(R Z5495 u91 91),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2945 57),(R Z5598 u96 96),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4907 u84 84) u93 93),(R (R (R (R Z7132 u28 28) u74 74) u92 92) u104 104),(R (R Z4907 u84 84) u93 93),(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨(R u7 Z713 7),(R Z5224 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z2377 126),(R (R Z5519 u93 93) u96 96),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3335,(R Z5619 u96 96),Z3335,Z3335⟩,(R (R Z4966 u93 93) u96 96)⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),(R Z5244 u96 96),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5544 u93 93),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3716,(R Z5659 u100 100),Z3716,Z3716⟩,(R Z4983 u96 96)⟩,⟨⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5437 u91 91) u96 96),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u126 Z2803 126),(R Z5575 u93 93),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3829,(R (R (R (R Z6891 u28 28) u70 70) u74 74) u92 92),Z3829,Z3829⟩,Z5019⟩⟩,⟨⟨⟨Z652,(R Z5144 u84 84),Z652,Z652⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5503 u91 91),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u57 Z3022 57),(R Z5602 u96 96),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4923 u93 93),(R (R Z7302 u80 80) u104 104),(R Z4923 u93 93),(R Z4923 u93 93)⟩⟩,⟨⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),(R Z5228 u93 93),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84)⟩,⟨(R u126 Z2386 126),(R (R Z5524 u93 93) u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R Z5632 u96 96),Z3415,Z3415⟩,(R Z4970 u93 93)⟩,⟨⟨(R u30 Z1620 30),(R Z5250 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R Z5548 u93 93),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,⟨Z3738,(R Z5696 u100 100),Z3738,Z3738⟩,(R Z4988 u96 96)⟩,⟨⟨(R u97 Z1902 97),(R (R Z5450 u91 91) u100 100),(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨(R u126 Z2812 126),(R Z5582 u93 93),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3837,(R (R Z6927 u70 70) u104 104),Z3837,Z3837⟩,Z5036⟩⟩,⟨⟨⟨Z657,(R Z5165 u84 84),Z657,Z657⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5511 u93 93) u96 96),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3071,(R Z5610 u96 96),Z3071,Z3071⟩,⟨Z4927,(R (R (R (R Z7736 u28 28) u92 92) u95 95) u104 104),Z4927,Z4927⟩⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z5233 u93 93),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨(R u126 Z2393 126),(R (R Z5528 u93 93) u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3672,(R Z5639 u96 96),Z3672,Z3672⟩,(R Z4974 u93 93)⟩,⟨⟨Z1723,(R (R Z5420 u91 91) u93 93),Z1723,Z1723⟩,⟨(R u119 Z2645 119),(R Z5560 u93 93),(R u119 Z2645 119),(R u119 Z2645 119)⟩,⟨Z3763,Z5739,Z3763,Z3763⟩,Z5003⟩,⟨⟨(R Z1971 u104 104),(R Z5469 u91 91),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 Z2818 126),(R (R Z5589 u96 96) u100 100),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R (R (R (R Z6996 u28 28) u70 70) u92 92) u104 104),Z3859,Z3859⟩,(R (R Z5098 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5109 u84 84) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z2086 57),(R Z5484 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z5594 u96 96) u100 100),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64)⟩,⟨Z3868,(R (R Z7074 u74 74) u80 80),Z3868,Z3868⟩⟩,⟨⟨(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R (R Z5209 u91 91) u96 96),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5516 u93 93) u96 96),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R Z5615 u96 96),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩,(R Z4957 u91 91)⟩,⟨⟨(R u62 (R u30 Z1509 30) 62),(R Z5240 u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u111 (R (R Z2449 u79 79) u103 103) 111),(R Z5536 u93 93),(R u111 (R (R Z2449 u79 79) u103 103) 111),(R u111 (R (R Z2449 u79 79) u103 103) 111)⟩,⟨Z3710,(R Z5647 u96 96),Z3710,Z3710⟩,(R Z4980 u96 96)⟩,⟨⟨(R u97 Z1746 97),(R (R Z5432 u91 91) u96 96),(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z5570 u93 93),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3782,Z5803,Z3782,Z3782⟩,Z5014⟩⟩,⟨⟨⟨Z609,(R (R Z5119 u84 84) u96 96),Z609,Z609⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5496 u91 91),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z5599 u96 96),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩,⟨(R (R Z4908 u84 84) u96 96),(R (R (R (R Z7252 u28 28) u75 75) u92 92) u104 104),(R (R Z4908 u84 84) u96 96),(R (R Z4908 u84 84) u96 96)⟩⟩,⟨⟨Z774,(R Z5225 u93 93),Z774,Z774⟩,⟨(R u126 Z2380 126),(R (R Z5521 u93 93) u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3337,(R Z5623 u96 96),Z3337,Z3337⟩,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R Z5245 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2509 57),(R Z5545 u93 93),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,(R Z5687 u100 100),Z3733,Z3733⟩,(R Z4985 u96 96)⟩,⟨⟨Z1819,(R (R Z5438 u91 91) u96 96),Z1819,Z1819⟩,⟨(R u126 Z2806 126),(R Z5578 u93 93),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3830,(R (R Z6894 u70 70) u74 74),Z3830,Z3830⟩,Z5023⟩⟩,⟨⟨⟨Z653,(R Z5145 u84 84),Z653,Z653⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z5504 u91 91),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u57 Z3032 57),(R Z5603 u96 96),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4924 u96 96),(R (R (R (R Z7448 u28 28) u80 80) u92 92) u104 104),(R Z4924 u96 96),(R Z4924 u96 96)⟩⟩,⟨⟨Z926,(R Z5229 u93 93),Z926,Z926⟩,⟨(R u126 Z2388 126),(R (R Z5525 u93 93) u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3470,(R Z5633 u96 96),Z3470,Z3470⟩,(R Z4971 u93 93)⟩,⟨⟨(R u97 (R u65 Z1689 65) 97),(R Z5252 u100 100),(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨(R u82 Z2602 82),(R Z5549 u93 93),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3759,Z5713,Z3759,Z3759⟩,(R Z4989 u96 96)⟩,⟨⟨(R u97 Z1914 97),(R Z5458 u91 91),(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨(R u126 Z2813 126),(R Z5584 u93 93),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3840,(R (R Z6938 u70 70) u80 80),Z3840,Z3840⟩,Z5044⟩⟩,⟨⟨⟨(R u30 Z658 30),(R Z5173 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R (R Z5512 u93 93) u96 96),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z5611 u96 96),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z4928,(R (R (R Z7743 u28 28) u92 92) u104 104),Z4928,Z4928⟩⟩,⟨⟨Z1200,(R (R Z5235 u96 96) u100 100),Z1200,Z1200⟩,⟨(R u126 Z2394 126),(R (R Z5529 u93 93) u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3675,(R Z5640 u96 96),Z3675,Z3675⟩,(R Z4975 u93 93)⟩,⟨⟨Z1724,(R (R Z5421 u91 91) u93 93),Z1724,Z1724⟩,⟨(R (R (R Z2663 u83 83) u113 113) u123 123),(R Z5564 u93 93),(R (R (R Z2663 u83 83) u113 113) u123 123),(R (R (R Z2663 u83 83) u113 113) u123 123)⟩,⟨Z3775,Z5747,Z3775,Z3775⟩,Z5005⟩,⟨⟨Z2041,(R Z5475 u91 91),Z2041,Z2041⟩,⟨(R u127 (R u119 Z2853 119) 127),(R (R Z5590 u96 96) u100 100),(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩,⟨Z3860,(R (R (R (R Z6999 u28 28) u52 52) u70 70) u92 92),Z3860,Z3860⟩,(R (R (R Z5102 u84 84) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u8 8),(R (R Z5110 u84 84) u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u57 Z2089 57),(R Z5488 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5595 u96 96) u100 100),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3875,(R (R Z7075 u74 74) u80 80),Z3875,Z3875⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R Z5222 u93 93) u96 96),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z5517 u93 93) u96 96),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨(R u126 Z3207 126),(R Z5617 u96 96),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4962 u91 91)⟩,⟨⟨(R u62 (R u30 Z1510 30) 62),(R Z5241 u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R Z5539 u93 93),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3712,(R Z5648 u96 96),Z3712,Z3712⟩,(R Z4981 u96 96)⟩,⟨⟨(R (R Z1764 u66 66) u100 100),(R (R Z5433 u91 91) u96 96),(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z5573 u93 93),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3789,Z5809,Z3789,Z3789⟩,Z5015⟩⟩,⟨⟨⟨(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R (R Z5125 u84 84) u96 96),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z646 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5499 u91 91),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3020 57),(R Z5600 u96 96),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4919 u84 84),(R Z7299 u80 80),(R Z4919 u84 84),(R Z4919 u84 84)⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5226 u93 93),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u126 Z2382 126),(R (R Z5522 u93 93) u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3375,(R Z5625 u96 96),Z3375,Z3375⟩,(R Z4968 u93 93)⟩,⟨⟨Z1554,(R Z5247 u100 100),Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R Z5546 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3735,(R Z5693 u100 100),Z3735,Z3735⟩,(R Z4986 u96 96)⟩,⟨⟨Z1871,(R (R Z5439 u91 91) u96 96),Z1871,Z1871⟩,⟨(R u126 Z2807 126),(R Z5579 u93 93),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3833,(R Z6924 u70 70),Z3833,Z3833⟩,Z5027⟩⟩,⟨⟨⟨Z654,(R Z5158 u84 84),Z654,Z654⟩,⟨(R u108 Z2274 108),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3033 57),(R Z5604 u96 96),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4925 u100 100),(R (R Z7616 u52 52) u83 83),(R Z4925 u100 100),(R Z4925 u100 100)⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),(R Z5231 u93 93),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R u126 Z2390 126),(R (R Z5526 u93 93) u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,(R Z5634 u96 96),Z3572,Z3572⟩,(R Z4972 u93 93)⟩,⟨⟨(R (R (R u97 Z1706 97) u105 105) u113 113),(R Z5253 u100 100),(R (R (R u97 Z1706 97) u105 105) u113 113),(R (R (R u97 Z1706 97) u105 105) u113 113)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z5553 u93 93),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩,⟨Z3760,Z5721,Z3760,Z3760⟩,(R Z4996 u100 100)⟩,⟨⟨(R (R Z1945 u46 46) u54 54),(R Z5460 u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),(R (R Z5587 u96 96) u100 100),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,(R (R Z6939 u70 70) u80 80),Z3854,Z3854⟩,Z5045⟩⟩,⟨⟨⟨Z663,(R Z5175 u84 84),Z663,Z663⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5513 u93 93) u96 96),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5612 u96 96),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R (R Z4952 u91 91) u93 93),(R (R Z7825 u52 52) u104 104),(R (R Z4952 u91 91) u93 93),(R (R Z4952 u91 91) u93 93)⟩⟩,⟨⟨(R (R Z1363 u25 25) u28 28),(R Z5236 u96 96),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u127 (R u111 Z2430 111) 127),(R (R Z5530 u93 93) u100 100),(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3677,(R Z5641 u96 96),Z3677,Z3677⟩,(R Z4976 u93 93)⟩,⟨⟨Z1726,(R (R Z5425 u91 91) u93 93),Z1726,Z1726⟩,⟨Z2694,(R Z5566 u93 93),Z2694,Z2694⟩,⟨Z3776,Z5759,Z3776,Z3776⟩,Z5006⟩,⟨⟨Z2042,(R Z5476 u91 91),Z2042,Z2042⟩,⟨(R u127 (R u119 Z2856 119) 127),(R (R Z5591 u96 96) u100 100),(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩,⟨Z3861,(R Z7060 u74 74),Z3861,Z3861⟩,(R (R Z5104 u84 84) u93 93)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9655 ok9655)
