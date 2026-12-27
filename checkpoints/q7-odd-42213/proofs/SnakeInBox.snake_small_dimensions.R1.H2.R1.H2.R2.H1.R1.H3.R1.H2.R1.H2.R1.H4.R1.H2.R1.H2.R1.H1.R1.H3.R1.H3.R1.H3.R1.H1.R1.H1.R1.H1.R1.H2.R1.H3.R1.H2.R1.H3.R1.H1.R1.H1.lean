import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit003456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2636134 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 141300197744801) (lf 1135037413527748780) (lf 136352327729216)) (node (lf 14429708423) (lf 14832771277) (lf 2072701) (lf 14429708423)) (node (lf 11812503688) (lf 188022797295686) (lf 3506485) (lf 11812503688)) (node (lf 103366241173652) (lf 69825364418591) (lf 3187075) (lf 103366241173652))) (node (node (lf 13355786375) (lf 125907840344261) (lf 62129856946257) (lf 139652339056726)) (node (lf 8117288054694580748428) (lf 16040845519) (lf 1720444884832075838) (lf 8117288054694580748428)) (node (lf 8707709976289488437388) (lf 1117015867454570696) (lf 3244363) (lf 8707709976289488437388)) (node (lf 68723570810925) (lf 123710025179345) (lf 86871082516496) (lf 68723570810925))) (node (node (lf 112710479093893) (lf 113812943986823) (lf 9445818464107209818288) (lf 112710479093893)) (node (lf 53328528777233) (lf 114912724066449) (lf 141304358904033) (lf 53328528777233)) (node (lf 11879702673) (lf 68725718556701) (lf 3178845) (lf 11879702673)) (node (lf 139100905971885) (lf 129757741859012) (lf 116558702215196) (lf 139100905971885))) (node (node (lf 46732801122309) (lf 972891882211819716) (lf 25233924200) (lf 46732801122309)) (node (lf 55528894275589) (lf 1531274456545771540) (lf 3195139) (lf 55528894275589)) (node (lf 1482931) (lf 139103053717661) (lf 3309933) (lf 1482931)) (node (lf 140200686117039) (lf 62129722662957) (lf 139648580960286) (lf 140200686117039)))) (node (node (node (lf 9798992004) (lf 1153027620231151776) (lf 1648379043718479918) (lf 117661166649416)) (node (lf 10404369013426366930962) (lf 5436465223) (lf 1711436585126035516) (lf 10404369013426366930962)) (node (lf 1532077) (lf 123709622509781) (lf 3408193) (lf 1532077)) (node (lf 1556658) (lf 123710025162959) (lf 3416479) (lf 1556658))) (node (node (lf 1188959098322862084) (lf 117111747289221) (lf 13577312605488510992464) (lf 131956697071716)) (node (lf 10551960982613844549658) (lf 62128917192783) (lf 1153061709118554334) (lf 10551960982613844549658)) (node (lf 7449485359) (lf 16846135515) (lf 3178833) (lf 7449485359)) (node (lf 106115557187741) (lf 9445746397716005126304) (lf 1572928) (lf 106115557187741))) (node (node (lf 7674638256168252850316) (lf 13893165191) (lf 1007699) (lf 7674638256168252850316)) (node (lf 106113677910173) (lf 5839167571) (lf 141304224751841) (lf 106113677910173)) (node (lf 12953460909) (lf 139103322218715) (lf 3408225) (lf 12953460909)) (node (lf 9298023808194401632412) (lf 129757741613220) (lf 136349911810076) (lf 9298023808194401632412))) (node (node (lf 99516339626117) (lf 972891882211819656) (lf 2056315) (lf 99516339626117)) (node (lf 12148056197) (lf 117112149942421) (lf 3514795) (lf 12148056197)) (node (lf 1466515) (lf 53332690034775) (lf 3375473) (lf 1466515)) (node (lf 140200551866527) (lf 13429734148748914294828) (lf 123157382692916) (lf 140200551866527)))) (node (node (node (lf 11074084997) (lf 1613893) (lf 140203907735759) (lf 139651399532616)) (node (lf 981871590655615122) (lf 7449731143) (lf 139104127525053) (lf 981871590655615122)) (node (lf 7315365933) (lf 136904298930391) (lf 3227973) (lf 7315365933)) (node (lf 12685107355) (lf 1843297) (lf 3359103) (lf 12685107355))) (node (node (lf 110510650499205) (lf 1026937276964839556) (lf 132507192107217) (lf 136355548954736)) (node (lf 10805829775) (lf 62128917192721) (lf 1148555359906676926) (lf 10805829775)) (node (lf 16040468655) (lf 53332555817045) (lf 3473749) (lf 16040468655)) (node (lf 139100906021021) (lf 1876195) (lf 1835104) (lf 139100906021021))) (node (node (lf 1220755) (lf 12101532530700077023300) (lf 2056419) (lf 1220755)) (node (lf 106113677893777) (lf 14698586323) (lf 141304224555201) (lf 106113677893777)) (node (lf 132504104607917) (lf 139103053766813) (lf 3539297) (lf 132504104607917)) (node (lf 69823216705567) (lf 1949894) (lf 109961766567966) (lf 69823216705567))) (node (node (lf 810733704834072708) (lf 1794255) (lf 8523833435) (lf 810733704834072708)) (node (lf 125905692565637) (lf 990910679573217428) (lf 3326235) (lf 125905692565637)) (node (lf 33538661834773) (lf 53332690001951) (lf 3359091) (lf 33538661834773)) (node (lf 140200551768223) (lf 139104396091597) (lf 138550545711156) (lf 140200551768223)))) (node (node (node (lf 13221666949) (lf 46734143692805) (lf 17114718383) (lf 123159664394326)) (node (lf 103914654638235) (lf 16040730831) (lf 1139548160517701820) (lf 103914654638235)) (node (lf 12684992677) (lf 136903762026697) (lf 3424585) (lf 12684992677)) (node (lf 68723570860085) (lf 12986944728738600452128) (lf 3506559) (lf 68723570860085))) (node (node (lf 86321394720901) (lf 1468216364308684806) (lf 132507057660081) (lf 139654620758136)) (node (lf 1318945) (lf 114912858284177) (lf 141304359002305) (lf 1318945)) (node (lf 62126769446957) (lf 68725987057749) (lf 3424599) (lf 62126769446957)) (node (lf 106115557073053) (lf 13134568226422340206660) (lf 2064508) (lf 106115557073053))) (node (node (lf 1728659) (lf 110514274869385) (lf 1859763) (lf 1728659)) (node (lf 1008894837821505680) (lf 1744981) (lf 141303419248833) (lf 1008894837821505680)) (node (lf 132504104607889) (lf 123709890863261) (lf 3391845) (lf 132504104607889)) (node (lf 12953575599) (lf 66527500738633) (lf 125354929586206) (lf 12953575599))) (node (node (lf 1302675) (lf 6241787981) (lf 16980598971) (lf 1302675)) (node (lf 1441956) (lf 1761367) (lf 3309867) (lf 1441956)) (node (lf 33538661720085) (lf 52232909938719) (lf 3424633) (lf 33538661720085)) (node (lf 106115691421857) (lf 139104127590573) (lf 117660629778496) (lf 106115691421857))))) (node (node (node (node (lf 1106053) (lf 106115557105825) (lf 1957999) (lf 138551351017536)) (node (lf 1761439) (lf 14832738501) (lf 1711436586065690716) (lf 1761439)) (node (lf 483375) (lf 14564384967) (lf 3178813) (lf 483375)) (node (lf 99517749035156) (lf 69825364353055) (lf 3219847) (lf 99517749035156))) (node (node (lf 1171591) (lf 125908377215173) (lf 62129856913489) (lf 136354475212896)) (node (lf 8117414157133615939732) (lf 16040714383) (lf 1720444884831944766) (lf 8117414157133615939732)) (node (lf 1433647) (lf 1117015867454554312) (lf 3260747) (lf 1433647)) (node (lf 68723570810909) (lf 141302345490593) (lf 1277980) (lf 68723570810909))) (node (node (lf 918828892453707908) (lf 14430052551) (lf 1153054011731607728) (lf 918828892453707908)) (node (lf 53330676293661) (lf 132506252353741) (lf 141304358904001) (lf 53330676293661)) (node (lf 16174686383) (lf 105181121531399715726917660) (lf 3277149) (lf 16174686383)) (node (lf 139100905971869) (lf 129757741858980) (lf 117658213859356) (lf 139100905971869))) (node (node (lf 99516339626131) (lf 7969930299079227113608) (lf 2097401) (lf 99516339626131)) (node (lf 12148121765) (lf 1531270608053633044) (lf 3326211) (lf 12148121765)) (node (lf 12550840499) (lf 139103053652125) (lf 3211631) (lf 12550840499)) (node (lf 140200686117023) (lf 68727060930637) (lf 105565196386356) (lf 140200686117023)))) (node (node (node (lf 4630814725) (lf 9445602264933595480224) (lf 17114734831) (lf 125357748158536)) (node (lf 102815008792731) (lf 6376005711) (lf 139105067180221) (lf 102815008792731)) (node (lf 12483674284) (lf 119311441764553) (lf 3506497) (lf 12483674284)) (node (lf 8120705077) (lf 122610245099679) (lf 3441021) (lf 8120705077))) (node (node (lf 9731907719) (lf 125908377182341) (lf 13577312605488510992432) (lf 136354743648356)) (node (lf 86441664369572614550798350) (lf 53331750395977) (lf 1153061709118554302) (lf 86441664369572614550798350)) (node (lf 7449600047) (lf 14832853147) (lf 3375445) (lf 7449600047)) (node (lf 139101174472891) (lf 9445746396616225063072) (lf 1638472) (lf 139101174472891))) (node (node (lf 7674638256168252850312) (lf 14430036103) (lf 1007667) (lf 7674638256168252850312)) (node (lf 123705863954589) (lf 6107603027) (lf 141304224751809) (lf 123705863954589)) (node (lf 11879686289) (lf 123709890977949) (lf 3440993) (lf 11879686289)) (node (lf 9298023808193998979228) (lf 15973761222) (lf 138548935098396) (lf 9298023808193998979228))) (node (node (lf 117108525670533) (lf 972891882211803272) (lf 8523849851) (lf 117108525670533)) (node (lf 15369412773) (lf 121510599237781) (lf 3383707) (lf 15369412773)) (node (lf 12550824083) (lf 69825498701915) (lf 3408241) (lf 12550824083)) (node (lf 12819226783) (lf 139104396091621) (lf 125356405981236) (lf 12819226783)))) (node (node (node (lf 13221568645) (lf 46734412161093) (lf 140203907735727) (lf 117661971955796)) (node (lf 981886983952621714) (lf 7449862223) (lf 1153060609606910172) (lf 981886983952621714)) (node (lf 11879686309) (lf 136903762043081) (lf 3227975) (lf 11879686309)) (node (lf 16845873339) (lf 53332690051153) (lf 3383707) (lf 16845873339))) (node (node (lf 13490004101) (lf 1630279) (lf 132507192107185) (lf 138554572243056)) (node (lf 10671579279) (lf 101553901350691461298487312) (lf 141304359002361) (lf 10671579279)) (node (lf 16040583343) (lf 68725987057755) (lf 3490133) (lf 16040583343)) (node (lf 106115557138605) (lf 1876069) (lf 1867876) (lf 106115557138605))) (node (node (lf 12013707411) (lf 12101532526851584983048) (lf 2056403) (lf 12013707411)) (node (lf 123708011454621) (lf 14295916691) (lf 141303956250849) (lf 123708011454621)) (node (lf 12953460881) (lf 123709890928845) (lf 3309923) (lf 12953460881)) (node (lf 12953575611) (lf 15973761222) (lf 116558836432926) (lf 12953575611))) (node (node (lf 954848892909928580) (lf 14631420108) (lf 8523833403) (lf 954848892909928580)) (node (lf 125906229436549) (lf 972894631594852500) (lf 3359007) (lf 125906229436549)) (node (lf 4094074917) (lf 69825498701903) (lf 3252619) (lf 4094074917)) (node (lf 9371810785588751483038) (lf 139104396091565) (lf 139650057355316) (lf 9371810785588751483038)))) (node (node (node (lf 13221798021) (lf 55531042086981) (lf 16040714415) (lf 125358687682646)) (node (lf 121506572181645) (lf 14966972615) (lf 1153060608667254972) (lf 121506572181645)) (node (lf 11611185293) (lf 136904298930377) (lf 3490121) (lf 11611185293)) (node (lf 35738221977645) (lf 1585320401457250336) (lf 3539327) (lf 35738221977645))) (node (node (lf 95118293082253) (lf 1468220762757849094) (lf 1153054011731837136) (lf 139654889193596)) (node (lf 53328528793629) (lf 132506252353743) (lf 141304358969585) (lf 53328528793629)) (node (lf 62126769446929) (lf 53332555767837) (lf 3473751) (lf 62126769446929)) (node (lf 139101174472877) (lf 13134568226422340206628) (lf 2080894) (lf 139101174472877))) (node (node (lf 1220629) (lf 114912455614601) (lf 1728691) (lf 1220629)) (node (lf 1008911880453079196) (lf 51132995625029) (lf 9482770506747171700960) (lf 1008911880453079196)) (node (lf 8855301943827497320592) (lf 139103322218653) (lf 3424613) (lf 8855301943827497320592)) (node (lf 12953575583) (lf 66528037642313) (lf 131951999451166) (lf 12953575583))) (node (node (lf 14429708435) (lf 6241755205) (lf 17114816731) (lf 14429708435)) (node (lf 11812503688) (lf 1540282755446358086) (lf 3326251) (lf 11812503688)) (node (lf 11363464594523139899412) (lf 69825364451359) (lf 3449251) (lf 11363464594523139899412)) (node (lf 141300197744829) (lf 1135039063399366860) (lf 123158187999296) (lf 141300197744829))))) (node (node (node (node (lf 1204357) (lf 869299194305052832) (lf 69826572574799) (lf 139650862661696)) (node (lf 1761415) (lf 15906480325) (lf 1711436586065690684) (lf 1761415)) (node (lf 163831125229612) (lf 14967038151) (lf 3350935) (lf 163831125229612)) (node (lf 846776247694688404) (lf 123710025195735) (lf 3375485) (lf 846776247694688404))) (node (node (lf 1630343) (lf 117111478853765) (lf 62129856716849) (lf 138553498501216)) (node (lf 8117414157133615890572) (lf 1712209) (lf 1720444884026638398) (lf 8117414157133615890572)) (node (lf 4228259887) (lf 6376104027) (lf 3293515) (lf 4228259887)) (node (lf 95507501207548606221221916) (lf 141302345441441) (lf 1294366) (lf 95507501207548606221221916))) (node (node (lf 927828394321764486) (lf 13490512007) (lf 1153054011597390000) (lf 927828394321764486)) (node (lf 53330676293649) (lf 132506252353737) (lf 141304358772929) (lf 53330676293649)) (node (lf 106114751783057) (lf 105181121517887267174711324) (lf 3318163) (lf 106114751783057)) (node (lf 139100905906333) (lf 125909249589412) (lf 123155772080156) (lf 139100905906333))) (node (node (lf 117108525670547) (lf 936859236700815496) (lf 17181909208) (lf 117108525670547)) (node (lf 11611185285) (lf 12544200348022960848916) (lf 3350935) (lf 11611185285)) (node (lf 12148170899) (lf 9298167940976811278492) (lf 3285391) (lf 12148170899)) (node (lf 12819325087) (lf 68727060930605) (lf 109963242962996) (lf 12819325087)))) (node (node (node (lf 9463472261) (lf 1153027620231053472) (lf 16175194319) (lf 131954818023496)) (node (lf 120407194837147) (lf 7449747535) (lf 141304224653501) (lf 120407194837147)) (node (lf 1417261) (lf 136903762043093) (lf 3522881) (lf 1417261)) (node (lf 4228358203) (lf 140202699612319) (lf 3473789) (lf 4228358203))) (node (node (lf 13490004103) (lf 954875284611965060) (lf 13577312605488242360368) (lf 138553766936676)) (node (lf 10551960982613844549646) (lf 62128917192777) (lf 1153061709118423230) (lf 10551960982613844549646)) (node (lf 7449468943) (lf 9224371956933029675162) (lf 3391829) (lf 7449468943)) (node (lf 103916399665309) (lf 1859683) (lf 1736788) (lf 103916399665309))) (node (node (lf 7674638256168252833928) (lf 963883583378350214) (lf 811091) (lf 7674638256168252833928)) (node (lf 106113677910161) (lf 6107619411) (lf 141304224686305) (lf 106113677910161)) (node (lf 16174686381) (lf 139103053766869) (lf 3490145) (lf 16174686381)) (node (lf 1564735) (lf 1949922) (lf 98966650126366) (lf 1564735))) (node (node (lf 117110136348821) (lf 181425459019852) (lf 8389615707) (lf 117110136348821)) (node (lf 15369281669) (lf 121510330671253) (lf 3211529) (lf 15369281669)) (node (lf 1482805) (lf 53332690001999) (lf 3457393) (lf 1482805)) (node (lf 17114325167) (lf 132507057823949) (lf 131953475846196) (lf 17114325167)))) (node (node (node (lf 11074117765) (lf 55530505183301) (lf 132507191861423) (lf 123159530176596)) (node (lf 1286173) (lf 14027448519) (lf 1153060609606910140) (lf 1286173)) (node (lf 12685025453) (lf 123709622493385) (lf 3342663) (lf 12685025453)) (node (lf 9224227824150620029082) (lf 1585320401457348688) (lf 3408255) (lf 9224227824150620029082))) (node (node (lf 13490069641) (lf 47834058006599) (lf 141303419363537) (lf 139654083887216)) (node (lf 12819095707) (lf 123709085573321) (lf 141304359002353) (lf 12819095707)) (node (lf 1071961176731410574) (lf 68725718605909) (lf 3359063) (lf 1071961176731410574)) (node (lf 106115557138589) (lf 59930162520133) (lf 1966192) (lf 106115557138589))) (node (node (lf 1269907) (lf 12101532530700077023240) (lf 2056371) (lf 1269907)) (node (lf 123708011454609) (lf 14698602707) (lf 141303956250817) (lf 123708011454609)) (node (lf 16174817457) (lf 139103322218709) (lf 3342691) (lf 16174817457)) (node (lf 106115691405471) (lf 66528037642341) (lf 117658348077086) (lf 106115691405471))) (node (node (lf 954862087519248530) (lf 1679437) (lf 17114833147) (lf 954862087519248530)) (node (lf 1026919682631049348) (lf 990909030104334484) (lf 3522847) (lf 1026919682631049348)) (node (lf 4094074901) (lf 69825498701855) (lf 3375481) (lf 4094074901)) (node (lf 1581121) (lf 132507057627309) (lf 109964048269376) (lf 1581121)))) (node (node (node (lf 4764803079) (lf 11953940561512800755716) (lf 1144046262788145326) (lf 131955757547606)) (node (lf 121508719730829) (lf 16040714439) (lf 2089087) (lf 121508719730829)) (node (lf 15906218149) (lf 1008925627905638600) (lf 3162443) (lf 15906218149)) (node (lf 68723839311925) (lf 1585320401323032608) (lf 1179664) (lf 68723839311925))) (node (node (lf 112710479126669) (lf 118211393167559) (lf 1153054011731837104) (lf 112710479126669)) (node (lf 53328528793617) (lf 123709085556937) (lf 141304358969569) (lf 53328528793617)) (node (lf 11216124826914795126800) (lf 68725987057693) (lf 3490135) (lf 11216124826914795126800)) (node (lf 139101174472861) (lf 13134550210374361710628) (lf 86871887822876) (lf 139101174472861))) (node (node (lf 46732801122323) (lf 119310502125705) (lf 137454121795762) (lf 46732801122323)) (node (lf 1351717) (lf 51132995624981) (lf 9482770506746634698944) (lf 1351717)) (node (lf 3959857203) (lf 139103053717709) (lf 3457381) (lf 3959857203)) (node (lf 17114341567) (lf 1941613) (lf 136350046027806) (lf 17114341567))) (node (node (lf 1761427) (lf 7315497029) (lf 17114816699) (lf 1761427)) (node (lf 1343624) (lf 188022797295698) (lf 3326257) (lf 1343624)) (node (lf 103915996881045) (lf 69825364418639) (lf 3473785) (lf 103915996881045)) (node (lf 106115691323553) (lf 1080994217999302828) (lf 125357211287616) (lf 106115691323553))))) (node (node (node (node (lf 1204359) (lf 1153027620231151792) (lf 69826572574767) (lf 116561655005256)) (node (lf 117658348568710) (lf 1695823) (lf 1711436586065559612) (lf 117658348568710)) (node (lf 1433773) (lf 999917878962176198) (lf 3375425) (lf 1433773)) (node (lf 103366241058964) (lf 140202833862875) (lf 3391869) (lf 103366241058964))) (node (node (lf 1122313) (lf 125907571875973) (lf 62129722499121) (lf 139653010145376)) (node (lf 1302559) (lf 53331750412361) (lf 141304358887615) (lf 1302559)) (node (lf 3288719375) (lf 14967087323) (lf 3342667) (lf 3288719375)) (node (lf 106115557187765) (lf 9445746397716005191840) (lf 1474612) (lf 106115557187765))) (node (node (lf 6493974569610265067656) (lf 14430101703) (lf 1007715) (lf 6493974569610265067656)) (node (lf 88521357631633) (lf 132505178546321) (lf 141304224751857) (lf 88521357631633)) (node (lf 132504104607919) (lf 123709890978005) (lf 3375457) (lf 132504104607919)) (node (lf 9298023808194401697948) (lf 1062975421309026468) (lf 131951865233436) (lf 9298023808194401697948))) (node (node (lf 117110136283283) (lf 972888033719779464) (lf 2040024) (lf 117110136283283)) (node (lf 15369347237) (lf 1531274456545656852) (lf 3416479) (lf 15369347237)) (node (lf 1532083) (lf 1826911) (lf 3342703) (lf 1532083)) (node (lf 17114325179) (lf 68726792429645) (lf 117659824472116) (lf 17114325179)))) (node (node (node (lf 10000343173) (lf 1153027620096835744) (lf 16175194287) (lf 138551887888456)) (node (lf 837756402579759250) (lf 6375989319) (lf 141304224522429) (lf 837756402579759250)) (node (lf 7315267629) (lf 123709622509769) (lf 3547567) (lf 7315267629)) (node (lf 12819341499) (lf 140202699514015) (lf 3506557) (lf 12819341499))) (node (node (lf 9731907717) (lf 1026932878649892996) (lf 13577312604388730732592) (lf 139653278580836)) (node (lf 10805829787) (lf 53331750363153) (lf 1153061708313116862) (lf 10805829787)) (node (lf 12819243183) (lf 1810525) (lf 3424597) (lf 12819243183)) (node (lf 139100906021045) (lf 23757357155) (lf 1753174) (lf 139100906021045))) (node (node (lf 1204243) (lf 1646665) (lf 1666398938913718322) (lf 1204243)) (node (lf 123708011454623) (lf 14430150867) (lf 141304224686273) (lf 123708011454623)) (node (lf 106114751766673) (lf 121510733455517) (lf 3514795) (lf 106114751766673)) (node (lf 69823350956063) (lf 1851590) (lf 105563719991326) (lf 69823350956063))) (node (node (lf 117110136283269) (lf 1695949) (lf 8389615675) (lf 117110136283269)) (node (lf 125906229502117) (lf 990910679573217476) (lf 3293467) (lf 125906229502117)) (node (lf 3557187621) (lf 69825498701911) (lf 3482023) (lf 3557187621)) (node (lf 17114325151) (lf 132507057823917) (lf 136351522422836) (lf 17114325151)))) (node (node (node (lf 11074183301) (lf 55531042054213) (lf 17114718415) (lf 138552693194836)) (node (lf 51129237069845) (lf 14966989007) (lf 1153060609606779068) (lf 51129237069845)) (node (lf 15906250925) (lf 136904298930389) (lf 3408201) (lf 15906250925)) (node (lf 1548349) (lf 1585320401457348640) (lf 3441023) (lf 1548349))) (node (node (lf 900799099506311300) (lf 47833655336967) (lf 141303419363505) (lf 138555109113976)) (node (lf 14966841503) (lf 132505178595529) (lf 141304359002337) (lf 14966841503)) (node (lf 1450033) (lf 53332555767885) (lf 3408215) (lf 1450033)) (node (lf 139101174472885) (lf 55531981545509) (lf 2031736) (lf 139101174472885))) (node (node (lf 1466515) (lf 12101532530700077006856) (lf 1859795) (lf 1466515)) (node (lf 864779649745649808) (lf 14698569875) (lf 141303956119745) (lf 864779649745649808)) (node (lf 16174686353) (lf 139103322218701) (lf 3375461) (lf 16174686353)) (node (lf 140200686117051) (lf 62129454227529) (lf 123155906297886) (lf 140200686117051))) (node (node (lf 954862087519248516) (lf 5436448837) (lf 16980599003) (lf 954862087519248516)) (node (lf 11812503688) (lf 990910679573102740) (lf 3162411) (lf 11812503688)) (node (lf 3557072917) (lf 69825364451415) (lf 3408249) (lf 3557072917)) (node (lf 11806208975238779502624) (lf 139104127590605) (lf 116561118134336) (lf 11806208975238779502624)))) (node (node (node (lf 1122439) (lf 117111747322053) (lf 1974385) (lf 138552827412566)) (node (lf 6936696433977169445004) (lf 13893165199) (lf 1720444884832075870) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 1117012018962530504) (lf 3195211) (lf 15906349229)) (node (lf 68723839311901) (lf 123710025212065) (lf 85771570872336) (lf 68723839311901))) (node (node (lf 95118293049477) (lf 13893181639) (lf 1085498367919390896) (lf 95118293049477)) (node (lf 53330676293663) (lf 132505178579145) (lf 141304358969537) (lf 53330676293663)) (node (lf 12953460911) (lf 68725718556749) (lf 3539287) (lf 12953460911)) (node (lf 103915996946589) (lf 13134568226422339960868) (lf 109961632350236) (lf 103915996946589))) (node (node (lf 46732801187861) (lf 119310502109321) (lf 2039929) (lf 46732801187861)) (node (lf 55528894341157) (lf 1531274456545771588) (lf 9482761497348356702400) (lf 55528894341157)) (node (lf 3557187603) (lf 121510330736797) (lf 3506533) (lf 3557187603)) (node (lf 106115691307167) (lf 68727060930661) (lf 138549069316126) (lf 106115691307167))) (node (node (lf 1302663) (lf 7315628109) (lf 16846119099) (lf 1302663)) (node (lf 1441928) (lf 188022327492678) (lf 3391797) (lf 1441928)) (node (lf 103366241173668) (lf 52232641437727) (lf 3506553) (lf 103366241173668)) (node (lf 141300197744817) (lf 1135039063399170220) (lf 131954281152576) (lf 141300197744817))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f603480e9030d 0xbf231fc46b0945 0x46c04f46418592 0x112416f46438232) (w 0x78408546458906 0x112425141d783ae 0x15662c4855883c3 0x161a323c5930a69)) (q (w 0x192e2a486498b12 0xf32326c3970906 0x11d4249464f88b2 0x194e2c985908ca3) (w 0x121c25186558b0a 0xbca32bc46b0702 0x42a32cc06f044a 0x16b20eac1d503be))) (q (q (w 0x77e2db85ab0632 0x16dc2d5831b0b61 0x16442c985748cb7 0x11d425c84968cbb) (w 0x14d42c9852a8cbf 0x177406786008cc3 0x15c422746638c46 0x160c28f444f89d6)) (q (w 0x15c623a84968a3f 0x1644332c5930a8d 0x125a334c39b0ccf 0x19ae25b84750382) (w 0x142c274854d0735 0x19b622683bc89d3 0x1524337c5890a59 0x199633285348ce3)))) (q (q (q (w 0x7da2a6c54f0a99 0x11ac24f44e989d2 0x14be2bd852e8ce7 0x128a33ac449093d) (w 0x87c17746698cd2 0x19e623a84948cef 0x42a2b8c4b70ae1 0x554107467b8292)) (q (w 0x15a62c985688cfb 0x149233fc3eb0935 0x41413684f90a8a 0x1a0e209810a8d03) (w 0x61a342c155040d 0x6dc24b468781c6 0x41427284fa8d13 0x1a2e0e1849689f7))) (q (q (w 0x42a346c1610301 0x162427f468f8226 0x15742b7853089ff 0x15761de82e30a63) (w 0x16262da83d50b65 0x42a348c1c30301 0x153c299469383ce 0x1a5625984628a67)) (q (w 0x15e21d1c3a3092d 0x19bc2bb46978af6 0x1a6e23884a28d33 0x41234ec4770659) (w 0x15a42c844f989f2 0x1a2e1ad868a8ad3 0x111234fc69908c1 0xbf2350c3f3029a))))) (q (q (q (q (w 0x13ac29a859103c2 0x1a42275c39b0a8e 0xdbc275453582c2 0x16462bd858a89d7) (w 0x1172348c2230789 0xc64233447f88fe 0x1a9605f85a48d47 0x1024136851f0ac5)) (q (w 0x14e62bd85388a3f 0x15ec28c45638b2e 0xffa12ac2550a96 0x14661e083c5023a) (w 0xffc08b811d0201 0x6bc0e0810a87ff 0x139c2c384868d4f 0x192e32584868d53))) (q (q (w 0xeea355c5730a41 0x5840c146ad888e 0x1ac61b782fa8d5f 0x1ace04683510659) (w 0x42a35ac3f70785 0x128a0d8c1b1038a 0xdd433446b78cce 0x13942714669839e)) (q (w 0x139622683b889c7 0x161235cc16708b9 0x153c29e46bb8c8e 0x1af603185348a7b) (w 0x120a35fc0690a69 0x11ac24346c188d6 0x1b160e982088d87 0x10f414a83f504e5)))) (q (q (q (w 0x192c1cb46c78886 0x1b2623e810a8c97 0x75228dc54f0a35 0x324107820d0372) (w 0x1b2e158839a8a9f 0x162a366c21705bd 0xf7421f46cf8a5e 0x1b4e13e84828da3)) (q (w 0x3bc36ac16102fd 0x1b6622383b88daf 0x42a290c52104d9 0x6b408541a7834e) (w 0x112424341ad837e 0x139c296858705be 0x14b62b7856c89cf 0x60228bc5590a2d))) (q (q (w 0x4640c0456d802e 0x161e26384628adf 0xf0a36dc4cb08c5 0x112c25146dd87f2) (w 0x1b7e19d83968897 0x12aa370c1670329 0xb2435846e388ea 0x1b9611583c48d63)) (q (w 0x1b9e18086650735 0x8ac17b46e986e2 0x1bb618684668dd7 0x1bbe0d180bb0c95) (w 0x1212378c3df0905 0x1bc2379c3e50342 0x6cc0d346f58b1e 0x72608c81c8834f)))))) (q (q (q (q (q (w 0x71e0e381090395 0x85c24486cf05bd 0x1bde16782f28397 0x1be61c081cf0945) (w 0xc72367c6cf090d 0xb8237dc247047e 0x15a421646fd8682 0x1bfe26984628ad3)) (q (w 0x41e083810903e5 0x21a0f9c3b1079d 0x156a380c0050006 0x1c0e1df84850b22) (w 0x1b52382c389060d 0x1c1e0b0856d8ada 0xb82384c07d0011 0x42a330c6410cc2))) (q (q (w 0x119a0d4c1a90372 0x3740c3431b8636 0x1c3614e841c8e17 0xf32129c51704a5) (w 0x7640d445178762 0x1b12387c20d041e 0x5440a3810b0352 0x15ec2ad46c58e1e)) (q (w 0x14c629883b88ab7 0x15ee0d183410cad 0xf4a388c3df0909 0x1c0a389c4030466) (w 0x722381c21707be 0x7260c18181031e 0x118424385910af1 0x15d22c8c46b0af3)))) (q (q (q (w 0x197423047158c8e 0x118438a82fc8cbb 0x74c08547158592 0x65604581948e2f) (w 0x62238cc5630c81 0x197431f471b83ba 0x3c00881868cbb 0x118434c82e08e3b)) (q (w 0x1c7e1f584948d33 0xf3a390c12f0d1d 0x11640c147238042 0x138e27180008e4b) (w 0x1a4a393c1d90311 0xd04243469383da 0x1cae07981828e53 0x1bf204bc0970151))) (q (q (w 0x1cbe164872d8d3e 0x11822b7c56f0305 0x65c38547318aee 0x1436287850c8e17) (w 0xe0437c856305f9 0x1b24255456388d6 0x1cd616282688e67 0x1cde06781d50419)) (q (w 0x42a39cc35505e1 0x1bf239dc1bb0356 0xb24330473d80be 0x1cfe23587028cc3) (w 0x1be227ac50f09e9 0x104c364450f88d6 0x14423a0c4af095a 0x1aae10e826d0d56))))) (q (q (q (q (w 0x1d0e0d98151041d 0x1b2408581e90959 0x183c10b862c83d3 0x1d1e1c0863e8e8b) (w 0x1cfa3a4c02d01fd 0xcf4377473f87ae 0x1c0e1eb87028ddf 0x412000c4e10001)) (q (w 0x1474136410589ee 0x13de291826c89c3 0x9b228ec52504d9 0x15541d7426d8a4e) (w 0xebe2a983ae8a47 0x412279c59309e5 0x160427041058b02 0x62c1800089c3))) (q (q (w 0x144a288c5730a21 0x159427b45138ae6 0x13be2a284ee89ef 0x13c228ec5450a39) (w 0x141427e44f18a0a 0x141605f866889fb 0xbdc16982250011 0x9aa292c35505e2)) (q (w 0x622293c2c50446 0x47c24b45458392 0x4bc0ad455387fa 0x3f408980f48aab) (w 0x5940c145658e92 0x102c21e457381d6 0x18bc10b86108b03 0x164e07481828b07)))) (q (q (q (w 0xf542f5466982c2 0xf64317474b8bda 0xf6c305474d8c22 0x154c249460b87aa) (w 0x194423a82ef050a 0xf642f5455386aa 0x79c39045eb8bca 0x193c07f80fd0312)) (q (w 0x102c1e646518816 0x5140a787168e9f 0x8323a8c20f0412 0x111c241475383b2) (w 0x1d562ac86490776 0x11340c380dd0779 0x113617382df00b6 0x11323abc11d07f9))) (q (q (w 0x12b2226c66f0ab2 0x514085475988ea 0xdac34d414f829e 0xe2c16a86b28eb7) (w 0x7742f0438b88ee 0x78417046b383b6 0x15242a3866f0ca6 0x100c2164549872e)) (q (w 0x1d7e23c84968ebb 0x13233bc35d0ced 0x1d62018c0390062 0x78c10547618972) (w 0x7460e884a28ec7 0x6923b2c46b0e21 0x136a082c1050a06 0x696107820503ba))))))) (q (q (q (q (q (q (w 0x140e1ef83390ea9 0x12823b3c0850e11 0x1d8a092c1250252 0x138429447638986) (w 0x1da60f787588a53 0x1a323b1c0c90ec5 0x102c221476b836e 0x2ae04480aa8edb)) (q (w 0xee23b7c1b70da9 0x224054477184fe 0x2a636c84848113 0x12b4258840b09bd) (w 0x1dd61ba865c8ee7 0xfa628e856107d1 0xf32204c5670811 0x9541ce4561881e))) (q (q (w 0xb2e16582de84ab 0x159e26181d70e81 0x5440a381d70e65 0x10cc24a47338986) (w 0xbcc141822e8867 0x1d06002806705e2 0x192a3bbc40f07a1 0xdac290477988d6)) (q (w 0x194c31f477b86e6 0x1dfe19c83968efb 0x1e060a881470215 0x1136226819709cd) (w 0xbca3c1c23d04e5 0x19c4170478580ce 0xe5a3c3c3970ce3 0x199c24f47898a9a)))) (q (q (q (w 0x7ac0c44667872e 0x1b40d681808f17 0xa6614c841c8f1b 0x19bc1f3821b0c89) (w 0x11242bc43e78c92 0x152c34b84608af3 0x9323c7c3970a97 0xc16012829b060a)) (q (w 0x10a3c8c0550125 0x10e024804b001a 0x1a62025c0c30dbd 0xe7c1d146998592) (w 0xe8e1aa82f6873f 0x1d4a3c9c3eb0925 0x19f40d5873b0f02 0x85c22687308cfb))) (q (q (w 0x1cce2058732889b 0xbf23cac3ed0889 0xe5c2a387978c8e 0x1e6e1ee83b88f33) (w 0x16523cec54b0735 0x68c31f846b0d52 0x12e437146a9867a 0x1e861ed84608f3f)) (q (w 0x1e7233ec4cf0cf9 0x11923cec3db055a 0xcec2a447a38996 0x1e9e32386408f4b) (w 0xe72232c4c708c9 0x1c941e2454b8a96 0x1e9e3d385468f53 0xa4420384730d01))))) (q (q (q (q (w 0x194c17d84a50946 0xdd43ce47ab8c8e 0x17c33047ad8176 0x2fc1b8839a8f5f) (w 0x1ece2ba84608f63 0xf02226c3d90899 0x4cc0c447b58762 0x1ee60b081888f6f)) (q (w 0x14142a384490f2d 0x12fc23145058736 0x1ade35b83968f77 0xb3c17747bd88d2) (w 0xc4e18984668f7f 0x82425781310351 0x1f062a780c903c6 0x12bc25687b70d91))) (q (q (w 0x88c17747c38d26 0xb1422247c5862a 0x1f2629882e28f8f 0x7ca3e5c31108cd) (w 0x85c17347cd804a 0x1f3e1d8845c85cf 0x1f46177801905e1 0x1b2a025c36f0095)) (q (w 0x8fc1e547d3817a 0x1f5e07581868fab 0x126a254c40b0951 0x6f424b47d9837a) (w 0x1f7611182f28fb7 0xfe423a81bb0929 0x1f8625987588fbf 0x19da3f1c0bf072d)))) (q (q (q (w 0x9aa33bc2cf0616 0x88c17b47e5856e 0x1fa616982f08fcf 0x1a723f5c3b10789) (w 0x13443444385870a 0x1a7612183d08d13 0xb7a3f6c2b70885 0x1fc619c87ef8d3e)) (q (w 0x1efa3f9c3d908c1 0x115c1e047bf8446 0x1fde07586ae8feb 0x10723fcc03301f9) (w 0x4fc33d47fb8262 0x1ff60a180fe8cf7 0x1ffe0b0806d0305 0x20060de84cf0935))) (q (q (w 0x200e02e806109c5 0xe12273c33909cd 0x9ca16ac34905aa 0x42a1c2c2b5057a) (w 0x125c249811f031e 0x5400680f6900b 0x5c00780f6801b 0x6860d08486802b)) (q (w 0x201e22881bd0929 0x192a404c53d0c81 0xc02325c33d033e 0x3fa405c3d10466) (w 0x45407b480d803e 0x52407c0e30daa 0xab412a4811822a 0x164e037859284ab)))))) (q (q (q (q (q (w 0x204e074800f01f9 0x1f7233ac67505f9 0x1b8a40ac2cf0616 0xa1411646e38816) (w 0x206625e8462902f 0x206e235836f093d 0x20761e6829d0499 0x1fb240fc22305e9)) (q (w 0x9141e747ed8822 0x208e07281009043 0x2072412c1670311 0x1902413c1f30762) (w 0x9e41a2482986de 0xb1418a83aa9057 0x6560b38194905b 0x19d2417c0250499))) (q (q (w 0x62422c83010e26 0x12e43ef471386de 0x1b8e25a86e28fbf 0x149a3dfc30b0f7d) (w 0xc542924527862a 0xf9e19f83e68a4b 0x154a2b2c0030ac9 0xdbc2824553896e)) (q (w 0x1d400280768a0b 0x1de169874080eb 0x1dba2b2c02d0ac9 0xcdc136474181c6) (w 0xa1424d48318662 0xea4162831e850b 0x70424d4833874e 0x14741d7483587e6)))) (q (q (q (w 0xcfc36982de906f 0x164a369c6490cde 0xdc4310459382c2 0xdbc2f0483986ea) (w 0x183241cc8390baa 0x182e305862907b2 0x1c42306c6650601 0x3042de46298d5a)) (q (w 0x2f42cf45a18b42 0xe522cfc5a10176 0xea22d0c3390f4e 0x1da161c2c306b2) (w 0x129203bc0670ae6 0xf8434043598ad2 0xea61de83bb04fa 0xe5a1f0c45705e9))) (q (q (w 0x16ba2b4c39b04f2 0x147a186c5b7061a 0xe6c2b48425051a 0x20c41cc451f8252) (w 0x4e4212840509f6 0x147c0fb43998252 0x140427f854d0a12 0xdd43ad84a5017e)) (q (w 0x4dc07c44ff839e 0x112c27f817b01ba 0x13a2280c1cf06ea 0x147e23381df055a) (w 0x16d42b9c5870b71 0x62c31f851f0ccb 0x14040e780bf06ea 0x1ab631f86648a3f))))) (q (q (q (q (w 0x2c28880df0439 0xb8c15685210d02 0x101c20284e90ad2 0x1d6c25281e10d5a) (w 0x142433784a308e6 0x147c0fb850b0a9a 0x2fc27f817b0a02 0x16dc0e783750896)) (q (w 0x13dc2a1400b8316 0x20ac02e808882f7 0x13842788541012e 0xe6c2b4828d04da) (w 0x153428384f3072e 0x62c2db40978a16 0x73c1ba86ac843b 0x13d427780888897))) (q (q (w 0xe6409c855109f2 0x2fc02f805d0896 0x4a425184730eb6 0x2261ba81cf094a) (w 0xbf422f830d0b59 0xe6c2a3864708ce 0x12940f080bf084a 0x2243328375039e)) (q (w 0x129405f809703ee 0x128c239875b0c7e 0x87400581cf06ea 0x49c02780aa8017) (w 0xac09e80090206 0x9b42ce84f109fa 0x1a8c2d582a7055e 0x12142d68427021e)))) (q (q (q (w 0x11ac37783390666 0xd42ce402b86ea 0xab409d804f8b56 0x15a401585730b6a) (w 0x3fc07c80110736 0x7dc09b839709ea 0x15340e7859b0a1a 0x2c2ca86490b32)) (q (w 0x62c2db8375017e 0xae15683588017 0x2261b483310f0d 0x25e1f882bf0875) (w 0x9ca055c4e304d9 0x82a081c36306a2 0xa0c142410f81a2 0xf7c1e385b2824f))) (q (q (w 0x22094c45907ba 0x1d2407f81398066 0x3fc00880f8827b 0x87612983b88417) (w 0x10a2078c0f10791 0x194c202849f0516 0x94e2be852d0aea 0x98a141c6930961)) (q (w 0x841264285801e 0xcce1f28680861b 0xd6623683350905 0xb8a1ccc3150e69) (w 0xcd416543e5842e 0x14a415942cb842e 0x11bc0cc84848567 0x10ee19b839c884f)))))))) (q (q (q (q (q (q (q (w 0x832225c279085d 0xb24369446d83b6 0x138603586ea890b 0x19b2274c2590791) (w 0xa2c21644ef842e 0x1dc416f428b8526 0x150c1a1421b8436 0xb2c11c429389ee)) (q (w 0x8e6271851504da 0x1dac3b7801700e5 0x32406985d68597 0x86411a80aa8687) (w 0xa2414884288157 0x74623981d08433 0xa2627182390a45 0x128a148c76b0b4d))) (q (q (w 0x20da214c473031a 0x1cec32f4235846a 0x8dc055442d8b72 0xb2417f80ab8426) (w 0x10ba239c37900ba 0x11cc355827704fa 0x9de1bc80610516 0xc94149827f0895)) (q (w 0x7743b0427f8516 0xc960ee84ac8517 0x200c136828f05fd 0x20cc2da426d8592) (w 0x8dc17f428f8b62 0x112e22883c0885f 0x1692239c1a7030d 0x1a62271c5b1019e)))) (q (q (q (w 0x1c2c24444f18672 0x130414744f38eaa 0x1a9a147c5bb0b6a 0x15bc0c082830f6e) (w 0x13e60b0847509ef 0x11d433586930959 0x16c42dd85b9096e 0x76c3dc44fd8b4e)) (q (w 0x1b5227fc5a90b4a 0x1f0c280c0e30366 0x13ca283c4c502c2 0x141c2d844f38c92) (w 0x13fc1b883670b52 0x5e424444ff8b76 0x130c2da850307be 0x15dc2d186490f82))) (q (q (w 0x169c278846100be 0x13fc1b385b90b4a 0x11f433d44f18b52 0x138c2628325041a) (w 0x9ca271c6b30b62 0xa3c16184110696 0x138a147c5b10b6a 0x1c6a161c4f106ce)) (q (w 0x16c4262832508aa 0x4fc0d443258b52 0x104610682090697 0x13c606981dd098a) (w 0x16ec16183710649 0x15da161c3670b52 0xc961ef846109e6 0x13640aa87430e6d))))) (q (q (q (q (w 0x60c094848889e7 0x16cc3eb80eb032e 0x13fe07587a88253 0x192416f82110251) (w 0xb2423085770cde 0x6cc2b3412980b6 0x4a42da85b30fae 0x16ec2dc805b06ce)) (q (w 0x6a2094c6990586 0x55425787630826 0x652209c1e30986 0x4fc0a4867b0d92) (w 0x65606481e3034a 0x48c237827d0665 0x65c0d484870912 0xe4422f81948247))) (q (q (w 0x16d4091805f0b46 0x168c2bb86490826 0x16943f8805f08c2 0xda416485b90b4e) (w 0x6561b3837106da 0x12bc21e83ef03ad 0x13142da828f02aa 0x16ea0d2c5b101a6)) (q (w 0x4dc10741e389c6 0xdfc1bc82770246 0x191c29682df03c6 0x15d42be866f0c92) (w 0x34c0d284610aee 0x169c262805f0b46 0xb642dc85b30b62 0x6541b3845f05f2)))) (q (q (q (w 0xb0c09482c90b76 0x39c1f783c28247 0x48e09186988253 0x65607383ef0791) (w 0xa2a091c1230b51 0x812091c12306ce 0x16ea0d2c1d50cf6 0x6ac33d41238246)) (q (w 0x8240e9867a83ab 0x19ec3a941e3841e 0x83e0f181ab0e76 0x42a091c1230b51) (w 0x7d43b94277904a 0x1a4c0c4427d88be 0x9f4228874e851f 0x7bc0fa845f09be))) (q (q (w 0xe441b883670b4a 0xb0e0ce848884fb 0x62213ec27d0245 0x16940f784ad08aa) (w 0x16ec13e837106ce 0x61c08f87c684fb 0x13043e180e3029a 0x1b3419285ab0b6a)) (q (w 0x5842d885bb0b66 0x16c13e83670fee 0x11842bb866f0d32 0x62c2d3427d8592) (w 0x9f613e8123064b 0x584199c1ef0311 0x9f613e85b886d3 0x13da1b6c3f704e5)))))) (q (q (q (q (q (w 0x16ec23a869900b6 0x9f613e836702c2 0xde62d1805f0b4d 0xae615c823f04c9) (w 0x6241bfc459079d 0x48c13e83248827 0xa9409b875c8247 0x9f6132820b07a2)) (q (w 0xa3a1b4c3690bbd 0x5840e186d501c6 0xce41b883690b46 0x3fa0e1c1230676) (w 0xf7c1df415782ae 0x11be07587ea86d3 0x5840dfc1bf051d 0x7c4078692895f))) (q (q (w 0x1a3403180090312 0x137e0b084af0c7a 0x168a0dfc1bf0d19 0x137e091834109be) (w 0x7b434981ad0d0d 0x70c26f84fc89c7 0x70e091832f06ce 0x2cc0d88141008d)) (q (w 0x11e01c80a1014a 0x1c6a059c1c30b4d 0xdfe11981c386fe 0x15d432382c905fe) (w 0x62c2fd44df88c2 0x2cc091833909be 0x50c0a6810a89bf 0x12e40c585a889ef)))) (q (q (q (w 0xd9c2dc85a50ed2 0x137c2d880b306e2 0x13f603f800889bf 0x16a209dc13b04fd) (w 0x2cc0c585a309e2 0xa2c2d4427f89be 0x9fc1a0818b0b72 0x2ce059812306ce)) (q (w 0x42a091c0eb0da9 0xb2a0f2c1eb03ca 0x6f40f1427f80a2 0x75423644df81a6) (w 0x1c5405985ba83ab 0x4fc0a482768167 0x1a9a13bc1dd040e 0x25c24a84450262))) (q (q (w 0x1b5204bc3f1057e 0x31436543f181c6 0x2940a081b088db 0xf6160803d009a) (w 0x168c03180690011 0xb061628442809b 0x140e1f9814d0b01 0x113a283c01f01ed)) (q (w 0xa442dc43b7876e 0x22c0d242918b52 0x22e10281490146 0x6960d381d90f71) (w 0x1fc284c0790011 0x78a288c6690a17 0x75626880cf03aa 0x113a26fc4d109bd))))) (q (q (q (q (w 0x76438b4235846a 0x147e0f281888a2b 0x240748725079d 0x15d432382ff0466) (w 0x1fc03c84610592 0x148e05983810b4a 0x132294c5110b49 0x1cbc2a0c5a500fe)) (q (w 0x150e059805b0702 0xb64028881300e5 0xdbc2a18293012a 0xdf41bb869904f6) (w 0x19bc164805b05c6 0x148c05984610aee 0xa4e20384a084f7 0x10be2ba8647085d))) (q (q (w 0x148e353812f01ed 0xb2423583350469 0x9ee13d8714846b 0x150e0f9870d0a2d) (w 0x16d213dc27b0b4d 0x134426685a90276 0xe9c2dc82570052 0x32c19f827909da)) (q (w 0x16c42d2826d0002 0x17402f806106f2 0x191c28d852d05c6 0x15fc2be842f0cde) (w 0xb2423085770aea 0xdbc1b3827b02da 0xcbc05983770702 0x93c22f82f9063e)))) (q (q (q (w 0x616487ef05b2 0x4f2014c18b04f5 0x22c0d4813f00f2 0x32c01485a903b6) (w 0x16c1bc85a50b56 0x11842bb866f05c6 0xe0413d816d0592 0x619780010166)) (q (w 0x22e2dc81d50b51 0xb242d880010fdd 0x1b12000c0b306de 0xed441b413b89b2) (w 0x2ac0af823484db 0x5542a740ab842e 0x2ac17f415f89b2 0x191c235848506ee))) (q (q (w 0x9f42da40ab8592 0x242d1815f0066 0x15f429685ab0b52 0x11842bb866f0e7a) (w 0x8cc01482c904f6 0xb2403f807905fe 0x15d405586470422 0x2cc13d84610aee)) (q (w 0x57e203842a8157 0xe042d280ab0001 0x2cc1b785b10166 0x5c4136844e8157) (w 0x2ac2c886990d82 0x1924000837d06ee 0x15dc2ba846b090a 0xb2413d80b308c2))))))) (q (q (q (q (q (q (w 0x16c404585a48003 0x2cc1c0836f0052 0xcc13e40018002 0x1e417f80090466) (w 0x600087148053 0x2ae2dc84df0b45 0x2ce10580f501f1 0x5c60aa84cf040d)) (q (w 0x78e0f1834b0e1d 0x3e211ac1610a89 0xfc04f826d822a 0x6240f280b50c86) (w 0x32c03f80790012 0x20741e740b580b6 0x9e617c824f0197 0x1c341e6427b80fe))) (q (q (w 0xc6c13d85e4863f 0x2d422c80010bde 0x176a05ac05b0a22 0x65c2e8873f0dfe) (w 0x60418d80dd0bb2 0x173435781610fee 0x8d41bc427b8bba 0x12040fa827b016a)) (q (w 0x16c4000805b0702 0x132423140b586de 0x14442f785f104f7 0x14d42ef434b8002) (w 0x14442f443778b9a 0xde21a5c3770696 0x2d41a5805b0a52 0x2d602d836f0702)))) (q (q (q (w 0x6fe0b081bf0c71 0x8cc01383df0439 0xf4407f8635075a 0x18bc30886ff079a) (w 0x6240f6812f0b06 0x60418d81ad0f6e 0x40b087f7037e 0xd2e01283ce843b)) (q (w 0x17cc00088190bdd 0x12f43e1421d843a 0x14d40df856f0c76 0x7b440241bf82c2) (w 0x1f8425b847506b6 0x6fc2f785f30be2 0x189a0dfc001043a 0x6b40c481ed1072))) (q (q (w 0x8760b085110302 0xd6e2f983330b99 0x82c07e81310d1d 0x116413c85e50066) (w 0x12c40b4800902ce 0x7bc03f835b08aa 0x17cc2f483710b9a 0xd9c17c81bf043a)) (q (w 0x8d427c85ba837f 0xde41b381f500b6 0x2d602d80b5037e 0x16da0dfc2c90ac5) (w 0x18fc2dc421d8002 0x58429a8189039a 0x12042a2427980b6 0xef21adc1f502c2))))) (q (q (q (q (w 0x111c13d862d0e8a 0xddc37c852886ef 0x3743fb831b06b6 0x14f42cc82790d5e) (w 0x16c32085370ab2 0xd0419c85c486b7 0x12c31243778d86 0x12c2eb437d8b96)) (q (w 0x10940fb43a78b7a 0x12c35287b10b8e 0x7ac25283a70b62 0x161c3538189039a) (w 0x9e41ad837706fa 0x143432485470b32 0x14fc29b86470a7a 0x8740c081970c82))) (q (q (w 0x2d605a805b02c2 0x169a0fbc31d08cd 0x7b42dd40b5816a 0x5840c081ad0312) (w 0x15bc14785ba84f3 0x1e621adc05b02c2 0xd6c2d34377817e 0x6d42e740b5816a)) (q (w 0xd6e0b081810a22 0x15bc2d281610a3d 0xdf60b0805b0702 0x73429e85990945) (w 0x180c23581890c82 0x5840c08535036a 0x18fc0e68188874f 0x14f42cc829102c2)))) (q (q (q (w 0xa4602d837d0c82 0xd0c26b81db0821 0xdbc1c085e90b9a 0x34c26b81e28687) (w 0x4ac088810486fb 0x19cc2438483031a 0x41623583390c7e 0x166408286db0be1)) (q (w 0xdf42f488090b1e 0xde42f180950686 0x1812082c2910bde 0x69a0c6c1b5095e) (w 0x5840c085a90e4e 0x1eec2f9429180b6 0x41414885ef0bc6 0xfc205ac001016a))) (q (q (w 0x4160f581e5035a 0xb24025833b0ce1 0xa460be85228097 0x14403983330e01) (w 0xcce0b082f905b2 0x16e416485630b49 0x21a1a1c5350a22 0x624082812f0a0e)) (q (w 0x5f60be8161035a 0x15021bec06305f2 0xea21dac2c90ac6 0x111c2388407080a) (w 0x166437c81d1094a 0x190429b853d0ab2 0x16942c383810b6a 0xae21dec5b90b66)))))) (q (q (q (q (q (w 0x15543fd826f0462 0x3fc1e884c9063a 0x10462c3846308ce 0x13f43dc81cd0779) (w 0x1b5409180dd076a 0xd0c031806906fa 0x5f21a1c21d012a 0xc6c2c1417d80c6)) (q (w 0x10dc1d684dd0aba 0x118c07f83d1079e 0x7c34984110c5e 0x13f404387b9004a) (w 0x1b5409180dd01c6 0xb2417c82d902fa 0x9e41bec06900c6 0x8740fa80b50686))) (q (q (w 0x1bec12e824c84f3 0x119c07f83d10992 0xbe416c834388c6 0x1a9c39087b7101a) (w 0x6040fa81c9031e 0x87413c86af02c2 0x7921dac1610312 0x1c041dec1891022)) (q (w 0x104602880730e0e 0x58417c82d9076a 0x1edc1a1427984f2 0x8d40c786a70e42) (w 0x60417c82d90312 0x3fa11ac6af02c2 0x1ee400f818f0e42 0x5843578181046a)))) (q (q (q (w 0x1440018072846b 0xed628a81888687 0x6d40b0817f01c6 0xe9a0dac0010c02) (w 0x6041ad818d0702 0x100c1e8418d82c2 0x190429e8599094a 0x940e685cf0702)) (q (w 0xd6e00487b900fe 0xd6c1d3c5150f71 0xe9c1be435b81c6 0x5f436a80e306b6) (w 0x634034806305f2 0x18e13c80b5036a 0x121c235871b0c71 0x1a340bec161032e))) (q (q (w 0xd0437e85330b1e 0x18aa0c6c76b0c6e 0x13cc09186310de2 0x163c311866302fa) (w 0x1bf4330853306de 0x18e431b846b0682 0x1c0419982cb014e 0xb6402883430012)) (q (w 0x18042e4818d05f2 0x8d2053c2c90002 0x58417c82d90822 0x15bc1da40a7814e) (w 0x1c1c039417d82c2 0x29c0be8051034a 0x2d413c806305b2 0x1ce08c826c80c7))))) (q (q (q (q (w 0x3fa031c0630b4d 0x39c36e40a7861a 0x55e01a8156816b 0xdda0bec1430201) (w 0x1054220418d86e2 0x69635384910286 0xf0a0dac4cd0f25 0xfe4085423587d6)) (q (w 0x9e6068820484db 0x3f2165c6d90de1 0x50407c433381d6 0xd0e1ef85b48283) (w 0x205a092c12502bd 0x661e283c30032 0x4f20afc02d01f9 0x8c4132435b8262))) (q (q (w 0x4c43fd829904de 0xb43a4824507a2 0x1ff412e877686ef 0x58c071810a86fb) (w 0x6b40c3c181030e 0x104629882de874f 0x104429984470de9 0xea2208c3df05be)) (q (w 0x34c0f143a9888e 0x69615d81a483c7 0xa2220ac5610215 0xee410c823700ba) (w 0x156c29682ff05c6 0x162c2c686470a5e 0x1c0c38880e10b0a 0xf7c0e5833f042e)))) (q (q (q (w 0x8dc11c40e18592 0x14cc2b582ff0432 0x155c2af85590c8e 0x1f241dc805d00c2) (w 0x72c19f80e1088e 0x1761ef82c9042e 0xa2030c4d30b69 0xda42d582110aca)) (q (w 0x161432382c90e06 0x1634296858b0ab6 0x3862dd846b0e22 0x5dc0b783b705c5) (w 0x14bc28785a501c2 0x1c442c2858b0ca6 0x5b416485bb08d6 0x18c25e8061033a))) (q (q (w 0x1862d9821d0b72 0xf22070c4170499 0x209a0b7c0ed044e 0x158c17c85a500fe) (w 0x9441341778592 0x5dc2dd41cb83e6 0x87425e80610636 0x1aec32040618b72)) (q (w 0x5de19c836f0d86 0x16c210cc3710fc5 0x14b4014423780c2 0x16ac2c2858d0c8e) (w 0x104402e82c30422 0x12ec03f85b507be 0x5dc0c685bb0b4a 0xb2419c8063033a))))))))) (q (q (q (q (q (q (q (q (w 0xa610e82370b66 0x2202ec12d0d01 0x17c025412d804a 0xa601485b882ef) (w 0x8e600480ed0ff1 0xc742d2807900fe 0x63423382f905b2 0xa411b82c90672)) (q (w 0x16a42dc8061043a 0x16c410e84d70053 0xc60a9803080c3 0x167211bc4d50b69) (w 0xab415885ab0062 0x16841bc80b9054a 0x16ec1b786610f32 0xb2403f80790012))) (q (q (w 0x108424140318672 0x16642dd846b1036 0x168429b853d0c92 0xbe401888390c82) (w 0x18c11b833902da 0x18410e8029097e 0xdbc33040298b72 0x19ec0ff88248063)) (q (w 0x8de14e830c80c3 0x118a144c2bf0889 0x1a02014c21d0052 0x97407f40df81be) (w 0x5d400542b1879e 0xf61b1803c8587 0x6d60da84510469 0xfdc110844b0925)))) (q (q (q (w 0xfcc28a820685ff 0x13242d8436382aa 0x16ea1b4c21d0052 0xa410e836f0966) (w 0xb640fb43b786d2 0x87401484c905f2 0x8fc3fd864e8773 0x6c0f2827d0312)) (q (w 0x2401987f901ca 0xee42b28079027a 0x12cc031816d0766 0x14ec2968029098e) (w 0x9f610e83b70c82 0x145c2a1807906b5 0x9f42d98467063a 0x12cc26482f905b2))) (q (q (w 0x1694014821d098e 0x87401484c70b6a 0x18c1b481750016 0xa410e84cb0b52) (w 0x87426385b482eb 0xaa402e427d8052 0x7440cd80ad094a 0x2fc00581cf0a0a)) (q (w 0x11c00b80fc80bb 0x1fc03c8009005e 0x168c2d2859d018e 0xa413e846d00ba) (w 0xcc419b833b065e 0x14fc27a83690cc2 0x14f42cc86470a8e 0x5d403183b70c82))))) (q (q (q (q (w 0xa410e84cb0b52 0x87401484b30b76 0x1ed407a81408053 0x12340e281b10072) (w 0x9cc04680a30142 0xae408180c7007a 0x7342a4403d806a 0xa4231821c808f)) (q (w 0xfe41c781e880bb 0x6c424b84950206 0x40c17f408d88ea 0x1f841c6838f04e6) (w 0x1d62046c08d03e2 0x28623a84ab0542 0x1d4410681ab029d 0xf42056c1db019a))) (q (q (w 0xfcc0eb40c7881a 0x40e36d85a8819b 0xea20a0c40d0885 0x12942518407080a) (w 0x40c10e414f83a2 0xcec1b787ae82eb 0x1b8c066843c838b 0xf12066c7330816)) (q (w 0x8b20f4c22701e6 0x40c2db4127824e 0x13ac15286a08207 0x5a40c481cd0a2a) (w 0x55433e80b9027a 0x103c39d836283e3 0x7c42d887c70582 0x4fc103420d82aa)))) (q (q (q (w 0x127410ec5430a2a 0xaa60b4818884fb 0x6ac33d813d0a2a 0x16cc1d880b504fa) (w 0x16ac10685b507aa 0x19e20d5c1750206 0x10b439d832706da 0x1d643cf80a10832)) (q (w 0xf542d987df03ae 0x6ac2dd80cd0b6a 0x28608181750902 0x1e7a0d5c67b01fd) (w 0x10641e6420d8832 0xb241b7879884fb 0xec405a821c8583 0x3b409383c0843b))) (q (q (w 0x49e1d8823507d6 0x182a17fc2d90b66 0x87624e82ff043a 0x16d406681270e99) (w 0xf6c1ec82d9043a 0xfac2d940cd849e 0x55439d840f087a 0xf6c1ec80cd0b6a)) (q (w 0x28608181750142 0x62403080570279 0x16241d880b50a2a 0x5d408180a1099e) (w 0xf6c2da40cd8b56 0x40c05084cf019a 0x11e437040a182ea 0x40e0988516819b)))))) (q (q (q (q (q (w 0xed2093c31f079d 0x8320bac1610e82 0x75e39d81bb03ae 0x1452106c3fd0931) (w 0x7c01b421d8e82 0x40c20d80a685ff 0xec41e785430a2e 0x28605085a8814f)) (q (w 0x42a063c23f018d 0xadc0a0410384fa 0x9f61f9810a8283 0x114423c85610936) (w 0x10343ea431f892e 0x11dc1a884988663 0x114423c841486a3 0x126c23c826c86b7))) (q (q (w 0xae20d8c1b1092e 0x34c09d426d806a 0xae61ba87d28277 0xd8a05fc0bf0a09) (w 0xb340444363899e 0x9de25c82768113 0x2320d2c4cd0349 0x1a542dd408d8966)) (q (w 0x126c23c827c859b 0xf42ce427d892e 0x6c2a3801708da 0x190400486470ff2) (w 0xdbc050807900fe 0x118c00dc5870b6a 0x165c29c86b0807b 0xd413284a50466)))) (q (q (q (w 0x8442ce82a50846 0x151c171846d0f62 0x66c19b87ab0a56 0x2c0e780890f0e) (w 0x17401e85a50d4a 0xdbc16485a30b6a 0x16ac2c380a102ee 0x5de32d84668113)) (q (w 0xb340bb80890b4d 0x4141bb80868113 0x18a082c6bf0d7a 0x16641cd84a50846) (w 0x1904323853d0a8e 0x5b40b08189039a 0x97c1e4406386de 0x48c19980eb091a))) (q (q (w 0x168c08281888337 0x118c233819b0096 0xb64240857302c2 0x1a542dd869505f2) (w 0x22405081770b56 0x119c13d831c8113 0x22412782f905b2 0x1a9c1f840898b6e)) (q (w 0x5840c481ed0d26 0x5de06185a2820b 0x118c044801b06f1 0x6e2d585b1059a) (w 0x1741eb84650b69 0x16cc00d824f063a 0x16ea00dc2d905f2 0x2241bc808d007a))))) (q (q (q (q (w 0xb6417c801b03ee 0xb0c2dd401b8b62 0x169405085a70d2a 0x9ec04485b10036) (w 0x7ac35280628037 0x58435385b10312 0x284044805b0d1a 0x16ec2c385b50036)) (q (w 0x6e2db827b0d2a 0x1a340d784f701fd 0x1763538186807b 0x1a4a031c2450011) (w 0x22625a86e30a06 0x23627b86c70205 0x2820cdc36f0f2d 0x16ea0d7c01b064a))) (q (q (w 0x13429a41eb8112 0xf4401281ed8b46 0x14f42cc84a50806 0xb241b7804b05fa) (w 0x5840c481cd0142 0x12e0d781eb0b62 0x16940c6833b03d9 0x7943bb80210b62)) (q (w 0x16c2b7805d007a 0xb240b081890096 0xeaa025c0a1035e 0x9cc1a4880506fa) (w 0x794345809701ae 0x31c0ab86a106b6 0x16cc1ec85ab058a 0x40b08189099a)))) (q (q (q (w 0x2840d7804b03ea 0x1d7c08540978036 0xc341e840a18d4e 0x9ca063c40f0ffa) (w 0xd5c228871f034a 0x3ac0da82350692 0x6bc02584cd012e 0x25e22884968097)) (q (w 0x6c000804b0b11 0x11640b381028037 0x150a025c6930312 0x9640f940d78266) (w 0x1ad41998013045a 0x3ac16c83b108de 0x16ea00dc01b035e 0x40e1b3836f0516))) (q (q (w 0x16740de80c10b45 0x2e40ed80ad0412 0x16740de87508183 0x169405d80bd0b46) (w 0x1f62060c0b90182 0x103c221415786c2 0x1b9400b82f6834b 0x80c0d241af8456)) (q (w 0xb14416831f0e76 0x9ca0dac4d106aa 0x2920f5c34d06ba 0x1a4201cc03900d6) (w 0xd2c065406b8762 0x82c08e80f48197 0x4bc085411d81f2 0x194c201867483db))))))) (q (q (q (q (q (q (w 0x8cc2a383d10c8e 0x8261b786e70736 0x5a41e787d100c5 0x1112031c45908b6) (w 0x2ca115c15506c6 0xc7c0aa81cb0376 0x2ce2688355036a 0xf341e787b70e19)) (q (w 0x25e24b809708aa 0x8b61d880ed0dc9 0x112424f84031015 0x191c1b7819b046b) (w 0x39407e419b8ca6 0x1fc03c800903ca 0x35e06b851684bf 0x16a20ebc1d704ed))) (q (q (w 0x7e40c44277864a 0x25c10780630517 0x194c11a82fc80c7 0x2cc2da40978c8e) (w 0x25c2ba846107b6 0x16b40ea85a50702 0xbe40eb85bb0036 0xf640e585b28167)) (q (w 0x40c04b857508c2 0x16ec12780b30b62 0x18a059c2f903ae 0x13441aa81b5062a) (w 0x40e0b4800880c7 0x8b42a182450f6e 0x6d62c481f30a2e 0x11840da84cf03e1)))) (q (q (q (w 0x18c2d8819b0aea 0x6c2d680b30b56 0x18e13b81d70b76 0x1e42ce802f0011) (w 0x1694062825f00fe 0x116405f82090312 0x32c2dd85a9055a 0x1b6c2da81df0b62)) (q (w 0x119c13d86a30d2a 0x16b403185b70b0e 0x1f9a017c01b05f2 0xe0404b40b3862a) (w 0x134410740bf8aea 0x6d604b87b2818b 0x1f720eac4fb0811 0x75e1f582230fea))) (q (q (w 0x7c61a682d105dd 0x5fa104c45b0311 0x1cec13e423581c6 0x106c12483d284ef) (w 0x9ee02880708493 0x9ca050c8350141 0x5ec1a242498492 0x9f60b6802e82f7)) (q (w 0x9f42d481750b4d 0x996111826482eb 0xa3a0bac18b02e9 0x220e0c1610382) (w 0x6d42dd427d80ce 0x4160ba85a7020a 0x164c294807f04f9 0x4141b885a500c6))))) (q (q (q (q (w 0x6dc10e817080c7 0x2840a181a4820b 0xbc08285a882e3 0xd6c21b8432820b) (w 0xf4407f803d0522 0x1fc012801f020e 0x5840c480890012 0x164c19080770113)) (q (w 0x1ddc12c82f280ef 0x19c01e805d06fa 0x1dc2c9808905a6 0xe4422f82f9005e) (w 0x209201ec10503ea 0x17f203bc1ab03a6 0x18a044c5ff07aa 0xba01ec03d0b12))) (q (q (w 0xa74417806b01d6 0xbe401e851703e6 0x9ac0108260807b 0x41622d828a80c7) (w 0x9ca0bac06f0011 0x16c20d2c2b7057e 0x115c410403d807a 0x12643ab81848357)) (q (w 0x149412486a6836b 0x115c168821f036a 0x1ce41d1845308b6 0x5c20dac31506aa) (w 0x1d2210fc4cd058a 0x9a42a982b50ff6 0x91401681ab07a2 0x6d4033806f0012)))) (q (q (q (w 0xaec06341ab843e 0x13341aa80a102e2 0x16ec0e085708143 0x5c6017803d06aa) (w 0xbc29480bf08c1 0x2fc2d241b582e2 0x1bc004807f08c2 0xbc0b881b500ce)) (q (w 0xc541aa81aa80df 0xbe4050802e817f 0x2fc037860b007a 0x3ea01ec03d005e) (w 0x42c391864f0262 0x1be0b281630012 0x28601e87f7005d 0x1bc1e1848b08b9))) (q (q (w 0x48c1d880b501d6 0x11bc11680a105d2 0x1e2201ec03d005e 0x1a6c0a7406f865e) (w 0x2fe14b82848143 0x3ee31284d30c65 0xf3c2068303105d 0x2640474131879a)) (q (w 0x125c05780550322 0x23c0c884968133 0x6ec24d408f88ee 0x15404740af87e6) (w 0x1f6c268834905aa 0xd2426884770106 0x11dc2688098811f 0x41424b40998692)))))) (q (q (q (q (q (w 0x4141cf832c820b 0x2641a4847709a2 0x1c0417f80fe8133 0x33c04780990406) (w 0xb4043409981aa 0x80c0c4816901fe 0xd2404c849703f2 0x33c04784d108ee)) (q (w 0x19ec103408f818a 0x1a240db821d08f2 0x2662688355005e 0x314069827f0ed5) (w 0xc1a04cc02f0132 0x2642d740c5847a 0x82c01b80fe8133 0x19ec10180cc81a7))) (q (q (w 0x83c048820b03fa 0x1f4042800909a2 0x2ac04a81f50116 0x16ba045c08f0902) (w 0x22c04c408f8036 0xe2418780c48117 0xf1422b83068123 0xdcc20284a4812b)) (q (w 0x2e0ce800a8133 0x1aba055c39103ed 0x58438380e9077a 0x5340f240c58a16) (w 0x100421f40cd8416 0x63c39084dd01ab 0x179c0c08183091e 0xe5c2a386470602)))) (q (q (q (w 0x41619781071072 0x17942f382ad0dd1 0x1a4c2b785ed0b9a 0x145c0c481050976) (w 0xa5418b823308c6 0x145c11782f500ae 0x9341378005053a 0x1640288319004a)) (q (w 0x1603c86a503ea 0x191202bc57905c1 0x1cb2082c21307c6 0xc1a0a7c3410af2) (w 0xcfc08241638622 0xefc0bc80a8820b 0x19bc2ac864907ca 0x2341e540a9842e))) (q (q (w 0x102c228847b08fa 0x1132046c4c10952 0x13bc16f41658682 0x13720b8c66f0ab2) (w 0x5140d4419180ba 0x6ae1238704828b 0x1560288055013d 0x1e120dac32b0125)) (q (w 0x55407c41b785a6 0x9ac15e83fe8377 0x220b7c22702de 0x1db2029c01700a6) (w 0xfd414441c18982 0x9bc138836483eb 0x7e61b7877883ef 0x1ee040807b0011))))) (q (q (q (q (w 0x1d42001c00300e1 0x1e52040c70f028a 0xfb43da4145857e 0xf0421885168407) (w 0x12a103c2230762 0x1a7c02b42138226 0x87636c84a280af 0x1e3a087c159021d)) (q (w 0x7411d415987b2 0x9da00ec25104ae 0x904132421f899e 0x19417a4227805a) (w 0xa11dc22305a6 0x1a0c1414003800e 0x8f6099841c800f 0xf92120c2250ecd))) (q (q (w 0x19bc10b83df09ca 0x4540f642498ab2 0x3de07b81ed831e 0x9463dc85010a29) (w 0x95e07488130d5d 0x352061c0c30c95 0x1ddc063826f052a 0xf3422c878d0286)) (q (w 0x11fa063c6a30dda 0x14434640d585ae 0xec402c845d0326 0x47c0c2405982c2) (w 0x42a077c0ef0786 0xf3402880ef0f6e 0x1660b083b100b2 0x3cc0f480190e55)))) (q (q (q (w 0x1643e680088033 0x660b083b10032 0x22077c6e50011 0xec41a580ef01e6) (w 0xf3a00cc01900b2 0x67c2d140598496 0x14540d386d681df 0x23e04785ac81e7)) (q (w 0xbcc177834f0005 0x19c0ba411f85a2 0x6160d9823482eb 0x1182079c1d901e5) (w 0x85c0b8419387aa 0x69e267822a82e3 0xf420b7c03302dd 0x16220d9c29b0542))) (q (q (w 0x8ae13582210ca2 0x2402580510add 0xaf4115802d0066 0xc940b0838704e6) (w 0x8ac2b185ba8457 0x16e40d980010592 0x6fc2dc41b38036 0x534025422b8036)) (q (w 0x16ec00c85890382 0x40d983a10456 0x2dc3dc41b3864a 0x2de19281b30b4a) (w 0x16ac1ec80190b65 0x419280b70367 0x6ce0d98324816f 0x97a0e0c0190649)))))))) (q (q (q (q (q (q (q (w 0x8d603c807f0272 0x1ee42dd822b0b4a 0xc940e08589011a 0x23600080b70366) (w 0x2de1c087190e8d 0x17d405b82350b9d 0x17f43dc83d9039a 0x6c00c82510c06)) (q (w 0x22205bc08d0002 0x3e40a681150246 0x18143dc869301c6 0x404680b704a2) (w 0xd9c1bf82fa8113 0x163c2438469095a 0x68c29585330c8e 0x168c0ee86fd0682))) (q (q (w 0x169c26284f106f2 0xb2400d85b90b76 0x68c36740b78112 0x168c235873d0682) (w 0x78c2d381158b72 0x2dc04482c90036 0x7c15480088367 0x136407f820b01ae)) (q (w 0x2dc24e81b300c2 0x55408e84448367 0x17ac3a582c509b2 0x45409d85888383) (w 0x6c05b81b30382 0x16a404480010592 0x5a411c4089811a 0x2de1108202811b)))) (q (q (q (w 0x4562dd87ed04e5 0x195a0d9c777074d 0xaac21d41c1867a 0x8ae23586f08407) (w 0x75211ac4030879 0xe540958421051a 0x1fa2095c65d0ce6 0x97c0c441d580ca)) (q (w 0xf5c01442398e02 0x96618b84668497 0xa41eb81cb0c59 0xe4407d82590c2e) (w 0xc6c307861f08c6 0xd1c3e240fb8f96 0xac409841cb85a2 0x40607681008263))) (q (q (w 0x96619a833f0565 0x74c28a867b1045 0x8a611482f684cb 0x8661b8860d0431) (w 0x3c2134c0e50ff1 0x45c27480370026 0x39c07c80fd0296 0x3c60f980250096)) (q (w 0x45e08586c90d71 0x8ba080c0330201 0x9de17882f50632 0x3c60c480f101ad) (w 0xb02114c3530451 0x9442d3427d8672 0xa16019807684ff 0x7d2144c1a30b45))))) (q (q (q (q (w 0x2242d7415182a2 0x8fc13941f58b5a 0xc5411181cb04c2 0x1f1c1628251023a) (w 0x16d40fa84d902aa 0xed2128c2850ece 0x54626c816902a2 0x544004801f00ed)) (q (w 0x16ac2da828504a2 0x15e0d1805682a3 0x194c1ba84290255 0x4442bf854d0aea) (w 0x11842bb86490d82 0x109c34041118672 0x6600c85a68257 0x1702128c0830b49))) (q (q (w 0x362142c339067a 0x1dc12d83cf100e 0xfcc10781a7058e 0x133c2d581510a2a) (w 0x76439d81db0b6a 0x16d4267868501b3 0x8c1638044834f 0x50409a84430162)) (q (w 0x1cec0a3820f081e 0x16d426785ab034e 0xf5c2d5402381b2 0x118c21b8130808b) (w 0x35413940b18762 0x32e18180ca81ab 0x3661d8846703e6 0x232058c0b108cd)))) (q (q (q (w 0x2c406c80f11042 0x3f2046c3b10a2e 0xa7412e87fb0426 0x2c61e783cd0562) (w 0x44c083815f0a11 0x36622c818904d2 0x56c380823104d9 0x9bc03080d903ca)) (q (w 0x1edc0c484a7083a 0x64407a40d988b2 0x12942dd4131876a 0xa141cb85470ca6) (w 0x171209ac8390b3e 0x186431385d70af6 0x169c2dc81350c2a 0x38c36d820100aa))) (q (q (w 0x4c4083811b0232 0xd4004807900a2 0x82c07c80ff0e92 0x100c3db84a701b2) (w 0xc4c231831b0d46 0x2c422c8189039a 0x12c098403588ce 0x3fc0288113025e)) (q (w 0x97411c800901fa 0x62401a83d1048a 0xc6c18980b108b2 0xf3a01ac46708c6) (w 0x2c60c484590196 0x32e2318467094e 0xaa058c0b108cd 0x16ec2d283d706ea)))))) (q (q (q (q (q (w 0x16c42d985b50b56 0x20c3b3820b026e 0xa8420181cd02c6 0x1c341e78457047a) (w 0xd406580b10266 0xbc2d7402b811a 0x44c106402f89ba 0xbc02e817f05d6)) (q (w 0x176202ec31d09ba 0x36630d862f037e 0x17f208cc1bf0c21 0x17fc2fa85f90496) (w 0x16d412585ae825f 0x117c2d6865b0b66 0x7b402e83170722 0x114422c802b00c2))) (q (q (w 0x8f4137870d079e 0x119c05880cb0266 0xae046803508c6 0x118c01480450b69) (w 0x119c18b85ad006a 0x17da014c5b30b5e 0x8040244045825e 0x61a02ec1070236)) (q (w 0x17408580f5031e 0xdc004807900a2 0x82c07c80ff003e 0xa8c14c84630056) (w 0x32c0588133047a 0xba015c08d006a 0x118c03080298052 0x7b404380510d1a)))) (q (q (q (w 0xa2017c0350162 0x794096800f0ade 0x184017807904be 0x2c4012830308c6) (w 0x184a014c03508ce 0x186c30e86210e7e 0x174439f85d2805f 0x1862ed85d90bc2)) (q (w 0xb242b1824b0c69 0x1822017c02f0b5a 0x16b2043c6070232 0x184043802f01b2) (w 0x137407d8277008a 0x10c02486bd013a 0x1af426e402f832e 0x60401783a501b6))) (q (q (w 0x14402e83b501ea 0x34c00480dd00f2 0x118c014820b01f2 0xa5413784570162) (w 0x119c181824d053e 0xda014c025006a 0xbe07e80f90296 0x17ec01bc3d704a9)) (q (w 0x10e2ff85f50bfa 0x11630e82190bb5 0x12630482190ba1 0xdc30d82190bb1) (w 0x10c2d880450092 0x190c07f80b9004e 0xcbc0fb802f0226 0x119c117831d05ea))))) (q (q (q (q (w 0xd4126826f0466 0x1e44380800900a2 0x1a5440c81e703de 0x9c401487bb0506) (w 0xc0c2288457049a 0xf343278305004a 0x119c058802b07a2 0x168a013c08d006a)) (q (w 0xdc419e85a50192 0xa605c839b073a 0xf7c2ac86490c51 0xbe0da809e8057) (w 0xf4434680510259 0xd63dc843703da 0xde2d886ff004d 0xda021c40f018d))) (q (q (w 0x13542d440458156 0x112024c02708c6 0x214004404585b2 0x94202ec07d04ae) (w 0xdc02e85a70016 0x722022c0450092 0x2403380050366 0x16b401a80ff003e)) (q (w 0x95c3dc805d08ce 0x131c01b85a702c2 0x16013846309aa 0x2c401ac0cd0011) (w 0x9c2ea807900fe 0x1bb404185d280bb 0xdc002800b00ba 0x131c2dc80450092)))) (q (q (q (w 0x9a002c02708c6 0x1fc01a40458ae6 0x9c05885a500f2 0xdc02480450016) (w 0x1e3407180428017 0xe44046831d0ffe 0x58423184c7006e 0x168a01ac02708ce)) (q (w 0x2c2d380350186 0xbe41b7804508d6 0x160248037000a 0xdc06180c51071) (w 0x16e423580490976 0x2e0138463098e 0xc400480690b85 0xc619c805b00a2))) (q (q (w 0x1e2c41c86a50efd 0x170a01ac58f0a9a 0xd40d6817703f2 0x5840c081970d86) (w 0x1a9402340358672 0xc403f81891072 0x58419c803500b6 0x1a8c2dc800b0b5a)) (q (w 0x12ec26380370626 0x14024802708c6 0x191c41485ae8017 0x16b419c84870b0a) (w 0xc62dc846b033a 0xdc01883130009 0x1240138463098e 0x14351800b0b4e))))))) (q (q (q (q (q (q (w 0x9c23184bb0b76 0x156432482ca800b 0x1bcc095400b87be 0x92416e80a8804f) (w 0x2e1eb83df0016 0x9aa018c16b01a9 0xd611181cb070a 0x164201bc56d0b4d)) (q (w 0x1b42021c3390222 0x1b42d340458806 0x12626780ae808f 0x169a028c0e30b4d) (w 0x6042d3405d8306 0x19e0b6807080c3 0x169a034c0e90b4d 0x3ac2d3406d82c2))) (q (q (w 0x20e0b680f480e3 0x169a043c16d038d 0x6b42d3408d8daa 0x27e38e85a6813b) (w 0x169a054c1c90b4d 0x19a42d340ab8d4e 0x2c63b785a6815f 0x169a061c6590b4d)) (q (w 0x1fdc2d340c58f1a 0x1d60b68074818f 0xde2065c5930b4d 0x1342d340cd82da) (w 0x34e27f85a6809b 0x169a06ac2910b4d 0x48c2d340d988e6 0x38e27185a681b7)))) (q (q (q (w 0xc92074c1e90b4d 0x6142d340eb82da 0x3ee0b6811c81eb 0x9ea083c7b90b4d) (w 0x6dc2d3411182da 0x3ce07985a68227 0x47a08cc1b30b4d 0x5d42d3411d82da)) (q (w 0xe0b68002823f 0x37a091c1650b4d 0x19bc1ea80a10436 0x111c0f085770ab2) (w 0x129420384050946 0x9a06fc5750ca6 0xf7c1298359024a 0x194c2bb864908d6))) (q (q (w 0x4962be852d0aea 0x49202bc34100ad 0x3c004412587ce 0xd405982d30006) (w 0x1f4400440358f8a 0x1f418782cf010a 0xb3c04882728167 0x2460598353068e)) (q (w 0x97c0048073013d 0x41c03c807f03ca 0x6e00d85b880e7 0x1e92059c1a30e51) (w 0xbc052412b8176 0xf02017c1090372 0xf22084c22107da 0x694135407180e2))))) (q (q (q (q (w 0x1f740078110825b 0xa0415b827305a2 0x4be111826704c2 0xca43ee80530f9d) (w 0x2dc11f827305a2 0xd92029c06b025e 0x115c01681090a4e 0xc08e87dd03ae)) (q (w 0x19a001c22300a6 0xbdc22b82d3035e 0xe111800305de 0x14e01687e504e5) (w 0x115c16880090212 0x88c17784e103aa 0xadc11340678006 0x1ae16982730012))) (q (q (w 0x1ac3ee80650011 0x19c1af834f00a6 0x4b2029c2230006 0x19c1a780530066) (w 0x30a001c2230006 0x3fa029c0e908ae 0x18c01080710872 0xc08980530012)) (q (w 0xb413340218446 0x44c02980090042 0x16c2001c2230006 0x512010c003062a) (w 0x1aa029c1550986 0x21c370406585a2 0xc9c1958567000e 0x1e349847b069e)))) (q (q (q (w 0x1c26180530229 0x5541118195093a 0x199c022864c800f 0x66c2c2404588d6) (w 0x2e41028197090e 0x16ec1b7846b008a 0x16a40aa80070a2a 0x16bc01e85b901d6)) (q (w 0x8410380030616 0x34c1118195065e 0x1e001822305d6 0x105441080310011) (w 0x88c1e083ef0662 0xec40848691002e 0x42407680648043 0x841f0881f0d22))) (q (q (w 0x77a003c0070446 0xc00382d9049e 0x1e1ba81d08007 0xd840de80d10071) (w 0x111c3cd84988043 0x534283403188d2 0x2a4349811f00a2 0xb9201cc06d020e)) (q (w 0x31c038805b0422 0x1440a680f8808b 0x16cc1a1804b0316 0x122422483dd008a) (w 0x15dc3378649090e 0x1161a0819f0316 0x16aa025c19f029d 0x16c434b83990fe6)))))) (q (q (q (q (w 0x73c28781c10b2e 0x168c01c85a50b76 0x16e403f8025003e 0x62c01e811f008e) (w 0x6342d240398b52 0xb242d8833900e6 0xe2029c01b0112 0x16a40c5804701de)) (q (w 0x18401cc03d0b72 0x16cc03680530b5a 0x1962d4818b01b6 0x24034809f01f9) (w 0x1942d7808500fa 0x168a032c5a90316 0x5f4230809d008a 0x1b342dd85ab0066))) (q (q (w 0x65c2bc869f0b22 0x3e2022c18b00d2 0xd042d1809d0286 0x1160c58069008a) (w 0x16cc1ec87f90b55 0x24022806480cf 0x16a42d7807d010a 0x2bc0a18014808b)) (q (w 0x19c02285b90156 0x21403e800900d2 0x16a40c580530b5e 0x16ba022c5b300ca) (w 0x62c065803d0ece 0x1b4071818880a7 0xc04119811880cb 0x143c1c085970a72)))) (q (q (q (w 0x41a032c0650b76 0xe402980678152 0x1b42d987670b5e 0x62c02285ad0196) (w 0x1e42d280650b52 0xe402985b90012 0x62c06587670b5e 0x16cc02285ad0b52)) (q (w 0x1b43fe80c480cb 0xe4032801f00ce 0x32c02987670b5e 0x1b42d980450b5a) (w 0x62c00c85a90316 0x1b407840398b52 0x1162d4818b0072 0xdc00780d50311))) (w 0x1bc06d0ece 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,132506520821961),(2,249),(3,1720444883153936415),(5,1032479775865289177382445940789),(6,11812315269),(10,11812380805),(12,1876020),(13,8322211925),(14,812187197062818173496804843588),(16,9335011874131072393349),(17,1139516816717905992),(19,63140865403075486146672815893079564334),(20,106392593294448085254725712),(21,126035128889807458127020068),(23,477897147109524877472645136524),(24,881489780646695517812570234948),(26,567044548187597775858069372981),(27,139102650540084),(28,16174809209),(30,139102516093015),(33,38388007003775639711555615),(34,15369502841),(35,117108525670452),(36,1139543211641413805),(37,37783396443444094274084884),(38,81922609283100),(39,9194504208),(40,11611185204),(41,139102516092993),(42,846764701413171340),(43,37783396443444093468778516),(44,15168364679),(46,97867541938228),(48,103366039601204),(49,972891882211803271),(54,1466420),(55,1932165742687141920),(58,116558702747701),(59,1581192),(61,14429708420),(64,1153027618217631889),(65,1026915284114505781),(68,123703179010133),(69,16980385985),(70,12617809972),(71,16980295892),(72,123709488275657),(74,69219194500201977594020004),(75,227057674731607),(76,14093884491595690663998),(80,63477857651019558896096098023565983775),(83,1144046262117122248),(86,1153060605781074065),(87,9933201460),(88,139101174267956),(89,14020088513048594522141),(90,139103590695085),(95,552186547153396171486105084037),(96,1153060605780566049),(99,15369142324),(102,85767611654165),(107,139654084731071),(108,869290396601188404),(111,4203863353472283897543288518327311948291940383),(112,9408915955563980447878),(121,125907034955828),(122,106114818875444),(123,105016045371528),(125,130307430154293),(128,125907571703941),(129,12013584516),(130,114860497212371975625351241),(131,1556532),(135,77380144655278989489971345),(136,85771907268661),(139,1148542163887702188),(143,117107988676660),(145,37783396429933295929032733),(146,8458698249900374711260120686960693),(147,139654084706478),(148,132506520928429),(149,314466089897982970494527447060),(156,110510717608070),(157,132506252222621),(158,13490323602),(168,1013416027151532104),(171,9445872506201683009693),(172,36573732722546268940345376),(183,76171182104325042814394501),(184,126034354072506568654004260),(189,37480131907821365579317276),(201,206716307120229),(205,227057674756183),(208,14020088513049064284205),(211,9334921799387329724488),(212,106115557081245),(213,1013428677844287695),(216,9445872502353861918877),(221,16174817444),(225,17114382529),(226,4685909891720541544477),(229,1031448024424554697),(239,119305065365576),(241,140752589430941),(245,139103053717710),(248,1139531116745236676),(250,123709421158521),(257,12986944723789791436832),(260,1728702),(270,7748761920290289030617868620300350),(271,1139543211641413806),(276,8302007727800557142149),(277,14020097521898996146268),(278,15369674885),(282,1153054011597127791),(283,1076477972109123721),(285,8449599694788474675347),(288,118211795820741),(296,1761310),(300,309518863286488021993932832784),(306,106115690987653),(316,7121298999746992775313),(318,4686035998007800537120),(319,1581108),(324,85770296074293),(329,14093884496544566591535),(340,1556627),(348,12987079847173117173777),(371,12544240884268099248148),(397,16711950537),(424,1139540462795194525),(450,123709689569481),(453,1139531116677685405),(471,27112800355),(500,33853944789827131569438764),(521,1622206),(551,1860053722890649650),(627,15385147560759206117436),(647,14093884498192089227295),(649,3252551),(650,12953575596),(652,9298240002969432588484),(653,3514697),(654,222657145061452),(656,217709342736460),(673,139654084731054),(677,4464580493531446640672),(678,3514721),(684,3416421),(708,131956697145449),(712,4686036011203080978492),(799,1720444885033271358),(803,3383639),(804,3416445),(807,1949875),(809,3383679),(810,3137917),(814,4686036011203080994878),(823,3416405),(827,1139528917520589001),(829,12953534641),(830,139104395731104),(831,9445872508951536042172),(832,3320765255823988736044),(841,17114325164),(843,3449209),(846,15973671113),(852,38388006895683748747452445),(858,1139536614974398628),(859,38387896215219308503482400),(864,1711437685778645084),(866,1153054008711315613),(879,12986944728738130296861),(888,14020088513050473963612),(891,972895731307806868),(900,14429503620),(903,1153027619291398301),(904,14020088513050473963580),(905,14094852807848786403415),(909,17114341554),(911,9445872513900143747260),(915,12953469103),(920,27918278760),(925,139101174472878),(931,14093884498192089202719),(941,1720444883154198590),(946,14020097521898996146236),(947,1761412),(954,38388007003775639711367199),(957,1783495277937418316),(958,1860056473481756734),(960,132504104681649),(961,981902929958609095),(974,4464621025928227135520),(976,206716307120201),(977,139104932790465),(982,38387859393790403114426397),(990,75864781090713550014890016),(991,1031445275377049801),(1000,990910679573217413),(1017,206716307021897),(1021,1144046262788145329),(1024,9335137998564367016093),(1034,1031442526463664276),(1039,8449599694789079015572),(1040,15168249991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2636134,get4 s2636134 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2636134 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x16bc01b804b0b71 0x13402285890002 0x16b401c85a90316 0x642c4403780b6) (w 0x12e0578766808b 0x12a02dc0f70311 0x42d78085006e 0x62c01c80450b5a)) (q (w 0xac39840378b52 0x65c02980dd0b72 0x31c030805d0b66 0xe402285b500da) (w 0xae2d4818b006e 0x1163b286550a1d 0x1a4c028805b0119 0x16cc2d280450b76))) (q (q (w 0x41c00c807f003e 0x67c03680850b5e 0x168c2d7803d0b72 0xac08f8047010a) (w 0x62c01c85b5006e 0x1eb42d540198b52 0x132c22985b7103e 0x87c24d84990b6a)) (q (w 0x20542d5401f8e76 0xae01e87ad0b5e 0xac01bc0050b6d 0x1c7a015c08b0b62) (w 0xac2da84cf0f7a 0x1cec05d801f065e 0x7e04585b106ea 0x6c404982010145)))) (q (q (q (w 0x7c2d1836106a2 0x7742dd81d3039a 0x76439d81db0b4a 0x1d9a015c51507f2) (w 0x39c0904039807e 0xe401781fd007f 0xfe40ed808f00fa 0xbe0ec873b0a2a)) (q (w 0xbc2d180cd0255 0x16c41ba81cd0b5a 0x16940ee85bb0116 0x1672017c0f303b6) (w 0x29401d879d017a 0x8042d585b50b6e 0x55c40f821f0996 0xac2d182d306c2))) (q (q (w 0x1cec0e6802f003e 0x22c2d8837503b2 0x76c2d281dd0b76 0x2d200fc51507f2) (w 0x26c01f402b88a2 0x1cec0ff802b0932 0x7c28a83f903b2 0x16c406086b68057)) (q (w 0x125419784690116 0x1cec0e6802b0362 0x22c2d8837503b2 0x76c2d281dd0b76) (w 0x442015c51507f2 0x114417683c7002e 0x1d41fc84950936 0xc1c05f8110805f))))) (q (q (q (q (w 0x1efc0f881eb0f06 0xb3c18586770446 0xf43d685af0b56 0x132c26785b70b6a) (w 0xac2d18075005e 0x16ec28a80f3003e 0x1cec0ed85a503ba 0x7e04585b103b2)) (q (w 0x894131800f0ded 0x1e0c1838767052e 0x168c3d685ab0616 0xd841ae834d03d6) (w 0xf42d782cf0b6a 0xc2c12082ee801f 0x854018402b859e 0x264251839502f6))) (q (q (w 0x1564329854d0eb6 0x1fcc2bb85750afe 0xac2d582ad0f5a 0xb6401e85af001e) (w 0x3e2da83750902 0x28406f80dd0161 0x156432980070eb6 0x1e0c985770aea)) (q (w 0x16d42c4800f0b5a 0x73426584cf0b6e 0x16c41ba81d90e76 0x16940ee85bb0116) (w 0xae00f85b303b6 0xdd42da8589000d 0x1e04585b10b66 0x69c19780c102b1)))) (q (q (q (w 0xdd4003841f0092 0x16b42dd808b0b62 0x122003c0370b66 0x1fcc007857f00de) (w 0xdd400285b707b2 0xbe2d9808b0b62 0x8c20f83d5001d 0x3e04585b10b76)) (q (w 0x3c2db81df0f45 0x16c42dd80c1005e 0x1c16c85b30116 0x73439d801f0056) (w 0x169428a81d903ba 0x6ac139400783b6 0x4c11482f7068e 0x74c33d8265002a))) (q (q (w 0x2140048309059e 0x1b407a400f80fa 0x4c0f182888027 0x1a5c3f981510e22) (w 0x1d1c2ca85970c92 0x14540e6800f0b5e 0x16cc23581db0b4a 0x1c2dc81dd0b76)) (q (w 0xa9407d8444801f 0x153432e80290b12 0x168c387863f0b32 0x1f409e401f8d52) (w 0x19742d983d90b56 0x19ec009801f0b5e 0x16c41ba851503a6 0x7340ed85a5001e)))))) (q (q (q (q (q (w 0x7742dd80070b72 0x152007c0050b6e 0x168c09e81bb0236 0xe4426d827f0d52) (w 0x16dc3f985ab0b72 0x49a00fc5b30b76 0x4c0b983bb075a 0x5442c483df0e22)) (q (w 0x1fcc00f85b109b2 0x16e42d9846b0b6e 0x192434b80050b76 0x1d1c2ca85970ab2) (w 0x4e2dc85bb0702 0x3411483fb0241 0xc243b380e5002a 0xf643ba85b109b2))) (q (q (w 0x982006c5b90b66 0x90c26d869d086a 0x16ac048830b0482 0x16bc00285b7001a) (w 0x7ec0ff82010026 0x14540ec81cd001e 0x76c2d281dd0b76 0x4a42a1400d800e)) (q (w 0x14540ec800d0762 0xec2ce400d83ba 0x39c05e81a90242 0xfbc35486b70b46) (w 0xce41ba846b0f02 0x3407980d70b5a 0x76c2d280070b72 0x74c28a81dd0b76)))) (q (q (q (w 0x1d9a007c1cd03b2 0x542009c30f02de 0x16dc0fa8013083e 0x168a009c24f0636) (w 0x1654324813b0166 0xfbc11a846b0942 0x3cc2dc84d90f02 0x14540ee85bb000e)) (q (w 0x342d681cd03a6 0x121a00ac00f0b62 0x66400e844f05b6 0x10841d7851302ba) (w 0x9c28e85210d02 0x146c08282930942 0xdec33786490ca6 0x15dc2ba857f0706))) (q (q (w 0x16d41ed87a10cba 0x76c2d28089002a 0x16e42d6846b021a 0x16c400985ab0766) (w 0x1c00680f3001e 0x73428a81dd0b76 0x2cc091400f806e 0x15dc324813b0b46)) (q (w 0x107c0a883d908c2 0x4942bb40138b5a 0x1284201869c802b 0x54230401f88d6) (w 0x1614329801e802b 0xd0409186f10b56 0x14404280d9009a 0x16d42c4801508d6))))) (q (q (q (q (w 0x16dc04485af0026 0x16cc2d6846b000a 0x1bc43be85848027 0x1b142d1401588d6) (w 0x135435b80b90176 0x1da00fc5b506ea 0x1adc1ec80bd009e 0x5400f85b70086)) (q (w 0x4c2d883750672 0x342d6800f0b66 0x169400385b908d6 0x7640ed85150b76) (w 0x64003c1cd03ba 0xf3407083ce801b 0x4e0cb8764801f 0x96200ac0d10101))) (q (q (w 0x9f400d401f8672 0x9e18a80348037 0x5c4273817905cd 0xa610b83390cde) (w 0x1452008c0110e11 0xae07e818901ca 0xe043d080970ae9 0x3e2017c5a50b56)) (q (w 0x59c015403181da 0x52409f80830216 0x15a015c0ff01fa 0x22c2dc403580be) (w 0xee0a982788073 0xfe2d180350b71 0x45c0a480e501f1 0x1164004864f0832)))) (q (q (q (w 0x1c6c042807d0412 0x2a021c01903ba 0x94007400b842e 0x6438d84590386) (w 0xcc0a480fe801f 0x91420c8009022e 0x82422c81690c9e 0x3c0ee871b0386)) (q (w 0x16ca007c0430032 0x2e2da85ab0016 0x962da83db0b55 0xfa2016c02d0271) (w 0x168a021c6c10342 0xcec2d285b90716 0x1e742a583750672 0x16b42dd85b5055a))) (q (q (w 0x3b404a4045801e 0x7410882170b66 0x1dec289824700f6 0xd9c1ba83370b4a) (w 0x15fc3ce854b0a36 0x16b42dd832308c2 0x3c17c845f055a 0x9cc2da82870722)) (q (w 0x16ea022c5ab008a 0xec435a4047801e 0x85c05285b3002e 0x6f403d801d0082) (w 0x16942d485b90192 0xdd41b982f90672 0x146c156854b065e 0x1dec289818b0afe))))))) (q (q (q (q (q (w 0x9d4023879d08c2 0x16ac2da85ad008a 0x7619d85a2802f 0x16b415680418a96) (w 0x5e2d580170b6a 0x116023837504a1 0x16cc0e682170439 0x200433f810f07ba)) (q (w 0x16742dc84cf037a 0xcbc00f818b0b52 0xe6c1cb82af054e 0x156400b841f008a) (w 0x15342ba86530aee 0x16b402384610afe 0xa4021401f8b56 0x11842bb864908d6))) (q (q (w 0x2b2014c36b06e6 0x16942d4859d099e 0xe4c0c580290b72 0x80c20f8041055e) (w 0xdd4230857f0a9a 0xa600b801f008e 0x153401486df0b45 0x16b400f84610afe)) (q (w 0x62c01185f48053 0x181c2df80350c1e 0x5c20f801f0052 0x167405e8250802f) (w 0x7e2d480070076 0x16a419c85b9037a 0x6f42c885b88047 0x16a4011801f032e)))) (q (q (q (w 0x16b400b80470316 0x16a433e85b4803f 0x741ca82ad007e 0x15fc2a680b90316) (w 0x11400b801f08c2 0x3e200bc5ad0b56 0x2140aa80ff0022 0x62c2d480250023)) (q (w 0x8b40044017802e 0x243fd8030803b 0x16403e83cd048e 0x40a00fc3b1079e) (w 0x76409f81890202 0x8e1d88821024e 0x1c6c0b4802d0055 0x103c32787268053))) (q (q (w 0x7c05340318352 0x5401084da806b 0xae43d6859d0b46 0x16bc00b82510ece) (w 0x117c2d480070e26 0x194c32385b10b6a 0x11842bf854d0aea 0xdc2dd824f004a)) (q (w 0xdc00780370316 0x5e0c58036802b 0x62410281670cf5 0xc243e8402183b6) (w 0x1d9c11585ad065e 0xd410485b30016 0xe42da8037001a 0x93c2d78649093a))))) (q (q (q (q (w 0xdc00a87a10aee 0x4c2d9400b8b6a 0xbc06780350042 0x1e842bb86490016) (w 0x16d401b824f093a 0xdc02380150072 0x16a2005c0370032 0x16bc00580118022)) (q (w 0x193a009c0370316 0x3fc0c48413046e 0xbe42d48155000e 0x62c009824f0016) (w 0x8ec004400b806e 0x5c0084009845a 0x812008c5af0b6a 0x7c0154007800e))) (q (q (w 0x1d9c0198037001e 0x16bc008841f0032 0x4600585ab006e 0xd4c0318009004d) (w 0x88c0e58519070a 0x7d401e83150762 0x16ac01b801105f2 0xaa401640098016)) (q (w 0x16ac00480138056 0x2c0a8841f001a 0x262d880370032 0x6400580130b55) (w 0x1a009c037001a 0x71405c85a30062 0x3c2d685bb0036 0x16ac00480130006)))) (q (q (w 0x4400c81550016 0x3c0114003806e 0x6400585ab0b12 0x72001c003006e) (w 0x11640b480291042 0x16ac0cd81890b76 0x16b400680190016 0xc23085750002)) (w 0x9fc00880370012 0x400c85b68003 0xa 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h28 h44 h58 h59 h64 h75 h76 h81 h91 h115 h116 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u83 := (R u115 (R u91 (R u84 Z971 84) 91) 115)
  have good : Claims4 f s2636134 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1642,(R Z2804 u117 117),Z4076⟩,⟨(R u75 Z556 75),(R u101 Z1933 101),Z3158,(R u75 Z556 75)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3569,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2401,Z3866,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z118 65),Z1750,Z2862,Z4132⟩,⟨Z719,(R u101 Z1998 101),(R (R Z3233 u59 59) u64 64),Z719⟩,⟨Z1128,(R Z2274 u76 76),Z3665,Z1128⟩,⟨Z1518,Z2466,Z3897,Z1518⟩⟩,⟨⟨Z291,Z1798,Z2909,Z291⟩,⟨Z792,Z2050,Z3298,Z792⟩,⟨(R u84 Z1214 84),Z2348,Z3742,(R u84 Z1214 84)⟩,⟨Z1544,(R (R Z2588 u116 116) u122 122),Z3950,Z1544⟩⟩,⟨⟨Z479,(R Z1865 u116 116),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z479⟩,⟨Z903,(R (R Z2140 u44 44) u58 58),Z3319,Z903⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2374,Z3816,(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1588,Z2766,Z3980,Z1588⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1655 u92 92),(R (R Z2829 u51 51) u53 53),Z4104⟩,⟨(R Z643 u5 5),(R u37 Z1959 37),(R (R Z3184 u58 58) u64 64),(R Z643 u5 5)⟩,⟨(R u85 Z1062 85),Z2250,Z3615,(R u85 Z1062 85)⟩,⟨(R (R (R u91 (R Z1389 u83 83) 91) u92 92) u123 123),Z2413,Z3875,(R (R (R u91 (R Z1389 u83 83) 91) u92 92) u123 123)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1756,(R Z2880 u64 64),Z4144⟩,⟨(R Z747 u11 11),Z2019,(R Z3258 u123 123),(R Z747 u11 11)⟩,⟨(R u21 Z1133 21),(R u101 Z2310 101),Z3689,(R u21 Z1133 21)⟩,⟨Z1529,Z2485,(R (R Z3925 u12 12) u76 76),Z1529⟩⟩,⟨⟨Z403,(R u115 Z1810 115),(R u57 Z2924 57),Z403⟩,⟨Z806,(R u57 Z2067 57),Z3302,Z806⟩,⟨(R u84 Z1219 84),Z2358,Z3759,(R u84 Z1219 84)⟩,⟨Z1550,(R (R Z2593 u116 116) u122 122),Z3958,Z1550⟩⟩,⟨⟨Z502,(R Z1869 u116 116),Z3105,Z502⟩,⟨(R u84 Z923 84),Z2152,Z3337,(R u84 Z923 84)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2383,Z3826,(R u121 (R u91 Z1277 91) 121)⟩,⟨Z1595,(R Z2776 u53 53),Z4041,Z1595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1712,Z2840,Z4113⟩,⟨(R Z666 u69 69),(R u37 Z1970 37),Z3204,(R Z666 u69 69)⟩,⟨(R u21 Z1085 21),Z2255,Z3635,(R u21 Z1085 21)⟩,⟨(R u85 Z1481 85),Z2435,Z3880,(R u85 Z1481 85)⟩⟩,⟨⟨Z180,(R Z1763 u97 97),Z2888,Z4162⟩,⟨(R u75 Z755 75),Z2031,(R Z3263 u123 123),(R u75 Z755 75)⟩,⟨(R u85 Z1159 85),Z2330,Z3712,(R u85 Z1159 85)⟩,⟨Z1536,(R u121 (R u115 Z2516 115) 121),(R (R Z3931 u12 12) u76 76),Z1536⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R Z1839 u44 44),(R u121 Z2939 121),(R u75 (R u65 Z434 65) 75)⟩,⟨Z817,(R u121 Z2096 121),Z3306,Z817⟩,⟨Z1223,Z2365,Z3764,Z1223⟩,⟨Z1569,(R (R (R u115 (R Z2645 u83 83) 115) u116 116) u123 123),Z3969,Z1569⟩⟩,⟨⟨(R Z506 u76 76),(R u101 Z1895 101),(R u57 Z3117 57),(R Z506 u76 76)⟩,⟨Z928,(R Z2166 u122 122),Z3449,Z928⟩,⟨Z1294,Z2389,Z3833,Z1294⟩,⟨Z1599,Z2793,Z4048,Z1599⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1727,(R u115 Z2850 115),Z4124⟩,⟨Z700,(R u101 Z1987 101),(R Z3209 u122 122),Z700⟩,⟨(R u85 Z1107 85),Z2263,Z3654,(R u85 Z1107 85)⟩,⟨Z1507,(R Z2459 u64 64),Z3885,Z1507⟩⟩,⟨⟨Z284,(R (R Z1788 u33 33) u51 51),Z2901,Z4166⟩,⟨Z777,Z2044,Z3294,Z777⟩,⟨Z1197,Z2341,Z3719,Z1197⟩,⟨Z1540,(R Z2562 u58 58),(R (R Z3938 u12 12) u76 76),Z1540⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1848,(R u121 Z2943 121),(R u75 (R u65 Z447 65) 75)⟩,⟨(R Z825 u76 76),Z2117,Z3310,(R Z825 u76 76)⟩,⟨Z1228,Z2370,Z3776,Z1228⟩,⟨(R u91 Z1584 91),Z2661,Z3973,(R u91 Z1584 91)⟩⟩,⟨⟨(R u91 (R u75 Z550 75) 91),(R u37 Z1907 37),(R u121 Z3138 121),(R u91 (R u75 Z550 75) 91)⟩,⟨(R (R (R u84 (R Z1037 u83 83) 84) u92 92) u116 116),Z2170,Z3524,(R (R (R u84 (R Z1037 u83 83) 84) u92 92) u116 116)⟩,⟨Z1305,Z2395,Z3860,Z1305⟩,⟨Z1635,Z2797,Z4069,Z1635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1646,Z2806,Z4077⟩,⟨(R u91 (R u75 Z557 75) 91),(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64),(R u91 (R u75 Z557 75) 91)⟩,⟨(R u21 Z1050 21),(R u75 Z2205 75),Z3598,(R u21 Z1050 21)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2402,Z3868,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1752,Z2865,Z4138⟩,⟨Z720,(R u101 Z2000 101),(R (R Z3234 u59 59) u64 64),Z720⟩,⟨Z1129,(R Z2275 u76 76),Z3666,Z1129⟩,⟨Z1519,Z2471,(R (R Z3918 u12 12) u76 76),Z1519⟩⟩,⟨⟨(R Z298 u69 69),(R u115 Z1799 115),(R Z2910 u116 116),(R Z298 u69 69)⟩,⟨Z793,Z2051,Z3299,Z793⟩,⟨(R u84 Z1215 84),Z2353,Z3746,(R u84 Z1215 84)⟩,⟨Z1545,(R (R Z2589 u116 116) u122 122),Z3951,Z1545⟩⟩,⟨⟨Z491,Z1866,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123),Z491⟩,⟨(R u84 Z920 84),(R (R Z2141 u44 44) u58 58),Z3327,(R u84 Z920 84)⟩,⟨(R u121 Z1268 121),Z2375,Z3820,(R u121 Z1268 121)⟩,⟨Z1589,Z2767,Z4035,Z1589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1656,(R u115 Z2837 115),Z4106⟩,⟨Z647,(R u37 Z1960 37),Z3193,Z647⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2251,Z3618,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u28 Z1407 28),Z2421,Z3876,(R u28 Z1407 28)⟩⟩,⟨⟨(R u84 Z173 84),Z1758,(R Z2881 u64 64),Z4145⟩,⟨Z748,Z2022,(R Z3259 u123 123),Z748⟩,⟨(R u21 Z1144 21),(R u101 Z2311 101),Z3707,(R u21 Z1144 21)⟩,⟨Z1530,Z2487,(R (R Z3928 u12 12) u76 76),Z1530⟩⟩,⟨⟨Z404,(R u115 Z1811 115),(R u57 Z2925 57),Z404⟩,⟨Z807,(R u57 Z2070 57),Z3303,Z807⟩,⟨(R u84 Z1220 84),Z2359,Z3760,(R u84 Z1220 84)⟩,⟨Z1552,(R (R (R u115 Z2641 115) u116 116) u123 123),Z3959,Z1552⟩⟩,⟨⟨Z503,(R Z1870 u116 116),(R u57 Z3106 57),Z503⟩,⟨(R u84 Z924 84),Z2156,Z3341,(R u84 Z924 84)⟩,⟨(R u121 Z1280 121),Z2385,Z3827,(R u121 Z1280 121)⟩,⟨(R u91 Z1596 91),Z2790,Z4042,(R u91 Z1596 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1723,Z2841,Z4114⟩,⟨(R Z670 u69 69),(R u37 Z1972 37),(R Z3205 u122 122),(R Z670 u69 69)⟩,⟨(R u85 Z1103 85),Z2257,Z3645,(R u85 Z1103 85)⟩,⟨(R u85 Z1482 85),Z2437,Z3881,(R u85 Z1482 85)⟩⟩,⟨⟨(R u84 Z183 84),Z1765,Z2889,Z4163⟩,⟨(R u75 Z761 75),Z2035,Z3291,(R u75 Z761 75)⟩,⟨(R u85 Z1170 85),Z2332,Z3713,(R u85 Z1170 85)⟩,⟨Z1537,Z2541,(R (R Z3932 u12 12) u76 76),Z1537⟩⟩,⟨⟨(R u65 Z440 65),(R Z1842 u44 44),(R u121 Z2940 121),(R u65 Z440 65)⟩,⟨Z819,(R u121 Z2100 121),Z3307,Z819⟩,⟨(R u84 Z1225 84),Z2366,Z3773,(R u84 Z1225 84)⟩,⟨(R u91 Z1580 91),(R (R u115 (R Z2646 u83 83) 115) u123 123),Z3970,(R u91 Z1580 91)⟩⟩,⟨⟨(R Z507 u76 76),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3118 57),(R Z507 u76 76)⟩,⟨Z929,(R Z2167 u122 122),Z3460,Z929⟩,⟨(R u28 Z1299 28),Z2390,Z3854,(R u28 Z1299 28)⟩,⟨Z1603,Z2794,Z4049,Z1603⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1729,(R u115 Z2851 115),Z4125⟩,⟨Z715,(R u101 Z1995 101),(R Z3210 u122 122),Z715⟩,⟨(R u85 Z1108 85),Z2266,Z3658,(R u85 Z1108 85)⟩,⟨Z1511,(R (R Z2460 u44 44) u64 64),Z3886,Z1511⟩⟩,⟨⟨Z287,(R (R Z1791 u33 33) u51 51),(R Z2906 u116 116),Z4167⟩,⟨Z781,Z2045,Z3295,Z781⟩,⟨Z1202,Z2342,Z3721,Z1202⟩,⟨Z1541,(R Z2563 u58 58),(R (R Z3939 u12 12) u76 76),Z1541⟩⟩,⟨⟨Z459,Z1851,(R u121 Z2944 121),Z459⟩,⟨(R Z826 u76 76),Z2122,Z3311,(R Z826 u76 76)⟩,⟨Z1232,Z2371,Z3778,Z1232⟩,⟨(R u91 Z1585 91),Z2664,Z3977,(R u91 Z1585 91)⟩⟩,⟨⟨(R u75 Z551 75),(R u37 Z1910 37),(R u121 Z3143 121),(R u75 Z551 75)⟩,⟨(R (R u84 (R Z1038 u83 83) 84) u116 116),(R (R Z2191 u44 44) u59 59),Z3525,(R (R u84 (R Z1038 u83 83) 84) u116 116)⟩,⟨(R Z1313 u58 58),Z2398,Z3861,(R Z1313 u58 58)⟩,⟨Z1636,(R Z2800 u117 117),Z4070,Z1636⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1653 u92 92),Z2814,Z4078⟩,⟨(R u91 (R u75 Z558 75) 91),(R u101 Z1937 101),(R (R Z3180 u58 58) u64 64),(R u91 (R u75 Z558 75) 91)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u75 Z2214 75),Z3613,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1339 u122 122),Z2409,Z3873,(R Z1339 u122 122)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1753,Z2869,Z4139⟩,⟨Z723,Z2011,(R (R Z3236 u59 59) u64 64),Z723⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3668,(R u21 Z1131 21)⟩,⟨Z1521,Z2480,(R (R Z3919 u12 12) u76 76),Z1521⟩⟩,⟨⟨(R Z348 u69 69),(R u115 Z1801 115),(R Z2911 u116 116),(R Z348 u69 69)⟩,⟨Z797,Z2054,Z3300,Z797⟩,⟨Z1216,Z2354,Z3756,Z1216⟩,⟨Z1546,(R (R Z2591 u116 116) u122 122),Z3952,Z1546⟩⟩,⟨⟨Z492,(R Z1867 u116 116),(R (R (R Z3101 u92 92) u122 122) u123 123),Z492⟩,⟨(R u84 Z921 84),(R Z2142 u58 58),Z3328,(R u84 Z921 84)⟩,⟨(R u121 Z1271 121),Z2379,Z3823,(R u121 Z1271 121)⟩,⟨(R u91 Z1591 91),Z2768,Z4038,(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1657 u92 92),(R u115 Z2838 115),Z4110⟩,⟨Z648,(R u37 Z1961 37),Z3199,Z648⟩,⟨Z1076,Z2252,Z3619,Z1076⟩,⟨(R u21 Z1449 21),Z2424,Z3877,(R u21 Z1449 21)⟩⟩,⟨⟨(R u84 Z177 84),(R Z1760 u97 97),(R Z2884 u64 64),Z4146⟩,⟨(R Z749 u11 11),Z2028,(R Z3260 u123 123),(R Z749 u11 11)⟩,⟨(R u21 Z1145 21),Z2325,Z3708,(R u21 Z1145 21)⟩,⟨Z1532,Z2488,(R (R Z3929 u12 12) u76 76),Z1532⟩⟩,⟨⟨Z405,(R Z1813 u97 97),(R u57 Z2926 57),Z405⟩,⟨Z811,(R u57 Z2076 57),Z3304,Z811⟩,⟨(R u84 Z1221 84),Z2361,Z3762,(R u84 Z1221 84)⟩,⟨Z1553,(R (R (R u115 (R Z2642 u83 83) 115) u116 116) u123 123),Z3964,Z1553⟩⟩,⟨⟨Z504,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3111 57),Z504⟩,⟨(R u84 Z925 84),Z2161,Z3352,(R u84 Z925 84)⟩,⟨Z1288,Z2387,Z3829,Z1288⟩,⟨(R u91 Z1597 91),Z2791,Z4046,(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1724,Z2842,Z4115⟩,⟨Z671,(R u101 Z1985 101),(R Z3206 u122 122),Z671⟩,⟨(R u85 Z1104 85),Z2260,Z3651,(R u85 Z1104 85)⟩,⟨Z1496,(R (R Z2456 u44 44) u64 64),Z3882,Z1496⟩⟩,⟨⟨(R u84 Z186 84),Z1770,Z2893,Z4164⟩,⟨(R u75 Z762 75),Z2042,Z3292,(R u75 Z762 75)⟩,⟨(R Z1180 u83 83),Z2335,Z3716,(R Z1180 u83 83)⟩,⟨Z1538,Z2547,(R (R Z3936 u12 12) u76 76),Z1538⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R Z1843 u44 44),(R u121 Z2941 121),(R u75 (R u65 Z443 65) 75)⟩,⟨Z823,(R u121 Z2102 121),Z3308,Z823⟩,⟨(R u84 Z1226 84),Z2367,Z3774,(R u84 Z1226 84)⟩,⟨Z1582,Z2658,Z3971,Z1582⟩⟩,⟨⟨(R Z508 u76 76),Z1905,(R u121 Z3132 121),(R Z508 u76 76)⟩,⟨(R Z934 u81 81),(R Z2168 u122 122),Z3467,(R Z934 u81 81)⟩,⟨(R u28 Z1300 28),Z2392,Z3858,(R u28 Z1300 28)⟩,⟨Z1606,Z2795,Z4067,Z1606⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z1735 u33 33),(R Z2856 u117 117),Z4129⟩,⟨Z717,(R u101 Z1996 101),Z3211,Z717⟩,⟨(R u85 Z1109 85),(R Z2271 u76 76),Z3661,(R u85 Z1109 85)⟩,⟨Z1513,(R (R Z2461 u44 44) u64 64),(R (R Z3895 u12 12) u76 76),Z1513⟩⟩,⟨⟨Z288,Z1796,(R Z2907 u116 116),Z288⟩,⟨Z786,Z2048,Z3296,Z786⟩,⟨(R Z1205 u20 20),Z2345,Z3722,(R Z1205 u20 20)⟩,⟨Z1542,(R Z2565 u58 58),Z3940,Z1542⟩⟩,⟨⟨Z469,Z1853,(R (R (R u121 Z2945 121) u122 122) u123 123),Z469⟩,⟨Z883,Z2124,Z3314,Z883⟩,⟨(R u57 Z1242 57),Z2372,Z3780,(R u57 Z1242 57)⟩,⟨(R u91 Z1586 91),Z2753,Z3978,(R u91 Z1586 91)⟩⟩,⟨⟨(R u91 (R u75 Z554 75) 91),(R u37 Z1911 37),(R u121 Z3144 121),(R u91 (R u75 Z554 75) 91)⟩,⟨(R (R (R u84 (R Z1039 u83 83) 84) u92 92) u116 116),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3551,(R (R (R u84 (R Z1039 u83 83) 84) u92 92) u116 116)⟩,⟨Z1331,Z2399,Z3862,Z1331⟩,⟨Z1640,(R Z2802 u117 117),Z4071,Z1640⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1654 u92 92),Z2815,Z4103⟩,⟨(R (R u75 Z560 75) u76 76),Z1958,(R (R Z3181 u58 58) u64 64),(R (R u75 Z560 75) u76 76)⟩,⟨(R u85 Z1060 85),(R Z2217 u123 123),Z3614,(R u85 Z1060 85)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2411,Z3874,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z141,Z1754,Z2875,Z4140⟩,⟨Z724,Z2016,Z3246,Z724⟩,⟨(R u21 Z1132 21),(R u101 Z2304 101),Z3670,(R u21 Z1132 21)⟩,⟨Z1527,Z2484,(R (R Z3923 u12 12) u76 76),Z1527⟩⟩,⟨⟨Z400,(R u115 Z1808 115),(R u57 Z2923 57),Z400⟩,⟨Z805,Z2056,Z3301,Z805⟩,⟨Z1217,Z2356,Z3758,Z1217⟩,⟨Z1549,(R Z2592 u122 122),Z3957,Z1549⟩⟩,⟨⟨Z495,(R Z1868 u116 116),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),Z495⟩,⟨(R u84 Z922 84),(R (R Z2143 u44 44) u58 58),Z3331,(R u84 Z922 84)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2382,Z3825,(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u91 Z1592 91),Z2770,Z4040,(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1658 u92 92),(R u115 Z2839 115),Z4112⟩,⟨(R Z665 u69 69),(R u37 Z1969 37),Z3200,(R Z665 u69 69)⟩,⟨(R u21 Z1080 21),Z2254,Z3620,(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),Z2428,Z3878,(R u85 Z1475 85)⟩⟩,⟨⟨(R u84 Z179 84),(R Z1761 u97 97),(R Z2885 u64 64),Z4147⟩,⟨(R u75 Z751 75),Z2029,(R Z3262 u123 123),(R u75 Z751 75)⟩,⟨(R u85 Z1157 85),Z2329,Z3710,(R u85 Z1157 85)⟩,⟨Z1533,(R (R (R (R Z2511 u17 17) u33 33) u51 51) u53 53),(R (R Z3930 u12 12) u76 76),Z1533⟩⟩,⟨⟨Z406,Z1818,(R (R (R u57 Z2929 57) u58 58) u59 59),Z406⟩,⟨Z813,(R u121 Z2093 121),Z3305,Z813⟩,⟨Z1222,Z2362,Z3763,Z1222⟩,⟨Z1563,(R (R (R u115 (R Z2644 u83 83) 115) u116 116) u123 123),Z3966,Z1563⟩⟩,⟨⟨Z505,(R u101 Z1889 101),(R u57 Z3112 57),Z505⟩,⟨Z927,(R Z2164 u122 122),Z3447,Z927⟩,⟨(R u28 Z1290 28),Z2388,Z3830,(R u28 Z1290 28)⟩,⟨(R u91 Z1598 91),Z2792,Z4047,(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1726,(R u115 Z2849 115),Z4122⟩,⟨Z678,(R u101 Z1986 101),(R Z3207 u122 122),Z678⟩,⟨(R u85 Z1106 85),Z2261,Z3653,(R u85 Z1106 85)⟩,⟨Z1500,(R (R Z2458 u44 44) u64 64),Z3883,Z1500⟩⟩,⟨⟨(R Z189 u76 76),Z1774,Z2894,Z4165⟩,⟨(R u75 Z769 75),Z2043,Z3293,(R u75 Z769 75)⟩,⟨Z1182,Z2340,Z3718,Z1182⟩,⟨Z1539,Z2551,(R (R Z3937 u12 12) u76 76),Z1539⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z1844 u44 44),(R u121 Z2942 121),(R u75 (R u65 Z446 65) 75)⟩,⟨(R Z824 u76 76),(R u121 Z2109 121),Z3309,(R Z824 u76 76)⟩,⟨(R u84 Z1227 84),Z2369,Z3775,(R u84 Z1227 84)⟩,⟨Z1583,Z2659,Z3972,Z1583⟩⟩,⟨⟨(R Z511 u76 76),(R u37 Z1906 37),(R u121 Z3137 121),(R Z511 u76 76)⟩,⟨(R (R u84 (R Z1036 u83 83) 84) u92 92),(R Z2169 u122 122),Z3517,(R (R u84 (R Z1036 u83 83) 84) u92 92)⟩,⟨(R u28 Z1302 28),Z2394,Z3859,(R u28 Z1302 28)⟩,⟨(R Z1630 u64 64),Z2796,Z4068,(R Z1630 u64 64)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1749,Z2859,Z4131⟩,⟨Z718,(R u101 Z1997 101),(R (R Z3232 u59 59) u64 64),Z718⟩,⟨(R u85 Z1111 85),(R Z2273 u76 76),Z3663,(R u85 Z1111 85)⟩,⟨Z1516,Z2465,Z3896,Z1516⟩⟩,⟨⟨Z290,(R u115 Z1797 115),(R Z2908 u116 116),Z290⟩,⟨Z787,Z2049,Z3297,Z787⟩,⟨(R u84 Z1213 84),Z2346,Z3724,(R u84 Z1213 84)⟩,⟨Z1543,(R Z2567 u58 58),Z3949,Z1543⟩⟩,⟨⟨Z478,Z1859,Z3052,Z478⟩,⟨Z901,(R (R Z2138 u44 44) u58 58),Z3316,Z901⟩,⟨(R u57 Z1245 57),Z2373,Z3782,(R u57 Z1245 57)⟩,⟨Z1587,Z2764,Z3979,Z1587⟩⟩,⟨⟨(R u91 (R u75 Z555 75) 91),(R u37 Z1913 37),(R u121 Z3150 121),(R u91 (R u75 Z555 75) 91)⟩,⟨(R (R (R u84 (R Z1040 u83 83) 84) u92 92) u116 116),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3564,(R (R (R u84 (R Z1040 u83 83) 84) u92 92) u116 116)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2400,Z3863,(R (R Z1336 u92 92) u122 122)⟩,⟨Z1641,(R Z2803 u117 117),Z4075,Z1641⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
