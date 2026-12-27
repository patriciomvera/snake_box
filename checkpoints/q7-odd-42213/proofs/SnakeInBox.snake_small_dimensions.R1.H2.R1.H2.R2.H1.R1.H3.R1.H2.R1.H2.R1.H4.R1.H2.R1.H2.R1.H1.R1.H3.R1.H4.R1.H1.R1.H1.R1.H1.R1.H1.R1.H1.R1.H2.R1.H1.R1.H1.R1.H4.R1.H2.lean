import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s1881553 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 811059) (lf 141838207991812) (lf 141838207991812)) (node (lf 4094042157) (lf 3375413) (lf 4094042157) (lf 4094042157)) (node (lf 125358554284229) (lf 3359091) (lf 125358554284229) (lf 125358554284229)) (node (lf 53332555767885) (lf 125356540198966) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 4899282953) (lf 139105000063196) (lf 4899282953) (lf 4899282953)) (node (lf 29140480991253) (lf 3178821) (lf 29140480991253) (lf 29140480991253)) (node (lf 936859236700815496) (lf 3408255) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114587343) (lf 126457259802696) (lf 17114587343) (lf 17114587343))) (node (node (lf 47832446984211) (lf 3195139) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581225) (lf 3424597) (lf 1581225) (lf 1581225)) (node (lf 14027432137) (lf 1490998) (lf 14027432137) (lf 14027432137)) (lf 1876164)) (node (node (lf 10773348923201055662084) (lf 3211553) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 11732696719620923932718) (lf 3514795) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1540282755446358038) (lf 125355600674856) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 16980484325))) (node (node (node (lf 4630683653) (lf 2056315) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 3506485) (lf 3288719399) (lf 3288719399)) (node (lf 56630687899719) (lf 3252619) (lf 56630687899719) (lf 56630687899719)) (node (lf 68725718556749) (lf 109964048269376) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 46732801122323) (lf 2089087) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387141674136010772) (lf 3227975) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 14631420108) (lf 98965710602256) (lf 14631420108) (lf 14631420108)) (node (lf 123709958095056) (lf 123159530176596) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 153933104447496) (lf 3326211) (lf 153933104447496) (lf 153933104447496)) (node (lf 68723570860085) (lf 3359063) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107603027) (lf 1753174) (lf 6107603027) (lf 6107603027)) (lf 13208364209916567371814)) (node (node (lf 56628540137479) (lf 3227943) (lf 56628540137479) (lf 56628540137479)) (node (lf 1441187619047702576) (lf 3375461) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843415) (lf 109963242962996) (lf 1843415) (lf 1843415)) (lf 69826438291503))) (node (node (node (lf 4764803079) (lf 8255135803) (lf 4764803079) (lf 4764803079)) (node (lf 7449600047) (lf 3424567) (lf 7449600047) (lf 7449600047)) (node (lf 117661570236615) (lf 3375485) (lf 117661570236615) (lf 117661570236615)) (node (lf 139103053717709) (lf 125357211287616) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 5704687637) (lf 1720444884831944766) (lf 5704687637) (lf 5704687637)) (node (lf 1396149973036711958) (lf 3162443) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 14832738501) (lf 92369446043676) (lf 14832738501) (lf 14832738501)) (node (lf 59930162520101) (lf 126458870415456) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 794641) (lf 3482023) (lf 794641) (lf 794641)) (node (lf 68723570810925) (lf 3490135) (lf 68723570810925) (lf 68723570810925)) (node (lf 14698586323) (lf 2064508) (lf 14698586323) (lf 14698586323)) (lf 15973802182)) (node (node (lf 22542605918217) (lf 3162411) (lf 22542605918217) (lf 22542605918217)) (node (lf 55531042054213) (lf 3359079) (lf 55531042054213) (lf 55531042054213)) (node (lf 1843401) (lf 126455917625396) (lf 1843401) (lf 1843401)) (lf 17114718415))) (node (node (node (lf 1122313) (lf 68727732019293) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 3277119) (lf 3959857203) (lf 3959857203)) (node (lf 12101532526851584983048) (lf 3506557) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 69825364451415) (lf 116561655005256) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1237015) (lf 140204511576254) (lf 1237015) (lf 1237015)) (node (lf 1581239) (lf 3293515) (lf 1581239) (lf 1581239)) (node (lf 16040714439) (lf 125354795368476) (lf 16040714439) (lf 16040714439)) (node (lf 13134568226422340206628) (lf 139653278580836) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 29139809902597) (lf 3375385) (lf 29139809902597) (lf 29139809902597)) (node (lf 69823350956087) (lf 3211615) (lf 69823350956087) (lf 69823350956087)) (node (lf 1531270608053633044) (lf 105564391079976) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 57731139051561)) (node (node (lf 10920940888539839889416) (lf 3309867) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 11953868503918762827780) (lf 3178861) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1810525) (lf 109963377180726) (lf 1810525) (lf 1810525)) (lf 15839396016)))) (node (node (node (node (lf 1409359877) (lf 679987) (lf 1409359877) (lf 1409359877)) (node (lf 7315267629) (lf 3391797) (lf 7315267629) (lf 7315267629)) (node (lf 125358554316997) (lf 3391859) (lf 125358554316997) (lf 125358554316997)) (node (lf 68725987057749) (lf 126456051843126) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 1543675923) (lf 139105000063164) (lf 1543675923) (lf 1543675923)) (node (lf 1387141674136125476) (lf 3227973) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 181425459019852) (lf 3441023) (lf 181425459019852) (lf 181425459019852)) (node (lf 1843297) (lf 138551887888456) (lf 1843297) (lf 1843297))) (node (node (lf 47832446984199) (lf 3227907) (lf 47832446984199) (lf 47832446984199)) (node (lf 105565331554472) (lf 3473749) (lf 105565331554472) (lf 105565331554472)) (node (lf 14027399313) (lf 1572928) (lf 14027399313) (lf 14027399313)) (lf 1892455)) (node (node (lf 30239724216359) (lf 3178789) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114341567) (lf 3228003) (lf 17114341567) (lf 17114341567)) (node (lf 1540278906820018198) (lf 139649252048936) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16980484301))) (node (node (node (lf 4630814725) (lf 8523849851) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 3522869) (lf 4228259887) (lf 4228259887)) (node (lf 47833655336967) (lf 3449251) (lf 47833655336967) (lf 47833655336967)) (node (lf 68725718556701) (lf 116561118134336) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 3557007381) (lf 69827243532351) (lf 3557007381) (lf 3557007381)) (node (lf 12617949332) (lf 3375433) (lf 12617949332) (lf 12617949332)) (node (lf 7315529805) (lf 100065222246416) (lf 7315529805) (lf 7315529805)) (node (lf 6913040483) (lf 125358553464916) (lf 6913040483) (lf 6913040483))) (node (node (lf 532509) (lf 3350935) (lf 532509) (lf 532509)) (node (lf 35738221977645) (lf 3408215) (lf 35738221977645) (lf 35738221977645)) (node (lf 5704933395) (lf 1835104) (lf 5704933395) (lf 5704933395)) (lf 13208337187768711561254)) (node (node (lf 10847144907794660253702) (lf 3375401) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 106115624304816) (lf 3391845) (lf 106115624304816) (lf 106115624304816)) (node (lf 1761481) (lf 116560312827956) (lf 1761481) (lf 1761481)) (lf 1648378493358686254))) (node (node (node (lf 2617434119) (lf 17114833147) (lf 2617434119) (lf 2617434119)) (node (lf 11215908654132681342992) (lf 3473719) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1646665) (lf 3391869) (lf 1646665) (lf 1646665)) (node (lf 139103053717661) (lf 126456722931776) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 46732801187861) (lf 1720444884026638398) (lf 46732801187861) (lf 46732801187861)) (node (lf 1396146124410372118) (lf 3195211) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15906480325) (lf 100066027552796) (lf 15906480325) (lf 15906480325)) (node (lf 55531981545509) (lf 138553498501216) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 794689) (lf 3514795) (lf 794689) (lf 794689)) (node (lf 139101174472861) (lf 3539287) (lf 139101174472861) (lf 139101174472861)) (node (lf 1744981) (lf 2080894) (lf 1744981) (lf 1744981)) (lf 57731273498697)) (node (node (lf 57727112241189) (lf 3195179) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734143692805) (lf 3408231) (lf 46734143692805) (lf 46734143692805)) (node (lf 123159665344712) (lf 138550545711156) (lf 123159665344712) (lf 123159665344712)) (lf 139654017630414))) (node (node (node (lf 4899020807) (lf 1711436586065690716) (lf 4899020807) (lf 4899020807)) (node (lf 3557187603) (lf 3408193) (lf 3557187603) (lf 3557187603)) (node (lf 12101532530700077023240) (lf 3539325) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 69825364418639) (lf 117661166649416) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 5838659603) (lf 1148555359906676926) (lf 5838659603) (lf 5838659603)) (node (lf 1499305) (lf 3342667) (lf 1499305) (lf 1499305)) (node (lf 1712209) (lf 126454307012636) (lf 1712209) (lf 1712209)) (node (lf 13134550210374361710628) (lf 138553901154406) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 55528894308389) (lf 3408153) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823350956079) (lf 3318163) (lf 69823350956079) (lf 69823350956079)) (node (lf 1531274456545656852) (lf 109962437656616) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 1941613)) (node (node (lf 10920940892388331913224) (lf 3326251) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 11953940561512800755716) (lf 3211631) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 53332555817045) (lf 116560447045686) (lf 53332555817045) (lf 53332555817045)) (lf 1007699)))) (node (node (node (node (lf 4630585349) (lf 1666398938913718322) (lf 4630585349) (lf 4630585349)) (node (lf 4094009381) (lf 3424565) (lf 4094009381) (lf 4094009381)) (node (lf 1630279) (lf 3506547) (lf 1630279) (lf 1630279)) (node (lf 53332555767837) (lf 138550679928886) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 1220629) (lf 139104999932092) (lf 1220629) (lf 1220629)) (node (lf 1387141674136125460) (lf 3260741) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1695949) (lf 3506559) (lf 1695949) (lf 1695949)) (node (lf 6510338141) (lf 139651399532616) (lf 6510338141) (lf 6510338141))) (node (node (lf 188437) (lf 3252619) (lf 188437) (lf 188437)) (node (lf 4228358203) (lf 3490133) (lf 4228358203) (lf 4228358203)) (node (lf 15101206673) (lf 1638472) (lf 15101206673) (lf 15101206673)) (lf 57731273482279)) (node (node (lf 30239321546759) (lf 3309861) (lf 30239321546759) (lf 30239321546759)) (node (lf 1581121) (lf 3309923) (lf 1581121) (lf 1581121)) (node (lf 1540282755446259734) (lf 100067638165556) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 1957999))) (node (node (node (lf 1543577607) (lf 8389615707) (lf 1543577607) (lf 1543577607)) (node (lf 7449485359) (lf 3359031) (lf 7449485359) (lf 7449485359)) (node (lf 56630687883271) (lf 3187075) (lf 56630687883271) (lf 56630687883271)) (node (lf 105181121531399715726917660) (lf 117660629778496) (lf 105181121531399715726917660) (lf 105181121531399715726917660))) (node (node (lf 5704491029) (lf 1720444884832075870) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 3408201) (lf 1499191) (lf 1499191)) (node (lf 6241755205) (lf 138548129792016) (lf 6241755205) (lf 6241755205)) (node (lf 194620404039779) (lf 123159664394326) (lf 194620404039779) (lf 194620404039779))) (node (node (lf 794653) (lf 3416479) (lf 794653) (lf 794653)) (node (lf 35738221977629) (lf 3424599) (lf 35738221977629) (lf 35738221977629)) (node (lf 5839151123) (lf 1867876) (lf 5839151123) (lf 5839151123)) (lf 1949927)) (node (node (lf 10847144912193109417990) (lf 3408169) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1613893) (lf 3457381) (lf 1613893) (lf 1613893)) (node (lf 1843413) (lf 123157382692916) (lf 1843413) (lf 1843413)) (lf 17114718439))) (node (node (node (lf 4764917767) (lf 16980599003) (lf 4764917767) (lf 4764917767)) (node (lf 12953460881) (lf 3506487) (lf 12953460881) (lf 12953460881)) (node (lf 40136939708425) (lf 3416479) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826911) (lf 138551351017536) (lf 1826911) (lf 1826911))) (node (node (lf 46732801122309) (lf 140204511707358) (lf 46732801122309) (lf 46732801122309)) (node (lf 12752183446) (lf 3244363) (lf 12752183446) (lf 12752183446)) (node (lf 6375989319) (lf 109961632350236) (lf 6375989319) (lf 6375989319)) (node (lf 57731139018789) (lf 139653010145376) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1297089473536032784) (lf 3547567) (lf 1297089473536032784) (lf 1297089473536032784)) (node (lf 139100905971869) (lf 3178845) (lf 139100905971869) (lf 139100905971869)) (node (lf 1531274456545771588) (lf 98967321215016) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 57731273498665)) (node (node (lf 57727112241161) (lf 3244331) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042086981) (lf 3457383) (lf 55531042086981) (lf 55531042086981)) (node (lf 6376104027) (lf 139650057355316) (lf 6376104027) (lf 6376104027)) (lf 15973843152))) (node (node (node (lf 4899086345) (lf 1711436586065690684) (lf 4899086345) (lf 4899086345)) (node (lf 3691405331) (lf 3522881) (lf 3691405331) (lf 3691405331)) (node (lf 12101532530700077006856) (lf 3359103) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 12913288357932669026382) (lf 123158724870216) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 5838659591) (lf 3162371) (lf 5838659591) (lf 5838659591)) (node (lf 1581237) (lf 3375445) (lf 1581237) (lf 1581237)) (node (lf 53331750412361) (lf 1376296) (lf 53331750412361) (lf 53331750412361)) (node (lf 15839568068) (lf 139653412798566) (lf 15839568068) (lf 15839568068))) (node (node (lf 55528894341157) (lf 3490073) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705591) (lf 3408225) (lf 69823216705591) (lf 69823216705591)) (node (lf 1761367) (lf 116559507521576) (lf 1761367) (lf 1761367)) (lf 68726792429613)) (node (node (lf 163831125229612) (lf 3178801) (lf 163831125229612) (lf 163831125229612)) (node (lf 125908377215173) (lf 3285391) (lf 125908377215173) (lf 125908377215173)) (node (lf 68725987057755) (lf 117659958689846) (lf 68725987057755) (lf 68725987057755)) (lf 1007667)))) (node (node (node (node (lf 2483200005) (lf 2048210) (lf 2483200005) (lf 2483200005)) (node (lf 7315365933) (lf 3473717) (lf 7315365933) (lf 7315365933)) (node (lf 47834058006599) (lf 3539315) (lf 47834058006599) (lf 47834058006599)) (node (lf 68725987057741) (lf 139650191573046) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 3556941843) (lf 139104060407996) (lf 3556941843) (lf 3556941843)) (node (lf 1387137825643986964) (lf 3293509) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794255) (lf 3539327) (lf 1794255) (lf 1794255)) (node (lf 1585320401457348688) (lf 117661971955796) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 172041) (lf 3293443) (lf 172041) (lf 172041)) (node (lf 1548349) (lf 3539285) (lf 1548349) (lf 1548349)) (node (lf 5839167571) (lf 1736788) (lf 5839167571) (lf 5839167571)) (lf 61029808136231)) (node (node (lf 56628540153895) (lf 3211559) (lf 56628540153895) (lf 56628540153895)) (node (lf 4362592317) (lf 3342691) (lf 4362592317) (lf 4362592317)) (node (lf 1761493) (lf 105565196386356) (lf 1761493) (lf 1761493)) (lf 69826438291535))) (node (node (node (lf 2617319431) (lf 8389615675) (lf 2617319431) (lf 2617319431)) (node (lf 4228243495) (lf 3408183) (lf 4228243495) (lf 4228243495)) (node (lf 12027736546106405347334) (lf 3219847) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 139103322218653) (lf 123158187999296) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 3556941829) (lf 1720444884832075838) (lf 3556941829) (lf 3556941829)) (node (lf 1396149973036711974) (lf 3457353) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 7315497029) (lf 1277980) (lf 7315497029) (lf 7315497029)) (node (lf 1876069) (lf 125359358771296) (lf 1876069) (lf 1876069))) (node (node (lf 532497) (lf 3449251) (lf 532497) (lf 532497)) (node (lf 68723839311925) (lf 3473751) (lf 68723839311925) (lf 68723839311925)) (node (lf 6107586579) (lf 1884262) (lf 6107586579) (lf 6107586579)) (lf 1892550)) (node (node (lf 1384489) (lf 3522857) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 3539301) (lf 46734412161093) (lf 46734412161093)) (node (lf 1745097) (lf 125356405981236) (lf 1745097) (lf 1745097)) (lf 16040911055))) (node (node (node (lf 4765048839) (lf 2072701) (lf 4765048839) (lf 4765048839)) (node (lf 3691421747) (lf 3522871) (lf 3691421747) (lf 3691421747)) (node (lf 57729259986953) (lf 3441021) (lf 57729259986953) (lf 57729259986953)) (node (lf 69825498701911) (lf 139650862661696) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 117110136348821) (lf 140204511707326) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499317) (lf 3260747) (lf 1499317) (lf 1499317)) (node (lf 7449731143) (lf 123155772080156) (lf 7449731143) (lf 7449731143)) (node (lf 13134568226422340206660) (lf 138553766936676) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 29140078370853) (lf 3383707) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 3277149) (lf 1564735) (lf 1564735)) (node (lf 1531274456545771540) (lf 100066832859176) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 57731273269289)) (node (node (lf 10920940892388331929636) (lf 3260715) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 55531042021381) (lf 3539303) (lf 55531042021381) (lf 55531042021381)) (node (lf 6376087635) (lf 105565330604086) (lf 6376087635) (lf 6376087635)) (lf 15973613744))) (node (node (node (lf 40134926016521) (lf 1711436586065559612) (lf 40134926016521) (lf 40134926016521)) (node (lf 1482805) (lf 3547567) (lf 1482805) (lf 1482805)) (node (lf 13490512069) (lf 3383707) (lf 13490512069) (lf 13490512069)) (node (lf 17114603743) (lf 125357748158536) (lf 17114603743) (lf 17114603743))) (node (node (lf 5838921751) (lf 3187075) (lf 5838921751) (lf 5838921751)) (node (lf 1482921) (lf 3391829) (lf 1482921) (lf 1482921)) (node (lf 53331750363153) (lf 1474612) (lf 53331750363153) (lf 53331750363153)) (node (lf 1933541) (lf 139654889193596) (lf 1933541) (lf 1933541))) (node (node (lf 55528894275589) (lf 3522841) (lf 55528894275589) (lf 55528894275589)) (node (lf 69823216672815) (lf 3490145) (lf 69823216672815) (lf 69823216672815)) (node (lf 1540282755446358086) (lf 123156577386536) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 1639378441399271468)) (node (node (lf 3288703013) (lf 3244337) (lf 3288703013) (lf 3288703013)) (node (lf 116561924391109) (lf 3482023) (lf 116561924391109) (lf 116561924391109)) (node (lf 68725718605909) (lf 123157516910646) (lf 68725718605909) (lf 68725718605909)) (lf 811091)))))
set_option maxRecDepth 65536 in
private def p1881553 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5821e0c20b0461 0x7ec11843c3828e 0xbae18a82ea878b 0xf1e04b80310149) (w 0xaac1e4c31f0591 0x72c10080b28557 0x94412982f5052a 0x19c0b282cf05a2)) (q (w 0xa32128c10903ae 0xc5418943cb863e 0x37c03180ae8627 0x98c13a806100fa) (w 0x8f4121823f048a 0xf2412c42638002 0x8c40fe80b0879b 0x93c1298323052a))) (q (q (w 0x5821e7c2cd05a2 0x25c05843d18406 0xf56109822087a7 0xc721ebc14702ad) (w 0x7841b743d9863e 0x5bc1c5436f86e6 0x84c11243738712 0xf7618f82bc87b7)) (q (w 0xc3c15942c98592 0xf86164815887bf 0xc0612b83010409 0xb3a1f1c30b0509) (w 0x6ea1f2c2f505fe 0xc5415f43e783fe 0x6f216ec2dd07d3 0xb8416f41bd83c2)))) (q (q (q (w 0xfae18582c085bf 0x8c21f6c1fb0459 0xa3405743ef81b2 0xfc604b80a6851b) (w 0xae21f9c1e1044d 0x1f4091827905b6 0x5e4063822487eb 0x1f4125827a87ef)) (q (w 0xfe606a822484f7 0xa221fdc3150505 0x29c1fec2c505c2 0xbfc16143ff82b2) (w 0x10060dd815905da 0xbc2201c2e10589 0x80c0ac42f1863e 0x9e613c807c863f))) (q (q (w 0x5821fcc18f07f1 0xf8c18b4405878a 0x3f607e81c087c7 0x7ac09183df05f5) (w 0xb3618582cc83d7 0x84c11a42fb8646 0xc8c185829087bf 0x8c611880af0523)) (q (w 0x9d4185c3090485 0xc2c15a44078002 0xad2185c1230002 0x65c0af44098612) (w 0xafc18a82ac8817 0x2be04b80ae881b 0x922207c05b0375 0xb8416842498496))))) (q (q (q (q (w 0x1da168c2950497 0xcc0ab441180b6 0x76c0fa4185830a 0x1056105821e8827) (w 0xe2209dc13b0825 0xdda209c39101e2 0x51c0af441780a6 0xb4616880b28833)) (q (w 0x55212fc25504bd 0xfac18b441b81e2 0x3b410d815b07d7 0x56e0df81c103b6) (w 0xb1410f81fb02ad 0xa241278253062e 0x90c0004253850a 0x95c1464243848a))) (q (q (w 0x93c1608156848b 0x87c05283170406 0x93e01880cf04a6 0x95e1c080f106f1) (w 0x9ba142c12f0435 0x95414b426f84aa 0xa5e01883f0851b 0x1f212ac2550515)) (q (w 0x94c052428b880e 0x93c067803103fa 0x94e13a807c849f 0x9d610d83eb02ad) (w 0x48a160c0210231 0x14c1ca42b5856a 0x7860f081be858b 0xa0e141831504b5)))) (q (q (q (w 0xaba18bc031014d 0x10340ac42af85fe 0x101e1f4825a87e3 0x8f611f823d0001) (w 0x8fe12682bf02ad 0x58a126c3c90501 0xe40b2440d85a2 0xc5e12a83168073)) (q (w 0xdf211bc213046d 0x1e220ec38d0172 0x87a20fc05b03b2 0xc6414480a503fa) (w 0x70409981be8843 0x29c10081b88847 0xf0c1648156884b 0x10a60cf8238884f))) (q (q (w 0xbca215c41302b1 0x7a41fa42f3862a 0x7fc0e541e783ce 0xaae155811883d3) (w 0x4241eb82c902c5 0xf7418e442d828e 0xbd617f82f4863b 0xbb215fc2f3057d)) (q (w 0x4140e742ed85fe 0x7a60f4816285e7 0x211ac1ed0469 0x7c08e42498492) (w 0x4760d581c8803f 0xa7217fc3f10231 0x6ac0e5429d853e 0x51c213429f8212)))))) (q (q (q (q (q (w 0x48c20482a287bb 0x3c41db43f181f6 0x74c14f43b78746 0x91e1238000853f) (w 0x1f2000c2410001 0x9cc03e424184e2 0x1f613b807c84e3 0x48a139c2b10245)) (q (w 0xadc09142778566 0xace15c81228563 0x6b2091c2bb0245 0xb9c0d642b785c6) (w 0x6b617281ac8573 0x81215dc3030409 0xc1410242e3860e 0xaee18a82ba840b))) (q (q (w 0x90212ec2e104b9 0xc341394241861a 0x6187800084e7 0x9da138c30f04e1) (w 0xc241344277861e 0xa8e18482a284d3 0xada154c3090551 0xbf415242b78612)) (q (w 0x1f617e807c854b 0xa9a158c2fd0561 0xb6c12342a785b6 0xace16d82b2848f) (w 0xa2a16dc05b0849 0x2c204dc09b0132 0xb9619382e1851a 0x6ec041812f07e9)))) (q (q (q (w 0x42c12142e78372 0xbf60b08165029a 0x3e2181c3cf0785 0x52418542a18542) (w 0xc7c05243058296 0x8e2183c3fb07d2 0x19c08e43098426 0xc3e0d28156861b)) (q (w 0x2ca04ec09d0161 0x1f414c431580ca 0x8ba03ec0c501c2 0x77a070c08b011a) (w 0x9f2117c27305f2 0x77a13ec0930482 0x540e541df8106 0x234044811c802b))) (q (q (w 0x560098014811b 0x87208ec1ab036d 0x46a0dbc1dd0102 0x1c03c411b827a) (w 0x7760f6823a827b 0x3aa09dc1e50275 0x4dc0e540eb812a 0x19c0d581d5061a)) (q (w 0x8ee0f2822c826f 0xbda14cc1ed0399 0x91413542f7851a 0xc7e0298342848b) (w 0x82c1164409817a 0x78c0c883d4884b 0x109e067821c8323 0x72a217c1fb02c1))))) (q (q (q (q (w 0x5dc0ab43e587ca 0xfc0b1417782ea 0x10ce04b80a48863 0x10d60cb80d9079d) (w 0x6a221bc3fd0149 0xcc05241a9828a 0x89e06982268067 0xb4a21cc21307f1)) (q (w 0x95417742e185c2 0xfbe10583ee8877 0x56221ec0970575 0x3640584437886e) (w 0x101e2038048887f 0x1b2050c0a10575 0xfc1bb406d84d2 0x424038811884d3))) (q (q (w 0xd41244119853e 0xf4405842498052 0xa7e1e483cb007e 0x87a04dc09b0149) (w 0xfb40b0444181a2 0xb46168816087db 0x8da221c03f02c9 0x4cc07f41ed83da)) (q (w 0x82c0cb822c846f 0xf5e0c183d6888b 0x4460e681390221 0x103a09cc1d50619) (w 0x354055430d8356 0xa2a01bc0370157 0x22c0628023002a 0x2cc03b80a70146)))) (q (q (q (w 0xa341378255015e 0x28a045c067012e 0x95404580770102 0x22e033809704de) (w 0x234048824500ed 0x23609c806703aa 0x2400a8023048d 0xf2c05381bb0166)) (q (w 0x9b413583fb05d6 0x75402d81ab012e 0xc053400980ce 0x5604b82550116) (w 0x3e4106814b05c5 0x45409781df048e 0x6ec0dc82e7000a 0x1dc008801505de))) (q (q (w 0xa9c17c800900f2 0x72c09b82790482 0x2340d5806703aa 0xb8a004c05b012e) (w 0xb8a011c211029e 0xa8c10780f9060a 0x22e09782b5045e 0xb8c11e81490541)) (q (w 0x2404582110046 0x6e408a812f0106 0x4dc00a82ef0376 0x72c03c801100ee) (w 0x560d5806703aa 0x2a2011c2b90601 0x5e4063815707fa 0x10c203bc2210446))))))) (q (q (q (q (q (q (w 0x840848049079a 0x10ec0dd4083807e 0xfc216408b814e 0x35601f8048811b) (w 0x67207cc21303b9 0x58a097c27705b2 0xa140aa41378212 0x52618983e90312)) (q (w 0xfd20a5c0e30851 0x9920a7c1990336 0x29a030c061048e 0x1c030419d80b6) (w 0xca003c0a3014a 0x3bc1854033819a 0x25c01f80b080c3 0xad4154810e819b))) (q (q (w 0x77603380ae821f 0x220efc25f0091 0x77405180dd010e 0xbc41e583fb012e) (w 0x9b417581b904d6 0x260ea81ab00b6 0xe605a81050071 0x21e0cb843502c9)) (q (w 0x7a205ac183049d 0x1ea086c10d0086 0xb9411941658042 0xfc06c843507a2) (w 0x71c11841dd832e 0x65c21a808707a2 0x21e01f80d903ba 0xb920e3c14702a9)))) (q (q (q (w 0xfc1f783cf07a2 0x16c05141dd81b2 0x836078815883d3 0x28a107c1970885) (w 0x3c418340998132 0x19412142118062 0x9c4133422184a6 0x522117c06b0447)) (q (w 0x1a40864149828e 0x43607883e680d3 0x10e41de42318836 0x8ce1d8833b0776) (w 0x8f615882d70319 0x3e2120c01700f1 0x82411640f981c6 0x1408a83f0848b))) (q (q (w 0x5dc0b18049026a 0x55c0ac812d0786 0x5240914005828e 0x4560cc819b0416) (w 0x2a2091c1ed06e9 0xc2a065c0cb00ba 0x94a123c0f3020e 0xc09e406d80da)) (q (w 0x25c02b82628007 0x41c07d413d80b6 0xb5416b8273054a 0xdda07dc12d031a) (w 0xad20c6c33301a6 0x262127c18902fe 0x9fc04940998192 0x38c0f640938486))))) (q (q (q (q (w 0x42c12340e386e2 0x4412041ed81de 0x4c00680788483 0x8a006c24102c6) (w 0x2cc05880670456 0xcec0c783b08027 0x10404e4023844a 0x276071836680f3)) (q (w 0xd9c1ba80f906e1 0xd4c14c834e81c7 0x63e06f814e81f3 0x4da0fbc1e503ed) (w 0x6ac0dc422b8592 0x1c03f80e88483 0x42c0b140078146 0x6ee0d581ba80ff))) (q (q (w 0x4ba03fc04300fd 0x5d60ba81830312 0x182123c08f00d5 0x384074406181e6) (w 0xd4121824e81c3 0x3a60ac81550052 0xed2079c111039d 0x4b411e411180a6)) (q (w 0x93e20381588487 0x8f2131c3e50861 0x10d41e1423d81ea 0x8ac20d4265832e) (w 0x92c002422b828e 0xa3c14a83e904ba 0x9de14780b084e7 0x6fa13cc1df05a5)))) (q (q (q (w 0xdda11bc1c1046e 0xaaa13fc053017a 0xcfa142c07f0216 0x65411a428b817e) (w 0x92c03f80e8846b 0xa3c14a819b07d2 0x25c06c80b10606 0xfbc17d841880ff)) (q (w 0x43a150c19b020e 0xf0c0b1819b0022 0x51c12d82cb0092 0x1fe0a3807e8547) (w 0x17c04d80db01c1 0xb1c12a80a90196 0x564183829b0642 0xf400d804880bf))) (q (q (w 0x3c4108805f04b6 0x7940e8401b828e 0xad409b82b680bf 0x66c0cc82bb0496) (w 0xc0c147829501de 0x25c0a380b100fe 0x1a03fc0d90416 0x182003c29d04aa)) (q (w 0xc6c074841502fe 0x1041508007058e 0x51c06c807f0086 0x922003c097019e) (w 0xacc05281ad00d2 0xaec0a482f50496 0x66c0cc83fb022a 0xc0c1478293052a)))))) (q (q (q (q (q (w 0x51c10580d90162 0x12020c097019e 0xa241e4825d0806 0x1a61e380058502) (w 0x76c0ac83eb084d 0x1fe0e081bf01da 0x872034c03f00d1 0xc4c15d80a30362)) (q (w 0x4d40ba409b87f6 0xa14007840c8153 0xa3406640cb8216 0x386047807c81b7) (w 0x26c14740e98166 0x33c0a380410162 0x10606c80970416 0x26e0ab82dd034d))) (q (q (w 0xf0a077c0c7078d 0x32406880cd031e 0xaf421b828d0792 0x51c2158413058e) (w 0x42e01f80970062 0xe0208ac15d01e5 0x33c00d800700fe 0xc4105806f028e)) (q (w 0x740ef40078516 0x9841e1805505a6 0x34406f8271029e 0x9cc1e380cd0192) (w 0x62c08581af000a 0x6e08980310312 0x6c04681150725 0x44c003837704d2)))) (q (q (q (w 0x2ec14580310346 0x6e01f8040800f 0x6c00ec17106f1 0x1040b883888083) (w 0x1e05d828b000e 0xf0c09a8177025d 0x3d41e484030862 0x10dc1408289000a)) (q (w 0x33c04b803f078e 0x1c1cb83870062 0x68c14581470176 0x10605d8340800f) (w 0xf1c21b80f10009 0x10404b803f00ab 0x1fe1458031028e 0x10c41e180a902ad))) (q (q (w 0xa0414483c90806 0xde401f83c70153 0x8a40a380cf00fe 0x5c414580310176) (w 0xc40a3805480ff 0xd0a02ac03f012e 0x482003c00700fe 0x3b41db8019020a)) (q (w 0x5640248431028a 0x97412581af065a 0xa54139804f07d2 0xfc06c80cd051e) (w 0x51c1df80bb070a 0x8fa00cc28b0062 0x3340d4828f02f2 0x51c02780e7065a))))) (q (q (q (q (w 0x5c41d180550062 0x640cf80bb070a 0x1e1458007072a 0x2a200cc03100d1) (w 0x36a027c03f028e 0x1540ac82c701ce 0x1a6018814701e2 0xdfc00d804f078d)) (q (w 0xa2c0678031016a 0x38200dc0bb000e 0x108406680b301a2 0xb1c2018197051a) (w 0xc401f815707ba 0xddc1c780970306 0xa2c0a380bb0036 0xb141d9401b800e))) (q (q (w 0x1e06080070036 0x55a00dc10500bd 0xfa40198159047a 0x2c07d404f87f6) (w 0x29c0ac815702c6 0xfec1f4824b0066 0x51c058828f052a 0xb841e1400b812e)) (q (w 0x36402782768067 0x25c0a3819b0332 0x17e04b843e809f 0x2e0cc80d90015) (w 0xf1a03fc1350485 0xcc07382d304aa 0x2a601f80970786 0xfc005c04f0015)))) (q (q (q (w 0x36e11f828e809f 0x95a070c0310515 0xfa40ac80ed037a 0xa2c027804081f7) (w 0x13e00380e1042e 0xa2c02780a90081 0x7600e837e809f 0x292027c053009d)) (q (w 0x39c06640e187ee 0xe94034805504e6 0xed401f803102e2 0x1fc218406980a6) (w 0x92c0ac815702ee 0x334147829507d2 0x14c034830901ae 0xc4054804b032a))) (q (q (w 0xa2c0a3804f0082 0x912003c007042e 0x31c042822503ce 0x95419283c7052e) (w 0x5ec0c082d30496 0xf740b080dd02f2 0xc40a381970066 0x9540774033812e)) (q (w 0x5840bc82d3044a 0x13e018814707ba 0x35c06681a501b5 0x84c02781950472) (w 0x73203fc031028e 0x92c10483250476 0x36e0608342810b 0x3dc00ac2f10029)))))))) (q (q (q (q (q (q (q (w 0x24053808b0502 0x2604b805b0356 0x10b2073c0590279 0x3c41ff40e181c2) (w 0x5e41f940ef80b6 0x4fc00f40f7818e 0xba41378014803f 0x6ac02d81b905de)) (q (w 0x2141e14015812e 0xd040cb803f009e 0x21605e80b9067e 0x56403881b306c1) (w 0x9541f48049052e 0xb2c125820504be 0xf0c168820905a6 0x51c01f8097009e))) (q (q (w 0xcc1a7404f8062 0x50c0fc4033807e 0xcc1a0410582e6 0x7da019c0b9010a) (w 0xca40e480950286 0x944100836900a2 0xd5401f806705a2 0xfc1e182cf05ea)) (q (w 0x51c05e837106ca 0x21401980b9032e 0x13c1bf408581b6 0x1002085c17103c2) (w 0x16c090c0ef0402 0x4be1c0825706f2 0x7840188147009e 0x3d40ac410b8216)))) (q (q (q (w 0xa241fd84030546 0xfc02d80f5852e 0x5c40f0837f075e 0x70c01881470226) (w 0xfec02d8296827b 0x33409fc28f04e6 0x3d20a1c031007e 0xc40a3805b01de)) (q (w 0x4a077c097007e 0x12402b825904f6 0x9cc0028021052e 0x37406f80ef073e) (w 0x51c01f80970286 0x51c09781990062 0x66409e81e10062 0x88a07ac1c30216))) (q (q (w 0x37406f806b00ba 0x95406680b3052e 0x56406582c7051a 0xfc018814701e2) (w 0x7841b0406b812e 0x5c41ad806b0197 0x70c07a835f06ae 0x97c038804880d7)) (q (w 0x1416882d3052e 0x51c01f80970786 0x9e41e140f58062 0x12400982588217) (w 0xa5c02b807104f6 0x1406e80df0166 0xfc04b814304e6 0x482009c031028e))))) (q (q (q (q (w 0x1aa090c05b01e2 0x4c07a406b8172 0xdfc1d880090027 0x3d603581710062) (w 0x4841bc80090741 0x57c07d82ca8013 0xde40848031028e 0x4be13c813681f7)) (q (w 0x18207dc01301f5 0xbfc07d819b0332 0x84097803d0076 0x4c1c183790212) (w 0xc40a380f50012 0x2605c833d00d6 0x58a01dc0bd067d 0x12412c83c905e6))) (q (q (w 0xea01ec03f0042 0x2606d80850012 0xa5c1448403061d 0x13c03f83b900b6) (w 0x1860188147007e 0xb0c12a82ed05b5 0x6341ed406b858e 0x1ac0c2815702f2)) (q (w 0x84c02d807703b6 0x18405c83870702 0x36c0188009028e 0x18c02b807c80d7) (w 0x2c400c829700ef 0x25c13980050166 0xd0403ec031007e 0x2403580b9035e)))) (q (q (q (w 0x1fe01f807e80d7 0x1ae06d806b0679 0x21605e809d06e9 0x1f2035c06b0075) (w 0xe92030c061035e 0xed41dc812102e2 0x51c02781950612 0x1dc059404f8062)) (q (w 0x640028273052e 0x50c06b804f035e 0x1ac004803f012e 0xdfa027c0db0062) (w 0x1de10980b90296 0x13c03b80b9070d 0xdb2027c06b0012 0x2f403ec2130296))) (q (q (w 0x1ac004809d86a6 0x4fc059404f809e 0x52a07ac03f012e 0x3ee1b1835f0426) (w 0x36c004806b009e 0x7940e640098686 0x1ae01880f4809f 0xea073c0e7014d)) (q (w 0x1841a040338066 0x18606080330172 0x1841ab807f06c5 0x18606080330172) (w 0x7541b780950209 0xd540288329010a 0x2f4060803300c2 0x2410b815d02a6)))))) (q (q (q (q (q (w 0x562019c3430346 0x9541f48297036a 0xfc1e182d30596 0x3ba030c031028e) (w 0x76400e80610332 0x12408b843080c3 0xb1c15e825f0792 0xd6c078815900ff)) (q (w 0xd7c1ab8171007e 0x1860a3803100c2 0x18400981e10701 0x30401d80610196) (w 0x18600480330172 0x74c1af817106b5 0x5c41b4408583aa 0x75c00e801306da))) (q (q (w 0x8240e2843c8027 0x4dc07080b30596 0xfc1ad8273000a 0xd5c0b88031012e) (w 0x214009835f06aa 0x30405e814700c2 0x4e00480330172 0x1d414b82830091)) (q (w 0x274018806b00b6 0x2e40ec801d007e 0x18600980090066 0x1ac0028073052d) (w 0xe1a035c031007e 0x18405c806b00ee 0xcc060801301f6 0x1f41ba40618012)))) (q (q (q (w 0x4c01980bd00c2 0xc403f842a8027 0x2ec1b3837704d2 0x6bc0ec8359017e) (w 0x452030c389028e 0x4c019838f02e2 0x6407b808c80d7 0x2ec1b383770062)) (q (w 0xe4c0eb8359017e 0xe24030839100d6 0xcc009838f02e2 0x7bc09440098012) (w 0x4e0f18215039a 0xd2c00cc0530011 0x892030c1710067 0x1841a240138026))) (q (q (w 0x1ae025833680c3 0xd12039c04b0669 0x754120407582e2 0x1f60b8834a80ef) (w 0x51c0ec80310241 0x78419f834d00c2 0x15c051407f867a 0x2360ea830c810b)) (q (w 0x46200ac1d50029 0x2dc03f409583a6 0x240b88110813b 0x5c403940cb874a) (w 0x3be14c80ca80e7 0x10c206ac02101a9 0x3de1e480f585e6 0x3bc0a3803d070d))))) (q (q (q (q (w 0x5740a98172807b 0xfc11a810a81f7 0xf41a082130042 0xf604e833d01de) (w 0xd8c1c380830195 0x8ca065c147077a 0xfe403940ef8096 0x32c10980090066)) (q (w 0x1ce03f803d013a 0x20c01981a301dd 0x241a08147042e 0x12c1fc83308067) (w 0x84c004801906be 0x27406580730066 0x72019c07f007a 0x99403e401d8032))) (q (q (w 0xd1400e8009007e 0x3ea00ec033013a 0x2dc1a0403d8226 0x10c40f6815880e7) (w 0xfa41e583c900f2 0x42c12d82590332 0x1cc06c803f01aa 0xcf400481470042)) (q (w 0x7603f8033003a 0xce004806906e9 0xfc132800b0151 0x10c408b80068017) (w 0x83412782bd0792 0x1e01f814701e2 0x1406380e10045 0x25c02a804b022a)))) (q (q (q (w 0x24003803f0226 0x640198213067e 0x1600e80610082 0x85c020800b0515) (w 0x2fc00e80050012 0xbdc0e54005803a 0x98c100840c800f 0x7c40944009807e)) (q (w 0xb4197400b87be 0x1fc00280250156 0x14018833e8033 0x102a002c019017e) (w 0xd4a00cc3c905e6 0x5b41ce401d8532 0x14c1a540238732 0x141a3816d004b))) (q (q (w 0xd740b6835e805b 0x10605c83408067 0x65c071404b8686 0xb40254055832a) (w 0x12e0c98226805b 0x35c0f2803903a1 0x640fd83c5045a 0x661ec83c9032e)) (q (w 0x6e107801b07d9 0xe6002816d068d 0xe4030c0250685 0xf241ec801a8073) (w 0xe200dc197007e 0x2b406140398182 0x39a034c039005a 0x65c06e8161029a))))))) (q (q (q (q (q (q (w 0x1ce04b80b300ca 0x68c00280d50065 0x1e60b6835c8067 0x5b40ce81e10755) (w 0x96c1fd800500f2 0x1e601680970072 0xb403c80330045 0x5c40d18039000a)) (q (w 0xce0f083ae8047 0x94a03cc1e10771 0x31402b805905fa 0xc240ca80a5014e) (w 0x23c019807300f2 0x67406680b301ae 0x9641fd83cb0792 0xfc19e80d504b6))) (q (q (w 0x8c01680970072 0xce0b783448047 0x8e0028023068e 0x15e002816d06d5) (w 0xa7c06b801b0245 0x96402b836d00aa 0x3940b7836901aa 0x8c1b5835500d2)) (q (w 0xb40e180050072 0xb60b6834a8047 0x4c1134039863e 0x2e4199818d0326) (w 0x8c015803901ca 0x15600283468073 0xa4420240398072 0x65c06c805f086a)))) (q (q (q (w 0x194040809280af 0x107c051807b00c6 0xcc419c805b03b2 0x4c0254059812e) (w 0xcd2009c19301a6 0x11c028801300b2 0xa0406d80c303c2 0xb402b801b04d6)) (q (w 0x9c017802b02de 0xe401f80ad0046 0x7419f8005068e 0x37c03180ae8037) (w 0xae02183148047 0x81a01cc09703d1 0x2a021c12902a2 0x84c02181270342))) (q (q (w 0xc0ce400b8322 0x1dc177826f04aa 0x25c0ea805b002a 0x134197400380ce) (w 0xd34001834e802b 0x4c11381db067a 0x78402080150326 0x2cc0ff80068007)) (q (w 0x1e0048203081a 0x1a004c0bd0685 0x75c0338109007e 0x4e08482c0800f) (w 0xcfc1a580030685 0x1aa001c16d004a 0xc004803700a6 0x21c21a842e8007))))) (q (q (q (q (w 0xa004c197007e 0x80c200400382da 0x16c0ec80f10116 0xde0318220802b) (w 0x8420f808900f5 0x3c408e404380b6 0x12e0688084808f 0x1361be800506f5)) (q (w 0xc400a81ff0419 0x166126843080af 0xf1a000c0270001 0x552013c14700b2) (w 0x1661f482eb021a 0x43a01bc0c9006d 0x65c1ee405f826a 0x6017800080c7))) (q (q (w 0xbe05882470165 0x1961e080910849 0x162009c1d70025 0x9cc059405981e2) (w 0x17c0b04069812e 0xe2202fc03f0862 0xf8409b406b80a6 0x2dc19f4073828e)) (q (w 0xb1c100831680ef 0x5602d8057002a 0x19c03440578062 0x1c414b4067807e) (w 0xb4c12f82550092 0xfc01883c305a2 0x46a034c097028e 0x65c0ee4071820e)))) (q (q (q (w 0x1ee0c181c680f3 0x61c0d3812b0435 0x1fc0be81ea80ff 0x18c03380f880ff) (w 0xd0404b803f033a 0x19e0c18031067a 0x334068806301d1 0x60c04b8433007e)) (q (w 0xf5c1638255051a 0x95403340818062 0x19e01883d7058e 0xd22041c20b02b5) (w 0x19e05c80c100ce 0x19c1a880050691 0x5ac01d816f068e 0xf8c2204067868a))) (q (q (w 0x19c03e404b8096 0x5ac11b4067868a 0x14c05c8342810b 0x109a044c341010f) (w 0x6fc05281db03fa 0xb1c20182550632 0x33c018814702b2 0x5c40b480f28117)) (q (w 0xea404583ac8123 0x2e40168091071e 0x7841a881c101da 0xb404280b7067e) (w 0x9d2016c0890682 0x1160c1820b008a 0xe441c580570711 0x1c403f821e810b)))))) (q (q (q (q (q (w 0xb7c18d844500ca 0xa2412a83d9055e 0x82c0518281050e 0xbb40c1823080cb) (w 0x1c61448403050e 0x19a03fc409067d 0xcfc03780c300ae 0x1be06080bd06ae)) (q (w 0x1d2042c08506b1 0xcf41a6834700ae 0xb405b833f0176 0x2261a0834b02da) (w 0xdec1c0805700fd 0xe1a045c02d0112 0x6dc03640918532 0x59420f8099001a))) (q (q (w 0x95418982cd0086 0xc9c190832304de 0x36010805b03b2 0x34027c04f0889) (w 0x22401683810386 0xdf2006c0910416 0x22c006806d82ce 0x24e13f833e801b)) (q (w 0x222006c089001a 0x9f40b240938126 0xf04193826f0086 0x14419580eb01ae) (w 0x33c06880c906ee 0x2440cb8065018e 0x80c0ec80890386 0xb41c0805b001a)))) (q (q (q (w 0x22c03680930042 0x340608356801b 0x105a006c089082e 0x36006808900ce) (w 0x13400180bf0035 0x36006838502ba 0x2241c0806f082d 0xdf40b3837b005a)) (q (w 0x8605d800d801a 0xc41cb80630719 0x1112026c183016a 0xe5c1c683d7063a) (w 0x222031c0b50062 0x840b3808500a6 0x3405b833f0172 0x14c0424065805a))) (q (q (w 0xe8c00d839a80db 0x216029841c80df 0x2dc044808b8036 0x2e403282c5001a) (w 0xd42032c089001a 0x224032816b0116 0x222032c00d016e 0x5ac0364085810a)) (q (w 0x224016808502ce 0x2dc19f80b90042 0x4ec022406d801a 0x51c02680630136) (w 0x8a40ae81830062 0x14c1b94045832e 0x2e4032806d008a 0x22400680b7067e))))) (q (q (q (q (w 0x1440db827c808b 0xa0402181650132 0x76400c831104d6 0x114029839100b6) (w 0x194036820b005a 0x3405b833f0172 0x14c1ac40198112 0x22400680b90042)) (q (w 0xa641cb40198032 0x3405c801900a6 0x2d403f400d8112 0x8605a80808033) (w 0x51c0ac80f70579 0x46008805e805b 0x104201bc0d1006d 0xdc011801f04fa))) (q (q (w 0x264147826d055a 0x1c402580590072 0x76404b820b0306 0xd401480f100b6) (w 0x5a41a54015802a 0xd2c0b880f2803f 0x8e01d831f003e 0xeb2014c1670691)) (q (w 0x6c10b806f02e2 0x1aa01ac023013e 0x5a40b5839d00ce 0xe6033838c806f) (w 0x6c01b803500a6 0xd2201ac023013e 0x6e011809f0036 0x6c01bc167068d)))) (q (q (q (w 0x1160f0834c8087 0xd402280570679 0xd606080230086 0x6c021c16900c1) (w 0x3c117401b806a 0xf4c024819d011e 0xb4c146825f04aa 0x58c20680d10192)) (q (w 0xfc0188147004e 0x25c1d683af0752 0xe9c05a8038801f 0x4b402f4035875a) (w 0xac0bb83ff02ae 0xc404b8069028e 0x100c14083c90796 0xe2015c2970512))) (q (q (w 0x70c01583ad0032 0xd440b58171001a 0x8c02d81130036 0xae03383728033) (w 0x5c400c83a900a6 0x3200cc11302de 0x324117403981ea 0x4053843300ba)) (q (w 0x334017808f04ce 0xe4169828d04aa 0x6c1a880970386 0x3401f80190046) (w 0xc94027801c8003 0x70c00784310496 0xd440b5816f02e2 0x340d780230036))))))))) (q (q (q (q (q (w 0x3c00b8000801f 0x5bc0b880348003 0x44c00d835102d6 0x62400840178046) (w 0xc40ab81770092 0x72008c3e9007e 0x92c00883a9032e 0xb44147829504ba)) (q (w 0xfc00780010166 0x8c04b81c3002e 0xd440b78171001a 0xaa000c1130036) (w 0x51c1d4801d00f2 0x5c40068001002e 0x44c00d835102de 0x704076802c8003))) (q (q (w 0x8c0188021075e 0x6c1a88171001a 0x73a007c0170002 0x3c1d581c1023e) (w 0xd42000c00102de 0x20c1a9400f8036 0x8c0c180310532 0xd1c00a834c8023)) (q (w 0xd4c0608067067a 0x394011800f001a 0xda006c29902ce 0xc7c006800f0022) (w 0x3ca006c349003e 0x6006815d0002 0x19a006c00506a1 0x30419e400f8226)))) (q (q (q (w 0x5b402a83488023 0x5e0e98046802b 0x3fa00cc07b0019 0x6e0b6842302e2) (w 0x5b400d81710201 0x4e415f80188037 0x5ac19e83410692 0xd4405a828b00ee)) (q (w 0x7d40f281f307aa 0xd3c00d834b01da 0x44c03383430002 0x4040a08347069a) (w 0x40c0998131024a 0xc7a00cc34902ce 0x6c1a5800f801e 0xbac0468076803b))) (q (q (w 0x4c00382ad0682 0xd340768001069e 0x4e00e83450032 0x4c19e80c1063d) (w 0xc7a009c01b0696 0x3c07f401980ce 0xd0c00d8024801f 0x21c1a5401d8182)) (q (w 0x1c01440218036 0x7419e80210682 0x3f41a28001069e 0xd2c211800f0026) (w 0x7a007c0130036 0xd1402b801380fe 0xd2400781bd069a 0xd1c006834902d6))))) (q (q (q (q (w 0x6e1a8833d0006 0xd4c00480150695 0x2ec1a783410016 0xd2400283470002) (w 0xd441a1801b0086 0xd1a004c0c1000b 0xe1a880090006 0x4403380570075)) (q (w 0x3c0de834d0006 0x282001c351000a 0x6ac11580170432 0xabc04a833d0516) (w 0x6ec03982cf05ea 0x51c09b82cb05d6 0x16078800d03a6 0xcf2004c0bb0679))) (q (q (w 0x2d400f400b8516 0x15c00180670686 0x340e0834c801b 0x441a1400d801e) (w 0x3400f8003016a 0x1c020400d806e 0x4033834f0022 0x14c00683490686)) (q (w 0x1d200ac16d0696 0x41a780270212 0xd2c067800d0692 0xc00a8347016a) (w 0x340048340801b 0x1f2004c0110686 0xd140338343016a 0x240e0834d00ae)))) (q (q (w 0x3c0018015068e 0xd0401f80048007 0xd140e08077069a 0xd3c001800f02e2) (w 0xc00540058002 0x64002803c8013 0xca002c0050696 0x41a78009000e)) (w 0x1da000c005068e 0x600083410006 0x41a480030025 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1881553 : (runProg 5 (evenMask 217) (s1881553,get4 s1881553 0) p1881553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h44 h58 h59 h64 h79 h81 h116 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u124 := (R u81 (R Z4012 u60 60) 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have good : Claims4 f s1881553 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z2927 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u21 Z1078 21),Z3563,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R (R Z1762 u66 66) u97 97),Z3833,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2340,Z4057,Z2340,Z2340⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z3205 u122 122) u128 128),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1296,Z3632,Z1296,Z1296⟩,⟨(R Z1867 u116 116),Z3882,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u79 Z2428 79),Z4107,(R u79 Z2428 79),(R u79 Z2428 79)⟩⟩,⟨⟨Z528,Z3319,Z528,Z528⟩,⟨(R u124 (R u92 Z1438 92) 124),Z3710,(R u124 (R u92 Z1438 92) 124),(R u124 (R u92 Z1438 92) 124)⟩,⟨(R u120 Z2049 120),(R u81 Z3986 81),(R u120 Z2049 120),(R u120 Z2049 120)⟩,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R Z906 u17 17),Z3470,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1577 u15 15),Z3763,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R (R Z2193 u44 44) u59 59),Z4026,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3105,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 Z1130 21),Z3569,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1773,Z3854,Z1773,Z1773⟩,⟨Z2346,Z4067,Z2346,Z2346⟩⟩,⟨⟨Z469,Z3211,Z469,Z469⟩,⟨(R (R Z1314 u28 28) u58 58),Z3645,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3901,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩,⟨(R (R Z2485 u80 80) u128 128),Z4115,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z3327,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1507,Z3716,Z1507,Z1507⟩,⟨(R u57 Z2070 57),(R u81 Z3998 81),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z2616 u59 59)⟩,⟨⟨Z956,Z3501,Z956,Z956⟩,⟨(R (R Z1628 u28 28) u64 64),Z3775,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u124 (R u108 Z2255 108) 124),Z4038,(R u124 (R u108 Z2255 108) 124),(R u124 (R u108 Z2255 108) 124)⟩,Z2824⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u57 Z3124 57),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1144 21),Z3575,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R Z1813 u67 67) u97 97),Z3873,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2372,Z4071,Z2372,Z2372⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z3234 u59 59) u64 64),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3661,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u101 Z1936 101),Z3943,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2548,Z4134,Z2548,Z2548⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z3335,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1518,Z3722,Z1518,Z1518⟩,⟨(R u121 Z2096 121),(R u81 Z4014 81),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R (R Z2645 u83 83) u116 116) u123 123)⟩,⟨⟨Z992,Z3517,Z992,Z992⟩,⟨Z1726,Z3784,Z1726,Z1726⟩,⟨(R u124 (R u108 Z2266 108) 124),Z4043,(R u124 (R u108 Z2266 108) 124),(R u124 (R u108 Z2266 108) 124)⟩,(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z141,Z3166,Z141,Z141⟩,⟨(R u57 Z1242 57),Z3610,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1842 u44 44),Z3878,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2394,Z4103,Z2394,Z2394⟩⟩,⟨⟨Z512,(R (R Z3260 u123 123) u128 128),Z512,Z512⟩,⟨(R u124 (R u92 Z1427 92) 124),Z3668,(R u124 (R u92 Z1427 92) 124),(R u124 (R u92 Z1427 92) 124)⟩,⟨(R u101 Z1996 101),Z3953,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2563 u58 58),Z4147,(R Z2563 u58 58),(R Z2563 u58 58)⟩⟩,⟨⟨Z897,Z3432,Z897,Z897⟩,⟨Z1560,Z3752,Z1560,Z1560⟩,⟨(R (R Z2141 u44 44) u58 58),Z4019,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩,Z2663⟩,⟨⟨(R Z1013 u28 28),Z3524,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1734 u33 33),Z3810,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2329,Z4053,Z2329,Z2329⟩,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u57 Z2928 57),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 Z1080 21),Z3564,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R (R Z1763 u66 66) u97 97),Z3835,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2341,Z4058,Z2341,Z2341⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3206 u122 122) u128 128),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3635,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3883,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩,⟨Z2435,Z4112,Z2435,Z2435⟩⟩,⟨⟨Z532,Z3321,Z532,Z532⟩,⟨(R u92 (R Z1441 u76 76) 92),Z3712,(R u92 (R Z1441 u76 76) 92),(R u92 (R Z1441 u76 76) 92)⟩,⟨(R u120 Z2056 120),(R u81 Z3988 81),(R u120 Z2056 120),(R u120 Z2056 120)⟩,Z2594⟩,⟨⟨Z941,Z3488,Z941,Z941⟩,⟨(R u79 Z1589 79),Z3769,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R (R Z2194 u44 44) u59 59),Z4033,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z3106 57),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 Z1131 21),Z3570,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1774,Z3861,Z1774,Z1774⟩,⟨Z2348,Z4068,Z2348,Z2348⟩⟩,⟨⟨(R u12 Z471 12),Z3227,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),Z3652,(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u37 Z1908 37),Z3902,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨(R u57 Z2490 57),Z4116,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z3328,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1511,Z3718,Z1511,Z1511⟩,⟨(R u57 Z2074 57),(R u81 Z4000 81),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R Z2618 u59 59)⟩,⟨⟨(R Z959 u17 17),Z3508,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1656 u80 80) u128 128),Z3776,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u124 (R u108 Z2257 108) 124),Z4039,(R u124 (R u108 Z2257 108) 124),(R u124 (R u108 Z2257 108) 124)⟩,(R (R Z2829 u53 53) u56 56)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u121 Z3132 121),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1206 u56 56),Z3577,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1818,Z3874,Z1818,Z1818⟩,⟨Z2374,Z4072,Z2374,Z2374⟩⟩,⟨⟨Z478,(R (R Z3236 u59 59) u64 64),Z478,Z478⟩,⟨(R (R Z1365 u28 28) u59 59),Z3663,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u101 Z1937 101),Z3945,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2551,Z4139,Z2551,Z2551⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z3337,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1542,Z3724,Z1542,Z1542⟩,⟨Z2117,(R u81 Z4016 81),Z2117,Z2117⟩,Z2650⟩,⟨⟨Z993,Z3519,Z993,Z993⟩,⟨Z1727,Z3786,Z1727,Z1727⟩,⟨(R u108 (R Z2271 u76 76) 108),Z4048,(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,(R (R Z2858 u87 87) u117 117)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z3179 u58 58) u64 64),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u57 Z1245 57),Z3615,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1843 u44 44),Z3879,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2399,Z4104,Z2399,Z2399⟩⟩,⟨⟨(R u12 Z516 12),(R Z3263 u123 123),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u124 (R u92 Z1429 92) 124),Z3670,(R u124 (R u92 Z1429 92) 124),(R u124 (R u92 Z1429 92) 124)⟩,⟨Z2011,Z3954,Z2011,Z2011⟩,⟨(R Z2565 u58 58),Z4152,(R Z2565 u58 58),(R Z2565 u58 58)⟩⟩,⟨⟨Z898,Z3433,Z898,Z898⟩,⟨Z1562,Z3756,Z1562,Z1562⟩,⟨(R (R Z2143 u44 44) u58 58),Z4022,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩,Z2753⟩,⟨⟨(R Z1015 u28 28),Z3525,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1735 u33 33),Z3820,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨Z2330,Z4054,Z2330,Z2330⟩,(R u57 Z2924 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 Z1081 21),Z3566,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1765,Z3840,Z1765,Z1765⟩,⟨Z2342,Z4063,Z2342,Z2342⟩⟩,⟨⟨Z459,(R (R Z3207 u122 122) u128 128),Z459,Z459⟩,⟨(R (R Z1311 u28 28) u58 58),Z3637,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1889 101),Z3885,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u16 Z2439 16),Z4113,(R u16 Z2439 16),(R u16 Z2439 16)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z3322,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u21 Z1449 21),Z3713,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u120 Z2057 120),(R u81 Z3994 81),(R u120 Z2057 120),(R u120 Z2057 120)⟩,Z2598⟩,⟨⟨Z944,Z3495,Z944,Z944⟩,⟨Z1606,Z3773,Z1606,Z1606⟩,⟨(R (R Z2195 u44 44) u59 59),Z4034,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,Z2806⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u57 Z3111 57),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1133 21),Z3572,(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1785,Z3866,Z1785,Z1785⟩,⟨Z2353,Z4069,Z2353,Z2353⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z3232 u59 59) u64 64),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1341,Z3653,Z1341,Z1341⟩,⟨(R u37 Z1910 37),Z3916,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R (R (R Z2511 u17 17) u33 33) u53 53),Z4124,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R (R Z2511 u17 17) u33 33) u53 53)⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z3331,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1512,Z3719,Z1512,Z1512⟩,⟨(R u57 Z2080 57),(R u81 Z4002 81),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R (R (R (R Z2642 u83 83) u113 113) u116 116) u123 123)⟩,⟨⟨(R Z962 u17 17),Z3509,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1712,Z3780,Z1712,Z1712⟩,⟨(R u124 (R u108 Z2261 108) 124),Z4041,(R u124 (R u108 Z2261 108) 124),(R u124 (R u108 Z2261 108) 124)⟩,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u121 Z3137 121),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u120 Z1228 120),Z3578,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1822,Z3875,Z1822,Z1822⟩,⟨Z2382,Z4077,Z2382,Z2382⟩⟩,⟨⟨Z479,(R (R Z3258 u123 123) u128 128),Z479,Z479⟩,⟨(R (R (R Z1393 u83 83) u89 89) u123 123),Z3665,(R (R (R Z1393 u83 83) u89 89) u123 123),(R (R (R Z1393 u83 83) u89 89) u123 123)⟩,⟨(R u37 Z1969 37),Z3949,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2557,Z4140,Z2557,Z2557⟩⟩,⟨⟨(R u16 (R Z801 u15 15) 16),Z3339,(R u16 (R Z801 u15 15) 16),(R u16 (R Z801 u15 15) 16)⟩,⟨Z1545,Z3742,Z1545,Z1545⟩,⟨(R (R Z2138 u44 44) u58 58),Z4017,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩,Z2651⟩,⟨⟨Z999,Z3521,Z999,Z999⟩,⟨Z1729,Z3789,Z1729,Z1729⟩,⟨(R u37 Z2278 37),Z4049,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z3180 u58 58) u64 64),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u57 Z1251 57),Z3619,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z1844 u44 44),Z3880,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R Z2406 u15 15),Z4105,(R Z2406 u15 15),(R Z2406 u15 15)⟩⟩,⟨⟨(R u12 Z521 12),Z3317,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u124 (R u92 Z1433 92) 124),Z3707,(R u124 (R u92 Z1433 92) 124),(R u124 (R u92 Z1433 92) 124)⟩,⟨Z2016,(R u81 Z3982 81),Z2016,Z2016⟩,⟨(R (R (R Z2588 u113 113) u116 116) u122 122),Z4153,(R (R (R Z2588 u113 113) u116 116) u122 122),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩⟩,⟨⟨Z901,Z3437,Z901,Z901⟩,⟨Z1566,Z3759,Z1566,Z1566⟩,⟨Z2170,Z4023,Z2170,Z2170⟩,Z2771⟩,⟨⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z3545,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1752,Z3823,Z1752,Z1752⟩,⟨Z2332,Z4055,Z2332,Z2332⟩,(R u57 Z2925 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 Z1085 21),Z3568,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1770,Z3841,Z1770,Z1770⟩,⟨Z2343,Z4064,Z2343,Z2343⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z3210 u122 122) u128 128),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3639,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 Z1895 101),Z3886,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2456 u44 44) u64 64),Z4114,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z3325,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨Z1500,Z3715,Z1500,Z1500⟩,⟨(R u57 Z2067 57),(R u81 Z3996 81),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2613⟩,⟨⟨Z945,Z3500,Z945,Z945⟩,⟨(R u16 Z1609 16),Z3774,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u124 (R u108 Z2252 108) 124),Z4035,(R u124 (R u108 Z2252 108) 124),(R u124 (R u108 Z2252 108) 124)⟩,Z2823⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u57 Z3112 57),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u21 Z1140 21),Z3574,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R Z1788 u33 33),Z3868,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2371,Z4070,Z2371,Z2371⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z3233 u59 59) u64 64),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3656,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u37 Z1911 37),(R u81 Z3942 81),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2541,Z4133,Z2541,Z2541⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),Z3333,(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1513,Z3721,Z1513,Z1513⟩,⟨(R u57 Z2083 57),(R u81 Z4004 81),(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R (R (R (R Z2644 u83 83) u113 113) u116 116) u123 123)⟩,⟨⟨Z989,Z3515,Z989,Z989⟩,⟨Z1723,Z3783,Z1723,Z1723⟩,⟨(R u124 (R u108 Z2263 108) 124),Z4042,(R u124 (R u108 Z2263 108) 124),(R u124 (R u108 Z2263 108) 124)⟩,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3158,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u57 Z1239 57),Z3579,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1828,Z3876,Z1828,Z1828⟩,⟨Z2388,Z4078,Z2388,Z2388⟩⟩,⟨⟨Z504,(R (R Z3259 u123 123) u128 128),Z504,Z504⟩,⟨(R u124 (R u92 Z1424 92) 124),Z3666,(R u124 (R u92 Z1424 92) 124),(R u124 (R u92 Z1424 92) 124)⟩,⟨(R u37 Z1970 37),Z3952,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2562 u58 58),Z4146,(R Z2562 u58 58),(R Z2562 u58 58)⟩⟩,⟨⟨Z894,Z3341,Z894,Z894⟩,⟨Z1553,Z3746,Z1553,Z1553⟩,⟨(R (R Z2140 u44 44) u58 58),Z4018,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩,Z2657⟩,⟨⟨(R Z1011 u28 28),Z3522,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1732,Z3792,Z1732,Z1732⟩,⟨(R u37 Z2287 37),Z4050,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨Z160,(R (R Z3181 u58 58) u64 64),Z160,Z160⟩,⟨Z1288,Z3620,Z1288,Z1288⟩,⟨(R u108 Z1846 108),Z3881,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u79 Z2418 79),Z4106,(R u79 Z2418 79),(R u79 Z2418 79)⟩⟩,⟨⟨(R u12 Z522 12),Z3318,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u124 (R u92 Z1435 92) 124),Z3708,(R u124 (R u92 Z1435 92) 124),(R u124 (R u92 Z1435 92) 124)⟩,⟨Z2029,(R u81 Z3984 81),Z2029,Z2029⟩,⟨(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z4167,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122)⟩⟩,⟨⟨Z903,Z3439,Z903,Z903⟩,⟨Z1571,Z3762,Z1571,Z1571⟩,⟨(R (R Z2191 u44 44) u59 59),Z4025,(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u21 Z1077 21),Z3547,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3830,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2335,Z4056,Z2335,Z2335⟩,(R u57 Z2926 57)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1881553 ok1881553)
