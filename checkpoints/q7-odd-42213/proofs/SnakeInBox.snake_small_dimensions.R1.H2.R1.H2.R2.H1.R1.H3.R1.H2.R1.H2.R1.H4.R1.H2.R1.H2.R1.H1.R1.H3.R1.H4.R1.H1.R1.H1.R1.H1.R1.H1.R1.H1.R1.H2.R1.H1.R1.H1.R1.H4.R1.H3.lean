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
private def s2756143 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (lf 828759099802157192) (lf 40136939708425) (lf 1941613)) (node (node (lf 86321394720901) (lf 15436374118) (lf 86321394720901) (lf 86321394720901)) (lf 11879702673) (lf 14966972559) (lf 1711436586065559612)) (node (node (lf 12282159251) (lf 15772155968) (lf 12282159251) (lf 12282159251)) (lf 94905178124558541550665754) (lf 123709622493385) (lf 3408169)) (node (node (lf 1351717) (lf 16644882534) (lf 1351717) (lf 1351717)) (lf 4362592305) (lf 15101321431) (lf 3375445))) (node (node (node (lf 4630683653) (lf 116557896908816) (lf 4630683653) (lf 4630683653)) (lf 3288702989) (lf 972891882211819656) (lf 69826438291535)) (node (node (lf 13892968591) (lf 116559507521576) (lf 13892968591) (lf 13892968591)) (lf 3691405331) (lf 123709085556937) (lf 140203706269886)) (node (node (lf 14698127515) (lf 1925187) (lf 14698127515) (lf 14698127515)) (lf 68723570810909) (lf 122060556427418) (lf 3391797)) (node (lf 125905424130181) (lf 1614019) (lf 1013431976714764496) (lf 3293535))) (node (node (node (lf 4764803079) (lf 13087506460) (lf 4764803079) (lf 4764803079)) (lf 1433647) (lf 5436448837) (lf 15839396016)) (node (node (lf 84672462880915) (lf 117659824472116) (lf 84672462880915) (lf 84672462880915)) (lf 101167217803412) (lf 1744981) (lf 3547567)) (node (node (lf 121508719730837) (lf 117661971955796) (lf 121508719730837) (lf 121508719730837)) (lf 139100905971885) (lf 123709890978005) (lf 3277119)) (node (lf 56628540137479) (lf 125907571875973) (lf 13134568224772871192612) (lf 3359079))) (node (node (node (lf 4899020805) (lf 12215148598) (lf 4899020805) (lf 4899020805)) (lf 12819226767) (lf 1695823) (lf 1892535)) (node (node (lf 117110136283283) (lf 125356540198966) (lf 117110136283283) (lf 117110136283283)) (lf 136901614297269) (lf 120960574849172) (lf 3522841)) (node (node (lf 237585) (lf 139652339056726) (lf 237585) (lf 237585)) (lf 106115691405495) (lf 9298167940976811344076) (lf 3375433)) (node (lf 10920940892388331929636) (lf 98531217785703672605851654) (lf 13208364209916567371814) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (lf 1433773) (lf 12101424440460528091144) (lf 13429720636300764741676)) (node (node (lf 112710479126669) (lf 2031651) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 53331750412361) (lf 16980476092)) (node (node (lf 14429905047) (lf 13422362691) (lf 14429905047) (lf 14429905047)) (lf 104466222637210) (lf 1008925627905638600) (lf 3162411)) (node (node (lf 55528894308389) (lf 2031851) (lf 55528894308389) (lf 55528894308389)) (lf 106115557171377) (lf 14967070935) (lf 3490133))) (node (node (node (lf 10000343173) (lf 126453501706256) (lf 10000343173) (lf 10000343173)) (lf 7315365933) (lf 12175328519692063703106) (lf 16040911055)) (node (node (lf 7674638247921714299016) (lf 126455112319016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 29140480991253) (lf 14027432081) (lf 3227907)) (node (node (lf 14698373275) (lf 16913031292) (lf 14698373275) (lf 14698373275)) (lf 106115557187741) (lf 68725718605909) (lf 3522869)) (node (lf 6641602578041397330052) (lf 55530505183301) (lf 123709958062288) (lf 3490145))) (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 7315497029) (lf 811091)) (node (node (lf 46732801122323) (lf 12080472116) (lf 46732801122323) (lf 46732801122323)) (lf 34638307680295) (lf 12544200348022960848916) (lf 3326217)) (node (node (lf 990895282651873420) (lf 14227955796) (lf 990895282651873420) (lf 990895282651873420)) (lf 9298023808194401632412) (lf 121510733455517) (lf 3473729)) (node (lf 96218610196615) (lf 7822338331541218279556) (lf 15839568036) (lf 3506535))) (node (node (node (lf 4899282953) (lf 1597603) (lf 4899282953) (lf 4899282953)) (lf 1450033) (lf 6375989319) (lf 8523849851)) (node (node (lf 117110136283269) (lf 16644489270) (lf 117110136283269) (lf 117110136283269)) (lf 106115288703145) (lf 1540282755446358086) (lf 3326235)) (node (node (lf 6510092317) (lf 15772418144) (lf 6510092317) (lf 6510092317)) (lf 12953575607) (lf 69825498701915) (lf 3490121)) (node (lf 97318121824421) (lf 113812943986823) (lf 57731273498697) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 114912455614601) (lf 15906676909)) (node (node (lf 918828891648401540) (lf 17046683683) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460905) (lf 53331750363153) (lf 2089087)) (node (node (lf 188425) (lf 14362001475) (lf 188425) (lf 188425)) (lf 68723570860085) (lf 1117015867454554312) (lf 3309867)) (node (node (lf 88253503491431971867082756) (lf 16913465468) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115624304816) (lf 9371954918371161194702) (lf 3424599))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 1925325) (lf 16040714415)) (node (node (lf 1204243) (lf 138549740404776) (lf 1204243) (lf 1204243)) (lf 1387137825643986964) (lf 15101206673) (lf 3326211)) (node (node (lf 4093878293) (lf 117661166649416) (lf 4093878293) (lf 4093878293)) (lf 139100906021021) (lf 53332555767837) (lf 3473719)) (node (lf 1368103) (lf 55531042086981) (lf 1876069) (lf 3309923))) (node (node (node (lf 13355835527) (lf 16644276252) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 15906513101) (lf 2089209)) (node (node (lf 3556941829) (lf 139650057355316) (lf 3556941829) (lf 3556941829)) (lf 1396149973036711974) (lf 1531274456545656852) (lf 3391763)) (node (node (lf 14966546575) (lf 139652204838996) (lf 14966546575) (lf 14966546575)) (lf 69823350956091) (lf 123709890928797) (lf 3178821)) (node (lf 100617059360903) (lf 1630279) (lf 1892455) (lf 3178861))) (node (node (node (lf 110512261111943) (lf 14228414548) (lf 110512261111943) (lf 110512261111943)) (lf 35737416572945) (lf 14027448519) (lf 8523833403)) (node (node (lf 3691175955) (lf 13087801408) (lf 3691175955) (lf 3691175955)) (lf 864792845495992488) (lf 12617996332616565440534) (lf 3227941)) (node (node (lf 1297089473536032784) (lf 126459138850916) (lf 1297089473536032784) (lf 1297089473536032784)) (lf 17114341567) (lf 69825364418639) (lf 3244363)) (node (lf 97318121808009) (lf 127008023109831) (lf 1621353597059760200) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 105562780467216) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 972891882211819716) (lf 139104127590605)) (node (node (lf 96216999387271) (lf 105564391079976) (lf 96216999387271) (lf 96216999387271)) (lf 3691421747) (lf 114912858284177) (lf 1720444884832075838)) (node (node (lf 1270064574820999186) (lf 15301640259) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 68723839311917) (lf 6376087635) (lf 3211569)) (node (lf 99517413531813) (lf 565315) (lf 6510321745) (lf 3178845))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 12684992653) (lf 1794243) (lf 15973843120)) (node (node (lf 82814444134824463330082835) (lf 12080144436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103916265447573) (lf 5704933395) (lf 3482023)) (node (node (lf 103914386186381) (lf 13422649416) (lf 103914386186381) (lf 103914386186381)) (lf 106115557073053) (lf 51132995575837) (lf 3440955)) (node (lf 56628540153895) (lf 117111747322053) (lf 59930162274341) (lf 3424613))) (node (node (node (lf 1122313) (lf 11275624488) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 15906611405) (lf 2089191)) (node (node (lf 46732801122309) (lf 109963377180726) (lf 46732801122309) (lf 46732801122309)) (lf 11437260579116744491030) (lf 121510330671253) (lf 3375385)) (node (node (lf 122056126677134) (lf 14362173526) (lf 122056126677134) (lf 122056126677134)) (lf 69823216705591) (lf 139103053717709) (lf 3342661)) (node (lf 1384489) (lf 47833655336967) (lf 57731273252903) (lf 3211631))) (node (node (node (lf 110512261177481) (lf 15033720928) (lf 110512261177481) (lf 110512261177481)) (lf 97318524493969) (lf 14966972615) (lf 68727731888189)) (node (node (lf 5838921751) (lf 123158187999296) (lf 5838921751) (lf 5838921751)) (lf 1116998273120764072) (lf 136903762043093) (lf 3227943)) (node (node (lf 417827) (lf 138553766936676) (lf 417827) (lf 417827)) (lf 17114325167) (lf 140202833862875) (lf 3457359)) (node (lf 828759099802173604) (lf 8486466154191170060422) (lf 876643) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 57729259986953) (lf 68726792429645)) (node (node (lf 95117487743109) (lf 1925155) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766697) (lf 16040714383) (lf 14020088513050138345532)) (node (node (lf 14429642899) (lf 16644571200) (lf 14429642899) (lf 14429642899)) (lf 12819341499) (lf 136904298930389) (lf 3457321)) (node (node (lf 29140078370853) (lf 138553901154406) (lf 29140078370853) (lf 29140078370853)) (lf 4362575921) (lf 140202833862863) (lf 3391829))) (node (node (node (lf 4630814725) (lf 117657408552976) (lf 4630814725) (lf 4630814725)) (lf 7315267629) (lf 972891882211803272) (lf 69826438291503)) (node (node (lf 5436219409) (lf 117659019165736) (lf 5436219409) (lf 5436219409)) (lf 92484965266054652776169490) (lf 14027432137) (lf 3162371)) (node (node (lf 120407060603027) (lf 2031683) (lf 120407060603027) (lf 120407060603027)) (lf 95507501207548606221221916) (lf 1810525) (lf 3424565)) (node (lf 99517413499013) (lf 1630403) (lf 1013431976714764496) (lf 3318163))) (node (node (node (lf 2617434119) (lf 109961632350236) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 6241787981) (lf 1007715)) (node (node (lf 1220629) (lf 123157382692916) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 51132995624981) (lf 3383707)) (node (node (lf 846763051944411276) (lf 123159530176596) (lf 846763051944411276) (lf 846763051944411276)) (lf 139100905971869) (lf 139103322218715) (lf 3350935)) (node (lf 88858040197222780681601030) (lf 125908377247941) (lf 13134568226422339960868) (lf 3408231))) (node (node (node (lf 2751602697) (lf 12885426211) (lf 2751602697) (lf 2751602697)) (lf 16040583343) (lf 5436465223) (lf 1761463)) (node (node (lf 99516339626117) (lf 126456051843126) (lf 99516339626117) (lf 99516339626117)) (lf 106115288719529) (lf 990910679573102740) (lf 3162395)) (node (node (lf 532509) (lf 125359358771296) (lf 532509) (lf 532509)) (lf 12953575611) (lf 9298167940976811278492) (lf 3408201)) (node (lf 10920940888539839889416) (lf 98531217821735768159698950) (lf 13208337187768711561254) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 1417379) (lf 12101532526851584983048) (lf 13429788191944845393964)) (node (node (lf 95118293049477) (lf 2031779) (lf 95118293049477) (lf 95118293049477)) (lf 12953460909) (lf 44535523123217) (lf 16980345020)) (node (node (lf 963870385950048390) (lf 13423370312) (lf 963870385950048390) (lf 963870385950048390)) (lf 1548349) (lf 1117015867454570708) (lf 3195179)) (node (node (lf 55528088969221) (lf 16912449643) (lf 55528088969221) (lf 55528088969221)) (lf 869299194305118384) (lf 17114587355) (lf 3539285))) (node (node (node (lf 11074084997) (lf 15771762704) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 1695949) (lf 16040911023)) (node (node (lf 936845489248256140) (lf 11275165736) (lf 936845489248256140) (lf 936845489248256140)) (lf 33538661720085) (lf 15101206729) (lf 3252619)) (node (node (lf 981886983818403986) (lf 17046683715) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472891) (lf 51133398294557) (lf 3359031)) (node (lf 8412490009117514285188) (lf 55531042054213) (lf 123709823844560) (lf 3514795))) (node (node (node (lf 11208302727) (lf 125354795368476) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 7315628109) (lf 811059)) (node (node (lf 1946329093) (lf 15772057652) (lf 1946329093) (lf 1946329093)) (lf 34638307680279) (lf 1531274456545771540) (lf 3293453)) (node (node (lf 990895282651824268) (lf 15772319828) (lf 990895282651824268) (lf 990895282651824268)) (lf 9298010295745849426076) (lf 139103053766813) (lf 3506497)) (node (lf 127005338443943) (lf 8412634141899923931268) (lf 15369535652) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 13422362659) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 7449731143) (lf 8389615707)) (node (node (lf 810733704834072708) (lf 138550679928886) (lf 810733704834072708) (lf 810733704834072708)) (lf 136902151184565) (lf 1540282755446358038) (lf 3211553)) (node (node (lf 532497) (lf 16644833376) (lf 532497) (lf 532497)) (lf 140200686117047) (lf 69825498701911) (lf 3539273)) (node (lf 101716705222823) (lf 127008023060679) (lf 57731273498665) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 92368640737296) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 119311039013061) (lf 16980484301)) (node (node (lf 918828892453707908) (lf 17046986878) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879653521) (lf 12396644407632502292496) (lf 69827243532351)) (node (node (lf 172041) (lf 14362894422) (lf 172041) (lf 172041)) (lf 35738221977645) (lf 1794139) (lf 3326251)) (node (node (lf 88255274414894044227608610) (lf 17047683198) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 106115624272048) (lf 1843297) (lf 3473751))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 1695939) (lf 131407143362735)) (node (node (lf 1543675923) (lf 139649252048936) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 8265082710607389065360) (lf 3350935)) (node (node (lf 6241361941) (lf 123158724870216) (lf 6241361941) (lf 6241361941)) (lf 106115557138605) (lf 68725987057741) (lf 3506487)) (node (lf 30239724216359) (lf 55531042021381) (lf 59930162520101) (lf 3342691))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 91277957943850287122137102) (lf 14832738501) (lf 2040039)) (node (node (lf 5704425477) (lf 105565330604086) (lf 5704425477) (lf 5704425477)) (lf 1396149973036711958) (lf 121510599237829) (lf 3490067)) (node (node (lf 12819030159) (lf 123159664394326) (lf 12819030159) (lf 12819030159)) (lf 35738356211759) (lf 139103322218701) (lf 3227973)) (node (lf 8486285992611741450374) (lf 47834058006599) (lf 57731273482279) (lf 3244397))) (node (node (node (lf 92918464454789) (lf 14362001443) (lf 92918464454789) (lf 92918464454789)) (lf 11215841098488869093392) (lf 14966989007) (lf 8255135803)) (node (node (lf 5838659603) (lf 109964048269376) (lf 5838659603) (lf 5838659603)) (lf 1116998273120780468) (lf 999917878962077846) (lf 3309861)) (node (node (lf 1335331) (lf 15301697636) (lf 1335331) (lf 1335331)) (lf 12819325111) (lf 12913153249393756520526) (lf 3260747)) (node (lf 101716168319113) (lf 127007486173319) (lf 1621353597059530792) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 9664225296) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 7969930299079227113608) (lf 139104127590573)) (node (node (lf 11745239183) (lf 11274838056) (lf 11745239183) (lf 11745239183)) (lf 3959857203) (lf 15101206735) (lf 1720444884831944766)) (node (node (lf 1270064576834273307) (lf 15302418532) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 68723839311901) (lf 14967087323) (lf 3309873)) (node (lf 125905692598437) (lf 581699) (lf 1585320401457348688) (lf 3277149))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 1925339) (lf 130857723101360)) (node (node (lf 10134659219) (lf 13087703092) (lf 10134659219) (lf 10134659219)) (lf 101716973625493) (lf 6107619411) (lf 3490053)) (node (node (lf 121506572230797) (lf 16644636744) (lf 121506572230797) (lf 121506572230797)) (lf 139101174472877) (lf 68725718556701) (lf 3178813)) (node (lf 56627600613383) (lf 125907840344261) (lf 13134568226422340206660) (lf 3457381))) (node (node (node (lf 2751537159) (lf 12080021539) (lf 2751537159) (lf 2751537159)) (lf 12819226791) (lf 14832738445) (lf 2089175)) (node (node (lf 83418980840616371454885892) (lf 116560447045686) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 855785096552431766) (lf 120960776315076) (lf 3408153)) (node (node (lf 122058542629014) (lf 15772336214) (lf 122058542629014) (lf 122058542629014)) (lf 69823216672815) (lf 121510330736797) (lf 3211591)) (node (lf 26940786663461) (lf 56629748359175) (lf 61029808365607) (lf 3244399))) (node (node (node (lf 756683911430455428) (lf 15301640227) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702697) (lf 16040714439) (lf 68726792364093)) (node (node (lf 47832446984211) (lf 125357211287616) (lf 47832446984211) (lf 47832446984211)) (lf 1531963) (lf 123709622509769) (lf 3309863)) (node (node (lf 811043) (lf 139653278580836) (lf 811043) (lf 811043)) (lf 9371810785588751548590) (lf 15101321435) (lf 3178833)) (node (lf 792726454291169416) (lf 8486466157489704943750) (lf 1007723) (lf 3441021))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (lf 876603) (lf 57729259970569) (lf 68726792429613)) (node (node (lf 112709673787525) (lf 1335403) (lf 112709673787525) (lf 112709673787525)) (lf 97318390276241) (lf 8781650092566125265038) (lf 139104127525053)) (node (node (lf 12282159239) (lf 138551351017536) (lf 12282159239) (lf 12282159239)) (lf 12685107355) (lf 136903762026697) (lf 3506473)) (node (node (lf 55528357437477) (lf 139653412798566) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047702576) (lf 15101321423) (lf 3424597))) (node (node (node (lf 78582687194285503361908741) (lf 123154966773776) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4094009381) (lf 745549) (lf 13503516619794991923246)) (node (node (lf 792713258540826760) (lf 123156577386536) (lf 792713258540826760) (lf 792713258540826760)) (lf 1482805) (lf 15101206733) (lf 3187075)) (node (node (lf 120409073885339) (lf 2031811) (lf 120409073885339) (lf 120409073885339)) (lf 95509714830349899919622172) (lf 53332555817045) (lf 3473717)) (node (lf 125906229502117) (lf 1613893) (lf 123709958095064) (lf 3375457))) (node (node (node (lf 4764917767) (lf 116558702215196) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 7315529805) (lf 1007699)) (node (node (lf 3556941843) (lf 125356405981236) (lf 3556941843) (lf 3556941843)) (lf 846777897163456660) (lf 51132995510293) (lf 3178761)) (node (node (lf 990878240020267148) (lf 125358553464916) (lf 990878240020267148) (lf 990878240020267148)) (lf 139100905906333) (lf 123709890977949) (lf 3375425)) (node (lf 88859811084653856798556166) (lf 117111747289221) (lf 130307497435301) (lf 3424615))) (node (node (node (lf 4899086345) (lf 12886237248) (lf 4899086345) (lf 4899086345)) (lf 16040452239) (lf 6376005711) (lf 16711884985)) (node (node (lf 117108525670533) (lf 12214689846) (lf 117108525670533) (lf 117108525670533)) (lf 136902151184567) (lf 1761367) (lf 3195163)) (node (node (lf 794653) (lf 126458870415456) (lf 794653) (lf 794653)) (lf 140200686117051) (lf 1826911) (lf 3424585)) (node (lf 10920940892388331929608) (lf 118211393167559) (lf 13208364209366475784230) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 12101532530700077023240) (lf 16980484325)) (node (node (lf 112710479093893) (lf 16912449571) (lf 112710479093893) (lf 112710479093893)) (lf 11879686289) (lf 53331750395977) (lf 139104060407996)) (node (node (lf 188437) (lf 14227767363) (lf 188437) (lf 188437)) (lf 35738222026805) (lf 1117012018962530504) (lf 3244331)) (node (node (lf 55528894341157) (lf 17046683755) (lf 55528894341157) (lf 55528894341157)) (lf 869299194305118384) (lf 14967038159) (lf 3359063))) (node (node (node (lf 13221568645) (lf 16644177936) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 1679555) (lf 17114718415)) (node (node (lf 936845489248256136) (lf 15771959336) (lf 936845489248256136) (lf 936845489248256136)) (lf 1387141674136125476) (lf 123709085524113) (lf 3260675)) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (lf 103916399665309) (lf 53332555767885) (lf 3408183)) (node (lf 8412526037914533249156) (lf 46734143692805) (lf 6913040483) (lf 3539297))) (node (node (node (lf 13355786375) (lf 126454307012636) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 14027432133) (lf 679987)) (node (node (lf 3557007381) (lf 16644472884) (lf 3557007381) (lf 3557007381)) (lf 30239992635415) (lf 1531270608053633044) (lf 3326221)) (node (node (lf 10403111055) (lf 16644735060) (lf 10403111055) (lf 10403111055)) (lf 1564735) (lf 123709890928845) (lf 3522881)) (node (lf 100616656707719) (lf 8412670170696942895236) (lf 129757741613220) (lf 3211625))) (node (node (node (lf 92918464454791) (lf 13423108168) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605737) (lf 7449862223) (lf 8389615675)) (node (node (lf 954848892909928580) (lf 139650191573046) (lf 954848892909928580) (lf 954848892909928580)) (lf 136901614280873) (lf 1540278906820018198) (lf 3244321)) (node (node (lf 794641) (lf 138553498501216) (lf 794641) (lf 794641)) (lf 12953575599) (lf 69825498701903) (lf 3162443)) (node (lf 101716168335497) (lf 118210990497927) (lf 57731273269289) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 119310502109321) (lf 16980484269)) (node (node (lf 1215997189231337478) (lf 98967321215016) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 12953460881) (lf 123709085573321) (lf 69826438225983)) (node (node (lf 153933104447496) (lf 15033172035) (lf 153933104447496) (lf 153933104447496)) (lf 35738221977629) (lf 6376104027) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 139654889193596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115490054320) (lf 6510338141) (lf 3490135))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 1794255) (lf 9372022478413690945710)) (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 1387141674136010772) (lf 5839167571) (lf 3416479)) (node (node (lf 6241624093) (lf 125357748158536) (lf 6241624093) (lf 6241624093)) (lf 106115557138589) (lf 68725987057693) (lf 3522871)) (node (lf 56628003282983) (lf 97926090784102505085681668) (lf 55531981545509) (lf 3375461))) (node (node (node (lf 13355901063) (lf 139648446742556) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 15906480325) (lf 2040023)) (node (node (lf 5704687637) (lf 12214362166) (lf 5704687637) (lf 5704687637)) (lf 1396146124410372118) (lf 121510599237781) (lf 3277077)) (node (node (lf 14966513807) (lf 125358687682646) (lf 14966513807) (lf 14966513807)) (lf 69823350956087) (lf 123709890863261) (lf 3260741)) (node (lf 8486322021408760414342) (lf 56630151028807) (lf 61029942616135) (lf 3309933))) (node (node (node (lf 110510650499205) (lf 14362632278) (lf 110510650499205) (lf 110510650499205)) (lf 11215908654132681342992) (lf 16040730831) (lf 2072701)) (node (node (lf 3691175943) (lf 116561118134336) (lf 3691175943) (lf 3691175943)) (lf 1116994424628740264) (lf 123709622509781) (lf 3326245)) (node (node (lf 303139) (lf 15772450916) (lf 303139) (lf 303139)) (lf 17114325179) (lf 12913288357932669026382) (lf 3293515)) (node (lf 101716705222793) (lf 7896134315035445444742) (lf 893035) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 13087408144) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 936859236700815496) (lf 9298226494919463764140)) (node (node (lf 13892722831) (lf 13087604776) (lf 13892722831) (lf 13892722831)) (lf 3557187603) (lf 123709085573265) (lf 1720444884026638398)) (node (node (lf 10537361555) (lf 15435874371) (lf 10537361555) (lf 10537361555)) (lf 33538661785629) (lf 14832853147) (lf 3277107)) (node (lf 99517145063557) (lf 680003) (lf 123710025212121) (lf 3342685))) (node (node (node (lf 1543577607) (lf 105563585773596) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 1053962173398220994) (lf 130857723101360)) (node (node (lf 10403094675) (lf 109963242962996) (lf 10403094675) (lf 10403094675)) (lf 103366442524836) (lf 5839151123) (lf 3514795)) (node (node (lf 121508719730843) (lf 138551887888456) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472861) (lf 105180088500219139439820828) (lf 3277117)) (node (lf 30239724199943) (lf 125908377215173) (lf 13134568226422340206628) (lf 3506533))) (node (node (node (lf 4899020807) (lf 12080930868) (lf 4899020807) (lf 4899020807)) (lf 11745419407) (lf 15906480269) (lf 2089143)) (node (node (lf 99516339626131) (lf 117659958689846) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719541) (lf 120960776315028) (lf 3473689)) (node (node (lf 122058542629006) (lf 16644751446) (lf 122058542629006) (lf 122058542629006)) (lf 11732417495893935570990) (lf 139103053717661) (lf 3227975)) (node (lf 22542605918217) (lf 56630687948871) (lf 61029808136231) (lf 3285391))) (node (node (node (lf 900812293645844612) (lf 15302156388) (lf 900812293645844612) (lf 900812293645844612)) (lf 106114751783057) (lf 13893165199) (lf 1711436586065690716)) (node (node (lf 47832446984199) (lf 126456722931776) (lf 47832446984199) (lf 47832446984199)) (lf 4228358203) (lf 136904298930391) (lf 3326247)) (node (node (lf 1351843) (lf 15435915366) (lf 1351843) (lf 1351843)) (lf 1581121) (lf 123710025162959) (lf 3211601)) (node (lf 828755251310133384) (lf 1646665) (lf 1941739) (lf 3506557))))) (node (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (lf 10994736881380318609442) (lf 12101532530700077023300) (lf 68726792233005)) (node (node (lf 95118293082253) (lf 1925283) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 1712209) (lf 16980476124)) (node (node (lf 14429642887) (lf 139650862661696) (lf 14429642887) (lf 14429642887)) (lf 12819325083) (lf 136904298930377) (lf 3522857)) (node (node (lf 29139809902597) (lf 2031723) (lf 29139809902597) (lf 29139809902597)) (lf 106115691389105) (lf 17114603743) (lf 3473749))) (node (node (node (lf 9463472261) (lf 125353990062096) (lf 9463472261) (lf 9463472261)) (lf 7315234853) (lf 745551) (lf 17114718439)) (node (node (lf 936828446616682632) (lf 125355600674856) (lf 936828446616682632) (lf 936828446616682632)) (lf 33538661834773) (lf 123709085556881) (lf 3195139)) (node (node (lf 12550627475) (lf 16912449603) (lf 12550627475) (lf 12550627475)) (lf 106115557187765) (lf 68725987057755) (lf 3506485)) (node (lf 125906229436549) (lf 46734412161093) (lf 123709958095056) (lf 3408225))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 6241755205) (lf 1007667)) (node (node (lf 5704425491) (lf 126455917625396) (lf 5704425491) (lf 5704425491)) (lf 1499191) (lf 1531274456545771588) (lf 3227913)) (node (node (lf 990895282651873428) (lf 126458065109076) (lf 990895282651873428) (lf 990895282651873428)) (lf 9298023808194401697964) (lf 139103053766869) (lf 3408193)) (node (lf 100617059377319) (lf 125908377182341) (lf 15839568068) (lf 3457383))) (node (node (node (lf 40134926016521) (lf 1335363) (lf 40134926016521) (lf 40134926016521)) (lf 8781505959783715618958) (lf 7449747535) (lf 16711876792)) (node (node (lf 117110136348821) (lf 15772074038) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297257) (lf 52232641372183) (lf 3277083)) (node (node (lf 6509797393) (lf 15033262176) (lf 6509797393) (lf 6509797393)) (lf 106115691372719) (lf 53332690034775) (lf 3457353)) (node (lf 10920940892388331913224) (lf 127007486189767) (lf 130857387475110) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 85771570872336) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 12101532530700077006856) (lf 15906676941)) (node (node (lf 112711552966797) (lf 16912769148) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 44535388905489) (lf 139104060407996)) (node (node (lf 1543675913) (lf 14228676692) (lf 1543675913) (lf 1543675913)) (lf 68723839311931) (lf 1117015867454570696) (lf 3260715)) (node (node (lf 55528894275589) (lf 17047576702) (lf 55528894275589) (lf 55528894275589)) (lf 106115624304824) (lf 17114587343) (lf 3408215))) (node (node (node (lf 10000375941) (lf 138548129792016) (lf 10000375941) (lf 10000375941)) (lf 11879686285) (lf 1794253) (lf 17114718383)) (node (node (lf 936845489248239752) (lf 16644374568) (lf 936845489248239752) (lf 936845489248239752)) (lf 1387141674136125460) (lf 14027399313) (lf 3293443)) (node (node (lf 6241361947) (lf 116561655005256) (lf 6241361947) (lf 6241361947)) (lf 139100906021045) (lf 68725987057749) (lf 3424567)) (node (lf 8412526040113556504708) (lf 55530236715013) (lf 106993846205060452603936802) (lf 3228003))) (node (node (node (lf 10134610055) (lf 10469859356) (lf 10134610055) (lf 10134610055)) (lf 4228243471) (lf 14832771277) (lf 1666398938913718322)) (node (node (lf 5704491029) (lf 138550545711156) (lf 5704491029) (lf 5704491029)) (lf 34638307581975) (lf 12544200348022960848916) (lf 3211535)) (node (node (lf 12819062927) (lf 138552693194836) (lf 12819062927) (lf 12819062927)) (lf 35738356244535) (lf 139103322218709) (lf 3547567)) (node (lf 127004935774343) (lf 8412670172895966150788) (lf 129757741613220) (lf 3228009))) (node (node (node (lf 110510650499207) (lf 14227767331) (lf 110510650499207) (lf 110510650499207)) (lf 26941055115281) (lf 100949364644900102929432590) (lf 8523833435)) (node (node (lf 1237015) (lf 12885450816) (lf 1237015) (lf 1237015)) (lf 136902151184553) (lf 1540282755446259734) (lf 3178789)) (node (node (lf 794689) (lf 139653010145376) (lf 794689) (lf 794689)) (lf 140200686117039) (lf 69825364451415) (lf 3195211)) (node (lf 101716705222821) (lf 127007083520135) (lf 57731139051561) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 100065222246416) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532067) (lf 119311039013001) (lf 15906480301)) (node (node (lf 9731956871) (lf 100066832859176) (lf 9731956871) (lf 9731956871)) (lf 7084346957107568115856) (lf 14027448521) (lf 1720444884832075870)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 68723839311925) (lf 6241869851) (lf 3178801)) (node (lf 88255274414894044026257412) (lf 1597507) (lf 6510338129) (lf 3539287))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 1925327) (lf 15973843152)) (node (node (lf 3422740499) (lf 105565196386356) (lf 3422740499) (lf 3422740499)) (lf 103916265447589) (lf 6107603027) (lf 3449251)) (node (node (lf 121506572230805) (lf 126457259802696) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472885) (lf 68725718556749) (lf 3391803)) (node (lf 30239321546759) (lf 97926681079912863791333380) (lf 57731139018789) (lf 3391845))) (node (node (node (lf 13356032135) (lf 11274616867) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 13758931085) (lf 2039991)) (node (node (lf 46732801187861) (lf 13087719478) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036613654) (lf 119311307415701) (lf 3277079)) (node (node (lf 104463940632718) (lf 126458199326806) (lf 104463940632718) (lf 104463940632718)) (lf 69823350956079) (lf 139103322218653) (lf 3293509)) (node (lf 8486322024707295297670) (lf 56630687899719) (lf 61029942616103) (lf 3342701))) (node (node (node (lf 110512261111941) (lf 15033172003) (lf 110512261111941) (lf 110512261111941)) (lf 106114751783081) (lf 14027448463) (lf 68727732019293)) (node (node (lf 5838659591) (lf 117660629778496) (lf 5838659591) (lf 5838659591)) (lf 1116998273120780456) (lf 119311441764553) (lf 3211559)) (node (node (lf 319523) (lf 16644866148) (lf 319523) (lf 319523)) (lf 12819292335) (lf 123710025195735) (lf 3342667)) (node (lf 6789194545579406164104) (lf 8486430125394151096454) (lf 909419) (lf 3391869)))) (node (node (node (node (lf 2483200005) (lf 109960827043856) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 972888033719779464) (lf 1957999)) (node (node (lf 11745222791) (lf 109962437656616) (lf 11745222791) (lf 11745222791)) (lf 3959873587) (lf 14027448465) (lf 14093884496544365527102)) (node (node (lf 12550643867) (lf 15436636262) (lf 12550643867) (lf 12550643867)) (lf 68723570810925) (lf 14967070875) (lf 3375413)) (node (lf 125906229469349) (lf 811075) (lf 123709890961617) (lf 3211615))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (lf 8707709976289488437388) (lf 1679437) (lf 15973613744)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 103366442524820) (lf 6107586579) (lf 3522821)) (node (node (lf 121506572181645) (lf 139651399532616) (lf 121506572181645) (lf 121506572181645)) (lf 103915996946589) (lf 105181121531399715726917660) (lf 3211583)) (node (lf 56628540203047) (lf 117111478853765) (lf 13134550210374361710628) (lf 3539301))) (node (node (node (lf 2751537157) (lf 12214255651) (lf 2751537157) (lf 2751537157)) (lf 16040452263) (lf 8707854109071898083468) (lf 1892567)) (node (node (lf 117108525670547) (lf 123157516910646) (lf 117108525670547) (lf 117108525670547)) (lf 101717107974313) (lf 118761551593620) (lf 3490073)) (node (node (lf 122058542596238) (lf 138552827412566) (lf 122058542596238) (lf 122058542596238)) (lf 11732696719620923932718) (lf 139103053652125) (lf 3342663)) (node (lf 57727112241189) (lf 56630687883271) (lf 13208364209916567371846) (lf 3309935))) (node (node (node (lf 9887797121271134814221) (lf 15435874339) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12953460911) (lf 16040845519) (lf 1711436586065690684)) (node (node (lf 10256777044238822162438) (lf 12885778496) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 4094124083) (lf 136903762043081) (lf 3375401)) (node (node (lf 1368227) (lf 15772467302) (lf 1368227) (lf 1368227)) (lf 4362592317) (lf 140202833862871) (lf 3342673)) (node (lf 828759099802173576) (lf 57729259987013) (lf 1958123) (lf 3539325))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb124cbc3d709d1 0x68e07181a3067e 0x2666071819d0589 0x13aa4cdc6690d35) (w 0x1914263499d896a 0xdbc10c499f8cfa 0x191434d436586ca 0x26863fc87b686df)) (q (w 0x268e14c80d5055d 0x1d844d2c8030f19 0x178c32582d4934f 0x1ae435e87c70e66) (w 0x6e427787930f2a 0x1caa35cc3d70bda 0x1fe43fb49a99006 0xb424d6c7a71357))) (q (q (w 0x654103835b0366 0x1a9435586ef0e1a 0x26be00186a30d52 0x137430680370795) (w 0x1b624d8c68709b6 0x191c16949b3934a 0x1af440387330d36 0x26d63c887950d6e)) (q (w 0x26de2c2857b0879 0xb4a4dcc64d09d5 0x12d426549bb8532 0x26fe4018800937b) (w 0x270608e80dd0285 0x270e2be83e509e5 0xaba4e2c3bf09bd 0x1a1c46749c7819a)))) (q (q (q (w 0x233c30688c49393 0xd8c1b682189397 0x273e2d685de939b 0x233445e8505117d) (w 0x23cc28288f493a3 0x200c3c049d39206 0x1d1a4ebc78d13ab 0x18bc13349d98ff2)) (q (w 0x27763f9876e93b7 0x1a2a4efc4ab0b41 0x275c26649e1866e 0x1b0c3f2864e93c7) (w 0x27963f787228fcb 0x1e4a4f3c2ed0ccd 0x27ae3e389e98fc6 0x16fa4f6c9a90e3d))) (q (q (w 0x1fe43c149ef8c92 0x171a4f9c7a713e3 0x1eac3d449f58c1a 0x27664ec87208f53) (w 0x1a5a4fbc7ef0f09 0x1ff434049f98c8a 0x27f61dc84da93f7 0x13ca264c4b50991)) (q (w 0xd5434d49ff87da 0x280e25584209403 0x862372c7f30dc9 0x92c1684a058506) (w 0xee4271424b849e 0x281e1488394849f 0x16aa395c72b05a1 0xa641584a098956))))) (q (q (q (q (w 0x283632a89609417 0x18343474a0f8ca2 0x1c443d187749423 0xafa509c2070852) (w 0xa441c64a1581c2 0x28660cc82c4942f 0x148c50dc30b0d15 0x81c3598712943b)) (q (w 0x287e32585be8e27 0x1372510c3430d15 0x8ac10c4a238aba 0x289e3fc8720944b) (w 0x24964458925002d 0x28a62af86130d1d 0x28ae3c487ab0e4d 0x28be2668a2d8562))) (q (q (w 0x28c63dd87e30f0d 0xafa519c5bf099a 0x71c16d4a358686 0x28e63d58788946f) (w 0x7f251dc2910401 0x1a3a51ec17d02fe 0x8c410c4a3f8c02 0x290e1b683631483)) (q (w 0x1ed4522c8030f81 0x19be337869a948f 0x178a524c60d0c6d 0x154c2d04a47948e) (w 0x293632684cc9497 0x2882388c711040d 0x11ec31a4a4f8aae 0x294e22a863694a3)))) (q (q (q (w 0x11e428d84530879 0x148252ac5a90b56 0x66410041238246 0xa441c94a578506) (w 0x296e1b784ea94b3 0x1fea52ec29103fd 0x1a0415789e593ca 0x297e06685350642)) (q (w 0x1a02530c7ef0ff5 0x156c1274a6393ca 0x299e1aa82d094cb 0x172a534c51f0b21) (w 0x128c2114a6b877a 0x29be32682ae94db 0x189421489dd0fb1 0x29c63f787908fb3))) (q (q (w 0x29d62748a73900e 0x1cba3b2c7ef0ec9 0xb44397c8070fde 0x1fb43544a778d36) (w 0x29ee001870d14f3 0x29f619783410431 0x10a40018a790ee1 0x26b64d6868094f3)) (q (w 0x1dc253fc2990559 0x15ac2744a818fda 0x1e0c3fc87629507 0x4842a58520950b) (w 0x2a2614c82d0950f 0x2a2e19883450431 0xdea546c1890b7d 0xdee0af8159060e)))))) (q (q (q (q (q (w 0x16ea358c6b30d61 0x1e0c3db84c70c92 0x26943fa46b38d6a 0x2a3e3d587948f6f) (w 0x37415f4a918e66 0x2a560c481e09527 0x18da54bc6490999 0x121c31f4a998c02)) (q (w 0x2a7633486809537 0x2a6254fc361071d 0x5bc45b4a99890e 0x23ec1d588f29543) (w 0x2a960b788d29547 0xe42553c60f0b8d 0x12d42744aa98616 0x18fc11886369557))) (q (q (w 0x23da556c6370c3a 0x2a4416a4aaf82de 0x3e414c84ef1563 0x1da63d587689567) (w 0x23d255ac16f120d 0x1b043704ab782de 0xe4c19c89cc8dc3 0xeac2634ab9872a)) (q (w 0x2af606788389577 0x134455fc9f70ff5 0x172c30083a50cfa 0x19142654ac18b92) (w 0x1fec3c48ac38d02 0x1c8c39386b70d7a 0x1aac35480028d7b 0x1aae361872a8d53)))) (q (q (q (w 0x193435b87850995 0x1af434082af0ff6 0x1b0e17286668d6f 0x12d426589d71505) (w 0x12ce25986368e47 0x18da395c64d0995 0x114430e4785890e 0x102a3c4c6390c7e)) (q (w 0x47c0ad4ac58bde 0x2b160348ac4958f 0x2b2645e83ab1189 0x2b2e06a83170d6d) (w 0x2362566c7130fc1 0x19f2567c8e10756 0x121c31d4ad18892 0x1c1e360870695a7))) (q (q (w 0x86239ac6c10e69 0xd3434c4ad58396 0x2b6608f814895af 0x1ca2505c0d51415) (w 0x29ec10346c18d82 0x29ee300867c8e53 0xaba56dc2e10581 0x2b7632386bd8d7a)) (q (w 0x2b2e565831701aa 0xb42386c70d040d 0x2afc2654adf8c96 0x16ea571c67d15c3) (w 0x1a42054ae58c86 0x1dc63b8842895cf 0x862574c3270431 0x1a02575c33f065a))))) (q (q (q (q (w 0x1e0c3fb84c70c8a 0x5bc4824aed8d6a 0x2bc6090852095df 0x18342e44af38b16) (w 0x1c843fc86da95eb 0x2be6067884295ef 0xafa57dc9a10e01 0x3541584afd8466)) (q (w 0x1d9e3f1876695ff 0x133255ec0d51579 0x1e0c2684b01950a 0x1944094b038d6a) (w 0x96c0af4b0580d2 0x59441e4b0784ba 0x1a6a585c16f1613 0x27c436d4b0d8c8e))) (q (q (w 0x1a943518002961f 0x1ad43c184ca8d47 0x1e0e25780ac8d4b 0x1c0a588c9a50e3d) (w 0x26cc27647038fc6 0x2c5655884ec9627 0x2bfa58bc0f90532 0xe942634b198d82)) (q (w 0x2c7625a8a829637 0x2c7e47b82e511b9 0xb52590caf70561 0x148c26e4b238532) (w 0x193416a4b258186 0xf1c2e54b2789da 0x6242f781e29653 0x2cb608e81469657)))) (q (q (q (w 0x1a02597c0870155 0x1fdc598c2af0c8e 0x1b8a35ac6b50e42 0x22c0a546e38fe2) (w 0x1c8614680aa8117 0x3023fbc0691655 0x2cc2599c0df023a 0x1c8a598c7fd0e4e)) (q (w 0x1bfa59ac0d70a62 0x4840a34b379006 0xc8406b86bc9673 0x2cee05e81588d7b) (w 0x132a59ec73505b1 0x2b3259fc5bd1462 0x944327862502f6 0x8a418882a708ce))) (q (q (w 0x166c34b899b0bea 0x201c3f4867d0d02 0x1fbc3d587f50f4a 0x1e343c887951006) (w 0x19a425a8b1d0e46 0x1e7a153c56b0a5e 0xd1a3c8c42913ba 0x2a442764347860a)) (q (w 0x2ba2548c2d913bb 0x27b41574acd8666 0xb401980a695d3 0x172c22a85c89683) (w 0x2d1638381e09687 0x1ed235ec53b0d79 0x14ec35b48039006 0x192c2de4b478642))))))) (q (q (q (q (q (q (w 0x2afc3404b498562 0x114431c4b4b937a 0x1a40f24b4d8c7e 0x177c321869e969f) (w 0x13b432485de96a3 0xe3c13e8acc96a7 0x33c41d4b558726 0x33c29d89bc96af)) (q (w 0x2d6e118868896b3 0x2b25aec27f0725 0x14ec2654b5f8136 0x2d8e3f7880696c3) (w 0x1ee2542ca85081d 0x298633f87b994c2 0x132a5b2cb370f19 0x8625b3c99d13ae))) (q (q (w 0x8625b4c3290672 0xa2c1ca4b6b8516 0x2dbe55184cc96db 0x2b8629d8ae10d01) (w 0x2dc610681ab0579 0x2dce31086231425 0x108a5bac6490bc5 0x141c3334b778956)) (q (w 0x2dee4d3840a96f3 0xf5c4de89d709d9 0x1f242f14b7d896a 0x1e563ca864b0f56) (w 0xe4c1ca836716d1 0x8645b48a9e96ff 0x2a7e5bf828b04fe 0x2a425bfc27f1599)))) (q (q (q (w 0x2db23cac4ed0f2a 0x12842d54b6d8666 0x2afc3414b818aa6 0x180c5c2c4cf1707) (w 0x28c42dd4b878762 0x2e2e30086889713 0x20025b1cb630f89 0x232c4db480193aa)) (q (w 0xa2c4e648cb9176 0x1f1a4dbc38f072a 0x2b2426649d58fc6 0x16a25c6c3fd096a) (w 0x16042d44b8f8936 0x126c2be85a89723 0x2e562aa85aa9727 0x2e5e2bb85450b49))) (q (q (w 0x1a0a3e0cb370f81 0x1eea59bc5c30f72 0x9541c947bb8fc6 0x2e661998acd139a) (w 0xe3c1ca82891399 0x2e7604d82669737 0x2b345cc89cd04fa 0x2daa5cccb9b0666)) (q (w 0xe3c1ca836106ce 0x2dd65ba84ec96d7 0xc225cfc3d10bc5 0xac1624ba1823e) (w 0x47c0a34ba38052 0x2e9e3068688974b 0x2ea64a384b512ad 0x16fc3c6c8030f19))))) (q (q (q (q (w 0x16b41eb83ab09da 0x289612b8a249007 0x16aa5d5c36516b9 0x12ac31f4bad88a2) (w 0x1ac63588002975f 0xc2c5d8c34d071d 0xe4c1b38acc9767 0xf5c3ca4bb5872a)) (q (w 0x2ee604d815e976f 0xb025ddc0970159 0x16b42f04bbd834e 0x2bf657e82c0977f) (w 0x102a5e0c60d0b99 0x1d3c3a64bc39602 0x2f1612a82da8e9b 0x52a5e3c4b1015d))) (q (q (w 0x16b42f14bc98062 0x2742424bcb87ae 0x1f1c4f4899c979b 0x27a64e683928f8f) (w 0x13723e2c7ef0f89 0xd9c5ae47ef8a9e 0x2d7619d832b0432 0x2f3e30783bb0b8d)) (q (w 0x8625e8c5650b49 0x2d825e9c33b0656 0x84c1a54bd581ae 0x2f141c9434b8412) (w 0x12d45b34bc586ce 0x2f5e334869896cf 0xedc2148a810ea5 0x2ed45bf8b6a9503)))) (q (q (q (w 0x2ed619b82be96ff 0x2f6649e83ab12f1 0x5f401882350355 0x7560bf81d497b7) (w 0xfea31ac5ff0c69 0xe8c1fb43fb8746 0xfd61d183f487ef 0xf221e7c3a1079d)) (q (w 0xe841e543c98742 0xf361d083cc8797 0x75a4e1c4fb1385 0x5fc0e941d782fe) (w 0xfe61d183f883a7 0x6aa30ec5fd0c39 0x5f40d441ab82fa 0x6b60be81ac8353))) (q (q (w 0x29420d7c17d035d 0x5f45124a518bfe 0x182e2fa860a944b 0x70a304c5f50c11) (w 0x5dc0e241c382ee 0xa8e0bc82a2838b 0xf8a1dbc399076d 0xe6c1f043e38736)) (q (w 0x6460ba819087c3 0x18921dac3990769 0x17e42d746258bee 0x6560ba81948b5f) (w 0x64a0cbc175032d 0xba452b419382ea 0x2f2e2f48bca94af 0x29525adc34116b5)))))) (q (q (q (q (q (w 0x35c5a34a558742 0x2dc610b8b70968f 0x26c25c3c537170d 0x17dc5b949b18872) (w 0x26be0ba89ae96e7 0xa357c6af0005 0x1ab400146a78d4e 0x1ab635d80248007)) (q (w 0x2e2012c6bf0049 0x1b4c05c46bb8da2 0x1afe38482068173 0x81a368c70b040d) (w 0x1c5412942078e1e 0xa8e38e82a284a7 0xc02369c7370601 0x1db421443018e72))) (q (q (w 0x1c2e3b784288e13 0x10a2387c7730851 0x1ddc21447158eea 0x11be3bc846e8853) (w 0x16ba38ec7af0b5d 0x1ec42d747378f66 0x1ce63f3864e8b5f 0x193a3b6c7eb0c9d)) (q (w 0x1fe435d464f8fd2 0x1b4e3fc86d28d77 0x94a39cc7f90e71 0x1f8c23742538fc6) (w 0x1b7e3d586de88df 0x2e2356c7ab0d59 0x1d3c01240b98f56 0x1afe3f886be804b)))) (q (q (q (w 0x1a9a384c7f10e11 0x1fcc36846a78fe6 0x1c2e3f9870a8da3 0x1bc2363c7ed0d8d) (w 0x1fb437c46f18fda 0x1d3e3f687528df3 0x1f3a3a9c7ed0eb9 0x1fb438e475d8fda)) (q (w 0x1d563ee87548e3b 0x81a001c7dd0005 0x1f7438742078fba 0x1b2e3d186ca8e1f) (w 0x1e823abc7a30ead 0x1e8c357476f8f46 0x1c563d187148d5f 0x1ba237ac7430de9))) (q (q (w 0x1d0c37e46e98e86 0x1b263a186c88dfb 0x5a366c7430d99 0xe8400b44338866) (w 0xe5e1cb80168743 0x5a1d1c3a3002d 0x10e400b442d885a 0x1d0e44e80168873)) (q (w 0x5a3b9c91b002d 0x243c00b47759216 0x1de647880168eef 0x5a3d0c929002d) (w 0x244c00b47a3925a 0x1ebe46b80168f57 0x5a3d8c91f002d 0x22ec00b47b3922e))))) (q (q (q (q (w 0x1f7640e80168f9f 0x10f200bc841002d 0x21a421e4015802a 0x2e005843c8fc7) (w 0x1f8a008c0110879 0x219c1cb443d910e 0x1cde0bd8736872f 0x1c722d7c17b0b5d)) (q (w 0x21643a1471d82f6 0x1dce43e87728e87 0x1dda3bac86d0ee9 0x21943bc477790e2) (w 0x1e8644787a08ef3 0x1eaa3d1c8930f45 0x21843d747ab90ea 0x1ec644087b08f5f))) (q (q (w 0x1f3a3d9c8790f65 0x20443ee47cf90ba 0x5e41a80168fbb 0x200a3f1c42f1361) (w 0x6245a447e78bd2 0x62450f82ac8fd3 0xa7414d87288fd7 0xad415781870fdb)) (q (w 0x12ac1de84228fe3 0x2bf401581aa8fe7 0x26843f547f98582 0x5449247eb944e) (w 0x200e4c4800b0022 0x2034408c73505a5 0x15e42c18010903b 0x21a60cf82c09083)))) (q (q (q (w 0x17d411184491425 0x231a43ec5bd0b7e 0x1aa2443c8bd07ae 0x13ac27784bd07b2) (w 0x22ee0ce82c0913b 0x235e18b831b1071 0x2672478c49b0b41 0xd9c1c9490b936a)) (q (w 0x243e1d284e086cf 0x2dc4489c0350579 0x2d6c12b8219122f 0x246e5da8395071e) (w 0x19f248fc7510769 0x26844d585bd0c86 0x12e425b8a789253 0x26c606784d0925b))) (q (q (w 0x192416281810b7d 0x268426884c70186 0x29341574a1f93e2 0x1ada526ca2713e2) (w 0x6ec39446b795ba 0xcdc48d4add836a 0x245e48b82be9237 0xa26144827d0431)) (q (w 0xe2a5a4c0f10d51 0x15a43374b71869a 0x2d605a81188cdf 0xa225dac1b9177d) (w 0x1ca25eec3911742 0x16245434bdf853e 0x47408180c0950f 0xa2441640c181ba)))))))) (q (q (q (q (q (q (q (w 0x1b5a5f0c88b1312 0x132a07fc0ff0006 0xa8416946d78b2a 0x23a25f2c0f117c7) (w 0x148c51f4be78cc6 0xda41b888ec97d3 0x2fb616e82bc97d7 0x1b525f7c64d05a5)) (q (w 0x6e42f146d58006 0x384074839697e3 0x2fd607384dc97e7 0x200a5fbc55913f9) (w 0x1de25fcc58d0b12 0x2fee0058011002a 0x2ff603483ab081d 0x1e8a5ffc1b705a9))) (q (q (w 0x30064c7800b0022 0x300e0408075015d 0xe425ddc06f1775 0x12640574c0586e2) (w 0x301e04080750016 0x2d22604c0870149 0x41c4ff4b4981ea 0x17ec33f898a93ff)) (q (w 0x1cec1914c0b8bea 0xd7c10387408647 0x30c26e435f85fa 0x115c01983ca8e77) (w 0x1d06073814b09c2 0x1a02606c5fb0cf9 0x2eec4924c0f8cda 0x15244014c119806)))) (q (q (q (w 0x40c08389249827 0x9141238698982b 0xe741cc84c6982f 0x1c243e8860a9833) (w 0x1afc38b4c1b8bea 0x1c243bd427584ea 0x1dee111860a8e2f 0x2e7260ec2dd057d)) (q (w 0xe645624b9d86ee 0x90c16b4c1f8736 0x17d46064c21848a 0x5dc0ba81e2981b) (w 0x180c1d886b29847 0x309e1878c0e984b 0x36a614c5b30fc9 0x1142f140db8daa))) (q (q (w 0x91c1218bbe8dab 0x30ae23685de8487 0x30b619b833510a5 0x1b52617c3371839) (w 0x16b42dd46d58086 0x30ce19b82bc9863 0x18544e64c3585ba 0x17ec2fb8696986f)) (q (w 0x30ee32585ba9873 0x1a1a61ec44b0b75 0x1a42064c3f8c02 0x30a633b8c289883) (w 0xe82572cae50cfd 0x18540d54c438072 0x311e00f81e2988b 0x2c00a80110ee5))))) (q (q (q (q (w 0x62c02f81e69893 0x31360ee82d49897 0x310a627c0e90f41 0x24045fd4c4382fa) (w 0x31460c085c297f7 0x110622084450d65 0x1892359c295102d 0x15b434d47db8fb6)) (q (w 0x17d42fc85ba98a7 0x315e338869898ab 0x31661a086150d11 0x127c0ac813b0155) (w 0x41c04b80110b1a 0x27424f80aa98b7 0x18a41f8848498bb 0x317e2c6809d093e))) (q (q (w 0x1822630c0150745 0x1892631c7150faa 0x185411f4c658fc2 0x18043204c67810e) (w 0x30dc3204c698cfa 0x9b43884c378722 0x443d54c6b84d6 0x31b64ad80150016)) (q (w 0x31be16e83690719 0x50a638c30b1539 0x187c54c4c7381c6 0x31d6406869a9533) (w 0x200a63bc4b7098d 0x13ca2afc55f0a96 0x1a8263ccc1517f2 0x156c3a04c7b86e2)))) (q (q (q (w 0xcd43a04c7d866a 0x14bc29a894d10a2 0xebc2054c7f8a46 0x2bee57d81e29903) (w 0x320e2d681b90b7e 0x307619a80e71839 0xe42642c1b903c5 0x12bc61b4c87852a)) (q (w 0x11ac2f14c37852a 0x6e42d685eb176a 0x18fc30f86969913 0x323630f869e9917) (w 0x323e24b84a31005 0xcd43a08c7d1825 0x10cc04080aa9827 0x152462d809d093e))) (q (q (w 0x222c3a08c1318fa 0xa5406083351312 0x2e7e5228b9e9827 0x134460a878109e6) (w 0x31fc16180c301c6 0xeac2c98511066a 0x25dc2d6893b129a 0xe4463389cc98b7)) (q (w 0x320c0c08c5b1322 0x222c32f89810372 0x17bc14a83351312 0x24ec609894d0756) (w 0x31cc03e4c1392ee 0x2ac057809702a2 0x304c5fc80890952 0xcd40ec893b00d2)))))) (q (q (q (q (q (w 0x12bc6084c13852a 0x30414a8c1318b7 0x21444818be7105a 0x25740b2816f02da) (w 0x137c22983ca9827 0x1c0708c7389ba 0xc643028b36800f 0x2c1e54b37830a)) (q (w 0x31fe39a87ca98fb 0x15a438a4c8385a2 0x1aac37f4c918ada 0x263c00a8c008d57) (w 0x324e3f287809803 0x2b3264ac3431451 0x2e6c5cc8b5504c6 0xa2c13f821896ab))) (q (q (w 0x325e0be82bc9733 0xf8a64ccc5906c9 0x3a400b43e38eb6 0xa541ca475b81ce) (w 0x327632a8c129937 0xfb61f283ed18c1 0xb4a630c2810155 0xe8a64fc7451352)) (q (w 0x3843ad4ca181c2 0x1bc25784208eb7 0x108401684189947 0x329e1e78418994b) (w 0x137a654c9a905ad 0x244c15f4cab81c2 0x1144227868c9227 0x1a3630f8bbe88a3)))) (q (q (q (w 0x1a5a5c5c30b1715 0x18b45564cad8cd2 0x32c6044814a995f 0x32ce30985590d0d) (w 0x2aa65acc9d155d 0xafa65bc2810136 0x29265cc0e715d6 0xf442104cbb812e)) (q (w 0x32fe0b68822997b 0x327443a895b16aa 0x256e6098cb505d6 0x1a244898c450579) (w 0x31160678b609827 0xea61d486030b75 0xf2a64ecc191219 0x1d5c3ea4cb588aa))) (q (q (w 0x131a660c609076e 0x267a661c7bd1472 0x26ac4f886030762 0xd4c0df82d0933f) (w 0x2d240e082d4998b 0x331e388870d0d5e 0x119e23384630bbd 0x332605680270155)) (q (w 0x332e1d980d309a1 0x1822666c3170cfd 0x6aa667c6bf0fa2 0x14143334cd1877a) (w 0x2b4013809299a7 0x335604d80278156 0x161466bc4950b51 0x336e39c880499b3))))) (q (q (q (q (w 0xbc22d813f0125 0xbe05380ad045e 0x138a049c47907f5 0x1834343422f8a9e) (w 0x2d765ae8b6a99bb 0x2e125b5c0390355 0x1a625c2c6430c92 0x173a66fca8f1016)) (q (w 0x183c3204ce18c02 0x339632284ea99c7 0x55a673c6150d1d 0x290c3444ce98136) (w 0x290e55c833d071e 0x33ae5b68365071d 0xeda668c3bf19a1 0x2ba3a8c6a30ea2))) (q (q (w 0x6942e44ced810e 0x18045694cef8c22 0x26c61d589b095a7 0xb6a678c3d709dd) (w 0xa2455c4cf38362 0x15743454cf58652 0x1ac267cc33d19ef 0x10a444e80f301ee)) (q (w 0x27ac2ef4cfb8ee2 0x27ac2f14cfd89de 0x33d667a8b9a99ff 0x136a680c3ab1465) (w 0x34162808d03877a 0x2d4a683c4f509b9 0x19025a9c9a5148a 0x2d8c34c4d098956)))) (q (q (q (w 0x342e5c484cc96c7 0x2ef2686c5651339 0xeac2684d0f81c6 0x2f940df8bde9a23) (w 0x16a25efc2d705a6 0x345627d8d138956 0x146628a85190995 0x206a68bc0f909d9)) (q (w 0xba45034d1980ca 0xe3c1838a249a37 0xa641574d1d872a 0x34860b1883e9a3f) (w 0x2452691c6690e71 0x1372692c1650b4a 0x20fa693c4db006e 0x2452692c1211a4a))) (q (q (w 0x59441f4d2982de 0x13f448a8d2b8242 0x147428f8d249a5b 0xa3c40d4d259a5a) (w 0x34b602c806503fe 0x3062697c16f11dd 0x268c45c4d318a5e 0x2fcc26e4d338616)) (q (w 0x121c2044bf38a06 0x34de0348d358b4e 0xe641cd82ed1136 0xe641cd8d369a73) (w 0xe641cd8d349a6f 0x34d408984cc9a6b 0x1d9c3c789f10732 0xe6c1ce8d170f26))))))) (q (q (q (q (q (q (w 0x147428f8bf3121a 0x140c26e4bf3922a 0x34d606180d5121a 0x169428184cd1219) (w 0x24545f988b91a6a 0x345c3c789f11a56 0xe641ce839b1212 0x2fce488851d0a3e)) (q (w 0x147c28e850713bd 0x34ae2828d2693bf 0x34d6067853109a1 0x34ac26e80bd072d) (w 0x26d2695c51d0a0a 0x34ca69dc56b06aa 0x249c41f868b1442 0x34ac4868d311a6a))) (q (q (w 0x1e5c3c786c113e2 0x2fcc4ef89151a2e 0x14741cc839d0736 0x277e46a8d251222) (w 0x2fce1ce839b1a2d 0xaba60cc53b1831 0x18bc3504d259456 0x12ac27d85a09a57)) (q (w 0x34f668b89109a67 0x34fe07283bf09c5 0x248a6a0c4b10b4d 0x2840af49df93be) (w 0x348e14c8d229a87 0x351631685830d41 0x351e00a800b072d 0x11dc0af4d498936)))) (q (q (q (w 0x35c1574d4b8b52 0x353e11b81a89a9b 0x20fa6a8c33d0d1d 0xe6c5f84d53823a) (w 0xcf43454d55873e 0x35262528d489aaf 0x27a268ecd1d0589 0x34741998acd04ee)) (q (w 0x137a68ec92110ce 0x16146a14d59877a 0x356e2c386a09a87 0x3576316858f0d41) (w 0xe5a653cca5194d 0x1e5a6afc0bd01ca 0x15ac4da4d619022 0xe741cd80f91506))) (q (q (w 0x140c2a78d269ac7 0x2a6b2cd29072e 0x108c20f847108a2 0x2d165a287be88a3) (w 0x268c3938a390999 0x22e41cc839d01aa 0xc2c182812b0686 0x35a62ab868a9acf)) (q (w 0x34bc48a8d211ace 0x277c46a8d65121a 0x244a6b2c8ef1246 0x219c5214d6785d6) (w 0x183448c4a439242 0x1a243608aff0312 0x243406a84cd0f16 0xbbc44d8d570aba))))) (q (q (q (q (w 0x359c45c82991486 0x23541cc839d067a 0x290e4918d65072e 0x1efa6b5c2ef142d) (w 0x17041588d6d8d82 0x24641cf83990312 0x18046b5889b174e 0x22e414c80cd0d12)) (q (w 0x4ac18283071ace 0xe5c6b28a43107e 0xc1649189df11aa 0xe3c1ca82571481) (w 0x1e3a183c92110ce 0x153c4868bf31606 0xe640668165122a 0x24422e0cd530a46))) (q (q (w 0x22e42e088678caa 0x1a24093830705d6 0x194449541278d16 0x24540b48d52860f) (w 0x1a2c2ab8d2082d3 0x49e09388ef02d2 0x5a63f2871f055d 0xafa2e0c1631aa5)) (q (w 0x1ce43964a4185d6 0x2c0e38081e69487 0x1e3a690c5030fdd 0x34844868bf3149a) (w 0x3341cc8165122a 0xcdc41f88b910ce 0xc2c2e088ef067a 0x235418280bd024e)))) (q (q (q (w 0xa4c0ff41279246 0x20fc0b28914860b 0x3486315863a8b83 0x7f445c81b1162d) (w 0x307c44d82ef057e 0xe6c68b87930ece 0x4f448c8867073a 0xb4621890909ba)) (q (w 0x23bc26f83c7077e 0x17041cb8d5f1a52 0xc1a09ec8d51246 0xe7c14c87390cd2) (w 0xe6c1ce8d170f1e 0x290445c43bf9222 0xefc45c4c1f877e 0x13e46978c1f066a))) (q (q (w 0x357c48a8927027a 0x235449181270b82 0x355209ec5c1023a 0x195449143bf8bda) (w 0x1ce414c88b88b83 0x17062e08910983f 0x354e3c089a517e5 0x249c48a8d5f9a62)) (q (w 0x170409e890d024e 0x24846a4413d91aa 0x35263348a008b83 0x161c495866919b6) (w 0xa641cf839d0aca 0x1f243b48ac49acb 0x35ae14c87389acf 0x352447782eb183d)))))) (q (q (q (q (q (w 0xe743e189d51012 0x23ba60fc669073e 0xbb417788b91aca 0x159460f8d551136) (w 0x226c68e88ee983f 0x35546a488b90186 0x27544058299099a 0x1e4c547873913e2)) (q (w 0x244448684e90f1e 0x307c33384fd0a06 0xe7c1cc839d0736 0x247260fc5650cd2) (w 0x307e60f8d658ca6 0x27c464e85230b4d 0x140c4888d170f1e 0x16a41ce839b09fa))) (q (q (w 0x168a60fc5c1183e 0x13c26b7c4870a46 0x13f469e4d7181f2 0x248c4ef8c1e9a7b) (w 0x49c49388d5027a 0xe741cd8d3c983f 0xe741cd8d709a7b 0x35ce2c089109ae3)) (q (w 0xa643278a8f1ae2 0x1594334839f073a 0x35de6b888669aeb 0x226c26680c31a39) (w 0x247428185ed121a 0x2de432986671212 0x202c6a488ef05d6 0x35dc3c78a8f13e2)))) (q (q (q (w 0xe742b28d751172 0xa643274d1d8732 0x35d6334839f073a 0x327448485231a71) (w 0x16a269cc5030a0e 0x347469c8d778b82 0x1e4c3b3878f13e2 0x34e65478d751172)) (q (w 0xe5c69b819d1135 0x20fc061811d0582 0x242460c84cd0a46 0x140c283890d193a) (w 0xe641ce8d390cce 0x1e4c3b3878f13e2 0x34745478d751172 0x34f468e8d76872f))) (q (q (w 0x49c4938c1f072e 0x248c46a813d13be 0x22e2093c923060e 0xc5c4d1413d85d6) (w 0xe5e14981fa860f 0x13324efc4a50b55 0x307e1cc839d01aa 0x246268ec5231939)) (q (w 0xb040c0819f0fce 0xe641ce84cd0186 0xefc44d82ed01f2 0x307c45c879313aa) (w 0x24345f9878f13e2 0x34de28389090a06 0xae43f74d39922a 0x34f62a786670d16))))) (q (q (q (q (w 0x35de34482b70b91 0x147c23984a50021 0x32726bcc5a50b56 0x2e3a6a9c4c11aa6) (w 0x15340088d7b8b0a 0x148c28e8d53121a 0x354e48a8d391242 0x24546a989211af1)) (q (w 0x34e6488891d1a72 0x34e26a9ca8f17e5 0x235409386550ca6 0x35d409e88ee9a73) (w 0x345c6b18a8f06aa 0x2c5a09ec39d0736 0xbbc45c889b0372 0x35d61ce839b05d6))) (q (q (w 0x35d447783551ac5 0x199c6b1c6511256 0x235432a89111aeb 0x35e669c8653123a) (w 0xbb45108137057d 0x347450841378686 0x226c6aa85eb1232 0x22e441f8343026e)) (q (w 0x34c460f8d35124e 0x1e3c3c989f113aa 0x35e4282890d1a2e 0x24441cc839d0736) (w 0x194c48e88d50caa 0x354c3e441379a72 0xa4c31f4d1d877e 0x121c248861f1036)))) (q (q (q (w 0xe641cd84070bbe 0x358c0ff4d31873e 0x18fc30f85e50362 0x124440d829300da) (w 0x27541cf839b090e 0x346240dcbf30f26 0x2c5c45c4d198526 0x34b410081b1033e)) (q (w 0x1641ce839b05de 0x206c2048d191a5e 0x275469885e91232 0x226c5f987930ece) (w 0xe6c09b89091a3a 0x195448881270732 0x34e4329891d11aa 0x4de27b8bf6824f))) (q (q (w 0x27fa40dcbad0d1d 0x12842d149ff8b02 0x49e0938922962f 0x346a5d6c335028d) (w 0x442e04d19866e 0x34761de84e28b83 0x1702696c0111a8d 0x34b22e0c49b1242)) (q (w 0x16142d149219242 0x34e669284cc9a5b 0x24826a3c5790a41 0x354e2c289218af6) (w 0x32726aac44d09b5 0x27c42d585230a9a 0x15946b98d710f1e 0x358e2aa85a2993b))))))))) (q (q (q (q (q (q (q (q (w 0x1e044d28bf310cd 0x243441f80cf099e 0x1684291854d0aaa 0x23541cc839d193a) (w 0xd5416944cf9246 0x35c62c385a8993b 0x133e2678d530b51 0xefc3e189f11831)) (q (w 0x243441f84ab1212 0x148448e85410a8a 0x248c09388d50ca6 0x306626785c1099e) (w 0x17026a9c5430b81 0x249c6a981270a42 0x248260cc4cf1832 0x133c60c892188e6))) (q (q (w 0x22e43348b469833 0xbb4493890d107e 0x199c2a185410a8a 0x133c09385c10a42) (w 0x19444958c191136 0x129426789211246 0x34dc6b24127899e 0x49c46a84fd1222)) (q (w 0xc5c15641279246 0x14146af890c899f 0x2444093891511aa 0x35d46b245c18caa) (w 0x2444093891511aa 0x199415f49218caa 0x30660938d28968f 0x23542e0813d0ccd)))) (q (q (q (w 0x19544888127122a 0x132209ec6511256 0xcd452085230186 0x34d445c883f13c2) (w 0x2484282890d183e 0x1e3c4f8813d124e 0x245446a839917e6 0x23bc32a8911024e)) (q (w 0x15ac4cb413d9832 0x14244f388b88993 0xb022e0c4c1183e 0x67c41fc5cb09ae) (w 0x34c42f489191243 0xbb43298667123a 0x34ec52c88ee923b 0xb4c1a686511256))) (q (q (w 0x22e43cb87350532 0x27c42e0890d123a 0x1d9c4ea84e50f1e 0x4f44848bf30f26) (w 0x235407c8127122a 0x22e604480ae8b83 0xbbc697490d8952 0x49e09389150b82)) (q (w 0x49c44d83bf1ac9 0x23545f9879313aa 0x452093c13d1212 0xd0c508413d961e) (w 0x17061a18ba6877f 0x18fa093c12710cd 0x49c4914867892e 0x23561de8418824f))))) (q (q (q (q (w 0x18fa48ec3e5092e 0x353c2e34bf38c5a 0x18442e74c198b96 0x16ec2918c3e9a53) (w 0x34be1548738987f 0x21a2698c54f09b5 0x135c2e54d3585be 0x34de07c88d289af)) (q (w 0x10646528455079d 0x10ac24d8cae9a9f 0x354e4dc82d4995f 0x4400580150eed) (w 0xdd45d0494b9296 0xa0410c8aeb1abf 0x2240a24d65851a 0x2cc3944d738aaa))) (q (q (w 0xb4466282d5069e 0x35e60cf82bc9aeb 0x18e2502c2771409 0x1a3c545862b04f6) (w 0x11ec02683fa9afb 0xf3a6bfc4190846 0x102a6c0c03709b2 0x360e5e583d703ba)) (q (w 0x361622585150851 0x361e1ac835b1425 0x8cc6c4c0390351 0x20f26c5c5c90b8e) (w 0x9340e14d8d8686 0x2f320e1c5df0bc6 0x3643584d8f8932 0x2ec59d4d918192)))) (q (q (q (w 0x125425080109677 0x3e44dc82d29b27 0x7da6cac9a51352 0xaba0fbc0350052) (w 0x1c4c63247ed8fda 0x366618f86809b2f 0x296a4fec54d13f9 0x21da6cdc3550ad6)) (q (w 0x5e42674d9d82de 0x2a3c4ce44cf82ea 0x5e425a856b0c9e 0x12d43f34d9f82f6) (w 0x2f2c4f584ee8fcf 0x148c5b34da187ae 0x5dc1eb85e29b47 0x195c4444da582f6))) (q (q (w 0x36a61d585be9b4f 0x71c6d5c37705b5 0x27e64fc84ea9b5b 0x2a426d7c5bf10f5) (w 0x21ac25a834d07ae 0x141c07c886f071e 0x199c439887f0a06 0xcdc17586550ca6)) (q (w 0x369c42f817902ee 0x194c43f4a919112 0x293c0b188329b63 0xb52548ca9110c6) (w 0x15ac6d04db381f2 0x1944329889110fe 0x20fc2844db582ee 0x36d443d819f0cce)))))) (q (q (q (q (q (w 0x369c42f84e501f2 0x2a4443b83fd05da 0x36de32a8872907f 0x2ac4275483f907e) (w 0x224425a856b1b73 0x21cc328886f01f2 0x21ac4f386550a0a 0x217c0bc8177107e)) (q (w 0x20fe54888771b4e 0x13ba6ddc19f15e9 0x1f245478dbd81f2 0x15ac2f683d71b4a) (w 0x3e4558899c9b7f 0x36fc435850510de 0x2244439887f0ad6 0x199c32886550ca6))) (q (q (w 0x218a558c17902ee 0x2ac41758dbf82de 0x2a4443b8da710be 0x20fe444883f10ae) (w 0xd54548c72f0d31 0x370e22a83c89b83 0x345a6e2c0c31581 0x12d439c8dc78f1e)) (q (w 0x140c448886f0cd2 0x5ec0bc86670ca2 0x20fc4468da710be 0x21fc5bc886b07ae) (w 0x372632a88730ca6 0x5ec0bc84b50e71 0x29ac15d8d589b97 0x17b42f5886b10f6)))) (q (q (q (w 0x164501886a9b9b 0x178c6118da507a2 0x140c329887f1b9a 0x5ec3348dcb10de) (w 0xbb442b883f111a 0x1cc44ea87030e5a 0x195443980f905aa 0x5dc6d3885f1b92)) (q (w 0x19444484c2382f2 0x5dc6d94c239846 0x15ac34b4dc982f2 0x36726e6c6691b97) (w 0x3e46cf4dcf9846 0x194443788910cd2 0x373c43182eb19a6 0x20fc4468da710be))) (q (q (w 0x308c43b865510e6 0x36d4490887a907f 0x20fc43580f90a12 0x215c333865510e6) (w 0x308c43b82eb1562 0x21dc6df8da710be 0x14bc4de483f9846 0xba41938d7890e7)) (q (w 0x2db45d58acc9243 0x20fc4444ab199d6 0x220c0b98a9e907f 0x5d415880cd1066) (w 0x5e441f885b144e 0x20fc267885a82e7 0x133c0b98862899f 0xef42704173944e))))) (q (q (q (q (w 0x5cc17288889107 0x5ce51384cf10c6 0x137c6ac83a51b5d 0x5ee0bd81750a0a) (w 0x5ec4358da51b61 0xb5439889d51112 0x5ee0bc817701f2 0x281e44482ef140d)) (q (w 0x215c2f68db11111 0x17ac6d84a07940e 0x22242828d5910f6 0x2eae177866690f7) (w 0x21ec42b88890a0a 0xc2c0bd8a0710d6 0x217c15882ad0186 0x5e4267886302e6))) (q (q (w 0x21bc41f885b02ea 0x219a0b9c9a1144e 0x36cc42f417b8c5a 0x1cb40bc81771b4e) (w 0x195c42f417382e6 0x215e4f68dc8899f 0x20fc42d81751416 0x2224267817310cf)) (q (w 0x133e2918b1a82e7 0x217a43dc30b147d 0xad2433cda710ce 0x217c18580c310ae) (w 0x153c32b868b09ba 0x20fc42d81750a06 0x5cc446886710de 0x1a2c2ae883290af)))) (q (q (q (w 0xab4158830b019a 0x20fc42d817502f2 0x5cc446886710de 0x217c6e4872d144e) (w 0xf5c559417385ca 0x224443f886b0ad6 0x1944329850510be 0x216c0bb86670cae)) (q (w 0x21dc433886f107e 0x171a0b9c17310ae 0x215c6ce417589a6 0x2d7a0b9c17310c6) (w 0x11cc2d5417784f2 0x5ce0b9888882f3 0x9e625585010b55 0x1ada0b9c1731b6d))) (q (q (w 0x11d431a44738a5e 0x2e42269c6390c82 0xe41e448338962 0x184c2528640907f) (w 0x206e2a9881a90af 0x28a242dc33d174d 0x5cc444485f867a 0x16be1cf85ae82e7)) (q (w 0x1cda38ec39f0e39 0x114c6c0439f873e 0x218e27d89fe8e6f 0x22ea3f9c5010fe5) (w 0xa54602486785be 0x21be2278d5490d7 0x361243bc4f71239 0x151c3f1487f8bea))))))) (q (q (q (q (q (q (w 0x222628087ee8fc7 0x32ba446c537133d 0xb745bf4891886e 0x267e2f78bfc923b) (w 0x34f24ffc5eb1769 0x14dc6124a078a06 0x110622184409637 0x20b25bfc33d17b9)) (q (w 0x24925dac8af00f2 0x5225eec8af00e2 0x2a325fec45308ae 0xc7c13a4a8d8b5a) (w 0xefa611c1730622 0xd0c67b43bf8aae 0x2cc36a8728984b 0xac4156824505fa))) (q (q (w 0x1b0454482d503c2 0x6e414c87350e0e 0x87c156472982e6 0x1c1c360872903c2) (w 0x782394c1b90532 0x17ac12182510d56 0x1aba121c9ff0372 0xb5401086d50166)) (q (w 0x26844d482b10b7e 0xa6438086ff144e 0x6242d682c7024e 0x860b981b90bd6) (w 0x1b0439480190561 0x1aae16381270532 0xed433584b90ed9 0x1004224877b0d5e)))) (q (q (q (w 0x16fc2de887d003a 0x78402086ab0f7e 0x1d5c3e8802103c6 0xb1c09387110d7e) (w 0x6e42f585e31912 0x62414c82430b5a 0x860b989ff0bee 0x90e33984bf0ed9)) (q (w 0x19b41da892d0ed9 0x11243b88c1b0e9e 0x12dc48f44bf82e6 0x19cc121876d0d46) (w 0x11241118021097e 0x1efc2df85bd0802 0x322416381270d56 0x1040f089ff0bee))) (q (q (w 0x6e42f585e303c6 0x333a121c1730b5a 0x266c11482fd06b6 0x26ac4058c0d0cfa) (w 0x3e44ce878f151e 0x12fe0b983a70756 0x1ac41cfc39f0fc9 0xf641eb80fb0596)) (q (w 0x26fc27484eb1336 0x5cc1638127134a 0x1fd425f86808597 0x12d41d583ad0596) (w 0xd6c1148d968597 0x1a041e983d705fa 0x266c34b8c390cfa 0x26944df87fd09d2))))) (q (q (q (q (w 0xb2c26387811472 0xac2165c173096a 0x2a1426344bf831e 0x1a8e25a83ab0ce7) (w 0x1902355c1730ea1 0xad2394c615051a 0x148c18584cb1456 0x241a3a7c6870d12)) (q (w 0x1d5e2b587518ca2 0x2d9a43ec1b905a9 0x3036469891f81f2 0x148c2988a211079) (w 0x141c47c8757181a 0x274c27f88f70cae 0x2f6c0a54c1b87fa 0x152e2a58a2097b7))) (q (q (w 0x30c606c7571819 0x199c32a8b4711ee 0x303261cc3430cae 0x23d42918c3905c2) (w 0x28842ab88f90aba 0x30345d3895a981b 0xbb444c83430186 0x23e42ae88f51872)) (q (w 0x303651085230aae 0x1142657c65511ed 0x18540d5802b168e 0x131c47983a50d12) (w 0xb0c2e088fb1576 0x3e44ce878f13e2 0x30346578757096a 0x234c17683431202)))) (q (q (q (w 0x23d42918c3905c2 0x28842ab88f90aba 0x360c2df44518a96 0x1e1c52287670f76) (w 0x16b425a8abb0f02 0x303622a868e9443 0x30e64d489a51aa5 0x281c47c84511615)) (q (w 0x2a6e30f8a9a940f 0x1e3c4f88dbb16dd 0x23cc1eb84b51a2e 0x195460d88fd11ee) (w 0x234c17686670ca6 0x281c47a80cf0cae 0x345a667c451107a 0x1a41eb81151366))) (q (q (w 0x12b42d54ceb81f2 0x132c40c88f90a46 0x1e3c4f881611616 0x34f625a883d019e) (w 0x15943ab8d1311f1 0x23cc60d8d3d133a 0x114441e80cf19d6 0x3e425a8ccf1132)) (q (w 0x281c47a865711a6 0x1d5e32988fc88a3 0x20fa228ccaf08a2 0x33742e385c908a6) (w 0x3cc2764a078c1a 0x333e1eb8c1b897a 0x34f61588d6d0b7d 0x16942d384ab0a19)))))) (q (q (q (q (q (w 0x360607c8b7c9adb 0x19343408abf16c1 0xbfc1684d858c8e 0x2b7c2f042ff85fa) (w 0x916123824515bf 0x16b42efc3d70bbd 0x367607c81149b2f 0x1a3a624c9751891)) (q (w 0x16826cfc6150682 0x369e2558da58a02 0x16aa6d7c0f309d5 0x36c625585010aa2) (w 0x13a407983dd14f1 0x15d253cc173133a 0x26342bac70b0f3e 0xf5c276479f9256))) (q (q (w 0x269e4d38d169b6b 0x131a650c0e91941 0x1ac435584290a52 0xa8416a4db782e6) (w 0x2b442634dbf81f6 0x37264d589f10a6e 0x1f720cbc21d032d 0x20ac008800b002a)) (q (w 0x5e60bc85a49b9f 0x374625285550b4d 0x374e1b482e305b5 0xe126eac3190d01) (w 0x327e1aa8299193e 0x375e024804d09e5 0x284a6ecc75f07c1 0x376e0b9856f0ae2)))) (q (q (q (w 0x3776253849d0015 0x1fc25b9c17316e5 0x5cc56e47f182e6 0xe0b9800295bb) (w 0x24b2353c1730d4d 0x5cc358492d82e6 0x1aa60b986a88d63 0x1c42357c1730d5d)) (q (w 0x5cc389471182e6 0x1c360b9870c8e27 0x1b4235fc1730d7d 0x5cc10346d182e6) (w 0x22760b9889c840f 0x284a07fc17301fd 0x5cc6354a1382e6 0x9d60b9827498d7))) (q (q (w 0xd7a06dc17301b5 0x5cc5a4435f82e6 0x331e0b98cc69693 0x33ea5efc17317bd) (w 0x5cc6ba4cfb82e6 0x361e0b98d869aeb 0x36423f6c1730fd9 0x121c320417382e6)) (q (w 0x377e32988e29b23 0x1bec0e24de18cae 0x1abc3884de38d5e 0x25540c488a29bcb) (w 0x37a631a863a9bcf 0x2a342de84490c15 0x18ea6f5c1890b5a 0x1bca6f6c2370456))))) (q (q (q (q (w 0x23aa6f7c1950d5e 0x19444764df18cae 0x34026fac6571be7 0x194c4c24d018b5a) (w 0x443d94df78ca2 0x37e64b480150016 0x37ee30984a30c6d 0xe526fec6b10851)) (q (w 0x16cc5c24dff96d2 0x1782159c64b0566 0x2e1652282d50c96 0x2a445444e018e6a) (w 0x2a460df862306b6 0x3032701c60d0c81 0x6241584c0d88a6 0x7fc01581f89c0b))) (q (q (w 0x35406688449c0f 0x8f411d814a9c13 0x2b560bf8ad49c17 0x14f638487990a79) (w 0xab4157801f1bdd 0x8ec1188390803f 0x37be16f82bc8463 0x3532706c2470c49)) (q (w 0xe9c6fe4315862a 0xa6407c82d29a9b 0x171c41f85c89c1f 0x38462fe8431107f) (w 0x384e3b8875307c1 0xb2a70ac24d0c49 0x2a22165c6690ad6 0x2dcc34c4e178372)))) (q (q (q (w 0x17fc14a84b29c33 0x12ce2fe84370862 0x104c25985031c21 0x18dc6c482eb0cce) (w 0x17fc10785c70b92 0x35408a44b38bfa 0x12ce25989889c23 0x25d270dc6e10229)) (q (w 0x19444c444b38966 0xd64114802092eb 0x289c14c8e17055a 0x16f437f8a451352) (w 0x16b40c487011342 0x19546364e1d8bd6 0x262421884370876 0x2d165a285bc9c3f))) (q (q (w 0x30e416b8695177d 0x79437f89a9148a 0x6e42f580f900c6 0x195c47382951b9e) (w 0x10ec21b843104d2 0x25d44c784b3115a 0x782218c9891c3e 0xa4421844379c3a)) (q (w 0x10c4329897e8863 0x10ee07c8c388863 0x3192259c6b11bb1 0x10c44c448ad8e26) (w 0x239e25e87388863 0xdea4bac30b0585 0xe8a1bdc05500a2 0x13ba4bfc037017a)))))))) (q (q (q (q (q (q (q (w 0x169a4c4c56b1a76 0xa4c415498f8aa2 0x2fbe5f78d169057 0x25a2415c16b1055) (w 0xdbc4cb496982de 0xe12632c9a5137e 0x20ac48049d993b2 0x3614649482b8862)) (q (w 0x324e18d8b610a76 0x17ac0dc8189086d 0xa6c14e8adc886f 0x37662978aca9b9f) (w 0x17fc31b84b112d1 0x20ac14b89010bfa 0x83e10a8431041e 0x8561ef80fd16e9))) (q (q (w 0xa5e33585290cf9 0x3372218c1b905a1 0x1404501482b8a9e 0x25a62f68a209203) (w 0x83c2fe85ff0c71 0x26e440e869c841f 0x15ac07c83551a76 0x17fe4d28db48bfb)) (q (w 0x29da34ec1810401 0x34ec4c489b90bba 0x3e41aa85fd0ad6 0x26260c082b48bfb) (w 0x1f144cb86490bbd 0x15ac6e6880714e2 0x2dd606a8a4c9443 0x20764da89b91039)))) (q (q (q (w 0x387e1aa80f91a92 0x19f455fcabf1575 0x388e0c482ac9c43 0x1332712c05107ed) (w 0xda41c94e278756 0x38ae5a4870c9c53 0x36f2716c30b055d 0x16434e4dbd8ad6)) (q (w 0xab234ec40f0b7e 0x308c13a8e2f8536 0x38c614f82d09847 0x38ce2b686210d2d) (w 0x38d606a83ab1499 0x15442c084f50b45 0x31de2948c769c6f 0x15bc2744e398756))) (q (q (w 0x1f4271dc3d70976 0x9b40f34e3d8d7e 0x1c5c2494e3f830a 0x2cce0808b328e2f) (w 0x16fa720c0c70229 0x10a2721c18b0766 0x14dc33e4e458ae2 0x3926034840e9c8f)) (q (w 0x1aa2725c4ad0b45 0x1ac2726c70d036e 0xe4a727c0f301ee 0xfc5934e5185c6) (w 0x143201fc0f90082 0x2c9e2d385a5095a 0x1bda729c1910b85 0x394237bc1c50da2))))) (q (q (q (q (w 0x12d46e44e5186d2 0xad40c187f09cab 0x39662ab8d509caf 0x178272dc4b10c79) (w 0x76c54446438c86 0x70410a41db870a 0x27be1d589ee842b 0x4523c1c0970f05)) (q (w 0x1dca72ec05b01ee 0x13b272fc0e301ba 0x398672786b107be 0x30f61d88c3d098d) (w 0x17ec10282a30fc9 0x29e41ee8c2a840b 0x13a42358cac8547 0x5ac0354c2b8ae2))) (q (q (w 0x81415187709cc7 0x269425a80030d52 0x1e6c29f4003948a 0x12ac28542058e1e) (w 0xf82151c41f083a 0x1d7c3ce853f084e 0x45407b8e4f02c6 0x13941e882a300b2)) (q (w 0x1c3e2c38d40884f 0x131a3afc6050cfd 0xcdc6c6479d8762 0x15142aa8bfa9b1b) (w 0x399e02d81149ccb 0x35b2734c04703c5 0x19b433f4e6b8aae 0x39be1aa86989cdb)))) (q (q (q (w 0x65e0f1819703c9 0x11a400e84011501 0x267428c84ed022a 0x12d426584cd088e) (w 0x39c62c38d6c8803 0xc9619282070e79 0x1cf615a82290c15 0x10a2739cd411029)) (q (w 0x15bc2b886691caa 0x39de6ea86089ceb 0x39e6189818d0569 0x1d7a731c0411cc5) (w 0xc3c736475f8632 0xeb41e98dfc9cdb 0x39f619b83949cf7 0x1a3c161860118a1))) (q (q (w 0x311e00c8c4698a3 0x39fe2fd85f90fc9 0x3a060c183130569 0x1cf60c4873d0fd1) (w 0x62414c8183135d 0x1d541e983b6935f 0x14fc3cc879b0e12 0xcf446943b7888e)) (q (w 0x14a43b8453f9076 0x155c42547558a6e 0x155c421479992c6 0x155c41d479b9266) (w 0x38be1888e2e9d07 0x132c26684470d55 0x3a1e19e83909d0b 0x20e2744c6470cf9)))))) (q (q (q (q (q (w 0xcdc5d34e8b90b6 0x1cf63eb873c9d1b 0x39ee1d383d91cf5 0x78a734c0411cd1) (w 0x39a42768043007a 0x10e02c81e4807b 0xc760c1831d0569 0xe7a05cc0fb0171)) (q (w 0xb5416981b90d26 0x39a634987e4873f 0x39a45f1c0fb17c5 0x186c0d44e698542) (w 0xd9610783649d1f 0x295210cc20f0431 0x83c4e64a55841e 0x2ae61078ab8939b))) (q (q (w 0x2a2a3c4c20f0f11 0x83c5754a8b841e 0x2b361078acc95d7 0x2ab25b4c20f16d1) (w 0x83c4db4aad841e 0x2476107891c936f 0x2e6a512c20f1449 0x83c4f44b9b841e)) (q (w 0x2f4e1078bd293d3 0x2a53ec20f14f9 0x83c48d400b841e 0x2dfe1078b7e9237) (w 0x42144c20f0511 0x83c00a4011841e 0x21061078840802b 0x301a61bc20f186d)))) (q (q (q (w 0x83c63e4c07841e 0x32e61078cb898fb 0x2e625aac20f16a9 0x83c5584b99841e) (w 0x32661078c989563 0x2a7a5aec20f16b9 0x83c1f64a9f841e 0x33d61078cf487db)) (q (w 0x35f2502c20f1409 0x83c6b24d7d841e 0x364e1078d929acb 0x37fa6eec20f1bb9) (w 0x83c56a4dff841e 0x2b5610e8274841f 0x2202748c29f0fc9 0x1822749c8930cb2))) (q (q (w 0x19b47484e958452 0x1f3e00587ce9d23 0x1c4274bc10505b5 0x1afc1914e9986a6) (w 0x11a46c385748647 0x3a7666c8bfa9d37 0x1eba74fc35b1bb5 0x364c750c00b002a)) (q (w 0x3a8e6a088169b27 0x1ec2752c0150f41 0x3a9e00580150022 0x2812754c2911ca1) (w 0xdc41c9838f064e 0x3ab630f863e9d57 0x101a68dc3351a35 0x27a2232c46908ca))))) (q (q (q (q (w 0x36d2757c29116da 0xcd442a4eb193ae 0x30143178b689d67 0x3ad61b882910d42) (w 0x1f3a75bc61106c9 0x3ae600a87cf8022 0xe3c1ca828306c9 0x34a60cd8d289d77)) (q (w 0x3af64e68a050715 0x3afe17480c3057d 0xcdc64b8c99142d 0x2c00a8742942f) (w 0xd9450283928e87 0x326675d833b0656 0xe541c783611409 0x2f4c502836686c3))) (q (q (w 0x34aa1b0c3610656 0x3aee53e836786f2 0x862760c5ad0b79 0x35445a4ec386f2) (w 0x3b1e36a81c29d8b 0x3a92764c04109d9 0xe12752c00b0022 0x3b2e156801f043a)) (q (w 0x13b2766c0d51185 0x5f41604ecf87b2 0x3b4e2d685be9da3 0x231276ac3790d41) (w 0x3f47674ed781aa 0x3aee75d868a9d9f 0x145429785370ae9 0x3b6e04d80a49db3)))) (q (q (q (w 0x86276eca8b0d15 0x86276fc27b050e 0x52c0a38087023e 0xdcc10c4ee19516) (w 0x16b40e1437386ee 0x3b960b688189dc7 0x29f20bdcedf02f5 0x37ec344864104b2)) (q (w 0x2fea773c6130946 0x18f25fdc58b0b1e 0xcbc53e8edf0c5e 0x184c3438689089e) (w 0x3bae0cc8dee9dd3 0x1aa2776c0710839 0x443a14eef8766 0x3bc60088ea08e87))) (q (q (w 0x3bce0ae804f02b5 0x3bca75ec11f1d79 0x51a779cebd139a 0xa3c0484ef59d7a) (w 0x3bd40a1838b08b6 0x25b275ecebd139a 0x3a5a77ac8df185e 0x180459f4ef7839a)) (q (w 0xc2410c4b3f8a46 0x3bee1b98a369df3 0x3bfe1a08efd94fa 0x67c4908a050401) (w 0x3c0614189cc9243 0xcec1958a0513d1 0x3c1612681c49e07 0x1ac26a6c3ad1a99))))))) (q (q (q (q (q (q (w 0x1002783c0c701a6 0x1332784c4cd0756 0x9443124f0b9e0e 0x10a40698e4e9e1b) (w 0x16b461e4f0f8a52 0x374a788c9a113e2 0x89c1564dd382fe 0x1a6470683849e27)) (q (w 0x3c5624d85a69c1b 0x3c5e1b98ac70431 0x2ae278ccc170709 0x1aa43aa4f1b8522) (w 0x131c06480d91e3b 0x9646fd40c9899a 0x6526fdca8b10ae 0x2e641c84f1f844a))) (q (q (w 0x14ec1908b829e43 0x2b6c4454b8397aa 0x249256dc17d10ba 0xafa791c1050202) (w 0x27ac5e54f2595d6 0x2de445e49eb9b6a 0x3ca632b88cc9e4f 0x2122795c0cf10a1)) (q (w 0x19444684f2d819e 0x3cc632e89929e5f 0x2baa799c0cf10a9 0x3c8c15f8afd1df6) (w 0x25aa45dcadb1176 0x30c45d4adb82de 0x3bee79486571e56 0x3cd6547810d1339)))) (q (q (q (w 0xafa79bc16f12dd 0x8a41914f39866a 0x19f417e82511e77 0x14bc4cd8cad0d02) (w 0x111c1024f3d8cd2 0xdcc5758eea9e7f 0x73479182db06ee 0x22ec06e80e3124a)) (q (w 0x19a464948bb9116 0xafc57e8efc9927 0x26042d68c931322 0x25dc4458f230cc2) (w 0x214425a88671a6a 0x19a418d8ae09927 0x71c76f81f695c3 0x3c8c4898a7d065e))) (q (q (w 0x12d457089911116 0xdcc51b8ef883ef 0x37bc0768199017a 0x13040fb8eff1226) (w 0x214457089911116 0x3bec45d8c93096a 0x3aba0fbc6571e62 0x195c45dc9031116)) (q (w 0x3cf20fbcf2903ee 0x1e0451c89bf0ffa 0x233251bc52f0996 0x7dc649c2e705be) (w 0x1274032882c83ef 0x155424388030d46 0x16942d485230a8a 0x13042868e1f0aca))))) (q (q (q (q (w 0x2a7269ac93b09ca 0x37be18d853b157e 0x7f405d80490215 0x3b3c7834eeb858a) (w 0x27c473a8a8f099a 0x3be625a872d0e66 0x7fa77dc29f1bb5 0x2fc77ecedf17ba)) (q (w 0x3bfe44581d9023e 0x244794c0790609 0x3bfc0a1814708b6 0x97412d815c9e83) (w 0x21447958ae09e87 0x3abe75789029e8b 0x1a046a481311e79 0x1e3c54789ab1016))) (q (q (w 0x15ac2978b67133a 0x30c5194f3d8cd2 0x3d1e15e82bf0302 0x24ec6f78d3510a1) (w 0x5ac5da4d35896a 0x764575827b03fe 0x2ff41e74def9116 0x2f7402a841d17fb)) (q (w 0x6647a080bb0216 0x37bc4cc8eeb1dfe 0x139426081d90956 0x3d0c57540558b62) (w 0x42c05d80bf057e 0x387c2b2805500a6 0x23a42728d351116 0x3af2029c4b51e8a)))) (q (q (q (w 0x15619a89991432 0x3cf44b580531d5d 0x7dc474888b01de 0x2fe2a2880280a7) (w 0x16a42d28dd10936 0x286609e84cc8217 0x143470f85650215 0x37ba69ac4e50982)) (q (w 0x2c1e4458aeb160e 0x76408f811d1df9 0x2ff41514def9116 0x3745ee892506f6) (w 0x5640ad8261057e 0x13044cc81d91bde 0xdf434885b109ca 0x23a470f8565160e))) (q (q (w 0xa8477784cc84c3 0x16b41ef87391e0e 0x24921bdc9f1096a 0xdec4c081cf1526) (w 0x39d4547877109da 0xb5c39687331636 0x2c1c4cc82610362 0x387c2b2856f0ae2)) (q (w 0x49c25a8d3501f2 0x98647483550cd2 0x25ac1bdc0f91e79 0x14c0fb88e904c2) (w 0x14e45d84b51e8a 0x98624e84a71005 0x13042c3850d0215 0x224405f48bb89ca)))))) (q (q (q (q (q (w 0x862583cd6d1ba2 0x161c5834bfd9abe 0x16c427284c11a6b 0x357e02989930cea) (w 0x160c2bc85551005 0x12c46f7c10b0b56 0x3af6147882c9d5f 0x2ff267fccff1a2d)) (q (w 0xdc41c5828304ee 0x357c56d8903066a 0x357e02989931116 0x240a775c16310a1) (w 0x264c4458eeb1d56 0x16aa029cd5f00a6 0x16144014d5f8962 0x3bf652789909ddf))) (q (q (w 0x3c5277fc3b10409 0x18c431e4f418b0a 0x3d2677e8eea9e87 0x162c4014f4b92d6) (w 0x15ac69d899c9e9b 0x3d2e0b78f4a9e9f 0x3ac625a8eb11575 0x20b27a8cd191205)) (q (w 0x3d444c84f5382da 0x14e0298f4b1eab 0x5ac1eb8bb51275 0x356c4c94f4b8f2a) (w 0x96c4c08f4b06aa 0x7e40d8820f04be 0xcb419f827b0402 0x83e44581d915d6)))) (q (q (q (w 0x35e212fc04b1249 0x1002107c19f041e 0x1ccc4f886df151e 0x83c7754f4b8e5a) (w 0x25ac4bb88e9096a 0x7dc0b788e901f2 0xc2c15e420f80a6 0x3aac4c94f578d02)) (q (w 0x28e43fe8f570cd2 0x2144795853b16c2 0x67c44584b51a36 0x83c481805312ee) (w 0x3aae1a182bc841f 0x3aac7758c331205 0x83c4c88977033e 0x29f46bc405380a6))) (q (q (w 0x83e0fe820104aa 0xd0c12aceeb1205 0x2afc3404c33866e 0xb2e29782ca957f) (w 0x24fa6bcc65112dd 0x3e46da4eab8ca2 0x101c3b089a51eaf 0x26527acc4b507ae)) (q (w 0x19444bd4f5b8ca2 0x330e66185be9ebb 0x83e0cf8a3d041d 0x7f251ecc3b05a5) (w 0xdec4994c3b8362 0x101c30f878486f7 0x18923c2c3d71b2e 0x1f7c34c8aeb0482))))) (q (q (q (q (w 0x14a438a8d87109a 0x345c55f83d30a76 0x238c6fb88810cd2 0x180430286030f0a) (w 0x194c09384b515ca 0x260a55fc3ab0616 0x1ff455f88eb1eae 0x29144df87670f76)) (q (w 0x1e043c38a39134a 0x194c25a83ab099a 0x169c258881e957f 0x210c0b585650282) (w 0x30c25a8ae11c3e 0x7e40bf89e88283 0x50447982910666 0x2afc46c893d127e))) (q (q (w 0xb0406182bd0ca2 0x2f7a0a0c05303ee 0xec1aa83850446 0xcd472f83ad1546) (w 0x26ac42584cd0cfe 0x14ec3a6873513e2 0x36d46c087970f1e 0x25ec4b8866901f2)) (q (w 0x12d449a88e112f2 0xcce061830b024e 0x23b446f84c91bc1 0x2afe7ab89648993) (w 0xb2c2978d811bed 0x260c1eb8b1c95cb 0x132455f8ae5132a 0xeac2668781134a)))) (q (q (q (w 0x13263298651096a 0x236449e837b127d 0x30c19981410992 0x194432982bd0582) (w 0x10a20a0c05303ee 0x3c1c21443339e16 0x1e2c325881086f7 0x345c02384b28993)) (q (w 0x1ed439a89a505ae 0xb4a408c0f90f7e 0x398c68b4abf8e5a 0x3e436f8a8f022a) (w 0x1d541d88cc295cb 0x34c78386a90852 0x1745bd4b1d818e 0x9046f18ecf07b2))) (q (q (w 0x3be416b82bf15d6 0x1e5a5efc0f9096a 0x14a40014e5f9c36 0x2cc06987b50a6e) (w 0x34042df8cc301ee 0x12d447185ad0fce 0x387a001c3ab024e 0xcd447e835517be)) (q (w 0x31c06982bf109a 0xb62059c0c3019e 0x361c37e86991e0a 0x15bc30286030852) (w 0x345c4ce85c307a6 0x26944df87bb1d9e 0x1e043c3864b0e6a 0x2cc2668a330f16)))))))))) (q (q (q (q (q (q (w 0x3e43f38df70cd2 0x5f409384b50006 0xe1d586530302 0x260c059c0f90fcd) (w 0x194c0c0800311d6 0x29c43e282148007 0x15c42b78807163a 0xd5430f8e1f0d32)) (q (w 0xcd476f88f30f12 0x33c15f8843065a 0x24f433484b50186 0x346c42142d98b5a) (w 0x1e045728b6111e6 0x398415087e50c9e 0xf742b784290d92 0x76425a8d17133a))) (q (q (w 0x23ca2e1c66901f2 0x181468d8b731cde 0x16f414f88430a52 0x1ce44058b610996) (w 0x1e3c54789f11342 0x28cc1d883b30b86 0x24dc33485ad05b2 0xc46c893d127e)) (q (w 0x7dc09381d9096a 0x5040cc818102fa 0xe02986530ca2 0x39d40e08d4d1e15) (w 0x2f9416b85710ade 0x346c47d83551402 0x27c44058b591096 0x1e5c3c78a8f0e6a)))) (q (q (q (w 0x25c407c86691b6a 0x24d4470897912f6 0x12d432886530006 0xe02981f7024e) (w 0x20ec19b816311a5 0xeac25a8a4f1e8e 0x50632988e30b5a 0x50416cc5090ccd)) (q (w 0x23f20a0c4e50982 0x293c42681631a32 0x30c16045c38ca6 0x1e3c0c089f1099a) (w 0xf5c07c8d170fce 0xeac02984b50b86 0x1394260814105b2 0x506001805303ee))) (q (q (w 0x30c0678a351085 0x58c68c88f28b87 0x50416c8a4f1086 0xc02984e50982) (w 0x33c51a884a8283 0x58c47d4a018186 0x2f7e52789e11096 0x2f7a661c1631095)) (q (w 0x194c4b88d810a46 0x24d447082d91402 0x139426080030282 0x370a001c05303ee) (w 0xde2e585c9006e 0x13040a0c19f10d2 0x340601b82c097bf 0x1e52001cbdf0005))))) (q (q (q (q (w 0x315a5efc3df0382 0x336e338829f19b6 0x346e0298b790005 0x370e1f484971dd9) (w 0x398e0618f3916ad 0x234c7318165146d 0x23ac46f856b02de 0x6041604a37896a)) (q (w 0x12d42d68bdf163a 0x3e4485856f0ae2 0x194c4b24b1d8186 0x2c764b68b1d1cc7) (w 0x209403c84af16bd 0x2f92776c27b02d6 0x3c163588ae50e66 0x5ac41282930f05))) (q (q (w 0x266406e87b300e2 0x21e47768aeb1e4a 0x3d3c25a8ae11092 0x25b44b18b1d01f2) (w 0x1e0e07c83551e9e 0x21e406180551e59 0x3a446c38e18963b 0x15bc3028603137e)) (q (w 0x2d9c57187810ae2 0x21242d6853b16c2 0xa443298ab912ca 0x2c743348879096a) (w 0x3e44b6896311f2 0x30b415f4b1d8f06 0x260a5b0c0c3019e 0x194c3c481b10d1a)))) (q (q (q (w 0x295c4bc829114ba 0x266454987a100e2 0x2d9c2988c2d10a6 0x275479e890516c2) (w 0x2c742b5899d0f26 0x49c51b80f90f06 0x346c029800303ee 0x1e0e0298df50d1b)) (q (w 0x346c346816f1af1 0xcd475f4a3780a6 0x19440678855120e 0x1c452b8ef2963b) (w 0xcd44cc8a930f46 0x59442a4a579126 0x2d9c2b2890714ae 0x28dc58e852f01f2))) (q (q (w 0xc3468d1b1af2 0x14c328878300a6 0x1a36029868d1eb6 0x1e0e0618a351e59) (w 0x30c51bca3516ad 0x2c7607c8f4e94af 0x342a3c1c78314ae 0x81252bc3b10896)) (q (w 0x16b452b8b6182c6 0x258c33a84b51cc6 0x1e40d8830494af 0x5ac39a882505ae) (w 0x15bc52b84cb0f16 0x3e41aa890b0ae2 0x5bc09384b511be 0xc163288f370f06)))))) (q (w 0x27840c080c3167d 0xaf415f85ad0d12 0x23e4329833712ca 0x363415f478392c6) (w 0x234a52bc0c3019e 0x27842284b3f9a32 0x2cfc07c8b670a46 0x52bc56b14ae))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4056937537374919919228238063902772),(3,8412688192242479177875),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,51177306242105847302383458256748167174),(16,886396201694690895436865437737),(18,130868728892618215167950853),(19,62871669684270893469147278),(23,8154397711225463095432),(27,1031440876323504277),(30,846840451219166216171825692679),(31,12618969110134265028615),(33,10921089541962830520358),(41,5030493198350200099577706125631540),(42,58337460013469434954096788),(69,8117414164280441471109),(73,1035950524204638342),(89,31133566489239492302921764),(90,1270064574820999191),(92,1062178850868946647605405974547),(95,9150598491985956929693),(96,118209647976595),(100,56494725384528362084999568864028565510),(109,207993875794555023565875363844),(127,25994340335139282386731012),(133,1117016417545945245),(145,999920078253432979),(147,1491011),(155,1139528917520589001),(158,187468209094664),(160,8449563658843489476777),(180,36875853429412795251048468),(185,15089819494550180372486),(186,1062975420973654229),(187,936844941103079560),(188,123709823844559),(189,9408771833228139241634),(200,10773132750418941878276),(201,10773348927599370633253),(202,10773348923201055662084),(203,6004316231099598000573751083728900),(209,828761848849604741),(212,810742502202318980),(213,1026915284316102788),(214,1026919682362613892),(215,1026919682631049348),(225,7261830578286269596025549368918022),(226,10847144907794660253702),(233,1035923583082487942),(234,1035927981128999046),(235,1035927981531652230),(237,6491138615640223706682639711019045),(251,824251646380515380),(258,2515281263158786803703400460992540),(259,1806001728584532012),(263,9335083926778918805640),(266,108211478896886720403791879),(268,102266259734690),(279,9335065929974743072916),(280,130305081458861),(289,59488956659663841706005026728650768388),(290,886458763716739078921877053478),(293,1396146124410445839),(295,8117540287063462060180),(297,128452426897000134244352014),(298,16644571292),(303,1116984526607818884),(304,1117016417277452433),(314,32038895664264827462058000),(316,123709823819977),(324,869296994543485073),(331,1711436585126027349),(337,74961296977444191730172040),(339,314474552673922235021151223861),(345,51177813389013529809865595747207389204),(357,38388006895679902000422967),(364,9187487472685860585656),(383,1396149423549374502),(384,126941712344346214680379418),(386,189339823255116681622935070462248293877892721326858305),(387,11363757346092111814709),(394,11363577191111095369757),(398,11363433064927097757716),(401,262462633392378466706752110620),(402,307041168638452088749129302044),(409,56494339979131811446129349467662991366),(419,9298023808193998979227),(421,1135011022027219100),(431,38085074315869460290191404),(432,9334921797192467685538),(434,1148524020670759074),(435,17114579119),(439,1720444882952806462),(441,105015642783906),(445,262470492295739762522475110406),(459,761199607497760904),(463,562214267069036816479660004715971211501590),(464,887298196832829572),(465,896305396087570564),(468,107599010100150317097787465),(474,11953868503918762827780),(475,1382790498649770401601173323471359296974061572),(479,1139536614907093149),(484,954875284611965060),(485,1026932878649892996),(486,1026937276696404100),(487,1026937276964839556),(496,12027736546106405347334),(497,14462706768234515324934),(502,65894390187793823386845316),(506,963883583378350214),(507,1035941177416278150),(508,1035945575462789254),(509,1035945575865442438),(512,56831393532348857358355310152226357268),(531,115197774082034072741035885111254608797671921021647931460873781252),(532,15053020595190753755202),(534,923326993851793540),(536,11437445230550093021225),(537,932334193106534532),(539,38387195256937462955900969),(540,986377388634980484),(541,1860038328989442086),(542,119860593524899),(544,15385052987366054699085),(552,1139547607808778304),(562,12101532538946816909380),(563,13208337187768711651407),(567,128452427041132916653998094),(569,4612122914324513988628),(601,252563344724350999821138575364),(607,11363649242107861958661),(612,1535781902920114198),(615,1531345382561980498),(617,1144044063160664238),(619,1031443625974988949),(652,1531276106215890964),(670,2150173130585465956269840052797468),(671,9334903781686459678748),(677,139102919237789),(687,1139547059999326365),(698,311992929976338370547801489474),(727,222108194734179),(736,139103590326429),(737,76471937617016622064140309),(751,108202919607636519910301769),(766,38387896242242555199627319),(767,15237474523479968129046),(772,1639370194458083372),(773,1639378441399271468),(782,1135037413527748780),(786,1648378493358686254),(794,1144045712428351662),(801,13208422760010325221414),(807,1927607717301207090),(823,1720444883154198590),(825,257519336601526065335468851208),(838,41875306712231127163161021159930765364),(846,484616592575642726569323565338226177155140),(849,257522056942897136030431387656),(850,1878051627853299732),(851,1769950938648330244),(852,1787965337157812228),(853,247610980104290664207699984388),(854,129659803073003585993244677),(855,1823994134176776196),(856,1842008532686258180),(857,869294795519344656),(858,15385147558008749203476),(859,4612100396326377136148),(860,31133308234815862091358230),(861,126033542186047456325828627),(862,562996686222671901),(863,1751958533056086060),(864,3547445),(865,136903694753975),(867,3252489),(868,3350793),(869,3318029),(870,3350797),(872,1769972931565568044),(873,126035017979635242799349786),(874,13208337187768711176199),(875,12544222871518857281556),(879,3514649),(880,3547417),(881,3186971),(882,3219739),(884,3350811),(888,3252517),(890,3350821),(891,262474118076930293647676858374),(892,3252519),(894,3350823),(897,3481897),(899,3547433),(900,14352044320389790793794),(901,14499618272979467206722),(902,1783483730447679532),(903,140202833838225),(904,1819512527466643500),(905,1842030525603495980),(906,14942340130748496445506),(907,262472305868950137102397882384),(910,218259904036963),(912,936843839980814476),(913,38386973855493776128655380),(916,139102180974737),(917,1531274456545517588),(919,3137847),(922,3547447),(923,125359158239381),(924,1878068121400131634),(925,120960776314901),(926,67797849085458154250345060816981925908),(928,68916889244802979571605661),(929,981897982156013608),(934,3547457),(935,76473265336679138068824084),(936,136902083592256),(937,3252551),(938,119688268305299409180672066),(939,136902083395648),(941,959366236432547868),(942,3252585),(943,14020088513049668362285),(946,3449161),(947,3481929),(948,3514697),(950,1945622115810689074),(951,3318111),(952,14610298737421724516418),(953,1026900988382969956),(954,900800198816596040),(955,954843394345042004),(956,864771401797632064),(957,1639378441399271473),(961,344407132170302572918925832793597160341568),(962,7261914798103529965190195475718212),(964,1135037963283333292),(966,2924887),(968,12950091770787864870978),(970,2109625640725028670359478737354774),(972,9335079443514820132892),(973,9335047906772287815708),(974,12544240884268099321933),(975,76771438557433324471173196),(976,1134987379439861884),(977,1143994578694602878),(980,3514721),(981,963850593599782998),(983,819735405523927094),(984,1035908187637710950),(985,1008886589873487968),(987,3121495),(988,3121509),(989,3481957),(992,2941225),(994,3449191),(995,1616843949111681046),(999,8043708269822869651508),(1004,274854729019115366590001463342),(1005,1783486482179801134),(1006,657604719426961424),(1009,1139531116745236680),(1010,1860053722890649650),(1011,31133566489239492302766102),(1012,881506399244266231986032812052),(1013,126034354072493372836585513),(1014,51177427936563469212387987540404125700),(1015,1139534415280119956),(1016,51177427936563469212387987541813526534),(1017,1031448024021803144),(1019,10920927395334150496294),(1020,8412544059460069523593),(1024,3137877),(1025,136354073264332),(1032,485940169384819064763926703104624938860548),(1037,1139534415280054460),(1038,115759333124481663594061846),(1045,139103590686933),(1049,123709555400849),(1055,1062975420369567944),(1056,1148541615004549255),(1067,139103322087600),(1069,139103590424733),(1071,139101979811997),(1073,123709488177287),(1075,824258248953725061),(1076,1031425481885687956),(1077,140200686092433),(1079,118761551700173),(1081,12544348973408069525524),(1083,1031442526463713481),(1085,139102985756733),(1086,11437445226701466705942),(1087,15053034108739421585474),(1089,1031445275242733716),(1091,8486403092793753395252),(1092,1139534415078695060),(1094,1878069770868924493),(1096,1148556458747240655),(1102,983027757818548728225922727940),(1110,33551602663459632861003820),(1116,7674768869354344947848),(1117,77078171598913047683063893),(1125,1013432525396541492),(1130,8449581680390435315910),(1131,810733703222796349),(1139,15385134050510213890067),(1144,1013431976714764495),(1152,1013427027637223560),(1157,38386863152510234679238678),(1158,923334691171475592),(1159,120960574455877),(1161,103366442524805),(1163,8412562077158187901096),(1165,76472970675218802156044450),(1166,106115154485410),(1167,3468402264857574301716),(1168,69218124444911820720062600),(1170,136349240836228),(1172,126035128867289459990429732),(1174,262468981064678267941168398340),(1189,981901280825409620),(1197,1026920227353051177),(1204,255046176864326375480163336233),(1210,99516809379901),(1215,7342691439533838475398),(1220,1387199398966370324),(1223,1013431976244936861),(1227,12618036868861838114889),(1228,6936804533563372576901),(1229,1720444885033271358),(1230,1540282755446382614),(1231,12101519022650443767849),(1232,3416421),(1233,1387155418501275701),(1234,3383639),(1235,1481732111664201783),(1236,3383607),(1237,3416445),(1238,1589839396126556220),(1239,3456788386828252150479121295447848218536230916),(1240,12544240884268099248157),(1241,2810137),(1242,12655038443398636167190),(1243,106115490054306),(1244,1540282755446104086),(1245,1396149973036736534),(1246,1531274456680013844),(1247,3383679),(1248,846776246285262988),(1249,1013428127551529110),(1250,972894630990479493),(1251,1387141674136125469),(1252,1062970470419103796),(1253,1067452076055625780),(1254,106115691282594),(1255,13208364209916567396422),(1256,977380080823631924),(1257,977386677893398592),(1258,3481959),(1259,2810197),(1260,1391648023146627120),(1261,9408695258289840373902),(1262,1400667318371532822),(1263,123709823844557),(1264,139102986444981),(1265,1544781406935744532),(1266,3121461),(1267,136903694655657),(1268,869295894964830370),(1269,31133566489237843035340822),(1270,2548021),(1271,107598235323379625314820132),(1272,3416405),(1273,2892117),(1274,16980418756),(1275,3449173),(1276,115465033918161135642271766),(1277,1927609368179343420),(1278,1013428677710029001),(1279,13208364209366676987945),(1280,76472970634684750805770261),(1281,1013428676904665224),(1282,869296994543542434),(1283,139103590580424),(1284,123709823844553),(1285,1387155418165714980),(1286,139654687866966),(1287,16711139414),(1288,139103590645948),(1289,262470492037476332793191841836),(1290,959370087072440467),(1291,9408978994412817653929),(1292,3136315825084940058632),(1293,16980344893),(1294,16979304509),(1295,8458230325794783761826883509592132),(1296,314474552969101674194794111049),(1297,1139529467276009620),(1298,105015844151461),(1299,3416373),(1300,139101979771037),(1301,2793781),(1302,1535756613347213332),(1303,25692699239112873404039188),(1304,2924885),(1305,257522057164249056065618214932),(1306,1139511872942481556),(1307,626453277181534767773389340693),(1308,3514709),(1309,869295894495002760),(1310,7221305374369186113958928139608086),(1311,139102986403949),(1312,1121502422705283220),(1313,1400686560898859058),(1314,3383655),(1315,13171443699621292458022),(1316,139104194699472),(1317,9335065933273479381197),(1318,15384967400829514850324),(1319,139103321890973),(1320,1144045712428294318),(1321,130855844028613),(1322,1013428677374435525),(1323,344407131277772562487815379211426986631232),(1324,106115624272041),(1325,115465033918152339079282710),(1326,869295894495019144),(1327,4612235510911798231069),(1328,1607853794636169276),(1329,1391681012522254396),(1330,7969952819276588228756),(1331,11437553318590417354790),(1332,9371954918370892693659),(1333,125908377215140),(1334,972890232944361608),(1335,1387154318989631508),(1336,3449175),(1337,3137879),(1338,1724930340168548422),(1339,38387896201690914952200230),(1340,3813571725788028250200155760373684982306095108),(1341,1711498158918287452),(1342,1139514621721690274),(1343,1387141674270367780),(1344,2150183033198643116711202311913476),(1345,12618144956902162448454),(1346,12581147876616525348872),(1347,139102919516317),(1348,1396149973036736550),(1349,1139514621251829917),(1350,107598235332395619655786537),(1351,3514711),(1352,4686022490505305563183),(1353,846777897163399315),(1354,89464348029142593159110694),(1355,1531278304836354068),(1356,7449976913),(1357,11812069457),(1358,1711437685778513980),(1359,869295895434510493),(1360,105565196656692),(1361,8412616123095850721344),(1362,105565330874422),(1363,15369609412),(1364,106115624206397),(1365,1540282755446382662),(1366,1135037963283595468),(1367,117660629868630),(1368,1148524020201070754),(1369,3468379737511575330854),(1370,139650862661729),(1371,116561118240852),(1372,869295894964748445),(1373,12544240884268099321929),(1374,98966516178965),(1375,1873531533537984534),(1376,69217054268010726790176788),(1377,114860497212360430753120276),(1378,12101519016052702871593),(1379,999903583431532694),(1380,8412616116498780954676),(1381,563000536660975669),(1382,869298644079460514),(1383,8412616117598292582454),(1384,14020088513049064480837),(1385,130853695758417),(1386,32038895664264827462000656),(1387,1720480069539807342),(1388,990895284665163916),(1389,16644833345),(1390,2150190453584585897409895756611588),(1391,886458763938104537795170590758),(1392,38388006841633956350369812),(1393,37783433354950489835978772),(1394,71285206045527830197040754241610874884),(1395,12101532526851584983081),(1396,1400652473018236948),(1397,851279847053607069),(1398,15385147558010427047996),(1399,138551351017569),(1400,122060556427421),(1401,140202498285725),(1402,16980418724),(1403,2531609),(1404,900805693085909013),(1405,13171443665532405186568),(1406,101167217877140),(1407,1387155418031472676),(1408,1481731012152557588),(1409,15348159470078624301064),(1410,92368641007625),(1411,5172638445672789334601694935941277),(1412,105563586043968),(1413,12886179937),(1414,1720444882952634419),(1415,2793753),(1416,2810165),(1417,1265559329550417942),(1418,26297162157928486757777430),(1419,8302034753247350726857),(1420,1950105371452784676),(1421,15385147564608570695757),(1422,4685909891720541642807),(1423,9187442420738211446838),(1424,1265540635704983572),(1425,1396146124611698710),(1426,118761550749717),(1427,74961702850860256048349329),(1428,125908376912005),(1429,89464237222577360865640456),(1430,990895282651824275),(1431,7674638263315883761806),(1432,15790975927630359339028),(1433,117110270566547),(1434,38386973832974677473402909),(1435,2535603289261842402432283144724521),(1436,990912327162503316),(1437,122055791108238),(1438,15975159621249294188566),(1440,936857034120347781),(1441,15369609380),(1442,267426484283635801780595769380),(1443,1121515616844816532),(1444,1787965339640979460),(1445,37783433282890147018801172),(1446,15973589168),(1447,10920940906132697063462),(1448,7748766872050519959116362566647870),(1449,124825649627337670324174870),(1450,869295895300292753),(1451,819740899793092629),(1452,1531292598621872157),(1453,139100369068205),(1454,1139516820946346146),(1455,936845491261546632),(1456,2515281263158786803703400460992577),(1457,1616862093402554430),(1458,2810153),(1459,3468402264857574031380),(1460,869298643609600157),(1461,1026929028479910053),(1462,106115221594285),(1463,841868142865338988141386137620),(1464,869298094524989503),(1465,314470321470415540720478142508),(1466,1878047778421571637),(1467,1013428676904648840),(1468,136904298799288),(1469,12654934849062871531528),(1470,31133234447846165530722324),(1471,9334921800489593184401),(1472,1139534415280054473),(1473,37783433354946641343717405),(1474,1022632168259496368033604354070),(1475,309521885785468468857410125844),(1476,12581165904211053658180),(1477,16979435581),(1478,841868142126996347231526092820),(1479,123709958062287),(1480,123709555400912),(1481,123709555400911),(1482,1013428677374484637),(1483,1013430327178879133),(1484,106115355779234),(1485,869298094524874897),(1486,8781474434586324025489),(1487,15237906878391454023718),(1488,104466222637213),(1489,846777897163235461),(1490,990895284665163924),(1491,16980418748),(1492,1035945576267300947),(1493,136903694753961),(1494,8117436686676624883860),(1495,130856984846512),(1496,106115490054207),(1497,106115220627517),(1498,1117003217700716560),(1499,2109625640725028683870277619466262),(1500,999903582626168977),(1501,936859235224002695),(1502,1031425481885515909),(1503,13208364209916567396390),(1504,139103590449316),(1505,257517220870620737397615394824),(1506,869295895434616982),(1507,1013406682913538184),(1508,8117414159882394960005),(1509,13208332683068834390054),(1510,8781650092566125265041),(1511,15369609417),(1512,123709823844447),(1513,1139516821281816738),(1514,12544348966810663952413),(1515,1720444885033402430),(1516,9298185943824139460677),(1517,68916889132195395157598356),(1518,9150490364358582894632),(1519,257522661221316971963724513287),(1520,1116998822943662096),(1521,1396163717401862163),(1522,170428463505427),(1523,16644759606),(1524,139100838273117),(1525,106115690905654),(1526,869298094457921700),(1527,103374594950228149008785430),(1528,108202698242201285109932073),(1529,140201692881072),(1530,990910679572979869),(1531,1139529467276402889),(1532,136354408882380),(1533,1148540514217754688),(1534,9408686249990872645789),(1535,11437229051169969717255),(1536,1144034165945630846),(1537,7674750854955835465861),(1538,140200686092464),(1539,65893984345899656180539525),(1540,6494033123002691993736),(1541,208924121587772),(1542,139101979844796),(1543,1711436584052031547),(1544,74961075566961964667256977),(1545,9335079425378516115624),(1546,136353871487108),(1547,1720444884831576111),(1548,1031432078888337540),(1549,188022327394323),(1550,959372835784401053),(1551,186922681524277),(1552,1396146124343336982),(1553,51177813401382350662789591059287801872),(1554,139102516584605),(1555,1711436584052072507),(1556,1022576255403432186992226877477),(1557,115465033918169381509677135),(1558,869298644079050780),(1559,1139516820879220884),(1560,13134568226422474448964),(1561,139104865460405),(1562,1139516820879220900),(1563,9334957830937624461457),(1564,15237433991081509568534),(1565,828755251175686183),(1566,881516070503235683983752314957),(1567,107603732466633186743132228),(1568,12101532530700077023273),(1569,108312969494662),(1570,1531292598487629853),(1571,10920940888539839766533),(1572,1026940575633997924),(1573,10920940921525859852293),(1574,93693780387184392930508809),(1575,76170185763930494244798588),(1576,7221164283057729943153543209590852),(1577,14093884496543492988990),(1578,1603340298196131908),(1579,1720444884026376251),(1580,16980025517),(1581,9150490380852599603345),(1582,113811265822860),(1583,127008023109777),(1584,936844939492442252),(1585,269902968788186869195566759980),(1586,124826276812127629019258942),(1587,76471494859125663271723153),(1588,14020462341507165143132),(1589,14905446628855839596585),(1590,981902380337037398),(1591,869298094457921712),(1592,1711471770773463132),(1593,8412688192242478907524),(1594,1945624866200469566),(1595,1531292598890307652),(1596,9150557956290641444996),(1597,140203706269889),(1598,8412697195593711812805),(1599,2941239),(1600,99135754586070623149162501),(1601,1616826354777866278),(1602,89464348038150891455676424),(1603,106115624304785),(1604,13208332683068297371689),(1605,14094249317802137567326),(1606,14094388902452215398462),(1607,136354073288905),(1608,122408425186410819356295234),(1609,101717107875892),(1610,139101979713693),(1611,103366442524835),(1612,9408978994412817555618),(1613,106115490054289),(1614,11437553318590417354774),(1615,38385793119740276307787798),(1616,7859209291242790887558),(1617,972888033719361671),(1618,972891882211819653),(1619,68916741666351189388239046),(1620,1860020734655774742),(1621,972894630655205523),(1622,1720444885033402462),(1623,136902083264576),(1624,8117490733720443977873),(1625,16980287693),(1626,1067478469435760772),(1627,114360954527884),(1628,7859141737249185743005),(1629,792713258406576263),(1630,972891882211311687),(1631,117657408643158),(1632,32946918275626545650696196),(1633,125354795368513),(1634,11437445232199360462895),(1635,421967749342159459622661963987299036446724),(1636,936845489248256133),(1637,1531279404817883141),(1638,14020088513050138124341),(1639,1540287703248609299),(1640,7859218307238809895077),(1641,136903493492920),(1642,62871669684272543810420881),(1643,1013431976446255305),(1644,123709555335369),(1645,38387453497858540018556983),(1646,16980418780),(1647,1544804499364626494),(1648,125907236061293),(1649,125908041703600),(1650,1540298698834763798),(1651,139102986404013),(1652,855780146803818641),(1653,31133049957880832020783124),(1654,7674638263315883761800),(1655,15369412781),(1656,12618036868861838041110),(1657,855785096552300583),(1658,869295894025183377),(1659,139102516641949),(1660,139102516682909),(1661,56826646987983072070380302455825514500),(1662,272378244514564324466885181462),(1663,257522661627167870579594682406),(1664,8449563658843489476772),(1665,1031445275444158665),(1666,1031448024491663561),(1667,1013430876867567764),(1668,129757473218736),(1669,267426484283635822124312592404),(1670,1540353673946374166),(1671,1031425481885589637),(1672,12544240884268099248148),(1673,123709958062281),(1674,123709958054089),(1675,1540278906820018231),(1676,139101174407337),(1677,4563997777466211679826919346053172),(1678,8449599696438547783828),(1679,1387141674270367764),(1680,1062976519612530863),(1681,126035202730823648683679797),(1682,1535760461839351828),(1683,120960776315013),(1684,125907236135081),(1685,140202632265903),(1686,1013430876934635727),(1687,126035018141776923609833493),(1688,1139534415280120004),(1689,1013431976714756297),(1690,631425591512791666820959076509),(1691,864791189852258327),(1692,25692699239116721896177684),(1693,103670074941846170930438166),(1694,257522057164172478927826354196),(1695,8117540287063193264261),(1696,123709958094993),(1697,1013423728363954326),(1698,140202833731774),(1699,1148541614803345562),(1700,14093884498192558989367),(1701,8302034751047723368598),(1702,2150158272886700121074969509773318),(1703,71637267500358471861739718),(1704,1139540462862344349),(1705,103374594981762691779313686),(1706,990910679573209293),(1707,139102986444957),(1708,1031443076219478164),(1709,140203706294462),(1710,17114456254),(1711,123709823844497),(1712,1544768760739938326),(1713,8302034751047790600349),(1714,9408654726442077364369),(1715,13245217148622695071785),(1716,139103321948317),(1717,15385134050509878386741),(1718,9150598492536652349652),(1719,1013431976445321297),(1720,140202833805520),(1721,8301958157414907936913),(1722,3456759802610970310560007358970267057571020804),(1723,1139540463466258613),(1724,136904231075936),(1725,15101264079),(1726,76473265994280557752893597),(1727,72241804197143180798927044),(1728,31133234447846165530992660),(1729,59489605699247644798192750719882567717),(1730,37782326446705681365180436),(1731,2576128490155799620174094440783916),(1732,887308094182588581),(1733,1062975418825867432),(1734,1139514621720789020),(1735,8781650092015966797969),(1736,15839133777),(1737,557138911847256997492134690870),(1738,1860038328989499447),(1739,108202919607636520111628361),(1740,14020088513049064284205),(1741,945889557857517472536567668758),(1742,1261055728110698504),(1743,139102986346669),(1744,31133566520765789206003734),(1745,8153884266779054882836),(1746,8302034753247149424841),(1747,1013431976714739913),(1748,107598235323386772274618404),(1749,828762948495523990),(1750,828762948495548566),(1751,1540282755446358035),(1752,123709353959581),(1753,1396163716932059174),(1754,12618036865013211799574),(1755,31058303734152935824407730688187686110136752979972),(1756,28412966863738020437475350),(1757,139103590326441),(1758,12618144956902162350135),(1759,1396163716931960851),(1760,11474446838077608960055),(1761,932355636939006087),(1762,69217054376098769127833685),(1763,1873545279245434935),(1764,15385147574503101579341),(1765,14093884496544365551703),(1766,14093884498193632993367),(1767,2150190453584401461496005454520324),(1768,123709957972125),(1769,869295344739180694),(1770,14020088513049064382509),(1771,999917878961578119),(1772,563003285440045109),(1773,2576128491667288936085707345477676),(1774,1013429776952729733),(1775,136901412306998),(1776,16710942774),(1777,252559716987521837668862312452),(1778,262463237744553761983627837444),(1779,8412679160296561352741),(1780,76775497444674020832575662),(1781,7383678546517717019819654160678953),(1782,130855843766437),(1783,9408956494009014550685),(1784,138555176222774),(1785,136901412503606),(1786,16711139382),(1787,16711139430),(1788,1008926177124515936),(1789,76472860048806901812838557),(1790,262470492037476332790507159556),(1791,7121271971552024608925),(1792,1072180899670766655730818007062),(1793,139103590547632),(1794,11363649242107862130708),(1795,828759099802173573),(1796,116558701961237),(1797,1067474069576982676),(1798,63478060952964682481413056266532012092),(1799,1396163717401862197),(1800,1261054628464869384),(1801,2150187984958800258232302042628102),(1802,1648378493358686247),(1803,11437445230550093045801),(1804,63473212966837899439544735333379162156),(1805,238045743972360),(1806,89767428043307229095829545),(1807,4686035996358532931639),(1808,309521886043794948981476966473),(1809,11363649245956354228265),(1810,1035941177416278159),(1811,12544240880419607224340),(1812,106115221610672),(1813,262463237744594295481530769412),(1814,1387212592636117012),(1815,1387177408666705956),(1816,1396149973305188390),(1817,14093884496543895789647),(1818,15385039467770274086965),(1819,1013428127954239645),(1820,12544348975607361216585),(1821,12618144960200965808201),(1822,1643872141999194156),(1823,89464348029149190027550728),(1824,1261054626384470024),(1825,107598235323386772274356229),(1826,1010197459362780703868869771330),(1827,14020088513050138288205),(1828,12101532530700077006889),(1829,8302034753247350694033),(1830,17613609726801645310645872814238875652),(1831,1842020080779714564),(1832,106115154444457),(1833,59156568543459506915483902770850103300),(1834,15385147574503235821645),(1835,6247244621162532862840330308976646),(1836,1139540463197888669),(1837,1071986468787191953),(1838,1261055727171174407),(1839,188567720722440),(1840,1012738319093439253098075930628),(1841,136904230879328),(1842,8302030241949530955840),(1843,1261030437128667143),(1844,8377402727519507583353374466564115),(1845,76473708689117831549845661),(1846,1711436585125814331),(1847,14093884496544365289527),(1848,9408956494009283035348),(1849,8302034753244933554192),(1850,8458775002182810373307018299220034),(1851,7708216907519667877398570030694465),(1852,11363649248705133256724),(1853,2150158273491421285300415744196626),(1854,1139516820946329776),(1855,227056332455986),(1856,11363487112520941248532),(1857,9335065932721440604188),(1858,56494218272293882079899336603882012676),(1859,1139516821348941981),(1860,1711436585126035507),(1861,9335083931726653063196),(1862,139103590424757),(1863,76473302878739515617616004),(1864,15237573608719084118071),(1865,10939777126),(1866,1639370194458083389),(1867,855785096552431751),(1868,122105418783589787358388268),(1869,17614218290707896975724614937609691180),(1870,68010121106628711630241856),(1871,21103644603738430964414117323737587756),(1872,8043708269823003770934),(1873,8302034753245067788304),(1874,1135026966690889852),(1875,1035947774888738918),(1876,12953510057),(1877,136902620463176),(1878,13960085615),(1879,9408956494009014132881),(1880,31133566511758590756855830),(1881,9371815288088531288092),(1882,9408839382823362379933),(1883,9408906956610593087650),(1884,981897982156111924),(1885,9408979010358152175778),(1886,1116998822339616784),(1888,13134568226422474448932),(1889,1148522920823586978),(1890,819754093932625941),(1891,7261830578286269596025549368918039),(1892,12617964804666367746055),(1893,3568538476257635046128936893837132156448686086),(1894,1008905279020638229),(1895,12617964804669790674951),(1896,101167217795220),(1897,13134550211474074664996),(1898,140203706269871),(1899,1026919677798555669),(1900,311998672742916423160309596226),(1901,792729751416569992),(1902,1139531663682060445),(1903,102266461036706),(1904,76472675441733133644497041),(1905,7261830578286269609536348251029510),(1906,105562780737600),(1907,1139523419156947106),(1908,9408979001009685995682),(1909,16644276289),(1911,1117016417613070540),(1912,981897982156128310),(1914,67706967156864590407270454),(1915,855785096552456327),(1916,423332368479644206547905995356260056711223),(1917,21103644603738430964414112925221240876),(1918,1117016414793998460),(1919,168797668312490710580357389383408701423644),(1920,869299743322611874),(1921,9334921799941313863842),(1922,37362579421069301624776676119511755125620706689028),(1923,1842018981268070406),(1924,465562775817001835550563986536251024130068),(1926,1648378493358686271),(1927,20771337599840442171142088128733569045),(1928,126034354081518715711144013),(1929,11363685274753373192237),(1930,123709958095055),(1931,67102135280663800927461526),(1932,945882908765622169971961856047),(1933,869295894494986397),(1934,2535563671855448907461399987404804),(1935,10773348932546904498180),(1936,869299194305134754),(1937,136351724003460),(1939,9187491959790665007156),(1940,905324691513983121),(1941,136349911523349),(1942,1008892084881104917),(1943,136901278285876),(1944,16644497534),(1945,1144000075715485717),(1946,1932095923027615765),(1947,139653010145345),(1949,269902967459890680502558244892),(1950,2576175536713696768907898993934358),(1951,2515281263158786803703399991230492),(1952,15101296847),(1953,1062963875161702575),(1954,74959156772283884069601345),(1956,1117016414793728065),(1957,770030744659466993303550083092),(1958,1148554259388285132),(1959,38386973832974677137874966),(1960,1139547057314668608),(1961,16644178017),(1962,1116992224732610624),(1964,257522661221330492659419611191),(1965,138555176239228),(1966,136904499511396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa440cc89cd0719 0x224c4838337057a 0x1944182878314ae 0x7dc25a8d1b0d1a) (w 0xaf2182c0530006 0x1c40fe81c915d6 0x212406e80e30f66 0x20ba346c87902c6)) (q (w 0x5bc346478380f2 0x1a364348b79033e 0x209406e81611091 0x1c403b80790f66) (w 0x295e43c88f91242 0x1e459fc16d102d 0x295c43088d31242 0x1e0a68dcb7910d2))) (q (q (w 0x223c482892102da 0x20c23c1c0f91e7a 0x241c490807902da 0x346c3c186511126) (w 0x2de4434868d14ae 0xc14029800303ee 0x21240b188f88d1b 0x21a415e80dd066e)) (q (w 0x1f723c1c19f0f66 0x5b46c6880f1526 0x1e0c0b7886982ca 0x1c403b807916f2) (w 0xc182868d041e 0x8cc1ca400380a6 0x2dec6da405393d2 0xc1645e88c7110e)))) (q (q (q (w 0x52346c1811875 0x231a3c1c5450aaa 0x1ac473a49218ca6 0x36d45ef80610f1e) (w 0x3e425a88c7060a 0x387c45e8ef917c6 0x49c52bc65306aa 0x194446881f7116a)) (q (w 0x2f9261dc003119a 0x2f7c3cb8d4d0e6a 0x248407c84b51b6a 0x15c42b78c3b1a37) (w 0x233c09383551c3e 0x23440fb88b5117a 0x30ee00188cd0ca2 0x27c45ac8f1b1071))) (q (q (w 0x231c6da8d8d8f1e 0x12d461d88b70ca6 0x233445e88cf10ba 0x7dc00188b501f2) (w 0x2e265c484c69877 0xc61d8b791199 0x233479e8f2e9877 0x233c0fb88b501f2)) (q (w 0x30ee0018c3b1186 0x6040d8805903f9 0x1f9c4f5830503fb 0x22f425a88c51592) (w 0x232c2d34305918e 0x148c24386870c32 0x27c445e84c7080e 0x345c3c987670f1e))))) (q (q (q (q (w 0x171a3f3c4b5110e 0x1f9c2d883a51396 0x2de432980f9060a 0x30ec33a81f7116a) (w 0x131a182c003119a 0xcf445b47e7987e 0x14c4345816f1072 0x33d440a4ac98a46)) (q (w 0x2af40b7816d116e 0x15ac42e8ac916ce 0x3d3c45b4ac981f2 0x234261fc8b501f2) (w 0x233461d86511592 0xc45a83051186 0x594745400383ee 0x3ac46b78f58860b))) (q (q (w 0x130449d850d0756 0x4f2564c0f909ca 0xecc51984cd0036 0x10a43638f071e0a) (w 0x2f7c2d685370eaa 0x386209ec4b501f2 0x181430189bf1d22 0x16b42638b890f02)) (q (w 0x3c1c7824b898cd2 0xec41d984290d92 0x2b241fe813d1712 0x242c2b785710aca) (w 0x12d41aa80f917be 0x1a2c2ab8eea827b 0x3d22564cc330d93 0xba44818127027a)))) (q (q (q (w 0xbb40fb88e903b2 0x93434c413d8006 0x58c08588509713 0x13942608bdf8a1a) (w 0x3e41aa890b0aca 0xc6433d8e529877 0x1d140de8ca88cf7 0xd5434c8e0d0c4a)) (q (w 0xb5c0238d169953 0x2034403873514e2 0x204433d8ca91adf 0x12d406380d31e0e) (w 0x3e41aa890b0ae2 0xfc1f0467b8cd2 0x1b844d281151a2e 0x13343c587810e6a))) (q (q (w 0x242c2b884b50cf6 0x1a6233dc0f906aa 0x1ccc40582d71c2a 0x19ec1d984c515ca) (w 0x1b1c37887530fbe 0x14dc3aa84290e2a 0x15bc2b884b50cd2 0x19ee07c83551216)) (q (w 0x19ec4c88c330d15 0x4f461d83fd0a46 0xbb4174890311d2 0x7dc093800303b2) (w 0x9343018dda8cf7 0x1a6433e8c271baa 0x1cd44df87fd05ae 0xd543c587811472)))))) (q (q (q (q (q (w 0x7ac2f346c78cd2 0x180468b863b07a2 0x1cb43998929151e 0xc640de819105ae) (w 0x1a64654861f0c4a 0x19a41aa80f903b2 0x1bd478387df1ade 0x332c1d884290e2a)) (q (w 0x12d436384c70996 0x242c2b78571024e 0x3e4174890306aa 0xbb44c081f711d2) (w 0x19ec7758efd0006 0x240c09e8c3b0956 0xbb40fb88e905d2 0xec45b0413d8006))) (q (q (w 0x25ac09e897683d7 0x25aa09ec00305da 0x189677589931176 0x130433a8d351dd5) (w 0x25ac174890309ca 0x240c7a482ed1326 0x19ee176896b05d2 0x19ea363c1211005)) (q (w 0x3b3a09ec003027a 0x19ee25a8abb13ae 0x132626384c90b7d 0xba4408c16f1205) (w 0x4f609e800305da 0x35b245dc7fd0cf9 0x159429184e50982 0x269c232492985da)))) (q (q (q (w 0x24a44b549a787a6 0x2ed41cb492985da 0x26024ebc1d9105a 0x5ac4164ae58bce) (w 0xff42868eaf16c3 0x5ac4eb4c3389ca 0x275e39a82d70362 0x7ea61dc4e51ce1)) (q (w 0xe140b58269176a 0x30ec4c94ca983b2 0x130429189291c3e 0x25ac47482e91206) (w 0xff45ef492985da 0x240c2b284c109ca 0x2f7e176896b05d2 0x2f7c70f8c331325))) (q (q (w 0xba44818eeb0982 0x2f7e176896b11d2 0x131c33e84491501 0x30ee3c587ff1867) (w 0xb5c0d889751951 0x172a4bac74d0e6a 0x25d43c584c7074a 0x275c3c54975833e)) (q (w 0x12d44ba80c30996 0xba4481819f01f2 0x18b4401497585da 0x35b46e886a10a8a) (w 0x5dc57582c28d43 0x7644168bb5095a 0x159435041779116 0x264c1a684e50982))))) (q (q (q (q (w 0x5ac0bb49d792d6 0xd544eb8b670186 0x24a45ef893b12ea 0x3bac0cf80f912d6) (w 0xbb447482e91206 0xbb4174890302de 0x26441df8eea82ef 0x4f40bb816f12d6)) (q (w 0x7dc17482ed1206 0xf645bd413d8006 0x2dec68b41779d9e 0x3c1c21483d31253) (w 0x14dc08984b502ee 0x23420bbc4c50a52 0x168c2b285871c3e 0x141c0b58815095a))) (q (q (w 0x49c0bb8975917a 0xbbc45b81f7116a 0x4f44618003119a 0x18478e41778a46) (w 0x2f9408a8ecf134e 0x1cd437089a51b2a 0xeac5c6878b0f02 0x25d446280f9096a)) (q (w 0x22d4093852302ee 0x233417788b703ee 0x5de09e88c30006 0x13240e282030321) (w 0x1eec37986fb05ae 0x1e2c3c386af0e6a 0xeac7588abb0cf6 0x12b42d44191896a)))) (q (q (q (w 0x2334283816b102a 0x13262838d12838b 0x22f42b288cd1186 0x3e406380d30322) (w 0x7640fb8127116a 0x387c797467b827a 0x22dc0fb88b50cf6 0x4f400188cd05de)) (q (w 0x45403081908cf7 0x1cd437088bd17ca 0x132c2b2878b038a 0x12d40bb867b16ce) (w 0x22d40ec80f9024e 0x233417788b703ee 0x4f446288c30006 0x7160b58e7282ef))) (q (q (w 0xbbc45b867b8aca 0x4f429188cd1186 0x180451e49758006 0x1e5c4e487b50e6a) (w 0x25d407c899d1b2a 0x23140fb88b5098a 0x1316291813d02ee 0x15bc2d681eb1a15)) (q (w 0x231c300890b0ae2 0x1944329868711a2 0x49c25a8523098a 0x22dc0fb88b501f2) (w 0x233c462800305de 0x7ae09e88cd02ee 0x19444688bd11215 0x155c0c888bd0a0e))))))) (q (q (q (q (q (q (w 0x76455e80c701a6 0x35020c8c8cd01f2 0x20e440a84c58aae 0x2d9c0b1816b0aca) (w 0x5dc46781eb0322 0x7dc45a80f9024e 0xc46682ef116e 0x5de09e88c51186)) (q (w 0x5dc0c8c3551e5d 0xbbc45b81f7116a 0x5de09e8003119a 0x7ae28385230b49) (w 0x159446185230389 0x7144858f2e838b 0x22d417788b701f2 0x4f446681f70006))) (q (q (w 0x22dc0fb88b50322 0x4f4466800305de 0xff452b88cc838b 0xbbc45b81271a36) (w 0x242c2b78571119a 0x4f40fb88b501f2 0x19ec48549758006 0x155c41c467b81f2)) (q (w 0x25d4467867b02c6 0xbbc45b81f7116a 0x4f44618003119a 0x345c32988868cf7) (w 0x23324bac781134a 0x19ee09e867b1e5e 0x1a6402385dd0965 0x12ce4d289bf1a2e)))) (q (q (q (w 0x12cc3fa87811865 0x34c61d873505ae 0x15bc2b884b5018e 0x12ce33480f91216) (w 0x12b403c8cbd1a2d 0x5ac3c08815134a 0x22f425a84b30996 0x269e2ab85a48967)) (q (w 0x269c4e4c1631071 0x242c2b284b3119e 0x22f4283865111a2 0x22d407c81270cf6) (w 0xc17788b703ee 0x23340bb85b11186 0x22d40c881c5027a 0x233417788b703ee))) (q (q (w 0x22dc0b7813d0006 0xc09e88cd05de 0x27544058b508007 0x18842748793151e) (w 0x260209ec3dd0ae2 0x155405f41778cb2 0x2fc1ba817a817f 0x222c2c38d6d0d42)) (q (w 0x183c1dd85ce82f7 0x15e42c188028323 0x7de2c78f4c838b 0x27320a0c2ed0281) (w 0xa4473e44b38c2a 0x1e2233dc2ed08a2 0x1a865b483390c5e 0x1f3e2a287830f9d))))) (q (q (q (q (w 0x104e32084130b8d 0x275e2a185531d71 0x1a241c7861b1399 0x133415485be947b) (w 0xaa64f889a10e72 0x27c45478ecf0191 0x242c39687330ae2 0x16fe14c835505a6)) (q (w 0xf4c6a48a731555 0x398443f4a578ae2 0x30a44ce829d0ae2 0x342c3c78781031e) (w 0x12d415484cd1466 0x29ce06a85ad0cd2 0x2c4151807717b9 0x13942768e6107a2))) (q (q (w 0x3332151c92303b2 0x26ac2dcc2b50b72 0xc5c3cb878f0d82 0x26741518e449557) (w 0x29cc1d283b31556 0x3545658b870a52 0xc5c49184b50982 0x29e2151c6690006)) (q (w 0x63c7278a739c8a 0x2b2c5c38a330a52 0x1e3c3e186d501aa 0xc5c49184b50552) (w 0x16b44c986690006 0x2aac2948a728553 0x35456580f71c9e 0xa8c15483b30762)))) (q (q (q (w 0x19a44918003096a 0x10470942a39326 0x4544ce84ed0ae2 0x10625a86db0f1e) (w 0x289c4d585b91499 0x2b2c5c385290082 0xc5c49184b501aa 0x23a2154c3fd0cd2)) (q (w 0xaa407c85b98cc2 0x25dc00182a31302 0x12d42df42a39326 0x16fe1ab8f188553) (w 0xad473c818f0fda 0x1d1c402878b0d82 0x4523f6c4cd149a 0x1b6c07b8a7380ba))) (q (q (w 0x12d41d58e350fda 0x26747308e448fdb 0x383a555c4b50082 0xd545a8c9a313da) (w 0x108c23883fa96f7 0x187c2f34b87883e 0x15c41ee8cfc971b 0x33341d28ce097bb)) (q (w 0x262418b89ab16ea 0xc5c3cb878f0d82 0xa4c5b04bdf81aa 0x30ce08e89249853) (w 0x1c72250c4a11005 0x1ce454787711b6a 0x1ccc1d385710ade 0xb4c154890b0e5a)))))) (q (q (q (q (q (w 0xd543348299096a 0x1d343608eca8553 0x2a742948d4c8e3b 0x1c743c587ff0192) (w 0xaa407e80fb14ae 0xa6418b84b506aa 0x16bc10a81728193 0x27545478715055e)) (q (w 0x289c73a87391caa 0x1cc439985710ade 0xd54169890b0e5a 0xa6418b84b50cd2) (w 0x1b7c51c840081f7 0x5ce38f8727134a 0x172a10ac0f91346 0x10060d082a98782))) (q (q (w 0x15ac54e87b71339 0xab42d9867e8b5f 0x16ce51389ab0e72 0x3b6238ecb63177d) (w 0x28ac18a4b6388d2 0x3b1c32582ae9457 0x29343c587c30d82 0x1a345054bbf899a)) (q (w 0x248c7a5817305aa 0x383a346c29901aa 0x14a45094c3b8e6a 0x16d42664ca98a6e) (w 0x9241af45b59416 0x338671e8608997b 0x1cb268dc61f1b99 0x12d407d82d30b66)))) (q (q (q (w 0xd5414c8669062e 0x16ce24d880281f7 0x5e42bd84a51005 0x143469ac5ab0b4a) (w 0x33245b04d6f87fa 0x5560aa8f231852 0xa8a614c6611301 0x148c6b7893b0b62)) (q (w 0xc26084e51596 0x7bc0f482da8547 0x183c6948d0906e6 0xa8c4bb83bb0322) (w 0x387c40188e902aa 0x35b42b2857b0b0a 0x35bc49d888b0956 0xc4c98acb0a46))) (q (q (w 0x18920aac4c109ca 0x25ac0aa869107fa 0x58c0bd885083d3 0x24ec4b584e50982) (w 0x26444b5815503d2 0xc4818dd91206 0x27cc2cd41559322 0x2fc4ef41e98996)) (q (w 0x42c2bd85851006 0x2f541908d248217 0x23a414c810b10a2 0x35425a82911ca2) (w 0x130427283fd0a1a 0x166c30f8ad28547 0x19a42b58dcd0cfa 0x23a418589a28c4b))))) (q (q (q (q (w 0x27ce1488e51180a 0x18944c9878b0d82 0x27c43d38a390ffa 0x3542658781137e) (w 0x2b4e4b5852f096a 0xa8e00182910546 0x27c439c85b512ed 0x1e5c3c7860f0d82)) (q (w 0x15ec2c2899d1006 0xa6406a84b50aca 0x148c57145b581f2 0x394447485b51ada) (w 0xa4406a84e50982 0x12d430089930cd2 0x1c9c51c8bd48b6b 0x13040bd89f310a2))) (q (q (w 0x34242da84b509ca 0x1974474417b8522 0x27ce25186408b6b 0xa444c8817b15a5) (w 0x5544c882a31276 0x5ee32b81558006 0xc7c7078e9f1339 0x34e439a89a50622)) (q (w 0x2dbc551878b0f02 0x3e414c80d5096a 0x2a8e6c087568547 0x35343aa86f9177d) (w 0x333c27480f70ae2 0x76425a83d71b6a 0x377c294800301aa 0x1fb406488e117be)))) (q (q (q (w 0x49c0ec83171596 0x32600180d50cd2 0x5c43cb80651c35 0x1b446ed86eb133a) (w 0x383c188831f06b6 0x16c40b98f4b1346 0x35429b853b0546 0x234c69b8aa307fa)) (q (w 0x35409385930192 0x3260bd800302aa 0x282207dc0f901f5 0x148c07d88d90a0e) (w 0x368a151c1271596 0x3e42d485ab0aca 0x23cc46985070956 0xc06a80c90546))) (q (q (w 0x1e7a064c17b02aa 0x345c4ce84690a32 0x5cc1d889a51472 0x268c69c871f0e4e) (w 0x35418b829901f2 0x49c064890711da 0x164c00184b502f6 0x34e41d581728193)) (q (w 0x19440aa42a39346 0x26745b184ca8a33 0x1c9c4d28a391a2e 0x12d415146eb8e3e) (w 0xa8e07c829901aa 0x342a064c5190191 0x14662d687850c02 0x2f6402c83d10839)))))))) (q (q (q (q (q (q (q (w 0x45468b84b1074a 0x2a3c2d8882f099a 0x3d2c0b589f10dbe 0xd54707872d0e66) (w 0x265432b88eb01f2 0x55406a8927096a 0x148c352441d8006 0x20bc7078d410e5a)) (q (w 0x35425a816b06fe 0x249c264893d0546 0x10742c3865711d6 0x55400180c9120a) (w 0x107609081448193 0x1baa10ac0d50429 0x30ea352c0f9096a 0xa8c266878b06fe))) (q (q (w 0x1bae06a84b50756 0x237c07d86a51345 0xc18b80d51bb2 0x3ee0bd81270192) (w 0xb543cfc31f1979 0x1cd45988e0f0fdb 0x2d9c3c58a390ad6 0x14bc06a80f90996)) (q (w 0x3ec46988f90532 0x32400184b502f6 0x3ec577896c81f7 0x98c3c440c98192) (w 0x1a743008d9081f7 0x14ec1908b830566 0x1eec3b3878b0d82 0x5ee1d584cd0f0e)))) (q (q (q (w 0x37fc1c9820901f5 0xace329884c81f7 0x5fe0be817f03f1 0x12d4334817b0565) (w 0x37dc177829101aa 0xa440bf80fb0a32 0x1e0452285b105de 0xeac26687870ece)) (q (w 0x268a0bdc0d5096a 0xa6407c8e0f0fda 0xace3c586c10e6a 0xc0aa817b0191) (w 0x146632b88d882f7 0xc843c586c11346 0x12d407d884317aa 0x3ee177829102fe))) (q (q (w 0x5a434ec30b0729 0x1fb614c80d5096a 0xacc4d186790995 0x237c3f686690d4a) (w 0x194c4b285ad0cae 0xa4407d8b79122a 0x324177837d096a 0xc06a85b102aa)) (q (w 0xacc6fa40fb82f6 0xdf4148862502f7 0x1e044df81550192 0x28e43fe89f10f4e) (w 0x35407d852f0996 0x3c6a07dc003096a 0xb4a159c29102fe 0x3e47a582a31766))))) (q (q (q (q (w 0x195c47086798532 0x1a9606a82ef1232 0x2e0c30080530b91 0x19a425a82b31076) (w 0x383a159c29102fe 0xa8c7a5830b16e2 0x35414882b301f2 0x383a159c1270006)) (q (w 0x2a8e7a5830b1762 0xbbc35286570565 0xc07d81550192 0x237c5bc88d88567) (w 0x3e455182148d4b 0x195c09386a515a7 0x55406482ef0566 0xace00180d501f6))) (q (q (w 0x195c6fa81270cf1 0x24fa33cc0d505de 0x19e4328896f16f2 0x32417780030566) (w 0x189207dc0fb02aa 0x1e9c3c089bf0522 0x132c51c87fd13e2 0x5ec25a80d50a5e)) (q (w 0x35407d852f0996 0x3241be8003096a 0x2ecc4d140fb82aa 0x1b0475488eb1c1e) (w 0x5ee177878b0e6a 0x3e40c0817315fd 0x195c47585cb0532 0x13341d28bd90756)))) (q (q (q (w 0x12d45bc893d02f6 0x249c0aa80c905de 0x5ee00180d501f6 0x20ba159c3fd05b1) (w 0x14c40b6885319ea 0x35444780f916ce 0x5ec4b6856b1be2 0x55406482ef0006)) (q (w 0x3ec0aa8f5b01f6 0xf7c1ee8dfc8193 0x5561e88b8c81f7 0xac474280230999) (w 0x2a020bdca2713e2 0x133426580010a5a 0x2b2000c9f102f6 0x14ac265417b813a))) (q (q (w 0xac418981948a57 0x3bfc2654313855e 0x289c4f88315099a 0x13b401183b68c4b) (w 0xc5415884cd0996 0x1ccc51389f1151e 0xa6425a82d30e5a 0xede6b0899c8047)) (q (w 0x45233cc18f1bc9 0x3dc36d878f1d92 0x1b1e363815a9503 0x15bc1aa8625157d) (w 0x189614c84b50ae2 0x2cc62a185531005 0x2c525b1c4751005 0x32725b7c1c107be)))))) (q (q (q (q (q (w 0xd3c74c4b8d8532 0x15bc1aa8022869f 0x200c6fd8a288047 0x42c6b6850d0af6) (w 0x2ec62ab888b1e82 0x25ac06484e50982 0x268a5dfc16f1dd6 0xedc1bf87970d82)) (q (w 0x2f6607c8299133a 0x3245efc2e306c1 0x30ee5df89031116 0x355c694c16110a1) (w 0x1304593882d1ac3 0x2c9e4b5856509ca 0xa3c554c34d1551 0x1b044168e0f1346))) (q (q (w 0x21443c581610e6a 0x2c9c29185570996 0x2c9e4b580d5096a 0xc9617e82250649) (w 0x268c5058249026a 0x1e5c39a86c105aa 0x2c9c4ce8b67076e 0x30ec474829901f2)) (q (w 0xc06a80c90cea 0x2f7a09acbbf1206 0x3ad44c942499116 0x30ee44585650ad6) (w 0x5b41a68ebd0721 0x214419e8c3b076e 0x23a414c80f902ca 0x2efc48181350492)))) (q (q (q (w 0x8a09ac0c90006 0x92607c80238c4a 0x238a312c0d50005 0x3a0c7514bbf8cae) (w 0x35be08a806502c6 0x132c567852319b9 0x3a826c8c9f1099a 0x215c2a18629012e)) (q (w 0xa4c6a0863f015a 0x121c02c8065102e 0x139c6a684070816 0x1d8c5408d6f01e6) (w 0x49c46f8d910db6 0x4d425a8bbf0cae 0x15c42b286250192 0x3cfa273c3fd0ade))) (q (q (w 0x27c460f84cd02c6 0x12d46da8b7d0f1e 0x192c2d683129503 0x1abc37986fb0386) (w 0x29143b3840b00c2 0x1e2c3c087870d82 0x49a0e1cd4d099a 0x3dc0e143138cae)) (q (w 0x139c1eb8a8101e6 0x19d400181d9096a 0x32409a83130c4a 0xc124856f0ae2) (w 0x4d418986250cea 0x58c41d41c38192 0x1bee5ec8de089cf 0x13a43c786571b21))))) (q (q (q (q (w 0x70c5ec86fb07ae 0x32400184b507fa 0xf3a0e1c625026a 0x7cc0fa8af510ae) (w 0x12ac5018ca50832 0x2a062b284c88df7 0x108c6bf81f50c7d 0x1e3c4f884cd074a)) (q (w 0x1bec1e88a8109d2 0x1a9446c84ab0a0e 0x13046f085d111be 0x1a9632b84b509ca) (w 0x70c352824917b1 0xc4c31286750006 0x70e0b780c9026a 0x9264f889a10fcd))) (q (q (w 0xeac25a8db50f1e 0x70c6fa43138b5a 0x18043c24625826a 0x92468587630f86) (w 0x92625a85ad0756 0x383a3c2ca1d055d 0x1bac1518f4b06fe 0x49c4d38507127e)) (q (w 0x2f642b280d5058e 0x25bc07c816310aa 0x1894328837f82de 0x4d406480030386) (w 0x70e0be8af48193 0x282a312c9cd071d 0x1b0416a811503fa 0x13ac3cb87350dc2)))) (q (q (q (w 0x3e414c80d5096a 0x1f9e328885483fb 0x2ae45dfcf01071d 0xcf43288893183f) (w 0x7f42b587e70ea2 0x195c41d47e782ca 0x307c6e988609a17 0x148c3454d6f81de)) (q (w 0xcf46b78b671b47 0x15ac06a81651a16 0x35be32b88d29a17 0x1f9c6fa87e71a16) (w 0x1b0450d89a29a17 0x2d9c27585230f2e 0x35425a856b1ba7 0x35425a8dd29bab))) (q (q (w 0x19446ea89069ba7 0x342c1778d3711a6 0xc2c5cd4ddf8cae 0x58436088251346) (w 0x21e406a84cb0f16 0x26947348aaa9bf7 0x16b4555c3b31352 0x85469c871f144e)) (q (w 0x14e4345830b1346 0x12d44248dfb0a46 0x49c07c829901aa 0xe5229cc56f058e) (w 0x37ee7818bbf977e 0x307a6ffc50710da 0x37fc43c8539067a 0x2a8c15145398cce))))))) (q (q (q (q (q (q (w 0x3e406a85390492 0x92616381270006 0x2a8e6c08a1d0545 0x92447c8b7911e6) (w 0xc0fe8ddf01aa 0x32620fec2c7024e 0x9265bc893f10da 0x49c00180d51546)) (q (w 0x7f46bc8751058e 0x2efa0fec0031bbe 0x2de449b82a30616 0x7f447e89651102) (w 0xc6ef82c7024e 0x195c43041fd8ca6 0x35bc0fe8dfb1547 0xec455541fd83fa))) (q (q (w 0x268c69c871f144e 0x15bc14c80d5096a 0x154c2a18e9c9557 0x141c6e985650b4a) (w 0x3546d18d80977f 0x2efc47982a30616 0x23bc6ef88f91a6e 0x7f417782e711a6)) (q (w 0x7f417787570006 0xa8e522824283fb 0xac469e871f0766 0xa640c485ad1c3a) (w 0x26be0c389ae8eaf 0x2df25b7c0fd16dd 0xeac51747858f0a 0xcf46b44b7d8312)))) (q (q (q (w 0x28b651684ca983f 0x50a64cc9cd02b5 0x2e9c4704d398062 0xa8a6efc6570a7e) (w 0x16f43df87b50e0e 0xa8e14c85ad0312 0x272a6ffcba71825 0x2d6c4e64e0d8b62)) (q (w 0x22da70ace7d071e 0x30dc59f4e1988a2 0x20e270dc53f10c2 0x3e46e94e3d82ca) (w 0x1902728c56b1c8b 0x12bc7564e53895e 0x5b440a85e1052a 0x36e435c864b117a))) (q (q (w 0x28ca35cc0f90372 0x1332734cb7d0c96 0x289c51c80410762 0x282a020ca0b0e4e) (w 0x1cb47a58a270312 0x35407c8e0f1ce7 0x6245be80409ceb 0xa6407c80d5096a)) (q (w 0x1b840ee81148083 0x5cc6dc87971416 0x12d407c8299133a 0x397c4ce4b7d81aa) (w 0x4541cf86d89cf3 0x282c0c181dd0e26 0x5cc1ac835b05aa 0x3e414c8e751e96))))) (q (q (q (q (w 0x39a21cfc0d5096a 0x2df2734c1890756 0x25943ab839f873e 0x2df609380d511be) (w 0x39f606a87570081 0x16a466c85431b25 0x24da6c9cb810b4a 0x1d5e73488d90eae)) (q (w 0x12d42748d910f1d 0x364646c83d701aa 0x3642741ce5f1b69 0x35326c8c127073e) (w 0x2f0c6c885710ade 0x1a474180f701e6 0x1d0a6c8c8d907ae 0xe646a64e858a86))) (q (q (w 0x6e407c89ea9a9b 0x3a2e46388b5117a 0x19d455e89cb1cb1 0x3a460348e829cb3) (w 0x231c45a8ceb1179 0x39440b28e1a9d33 0xcec6c44e1b8cae 0x3a7e5d385c70b92)) (q (w 0x377a750c8e10c1a 0x23643ab83d7166a 0x394447188971c36 0x194c0fe84b501aa) (w 0x1f1c35c47578cae 0x12d446388b501f2 0xcdc6ff46b98ad6 0x194c35c87c785d6)))) (q (q (q (w 0x1ae63ab81fd0cae 0xbac19b8a3d1825 0x1ae459ac89510b2 0x39f235cc1fd0eae) (w 0x1d5e1cf8e450ade 0x28e415a8a1d0995 0x16f43df87bd0d82 0x6242d6874f0c02)) (q (w 0x12d43ab88e311c2 0x3bc23abc0d5024e 0x2e0466c8d930af6 0x35425a8d90943b) (w 0x28726c8c127073e 0xe7c4718d910a0e 0x194c5be87570b62 0x1d5e35c8657024e))) (q (q (w 0x2e0466c8e850d15 0x2aac44f830b0a0e 0x3e46e985ad0626 0x199466c87428627) (w 0x28f444f85530a86 0x5cc18587850d16 0xa6418988a7042a 0x229444b88a901f2)) (q (w 0x7f406a875710b2 0x1ae432b81270ca6 0xbac19b8c128627 0x33644eb85a48eaf) (w 0x275e2838b811196 0x1d5c46188c51d16 0x287632b8653096a 0x230c17583371479)))))) (q (q (q (q (q (w 0xbac4eb4a3d90f2 0x396474c4aab96f2 0x28f45558e8d096a 0x195c3298a1d0b62) (w 0x2cd418986b903fa 0x1b5a189c1fd0626 0x62450587271472 0x12d4722865112f6)) (q (w 0x1eec3f446b981aa 0x1b5e3c587870d82 0x282c0d9818306bd 0x5cc16a82d3042a) (w 0x3e414c81271e96 0x1fc21afc0d5058e 0x16c41af431d863a 0x1f1c468435f8d72))) (q (q (w 0x195c45988ed06be 0xd7e18981fd0ca2 0x1ae617582e51169 0x3e414c8e7305a9) (w 0x2de4748893e943b 0x33c50e88d105d6 0x6e460f80f910aa 0x37dc495896f11da)) (q (w 0xc4c25a86510cae 0x1944459435f86be 0x7f4189835f147b 0x268430087e88627) (w 0x1e5c3c7868f0d82 0x12d45b384eb0a46 0x5cc02d8e5686bf 0xad2555c0d51cf2)))) (q (q (q (w 0x267418587970d82 0x1fa21afc18906be 0x287243dc2b510f6 0x6e470c8a1d81aa) (w 0x195c47e88d3166b 0xc4c44c88ef0ca6 0x313450541fd83fa 0x1b6438f872d022a)) (q (w 0x239414c8e7f0e72 0x17ec17782e51156 0x1a7a189c0d50bf2 0x201427585e1059e) (w 0x1892167c78f0f86 0xbac15e8237110a 0x35ac46483370d12 0x17ec25a856b059e))) (q (q (w 0x19444c685f90bee 0x195c472865312fa 0x132c0f589388c4b 0xb3c3c085df0aca) (w 0x35ac06b8e7f0f86 0x17dc2fd84b50532 0xcdc70a41eb8bf2 0x7ac46482eb059f)) (q (w 0x18944b38c1f109e 0x195c4c6897d11ca 0x221447f86510ca6 0x18a42f341eb83fa) (w 0x177e4d782b083fb 0x27c450585b70999 0x26743cb878f0d82 0x16de06a84b501f2))))) (q (q (q (q (w 0x11bc36886cf0129 0x14945058001044a 0x6fc2ec878f0f26 0x5cc0b6859905fa) (w 0x36e41db899d16ce 0xa6407c821516de 0x606a856b096a 0x1062db856f0081)) (q (w 0x25646f850711b1 0x269408a84031a2d 0x13343c587810dc2 0x141c44f42258756) (w 0x11be2f585e9114a 0x282a292caf70229 0x3e450e817303be 0xcec0d741df81aa))) (q (q (w 0x1a24259838c8c4b 0x12ce0c68678871b 0x104e30682910825 0x3944463867b0ead) (w 0x195c32988e31bee 0x231c02088a88cf3 0x24da020c2eb05de 0x1043338507044a)) (q (w 0x259460f884d019e 0x37dc47180f90cf2 0x49c32981eb096a 0x2292020c5b10cae) (w 0x16dc72885650992 0x22cc44b8895113e 0x195c32882eb05de 0x1d5c7288894844b)))) (q (q (q (w 0x195c32888b3112e 0x38f442e8ab88cf3 0x19ec3abc2910d9f 0x8942d886791a16) (w 0x7ac02085e90bd6 0x14e4124896e8cf3 0x199c23785e90b6e 0x14e679388c28493)) (q (w 0x11bc04a82490cf6 0x17ac11286670cf2 0x19440f580410bd2 0x3a3446340418cae) (w 0x195c4718df71ca2 0xe7c45442258ca6 0x92617582ef118e 0x924237cb79140d))) (q (q (w 0x238c4b8822512ca 0x49c32984c11bee 0x195c75042258cae 0x3a7a124c2ef05d6) (w 0x9240ef88c51396 0xbac32b81270cea 0x35ac6e3424985de 0xb5434985d90ba6)) (q (w 0xa646e98f4b1c1e 0x225c44a80f901aa 0xbac17782491166 0x195c0938651096a) (w 0x77c7504249844a 0x77e0ec8127054a 0x1f1c46283050a71 0x195c2f681df03b2))))))))) (q (q (q (q (q (q (q (q (w 0x2b4a0efc249044a 0x104c503422581aa 0x225c47083058cce 0x195c09384c1044a) (w 0x7ac02081df0492 0x229c7468894844b 0xc1433d88c48827 0x77c11284c10826)) (q (w 0x1060f580410492 0x22dc5df8dd511f1 0x17ac479889913ce 0x194448381eb0bd2) (w 0x234c07c865311fa 0x77e33286570082 0x8960ec845105e1 0x23e43c28bbf11e5))) (q (q (w 0x35414c8dd502e6 0x89444c82ed116e 0x1944483812703be 0x234c07c865311fa) (w 0x2cd20b9c6570082 0x234c32988fd024e 0x22da0efc6570082 0x2de422888f90fce)) (q (w 0x23f40f585e911e6 0x5cc32b88d30ca6 0x89602081df1132 0xa6400085d71b71) (w 0x62b580f9096a 0x83c03c807110d1 0x100447c8001116e 0x23ec50383fd16f2)))) (q (q (q (w 0x5cc0ef8899044a 0x10448388fd11a6 0x19443298657024e 0xc4a000c1eb0982) (w 0xb9446488e501f2 0x2322020c4b505d6 0x22ac33d82910fda 0x23942fc85fb0bd6)) (q (w 0x345a0b9c8ff0cae 0x1cb43c782d50bb2 0x3e425a82991ad6 0x77c74688c883bf) (w 0x195c472817312e6 0x23fc329897d0082 0x7ac00085fb0bf2 0x106314863e8003))) (q (q (w 0x20fa04fc09f0431 0x30320b9c60d10be 0xe46c483c90676 0x77e30685c70b92) (w 0x172a0f5c88b16b9 0x172a107c5c71d1e 0xf22112c3c1034e 0x17242e381a7181a)) (q (w 0xff42f789770c1a 0xc1619d89cc8493 0x7bc2e584cf0d15 0x390c12141ef8722) (w 0x1cc44d0870313aa 0xa640c485ad0e5a 0xf065d389768627 0x222c4e644018bd6))))) (q (q (q (q (w 0xc2408f8d288827 0xe1c5cc8295105a 0x2fa43f444cf9116 0x289c4f889a10996) (w 0x133c1b483908ba7 0x76415284cf85ea 0xda447446798002 0x261c1c7834d1cea)) (q (w 0x433c867b9246 0x1a4e2b58b268cf3 0x1e3c1a689f103dd 0x16dc4ce83b712ee) (w 0x23a407c82990d26 0x261c09a84b505c6 0x39e402c868c83df 0x35407c86930b6e))) (q (q (w 0x23a21dbc987026a 0x222c0f783b706c2 0x59442843618002 0x1e165938c3b0d1b) (w 0xd843e3c6591325 0x44c08679115e 0xf9c2858d4e8cf3 0x323c4018689149e)) (q (w 0x35b23f3c54b10be 0x1fb62b287e98a46 0x30dc41fc1611059 0x139426087e710a2) (w 0x1f9e00085b11116 0x24ec3f380010781 0x433c88cd1302 0x6ac5ad8c6e8cf3)))) (q (q (q (w 0x47a847e7986a 0x76461482f490d3 0x5845f04ad3866e 0xcec4e68ad30726) (w 0xcf4428888b0656 0x852569c0010cf2 0xb8c47486930b6e 0x4d64c381351246)) (q (w 0x22bc09a83b70b71 0x233432c899315a6 0x260433c830b066e 0x133c33d42158002) (w 0x133e00081d9119a 0x5b42dbc86b1059 0x19ee0dc8a1c8cf3 0x1c44416826f03c1))) (q (q (w 0xb0c3578b7f0302 0x261c06180d31e56 0x247a137c88b1246 0xd341ad826f1b46) (w 0x27542f182d707be 0x192c14f82a10e6a 0x36e43cb87930dfe 0x425a899d1872)) (q (w 0x3caa137c1b901f2 0x1782349c4c11cd6 0x1cd452282d70d2a 0x132a2f0c78b0f02) (w 0x13042d685e10fd2 0x6e407c84b509ca 0xf042b5896b0aca 0x15942b5896b0d26)))))) (q (q (q (q (q (w 0x420084e504de 0x2e9c3f3426f899e 0xb7448981d90783 0x133c000826f11d2) (w 0x78c02c841a84df 0xe940c083d10932 0x131c16185e3105a 0x1e0432589d502da)) (q (w 0x30e46dc87930dfe 0x142c07c81b9133a 0x293c474880312d6 0x30c7958c2f0a96) (w 0x100425a84e50982 0x278434484590a46 0x23a44f08523123e 0x9fc5fe44998cba))) (q (q (w 0x3cac1b883910462 0x1e02118c6891116 0x142e265878b1c02 0x8c4285861f18f5) (w 0x100425a84990aca 0x6e407c89e10a46 0x9bc4c9865d11d2 0x23a2137c001099e)) (q (w 0x3d54466440197be 0x9bc457867506c2 0x1e1472243618002 0x133e1748a168933) (w 0x2f7c4748499119a 0x9bc45783611326 0x449d80011116 0xd7c555426f842a)))) (q (q (q (w 0x28e42958a7886bf 0xec438f8727134a 0x62451982b50766 0x380a1b0c4b50b5a) (w 0x12b466a450b8956 0x584343882d0c32 0x1c9c51c84cb0a46 0xe241b08977063a)) (q (w 0xd7c07780f7178a 0x23a419d893b096a 0x9040b2896b0cf6 0xc2c466888b17a6) (w 0x214455e89871246 0x142a1afc337067a 0x222c2f589771732 0x1a140c4874e86c3))) (q (q (w 0x2e642858d6d12ee 0x222c25a84e50982 0x159419b88cd0656 0x5944b5836106be) (w 0xcdc19e8abd10a2 0x24ec10a826f0656 0x4d44f442158002 0xcdc466833b0616)) (q (w 0xcac000888b140a 0x264c24c85b4826b 0x419b88cd026a 0x9bc10a88af026b) (w 0x443ba42158002 0x126c137c0150016 0x282c78f89a286bf 0x17bc73443618dde))))) (q (q (q (q (w 0x25dc0ec81de8a57 0x233406a84b50a56 0x4260821507fa 0x14ae2c28d4a83bf) (w 0x409a81ef076d 0x23340ef88af0802 0x314209ac0011116 0x27c44d08abb0a46)) (q (w 0x16a44b541df8756 0x267424385970aca 0x77c3b1878f133e 0x12d41d58a190186) (w 0x139426083fd0a1a 0x3caa0efc0f900d2 0x13041fe8e7902e6 0x16ca0b9c0f900d2))) (q (q (w 0x206c2d285a90a86 0x5cc2b2856b12d6 0xff428681df12ee 0x4d419b84e50982) (w 0xf020b9c2150002 0x5cc47482dd1226 0x85426081d90492 0x5ce0008135066e)) (q (w 0x5cc45788690269 0x5944b541358002 0x16d20efc85102e7 0x261c32c89810cf6) (w 0x23a20f7c8cd1246 0x7bc4578bdf0932 0x3a0a0f7c88b119a 0x3e432c89810462)))) (q (q (q (w 0x7bc19b8069096a 0x8c426788ae8463 0x264c0f7865d11d2 0x4d609a82150002) (w 0x19020f7c3e703f9 0x448141fd8526 0x125c0204001826a 0x4d630986408083)) (q (w 0x25aa10ac16f0001 0x432982150d92 0x9261ba82188463 0x25da1dbc6531275) (w 0x58c42443c18ca6 0x12662b28d6c8803 0x5bc4b5842709d2 0xe941d983b10a46))) (q (q (w 0x1b7c51c84cd0996 0xad438f8727134a 0x12d427284c101aa 0x449185d10cea) (w 0xa045af44278312 0x194c21388cc899f 0x8c611883c10616 0xeda1e0c1631085)) (q (w 0xbc45bc42318462 0x19441be893f12de 0xede00082150cae 0x1b043dd8e610e79) (w 0x28b43c58787053a 0x28cc1d883b30996 0x35425a81890b5a 0xc4c70b44278bd6))))))) (q (q (q (q (q (q (w 0x238a2d9c3550bd6 0x28b436b82990bd6 0x148c06a81890996 0x1786344868b0c02) (w 0xc5430cc9ed1c2d 0x23843cc829906aa 0x85434585e112e2 0x8c400084b50cae)) (q (w 0xdf461f4315876e 0x14e22f0c6570002 0x195c2f0c5e105e2 0x41be83b7062a) (w 0xede2f58ec0862b 0x1d3c39286010f76 0x18da349c189056a 0x19444c246c98c62))) (q (q (w 0x9b438181e08daf 0x2dbc1568d750e4a 0xa640dc831301b2 0x19444c688ed0d26) (w 0x6240938001096a 0x1b5c328897b0bd6 0x19ec47040d98616 0x39d2189c97112e6)) (q (w 0x44be88e306aa 0x35434946d7824e 0x36418984b50dae 0xc2c1188657024e) (w 0x178446840d9862a 0xdf406c86570ca2 0x31ac5a240d98002 0xc3414e86af15ba)))) (q (q (q (w 0x1b0415a8e8115fe 0x1a3c30083b70f7e 0xecc33a84270a46 0x1e3c01e85ad1466) (w 0x42e987010312 0x248c4c385eb096a 0xdcc679403d81aa 0x37ac3bd821b03c2)) (q (w 0x6240778e4f0fae 0x12644ce430d8bd6 0x139426082f9061a 0x222c491837d0cea) (w 0x28cc1d883b30002 0xedc2f585ad096a 0x132c29188cd0312 0x269438187bb1472))) (q (q (w 0xad438f87250e4e 0x25ac1858189096a 0x8c44c0803d042a 0x35406c88cd12ee) (w 0x23a201ec0d9119a 0x23344c0803d0cf6 0x8c406c89871246 0x18346c58ba6807b)) (q (w 0x55201ec03d01b3 0x195c17842318362 0x41be8b79061b 0xc4c10a88a48627) (w 0xf601e88af113e 0x1a6c34b835116e5 0xc561ba8ec28627 0x12d42f780d51cd1))))) (q (q (q (q (w 0x261414c824286a3 0xf21bac18911da 0xe7c4bd442786a2 0x109c4b988e10ca2) (w 0x3a2a1cfc657024e 0xe7c46286570ca6 0x36401e83fd096a 0x109e0b18836873f)) (q (w 0x432b86eb112d 0x126644d88ab112a 0xe7c24c80d9114d 0x3644bb439f807a) (w 0xe7c46688af06a2 0x155c66e403d807a 0x5e42bd874286a3 0xe7e2ab89a71702))) (q (q (w 0x10a24ac4951a59 0x60c15640438e0e 0x289c58682ae8933 0xe143a28747137e) (w 0x17862f58a8c8ba7 0x1aaa33dc39d1259 0xa8405c43998732 0x1a4e5758bfc8173)) (q (w 0x3612029c17d00a5 0xe6c70946ab8a76 0x1bae1cd8e7a8daf 0x3ea02ac2e900a9) (w 0x6fc12240fb8736 0xa8e2f582a2848b 0x360a39ec35919b5 0x624121474f8bd2)))) (q (q (q (w 0x1dee33d8db68487 0xafa3c2c3431525 0x199a3ccc34301ce 0x17a46cb47e78a06) (w 0x2e625e80b88fd3 0x1a82434c3ab12d1 0x1a46ce46a1867a 0x25a63c586e1125b)) (q (w 0x21524d3c3d10831 0x25bc0008a4f02c6 0xf4328800102de 0x58c527883693db) (w 0x285e0b788de940b 0x152c24a881b1de1 0x427383430aae 0x2de43068d76892b))) (q (q (w 0x237c04a84949037 0x81224ac8d9042a 0x132c0b1899d0a2a 0x1ccc4f88f11151e) (w 0x17ac16b813d0e5a 0x25944b389630372 0x3e47a78355096a 0x8160b1884c827b)) (q (w 0x1ccc5478a811339 0x8140dc8a1d85ae 0x3e40008355149e 0x4f60008675027a) (w 0x3d3c0b185c11091 0x4f440d800101f2 0x4f624a81270ca6 0x152c64a8f4104dd)))))) (q (q (q (q (q (w 0x3d3c49988430f36 0x4f40b1800101f2 0x168209ec001092a 0x4f224ac57b0a86) (w 0x4f601e89ed0cae 0x2294283839f084d 0x195c44b80f91e9e 0x27b409e889f0002)) (q (w 0x5bc32b88de827b 0x2b3c5e1439f8002 0xefc273479b87fa 0x238c1eb85ed0f36) (w 0x12d41cf86570ca6 0x25f21cfc0690002 0x1334375879b8ca6 0x26a44d28be31a2e))) (q (q (w 0x1b6c36c856f13e2 0x3e44968ceb1cf2 0x12d4034839f06aa 0x5bc452439f8002) (w 0x2375c001073e 0x4f4375839f140a 0x234209ec03d13da 0x1944000898d06fe)) (q (w 0x18c431f437f9bea 0x854352439f892e 0x17e43b646a5827a 0x383c01187350bf6) (w 0xd5425a829917b2 0x3e47a782c7024e 0x230c4eb88bc8047 0x19d407c8f4f0046)))) (q (q (q (w 0x1bae1bf86a50002 0xbb449f8b791e6d 0x4f400086eb0ca2 0x1ecc6e18df88edb) (w 0x1e144cc854b079e 0x3b9c26084010686 0x3d3c1768b7910f2 0x1e166dd80f90002)) (q (w 0x1e144998a4f0781 0x1db400080f91e9e 0x1a9609e86eb0d4a 0x100c375cc550191) (w 0x1e1c4d287bb1a2e 0xeac7138a190f02 0x3782201c0f9096a 0x4064876d8bd2))) (q (q (w 0x7f625881fc8f0b 0x1e1432b8a0711c1 0x23923c2c3fd0982 0x13323c2c7850cae) (w 0x3e425a8e83080a 0x232400189751242 0x12d433a87850046 0x1a941bf800107fa)) (q (w 0x13941594023827a 0x1db2159c2ed0982 0x1eec37580010806 0x12d41d58e270f0e) (w 0xacc5278cc30002 0x1a941fe80230282 0x8e2608001027a 0x4f652287030485))))) (q (q (q (q (w 0x3c8a159c0fb0bc5 0x8544b544038102 0x3baa375c0230d4b 0x427284c11762) (w 0x3bba011c0230dd6 0xd9c76e46eb8af6 0x1e1656480008edb 0x25d61b98bb91e2d)) (q (w 0x303431b862b14f9 0x171c0d383c9094a 0x178a4ccc60d0b92 0x61c15849ed98fe) (w 0x28661ef84f0940b 0x3bc2516c58319ad 0x215253ccc01163a 0x2a36067883b163a))) (q (q (w 0x2a3c07d856f09d5 0xb5c39687331e22 0x1e560dc85eb0f2a 0x12d44b1865312ca) (w 0x2e9c000835512ce 0x31c07c83431557 0x3cb4452896f01a6 0x2b261fe8215012a)) (q (w 0x2d1c1a18a8d1e59 0x33fc3258b1495a7 0x195c5644af781f2 0x108a564c023007a) (w 0x18540d5802b0072 0x125c5d386890586 0x30c64a854b14f2 0x152e0008a8d0686)))) (q (q (q (w 0x3e41a18aab11bd 0x25bc46f80d3018e 0x195c2a58f2d114a 0x152e0118ac9007a) (w 0x258c4b281b913d5 0x24cc25a8ba70ca6 0x229446f834301f2 0xf432b82151e5a)) (q (w 0x85635280230a96 0x8522a5c0cf1069 0xbdc48946a58ca2 0xb0c62c865d0356) (w 0x41be8f2b0686 0x85401180c3007a 0x8c79585c10d4a 0x3b5210ac6a5007a))) (q (q (w 0x18b4445869303ee 0x2f6c16141f78abe 0x2d5a2afc5570686 0xf42af85c18cae) (w 0x1a9601180c3042a 0x21324f5c0cf106d 0x3e4427884b0f2a 0x12d406980cf018e)) (q (w 0x3ccc1aa89eb0ca6 0x8c061855f0d4a 0x1a9601e8001042a 0xb5a2e0c3bf0b81) (w 0x12742d347958e5e 0x6e42f68bb6909f 0x29e44cc884c94f3 0x33c07c881b15f2)))))))) (q (q (q (q (q (q (w 0xd542a584b50982 0xefc79989eb0002 0xf410a80230b82 0x157a2a5c6510d4a) (w 0xf410a80230186 0x170625286ea807b 0x152c011803d1e55 0x1a9637585a6807b)) (q (w 0x3cac06a83bf1199 0xf42a582150046 0x3b1458e8000807b 0x3b341bf86570046) (w 0x17a449042158046 0xdfe01e88c90006 0xfec6bf8005079d 0x3b7c2d08479175e))) (q (q (w 0x130425586fb0c26 0xcc47068abd0aae 0x141c5bc8d690d0e 0x155c33a84e50ca6) (w 0x8c06a885d157a 0x3b5a198c215007a 0x35419888bd06fe 0x272c34343318046)) (q (w 0x2af42d885570cea 0x8c10a80d50662 0x30c32b8a36842b 0xf410a802305da) (w 0xbb456986668663 0x432880230186 0xcc4163803d042a 0x2de42e180228663)))) (q (q (q (w 0xf4198821505da 0xefe067884c86ff 0x6041df80b31401 0x195c52782c116ae) (w 0x13040a080230186 0xbb4198865316f2 0x2ce1bf803d042a 0x2cc46680d50045)) (q (w 0x316477481f6842b 0x2c741a189930d16 0x8c16f8f2b11d2 0x25ac01e80011116) (w 0x3caa000c2150166 0x2cc01180c3146a 0x1e12000c2150002 0x610a80010166))) (q (q (w 0x1692011c56b1e69 0x35f201ec5430af6 0x2ce0e1860d0aae 0x9e20e1ca7d0d15) (w 0x268443d41f78a9e 0x23a210ac189144e 0x232a16fc6610ca6 0x153c2d585a510de)) (q (w 0x83c01a822e8663 0x83e1de8a6b0a02 0xdfe3068d8b1421 0x35421dfc2e50fcd) (w 0x18ac31f454b8aba 0x1e1614a8e868b87 0x25ac5c086eb0b49 0x15743bb481b8a02))))) (q (q (q (q (w 0x4c004800f106a 0x204072814a906b 0x5346ee80a690f7 0x2740af414d8242) (w 0x154c4a549998b0a 0x8dc0d749cb8a86 0x200a4f5c1f91c0e 0x862500c5470ab2)) (q (w 0x195c4b5425784ae 0xfd61fa85e6946b 0x28de2a785571089 0x170a119c2330431) (w 0x170e76e82930962 0xaba0a6c0810299 0x12f46f14a798536 0x2aae11889f8951b))) (q (q (w 0x2cb2564cdbd1872 0x153c2e14ad381be 0x20b442886531116 0x240a57cc1630ca6) (w 0x2be657c8aff8ca6 0x58c51b85c31089 0x2be447a88711042 0x407c811500ca)) (q (w 0x2e3457f45c385be 0x3e42e186d91352 0x73c1cb45c385be 0x21ec56987b3072f) (w 0xabc158830b0302 0x20944248a270aba 0x2e340b781630e5a 0x3e408a80590532)))) (q (q (q (w 0x2b4c1cb877895f3 0xac4185818110f6 0x2a321cbc55d055e 0x365461c84eb06b6) (w 0x3e41638127134a 0x2a3438f8396951b 0x23e440c856b1616 0xa640ec85d115f2)) (q (w 0xe5e07c811500b2 0x1941cb8ab71285 0x408a805d00c2 0x5544fc439781f2) (w 0x6c447c856b1b7a 0x26944df82d5171a 0x170c1cb86d91352 0x55616f829901f2))) (q (q (w 0x5541cbc6530f8d 0x108c1dc86ea82ab 0x20b428084ad0b46 0x194c51b894d1276) (w 0xee457c89428773 0x5bc0b181550002 0x3e40b5811500b2 0x1f1a0aac39705be)) (q (w 0x1b644d48397971a 0x194c16f80f902aa 0x26944df8ac882ab 0x2bfa1dcc56b01f2) (w 0x153c345415582aa 0x2b2639a8c748b87 0x2be600085c31299 0x378c0ae81170171)))))) (q (w 0xb542b289cd0136 0x1c7c39389a9151a 0xcec5e98e2d0482 0x1744445882d15f2) (w 0xa640ec82c7024e 0x174030806501f2 0x2e632980f9022a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,6235476935654773530676),(3,8412688192242479177875),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,51177306242105847302383458256748167174),(16,886396201694690895436865437737),(17,15827878425727624454165),(18,130868728892618215167950853),(19,62871669684270893469147278),(23,8154397711225463095432),(27,1031440876323504277),(30,139103322202328),(31,12618969110134265028615),(32,127007486189744),(33,15975497418159247663142),(41,106115221553317),(42,7121258456904046452884),(69,8117414164280441471109),(73,1035950524204638342),(74,9187455929888497270838),(79,837764099563708551),(89,9335092958720137961629),(90,1270064574820999191),(92,3122448731935633627886229915116660776768020500),(95,1117016417478754461),(96,118209647976595),(100,6235476935654773530689),(108,139103590318248),(109,207993875794555023565875363844),(125,262474421489161483201370275844),(127,25994340335139282386731012),(133,136354543108253),(145,999920078253432979),(147,1491011),(154,139102181236912),(155,1139528917520589001),(158,8621046651157975999391358970568708),(160,9187509989583680348329),(166,68007870329103000978653317),(170,76473081351171392139599892),(180,36875853429412795251048468),(185,16644833309),(186,1062975420973654229),(187,17114792038),(188,123709823844559),(189,936862533758886024),(191,101166882300067),(200,125907840344228),(201,10773348927599370633253),(202,10773348923201055662084),(203,6004316231099598000573751083728900),(209,828761848849604741),(212,810742502202318980),(213,1026915284316102788),(214,1026919682362613892),(215,1026919682631049348),(225,1139531664151920802),(226,1148554259522642124),(233,1035923583082487942),(234,1035927981128999046),(235,1035927981531652230),(237,6491138615640223706682639711019045),(239,16644833436),(244,29319919527918515348176916),(245,1139547058120097975),(247,127007486189734),(251,139103322153161),(254,129757472956561),(258,126454307012673),(259,1806001728584532012),(263,76473007712838081911881896),(266,1032518465439133596883513319444),(268,102266259734690),(274,125907571744901),(279,9335065929974743072916),(280,127001042673703),(281,851282595832701090),(289,7261835529744121302002566739337220),(290,108210298305266000844955695),(292,1148522920018280610),(293,1396146124410445839),(295,8117540287063462060180),(297,128452426897000134244352014),(298,16644571292),(299,860289795288826018),(303,1116984526607818884),(304,1117016417277452433),(311,981897982156275784),(314,32038895664264827462058000),(316,123709823819977),(324,869296994543485073),(331,1711436585126027349),(337,32644797613767974375989252),(339,314474552673922235021151223861),(340,125907571605637),(345,487301963811353673864738312059618219671556),(357,38388006895679902000422967),(359,1139516820946329762),(364,9187487472685860585656),(367,1892406),(383,1396149423549374502),(384,126941712344346214680379418),(386,1139516821416157346),(387,11363757346092111814709),(390,1121501872748134568),(393,63473212966837899587181743815665393708),(394,140200551743650),(398,51177427936563469212387985891740778502),(401,262462633392378466706752110620),(402,307041168638461097597651427356),(408,9335065929974742941748),(409,56494339979131811446129349467662991366),(419,9298023808193998979227),(421,1135011022027219100),(423,14905446628856175190060),(424,139103590686877),(431,8302016732800721944648),(432,960734561463297070718536450052),(434,1148524020670759074),(435,17114579119),(439,1720444882952806462),(441,105015642783906),(442,59488957033560726113674227072446570500),(445,262470492295739762522475110406),(447,1139536614571540648),(454,9334921799391558107298),(459,93700901645561572719239190),(460,30225949719762040749342724),(463,113812943798447),(464,887298196832829572),(465,896305396087570564),(468,107599010100150317097787465),(474,11953868503918762827780),(475,13134568225872583925796),(476,15238051006223510855735),(479,1121520016569147575),(480,109961632350273),(484,954875284611965060),(485,1026932878649892996),(486,1026937276696404100),(487,1026937276964839556),(496,12027736546106405347334),(497,14462706768234515324934),(502,65894390187793823386845316),(506,71939609626716073085943942),(507,1035941177416278150),(508,1035945575462789254),(509,1035945575865442438),(512,123155772080193),(513,9150409305613543809165),(521,136352395419820),(526,990912325082054796),(531,92369446248488),(532,15053020595190753755202),(534,923326993851793540),(536,11437445230550093021225),(537,932334193106534532),(539,38387195256937462955900969),(540,986377388634980484),(541,1860038328989442086),(542,119860593524899),(544,15385052987366054699085),(552,1139547607808778304),(562,12101532538946816909380),(563,13208337187768711651407),(567,9335174023513430982840),(569,4612122914324513988628),(586,1139534415481471184),(588,11363464594523139973161),(592,9150598490336890831049),(601,2150185501824428796423941451300870),(607,11363649242107861958661),(610,1139534415682314385),(612,136904298971337),(615,114360954527880),(617,1144044063160664238),(619,1031443625974988949),(627,100066027642934),(645,1139536614907257008),(652,136902620020790),(658,169876023050248),(661,1013428677307252886),(668,9187307310001282416692),(670,2150173130585465956269840052797468),(671,9334903781686459678748),(677,1139540462392582301),(687,76472970819332340091953300),(698,311992929976338370547801489474),(727,314474552489432276285918773270),(729,314467903544966811121101479977),(730,17114791990),(731,1148554257374871568),(732,16644890678),(735,115464222261428487545389103),(736,136354543165649),(737,139103322153148),(745,314465182133603519358027825172),(751,28320028710927873761723731219455199240286527176710),(752,13134545706772720951337),(766,38387896242242555199627319),(767,15237474523479968129046),(772,1639370194458083372),(773,1639378441399271468),(780,11400551742402673942569),(782,1135037413527748780),(786,76472970675221550867980420),(794,1144045712428351662),(801,13208422760010325221414),(807,1927607717301207090),(823,1720444883154198590),(825,257519336601526065335468851208),(828,1148554257374871649),(829,32039670540121858879045636),(838,16644276321),(841,9408654724793481052317),(846,106115221553213),(848,77077433585028865186873501),(849,257522056942897136030431387656),(850,1117016417411662028),(851,1769950938648330244),(852,1787965337157812228),(853,4612068857384486019092),(854,129659803073003585993244677),(855,1823994134176776196),(856,1842008532686258180),(857,869294795519344656),(858,15385147558008749203476),(859,4612100396326377136148),(860,1121502422502916148),(861,126033542186047456325828627),(862,562996686222671901),(863,1751958533056086060),(864,3547445),(865,136903694753975),(867,74961592098329422049026198),(868,129756332417199),(869,3318029),(870,3350797),(871,7121271973751181549620),(872,1769972931565568044),(873,126035017979635242799349786),(874,13208337187768711176199),(875,262474119257666047147497807878),(879,3514649),(880,3547417),(881,3186971),(882,3219739),(884,3350811),(885,136354543165644),(888,3252517),(890,3350821),(891,262474118076930293647676858374),(892,3252519),(893,626465669925704055467770585257),(894,3350823),(897,3481897),(899,3547433),(900,14352044320389790793794),(901,14499618272979467206722),(902,1783483730447679532),(903,140202833838225),(904,1819512527466643500),(905,1842030525603495980),(906,14942340130748496445506),(907,262472305868950137102397882384),(910,314473646274736963223181312038),(912,936843839980814476),(913,38386973855493776128655380),(916,139102180974737),(917,1531274456545517588),(919,3137847),(922,3547447),(923,125359158239381),(924,1878068121400131634),(925,120960776314901),(926,4685968444562810036279),(928,68916889244802979571605661),(929,981897982156013608),(934,3547457),(935,7261914757906635710466344683380773),(936,136902083592256),(937,3252551),(938,119688268305299409180672066),(939,7121271973750711787572),(941,959366236432547868),(942,3252585),(943,14020088513049668362285),(946,3449161),(947,3481929),(948,3514697),(950,9408979010358152020125),(951,3318111),(952,14610298737421724516418),(953,1026900988382969956),(954,900800198816596040),(955,954843394345042004),(956,864771401797632064),(957,3791296842547965798876687812898302277837701124),(961,1013431426018943123),(962,1139516821348786321),(964,1135037963283333292),(966,2924887),(968,12950091770787864870978),(970,1724912745834659862),(972,1139527816062607517),(973,16710983782),(974,12544240884268099321933),(975,311998672742776795077575876647),(976,1134987379439861884),(977,1143994578694602878),(980,3514721),(981,963850593599782998),(983,819735405523927094),(984,1035908187637710950),(985,1008886589873487968),(987,3121495),(988,3121509),(989,3481957),(992,2941225),(994,3449191),(995,16644890750),(999,68010231742057156204273716),(1004,274854729019115366590001463342),(1005,1783486482179801134),(1006,657604719426961424),(1009,1139531116745236680),(1010,1860053722890649650),(1011,136904298897592),(1012,13208364209366677250121),(1013,126034354072493372836585513),(1014,9150598488138067992669),(1015,1139534415280119956),(1016,51177427936563469212387987541813526534),(1017,1031448024021803144),(1019,10920927395334150496294),(1020,8412544059460069523593),(1024,3137877),(1025,136354073264332),(1032,16644571233),(1037,76473708689116731971018848),(1038,115759333124481663594061846),(1045,139103590686933),(1049,123709555400849),(1050,1139532212699037724),(1055,16644177949),(1056,1148541615004549255),(1063,1013431976714690705),(1067,139103322087600),(1069,139103590424733),(1071,139101979811997),(1073,123709488177287),(1075,824258248953725061),(1076,31133566511758590756855849),(1077,140200686092433),(1079,118761551700173),(1081,12544348973408069525524),(1083,1031442526463713481),(1085,8117526762517462917253),(1086,11437445226701466705942),(1087,15053034108739421585474),(1089,1031445275242733716),(1091,8486403092793753395252),(1092,1139534415078695060),(1094,1878069770868924493),(1096,1148556458747240655),(1102,983027757818548728225922727940),(1110,33551602663459632861003820),(1116,7674768869354344947848),(1117,1927609368179474524),(1125,1013432525396541492),(1130,8449581680390435315910),(1131,810733703222796349),(1139,15385134050510213890067),(1144,1013431976714764495),(1152,1013427027637223560),(1157,38386863152510234679238678),(1158,923334691171475592),(1159,120960574455877),(1161,103366442524805),(1163,8412562077158187901096),(1165,76472970675218802156044450),(1166,106115154485410),(1167,3468402264857574301716),(1168,136901278089268),(1170,136349240836228),(1172,257517825333530544712203034632),(1174,10330568534580795875348),(1189,981901280825409620),(1197,1026920227353051177),(1204,12581071311573361172500),(1210,67102135271651103778979985),(1215,7342691439533838475398),(1220,1387199398966370324),(1223,1013431976244936861),(1227,12618036868861838114889),(1228,1013423728363749521),(1229,1720444885033271358),(1230,1540282755446382614),(1231,12101519022650443767849),(1232,3416421),(1233,1387155418501275701),(1234,3383639),(1235,972891882211803207),(1236,3383607),(1237,3416445),(1238,1589839396126556220),(1239,421971238626495623837783361260723659489286),(1240,12544240884268099248157),(1241,2810137),(1242,12655038443398636167190),(1243,106115490054306),(1244,1540282755446104086),(1245,1396149973036736534),(1246,1531274456680013844),(1247,3383679),(1248,846776246285262988),(1249,1013428127551529110),(1250,972894630990479493),(1251,1387141674136125469),(1252,98966516015156),(1253,9335065932723455115348),(1254,106115691282594),(1255,13208364209916567396422),(1256,977380080823631924),(1257,977386677893398592),(1258,3481959),(1259,9335174021312796852276),(1260,1391648023146627120),(1261,9408695258289840373902),(1262,1400667318371532822),(1263,123709823844557),(1264,139102986444981),(1265,1544781406935744532),(1266,3121461),(1267,136903694655657),(1268,869295894964830370),(1269,71637267356225689452093606),(1270,11474343244840013709350),(1271,107598235323379625314820132),(1272,3416405),(1273,129756131041456),(1274,16980418756),(1275,3449173),(1276,115465033918161135642271766),(1277,1927609368179343420),(1278,1013428677710029001),(1279,13208364209366676987945),(1280,1139547059999383758),(1281,1013428676904665224),(1282,11363433067675876753413),(1283,139103590580424),(1284,123709823844553),(1285,1387155418165714980),(1286,139654687866966),(1287,16711139414),(1288,139103590645948),(1289,262470492037476332793191841836),(1290,959370087072440467),(1291,123157516656694),(1292,103366958029716177836752903),(1293,16980344893),(1294,5050877125078676908630568545337366),(1295,8458230325794783761826883509592132),(1296,314474552969101674194794111049),(1297,1139529467276009620),(1298,105015844151461),(1299,3416373),(1300,139101979771037),(1301,12581062299975925776413),(1302,1148541614534811849),(1303,25692699239112873404039188),(1304,2924885),(1305,257522057164249056065618214932),(1306,15033884768),(1307,1139534415614607388),(1308,3514709),(1309,869295894495002760),(1310,136900472979496),(1311,139102986403949),(1312,1121502422705283220),(1313,1400686560898859058),(1314,3383655),(1315,13171443699621292458022),(1316,139104194699472),(1317,9335065933273479381197),(1318,15384967400829514850324),(1319,139103321890973),(1320,1144045712428294318),(1321,130855844028613),(1322,1013428677374435525),(1323,314474552120465865215484370999),(1324,106115624272041),(1325,115465033918152339079282710),(1326,869295894495019144),(1327,4612235510911798231069),(1328,1607853794636169276),(1329,1391681012522254396),(1330,7969952819276588228756),(1331,11437553318590417354790),(1332,9371954918370892693659),(1333,125908377215140),(1334,972890232944361608),(1335,1387154318989631508),(1336,3449175),(1337,1261048029314711559),(1338,1724930340168548422),(1339,38387896201690914952200230),(1340,1387141674538803220),(1341,1711498158918287452),(1342,1139514621721690274),(1343,1387141674270367780),(1344,136904298799199),(1345,12618144956902162448454),(1346,12581147876616525348872),(1347,139102919516317),(1348,1396149973036736550),(1349,1139514621251829917),(1350,8376949633909195151582347344789508),(1351,3514711),(1352,4686022490505305563183),(1353,846777897163399315),(1354,89464348029142593159110694),(1355,1531278304836354068),(1356,7449976913),(1357,11812069457),(1358,1711437685778513980),(1359,869295895434510493),(1360,105565196656692),(1361,16711442486),(1362,105565330874422),(1363,15369609412),(1364,106114683756605),(1365,7748727289401961281181636551303190),(1366,1135037963283595468),(1367,117660629868630),(1368,1148524020201070754),(1369,3468379737511575330854),(1370,139650862661729),(1371,116561118240852),(1372,869295894964748445),(1373,12544240884268099321929),(1374,98966516178965),(1375,1873531533537984534),(1376,69217054268010726790176788),(1377,114860497212360430753120276),(1378,12101519016052702871593),(1379,999903583431532694),(1380,1400689311288639550),(1381,563000536660975669),(1382,869298644079460514),(1383,8412616117598292582454),(1384,14020088513049064480837),(1385,990909028627619987),(1386,32038895664264827462000656),(1387,1720480069539807342),(1388,990895284665163916),(1389,16644833345),(1390,2150190453584585897409895756611588),(1391,886458763938104537795170590758),(1392,38388006841633956350369812),(1393,37783433354950489835978772),(1394,1117023562760503398),(1395,12101532526851584983081),(1396,1400652473018236948),(1397,851279847053607069),(1398,15385147558010427047996),(1399,138551351017569),(1400,122060556427421),(1401,140202498285725),(1402,16980418724),(1403,31435871731117794966036518),(1405,13171443665532405186568),(1406,101167217877140),(1407,15503720512),(1408,1481731012152557588),(1409,15348159470078624301064),(1410,92368641007625),(1411,5172638445672789334601694935941277),(1412,105563586043968),(1413,12886179937),(1415,2793753),(1416,2810165),(1417,1265559329550417942),(1418,26297162157928486757777430),(1419,8302034753247350726857),(1420,1950105371452784676),(1421,15385147564608570695757),(1422,4685909891720541642807),(1423,9187442420738211446838),(1424,1265540635704983572),(1425,1396146124611698710),(1426,118761550749717),(1428,125908376912005),(1429,89464237222577360865640456),(1431,7674638263315883761806),(1432,1139547060267884750),(1433,117110270566547),(1435,2535603289261842402432283144724521),(1436,990912327162503316),(1437,122055791108238),(1438,15975159621249294188566),(1439,100065222598710),(1440,936857034120347781),(1441,15369609380),(1443,1121515616844816532),(1444,1787965339640979460),(1445,37783433282890147018801172),(1446,15973589168),(1447,10920940906132697063462),(1448,3210116308882675916853),(1449,124825649627337670324174870),(1450,869295895300292753),(1451,819740899793092629),(1452,1531292598621872157),(1454,1139516820946346146),(1456,16644177985),(1457,1117024113858846924),(1458,2810153),(1459,3468402264857574031380),(1460,869298643609600157),(1461,1026929028479910053),(1462,106115221594285),(1463,3800421137435417001991),(1464,869298094524989503),(1465,314470321470415540720478142508),(1466,1878047778421571637),(1467,1013428676904648840),(1468,136904298799288),(1469,38386604889075008240279605),(1473,37783433354946641343717405),(1474,1022632168259496368033604354070),(1475,69521204585161854402232454),(1476,14093884496541143916583),(1477,16979435581),(1478,11437553318590417379350),(1479,123709958062287),(1480,123709555400912),(1481,123709555400911),(1482,1013428677374484637),(1483,1013430327178879133),(1484,106115355779234),(1485,869298094524874897),(1486,8781474434586324025489),(1487,15237906878391454023718),(1488,104466222637213),(1489,846777897163235461),(1490,990895284665163924),(1491,16980418748),(1492,1035945576267300947),(1493,136903694753961),(1494,8117436686676624883860),(1495,130856984846512),(1497,106115220627517),(1498,1117003217700716560),(1501,936859235224002695),(1502,1031425481885515909),(1504,139103590449316),(1507,1013406682913538184),(1508,8117414159882394960005),(1509,13208332683068834390054),(1510,8781650092566125265041),(1511,15369609417),(1512,123709823844447),(1513,1139516821281816738),(1514,12544348966810663952413),(1515,1720444885033402430),(1518,314470019275912684101796749334),(1519,1139516820879122594),(1520,1116998822943662096),(1522,170428463505427),(1523,16644759606),(1525,106115690905654),(1526,869298094457921700),(1527,103374594950228149008785430),(1528,108202698242201285109932073),(1529,140201692881072),(1530,990910679572979869),(1531,1139529467276402889),(1532,136354408882380),(1533,1148540514217754688),(1535,11437229051169969717255),(1536,1144034165945630846),(1537,7674750854955835465861),(1538,140200686092464),(1539,65893984345899656180539525),(1540,6494033123002691993736),(1541,208924121587772),(1543,1711436584052031547),(1544,74961075566961964667256977),(1546,136353871487108),(1547,1720444884831576111),(1548,1031432078888337540),(1549,188022327394323),(1550,959372835784401053),(1552,1396146124343336982),(1553,51177813401382350662789591059287801872),(1554,139102516584605),(1555,1711436584052072507),(1556,16644497510),(1557,115465033918169381509677135),(1558,869298644079050780),(1560,13134568226422474448964),(1561,1116979029653635204),(1562,1139516820879220900),(1563,9334957830937624461457),(1564,15237433991081509568534),(1566,881516070503235683983752314957),(1568,12101532530700077023273),(1569,108312969494662),(1570,1531292598487629853),(1571,10920940888539839766533),(1572,1026940575633997924),(1573,10920940921525859852293),(1575,76170185763930494244798588),(1577,14093884496543492988990),(1578,1603340298196131908),(1579,1720444884026376251),(1580,16980025517),(1581,9150490380852599603345),(1582,113811265822860),(1583,127008023109777),(1584,936844939492442252),(1585,269902968788186869195566759980),(1586,124826276812127629019258942),(1587,76471494859125663271723153),(1588,14020462341507165143132),(1589,14905446628855839596585),(1590,981902380337037398),(1592,1711471770773463132),(1593,8412688192242478907524),(1595,1531292598890307652),(1596,9150557956290641444996),(1598,8412697195593711812805),(1600,99135754586070623149162501),(1601,1616826354777866278),(1602,89464348038150891455676424),(1603,106115624304785),(1604,13208332683068297371689),(1605,14094249317802137567326),(1606,14094388902452215398462),(1607,136354073288905),(1608,122408425186410819356295234),(1609,101717107875892),(1611,103366442524835),(1612,8191223658023996309654),(1613,106115490054289),(1614,11437553318590417354774),(1615,38385793119740276307787798),(1616,7859209291242790887558),(1617,972888033719361671),(1618,972891882211819653),(1619,68916741666351189388239046),(1620,2535563671855448907461402672087084),(1621,972894630655205523),(1622,1720444885033402462),(1623,136902083264576),(1624,8117490733720443977873),(1625,16980287693),(1626,1067478469435760772),(1627,114360954527884),(1628,7859141737249185743005),(1629,792713258406576263),(1630,38085074315869460290175015),(1631,117657408643158),(1632,32946918275626545650696196),(1634,11437445232199360462895),(1635,421967749342159459622661963987299036446724),(1636,936845489248256133),(1637,1531279404817883141),(1638,14020088513050138124341),(1639,1540287703248609299),(1640,7859218307238809895077),(1641,136903493492920),(1643,1013431976446255305),(1644,123709555335369),(1646,16980418780),(1647,1544804499364626494),(1648,32947139744644019507281964),(1649,125908041703600),(1650,1540298698834763798),(1651,139102986404013),(1652,855780146803818641),(1654,7674638263315883761800),(1655,15369412781),(1656,12618036868861838041110),(1658,869295894025183377),(1659,139102516641949),(1660,139102516682909),(1661,56826646987983072070380302455825514500),(1662,272378244514564324466885181462),(1664,8449563658843489476772),(1665,1031445275444158665),(1666,1031448024491663561),(1667,1013430876867567764),(1668,129757473218736),(1670,1540353673946374166),(1671,1031425481885589637),(1672,12544240884268099248148),(1673,123709958062281),(1674,123709958054089),(1675,1540278906820018231),(1676,139101174407337),(1677,14094388902452416749655),(1678,8449599696438547783828),(1679,1387141674270367764),(1680,1062976519612530863),(1681,126035202730823648683679797),(1682,1535760461839351828),(1683,120960776315013),(1684,16644276241),(1685,140202632265903),(1687,126035018141776923609833493),(1688,1139534415280120004),(1689,1013431976714756297),(1690,136354543141080),(1691,864791189852258327),(1692,6936718951975306297477),(1693,103670074941846170930438166),(1694,257522057164172478927826354196),(1695,8117540287063193264261),(1696,123709958094993),(1697,1013423728363954326),(1698,140202833731774),(1699,1148541614803345562),(1700,14093884498192558989367),(1702,262470492295739760873408970758),(1703,71637267500358471861739718),(1705,103374594981762691779313686),(1706,990910679573209293),(1707,139102986444957),(1708,1031443076219478164),(1709,140203706294462),(1710,17114456254),(1711,123709823844497),(1712,1139547059932110865),(1713,8302034751047790600349),(1714,9408654726442077364369),(1715,13245217148622695071785),(1716,139103321948317),(1717,15385134050509878386741),(1718,9150598492536652349652),(1719,136902083084342),(1720,140202833805520),(1721,8301958157414907936913),(1724,136904231075936),(1725,15101264079),(1726,76473265994280557752893597),(1727,72241804197143180798927044),(1728,31133234447846165530992660),(1731,2576128490155799620174094440783916),(1734,56994565279948115177774297783535837236),(1735,8781650092015966797969),(1738,1860038328989499447),(1740,14020088513049064284205),(1741,945889557857517472536567668758),(1743,139102986346669),(1744,31133566520765789206003734),(1746,8302034753247149424841),(1747,1013431976714739913),(1748,107598235323386772274618404),(1749,828762948495523990),(1750,828762948495548566),(1751,1540282755446358035),(1752,123709353959581),(1753,1396163716932059174),(1754,12618036865013211799574),(1756,28412966863738020437475350),(1758,12618144956902162350135),(1759,1396163716931960851),(1760,11474446838077608960055),(1762,69217054376098769127833685),(1764,15385147574503101579341),(1765,14093884496544365551703),(1766,14093884498193632993367),(1767,2150190453584401461496005454520324),(1768,123709957972125),(1771,999917878961578119),(1772,563003285440045109),(1773,2576128491667288936085707345477676),(1776,16710942774),(1778,262463237744553761983627837444),(1779,8412679160296561352741),(1780,76775497444674020832575662),(1782,130855843766437),(1783,9408956494009014550685),(1784,138555176222774),(1785,136901412503606),(1786,16711139382),(1787,16711139430),(1788,1008926177124515936),(1789,1139516820946231458),(1790,262470492037476332790507159556),(1794,11363649242107862130708),(1795,828759099802173573),(1796,116558701961237),(1797,1067474069576982676),(1799,1396163717401862197),(1800,1261054628464869384),(1803,11437445230550093045801),(1804,1139547607807819828),(1806,89767428043307229095829545),(1807,4686035996358532931639),(1808,309521886043794948981476966473),(1809,11363649245956354228265),(1810,1035941177416278159),(1811,12544240880419607224340),(1812,106115221610672),(1813,262463237744594295481530769412),(1814,1387212592636117012),(1815,1387177408666705956),(1816,1396149973305188390),(1817,14093884496543895789647),(1818,15385039467770274086965),(1819,1013428127954239645),(1820,12544348975607361216585),(1821,12618144960200965808201),(1822,98966516277300),(1823,89464348029149190027550728),(1824,1261054626384470024),(1825,107598235323386772274356229),(1827,14020088513050138288205),(1828,12101532530700077006889),(1829,8302034753247350694033),(1830,17613609726801645310645872814238875652),(1831,1842020080779714564),(1833,129755862401169),(1834,15385147574503235821645),(1837,1071986468787191953),(1838,1261055727171174407),(1839,188567720722440),(1840,1012738319093439253098075930628),(1841,136904230879328),(1842,8302030241949530955840),(1843,1261030437128667143),(1846,1711436585125814331),(1847,14093884496544365289527),(1848,9408956494009283035348),(1851,7708216907519667877398570030694465),(1852,3468379745755697676296),(1855,227056332455986),(1859,1139516821348941981),(1860,1711436585126035507),(1865,10939777126),(1866,1639370194458083389),(1867,855785096552431751),(1869,17614218290707896975724614937609691180),(1870,68010121106628711630241856),(1873,8302034753245067788304),(1874,1135026966690889852),(1875,1035947774888738918),(1877,136902620463176),(1880,31133566511758590756855830),(1881,9371815288088531288092),(1883,9408906956610593087650),(1884,981897982156111924),(1885,9408979010358152175778),(1891,7261830578286269596025549368918039),(1896,101167217795220),(1897,13134550211474074664996),(1901,792729751416569992),(1902,1139531663682060445),(1903,102266461036706),(1904,76472675441733133644497041),(1905,7261830578286269609536348251029510),(1906,105562780737600),(1909,16644276289),(1912,981897982156128310),(1914,67706967156864590407270454),(1915,855785096552456327),(1917,21103644603738430964414112925221240876),(1923,1842018981268070406),(1924,465562775817001835550563986536251024130068),(1926,1648378493358686271),(1927,20771337599840442171142088128733569045),(1928,126034354081518715711144013),(1929,11363685274753373192237),(1930,123709958095055),(1931,67102135280663800927461526),(1936,869299194305134754),(1937,136351724003460),(1940,905324691513983121),(1941,136349911523349),(1943,136901278285876),(1944,16644497534),(1946,1932095923027615765),(1947,139653010145345),(1949,269902967459890680502558244892),(1952,15101296847),(1953,1062963875161702575),(1954,74959156772283884069601345),(1957,770030744659466993303550083092),(1961,16644178017),(1965,138555176239228),(1966,136904499511396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c5138e2d0d15 0x25342a782990172 0x24ea05cc0010ca6 0x25342a780b91036) (w 0x2e600085930ca6 0x59408bccf910a1 0x25ac000894d1037 0x55432987c70172)) (q (w 0x194c46640b985be 0x25da05cc0b902ab 0x24b449d820f1c0a 0x1cb43998a270dbe) (w 0x22bc000894d0532 0x2b6c07c8397041f 0x2e416f86531206 0x2be61958b98872f))) (q (q (w 0x383c1a6868b0726 0x44a6854f041e 0x12f42ef420f9116 0x49c2b5835909d6) (w 0xa6416a81b7058e 0x20b467a8850961b 0x83c4b5816d02ca 0x2e4163888b05ea)) (q (w 0x554329839705be 0x55628183308173 0x13ba0bdc07902f5 0x140468e4047808e) (w 0x4400a83a0841f 0xb7e1e383c3087a 0x27aa198cc7d09c1 0xe74274439784f6)))) (q (q (q (w 0x11ac3ed439b8736 0xe7627789f9113a 0x33400081171299 0x44c20741178172) (w 0x13ac128836e887b 0x2bc21b7c39d13f2 0x72c1cb439d8aba 0x2ce0598edd1afa)) (q (w 0xab21cbc0f91b35 0xdfc4bb81891436 0xe5c4b580b3115e 0x1cd45138a8f101a) (w 0x15745c6872d0e66 0x222c4a688511206 0x3e40008299019a 0xb1c05c82f3119a))) (q (q (w 0x2a32059c1170b72 0x269407c8c39008e 0x194c05988cc808f 0x2e632b88da8167) (w 0x45e41d853f19ed 0xab64d289bf06dd 0x1f1a091c1230029 0x2542059c6530166)) (q (w 0x2d041e542f38ca2 0xdfe25d84ea86df 0x14fe1ad81b31511 0x2ffa2dcc097014d) (w 0x30c48740fd81fa 0x388a10ac2150fd6 0x291401047db93b2 0x1fae2a384da8043))))) (q (q (q (q (w 0x26da487c09b13b5 0xb1c44582a505ea 0x276e19e868c93b3 0xda4546cc871ea5) (w 0xe324ecc9d911d2 0xe3619b829105d2 0x2c9e41680651275 0x136a596c165106d)) (q (w 0x2cd63438d27196a 0x1c1c3608c471c09 0x62415183b70f7e 0xa8e0dc82990bd6) (w 0x27540f1805f0485 0x1cc470e81890bd6 0x59416a88551096 0x2d0607c82990372))) (q (q (w 0x36525a2c1651099 0x289c4d489a5161a 0x212a586c6db0db2 0x194c5a2484b82ca) (w 0x2d0667c8b2d1682 0x20ea5adc657112d 0x33e45a0865702ca 0x2e2c7114b4181b2)) (q (w 0x2caa5afc2990546 0x1a223e0cbcb0f82 0x27ac0fc8e070c4a 0x18340ba8cdc8c4b) (w 0x27ae3328b3482eb 0x2c5416a864913d9 0x15ac586892c93db 0x19344f64b0d81f2)))) (q (q (q (w 0xbac33349ed95ee 0x1a2c26a8a4095ef 0x1146228833715ee 0x852595c01501d5) (w 0x8562a78a1b0a9e 0x1294198800b1655 0x9e42d581790fc6 0x310250dc54f067a)) (q (w 0x3d0a54dc7e91536 0x2cae1958bd31732 0x6aa59ac1b91795 0xcdc61a82dd1226) (w 0x163e2c7836696fb 0x35725bfcbd30d15 0x15646fc4b8186e2 0x184c1984b8b8a8e))) (q (q (w 0x1212198c7e30d0e 0x3e44f64bb187f2 0x27b25dbc1b913db 0x37f25dcc1b907ae) (w 0x2ec0754bbf8976 0x2f165dc893a9787 0x2d72574cae91c1d 0x21e643c8bcb85ca)) (q (w 0x1a2a590cb211259 0x1a2a50dc54f1436 0xa8c45e4bd98572 0x153c4f54bdb913e) (w 0x5e41984be38fce 0x153c5ec43318a9e 0x2fa6061811497b3 0x18925fec64d1b69)))))) (q (q (q (q (q (w 0x2ee2312c2ef0522 0x126c5954bff8bda 0x186630c8b5e9657 0x9266ae858f0491) (w 0x9a2c7ccf91c79 0x862013c0ab0472 0x325c42e42398502 0x304e1408d20981b)) (q (w 0x15260fcf0d0d2d 0x241c42a88d101ce 0x28413340559126 0x30d62a58842985f) (w 0x2fda573c3d715cd 0x3e45c64c3b8a02 0x108c0268418987f 0x125c251800a989b))) (q (q (w 0x31be0308c8098a3 0x31d607b83df09dd 0x13ba63dc4bd1b5d 0x1a564d28b530d2a) (w 0x24d263ec57b1d4d 0x2d7a5edc93717b6 0x233459a87cb0d82 0x24ec4bb88af1302)) (q (w 0x24fc1aa861896bf 0x24dc49a889f117a 0x226467c8b2c8c33 0x33e45a24c7f914a) (w 0x2ffc4b28c8191fa 0x18040b28c34992b 0x325449988f317b6 0x19442da4bdb98fe)))) (q (q (q (w 0x276c4ec4c3597b6 0x2d046b749d99206 0x276661a8bdb13b2 0x25ac47c887911bd) (w 0x22da43ccbdb13b2 0x21e643c88c30b1e 0x22924ecc65116bd 0x18640b7896517fe)) (q (w 0x237a30cc87913b2 0x21e40b789d9946a 0x19c58146198c32 0x20b40c4821504e2) (w 0x2f8c457406792ee 0x1f0c13f8a9a90f3 0x240c10a8b7f0ec6 0xf5c2a7888b12ee))) (q (q (w 0x187c5ce49db8bda 0x79c3f48edd04d2 0x1c043e188510362 0x8540b187c100ce) (w 0x25dc47489db0312 0x1a45dc8be31116 0x18642a788790bda 0x19c5f1898080cf)) (q (w 0x2f8c49d40678c32 0x2332033c61900ce 0x19e30c806702aa 0x5560338c2503bd) (w 0x309410ac16f0801 0x19c0aa84510803 0x17f469d8ce482ab 0x210a2fec56b01f2))))) (q (q (q (q (w 0x58c481461982ca 0x367c5e288e916fa 0x309442881550a9e 0x22bc4bb85eb00ce) (w 0x2f6419847c19302 0x19c3e085030fce 0x556059806782aa 0x25ac0aa8c250d19)) (q (w 0x19c20080b282ab 0x22cc1aa88968663 0xcc422880b28803 0x19a0aac06702aa) (w 0x309412a43318ca6 0x278419880670166 0x5542a780670166 0x19c41ac869a82ab))) (q (q (w 0x34f43268a328663 0x11460c485ef0756 0x31523e0c1091331 0x29bc26548798756) (w 0x6ce0d98e4c93b7 0x253c4bc87f31279 0x6fc38e4a6f92da 0x2794341471d86b6)) (q (w 0xc8406b853b055e 0x27a41938b989537 0x3c22193cb6d136e 0x12d436f8a39151e) (w 0x35c6928bd49607 0x2d7e2a185a49683 0x23025b6c33b19cd 0x25725bec8bf0002)))) (q (q (q (w 0x21d45ae866305ca 0x21c45ae4b9d8cc6 0x1f9c0f54b5d8002 0x337403341eb96ba) (w 0x7ac172894d0a02 0x150c4f080b30002 0xf601e81d9173a 0x195c4458bdf115d)) (q (w 0xb7448d403d807a 0x9e403341eb97be 0x2f2c4a640678a9e 0x2f7c0f580b300ce) (w 0x2e9c3068b2a80cf 0x337403389cb03d7 0x19e033882b00ce 0x19c43883bf1115))) (q (q (w 0x25041df895c80cf 0x2532033c0670cc6 0xeac6184b2b8caa 0x2e7632b895c96bb) (w 0x34a2033c0670002 0x19544168d610aae 0x16042d34bb980ce 0x19545dc803d04c2)) (q (w 0xda43e0403d80ce 0x19545dc803d1662 0x15f466b403d80ce 0x4438406789f6) (w 0x44a547c190ea 0x129475c4bb998da 0x2f2e2bb8b5e978b 0x2bca5eac5811a29))))))) (q (q (q (q (q (q (w 0xf7c4f64af38a92 0xc3c6ed4bd98382 0xa340574bdb8632 0x1e344cb4bdf895e) (w 0x136a3c6c4b516ba 0x30d613782df0a9a 0x2ca224cc31f0931 0x39c6834c55834e)) (q (w 0x237400088da98ff 0x330e30f8cfc992b 0x335630f85651959 0x368266bc1631089) (w 0x1da46374cdb8362 0x339e7638ce58f92 0x33ae215844d1bd1 0x389a574c29915d1))) (q (q (w 0x1f02679c4510c92 0x3b23e0c7e70caa 0xa440bf4cff866a 0x14f6225853c9a0f) (w 0x17223c8c7910ae5 0xf542034d0b82fa 0x5f45e0440788ce 0x2c5e2aa8b1688cf)) (q (w 0x29aa5e0c4b90995 0x11c41fb4d1582fa 0x217419b8c0c87ef 0x2d0e0be8b4288e3) (w 0xb0a606c3d309dd 0x315a3adc85d0eb6 0x3546794c5786b2 0x1c7c09e872499e7)))) (q (q (q (w 0xbbc5bc413d8532 0x2c465888d169a3b 0x1692690c0c51bc9 0xc6c3ad4d25889e) (w 0x5f4007830b062e 0xc6e2a085a482fb 0x16ea3adc55118fd 0x34c3574a3f947e)) (q (w 0x13e426f4c7f818e 0x34ee0348e109a5b 0x136a6a5c0870285 0x2c3c7134d518aa2) (w 0x19ea6aec4b5125a 0x103c205844107b6 0x28b44a544418756 0x15542a8854512a2))) (q (q (w 0x2c444d14a2d8a0e 0xc845a04b11896a 0x26844f784c69683 0x5944b749ef93e2) (w 0x5bc02a4d618a06 0x2544281896f1ac2 0x1564c988d113ce 0x5bc0b28eb3120d)) (q (w 0x279c3f3896e93cf 0x2e6a15bc993056e 0x5b4483883105d6 0x140c4b7889302de) (w 0x358602c842093cf 0x824115823709a5 0x35de5ff893e9aeb 0x37dc26f8d7519a2))))) (q (q (q (q (w 0xaec50788b30ca6 0x23444f382e111da 0x199c4c94cd192a2 0x15415b8cd113ce) (w 0x1564a8899311a2 0x37da15bc6c3120d 0x22cc4f3ca0f17fe 0x35d632b88ec99a3)) (q (w 0xe40d64cd199a2 0x6b201cc4e3041e 0x140c01c80351a0a 0x6b666c8c008073) (w 0x24fc01c854d0a82 0xe6152850319a2 0x6e416a80f9141d 0x194c47689850532))) (q (q (w 0x25ea107c8b30d86 0x30c06883751ab2 0x289c38189d50562 0x23b439687310532) (w 0x6043618653041e 0x2c8a107c9071166 0x5bc10743758372 0xada107c03912de)) (q (w 0x264c01c896f02de 0xe44f388ec8073 0x264c459820f127e 0x83e14c8b208073) (w 0x29215bc3c709c1 0x35d21e3c0af08ee 0x2584329898517fe 0x22cc282893f09f2)))) (q (q (q (w 0x2c861e18aa688ef 0xe64c984770071 0x33d223bcc510845 0x241c42a883105de) (w 0x224c0b7816502da 0x15ec6aa8c009647 0x140c2d285ab02f2 0x14a600cb2312de)) (q (w 0x20c41778c51851e 0x21540b18161120e 0x2c8c4b78c010aa2 0x254402a80391326) (w 0x1560348c848073 0x277a591c5ad1a79 0x11a436b49df8a9a 0x5141a3814a88d3))) (q (q (w 0x2c8e0c48b22868f 0x13341858649147d 0x28fe4f889a116ea 0x13725bac58905bd) (w 0x6e45234c018a92 0x291e2f585ad0bc2 0x388c52383af0279 0x12f45df43af8532)) (q (w 0x2efe2a88da4948f 0x2e0a642c0e109b9 0xad25c1c6470c9a 0x257a10fc21f043a) (w 0x185c4f94cd18b02 0x10ac21a856293e7 0xfb41f2800a99eb 0x16ac25288ca87db)))))) (q (q (q (q (q (w 0x12f45214d558b4a 0x8626bec2a11b7e 0x19545be4d8384c6 0x230a6c2c8cf0982) (w 0x361445f89d70b1e 0x334c18688cf117a 0xc366c288bf117a 0x153c5fb88cb1b4d)) (q (w 0x36144e888bf119e 0x17f445b458f917a 0x234433389d785de 0x274432b88b50ca2) (w 0x195446080b3118e 0x230c6c2830d119e 0x17f4463430d8b1e 0x233c32888d10166))) (q (q (w 0x231466d86248b1f 0x231c33380f902ea 0x23442b5830d0166 0x22dc2728b7d0ca2) (w 0x233c32b88b50b1e 0x163c06c81548b1f 0x13945be830d07fa 0x157471e458f919e)) (q (w 0x13945be815519ba 0x189618683fd119e 0x2cc45a89d7118d 0x233c2c7862505ce) (w 0x4d22c7c65111a2 0x1407541358952 0x349c65a854a8c4b 0x152e27c855d09b6)))) (q (q (q (w 0x275e39a87c515bd 0x163c56fc6551181 0x2f1624d8bc48b1f 0x2df265ac9eb0fcd) (w 0xff42d8865517c6 0x163c46188cf061a 0x233c4158b7c861b 0xc34462858f1186)) (q (w 0x1f3c2d2430d8caa 0x163e2c08b931ba2 0x20523e7c8b71392 0x163c41c81611066) (w 0x329c2298d548b1f 0x1ae45db83d10832 0x17ac2838b790956 0x20e2419c8c5112a))) (q (q (w 0x22d435c853b153e 0x20cc45e8bff10d2 0x22fc186885d112a 0x363468b4833918a) (w 0x22d428188bf096a 0xbbc32b88870cce 0x2304186885d1a3a 0x195c45a48398caa)) (q (w 0x13245e788ca910f 0x22544438bff117a 0x20e432a88c1118e 0x20ce41988c0918b) (w 0x20cc4fe88cb0991 0x2ffc45e8507118a 0x230441c8895110e 0x360a419c8c70caa))))) (q (q (q (q (w 0xc0c320863f0476 0x20e61ed840a8477 0x231631b827f0c69 0x2332465c56b16cd) (w 0x26b42cd49c98ca2 0x2da41c849ad8a5e 0x336e14f81b296fb 0x201c39a8a711aa5)) (q (w 0x18fc30f8dcd101a 0x5b440a8295095e 0xc3432988c70372 0x23442b582ef112a) (w 0x233435c80f91392 0x354e5ff89209a3b 0x225435c8d1d117a 0xc8a68ec8cd05de))) (q (q (w 0x2b7a191c35906b6 0x19ea68ec8cd1a3a 0x23143204c899912 0x20344eb8806918b) (w 0x199c46649d78d32 0xbbc3ab4d1d9a3a 0x2ffc4434757919a 0x1d5c44a8653118e)) (q (w 0x233468e84f91182 0xce431587888eaf 0x20744cd48c796d2 0x3556090815c903b) (w 0x360e4db827f16d1 0xb2c56f4d859572 0x23344e488d1061a 0x23344438757117e)))) (q (q (q (w 0x21746c186ce8eaf 0xc2c64346cf9c7a 0x5b43fe88150d02 0x2d9c4858f35069a) (w 0x15ac36786b901f2 0x274427f852f1182 0x23443348757117a 0x3474466830d1392)) (q (w 0x15ac07c881c8d73 0x1d5e4b48b588d9f 0x20564968b0f1379 0x1ae446186531065) (w 0x128c67146b9919a 0x9fc5e98ba69067 0x221e08f814290bb 0x1aa2485c2df154d))) (q (q (w 0xc8a02ec06100ba 0x2af45a5406186aa 0x15042a288bf11ae 0x22dc3348523178a) (w 0xc8e466830d0d72 0x1ae419187cf1181 0x23344618f2f0b3e 0x1f3e35c8aa08647)) (q (w 0x26c01343238646 0x12b46b8402784fa 0x236046845e91af 0x166a34dcc1f0d35) (w 0x1692244c56d0912 0x131a191c5a90646 0x396a2b6c0d30cf6 0x15245784969852a)))))))) (q (q (q (q (q (q (q (w 0x189600686249393 0x25fe26d897f0a41 0x2aa20ec5490839 0x2da456c49d1812e) (w 0xf22550c27d0512 0x95a019c03308ae 0x211a116c303045a 0x741da4257819a)) (q (w 0xf14042845e876b 0xfa46508d58810b 0x111c1cc43c591aa 0x34f21ccc4cd0996) (w 0x2b6c48144578c92 0x2a9e32b888a899b 0x2b6645080011145 0x35e35e80d70d55))) (q (q (w 0x211a355c2df0b8d 0x2504460895f0d7a 0x2b7e25a8b408d7b 0x2bc64a6800112b9) (w 0x350217ec2fd1e75 0x15b42684b0f8a46 0xe14111867e8adb 0x9446564b4b8632)) (q (w 0x153440142519336 0x277416b4bc58a82 0x5724eec4b501f2 0x153c4e54c1f823e) (w 0x2e2e2a78b8a9397 0x28ea4fec50113f9 0x140c6a84a3b85de 0x235628288d49943)))) (q (q (q (w 0x8ea573c5ed15cd 0xc8406b422d845a 0x8ee2fa82fc81af 0x90a17ec5f71159) (w 0x18845ee42438532 0x2f7622a8cea915b 0x27ba02ac5ed00a9 0x17ac59149ef8756)) (q (w 0xe6e1cd889c9647 0x233a44ec0d5147d 0x3d2c16a4a3f81aa 0x2e0c5a04ce38532) (w 0x15142bd85a69707 0x5ee149817a99d7 0x1212529ca531559 0x44a244858936))) (q (q (w 0x1b0c4704d1d92aa 0x185c22f4d5181f2 0xc844e3408f811e 0x7400c8d3c8c2f) (w 0x387453f81e3027a 0x6242d682990372 0x7606f84dc8033 0x345c7078e9b09d5)) (q (w 0x271e07c89a9134a 0x14dc29481b908d1 0x3f416a8d1709d6 0x27c44d489a50996) (w 0x3e425a86db0db2 0x24da07ec0d50532 0x26a416a81b90ca6 0x36fa6c1c0f90532))))) (q (q (q (q (w 0x38141cc81dd1e96 0x360c38f87811416 0x3f472e811500be 0x242449c829901aa) (w 0x449e80f9096a 0x345c23484ea81fb 0xcd41c7439981f2 0x337c68b446985d6)) (q (w 0x45266fc5d90bae 0x6ca6c1c05f01a6 0xa7c32382c91696 0x21b41934d898542) (w 0x227c07e88bd05d6 0x2e4245ec93b11e6 0x31825c8c5811a4a 0x16042624c618962))) (q (q (w 0x5e463e85a4898b 0x251c4c085030aae 0x140c43789570002 0x255c00089471302) (w 0x260428185570b56 0x31f64ab8001128e 0x3a9a478c57d11e1 0x2a1c2ab84a51e2a)) (q (w 0x16042ab85a718fa 0x362416b4c7d98fa 0xb1c093835505a6 0xb4c5d982ae9a4b) (w 0x15ec18d4bb38532 0x334661f8cd08637 0x11fc30e82090c69 0x23540fa8aad1a12)))) (q (q (q (w 0x27f425586531202 0x19146468a529203 0x1342788b770fe6 0x12ac48083d10126) (w 0x1ccc54785650d22 0x194c2728735101a 0x33c449e44f18a06 0x1f9c329898309e2)) (q (w 0x3e44ce894f06aa 0x13c63998a8f0aca 0x140c27882f10ccd 0x3e44ce894f1322) (w 0x2a3c2b282c706fa 0x13c64678cd10e66 0x1dc433d805d1071 0x1fce25b84b9080e))) (q (q (w 0x20e625a89e31b69 0x2652480c4b51c4d 0x37c24f1c4c909e2 0x452646c95f01f2) (w 0x50451f8839080a 0x1e5c37085e912f2 0x24f44a784b51b6a 0x241406a8bb28283)) (q (w 0x1b040a080c90006 0x260c6da87970e6a 0x24f432b865311d6 0x262c4a784b516f2) (w 0x1f9c646895f1162 0x15442d244058caa 0x2654278816310a6 0x24144a785030ca2)))))) (q (q (q (q (q (w 0x19544af82ed05de 0x22c420282e711d6 0x257c32889e289e3 0xbbc48282ed0caa) (w 0x22c420282e711d6 0x30fc32c899493c7 0x50458189830e66 0x28fc06489e3127a)) (q (w 0x257c07c84f10982 0x241446788eb0caa 0x101417782ed05ce 0x506493898b1162) (w 0x2ffc202c6531305 0x26846d444f18282 0x6cc71f81850e02 0xb4c16b864b053e))) (q (q (w 0x19544af49e38bde 0x2ab2278c4f1191b 0x33462d889ff0c3e 0xf1468285411d49) (w 0x1cc44ea8cd112f2 0xd540dc89fd05ae 0x194c25589951306 0x140c44780f90ca2)) (q (w 0x13c449e8b7905e2 0x5040ec82c706fa 0x114c65343c5991a 0x3e450e4cd18832) (w 0x260c4af83550372 0x19443298655132a 0xf161e2894f0282 0xf161e284f11279)))) (q (q (q (w 0x13c60a08bff1919 0x289c70280d10485 0x1cc44ea87030e5a 0xc9a50ec2d50487) (w 0xa641868d8985d6 0xf14482888f05aa 0x24f26c5c1410372 0x253a6c6c4f116f2)) (q (w 0x36460618a3f1ab2 0x35641de80291831 0x25e449e894f14de 0x90c4bc8d911e96) (w 0x363417588cf0532 0x262c32a895f1b16 0x5040ec8593124e 0x24f428383c5120a))) (q (q (w 0x3e4646414189e2 0xb120a0c4050282 0x11a41ca8917144a 0x36d44d98d3a878b) (w 0x2c045734405896a 0x15c46a64469896a 0x192c58c44f18ade 0x62467984510f16)) (q (w 0x5046f8445181aa 0x235e28388d68283 0xfb24d9c5511a7d 0x151429043ed962e) (w 0x150468245218242 0x29be2ee89f8944b 0x76e39a874d03b5 0x2642580c1411321))))) (q (q (q (q (w 0x6e46714b178ca2 0x5bc4b64b1981f2 0x2c744b64c8d9602 0x2d544174ce39602) (w 0x338c48282eb02da 0x4540ee8a0a99c7 0x36e43cb86e10d82 0x12d407c80d5133a)) (q (w 0xecc09e41dd8532 0x249c4c58b18827b 0x233c4588a3f0312 0x1cb45138a0a924f) (w 0x6e46d98927119e 0x233e46782991162 0x233c4c186531321 0x2c5c6718994919f))) (q (q (w 0x2644580896d111e 0x233e4c88df1119e 0x3d6a493c6571321 0x2644580896d0ad6) (w 0x6c4794882e9317 0x3e44c58db902da 0x142449388eb0532 0x323448282ef0cce)) (q (w 0x25b425a84c109ca 0x262e46789911602 0x25b40b28c2d0729 0x233c17682911602) (w 0x28fe4c8898b061a 0x26544938b1d11d5 0x264451f89050ca2 0x2aa493cb0112da)))) (q (q (q (w 0x2c044b64a3f88b6 0x10c632684309603 0x132c25b84b91a99 0x8740f24b1789a2) (w 0x389c22187f2963b 0x1da451c899f09a2 0x16b43da87bd148a 0x112c33d44438756)) (q (w 0x1da61d584d11c4e 0x1aa418587551539 0x1ff408a80b7057a 0x1e0451c86e10fca) (w 0x24443b4867b0f16 0x2de33485ad12b2 0x18841ea8d67139d 0xea405b47698bde))) (q (q (w 0x2564488844316ba 0x114446080690bde 0x2de1d587690b5a 0x23da3b4c16311ed) (w 0x230443a8163064e 0x2e641ca47f388a2 0x16c443a8335122e 0x30b63288960922f)) (q (w 0x3b4c7218181016e 0xff4260850d0bde 0xeac56283db0b5a 0x884366807e816f) (w 0x10a43838c4b02d6 0x134471c80250a6e 0x1ef42218a390316 0x2b1423180b70f7e))))))) (q (q (q (q (q (q (w 0x1a41d585ef133e 0x25643298957025a 0xff4260850d1222 0x1b5464480fe804b) (w 0x4547138e430972 0x27c44d08b1b148a 0x1dac3b187610dc2 0x194c4ab85ad004a)) (q (w 0x1a42f789591222 0x961fe84c10a1a 0x2304012891711ed 0x257a012c1d908a2) (w 0x11444608025149e 0x9626083fd0a12 0x199401287f3108d 0x961fe84c10a1a))) (q (q (w 0x38e423185370e2d 0x5ac4cf8ac509a2 0x3fe0b58492816f 0xf12110c70b0efa) (w 0x7644ae833505d6 0x35446080c30b62 0xf1647b80cf108e 0x31c034810d13c5)) (q (w 0x38fc1a7873501a6 0x31fc2f780690e0e 0x23721edc91112b2 0x2d3a1edc3db173a) (w 0x3d40db82d70702 0xf6c4ae865711ba 0xe0638387350bde 0x15142d4858518d9)))) (q (q (q (w 0x211c2588d5f0aaa 0x940b581631046 0x23044ad89530702 0x254a1c0c5b108a2) (w 0x2304423895b0abe 0x76406180d5019e 0x293c46043db8b62 0x2572221c95f08a2)) (q (w 0x9422888c115ee 0x211c3b4895f07b6 0x16c44ad89530886 0x2da012c4511182) (w 0x24441c0876b0f16 0x256c01283ab12b2 0x2de22888c10b62 0x23dc43a8d8912b9))) (q (q (w 0x2de22888c1016e 0xea429b86491575 0x2b1471c84630442 0x1dac3c587bf133e) (w 0x2dc1e2838112b6 0x244422888c1004a 0xeac2f785b112b2 0x8f422e861c804b)) (q (w 0x8862b58250816f 0x8f646084fd0b1d 0xe0630185371c41 0x387a1e2cd531169) (w 0x5bc29c43db8ad6 0x22dc0ec82f1078a 0x26945f743c58d72 0x159419144439352))))) (q (q (q (q (w 0x194445a88d11c3e 0x22dc18685030cae 0x203473743238d72 0xb5c4ee87350baa) (w 0xd5407c84b519be 0xc34334892108bb 0x22dc4648003116a 0x3cbc19188bf0d72)) (q (w 0xa3411c430d8cae 0x225432b83c48473 0x1c4211ec23d061a 0x101c220430d98fe) (w 0x8f43e788c28647 0xf1611d8680847b 0x55a220c0870e41 0x111433e449394d2))) (q (q (w 0x2eea29cc5330b36 0x39222c7c295095e 0x8f446646b9874e 0x1ae624686b8847b) (w 0x29ca366c04b03ad 0x161c5df46d581ea 0xfb627d83ec8e43 0x3c5223ec47d1c49)) (q (w 0x2b3411e477d8b06 0x1f3e2a789e08f7b 0x1fce2a1855318d9 0x2b4219bc3370479) (w 0x944a04447888e 0x22d60708c4e912b 0x1b4a06dcc4701b5 0x22de338829f06b2)))) (q (q (q (w 0x32da26bc4d70589 0x22fe04d815d0272 0x23065b48aa11db5 0x2ce2461c3cb09c1) (w 0x33a45b448c98a92 0x5bc47d41398272 0x383c07c8f4a919b 0x33342368c6291a3)) (q (w 0x26fc3ff899b0d32 0x29fa48bc71f0d82 0x2da20edc6c103b6 0xa8466d492186da) (w 0x257c493894e8543 0x199c2828cfe93c7 0x244368c971da2 0x29a61758d890026))) (q (q (w 0x8f2539c5dd1b79 0x4f45914a6994d2 0x9d209ec2991c0a 0x3e45d94ac580c6) (w 0x28ec12d8232959b 0xc0c116841714ba 0x341c3338393072a 0x2082119c2ef0522)) (q (w 0x19a44d6825b82da 0x1af414c88dc8607 0xa941b483030ad6 0x2d444a8430393c6) (w 0xd341b88beb12c2 0x273419c833b0606 0xc2c1168487095e 0x13fc6698393072a)))))) (q (q (q (q (q (w 0x354239422d8cce 0xcac4f1825b0607 0xa541b1838f0616 0x13fc669822d1732) (w 0x2b34551422d8cce 0x21cc3c587350d82 0x21d406a8001124e 0x199c27f822d10e2)) (q (w 0x2c64749422d99a6 0xa6407c8e051196 0x49c442885910c2 0x32f220bc52f01aa) (w 0xc7c46582d51cfe 0xa6468f80f91c1e 0x1b0439a84b50a5e 0x35443987810f16))) (q (q (w 0x2da45f5839088e7 0x373441d88ed0c5e 0x18fc300861f1706 0x205c35984af0c82) (w 0x26fc20b847302da 0x21cc3c587810d82 0x105e06a837d096a 0x12bc1c88eb70c81)) (q (w 0x13fe43a8cbf052a 0x13fc4b086691581 0x282c18581811bce 0x8cc29780d51a3e) (w 0xa542578c6889ff 0x5b426588230c8a 0x1c9c3608a390ffe 0x14bc20b8b1f09fe)))) (q (q (q (w 0x354172823306fa 0x5b461b8822882f 0x211a27fc00110ea 0x221619e86bd82ca) (w 0x105c4f1800109fe 0xee40dc8946882f 0xee62b580f91872 0x14e424c8e2319c1)) (q (w 0x1fd438f87a50cfe 0x19a440e83590772 0xcf45b489e30482 0x25241858165108a) (w 0x15ac07c829910e2 0x321c12d43b99282 0x15ac07c881d069a 0x13fe0dc8a1c84b7))) (q (q (w 0x2cc5d38947128a 0xa941dc825b13c6 0xbcc4a080f90532 0x8cc20b88a111b6) (w 0x25ea12dc22d05ca 0x6e453582d50486 0x22cc01c829901f2 0x13044768961130a)) (q (w 0xa542578c8a8773 0x107a20bc56b104e 0xef46ac8c190052 0x346c52948278a0a) (w 0x288c26f84af1306 0x90c0618829109a 0x209c20b8e0502ca 0x36f427583d10c8a))))) (q (q (q (q (w 0x289c547880d02da 0xa9439687330e6a 0xa642b586530a0a 0x2dc65b441781f2) (w 0x12bc643864116d2 0x5b441444eb852a 0x5944268cf909d6 0x3062275c8810b62)) (q (w 0xef46ac8a6b006a 0x105c43e46458a0a 0x25c46a88299104f 0x1914329850511c2) (w 0x3e4413487d854a 0x17c07d48278532 0x31ec25d81e30a72 0x1c0c3d487ff09de))) (q (q (w 0x1c9c36089a50fca 0x2bea3d4c71f0e4a 0x137c1d285e10226 0x15ac3d48e050186) (w 0x19a42d685eb0312 0x79c24c8c228bc3 0x1ea638386c102da 0x1e5c4068a6f09dd)) (q (w 0x17c0628adc935b 0x1ea470284991c5e 0x17840da89ad0d82 0x59441d8cf911d6) (w 0x6242b5812706fa 0x394a02fc8e50bd6 0xedc40b86b30c02 0x1e3c4d085e182da)))) (q (q (q (w 0x6242b5805f1372 0x18c10f827480bf 0x188c0f18a95021e 0x26fc5418dcb0bba) (w 0x1b042f087b5134a 0x17ac0c4837d0e0e 0xa6c326864711ca 0x87e3df85e0821f)) (q (w 0x87a087c189021e 0x434702421f8312 0x17c087821f0d82 0xee443e8505104e) (w 0xb9412d86530ca2 0x17e5348233045a 0x105c707834d09d5 0xee443e805f1bc2))) (q (q (w 0xb9412d86530ca2 0x17e5348233045a 0xe4441b8ba11731 0x29fc158830b019a) (w 0x1aa087c29910b2 0x1b14062811502da 0x6340c786bf198e 0x26b437086c1021e)) (q (w 0xb541a6835b06b2 0xa64455856b1c1e 0x12cc087406b81f2 0x296c198834d06b6) (w 0x289c547880d18f6 0x1ac39687330e6a 0x1ae07c88ab0ad6 0x1ac1ef81c11565))))))))) (q (q (q (q (q (q (q (q (w 0x17c44b88a71152 0x19441dc81270ad6 0x191411682e50ca6 0x29a4152823304b6) (w 0x9a4554801880bf 0x10dc2f582431512 0x2c7c4ab82990372 0x191402f89551146)) (q (w 0x96c32986510772 0xb9411982a506fa 0x2b1202fca69045a 0x17d4111853f05fe) (w 0x3874121801903c6 0x6242f582a3086e 0x4f200cc1b90532 0x2544476897b01aa))) (q (q (w 0xa641218e1680d7 0x17e32a805e821f 0x27341b6861109a5 0x5b440f413d870e) (w 0x318a111cc87043f 0x12ec33f84990a72 0x1fd438f87a507ba 0x3e461c8ab31b72)) (q (w 0x242432a89310ad6 0x6e433482991272 0x26dc09e8222845b 0x6449a822d0616) (w 0x2364436837d126e 0x17c44f8a690cae 0x195449842238d22 0x96e1c488c6845b)))) (q (q (q (w 0xa6e32a86cf1261 0xa6a10fc295043d 0x194c111429b869a 0x24fa111c05f1d56) (w 0xa4432883930536 0x195c46c822305de 0xcf430c422380be 0xbbc14883950537)) (q (w 0x190423a826e85ff 0x18342a385590c72 0x24bc0aa8cdd10ba 0x3f644f886d01fa) (w 0x186214dc29b174d 0x4d462f826f150e 0x6449b816d103e 0x24fc1be829b126a))) (q (q (w 0x3f4498889f0ca2 0x2364111893d05fe 0x87c02f8a690cae 0x1954451405f80be) (w 0x12644f28d98843f 0x9be22c88c48447 0x2954049804d16ed 0x35458c429b8956)) (q (w 0x2544459898d05ff 0x16c43288df7141e 0x258220bc2c7024e 0x19444a888b303ba) (w 0x26120eec4c90aca 0xfac2bf88b300d6 0x16ac20b8cd103ba 0x35e416384ab0992))))) (q (q (q (q (w 0x141c6bc406b8466 0xee2035ceab00d6 0x8cc32986510caa 0x17c163806b1d56) (w 0x269a035cdf514d2 0x269477884e908a6 0x12d4265878119b2 0x3bc20eec5ab0a46)) (q (w 0x12ac033865304de 0x772137c4c90a36 0x15342aa88db157a 0x3bc20eec5ab054a) (w 0x9bc58f81dd19b2 0x2de42d585650a36 0x237c04a84ab0992 0x195c035869106fa))) (q (q (w 0x3a9a0eeca6900be 0x11fc3a18c490032 0xa6c20c88d514a6 0x16ac28d86530a9e) (w 0x9be26485070956 0x252a1dcc0d516cd 0x148c2b283b919b2 0x141c25585ab0a36)) (q (w 0xdf413780f90992 0x584422426f8466 0x190414a83b91042 0x9bc2a6855508b2) (w 0x148c264856501f2 0x9be28384ab0b56 0x10ac22c86531189 0xfae28384ab0b56)))) (q (q (q (w 0x9bc1f58cd918d9 0x12ac2d5851b0d22 0x9be32a84c90a0e 0x258c32282ff1285) (w 0xa940dc82d50486 0x3e445289670532 0x49c32a89531cc6 0x8cc32b81dd04de)) (q (w 0x7760358a6900be 0x2d041778d851085 0x425a88bd127a 0x140c27e892f1262) (w 0x8ce14c886d06fa 0x16940bc857b1869 0x289c30b88430aa2 0xb5400c872d126a))) (q (q (w 0x3f449b893d0372 0x3e445e892f0ca6 0x8cc5d5889f0532 0x17c0ee806b1266) (w 0x774116837d14d2 0x251a02fc1dd0a32 0xa6405980f909fe 0x32544508941128a)) (q (w 0xa6427f406b854a 0x7762bd852081fb 0x188c0df824504a5 0x3302119c35b0496) (w 0x1534127424b8892 0x94e1f48418849f 0x9be0ad848102ad 0x239a16ec2dd0479)))))) (q (q (q (q (q (w 0x116430e42ff853a 0xfae14589f287d3 0x105e2d4851b0b55 0xb6a21bc91d0479) (w 0x93a224c04b0092 0x307411e424f8a02 0x74404c82668903 0x12ce39f835c8133)) (q (w 0x9fc5cc8b691749 0x134e014843284ff 0x51a259c6d10965 0x31400f4125824a) (w 0x354439401f855e 0x13fe3238ccc89d7 0x254a290c14112d9 0x43457145e18002))) (q (q (w 0x16aa30cc52f0cd2 0xc643894645894e 0x13fe27f82ae8633 0x1b164228001108d) (w 0x3a5a3d4c95b0479 0x274597482786d2 0x1514005486d851a 0x114402f487d8aaa)) (q (w 0x225c11e81d905e2 0x16aa45ec2ef05d6 0x1b043ff8a9d0a46 0x23da463c3170956) (w 0x376406a89071196 0x20046e648d58a5e 0x35448388f710e6 0x2a6430c48739bb2)))) (q (q (q (w 0x12d446a887303d2 0x1a44272852f01aa 0x5bc4e946198ad6 0x23560b7889890e7) (w 0xfc631483f10bcd 0x249c239cdd908e5 0xfc08a48e78002 0x26a44d286df0732)) (q (w 0x1c7c39385370a52 0x3e406a89a31596 0x44938317096a 0xdee1ec837a807f) (w 0x60c29b8529138d 0x34ec10788150db2 0x249c25a82c7024e 0x83e06a80f90002))) (q (q (w 0xb0a1ccc3fd00bd 0x159c1bf490981c2 0x13e627c84da86ff 0xaba2b3cc0d19f5) (w 0x1c9c70782d50f3e 0x1e7e14c80f90e66 0x250a48ec3171a3d 0xa8416b45e18bc2)) (q (w 0x256e163812705a6 0x80c13587db0c11 0x11b438a87d90faa 0x352434c85150896) (w 0x203454e8c0b0cfe 0x49c33481db0ffe 0xd5418b8299058e 0x5544a241db8cea))))) (q (q (q (q (w 0xeac45042038002 0xde40ae426b913e 0x2bac6a543798136 0x37408e83790d26) (w 0x145662581b286f3 0x1b6439a8d831a49 0x110c3cb87450fea 0x12d41aa80f91a2e)) (q (w 0x269e6c1895a8fb7 0x14565a7830f0a29 0x168a44ac89512a9 0x11b43c844a7894e) (w 0x1d5e067875688db 0x1e4647a800111ed 0x214a4d6c5651a81 0x34c3bd49b982ca))) (q (q (w 0x5b4409477b818e 0x115e22b8a2e938f 0x27ce39986df0229 0x2e3250ecdd91281) (w 0x5a2517c6691b82 0xfc25a85fb0bf2 0x228a2fcc29901aa 0x23ca2fdc8a11622)) (q (w 0x1ffc5a54a3b80be 0x289c36089170e8e 0x49c4d185370a52 0xd543348317058e) (w 0x29560b78952922f 0x279633f89e51a3d 0x29a606685250c2d 0x29fe066832113c9)))) (q (q (q (w 0x6c430f846107e9 0xc7c789867e87eb 0xb542ec80c89507 0x1c7c4d48e7f0bf2) (w 0xa6418b89a31622 0x12d4000892701f2 0x17e6176823c8bb3 0x195449780011261)) (q (w 0xa6c37d4a958fce 0x2de4329865503ee 0x15ec008429b8a0e 0x190412c8a508df7) (w 0x1bec1dd845514a6 0x194c0388b771406 0x194414d84ab0a0e 0xe842bd80148537))) (q (q (w 0x342431a84550422 0x106465281f5175e 0x194c14d80931406 0x19545bc84ab0ca2) (w 0x7d45d7429b8a0e 0xa6c23c847f1406 0x34220fac50716f2 0x294412c82090c3a)) (q (w 0xa6e2558ca7155a 0x14842a7882b13d5 0x2e3439a880d1a92 0x236417680f9047a) (w 0x195432b86671262 0x24fc2b285930a06 0x17c0fa88f30ca2 0x17642c0893088f3))))))) (q (q (q (q (q (q (w 0xb9c17688d9047a 0x24bc02f88f30cce 0x146223fc1f508f2 0x24c400081411c3e) (w 0x11e4497847f09fa 0x17c0fa893f11e6 0x23620fac6510aca 0x23cc064865708ba)) (q (w 0x194c49b893900be 0x24c400081410cd2 0x24fc281892f09fa 0x176447940c98ca2) (w 0xbb417788d9047a 0x24bc064866705ce 0x1cec574422d845a 0x195442189310aa2))) (q (q (w 0x8b4064831702c6 0x23cc1aa82ed047a 0x24fc17388d905de 0x21bc1af42ed8ca2) (w 0x14842a78b5f0b42 0x3240fa859305da 0x3260648667045a 0x132200ec5510039)) (q (w 0x369a064c0c903ea 0x155432241f58a9e 0x3546c08b5a845b 0xd7e11c8cc885db) (w 0xd8222ec3350479 0x9ac1d687270d7e 0x2c5441c8b03037e 0x262c06a8311063e)))) (q (q (q (w 0x228456c85fb096a 0xa641fe88ab1136 0xd8645183d701f2 0x1f9411986710e19) (w 0x1e1c5a48735148a 0x6340c7878b0f02 0x17a41358a331c4e 0xff4455889b0b5a)) (q (w 0x8ce45080d50532 0x11e642c8d851659 0x29143b383231c4d 0x1b6c36c86dd13e2) (w 0x19ea191c5e90b5a 0x102c20783d5091a 0x14bc296860a881f 0x27c44d08d1116ba))) (q (q (w 0x2d243e9840f0ec6 0xc8c08a823301ea 0x63c0c688ab1136 0x9ac2d682991a7a) (w 0x17a445080d507fa 0xc8e175823c8467 0xca44098167106d 0x59e42c8b99052a)) (q (w 0xca641b81651149 0x554451854b1659 0x16c445888a507fa 0x319c4e6440f80be) (w 0x2c140c08295190e 0xa6411980d508ae 0xb9417588bd047a 0x17a432888b310b2))))) (q (q (q (q (w 0xff413586531152 0x20dc19e805f1142 0x2294207847902ca 0x9940ae42339162) (w 0x18d428d851d04c6 0x18e422784750e86 0x3374306885d0c82 0x21644588233114e)) (q (w 0x271a119c6510ca6 0xc2c00f4263990e 0x2acc5418c870382 0x5b411e88130532) (w 0x4f436089ab05d6 0x36f43cb878f1b0a 0x225c10f856b07ae 0x216444d88a70cae))) (q (q (w 0x19a402f86531152 0xca445286511166 0x187c510401f8466 0x194c4548789043e) (w 0x17a40b383390cea 0x7c2d8805f1152 0x194445988a50ca6 0x87a00fc2330652)) (q (w 0x22cc44b834d0d9e 0x194445282e504c6 0x21646c2801f0466 0x337450d401f8652) (w 0x59e17585030a9e 0x22a4260865506c1 0xb9444b805f0ca6 0x1d0a10fc2eb047a)))) (q (q (q (w 0x140c18d89df1af6 0x7c10f88a10467 0x98e119801e843f 0xbb2132c21f0ccd) (w 0xc9c41b823d0a76 0x194c45488591b0a 0x228c467821f00be 0x7c13284fd15b2)) (q (w 0x136a00fc2631142 0xd8c5d0421f85be 0x63c69e4263866a 0xa5445c418f8766) (w 0xb7e489823c84cb 0xc32175c1bf05ad 0x22ba176c1bf0382 0x2be41c7430d803e))) (q (q (w 0x332c5a443298726 0x107419c8090866b 0xfda207c42f1192 0x21c59780a5009a) (w 0x194c457404d88fa 0x141c45740a59152 0x113e3ad823c87ef 0x1d0a073c0e70479)) (q (w 0x33ac6e8808718ba 0x161c1b386931aca 0x311440988370962 0x8f43c789f102d6) (w 0x226442c83611a2e 0x194c45483d7003e 0xd8645188a1096a 0x235223ac4a51495)))))) (q (q (q (q (q (w 0x3e45ad4479803e 0x22465b8a8a88fb 0x3d04675894b1452 0x4b451b88710962) (w 0x1e2c3ff8ac288ff 0xcfe19f823c8a33 0x8f20ccc1990479 0xb0411e42bd857a)) (q (w 0x68e0d1823c8583 0x8f215fc2bf0479 0xb0c11e42e185c2 0xb16162823c8587) (w 0x3aa28dc9c10479 0x38c11e40eb854a 0x37606e823c81c7 0x8f2070c0e10479))) (q (q (w 0x3a411e42b98572 0xaee15d823c81d3 0x8f2174c2e90479 0xcb411e419d833a) (w 0xcbe197823c865b 0x8f20cfc19f0479 0x69c11e41a5834a 0xbe615282f8834f)) (q (w 0xbc217ac2a505e9 0xa940d442f1854a 0x6be15281ae8353 0x8f21a1c3430479) (w 0x2bac11e43418682 0x14b65d1823c8a3b 0x8f22a5cafd0479 0x2ef411e45d994fa)))) (q (q (q (w 0xd2e152834a8bf7 0x8f2060c0c10479 0x1fe411e460b943e 0x191662c823c8c3b) (w 0x8f2338cbed0479 0x1c11e46bf8e82 0x1bee65c823c800f 0x8f239dca4f0479)) (q (w 0x2ac411e474196aa 0x1f96520823c8eb7 0x8f23fccbad0479 0x343c11e483793c2) (w 0x22e65a3823c90b3 0x8f245ecd650479 0x3bd411e48cf984a 0x244e75d823c91ab))) (q (q (w 0x8f2349c6930479 0x346411e494b9526 0x246e48d823c9317 0x8f24e0cd010479) (w 0x157c11e47998f32 0x36615280d88abf 0x2ca112c2250479 0xa9450d40b3854a)) (q (w 0xe361c6823c938f 0x8f20e1c1c30479 0xc9c11e49e198aa 0x280e1528bc2864f) (w 0xd1a50dcc850479 0x32ac11e4347854a 0x285650a823c943f 0x8f2167c2cf0479))))) (q (q (q (q (w 0xa943124a2999de 0x1896433823c854b 0x8f226bc4d70479 0x22d411e48679212) (w 0x1f3e3e7823c916b 0x8f21bcc3790479 0x98c11e490997ea 0x25343298946847b)) (q (w 0x290607a8e6684c7 0x273405582350585 0x292e4cc809d070e 0x19a434c846d1335) (w 0x2241dd845e88db 0x293e2bd8c6c8d33 0x256a528c1830569 0x5944a94a7d8436))) (q (q (w 0xc2c4d189410a9e 0xc8c1be8b1f108e 0xb5429f8e2a9517 0x2e9c4aa4a938532) (w 0x95c558ce051533 0xc8c1be8b1f0532 0x2a2e54582ef1146 0x2ac255ec05500bd)) (q (w 0xc8c1be8b1f0532 0x379a558c2ef1146 0x15744a08a0b174e 0xbbc1be8b1f0646) (w 0xa8c54c4a0b867a 0xc8c505868f0c02 0xbbc451837d163e 0xa8e19e865312ae)))) (q (q (q (w 0x2af2347ca8b19b9 0x26ba505c7250e06 0x2a665078a8b86b2 0x1a3a558c30b1561) (w 0x90c51389550546 0x2c7c19182990e5a 0x255c17788a306fa 0x2ac415a42438ca6)) (q (w 0xd644d782a304ae 0x25640788a0f1512 0x90c16a80f51222 0x228c0dc83230532) (w 0x2c7c329895705de 0x3d44d78a0b06fa 0x2a2416a835901e2 0x24444ac8a0f0486))) (q (q (w 0x2c7c0dc83230532 0x255c17788a306fa 0x282c45142438ca6 0x2c7c329895705de) (w 0x11342e742a386fa 0x2a64151468f8c82 0x2a2416a80f101ea 0x24444ac871f1352)) (q (w 0x2c7c0dc83230532 0x255c17788a306fa 0x183c34742a38ca6 0xac40688cc68d1f) (w 0x2a2429f8a8b06b2 0x3d407881b90532 0x1a0c59289409417 0x180418589a3055e)))))))) (q (q (q (q (q (q (q (w 0x60413485c90722 0x26ac381805503ca 0x19a4505872d0e62 0x19443328a0f027a) (w 0x6e4488887512b2 0x194c4ab85ed0932 0xbbc451805f00d2 0xa64121895f0546)) (q (w 0x282e1be8b1f0646 0x1fdc71780210dfd 0x12640dc89551bce 0x1a0a010c8a30532) (w 0x4523fbc2af164a 0x19a430087f70556 0x26ac3328a0f0b92 0x1c0c02a81810e5a))) (q (q (w 0x34ec4a080690e62 0xa6416a87330dbe 0xa8c0108a0b0372 0xdf458f824312be) (w 0x17c191865312ae 0xb52010c2ef1146 0x344502424393e6 0x2a241ac8a928547)) (q (w 0x25520c1c1870306 0x185c702895f01b2 0x21d46c2884704ae 0x3660ec82990042) (w 0x148c5ae8a311361 0x61e344868b0c02 0x26a4381818300a9 0x36412bc71f0e4a)))) (q (q (q (w 0x24444ac82ab8372 0x2962332c65312ae 0x228c0108a89069a 0x1c7c4d489310cca) (w 0x314441147f7941e 0x1fdc0d8816103f2 0x199445180210522 0x257a3fbc931141e)) (q (w 0x21d43fb86171bf6 0x199445180210532 0x36144238931141e 0x8443a805f07fa) (w 0x1fde3348a5e8ccb 0x27ce131800112ad 0x16aa502c32d0585 0x13ec05f8b970942))) (q (q (w 0x13d410f44a180ce 0x9e01387bc843f 0x1fda18cc30f0631 0x15146a04a0b8532) (w 0x26ac27f4a318af2 0x25fc00a44ff944e 0x3ac4e184f30026 0x27f427d8d271406)) (q (w 0x280e32a892492ff 0x270c00a857712fd 0x13ec0068a1b0176 0x349c492400d93fa) (w 0x3443184fb0caa 0x342558e36801b 0x270a006c4fb09ba 0x15342a080150206))))) (q (q (q (q (w 0x375c26940bb801a 0x10ca20dc4d90836 0x222c1f2841b138a 0x2ec00684fb10c6) (w 0x2f142be86550956 0x13ba006c00d0caa 0x26fc4d28c391556 0xe36438838c8177)) (q (w 0x27ba20dc001124d 0x2f8460444d38bde 0x276a106c20d105a 0x6a2493ca2713e2) (w 0x171c26f8035046e 0x112c304497f8b96 0x270e18b8681199a 0x27164ab865312b9))) (q (q (w 0xc161948305136d 0xca60dc835513ad 0x1aaa4dbc65112b9 0x77a2b1c5630c1a) (w 0x29ac0f986ab99a6 0x3564014807b0956 0xef420f8419095e 0x4dc3f5856293b7)) (q (w 0x16a209bc877077a 0x356243bc4ab0126 0x7c40d449ef8052 0x23a4505899283e3) (w 0x196c4c8896b10a2 0x4dc00686550cc6 0x21dc67a4137801a 0x21de09b89db07f6)))) (q (q (q (w 0x21dc1f38bc502e5 0x18ea1f3c85113b6 0x11ec5c38ded03e2 0x28040598c8f006a) (w 0xf9c3f58d590c1a 0x4dc4ae89db077a 0x3244bf403594d6 0x33d20f8c3bd07fa)) (q (w 0x104423d81f11492 0xd43298b8707f6 0xd61de89db026e 0x136c01a82a51ab1) (w 0x125c1294035877a 0x334c49241378022 0x29ac257807b03e6 0x37c1d1841f0832))) (q (q (w 0x152409b8d151ab2 0xef401a8d030ab6 0x7c44f7847683e3 0xef401a8d030a92) (w 0xd40738d58806b 0x136c255856283e3 0xe8c21684330832 0xef401a8a1f1a2a)) (q (w 0x128c626425383e2 0x8941de8253026e 0xaec3554137806a 0x4dc5128d5914d6) (w 0x173a01ac03503e2 0x11a09bc611034a 0x3e421d8dbd14de 0x11e4df89a50ad6)))))) (q (q (q (q (q (w 0x7c61ed83151325 0x7c60f889cd1205 0xd4280850515b5 0x240c240868c844b) (w 0x1414280896b044a 0x6e40bb4253806a 0x6c40dc8ae4854b 0x214422e8a8c8577)) (q (w 0x7c4112890302ca 0xef409b825311d2 0x14044b584f712ba 0x4de68a80350a0a) (w 0x26420f8c6c90bb1 0x14141de813713ea 0x301c0d44137806a 0x5b4416817b052a))) (q (q (w 0x5944288803191e 0x5b4055882c82f7 0x8ac6f682350906 0x156c647880302f6) (w 0x29ac0b288510a92 0x1414280896b026e 0x13041fe8873006a 0xd4282850112d6)) (q (w 0x220c06f8c10826f 0x20b442884af052a 0x14144b5816d02ca 0x240c09b80350a02) (w 0x1414280896b02de 0x26c51f4035806a 0x4de3de802704fa 0x27e20bdc1b50639)))) (q (q (q (w 0x6d64df89a50ad6 0x2294112c479115d 0x94e2558bbe8457 0xbe04e8029005d) (w 0x32da13ec1a50585 0x2dc44dd43158112 0xe8e2ad8cb0863b 0x22bc23c82331149)) (q (w 0x228c70f8b5a8467 0x22bc66e88b10caa 0xf9e32a88ae877b 0xef4186c30d1131) (w 0x19741b08896877b 0x22cc32888ae86c3 0x38c0a543bd877a 0xd8420d44118102))) (q (q (w 0x2294451889f1142 0x22621b0c23308f2 0x5ac409441f884e 0x7c44c85651a82) (w 0xef44578479114a 0x22bc00f841e877b 0x10ee1f388a2883f 0x35343358e77052d)) (q (w 0x27c44d584c7074e 0x31c63f878f0faa 0xf5c25a8d811a2e 0xd8420082d6852f) (w 0x195c44b82970382 0x11f46da87970e6a 0x226c45588a3096a 0x15143a184610b62))))) (q (q (q (q (w 0x22bc32988a90aaa 0x148c20f85571162 0x8cc450889f077a 0x8ac18688af0caa) (w 0x225c5408e1e852f 0x7c44c8a3d0cae 0x8cc450841b115e 0x10ec11288a5052e)) (q (w 0x8962c08d32803f 0x7c45385e90149 0x224414d40a5913e 0x168214bc7430ca6) (w 0x10bc2a2829b0af2 0x8cc14b43618956 0x12ac1b08b95003e 0x194c56c801f07ee))) (q (q (w 0xa5e1f38233115e 0x101c063805d0ea9 0x275448084c70816 0x1e3c3c989f10ece) (w 0xf5c2d684b50836 0x1bf46738e6080bb 0x15bc2b883810852 0x225c32e88b30cd2)) (q (w 0x345c2748db51836 0x9ac05283d700ba 0x106c44d88ab113e 0x194c45485ad096a) (w 0x228c11988a1115e 0xa5c00f88a707ce 0x7e18684270456 0xff45ea805f15e1)))) (q (q (q (w 0x334428405d83ee 0x7de2a78f40814b 0x2572115c585109d 0x7a119c93b19e2) (w 0x1f043328bff1bf6 0x24ba135c05d152a 0x400f829797fe 0x2bc4135802105de)) (q (w 0x7aa135c1f700ba 0x7ae13586551116 0x3474135c65512ed 0x255a0f5c1f703d6) (w 0xc3600086530caa 0x2bc41b0c65f1301 0x7dc0f58263061a 0x13442918f1483d7))) (q (q (w 0xeac06a872d13e2 0xb440d883f0861b 0xa645e98391069a 0x7c4458291061a) (w 0x24ec4a6857d08a2 0x7ac0fb8af100ba 0x72c1b68c2e877b 0x7c14883bd0c66)) (q (w 0x7ac0fb894d08a2 0x4aa1dec05d1276 0x2846a1815d0206 0xe44743832b17a6) (w 0x2bc4148857d086a 0x2534228801f1116 0x17449d81eb03ee 0x1e044df8c568143))))))) (q (q (q (q (w 0x148c31e8b170c3e 0x118424d8f150c2a 0x2f940df81c1198e 0xd344e6838705a2) (w 0x34f40c7818d0142 0xef44c085ad0bd2 0x196c6fd8993061a 0x222c14c82c7024e)) (q (w 0x354578857d130e 0x2534228801f0756 0x17449d81eb03ee 0x432a86648143) (w 0x3bc1a6852a82bb 0x1ac07e810f09fa 0x1ae2d882c7003e 0x98c03582ef1bf5))) (q (q (w 0x7ac050815d10e2 0x195449d406b83ee 0x28602e80011262 0x57649d81670fcd) (w 0x1740ae80a1125d 0x200c3298ea68143 0x21446a0883e82bb 0x15dc32a868b067a)) (q (w 0x2842f4815d0a86 0x7c148885700d6 0x59e050826b0bde 0x19543068b310d0d) (w 0x281a0b3c06b02ce 0x5fc6fd41eb9056 0x26020bfc29105de 0x25744bb85e90166)))) (q (q (q (w 0x2840b381eb02fe 0x80c4aa41f780ba 0x7ac0fb801f0bde 0x28602e80a102ce) (w 0x44978bff04c5 0x59c66e815482cf 0x59e00f80011396 0x59c0f5c66512b9)) (q (w 0x34aa0b3c06b00ba 0x222c1b28cb3038a 0xabc34a871e83ef 0xe44052830b15d2) (w 0x7dc4c989cd19f2 0x222c4c08b7f07ae 0x3e40bf8af11276 0xa44050829900ba))) (w 0x44e58b6d02ce 0x2860f580b300d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,6235476935654773530676),(3,8412688192242478899252),(5,119860593524869),(6,123709488275657),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,38387195256942410892484649),(14,1013428677709635731),(15,1376296),(16,1121513967912951894),(17,15827878425727624454165),(18,7895661374394757357609),(19,515044718680813022298317660212),(23,8154397743111568760965),(25,116561655931021),(26,15369674953),(27,1031440876323504277),(28,139649050722388),(30,139103321989303),(31,262474119147017105703138943029),(32,127007486189744),(33,15975497418159247663142),(35,124826276785102180816584708),(38,69520614221783755847344273),(41,106115221553317),(42,10920936402533539455012),(46,139103322054849),(47,16711688264),(48,314468808837270880602240155676),(51,123709488226505),(53,9335065925025597415477),(66,71334740884036637108084869),(69,8117414164280441471109),(70,71334740861516989099909253),(71,8117504253867792375965),(73,1035950524204638342),(74,9187455929888497270838),(76,71938096854073946101915783),(79,837764099563708551),(80,9335065928873888112693),(89,139103723774005),(90,1270064574820999191),(91,138554371768461),(92,136903425425462),(93,124830113842981351662739478),(95,1117016417478754461),(96,118208037281844),(100,136904298537032),(107,68725181423645),(108,762646327728140965562447994921),(109,402911604102222175156457729655256865980422),(110,86321663205428),(112,117107988783156),(113,86321663090740),(115,117108525670452),(116,117107988668468),(117,702643465285042229),(125,262474421489161483201370275844),(126,3800484172986658922518),(127,12396644407632502292545),(133,136354543108253),(135,3800484176835083935785),(139,9335011868077516570652),(145,8191345273908451582099),(146,8117553784117240504468),(147,1491011),(154,139101979672721),(155,547232368628052524074869596212),(156,477902286114187410320435323021),(158,76775276079233289346818210),(160,138555177050236),(166,68007870329103000978653317),(170,9335079439123485098071),(174,119860593524838),(180,36875853429412795251048468),(185,16644833309),(186,139103590621397),(187,17114792038),(188,123709823844559),(189,419245490406791952519344049422618696253446),(190,959356339216719933),(193,6287861445940965755745994382032933),(195,626454483229311000294415999005),(199,257522057164249040121491521541),(200,125907840344228),(201,10773348927599370633253),(202,10773348923201055662084),(203,6004316231099598000573751083728900),(204,95119098552372),(206,92919806599220),(207,125905424130100),(209,828757449729155124),(210,125905692565556),(211,125905155432500),(212,774711505958502453),(213,1026915284316102788),(214,76775091562265601606492286),(215,1026915284114505781),(217,2150098843603716459575852614696964),(218,15237582622516415488022),(225,1139531663682060340),(226,1148554259522642124),(233,1035923583082487942),(234,1035927981128999046),(235,1035927981531652230),(237,38388006918185803495940137),(238,15101288605),(239,16644833436),(244,29319919527918515348176916),(247,127007486189734),(248,76473265890690620839968820),(250,1139534415682773193),(254,129757472956561),(258,126454307012673),(259,1806001728584532012),(262,74960522038528517447155728),(263,262472305758287684308461592617),(266,15033663553),(268,102266259734690),(271,69219305198682468769243342),(272,14093884498192760496175),(273,37783433282871452972195881),(274,123709823836361),(277,123709823770769),(278,1013428677172764817),(279,9335065929974743072916),(280,127001042673703),(281,103372308125991632708026390),(284,102266460979345),(285,32945590051500394952376348),(286,106115422724148),(289,2029367048981616689160),(290,108210298305266000844955695),(292,140201625485474),(293,4021840607618468773892),(295,1013427027905683604),(296,1720444885033271343),(297,1013431976244879517),(298,16644571292),(299,51344007465686460214930986561232511014),(301,623991603678498999639901225117),(303,1116984526607818884),(304,1117016417277452433),(305,14227914836),(306,7674768878700193783944),(309,15302582372),(311,113812205420694),(314,32038895664264827462058000),(316,123709823819977),(318,1031427680371900468),(319,8117436684477937197204),(324,869296994543485073),(331,64080447601123426092638249),(333,5152356030628971475908617729310921),(336,262463237633895815541051154436),(337,1387137825644027909),(338,1148554248112644135),(339,314474552673922235021151223861),(340,125907571605637),(341,2776734090993348431251102111081343949539287081),(342,8376949633909195151592244694401028),(345,487301963811353673864738312059618219671556),(347,1031445275242299525),(348,103916265185332),(349,9150657026126594252839),(350,103366442385460),(351,103366442254388),(352,101166076821556),(353,103365100077108),(354,846777896022474804),(357,38388006895679902000422967),(359,1139516820946174004),(364,9187487472685860585656),(366,106115288719412),(367,103366442131508),(368,136901614297140),(372,106115288604724),(373,11437445230550092996630),(374,2150190459327278751542655389589525),(376,864792845495894069),(377,136903425769556),(378,1116994424628641845),(380,1116998273120665653),(382,4095636594410358423596),(383,15385134050510213914643),(384,126941712344346214680379418),(385,563003285440004149),(386,139101174431906),(387,11363757346092111814709),(393,63473212966837899587181743815665393708),(394,936861434180247697),(396,15089999660526313381934),(397,123709756735701),(398,767581161964536707102078836758),(401,136902151184436),(402,307041168638461097597651427356),(403,106115221438516),(404,314473646274736963220765335593),(406,103916399468596),(407,139100906020916),(408,1720444882952609847),(409,56494339979131811446129349467662991366),(410,983027153613915862538475986967),(411,139101174472756),(415,103915459944500),(416,139100905906228),(417,139100905775156),(419,623988277804234892915739033653),(421,1135011021691519029),(423,14905446628856175190060),(424,139103590686877),(431,7674683293264038183045),(432,16644759654),(435,17114579119),(439,68916446482412814499717262),(441,105015642783906),(442,11437445226701668032534),(444,77077212084470798091427892),(445,17614096576441723353670966711050321941),(447,1540284404982276118),(448,37783433323421443952320585),(454,9335007370532249829428),(459,115465033918153988346748983),(460,16711753921),(461,119998505593084561550655492),(462,1139532766214004893),(463,113812943798447),(464,887298196832829572),(465,7859236316688510255249),(468,107599010100150317097787465),(471,255046176163273525740431646761),(474,11953868503918762827785),(475,13134568225872583925796),(476,3468402264857574285334),(479,1121520016569147575),(480,109961632350273),(482,63140865403074276630440289066939695132),(483,932341889620869256),(484,954875284611965060),(485,1026932878649892996),(486,1026937276696404100),(487,1026937276964839556),(493,4686035998007800373303),(496,12027736546106405347334),(497,14462706768234515324934),(500,1135037413527888044),(501,112713432309933),(502,557140121105158536195325837469),(506,69823362190001982730264615),(508,1035945575462789254),(509,1035945575865442438),(513,9150409305613543809165),(514,31133049971391630768676886),(515,886464203882927368394676707396),(519,66196547806157397262729348),(520,8117414155483543019572),(521,136352395419820),(523,123709756735696),(525,8322211925),(526,986405426919800972),(532,15053020595190753755202),(534,923326993851793540),(536,11437445242095434915881),(537,932334193106534532),(539,106115154329652),(540,986377388634980484),(542,12101532530700077006869),(544,936843840786145422),(545,15237402456538739040278),(547,1711436586065436741),(548,855785096552194183),(551,1013428127953821748),(552,454910296507981865),(555,257522056684557133011378012180),(558,106115556941876),(562,12101532538946816909380),(563,139103590449315),(564,31133049971391631775309844),(566,63473212974266446591045718230008610878),(567,9335174023513430982840),(568,1139516820946182196),(569,4612122915425703354421),(570,1139534415682797773),(575,9335065927771961303124),(576,959372835784204340),(578,8781663611061588770958),(580,12987079838376689000521),(585,628941248031083339339705532558),(586,1139534415481471184),(588,11363757328498919055401),(592,1117016417076060317),(595,8302034753247350726801),(601,32038895686787773938122796),(607,11363649242107861958661),(610,1139534415212552337),(612,136904298971337),(614,16644833472),(615,114360954527880),(617,126034243351505880654094372),(619,69219010019235597269631028),(627,100066027642934),(629,12544348973408069525557),(632,2576128491667288976621953020477446),(636,1121517267924459716),(639,126035128867268016761905172),(645,1139536614907257008),(650,221504915304395716508399673071129500783989385578487826),(652,15938549880221713530900),(653,846763051474583604),(654,851275997957562420),(656,138555176222816),(658,169876023050248),(661,1013428677307252886),(662,846777894210412596),(668,114860939934234693262360653),(670,2211045119104011747347490360803356),(671,11437553313092724973609),(677,101166680801332),(687,76472970819325192528101428),(691,56826646987983072070371293606833209348),(694,841831266642862133021472489478),(698,311992929976338370547801489474),(711,110513871790215),(727,314474552489432276285918773270),(729,314467903544966811121101479977),(730,17114791990),(731,1148554257374871568),(732,936828446482432135),(735,115464222261428487545389103),(736,136354543165649),(737,139103322153148),(745,314465182133603519358027825172),(748,1139514621251829812),(751,28320028710927873761723731219455199240286527176710),(752,1139533865390080096),(764,136901614182452),(765,1031425479670800436),(766,4685936918815998222391),(767,15237474523479968129046),(772,1639370194458083372),(773,8458230325791942949723785084305460),(779,1387177408264028189),(780,58033125377500208186433589),(782,8412544052311901675572),(786,824251650474549300),(794,1144045712428351662),(801,13208422760010325221414),(802,16979959860),(807,1927607717301207090),(818,9187442425136257884213),(823,1720444883154198590),(824,869298094457782324),(825,257519336601526065335468851208),(828,1148554257374871649),(829,32039670540121858879045636),(838,16644276321),(839,125907840139428),(841,9408623198495906701364),(844,584376917663376681140766351505),(845,115465919361883271307444302),(846,106115221553213),(848,77077433585028865186873501),(849,257522056942897136030431387656),(850,1117016417411662028),(851,1769950938648330244),(852,1787965337157812228),(854,129659803073003585993244677),(855,1823994134176776196),(856,1842008532686258180),(857,869294795519344656),(858,15385147558008749203476),(859,4612100396326377136148),(860,99135754568062822179741737),(861,126033542186047456325828627),(862,117658213949526),(863,68916889244802979571408948),(864,3547445),(865,136903694753975),(866,1139528367697264668),(867,74961592098329422049026198),(869,3318029),(870,1035927981531652233),(871,4686035998007800348727),(872,1769972931565568044),(873,126035017979635242799349786),(874,1261048031529304071),(875,262474119257666047147497807878),(879,3514649),(880,3547417),(881,3186971),(882,3219739),(884,3350811),(885,136354543165644),(888,3252517),(890,3350821),(891,262474118076930293647676858374),(892,3252519),(893,7859141733400089698356),(897,3481897),(899,3547433),(900,14352044320389790793794),(901,14499618272979467206722),(902,1783483730447679532),(903,140202833838225),(904,1819512527466643500),(905,1842030525603495980),(906,14942340130748496445506),(907,262472305868950137102397882384),(910,314473646274736963223181254703),(912,9408852904619978334365),(913,38386973855493776128655380),(916,139102180974737),(917,1531274456545517588),(919,3137847),(922,3547447),(923,125359158239381),(924,1878068121400131634),(925,139103321694260),(926,4685968444562810036279),(928,869295894025084980),(934,3547457),(935,7261914757906635710466344683380773),(936,136902083592256),(937,3252551),(938,119688268305299409180672066),(939,37782141979272091363778589),(941,1148524020200914996),(942,3252585),(943,14020088513049668362285),(946,3449161),(947,3481929),(948,117660629778461),(950,9408979010358152020125),(951,3318111),(952,14610298737421724516418),(953,1026900988382969956),(954,900800198816596040),(955,954843394345042004),(956,864771401797632064),(957,462804790350093481308189430285437289799686),(958,140202833838287),(961,1013431426018943123),(962,1139516821348786321),(964,1135037963283333292),(966,267426484357436314166170918985),(968,1139528367697559616),(970,1724912745834659862),(972,1139527816062410804),(973,16710983782),(974,12544240884268099321933),(975,8681183309035657821827841908973588),(976,1134987379439861884),(977,1143994578694602878),(980,1026874047126208553),(981,963850593599782998),(983,819735405523927094),(984,1035908187637710950),(985,1008886589873487968),(987,3121495),(988,3121509),(989,3481957),(990,869298643609600052),(994,3449191),(995,16644890750),(999,1139534415078629428),(1004,274854729019115366590001463342),(1005,2576175536713327825010979882065961),(1006,657604719426961424),(1009,1139531116745236680),(1010,1121502422705012788),(1011,136904298897592),(1012,13208364209366677250121),(1014,9150598488138067992669),(1015,1139534415280119956),(1016,51177427936563469212387987541813526534),(1017,9335065932723589333078),(1019,4686035998005518549021),(1020,8117436673482283974708),(1024,3137877),(1025,136354073264332),(1032,16644571233),(1034,27808503967451400672452628),(1037,1139547059462348897),(1038,38388006882169101574660118),(1043,869295895434543239),(1045,139103590686933),(1049,125907840344240),(1050,1139532212699037724),(1051,139102986444852),(1052,31133049971391631775154196),(1055,16644177949),(1056,1148541615004549255),(1061,125354795368545),(1068,1031425480274780212),(1069,139103590424733),(1070,1139536612759576738),(1071,139101979811997),(1073,123709488177287),(1075,959370085729984564),(1076,31133566511758590756855849),(1077,140200686092433),(1078,936862533557657745),(1079,118761551700173),(1084,13134563722822712729673),(1085,8117526762517462917253),(1086,1013431426018943109),(1087,15053034108739421585474),(1090,9335016377732846854230),(1091,846779544820154508),(1092,1139534415078695060),(1094,1878069770868924493),(1096,1148556458747240655),(1098,8412679184485817327657),(1102,1032518465439133596885661024309),(1110,38387232159456451411697686),(1114,9298118361792853803060),(1115,15385156547615750807578),(1116,1121515616844546100),(1117,1927609368179474524),(1118,9408636703796895031348),(1119,67103057689934427164221585),(1120,544751954929962656136533475464),(1121,68916889244805179399897220),(1122,9372008965414309183681),(1123,765114954325617065973741264949),(1124,986405429000249492),(1125,38386973855493776128262164),(1126,125357211287649),(1127,139102516387892),(1128,2150183032292206961375767593132052),(1130,67706967008232606685118516),(1131,1148554809278275729),(1139,436896998315450421),(1144,1013430876934693071),(1152,12544240881519320178708),(1156,990910679572783156),(1157,1031444175731146957),(1158,923334691171475592),(1159,9408695258289840373905),(1161,9408979010358152020020),(1163,2576175536713807476393939686580277),(1165,76472970675218801283579956),(1166,11363757335096324431892),(1167,3468402264857574301716),(1168,869299744127860893),(1170,136349240836228),(1171,15384998935372755279892),(1172,257517825333530544712203034632),(1174,10330568534580795875348),(1189,846777895552704564),(1197,767554863178799545422083964932),(1204,1071986468787331217),(1210,67102135271651103778979985),(1220,1387199398966370324),(1221,139101174308916),(1223,1013431976244936861),(1227,12618036868861838114889),(1228,1013423728363749521),(1229,1720444885033271358),(1230,1540282755446382614),(1231,12101519022650443767849),(1232,3416421),(1233,1387155418501275701),(1234,3383639),(1235,6288240255593688089911211581579286),(1236,3383607),(1237,3416445),(1238,123709823262815),(1239,421971238626495623837783361260723659489286),(1240,12544240884268099248157),(1241,8302007727800288780421),(1242,12655038443398636167190),(1243,17114513494),(1244,138548935098465),(1245,1396149973036736534),(1246,1531274456680013844),(1247,3383679),(1248,8449563658843489337396),(1249,940944446718709452740103675948),(1250,14362132566),(1251,76472970819351584565633077),(1252,122060489269405),(1254,106115691282594),(1255,13208364209916567396422),(1256,936845489248239751),(1257,977386677893398592),(1258,3481959),(1259,314473646274736963220564008998),(1260,15033172022),(1262,3210116313280856645670),(1263,123709555384525),(1264,125908376657972),(1265,138552828133500),(1266,37783433354932895636430868),(1267,1121465581347201065),(1268,869295894964830370),(1269,76473745596115678272225465),(1270,3837386685926659776550),(1272,3416405),(1273,1139537163924963430),(1275,3449173),(1277,1927609368179343420),(1278,123709353992393),(1279,13208364209366676987945),(1281,118207298977924),(1282,842263300809064500),(1284,123709823844553),(1286,139654687866966),(1287,16711139414),(1288,139103590645948),(1289,262470492037476332793191841836),(1290,959370087072161844),(1291,123157516656694),(1292,103366958029716177836752903),(1293,990910679572701236),(1294,64685353331873199203819573),(1296,314474552969101674194794111049),(1297,1139529467276009620),(1299,3416373),(1300,15369347124),(1301,12581062299975925776413),(1302,75263934301249864528281684),(1303,38388006954214600514904086),(1304,1148541614735728785),(1305,257522057164249056065618214932),(1306,15033884768),(1307,1139534415614607388),(1308,3514709),(1309,136902620020800),(1312,1261038134985129991),(1313,1400686560898859058),(1314,3383655),(1315,262469585527588075255755751428),(1317,306288694355671714567132127075807442116660),(1318,15384967400829514850324),(1319,8302039253547772117078),(1320,11363464594522804396052),(1321,1135037963283595461),(1322,123159664312385),(1323,314474552120465865215484370999),(1325,115465033918152339079282710),(1326,869295894495019144),(1328,1607853794636169276),(1329,1391681012522254396),(1330,7969952819276588228756),(1331,11437553318590417354790),(1332,4611924736697375571976),(1334,972890232944361608),(1336,3449175),(1337,846789374361613980964590379047),(1338,1724930340168548422),(1339,38387896201690914952200230),(1340,1387141674538803220),(1341,1711498158918287452),(1342,767575114309623100191906381828),(1343,4612235516959246426141),(1344,136904298799199),(1345,114859316620756203868667949),(1346,12581147876616525348872),(1347,139102919516317),(1348,1396149973036736550),(1351,3514711),(1352,4686022490505305563183),(1355,1531278304836354068),(1357,37783433354946639397535773),(1358,1711437685778513980),(1359,869295895434510493),(1360,66498041319243261519470732),(1361,16711442486),(1362,105565330874422),(1363,1499299),(1364,106114683756605),(1366,1135037963283595468),(1367,117660629868630),(1369,3468379737511575330854),(1370,139650862661729),(1371,116561118240852),(1372,869295894964748445),(1373,12544240884268099321929),(1375,1873531533537984534),(1379,999903583431532694),(1380,1400689311288639550),(1381,563000536660975669),(1383,8412616117598292582454),(1385,990909028627619987),(1386,32038895664264827462000656),(1387,1720480069539807342),(1389,16644833345),(1391,4612077878327770497053),(1392,38388006841633956350369812),(1393,37783433354950489835978772),(1395,12101528030948740333609),(1396,3210012724991399206932),(1398,15385147558010427047996),(1399,138551351017569),(1400,139104865665236),(1401,140202431127709),(1402,16980418724),(1407,15503720512),(1408,16912449632),(1409,1062184593451192378466970550292),(1411,5172638445672789334601694935941277),(1412,105563586043968),(1413,12886179937),(1414,2576128492271751832376175401181204),(1415,123709957480541),(1416,3210116313280722427957),(1417,1265559329550417942),(1418,26297162157928486757777430),(1419,841831266642862133021270769670),(1421,15385147564608570695757),(1422,89464347776934416285474824),(1424,15369674957),(1426,118761550749717),(1427,136352864796681),(1428,125908376912005),(1429,14430142548),(1431,7674638263315883761806),(1432,1139547060267884750),(1433,117110270566547),(1434,108202661339699891323461673),(1435,2535603289261842402432283144724521),(1437,122055791108238),(1438,15975159621249294188566),(1439,100065222598710),(1440,4612068869479248314397),(1441,15369609379),(1442,126454307012705),(1445,114859759342613973703311405),(1446,15973589168),(1447,10920940906132697063462),(1449,124825649627337670324174870),(1451,819740899793092629),(1452,1531292598621872157),(1454,107598382910852910686052425),(1456,16644177985),(1457,1117024113858846924),(1458,2810153),(1459,3468402264857574031380),(1460,869298643609600157),(1461,1026929028479910053),(1462,139102986444973),(1463,3800421137435417001991),(1465,314470321470415540720478142508),(1466,8449613206687674122437),(1467,1013428676904648840),(1468,136904298799288),(1469,38386604889075008240279605),(1470,7121298993149788831901),(1472,17114456257),(1473,4612172453921891459101),(1474,1022632168259496368033604354070),(1476,14093884496541143916583),(1477,1139532216055480416),(1478,11437553318590417379350),(1479,123709958062287),(1480,123709555400909),(1481,123709555400911),(1482,1013428677374484637),(1484,106115355779234),(1485,869298094524874897),(1487,15237906878391454023718),(1488,104466222637213),(1491,16980418748),(1492,1035945576267300947),(1496,4827783005190447967763901656973446),(1498,1117003217700716560),(1499,3837386685926659776553),(1500,9335034403677772824780),(1503,8302034749398523125917),(1504,1531274456545263635),(1506,1117016417478811854),(1507,1013406682913538184),(1508,8117414159882394960005),(1509,1139534415481471191),(1510,8781650092566125265041),(1511,15369609417),(1512,123709823844447),(1513,1139516821281816738),(1514,15101255881),(1515,1720444885033402430),(1516,468430991934283783),(1517,21104029996757999467943174895263260718),(1518,9371981930071911170222),(1519,905318642589204616),(1521,9335174022963675177160),(1522,170428463505427),(1523,16644759606),(1524,153941627289608),(1528,108202698242201285109932073),(1529,140201692881072),(1531,1139529467276402889),(1532,136354408882380),(1533,1148540514217754688),(1534,12618036865012607639574),(1535,463918595274367017),(1536,986407079945412756),(1537,7674750854955835465861),(1538,140200686092464),(1541,208924121587772),(1543,1711436584052031547),(1544,74961075566961964667256977),(1545,1062976519612522641),(1546,136353871487108),(1547,1720444884831576111),(1551,999903583431532686),(1552,1396146124343336982),(1555,1711436584052072507),(1556,16644497510),(1557,115465033918169381509677135),(1558,136903559987286),(1560,13134568226422474448964),(1561,1116979029653635204),(1564,15237433991081509568534),(1565,1139534415078727881),(1566,881516070503235683983752314957),(1567,11437553330685716389941),(1568,12101532530700077023273),(1569,108312969494662),(1570,1531292598487629853),(1573,10920940921525859852293),(1574,972891882211803271),(1577,14093884496543492988990),(1581,9150490380852599603345),(1582,113811265822860),(1584,1013406133157740684),(1585,269902968788186869195566759980),(1586,124826276812127629019258942),(1587,76471494859125663271723153),(1589,14905446628855839596585),(1590,981902380337037398),(1591,12101532542244949114885),(1592,1711471770773463132),(1593,8412688192242478907524),(1594,1540287703718486023),(1595,1531292598890307652),(1596,9150557956290641444996),(1598,1139537164662710374),(1599,1824004582758588422),(1600,9335088446316162588736),(1601,1616826354777866278),(1603,106115624304785),(1607,136354073288905),(1608,122408425186410819356295234),(1609,101717107875892),(1610,1139528367697477686),(1612,8191223658023996309654),(1613,106115490054289),(1614,11437553318590417354774),(1615,38385793119740276307787798),(1616,1121520016569172125),(1617,972888033719361671),(1619,68916741666351189388239046),(1620,2535563671855448907461402672087084),(1622,1720444885033402462),(1623,136902083264576),(1625,16980287693),(1626,76473745596118427521163464),(1627,114360954527884),(1629,792713258406576263),(1633,591766774650192435390859231254),(1634,11437445232199360462895),(1635,421967749342159459622661963987299036446724),(1636,936845489248256133),(1637,1531279404817883141),(1639,1540287703248609299),(1640,68916926151808524284928198),(1641,136903493492920),(1642,1720506464261365885),(1643,116558702215233),(1644,123709555335369),(1646,16980418780),(1648,32947139744644019507281964),(1650,13245230674814941315077),(1653,123709756670109),(1654,7674638263315883761800),(1659,139102516641949),(1660,139102516682909),(1661,56826646987983072070380302455825514500),(1662,272378244514564324466885181462),(1667,106115221495971),(1668,129757473218736),(1669,15839568035),(1670,1540353673946374166),(1673,123709958062281),(1674,125908377215139),(1675,1540278906820018231),(1678,1139536064413335652),(1679,1387141674270367764),(1680,2150098843603642681608405090615300),(1681,126035202730823648683679797),(1684,16644276241),(1686,1121514519011033236),(1687,126035018141776923609833493),(1688,1139534415280120004),(1690,136354543141080),(1691,864791189852258327),(1692,6936718951975306297477),(1693,10330559527381406916630),(1696,123709958094993),(1698,140202833731774),(1699,1148541614803345562),(1700,14093884498192558989367),(1702,262470492295739760873408970758),(1703,71637267500358471861739718),(1706,999919526551462030),(1707,139102986444957),(1709,140203706294462),(1710,30528587061584316315541524),(1711,123709823844497),(1712,972891882211819529),(1713,8302034751047790600349),(1716,139103321948317),(1717,15385134050509878386741),(1718,9150598492536652349652),(1719,136902083084342),(1720,140202833805520),(1721,8301958157414907936913),(1722,139654687866934),(1723,76774168810668620150923305),(1724,136904231075936),(1726,4501446954581060010003),(1727,72241804197143180798927044),(1728,31133234447846165530992660),(1729,1261054627659563013),(1730,106115221438621),(1731,2576128490155799620174094440783916),(1735,8781650092015966797969),(1738,1860038328989499447),(1744,31133566520765789206003734),(1747,1013431976714739913),(1749,828762948495523990),(1750,828762948495548566),(1752,123709353959581),(1754,12618036865013211799574),(1756,28412966863738020437475350),(1758,12618144956902162350135),(1759,1396163716931960851),(1762,69217054376098769127833685),(1764,15385147574503101579341),(1766,14093884498193632993367),(1767,2150190453584401461496005454520324),(1768,123709957972125),(1771,999917878961578119),(1772,563003285440045109),(1773,2576128491667288936085707345477676),(1776,16710942774),(1783,9408956494009014550685),(1785,136901412503606),(1787,16711139430),(1788,1008926177124515936),(1794,11363649242107862130708),(1796,116558701961237),(1797,1067474069576982676),(1799,1396163717401862197),(1803,11437445230550093045801),(1804,1139547607807819828),(1807,4686035996358532931639),(1809,11363649245956354228265),(1811,12544240880419607224340),(1812,106115221610672),(1816,1396149973305188390),(1817,14093884496543895789647),(1818,15385039467770274086965),(1819,1013428127954239645),(1820,12544348975607361216585),(1821,12618144960200965808201),(1823,89464348029149190027550728),(1824,1261054626384470024),(1825,107598235323386772274356229),(1827,14020088513050138288205),(1828,12101532530700077006889),(1829,8302034753247350694033),(1831,1842020080779714564),(1834,15385147574503235821645),(1838,1261055727171174407),(1839,188567720722440),(1840,1012738319093439253098075930628),(1842,8302030241949530955840),(1846,1711436585125814331),(1847,14093884496544365289527),(1848,9408956494009283035348),(1852,3468379745755697676296),(1855,227056332455986),(1859,1139516821348941981),(1860,1711436585126035507),(1866,1639370194458083389),(1867,855785096552431751),(1870,68010121106628711630241856),(1873,8302034753245067788304),(1877,136902620463176),(1880,31133566511758590756855830),(1897,13134550211474074664996),(1902,1139531663682060445),(1903,102266461036706),(1904,76472675441733133644497041),(1905,7261830578286269609536348251029510),(1906,105562780737600),(1909,16644276289),(1915,855785096552456327),(1917,21103644603738430964414112925221240876),(1923,1842018981268070406),(1927,20771337599840442171142088128733569045),(1928,126034354081518715711144013),(1930,123709958095055),(1931,67102135280663800927461526),(1936,869299194305134754),(1937,136351724003460),(1941,136349911523349),(1944,16644497534),(1947,139653010145345),(1952,15101296847),(1953,1062963875161702575),(1954,74959156772283884069601345),(1957,770030744659466993303550083092),(1961,16644178017),(1965,138555176239228),(1966,136904499511396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a1c052cd291059 0x222c2c089cd1a82 0x2840358b3116da 0xc1414882f480d7) (w 0x195444582c700d6 0x21e44b9406b8142 0xe3400f40a19272 0x1ac4a0826317fe)) (q (w 0x59e595805d125e 0x2cec0ac83630255 0x1f3a095c9991496 0x20da0b3c16700d6) (w 0x2e4c598417f80d6 0x262a0bfc17f0caa 0x157c79541eb80d6 0x1cec42841f78186))) (q (q (w 0x1954416865502c2 0xcdc344420380d6 0x2f401780ec861b 0x69c60a8a4a805f) (w 0xa24184802f0586 0x186c2098391071e 0x12742d38557061a 0x59c26083370afa)) (q (w 0x1ac32a82031116 0xbc5988a10805f 0xbe0358655066e 0x45404e80ef0255) (w 0x2cc4268878b0dc2 0x155c2a1859d0b3e 0x7dc1d588370a46 0x80c01789771236)))) (q (q (q (w 0xcdc445893b00d2 0x1740b3806b0caa 0xbe0f5801f02fe 0x21d45788323059d) (w 0x59c2608001005e 0x11fc66b402f80d6 0x176000816b1042 0x1b1205ec355141d)) (q (w 0x27cc2f48d69030e 0x1e4402e89410ca6 0x34742fc87e7005e 0x3baa076c5f90fce) (w 0x3b40178903119e 0x1f9a076c0ed15e2 0x2144362812b8bf2 0x59e076834302c6))) (q (q (w 0x59c47a812b1205 0x1da2095c02f0002 0xd0c0958847005e 0x2f8c48140ed81da) (w 0x32d2095c3fd0f22 0xd9a0b3c54f07fa 0x20b20bfccb3038a 0x2a3c0b584ef135a)) (q (w 0x5fc4c98c3f0e66 0x58c1eb88511dba 0x222c059898101f2 0x25720b3c54f02ce) (w 0xff42a78167196a 0x59e017812b01da 0x350409a8f41149d 0x5ac17d88231dbe))))) (q (q (q (q (w 0x1cb46628be5198e 0x25641638127113a 0x6342d6818f10ea 0x17a414c83ab08ae) (w 0x28ac423417f81aa 0x5fc291855709a2 0x25041d580d5017a 0x2bc432989f300ba)) (q (w 0xbc09581671a3a 0x31b202ec0ed0532 0x8bc343845502f2 0x170c17882b90fc6) (w 0x5544ae87e70a06 0x2ffc4f940bd8a9e 0x2f457888950ca6 0x7c1fe802f058e))) (q (q (w 0x2e2454440bd80ba 0x3b61ad89a9137e 0x2492095c2cb0835 0x36b428e894b05be) (w 0x59e6498ef71116 0x59c79180e30c49 0x1cc036892482cf 0x2c94340417f803e)) (q (w 0x63e2f48b5c830f 0x194c4c8852f04c5 0x194c4f941eb8ba2 0x7de68e85eb12ba) (w 0x43c178846f1a39 0x80e0ec837d058e 0x33743f9849b03e1 0x8be43a860d174e)))) (q (q (q (w 0x21d434281f10fe5 0x141e78c4c8597 0x16843098d4f0126 0x141c25586530d0e) (w 0x9a40218422859f 0x178c31f87370f96 0xb2c1e8847b0586 0x12ac16787f319a2)) (q (w 0x7dc2d689310a0e 0x80c1178d1d017a 0x2dda021c65312ae 0x142c255872916d6) (w 0x16449888230a0e 0x78c02a826904e2 0x764329895703c2 0x2e7c37f41e18302))) (q (q (w 0x10c16781e119a2 0x16b40dc802f11ee 0x194c4ab89550bd6 0x2f449884ab0a0e) (w 0x153c15c868a8087 0x2de428380430fde 0x2f44aa8931021e 0x2e9a021c65312ae)) (q (w 0x1fcc101849b03e2 0x10c3068cdd0a9e 0xbc47b887506aa 0x10e507865312ae) (w 0x18340b581fd1045 0x10c00f80c900ba 0x211a021c02f11ee 0x195c46e405d82c6)))))) (q (q (q (q (q (w 0xbc2021c04303c3 0x29520fbc6670cae 0x221434541fd8086 0x10c4a981fd11ee) (w 0x199419b87e48407 0x199c46e850909aa 0xff401080430cae 0x80c0fe88f700be)) (q (w 0x7f614483928087 0x2582101c04312b9 0x80400f422f936e 0x9c6148801e8403) (w 0x1a4a0cfc19f003d 0xa2626788bd19da 0x289c4d581871a3d 0x1ebc1d78772830f))) (q (q (w 0xb2e52e801e8523 0x30ca167c03512c5 0xbee0af815b012e 0x26ea11fc28b047d) (w 0x14044d943099592 0x76280801c86c7 0x50a012c0251261 0x536040852d029a)) (q (w 0x28d21b2c16f1049 0x1874053438d82de 0x59c07185fb0102 0x195c0ee8f2304c2) (w 0x532053c3770136 0x195c791414d81c6 0x29c553851d029a 0x195c41640a7871a)))) (q (q (q (w 0x29e053814d82d6 0x112437580890b71 0x25c220837312ea 0x200a130c4b11116) (w 0x74c0ee8cb70112 0x198416d899902ce 0x24920b3c2610962 0xdcc28e81a31296)) (q (w 0x222c130816706ee 0xe34053814d0cae 0x29c32b8eea814f 0x5362128572814f) (w 0x59e05382e11dd5 0x31740a780bf0291 0x1474043828d0882 0x526258837706e6))) (q (q (w 0x2e840448cb70431 0xbec04b86eb0882 0x12c420889251e46 0x224375414f8292) (w 0x147445f809b18c2 0x307c1af41a38962 0x1bac4cc809d1e46 0xbee2588555017e)) (q (w 0x51e08e80dd028d 0x5240d182fb029e 0x59c05382e1105a 0x29c170888b02d6) (w 0x29c170816f12d6 0x22043298924814f 0xe8400f877517fe 0x20345408d488293))))) (q (q (q (q (w 0xd540a7c2d70e6a 0x21940dc86510f46 0x222c329805f0f62 0x1eac07c814907fa) (w 0x1eba0a4c3a1003e 0x18da0b3c03d005e 0x84432981a38c6a 0x113421589250742)) (q (w 0x2b9a17dc69108aa 0x194444543778ec6 0xbee1d082fb1126 0xe360a48aa710c1) (w 0x280c0b387a10742 0x341c1778924875f 0xebe1d083af077b 0xff41f3c05f1249))) (q (q (w 0xe84501838c87e3 0xe340648924871b 0xe3617d83cb07fa 0x7dc34582b90fdd) (w 0x153c4458b790192 0xff4280838d111e 0xe841d782fb0796 0x5244f285f883ef)) (q (w 0x1ebc0be86690186 0x195c3d0860109ba 0x310c3338af51a16 0xe841d788651406) (w 0x19a453f417d83ee 0x1ebc00b83490586 0x154426c87a10c02 0x5f457a8d0b0cae)))) (q (q (q (w 0x82c621888b0a06 0x7dc1d083af042e 0x224c328892482fb 0x1eba0bec3a102fa) (w 0xff406486570292 0x222c20d8b430792 0x280c3d5817d0eee 0x114c2d541498742)) (q (w 0xf341e784ab0a0e 0xe840be888b0292 0x5f632a888a8293 0x82e1d081f78f56) (w 0xfc410bc16f10c9 0xae60a487b30742 0x194c3d88bff1545 0x1dd4492820b0742))) (q (q (w 0x5b43ee42b98572 0x8441e58bdd0526 0x222c32982b9003e 0x5243d986910742) (w 0x1ebc2fe88648423 0x8441fe865700be 0x1ec410581490f66 0x82e1d0888b0ca6)) (q (w 0x224a108c16f0ef1 0xe84445820b0ca2 0xae61778d068417 0xf241fe805f042d) (w 0xbee0b787b2842f 0xe8415c88650292 0xd2632a87aa8573 0x7c32b87af17fe))))))) (q (q (q (q (q (q (w 0x1dd432987b10572 0x85c10583a11a2a 0x5243d983a11686 0x24920a4c9250416) (w 0x13040b1883509f2 0xbea105c14910ca 0x55444585051a62 0x21940a484670f56)) (q (w 0x106c0fb420b8416 0x7de3d0820b0eee 0x17f43d980bd0191 0x1ec43d786510f46) (w 0x1eac44586530cae 0x119c43281f702fa 0xef4064c7a10292 0x3ac696892482fb))) (q (q (w 0x1eac3d4812d0292 0x52423383fd02aa 0xf9c0b387b3003e 0x55467c801682ab) (w 0x3243d0817d10e2 0x1144191847082ab 0x7a0bec88b00be 0x1dcc0aa817d077a)) (q (w 0x1e84064814908ce 0x55667c87a08193 0x1ecc0aa8165002d 0x1e8a00bc7a102ce) (w 0x195c32887af0bfa 0x5c3bc85030f66 0x10cc21c880302ba 0x2e2a0aac0c9085a)))) (q (q (q (w 0x5240aa84db02de 0x10cc3d080170ef2 0x280c3d540178192 0x280c5dc4017802e) (w 0x10cc21687a10872 0x106a00bc0170192 0x5ac1b240c996b2 0x59e275841a82ab)) (q (w 0x129a0bec42b1215 0x12a413241f78aaa 0x85e153841a8417 0x1e32132ce550835) (w 0xd1463342a78bd2 0xbee004835e8573 0x1c721a2c5f519c1 0x17dc3ec435f8c46))) (q (q (w 0xe362fa8c6286cb 0x106a09cc9210271 0x4c1bc43a194ae 0x4de22e813686f3) (w 0x9a1d7c31709fd 0x19a42df402788ba 0xf2e3ab841a877b 0x7c21e6c4b10b51)) (q (w 0x35446841f18d0a 0x63c33b8d2e879f 0x7c00185ad1d62 0x1e4c4ea87670e9e) (w 0x20e41fe85b10142 0x36d43c789a11da6 0xeac20d85e9096a 0x286141801e8007))))) (q (q (q (q (w 0x7a141c285003d 0x66400f4285850e 0x9de13b801e8333 0x7a143c28f003d) (w 0xbbc00f428f85ce 0xb8e171801e85cf 0x7a174c2e9003d 0x9ec00f42938526)) (q (w 0x1e603c801e84f7 0x7a039c073003d 0x1c400f406d80da 0x6760ce801e80e3) (w 0x7a177cc93003d 0x72400f41c7838e 0x72e0e5801e8393 0x7a0e7c1cf003d))) (q (q (w 0x68400f419b8336 0x1de03b801e8343 0x7a0f6c1ed003d 0x73400f41f383e6) (w 0xf9e2fc801e839b 0x7a0fcc1f9003d 0x7ec00f41ff83fe 0x7560ec81d4803f)) (q (w 0x6aa0e9c1d903a5 0x7640d441ab83b2 0x7ee0ec82f68353 0x1f203dc1d900f5) (w 0x76417c407d83b2 0xbd60ec82f485ef 0x172a0ecc1d905e1 0x8dc0d442f1833e)))) (q (q (q (w 0x137a17cc5c70b96 0x52465080eb0292 0xb8c1c940eb924a 0x24921fbc27107e3) (w 0x1eba075c0eb0a06 0xf5c6de84018cae 0x107e02f86530f62 0xb9c17282f90521)) (q (w 0xa5464383930616 0x5b44cd87dd069a 0x15ac20f8a8f1016 0x1ec41eb8149002e) (w 0x280c3d5805f0ca6 0xa4432887a28523 0x3ac3d98779124a 0x3ae07587b302de))) (q (q (w 0x195c3d7869d1621 0x9c4173805f07ae 0x3ac3bb8a030f56 0x1e8a148c6530f62) (w 0xd543ee877511ae 0x2c44574816b07ae 0x1eac32987b101aa 0x37643d983171406)) (q (w 0x100400b80eb0eee 0xf32148c2910ef2 0x141c20c80938126 0x5ac3d987dd0956) (w 0x1dd402f87791bb2 0xa4417c877308a2 0x3ac3bb89250ca6 0x3ae0a480171406)))))) (q (q (q (q (q (w 0x108c20c809300f5 0x2de4255850707ce 0x1ee32980eb0292 0x1ec3ba8bff0801) (w 0x24e32987b109ca 0x1ebc148c0f90005 0x24c17886570ee6 0x3ac0a4807b0eea)) (q (w 0x24e27286530f62 0x19443d7812b0f45 0xb9604987b30cae 0x1ecc172805f0421) (w 0x8dc0fc40938126 0x187c0d886390f12 0x17a45108da10423 0x15ac3bc827100be))) (q (q (w 0x19443b987a30bfa 0x19d40a483e705e2 0x194c3d880eb002e 0xf6c3d1414981f2) (w 0x2ffc02f87790ca2 0x194c3d880170292 0x5261f38666802f 0x140c03d877517fe)) (q (w 0x1ec407580170f66 0x24c3bb84e50ca6 0x24941a489250802 0x1ee05b863c802f) (w 0x204049c293178d 0x45400d82b0846f 0xb8c165401b81a2 0xa0c03980ae8597)))) (q (q (q (w 0x2f0435740838106 0x1e6c4c342e598fe 0x261c02f88fe85f3 0xf3631089ce8693) (w 0x1006142827b0431 0x54008800b002d 0x183c1e185ce8017 0x5613886408023)) (q (w 0x5220fc2930c81 0x274200ac4a50c1e 0xc40d444239542 0x183c2e6845f046a) (w 0xa403e4031894a 0x641aa810e8053 0x6a61b583f0821f 0x39c5328c011bf1))) (q (q (w 0xfc602d81e486d7 0x109603b8071002d 0x138a213c65112d5 0x2ca21e1c55b0786) (w 0x3e407e442d8342 0xeee1dd8a6c885f 0x7c0548235035d 0x328c149805100ae)) (q (w 0x5a002c005095e 0x57c08e811f013e 0xc4453c405182b6 0x31ac1a78e3080af) (w 0x1b465d409f84da 0x5c14180870153 0x2f5a0d7cb3312ea 0xad211ac3570c46))))) (q (q (q (q (w 0x373c159426d8a4a 0x14a433b8169053a 0x28e41db84cb0c0a 0x1c943938a450f76) (w 0xad41d883b30e3e 0x16b42f581891466 0x39720b4c41b096a 0xa7607b83df1626)) (q (w 0x2984302818d0b79 0x31d20c6c31f0c0a 0x73416542b38ad6 0x664100434f80e2) (w 0xec60e4804b0432 0xede0668cf910a9 0x10ce2a985430015 0x23d4017803d11b5))) (q (q (w 0x18441428640886b 0x260c5ff88ea850b 0x10ee24d8bf28873 0x169a1d8c3b103f1) (w 0x2a224c5410af2 0xd2c31a444d8936 0x2a229c3910c7a 0x13d45c8831b1726)) (q (w 0x117e1ea8bf088af 0x193425d82a319f5 0x16140054467932e 0x277c238c31b08df) (w 0x16a42c1800a88ef 0x14044fe84ab0892 0x11e62808d128893 0x105c2d584590015)))) (q (q (q (w 0x16a2033c4fb00ce 0xaf222cc9df08e2 0xd0617783410332 0x270c0ca86f10fa5) (w 0x11ee04e800a832b 0x10ec005447d8882 0x1b4a21dc19f0d1e 0x1b4408c866d053e)) (q (w 0x46613987190dca 0x4c004800f002d 0x15c1a283ae8013 0x10842a283ec801f) (w 0x2425680791c96 0x684154401389f6 0xfb66ec88de8553 0x2be0438283015d))) (q (q (w 0xa0e0718bc90585 0x8fa13ec33f04f9 0xa6424c4421810e 0x120e1888c0e88ff) (w 0x342224ec3450cf9 0xdc46ad44a38c22 0x12b62a3800a894f 0x1cc0a2811d01d5)) (q (w 0x24342ad808900da 0x67c00f40eb8526 0x39607282b689b3 0x2b6486847b0159) (w 0x127c00542b78526 0x11ee149890d015a 0x273226dc5130e15 0x1e1423d81f30572)))))))) (q (q (q (q (q (q (q (w 0x241438a87060a 0x8fc01985ce83e7 0x66e308819b0067 0x3c84005811f04dd) (w 0x2419e8a8710be 0x126471183448573 0xabc19282b08933 0x137602c847a864b)) (q (w 0x323c5da82b71059 0x137e5998016856f 0x2592275c58d16e9 0x68400f44f798fa) (w 0x13e62d989168343 0x2243078cb70345 0xeb40ca41a38952 0x35ac261891c832b))) (q (q (w 0x130e40688050d82 0x200a27ec6130d0d 0x129424d84ff9392 0x25ac4a685811c6e) (w 0x2a285c65502de 0x14962c08dd11e2a 0x13160b584c51059 0x150e32a816f12d6)) (q (w 0xd542d684c308d9 0x19a429b8529122e 0x13944c0866311d2 0x26440b78923130e) (w 0x197c32a850b0a86 0x1df46e8800a8987 0x15fc29181dd0a17 0x19544b584c31326)))) (q (q (q (w 0x130e32a8eeb02de 0x11d45e588f10015 0x23e4297890488eb 0x151e17386668a87) (w 0x95a2a9c54311e9 0x1cbc71942578372 0x15c1588a130306 0x19a454881b90532)) (q (w 0xc7c528418388fe 0x130c67c89028abf 0x158e32a896b0d1a 0x355a2b9c36d0721) (w 0x253429888510a46 0x1954481896b0ac6 0x24840ad45318986 0x24081811d15a6))) (q (q (w 0xe4404589cc8ac7 0x22e0048d8504b6 0x21ec04080731181 0x4e40a245798012) (w 0x2406f811d15a6 0x27345fc8d548b07 0x1b4106820b08f6 0x30542c18017012e)) (q (w 0x240b6882d0af2 0x240c291896b129a 0x14bc29a88510986 0x34822c6c96b1322) (w 0x11fc0c182a306b2 0x6e412b8a9114ee 0x108a0c1c2990cd2 0x108e00484a90112))))) (q (q (q (q (w 0x197c4c0818317cd 0x24ec49189870076 0x13ac2704183806a 0x60c00b80df0ac6) (w 0x645f340df81ca 0x664bb865f1302 0x14d4428859501be 0x14cc293852f129a)) (q (w 0x163429184c31206 0x19544b585311322 0x1641058b2681bf 0x60e32d899281cb) (w 0x23a206fc65501be 0x87a01ec02f007a 0x253210fc5770afa 0x2644428853b08ae))) (q (q (w 0x130c48180df007a 0x37440ee880288ff 0x241718a9e8987 0x169c24d84c289d7) (w 0x37c291847f0987 0x37e32a80df0b02 0x30540408073078d 0xa1e143809d02be)) (q (w 0x15e460a8583002d 0x25ac0f98f52878f 0x298c68f41f383be 0x156c2a4800a88ff) (w 0x317405483c70a4f 0x25ac0b6882d010e 0x54c10640a984e2 0x2fe463c84f300e6)))) (q (q (q (w 0x2d34004882d139a 0x1340438c5d0c6a 0x2a4288816d105a 0x9c41c88573139a) (w 0x264c334847f0616 0x37c4b581df0cb6 0x2a600481f31322 0x35542a48097078d)) (q (w 0x54e5fc82870016 0x7ce2ad8423078d 0x48405781031931 0x2ed42578c110b12) (w 0x2a40b6882d056e 0x240ef827112d6 0x40e0f981528153 0x1c32054c65f0151))) (q (q (w 0x200a0a9c311063e 0x2734464808718ba 0x20b40f981031242 0x30c06a894d02da) (w 0x77c138896b0152 0x25ac4088be70012 0x27c43958e048153 0xda417a4103944e)) (q (w 0x7ce0048b9b190e 0x83647482f50639 0xa6407a80f10bbd 0x248c4c388e9041a) (w 0x37c23f8be6850f 0xc7632d89930cd2 0xac44e681810841 0x23a417a82990716)))))) (q (q (q (q (q (w 0x18043318009052a 0x37c51389ab0cfa 0xc2c32d89930cd2 0xbf456b43c7863a) (w 0xa1c29f838b04ae 0x248c4c388e905ea 0x1e9c40284890cc6 0xc4418f83c70e5a)) (q (w 0x20b414a831d0616 0x196c4c9866902da 0x77c49d8cf91322 0xc7606f896b0152) (w 0x196c4c980350031 0x2a4481831d0033 0x79218ec96b02de 0x26ac381848304ea))) (q (q (w 0x2a442f6872d0e62 0xa6411181b906ea 0x261c06f83610cd2 0x33e44c8893b00d2) (w 0x2f9c481865b1326 0x25ac00c816d021a 0x25ac0ef831d02de 0xcf40f940198152)) (q (w 0xe9c1c641f39206 0x134433e8489096e 0x27c44d587ad0996 0xc7633486db0dc2) (w 0xac08f823f0431 0x32dc014807d0286 0x12a4044860f13a2 0xae00482950416)))) (q (q (q (w 0xe2c4e6865f0099 0x2fe4279866305ea 0xc7469d80ef0056 0x2644181831f0616) (w 0x196c14a899303e6 0x11444bb816d105a 0x248c06f893b0a22 0x253406a896b0152)) (q (w 0x240c0b988510032 0x42415c404d8012 0x2418282f506d2 0x1934151824a8213) (w 0x26ac26584d10cfa 0x50e06a8a2713e2 0x1d740f38e170be1 0x26bc3868275069a))) (q (q (w 0x3d429f838b0222 0x261c47482f5041a 0x1c0433189031246 0xff406f81430e5a) (w 0x264c08489910cd2 0xa5460880b10cb6 0x2c641684af1206 0x1c9c3868a390669)) (q (w 0x23a410682870a7e 0x40c3968923130e 0xa54058866301aa 0xc7c185816d105a) (w 0x4244c883030622 0x2a406f865b1326 0x214400c894d12d6 0x5bc026890302e6))))) (q (q (q (q (w 0x2410c401992d6 0x2a600489cc809b 0x1472058c0091571 0x243de41038012) (w 0x4460048b688213 0x27a20a1c009086d 0x245e941738012 0x7ce00485d883cf)) (q (w 0x2e62105c0090df5 0x243ad420d8012 0x92e00489128433 0x1a4a143c00906e5) (w 0x2454f42b98012 0xcd60048f16863b 0x3b7219ec0090d41 0x244ba43738012))) (q (q (w 0x10860048ee0878f 0x21720e1c0090385 0x2411c44238012 0x4f6004813c8473) (w 0x9fa21bc0091b09 0x2409c427f8012 0x96e004825a8273 0xc9a241c0090e81)) (q (w 0x2418243278012 0x4de0048136860b 0x9a0f8c00903e1 0x243b640278012) (w 0x7f600481fc8953 0x922144c0090511 0x2402842498012 0x6be00481ae80a3)))) (q (q (q (w 0x100225bc00916f9 0x241d844018012 0x12fc35481528013 0x1b040768be50daa) (w 0x1e2c3c087350dc2 0x1adc14c83ab09a2 0x104a1d8c66901aa 0x261c1d889770336)) (q (w 0x24ec35b830b1246 0x60c1a6894d01aa 0x35435b830b0722 0x264406f8457129a) (w 0x240c1388019007a 0x23a41718e288337 0x66e48182710336 0x66c25580671a11))) (q (q (w 0x19e00c890304e2 0x19020cdc4570031 0x20b430084b1052a 0x214433481611536) (w 0x253432d84371326 0x23a417a82990336 0x64481803d1322 0x2532033c66300ce)) (q (w 0x87c23a419b9596 0x19a10fc4f50a9e 0x131400c43b19dd6 0x4345c6401980ce) (w 0x1b0433188e9123a 0x264c54e87ff0e6a 0x19c18b80df0cb6 0x661d880191322))))))) (q (q (q (q (q (q (w 0x2c405080a9071d 0x28654284d080cf 0x11fc0c3810d157d 0xc5c14c866906aa) (w 0xec62a6800a81bf 0x80200cc6550031 0x2382209c1f90d9a 0x2a228c8db08a2)) (q (w 0xfb447541a38346 0x13dc10243ed91b6 0x251c6ec898288eb 0x13165658942897f) (w 0x13ce47181db1305 0x25aa27ac11f0099 0x13de2b2856b04a6 0x12ca28ec6eb0b45))) (q (q (w 0x15bc4df899b04a2 0x2a3c00d85668a63 0x1cb43998a270dbe 0x1b6432685fe8a6b) (w 0x26942ba899c8a7f 0xc1c588871f07ba 0x77a2a4c41b062e 0x77e481803d19f2)) (q (w 0x6c2ed82ff198d 0xa6416a83311506 0xcc665689ab0cd2 0xd7423d84db0e7d) (w 0x45402b805900d2 0x9bc04c84f486bb 0x11046648f23124a 0x107204cc49f013a)))) (q (q (q (w 0xe2c4018f230272 0x2b9c17180eb0af2 0x26429384e3074a 0x23a4599835d0186) (w 0x187c1a682950662 0x32b44cd8e33105a 0x202c29c816d0442 0x1b044d587670f4a)) (q (w 0x2a3c42887350dc2 0x1e5c3c78793134a 0x15ac287823302ca 0x240c4c389230b26) (w 0x26040ef89910cd2 0x4e649d801912ba 0x148c258822b08a5 0x11fc3008b27069a))) (q (q (w 0xc8453f8a6915d2 0x264c3348851019a 0x2ffc13882991322 0x644ae89811276) (w 0x110c5548d1e8443 0x45436d86d9144e 0x10ac24d86a486bb 0x1cd40c68cc6883b)) (q (w 0x1e5c1ac85ad0bd2 0x54119830912ee 0x248c2d386a50aca 0x19a45488299130e) (w 0x644ae893b17fe 0x13fa00ac0c501a2 0x540c6c4a50dd6 0x9c41eb8b2706ba))))) (q (q (q (q (w 0x644ae893b17fe 0xd72119c551083a 0x12c4352801501ca 0x9c411085510466) (w 0x25744c083d717fe 0x264c4c8893b0032 0x29a429f8114802b 0xa5471482e300d2)) (q (w 0x24ec4ae80cd107e 0x123c5b942218032 0x15c2af8e3b081a 0x289c4d28b530ece) (w 0x45436d86d90dba 0x8ce2f6806907ae 0x25dc3c485ad1985 0x169c35285651642))) (q (q (w 0x17b4428855107ae 0x634184c93b1302 0x30c13f83910672 0x2574491882d0466) (w 0x26444c080191276 0x6364288551083a 0x12c464383390611 0x2144275818d052a)) (q (w 0x5447483690442 0x2644481813912d6 0x644ae898103be 0x1bac6a040159326) (w 0x1c3a09ccb2701ca 0x20fc0b2896b178a 0x25ac0758f52831b 0x18bc1ae8d5b0186)))) (q (q (q (w 0x3014401811101ca 0x9c40c6885115e6 0x644ae83d717fe 0x16d41b88b811276) (w 0x564818981002a 0xb546dc84bb0a69 0x14e436a8a830dee 0x1fd436c871f0f4a)) (q (w 0xa642e88b0d0176 0xd641ad856b0cd2 0xfd465640bb8d9e 0xf644058ab30d36) (w 0x1aa43f08a8f0076 0x2a0c38687130736 0x31415687f50e3e 0xd6c1ac80bb01a2))) (q (q (w 0x1744334856b0d9e 0x248c47487c70532 0x2cc4c8893b130e 0x54330801912ba) (w 0x180425886408177 0xa645348a7f164e 0x15c54186f681cb 0x1b6451389ab01da)) (q (w 0x90c08a83d90db6 0x21442a8813906ba 0x24ec4ae898701ca 0x19a447482990032) (w 0x2cc4c885d104e2 0x2142072c01912ba 0x1a417a8a69086e 0x3b647482991276)))))) (q (q (q (q (q (w 0x22e138842d0115 0x37446a0840f1005 0x52a09cc551083a 0x129412d8641016e) (w 0x4e4375857b02fa 0x214421b85510116 0x257405980c3019a 0x264a045c2710032)) (q (w 0x3b4045865901ca 0x644ae80b31322 0x5405d896b0cc2 0x9c455440159206) (w 0x1c9c1078e0f1346 0x23a458184730e66 0x35448189871246 0x22e00c895d0836))) (q (q (w 0x35429788cb1e61 0x2ee00c895d0836 0x269426587ed1339 0x34ec36d86d913e2) (w 0xda405d896b07ee 0x253406a84b50116 0x24ec481895d002a 0x4441c540158032)) (q (w 0xb6c0e3868d0117 0xda4077827105c6 0x240c00a80f911d2 0x240a05dc01912ba) (w 0x124c1e340e59036 0x26408883390136 0x3d4c30f8295190e 0x164c1b489931442)))) (q (q (q (w 0x2ccc32e893b12ba 0x17b400c816510a2 0x3944c889811276 0x3e447480ef0176) (w 0x64481895d002a 0x5407c88e90cc2 0x18d204cc01912ba 0x321c1a58b4d0e1e)) (q (w 0x2f146a086eb052a 0x21440b0882d1332 0x374436340bb807a 0x29141e6846681cb) (w 0x1efc3da86c1134a 0x62446286010b7a 0x129459089770b5a 0x161c3758993087e))) (q (q (w 0x154420e80e50aca 0x26041eb85ed0176 0x24ec4ae89871246 0x25ac1fb86610032) (w 0x23a41b480ef0132 0x644ae801501f2 0x1c8c79840999206 0x35407c88e90a5e)) (q (w 0x644ae83d70836 0x1b040bd85e28177 0x249c3c5864b0f86 0xc8429d80c91682) (w 0x3b620d84b501aa 0x2fc07285c10b55 0xfdc2f680ed10a2 0xf5c05d896b0a56))))) (q (q (q (q (w 0x24ec4c389231302 0x23a41b480f701de 0x240c4ae801501f2 0x6404c850d129a) (w 0x5407c88e90cc2 0x331a00ac01912ba 0x1cd417f801b1506 0x20143fa86d90e3e)) (q (w 0xd646e681b5101a 0x264c30f86690d9e 0xce419e82410f12 0x261c49183910222) (w 0x257447480f90532 0x26444bb85ad0032 0x1ccc5478c748037 0x2a0c3888cc70d5e))) (q (q (w 0x31402387f50e3e 0x15ac334829901a2 0x11e367835906b6 0xd341b886cf1325) (w 0x214467c89910036 0x644ae803502ca 0x9c400a898111d2 0x3f44bb401b9206)) (q (w 0x239c4a680350036 0x257447480f9002a 0x116200dc9810032 0x343204cc4ab0a02) (w 0x2fc38f8d6d134a 0x12dc185839f1346 0x214413880f90722 0x2644a6829915be)))) (q (q (q (w 0xf44c8801912ba 0x16b4691872c8177 0xdc41e78e0f1326 0x253425a80bb069a) (w 0x25744c389230132 0xf44c8801911d2 0x289c30b88508177 0xdd417a872d086e)) (q (w 0x25ac01e89910176 0x5448189810036 0x257447480f90532 0xd34367401b8032) (w 0x96c60283911326 0xd41388991086e 0x59442888e7129a 0x644ae80b311d2))) (q (q (w 0x2ec17a84368177 0x2a205dc16510a2 0x18ac40184b707d6 0xbd4138863f0082) (w 0x2b7c4288ceb086e 0x25ac2558099129a 0x6c05989910176 0x644ae88e90532)) (q (w 0xb2a00dc0151206 0x22c00b81c700ee 0x9c41b4868d1666 0x54481834f05c6) (w 0x31c44c940418036 0x28e43fe81a90716 0x253420d852f02ce 0x257413882e30082))))))))) (q (q (q (q (q (q (q (q (w 0x240c00d83690032 0x5b462d882c8083 0x1dc14a8f5280ef 0x5944288b3300ef) (w 0x22e00d80151206 0x3734289853916e5 0x30144c985910cd2 0x55c2b2809b0222)) (q (w 0x3c8c08e826f02b6 0x5944288c031822 0x15c41684af052a 0x1e9c3fe816d0abe) (w 0x27c451c86c1137e 0x106c0b3878b0f02 0x104045894d01aa 0xda400a89231302))) (q (q (w 0x25742c989030036 0x14c436b40418032 0xc4418f8463088a 0x7a45718781008a) (w 0x59c10b83b90606 0x25340f580d5096a 0x264c334856b0116 0x174405989910cba)) (q (w 0x644ae89870082 0x6c163801507fa 0x140466c8bc48083 0xa5441f404584f2) (w 0x26445c186011a12 0x644ae84b5007a 0x20cc1cf88028117 0x12dc185816912ee)))) (q (q (q (w 0x25744c389230722 0xe245d040b38032 0xc7467580b3041a 0xfdc255808b10a2) (w 0x1144a680d506d2 0x6c020896b1852 0x2d8a00ac903002a 0x1f8c31c864110de)) (q (w 0x1060b780148037 0x52022c17f08f5 0x3bac00a408b95b6 0x1bac1ce88028167) (w 0x2cc2a7841d09fa 0x22c00c899115e2 0x1544579850a8177 0x133c791833481a3))) (q (q (w 0x2a0c08c40e5815e 0x91c51389ab018a 0x327c517872d15d2 0xa6407c8c3f06aa) (w 0xaba062c669062e 0x1b6451389a517fa 0x11208cc1150db6 0x3544a68b331392)) (q (w 0x89c1de87128273 0x26fc3a5805710fe 0x1b7c51386b5075e 0x45413686db0db2) (w 0x14342d14057862e 0x5fc04e81af0f06 0xf1c0578b2f0106 0x4e402b80ef0107))))) (q (q (q (q (w 0x15bc2b880c511d2 0x644ae89871246 0x2cc09685650176 0x20b4149808b0962) (w 0x143209cc01502d6 0x12c46b88157931e 0x23a411b80e482b7 0x15bc09c80c500b2)) (q (w 0x20b4258815b1326 0x644ae898702d6 0x159405d808b002a 0x16a2072c0b3025a) (w 0x2ffc0ed413982ae 0x2a7429e867e82af 0x100c1e341678cd2 0x1f20bdc37d068e))) (q (q (w 0x27404b8803010a 0xa345978e0b015a 0x25342a889c902f6 0x159433a80c301aa) (w 0x2cc0b5882d0962 0x3940ab88e90116 0x257400a893b0176 0x23440140858032)) (q (w 0x382c0a2802d0242 0x2f1c05f802900fa 0xa345978087013a 0x3bc1e382610053) (w 0x55c474808500ae 0x2cc0b5882d0962 0x25744c389230ae2 0x159405d808b0032)))) (q (q (q (w 0x39417b893b00d2 0x2d8202bc01506fa 0x264c059808582b6 0x22c00a801900ae) (w 0x5fc11b40578aca 0x652046c1011e46 0x293471a82b5044e 0xc5c51389ab075e)) (q (w 0x30ac1b28cac81cb 0x1e3c40283bd132e 0x30c07241578e8e 0x66c25a852902ae) (w 0x5445998145129a 0x22448680ab02fe 0x161437580bf087e 0x12c4149808d0106))) (q (q (w 0x387c474816b105a 0x24ec4ae89230cd2 0x5405d83170032 0x20e04580b300ae) (w 0x264c042c5870109 0x22c00a80190106 0x62400740838166 0x157c15a844b04a2)) (q (w 0x289c35a83af137e 0x3e18b86db0db2 0x74a014c4b10051 0x198416d86eb062a) (w 0x9840148287078e 0x3c08a40ab8962 0x5142a8894c82a3 0x47c0a880c301aa)))))) (q (q (q (q (q (w 0xa40408cb7009a 0x2ac07781051e46 0x2cc0b5882d0962 0x644ae8e1f11d2) (w 0xbdc02b80bb0116 0xa600a837d0106 0x22c00a80190109 0xa605980291326)) (q (w 0x234041c57b078d 0x23a4059847b015e 0x2ec00c895d1c3e 0x1a402c8057002a) (w 0xa459384b11276 0x71409c40578116 0x15c4c980b3121a 0x2c9c03484b10526))) (q (q (w 0x24ec045802900b2 0x7d457840298032 0x13dc254899280af 0x25744c88af10aba) (w 0x148c565408b8aca 0x5400c808b0b4e 0x25ac129894d0956 0xa42b280b30082)) (q (w 0x15c61d86ea8117 0xadc057808280af 0x2ed4046882d0956 0xd8c26f4083905a) (w 0x10540478122811b 0xa345ef8c1118ba 0x12ac1e385a3010e 0x2344a68acb0a46)))) (q (q (q (w 0xdf404182f704c2 0x387c474816b105a 0x25ac045801912ba 0x264c01480b30082) (w 0x1a62047c0bb002a 0x5a461440ab8c1e 0x23c37580ab12ee 0x2344a68acb0a46)) (q (w 0xc5c4c3892304c2 0x20c17b882d0956 0x25744c98e1f11d2 0x2ec045816b0032) (w 0xa4059804112d6 0x1fc2047c01506fa 0xd5c3cb86c10abe 0x9a44a685d3133a))) (q (q (w 0x4040828c11011a 0x3c72e808f01de 0x248c70f88e90106 0x12ac18b80b3130e) (w 0x2574014804112d6 0x2ec4c9808b0032 0x3e00a816b105a 0x169c4748523123d)) (q (w 0x1c842c3894d0cba 0xa400c84ab12ba 0x1044b580b30116 0x1bac5df400f801e) (w 0x1044b584ab049e 0x253406180b30052 0x46a007c00f01aa 0x12f435d812f0a2e))))) (q (q (q (q (w 0x81c38886e70d5e 0x19c13b8110802b 0x16bc4c940298162 0x14e424c40418a5e) (w 0x1fd438f87a50cfe 0xbf4299822280cf 0xdfc277846b06ca 0xd6403389a5036a)) (q (w 0xa64334881d06b6 0xe4c13b81e680cf 0x29d434b4083871e 0x14605480508117) (w 0x30145c0852704fd 0x23e2ae8420811b 0x2ae1068387158d 0x240a057c54f15e1))) (q (q (w 0x238a058c991007a 0x2a2059c65301f2 0xb9c0418c9b0676 0x10e021895e8107) (w 0x14245ff86c31929 0x253c32989f3125e 0x30b205dc0430836 0x24c447b80d904ae)) (q (w 0x194c00c895912ae 0x3661638127001e 0x2372080cd771309 0x312082c8f7077e) (w 0x31670f856f02d6 0x4464a888e712dd 0x259208dca1d12a5 0x39fc2a4412f897e)))) (q (q (q (w 0xc1c07c81270e3e 0x14dc25a82c70532 0x211a09ccacb0a52 0xa643fb8145886e) (w 0x140c32b895311ba 0x23dc4b080210a8e 0x3c00c8043136e 0x644a0816f02a3)) (q (w 0x20145e88d4882b7 0x237406f81870a46 0x56c4a985030cae 0x3c02183170cd2) (w 0x283c00c894102a2 0x5940a240df801e 0x6447b8021028b 0x3640824151801e))) (q (q (w 0x84669815112a6 0x3c00c894111ee 0x4160b780d981be 0x3c16381d90ccd) (w 0x3641be850303c2 0x2504082895301be 0x104a06cc019001e 0x14c06fc1730412)) (q (w 0x8432982c700a7 0x6400788f704e2 0x3c32b801911ba 0x350466a863e8043) (w 0x5ac41184b10526 0x2b2c0728523100a 0x8408d80d50cd2 0x3c00c80430982))))))) (q (q (q (q (q (q (w 0x4160078a0f01b2 0x237418388c71859 0x24c42838b79051e 0x10c010811b020a) (w 0x3642608019001e 0x195c15588dc8043 0x26dc47b896100be 0x194c4ab89591222)) (q (w 0x4160108019001e 0x3504115857b0345 0x5ac42385231046 0x194c34880d71596) (w 0x225402181050236 0x36426080190042 0x640078c2d001e 0x2de432b81d881af))) (q (q (w 0xdf408d80d71262 0x3642608021020a 0x8600780190086 0x260c06bcc8113e5) (w 0x3c329801912ca 0x41607c811881b3 0x20bc40c82e70609 0x262400f4119801e)) (q (w 0x2acc3cb81b10d82 0x23e208dc56b1b7a 0xa4c08d85210106 0x41402c80650232) (w 0x8406c83d7001e 0x234c0418b3e80cb 0x19400788eb11be 0x203c0b6884880cb)))) (q (q (q (w 0x4661738436820b 0x41408c8ee511f1 0x214a082c0cd001e 0x23ea041c1190106) (w 0x99c30f87e919ba 0x26c0d889d5069a 0x15745598793136a 0x20f42b58dbd011e)) (q (w 0x3c04188f9120a 0xa4c01080f907ae 0x20e06680c3020a 0x23aa047ccf91075) (w 0x1940668083022e 0x19606c800f0cae 0x36647a85090a8d 0xc2c13882e70729))) (q (q (w 0xc92032c00f00ca 0x1e5c4da81650d82 0x20c55984ef037e 0x15ac1eb829901f2) (w 0x23e447e88ff11a6 0x195c010865300ca 0x6c41214065801e 0x7e414c80f900b2)) (q (w 0xe447683b70402 0x9c41738651132a 0x3a041c00f0042 0x195c04189070ca2) (w 0x3c1fe80d900ca 0x29cc61c40658032 0x20e2b589a5036a 0xabc41e830b19ed))))) (q (q (q (q (w 0x20f2082c29902ca 0x41406180cd1446 0x34dc48380830e3e 0x23f432b865111a6) (w 0x274c47c890511ea 0x84329806500be 0x12540054065801e 0x27ac5fb84ab02f2)) (q (w 0x416281854f19ba 0x50421a81178fce 0x2132032c00f00ca 0x194c4b281650232) (w 0xd341c9411b801e 0x1fd4605415195d2 0x3e433a8083008e 0x56c08c884882b7))) (q (q (w 0x46c34e8151019a 0x9c432b81270042 0x20ea08dc00f05ce 0x46c46f81650232) (w 0xcc208dc00f0cae 0x1b6438f87351016 0x20c3cb878f151e 0xf5c54880f91b7a)) (q (w 0x23f447f88d30ad6 0x19a4329811b11f2 0x3c32b81270042 0x7c26781d68237) (w 0x6042578293000a 0x454158881900b2 0x20c36c871f02da 0x234c69b8299008e)))) (q (q (q (w 0x23d447e80350cae 0x274c1a488f911de 0x194c08d805f11e6 0x16032800f0042) (w 0x25bc0b2811910a9 0x206200fc00f0ca2 0x1b7c0b6811509ba 0x241c47f8af30f3e)) (q (w 0x127c5e6404781f2 0x2c1fc862d0237 0x11ec075806d17f6 0x194c00c816d1032) (w 0x241c1fe8af3001e 0x59441e80470186 0x7c47c88d30042 0x641fe865701b2))) (q (q (w 0x7e0028065001e 0x1400f805f0ea1 0x4647044005801e 0xb9c138869d02a2) (w 0x195c46d800f0042 0x7e00785470a06 0x148c023c4770b49 0x366334832108fe)) (q (w 0x20f4023c551008d 0x3ac06680d881d7 0x3ae397869e81b3 0x195c48380d911a5) (w 0x7c47a85030ca2 0x160078065000a 0x3c173865300a5 0x7e007865704e2)))))) (q (q (q (q (q (w 0x106c47c86190ea1 0x3c002801f0042 0xc7c0df801480a7 0x2c543c783ad0622) (w 0x36046da88391622 0x3e406a841b07ae 0x5625a829916de 0x12ac66c8e650b55)) (q (w 0x23bc00a88f30a0e 0x23fc007865311fa 0x234c14c8adf107a 0x1400f80210836) (w 0x16007865700a6 0x1b4318849f1761 0xdcc23d800b0136 0x15741498135073a))) (q (q (w 0x212441285650a42 0x58c0b584ef018a 0x3e400c83fd07ae 0xe5c4b3865312ca) (w 0x1ccc5478735101a 0x3c0028021187e 0xc2c67b8214802b 0x288c424401f855e)) (q (w 0x7e00f80c3019a 0x7c29086170189 0x250c00a89330a0a 0x2a3c406839712ce) (w 0x1cb43998735144e 0xa64002800f187e 0x3cdc00240158042 0x285c00780150ca2)))) (q (q (q (w 0x58c51b4015800a 0x1400c80bd19ba 0x19a40c3872c803f 0x20c2029c317187e) (w 0x21542a8816b1abe 0x140c328805302c6 0x1960028021001e 0x28c431f862d0015)) (q (w 0x161c6e884b10526 0x21144a8816b1042 0x1944a48163018a 0x3c002801f0a42) (w 0x7e01080150b26 0x19600781170281 0x2a3c4068a8114b5 0x30fc1aa87330e6a))) (q (q (w 0x194497865112a2 0x3e400a800f000a 0x11e2032c01f0042 0x14c49f89fd08e2) (w 0x3c01085030ca2 0x28b442240cd800a 0x12ac0b185ab018a 0x3344a4892f0a0e)) (q (w 0x84002801f00ca 0x139a00fc015001e 0x7c46d8503008e 0x195c002800f002a) (w 0x31409c4015801e 0x237c097896702c6 0x106c6ec80010982 0x3c3298021000a))))) (q (q (q (q (w 0x106c18b8b7a803f 0x236404a8a0880cb 0x5ac2b28ea2818b 0x19406280e502ae) (w 0x2b2c29185370a52 0x35425a800f0cd2 0x8420d83171bb2 0x5400f8127000a)) (q (w 0x2c0c09c803e803f 0x3e438f87271cfe 0x35425a8299060e 0x37cc01fc41b1bb2) (w 0x3c0108127003e 0x3c32b8015000a 0x234c0478c94800b 0x560b280d717fe))) (q (q (w 0x1b3c03382951551 0x23f447180b31052 0x10e40b6856b024e 0x194c0108019002a) (w 0x18f200fc005001e 0x3104243859914f6 0x1e3c3c989ab0ece 0x31042cc868080cf)) (q (w 0x1c9436087670ffe 0x1c7c151408f855e 0x54c25986a918ca 0x4340478311063e) (w 0x265c66784ef0c9a 0x187c31180670566 0x288446988e50d66 0x7c2f68bff07ae)))) (q (q (q (w 0x5b400a84390cd2 0x1400786530032 0x56010856b024e 0x3f447a803511f5) (w 0x23f446980f911ce 0x194c00a805f11e6 0x560028021001e 0x259447e806b11c5)) (q (w 0x271a00fc00f0ca6 0x3254281854f19ba 0x7c5ff88d311be 0x14010800f0032) (w 0x21342818046803f 0xa641078a69128e 0x25f44b288e30166 0x5400f843900d2))) (q (q (w 0x1400786530042 0x11c45c7800a80cf 0x1ae28189df0636 0x26f4620848b0ea9) (w 0x1e3c3c989f10ece 0x1bb40b884f1132e 0x3cc1d680ed0d52 0x3542028469053a)) (q (w 0x237c03588db096a 0x17b45ff83d711ca 0x1400f843900ce 0x3c3298021024e) (w 0x2de447c401f802a 0x7c02f88f303b2 0x56002800f002a 0x540b7847509e5)))))))) (q (q (q (q (q (q (w 0x7e0078653000a 0x237c20d87e711b5 0x8ac018800a80cf 0x1adc67583a50a46) (w 0x114425880d508d2 0x1ac41d881711b6 0x19c18b816302d6 0x5bc00f8bff11be)) (q (w 0xdf40ec8021001e 0x27ca00fc005002a 0x64279893719a6 0x52018c00f0ca6) (w 0x334c499408f82de 0x2de449740b38fce 0x106c29080b30bc2 0x24cc08782ce8167))) (q (q (w 0x14c46c40cd91be 0xc40668b790a06 0x76400f808f0166 0x84002801506fa) (w 0x1312029c019001e 0x259c46f894309f2 0x2364032892e819b 0x2cc02980cd16f2)) (q (w 0x76400f8031011e 0x3c00c801506fa 0x3a00ac0050042 0x20ea00fc0151bee) (w 0x2ffc6f94031886e 0x14010800f003e 0x543a84053802a 0x196007805300be)))) (q (q (q (w 0x194449f803512f5 0x23c2178df2811f 0x3c02980150042 0x44200fc01f000a) (w 0x3c00a80210ca2 0x32541f6408f803e 0x7c0328019011e 0x236401f892e8033)) (q (w 0x19400f801916f2 0x54029805f03b2 0x14010800f024e 0x258a002c00f0cae) (w 0x10d42f0400f80d6 0xf7404540018002 0x199a00ac5710c42 0x3364005401982ea))) (q (q (w 0x106462683fa803f 0xcec05481fc8043 0x7e201fcc9b0656 0x2a1c29240538526) (w 0x22e2bb800a80cb 0x23e426843711f9 0x14e0d880531061 0x792066c4a50899)) (q (w 0x156425640d58146 0x24c420d892e81af 0x163c601801681b3 0x342072c4af052a) (w 0x15041d840d18b0e 0x3b601a8da71122 0x22a079c16302cd 0x1e400983bb0afa))))) (q (q (q (q (w 0x96431a401389f6 0x3f62ee8e6e8117 0x43e29b852908d9 0x2a032c55700c9) (w 0x2f5a088c8c90746 0x22d41604119900a 0x9c40fc82010096 0x241400282e9033e)) (q (w 0x72403684d8825f 0x264209ac00504f6 0x87c4b541398caa 0x54632a81391022) (w 0x4e4002860d0619 0x20ac4b5413982a2 0x6a0a8c9911022 0x143c01a860d0846))) (q (q (w 0x264401a8151007a 0x17f47ad401b8272 0x4bc29086531306 0x4e4021865711d6) (w 0x195c21c412f8036 0x10c3298035127a 0x4be09781390036 0x24dc49985fd11b1)) (q (w 0xc8c10a8e188273 0x144158019119e 0xc9a00cc12f0036 0x1174088401b800a) (w 0x144f04111800a 0x54607082c0825f 0x97460a8bf902bd 0x104c0fc89e106da)))) (q (q (q (w 0x2b6c48182e904e2 0x197c0cf8011058e 0xa4c26c4153800a 0x1660028059164e) (w 0x54e4ae845702a5 0x7e20a8c00502a1 0x9c44f0820104be 0x140cf82e902a2)) (q (w 0x56e56d81579206 0x351c0948a290099 0x35141b38bc51006 0xd341aa8993038a) (w 0x23240224129800a 0x11600280e710ce 0x15bc022830b02cd 0x3444c9881d0ae2))) (q (q (w 0x49c2608eeb02c6 0x1fd42c98987058e 0xf5c221816b105a 0x54c00c80f91276) (w 0x67c0088129006a 0x3502022c00502b6 0x5ac775882d0aa2 0x19644c9881d0aca)) (q (w 0x4409480451302 0x54c07c819f0032 0x460ab800502b6 0x2b6a022c00501b5) (w 0x14206dc005089e 0x127c2208cc9182a 0xe8c0888bf9013a 0x39c0b6882d052a)))))) (w 0x214422e844f12d6 0x214406d8903000a 0x25aa028c95d02ca 0x1464ae805108ae))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9335016388171966111808),(1,3800484190580992712726),(2,53),(3,8412688192242478899252),(4,56221839806623085169639464),(5,14631420108),(6,123709488275657),(7,1121521665835827296),(8,1117018615963901992),(9,69219305176155120890683432),(10,4686022490507453284431),(11,9798992004),(12,15369674876),(13,1581240),(14,1013427027636887699),(15,1013429777422975177),(16,69521204585165703364550852),(17,15827878425727624454165),(18,7896107239004271452201),(19,7674764375102713897012),(20,106115221397544),(21,567038502820526343225536028713),(23,139103321989175),(24,869295895366516764),(25,584376917368192740566452510884),(26,15369674953),(27,1031440876323504277),(28,139649050722388),(30,139104865755329),(31,139101174431889),(32,628948497969912202083290284054),(33,136903559970902),(34,49183545422634542459936645533537550342),(35,123709555384477),(38,12483674284),(40,16644743254),(41,76773578686007688514822160),(42,10920936402533539455012),(43,9335169517714042167497),(44,9150616494836908621833),(46,117658213859393),(47,16711688264),(48,314468808837270880602240155676),(50,139103322169501),(51,75262421492553099585970230),(53,16711950549),(54,79723788034088),(56,110510113611816),(57,79723788017704),(59,9150490390198448439393),(60,110510650499112),(61,9298230995219213844621),(62,900795251014271017),(65,124826276812129278286553110),(66,77078171598920747150712897),(69,1144045712428351665),(70,9408798850427991072916),(71,1035929076210597916),(73,1013389640147730472),(74,9187455929888497270838),(76,15101239497),(79,1000349247404609903721594560550),(80,257519336601517054287587475464),(82,16644276368),(83,12281454644),(84,12953575596),(85,8191223665171828547734),(86,8043717261627418091656),(87,1139547060267884758),(88,136354542354496),(89,75263528306204721413808200),(90,1270064574820999191),(91,138554371768461),(92,136903425425462),(93,616561847306179132766353850409),(94,9335079445721493610551),(95,1117016417478754461),(96,118208037281844),(98,75263934296735815446364214),(100,186922815889437),(102,15101280465),(104,140202833780893),(106,89464347939064002870648840),(107,139103053717710),(108,963886881912619080),(110,86321663205428),(111,69520355899816028239331368),(112,117107988783156),(113,86321663090740),(114,905329638510837905),(115,117108525670452),(116,117107988668468),(117,11474446838077609197630),(118,9408974508407926726857),(121,517250301749823222766139517874676651532348),(125,262474421489161483201370275844),(126,945824577910272758283002896423),(127,12396644407632502292545),(128,76775275948592059533156393),(129,103915527053364),(130,1139547610023633081),(132,106115557081140),(133,136354543108253),(135,63473212974266446591059229029494702142),(136,7859240823036916695185),(139,139104932864213),(140,1873567272363999294),(141,1071978770998018193),(145,8191345273908451582099),(146,8117553784117240504468),(147,1491011),(149,4685909891720541708343),(151,15369674885),(154,1031420531667165224),(155,8154397735417671721012),(156,569520125296690700128210190401),(158,9371981943265782390969),(160,138555177050236),(161,12953509940),(162,963876435478192214),(163,990895282651815988),(164,136903693598760),(166,12913153249393488019533),(167,41376785408656611969450804360228683798),(168,117110337732755),(170,15033565249),(174,119860593524838),(179,517250301749823222766139517874676651491356),(187,17114792038),(191,1116972981668618280),(193,16644759678),(199,13134568225872584286281),(200,125907840344228),(201,10773348927599370633253),(203,6004316231099598000573751083728900),(204,95118829191208),(206,90718635196456),(207,125905154768936),(208,8449401510561984847912),(210,125905692565556),(211,125905155432500),(213,1026915284114505769),(214,76775091562265601606492286),(217,2150098843603716459575852614696964),(225,139102986289204),(226,1148554259522642124),(227,100617059360808),(228,96218475716648),(229,127005338427432),(230,100616522227752),(231,127004801294376),(234,1035927981061619753),(238,15101288605),(246,101716033871912),(247,127007486189734),(248,9335047911177784369204),(249,139100905914420),(251,8302034751047588880529),(252,828759099600830504),(253,1116998273120780329),(255,828759099600601128),(256,828759099466383400),(257,16980295766),(258,126454307012673),(261,959367887377899572),(262,12953534641),(264,76170739179778345470853159),(266,15033663553),(268,140200686059572),(274,123709823836361),(278,1013428677172764817),(279,14362329174),(280,127001042673703),(282,14093884498193162969135),(283,8301741978034516303912),(284,12483698833),(285,32945590051500394952376348),(286,106115422724148),(287,8707732500884695056524),(290,108210298305266000844955695),(292,17114456236),(293,1148557008100360244),(295,1013427027905683604),(298,16644571292),(305,14227914836),(306,1878068120661958733),(309,15302582372),(311,113812205420694),(312,12953460776),(314,32038895664264827462058000),(317,11879702568),(318,1031419432960950324),(321,990895282651701300),(322,125908041441320),(323,12819292332),(324,9408776312635759067188),(328,3800484190580992712759),(329,11879456808),(331,64080447601123426092638249),(333,5152356030628971475908617729310921),(334,3800421137434477232135),(336,262463237633895815541051154436),(338,1148554248112644135),(339,32644797613789417134792777),(340,125907571351592),(347,9150566955790159380496),(348,1148513574035103796),(349,9150657026126594252839),(350,103366442385460),(351,103366442254388),(352,101166076821556),(353,103365100077108),(354,846777896022474804),(364,9187487472685860585656),(366,106115288719412),(367,103366442131508),(368,136901614297140),(370,122416283436329225825599492),(372,106115287646248),(373,11437445230550092996630),(374,2150190459327278751542655389589525),(375,101717106917416),(376,125907235143720),(377,136903425769556),(380,876646),(381,936850986806395013),(384,126941712344346214680379418),(393,63473212966837899587181743815665393708),(396,15089999660526313381934),(398,106115221610653),(401,136902151184436),(404,314473646274736963220765335593),(406,103916399468596),(407,139100906020916),(409,56494339979131811446129349467662991366),(411,139101174472756),(415,103915459944500),(416,1139511322648936488),(417,139100905775156),(418,4021840609816753848364),(420,7181238336),(424,139103590686877),(431,38387896246749454301323311),(432,16644759654),(433,1013427027636887685),(434,33551455035463848864268334),(435,17114579119),(437,554662427453350380565204566068),(439,68916446482412814499717262),(443,15348154987921621418025),(444,9408839363030676545588),(445,17614096576441723353670966711050321941),(448,37783433323421443952320585),(454,32946918338680239438708780),(460,16711753921),(464,38386604889082705694171191),(465,7859236316688510255249),(468,107599010100150317097787465),(474,11953868503918762827785),(479,1121520016569147575),(480,109961632350273),(481,8449581680390233628820),(482,63140865403074276630440289066939695132),(484,954875284611965060),(485,3210116314929654210589),(493,4686035998007800373303),(496,12027736546106405347334),(497,14462706768234515324934),(499,136901613223976),(500,1135037413527888044),(504,10920940892388331929607),(512,12483698728),(515,886464203882927368394676707396),(520,8117414155483543019572),(521,69520023849412203543560232),(523,123709756735696),(525,8322211925),(526,136354543141071),(527,129756331909160),(530,110510717607976),(531,17114595424),(532,15053020595190753755202),(536,11437445242095434915881),(537,139103322218702),(539,12953518237),(540,76170812957718852141654057),(541,77077470622648143599534120),(542,12101532530700077006869),(545,15237402456538739040278),(547,1711436586065436741),(548,140202833780937),(551,1013428127953821748),(555,15101255893),(558,106115556941876),(559,886396504000112932569573941289),(562,12101532538946816909380),(564,31133049971391631775309844),(566,63473212974266446591045718230008610878),(567,123710025187532),(573,981871040161447976),(574,8043717277021654720657),(576,959372835784204340),(577,106115221299252),(578,8781663611061588770958),(580,12987079838376689000521),(590,7707625171273383367602563061235756),(592,1117016417076060317),(593,1031448023216292013),(595,140203706294465),(609,1117016417545978013),(612,136904298971337),(614,16644833472),(617,126034243351505880654094372),(619,69219010019235597269631028),(620,8449401510561984184360),(650,221504915304395716508399673071129500783989385578487826),(652,15938549880221713530900),(653,846763051474583604),(654,9150598491436872237260),(659,121510330744989),(662,846777894210412596),(673,9298167925025503092800),(675,136903694753832),(677,101166680801332),(681,9298167936027263213632),(694,841831266642862133021472489478),(711,110513871790215),(730,17114791990),(731,1148554257374871568),(766,4685936918815998222391),(772,1639370194458083372),(773,8458230325791942949723785084305460),(801,13208422760010325221414),(802,16979959860),(807,1927607717301207090),(823,1720444883154198590),(824,869298094457782324),(825,257519336601526065335468851208),(828,1148554257374871649),(829,32039670540121858879045636),(838,16644276321),(845,115465919361883271307444302),(849,257522056942897136030431387656),(851,1769950938648330244),(852,1787965337157812228),(854,129659803073003585993244677),(855,1823994134176776196),(856,1842008532686258180),(860,99135754568062822179741737),(862,117658213949526),(863,68916889244802979571408948),(865,136903694753975),(866,1139528367697264668),(869,3318029),(871,4686035998007800348727),(874,1261048031529304071),(875,262474119257666047147497807878),(879,3514649),(880,3547417),(881,3186971),(884,3350811),(885,136354543165644),(888,3252517),(890,3350821),(892,3252519),(897,3481897),(899,3547433),(900,14352044320389790793794),(901,14499618272979467206722),(902,1783483730447679532),(904,1819512527466643500),(905,1842030525603495980),(906,14942340130748496445506),(907,262472305868950137102397882384),(919,3137847),(922,3547447),(924,1878068121400131634),(925,139103321694260),(926,4685968444562810036279),(934,3547457),(936,136902083592256),(937,3252551),(938,119688268305299409180672066),(942,3252585),(943,14020088513049668362285),(946,3449161),(947,3481929),(951,3318111),(952,14610298737421724516418),(957,462804790350093481308189430285437289799686),(970,1724912745834659862),(972,1139527816062410804),(974,12544240884268099321933),(980,1026874047126208553),(987,3121495),(988,3121509),(994,3449191),(995,16644890750),(1005,2576175536713327825010979882065961),(1011,136904298897592),(1020,8117436673482283974708),(1024,3137877),(1025,136354073264332),(1032,16644571233),(1034,27808503967451400672452628),(1037,1139547059462348897),(1038,38388006882169101574660118),(1043,869295895434543239),(1051,139102986444852),(1055,16644177949),(1056,1148541615004549255),(1061,125354795368545),(1068,1031425480274780212),(1069,139103590424733),(1073,123709488177287),(1075,959370085729984564),(1076,31133566511758590756855849),(1077,140200686092433),(1078,936862533557657745),(1086,1013431426018943109),(1091,846779544820154508),(1092,1139534415078695060),(1094,1878069770868924493),(1096,1148556458747240655),(1110,38387232159456451411697686),(1115,15385156547615750807578),(1116,1121515616844546100),(1117,1927609368179474524),(1121,68916889244805179399897220),(1124,986405429000249492),(1125,38386973855493776128262164),(1126,125357211287649),(1127,139102516387892),(1130,67706967008232606685118516),(1152,12544240881519320178708),(1156,990910679572783156),(1158,923334691171475592),(1159,9408695258289840373905),(1172,257517825333530544712203034632),(1174,10330568534580795875348),(1189,846777895552704564),(1197,767554863178799545422083964932),(1204,1071986468787331217),(1229,1720444885033271358),(1230,1540282755446382614),(1231,12101519022650443767849),(1232,3416421),(1234,3383639),(1235,6288240255593688089911211581579286),(1236,3383607),(1237,3416445),(1240,12544240884268099248157),(1244,138548935098465),(1247,3383679),(1248,8449563658843489337396),(1250,14362132566),(1258,3481959),(1259,314473646274736963220564008998),(1260,15033172022),(1262,3210116313280856645670),(1264,125908376657972),(1265,138552828133500),(1267,1121465581347201065),(1270,3837386685926659776550),(1272,3416405),(1275,3449173),(1277,1927609368179343420),(1278,123709353992393),(1279,13208364209366676987945),(1282,842263300809064500),(1286,139654687866966),(1288,139103590645948),(1289,262470492037476332793191841836),(1290,959370087072161844),(1292,103366958029716177836752903),(1293,990910679572701236),(1300,15369347124),(1304,1148541614735728785),(1309,136902620020800),(1312,1261038134985129991),(1313,1400686560898859058),(1314,3383655),(1315,262469585527588075255755751428),(1321,1135037963283595461),(1322,123159664312385),(1330,7969952819276588228756),(1331,11437553318590417354790),(1336,3449175),(1339,38387896201690914952200230),(1341,1711498158918287452),(1342,767575114309623100191906381828),(1344,136904298799199),(1351,3514711),(1355,1531278304836354068),(1362,105565330874422),(1366,1135037963283595468),(1367,117660629868630),(1370,139650862661729),(1371,116561118240852),(1373,12544240884268099321929),(1383,8412616117598292582454),(1385,990909028627619987),(1386,32038895664264827462000656),(1389,16644833345),(1392,38388006841633956350369812),(1395,12101528030948740333609),(1398,15385147558010427047996),(1399,138551351017569),(1400,139104865665236),(1407,15503720512),(1408,16912449632),(1411,5172638445672789334601694935941277),(1412,105563586043968),(1413,12886179937),(1415,123709957480541),(1419,841831266642862133021270769670),(1421,15385147564608570695757),(1422,89464347776934416285474824),(1424,15369674957),(1429,14430142548),(1431,7674638263315883761806),(1434,108202661339699891323461673),(1435,2535603289261842402432283144724521),(1438,15975159621249294188566),(1442,126454307012705),(1445,114859759342613973703311405),(1447,10920940906132697063462),(1451,819740899793092629),(1456,16644177985),(1458,2810153),(1459,3468402264857574031380),(1468,136904298799288),(1474,1022632168259496368033604354070),(1482,1013428677374484637),(1491,16980418748),(1492,1035945576267300947),(1498,1117003217700716560),(1499,3837386685926659776553),(1506,1117016417478811854),(1510,8781650092566125265041),(1511,15369609417),(1514,15101255881),(1515,1720444885033402430),(1516,468430991934283783),(1517,21104029996757999467943174895263260718),(1522,170428463505427),(1523,16644759606),(1524,153941627289608),(1532,136354408882380),(1533,1148540514217754688),(1535,463918595274367017),(1536,986407079945412756),(1544,74961075566961964667256977),(1545,1062976519612522641),(1546,136353871487108),(1547,1720444884831576111),(1551,999903583431532686),(1552,1396146124343336982),(1555,1711436584052072507),(1558,136903559987286),(1560,13134568226422474448964),(1566,881516070503235683983752314957),(1570,1531292598487629853),(1573,10920940921525859852293),(1577,14093884496543492988990),(1582,113811265822860),(1591,12101532542244949114885),(1593,8412688192242478907524),(1595,1531292598890307652),(1601,1616826354777866278),(1603,106115624304785),(1607,136354073288905),(1608,122408425186410819356295234),(1610,1139528367697477686),(1614,11437553318590417354774),(1619,68916741666351189388239046),(1620,2535563671855448907461402672087084),(1623,136902083264576),(1625,16980287693),(1627,114360954527884),(1635,421967749342159459622661963987299036446724),(1637,1531279404817883141),(1639,1540287703248609299),(1646,16980418780),(1650,13245230674814941315077),(1653,123709756670109),(1662,272378244514564324466885181462),(1668,129757473218736),(1675,1540278906820018231),(1678,1139536064413335652),(1690,136354543141080),(1692,6936718951975306297477),(1696,123709958094993),(1698,140202833731774),(1700,14093884498192558989367),(1702,262470492295739760873408970758),(1710,30528587061584316315541524),(1712,972891882211819529),(1713,8302034751047790600349),(1718,9150598492536652349652),(1719,136902083084342),(1721,8301958157414907936913),(1722,139654687866934),(1724,136904231075936),(1726,4501446954581060010003),(1727,72241804197143180798927044),(1729,1261054627659563013),(1731,2576128490155799620174094440783916),(1735,8781650092015966797969),(1738,1860038328989499447),(1744,31133566520765789206003734),(1749,828762948495523990),(1752,123709353959581),(1754,12618036865013211799574),(1756,28412966863738020437475350),(1758,12618144956902162350135),(1759,1396163716931960851),(1762,69217054376098769127833685),(1764,15385147574503101579341),(1768,123709957972125),(1771,999917878961578119),(1773,2576128491667288936085707345477676),(1776,16710942774),(1783,9408956494009014550685),(1785,136901412503606),(1787,16711139430),(1804,1139547607807819828),(1807,4686035996358532931639),(1811,12544240880419607224340),(1820,12544348975607361216585),(1821,12618144960200965808201),(1823,89464348029149190027550728),(1824,1261054626384470024),(1825,107598235323386772274356229),(1827,14020088513050138288205),(1828,12101532530700077006889),(1831,1842020080779714564),(1839,188567720722440),(1840,1012738319093439253098075930628),(1846,1711436585125814331),(1847,14093884496544365289527),(1848,9408956494009283035348),(1852,3468379745755697676296),(1860,1711436585126035507),(1866,1639370194458083389),(1867,855785096552431751),(1870,68010121106628711630241856),(1877,136902620463176),(1897,13134550211474074664996),(1905,7261830578286269609536348251029510),(1909,16644276289),(1917,21103644603738430964414112925221240876),(1923,1842018981268070406),(1927,20771337599840442171142088128733569045),(1928,126034354081518715711144013),(1937,136351724003460),(1941,136349911523349),(1944,16644497534),(1947,139653010145345),(1953,1062963875161702575),(1954,74959156772283884069601345),(1957,770030744659466993303550083092),(1966,136904499511396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756143 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f402583f30bcd 0xa5424f80ac81b7 0xf6c481816d105a 0x4bc06d87c70253) (w 0x2ffc4c080190c52 0x3004005893b0022 0x13942c9850f0786 0x14073803500a2)) (q (w 0x82c2e28c1281b7 0x1407382c109c2 0x7ec0b5882d0962 0x25ac2a882c706fa) (w 0x1445ff898101b6 0x54e01a893b0022 0x18fc28f86290015 0x24414a84b11a82))) (q (q (w 0x240c22e87f90296 0x2604514812f02a6 0x24ec008805117fe 0x25ac5908551006a) (w 0x4600280e701b6 0x20b42588027190d 0x2a40b2896b02c2 0x21440b189031452)) (q (w 0x4659080050022 0x7e44f0804b002d 0x140a140278402 0x54413880268097) (w 0x23a2013c005033e 0x1460028011014e 0x23a4028804b1205 0x14632a80118022)))) (q (q (q (w 0x24600281490021 0x5bc4a985511211 0x1440028163108e 0x36c2818a5481b7) (w 0x254a06dc01100a2 0xc8c3338503028a 0x36c008805111ee 0x4d40814051800a)) (q (w 0x54400b821502aa 0x441f389e1033e 0x9ec00440db800a 0x4be0028103065a) (w 0x67c26b850301b5 0x1400883e70122 0x194c023813881b7 0x2592023c0350022))) (q (q (w 0x194c0238bff00d6 0x6400880db0d9e 0xf02023c35500a2 0x144023820517fe) (w 0x4401a80db0ca6 0x4e45ff8964808f 0xd402385030d9e 0x14400886530032)) (q (w 0x40200cc35501b6 0x36c00c80350ca2 0x66008865300a2 0x237a023c9a91709) (w 0x4400c816f00d6 0x135c0978b088033 0x5444f08091002e 0x640cf83e7004e))))) (q (q (q (q (w 0x20a206dc0050022 0x23f4191816d0906 0xd406d8a3b17fe 0x14400c80110ca6) (w 0x140c47c40db800a 0x441f380270122 0xc8c3f34027800a 0x9c5ff88fd12ca)) (q (w 0x4432980351476 0x6402880db000a 0xc60b28030804f 0x9c00888d30646) (w 0x237a01ac0050032 0x234c19180350fce 0x140088019004e 0x28a2008c0110cae))) (q (q (w 0x73c00b4019800a 0x14b400b40278552 0xd6002845d1296 0x1464d58a7b0b91) (w 0xa22048cdc50589 0x1c401b40db800a 0xba41628201006a 0x67c008845d04e2)) (q (w 0x24201ac811000a 0x28444c84091800a 0x444a685230a5e 0x19f474a8680825f) (w 0x8ec01188ba826b 0x1b3c02088cb06b6 0x14334869101f2 0x1542f68b1c8083)))) (q (q (q (w 0x266c34d8d870372 0x1ffc3fa8707137e 0x1c543ea87df026a 0x1f209cc0690cd2) (w 0x2b42b08dd70822 0x121c24681390a26 0x164c00885b10b36 0x2cf203ec0050912)) (q (w 0x2843b5864d021a 0xe9c03486b90ce6 0x197c4c081b90bda 0x19f4340860700c2) (w 0x19a4008894d130e 0x17b41b040ad800a 0x2b43fd87651c92 0x2b6008894d074e))) (q (q (w 0xb0a09ccf07162d 0x3d400b8be9034e 0x1b844fb81390076 0x1f5409a87ff0ff6) (w 0x165c0568c910852 0xac5fc807d0ad2 0x12240b6882d052a 0x1dc49d851100d2)) (q (w 0x19a4020895d0182 0x4b44c385930b62 0x240c22e812f006a 0x14008894d1322) (w 0xac33c89928057 0xae002890308ba 0x197c6e484311301 0x1843378c53071a)))))) (q (q (q (q (q (w 0x19f4340895d0452 0x261c2d886690082 0x240c22e812f025a 0x1cd4008894d1322) (w 0x26fc3d389ab0f5a 0xd40b7802b0f4a 0xae002812711d2 0x264c002845d0cf1)) (q (w 0x216c0b789030056 0xae346816f1206 0xd620d86550085 0x2e9c19b83431615) (w 0xee0028011129e 0x186002832d0579 0xd601580350075 0x27ea01dc011156d))) (q (q (w 0x2445b3830b0046 0x23dc334856b01f2 0xf9c3288655120e 0x8e002852f033e) (w 0xd6c3fa83c51d11 0x15ac36780831b72 0x1f600280f90cd2 0x12d4585812d0ea2)) (q (w 0x8c0dc865511ee 0xec297816f11fa 0x2a941fe805f0ca6 0xd401583fd00be) (w 0xc8c32a82d88047 0xf9c4e04035800a 0x14008802b033e 0x27dc5208b168077)))) (q (q (q (w 0x1a0428c87fb0dc2 0xec5ff8cae8123 0x194c0b78a3b11fa 0x164c0158023006a) (w 0x8c01a8aa50022 0x8e01585930022 0x5a015c41b0085 0xcfa01dc06f00ea)) (q (w 0x141604043800a 0x1d600282be80df 0xb72056c0050645 0x14161412f800a) (w 0x50e002851a8273 0x382073c00501cd 0x1407440e1800a 0x516002832e81d3))) (q (q (w 0x6920a4c0050325 0x140d3414b800a 0x54e002833682a3 0x422081c0050205) (w 0x142a54109800a 0x56e00281f282af 0x182a060c0050181 0x14322415f800a)) (q (w 0x5c6002867082d3 0x1a0b9c0050d7d 0x143d44007800a 0x5e6002820a82eb) (w 0xb7a0bdc0050431 0x1439d417d800a 0x6260028858830f 0x233a0c6c0051171))))) (q (q (q (q (w 0x1470c4193800a 0x66e00282bc832b 0x23520cbc005032d 0x1412541a3800a) (w 0x69e00282b8834b 0x27020d4c005106d 0x140e141af800a 0x70e002844e836b)) (q (w 0x28520e7c0051435 0x1443341d3800a 0x766002848083af 0x1e620edc0051211) (w 0x1406e41df800a 0x786002823c81bb 0x120a0f3c00505c1 0x1422e41e9800a))) (q (q (w 0x7ce002837883d7 0x4da071c00501c5 0x145024137800a 0x7c600281f083eb) (w 0x67a0fec00507cd 0x14174419f800a 0x676002819c840b 0x29a0a3c005028d)) (q (w 0x1417740a7800a 0x6660028198840f 0x10ea104c00506d5 0x141a0420b800a) (w 0x260028008841f 0x9f210bc00505e1 0x141414219800a 0x1600284d8843f)))) (q (q (q (w 0xe12110c0ad0035 0x20343a68735013e 0x1c54214831908da 0xd540dc86230c42) (w 0x14204fc5370a52 0x1cc438180550302 0x2d2c24e42238e5a 0x1c0c4d58dc90e92)) (q (w 0x19544b542278e02 0x1e449942298046 0x6c44ee815507ae 0x10041aa820103f2) (w 0x7f4328806112de 0x25940088943033e 0x37243bd40798ca6 0xf7c3968f4b13e2))) (q (q (w 0x19a43ed82d7002a 0x6e425a80f906aa 0x212403c8d7917fe 0x259c09385b102c6) (w 0x8c4a1865312ca 0xff401a40798022 0x254c03c88f900be 0x250c4b582290056)) (q (w 0x7c203cc0230022 0x33745d384330936 0x7c603c86551322 0x4e32a801316c1) (w 0x9cc40289ab1695 0xc640b5838508da 0x188438584290e32 0x80633483550c46))))))) (q (q (q (q (q (q (w 0x182405a86e30fa1 0xc3c73688b70453 0x524356422b9356 0x5ac37883ad00fe) (w 0xbb43868cc70d96 0x2f94166822b0e22 0xbb203fc1bf06aa 0x1fc1698115053e)) (q (w 0xd542d881b100b2 0x24ec008894d130e 0xf541ff833280ff 0x3d4325864d0bca) (w 0x1fc16b8a6713ae 0x27c44d587c51696 0x201c40587350dc2 0x8045eb880d100a))) (q (q (w 0x8c09385370a52 0x253409689870cd2 0xd54009893b0022 0x1e432a84e503e2) (w 0x146334805080ff 0xe9c358877f01fd 0x164205840d075a 0x6c40e085d70bba)) (q (w 0x444a68023024e 0x1dbc0a640599276 0x2d2c33e8711068a 0x27dc0868b1681ff) (w 0x3d414f80ff0ff6 0x188402c82d714ce 0x16c46a4823517ae 0x24ec4c386690046)))) (q (q (q (w 0x1443968be50ec6 0x195400884e5129a 0x20141aa819f03e2 0x7c4009807f00a2) (w 0x142009c079033e 0x1d143a389bf021e 0xd5401181270026 0x7c44c38011129a)) (q (w 0x3bac32a84e5033e 0x8a418040138caa 0xa7c1878e6d05a6 0x1954009818280a3) (w 0x3baa009c65506c2 0x16632a899106a2 0x5a03fc0e3002d 0x7ec43180c10312))) (q (q (w 0x2d3a071c37d0caa 0xa7c04882270706 0xb5c533810d0c9a 0x3522087c66906aa) (w 0x1d144068c2701fe 0x1cb44d487351356 0x188c310809f021e 0x38c49d85ed0652)) (q (w 0x8c09385b10372 0x261c334835509ca 0x164008894d1dd6 0xd8403c86550026) (w 0x4e32a81830caa 0xd4402cc1630d89 0x2de2071c01113c6 0x9943bd40ff83fa))))) (q (q (q (q (w 0xf7c3968f4b13e2 0x52607c89dd05ae 0x20b45da82930009 0x16c40a481b102d6) (w 0x261c1fe866906aa 0x444a68e1f0ae2 0x7bc05f8d6c800b 0x7d20a6c0ff0022)) (q (w 0x72c013804d01ba 0x260400c814d033e 0x3bac70f8565000a 0x38c09380ff12ba) (w 0x440fe81ae800b 0x1446ed4027833e 0x1fd439a82651696 0x1e3c53881bf0e8a))) (q (q (w 0x36d44ee84430f2e 0x3e4334835507ae 0x387c2b78163096a 0xb40e581a080a3) (w 0x7d41e48401009a 0x172410b80370c1e 0x3bac02889810032 0x25344c3895d1276)) (q (w 0x16c40cf8005004e 0x4c07181270022 0x3e40a7400580f2 0x253413189410372) (w 0x6e40a4402d86aa 0x7bc0ee815c806f 0x16c2f881968293 0x1c2436b87cd0dde)))) (q (q (q (w 0x99438180d30e16 0xb5c39687311e96 0x26045e781490362 0x387c2b78571006e) (w 0x257477580f90fb6 0xd5409385b1130e 0x1401683fd0cd2 0x1e400980e30022)) (q (w 0x132420b846e805b 0xb45e785070956 0x18a45e6402d80f2 0x12c40fb851d017e) (w 0xf444c0882d0aca 0x1f6c5ff816b1c3e 0x2574286893b1dd6 0x250202dc94d130e))) (q (q (w 0x88c0874149852e 0xca43118621013e 0x16c44ac89310bda 0x6e43348023024e) (w 0xda04fc0110292 0x12d45ff80151272 0x442d88149013e 0x27e3348355024e)) (q (w 0x10a430f82650231 0x205404e8f07090a 0x3744675852302ba 0x15942b784b11a82) (w 0x5ac70f884d1052 0xe841e583d107b2 0x255c13189370fb6 0x16c329809f05f2)))))) (q (q (q (q (q (w 0xd543348005005a 0x4c07181270022 0xd9c0d3400580f2 0x58c1428851005b) (w 0x3fc0c88993038a 0x82a04fc19f0956 0x5ac41682931462 0x9c4c9816310a2)) (q (w 0x2fc738409f813e 0xb2071c34d1a8a 0x2a3c4ce80190aca 0x214407182d70e66) (w 0x264c07c82a502c6 0x27c008894d12ba 0x215467581ac81c7 0x141c3288bcf02c6))) (q (q (w 0x5da071c4ab01c6 0x257449d899317fe 0x161c00c802c821f 0x1764b0805d0233) (w 0x2ffc0b181191085 0xf2c08c884c829b 0x4040a68263126e 0x38c087865300ba)) (q (w 0x440098005013e 0x81400d400580f2 0x9c42e880de8027 0x67c4818361040a) (w 0x350202ec655000a 0x27e2588c87026e 0x184411f813f0431 0x200c054841d0296)))) (q (q (q (w 0x3bc05581dd0722 0x7ac00d865505ae 0xca06fc5811ba2 0x9a41c880a90c22) (w 0x4402a81e50302 0x24ec2f681b900d2 0x4e2019c1eb0caa 0x3bc60a8be902a2)) (q (w 0x37c1a683910156 0x1bfc38289a90dbe 0x24ec03481eb0066 0x16040dc865517aa) (w 0x91456a40338036 0x291402a81e502c2 0x31143c587810e0e 0x261c168864d053e))) (q (q (w 0x24ec2f681b900d2 0xb94379819681bf 0x1b7c2688a41075a 0x1cc439989f10e06) (w 0x9d2071c0690e5a 0x1540f2821d02c2 0x1562f681b900d2 0x2904324845f162d)) (q (w 0x27c452286df188a 0x15438086ff0e0a 0x38c06f835906b6 0xcc4288f2b0a76) (w 0x49c2d881b90bda 0x24ec0178991130e 0x174002890317aa 0x1e432a8011129a))))) (q (q (q (q (w 0x15632a83608067 0xce32a81830066 0x3a72013c0ff004d 0x2d9a02ec83d19d6) (w 0x174067853b1502 0x28ec2558507179e 0xac07c802717fe 0x4447a890311ee)) (q (w 0xe440f0820c80bb 0x159404f40cf83d6 0x14ec0b08b67105a 0x4f406788511e56) (w 0x25744a680f90036 0x278c34883fd00be 0x24ea071c011005e 0x88408cc95d17fe))) (q (q (w 0x174402e801301c6 0x17603c80050066 0x292071caff11f9 0x1bac06780a5813e) (w 0x17c00c8bcf0152 0x214200cc0e307fa 0x143449d83cb0216 0x884008826312ba)) (q (w 0x17407180190026 0x6603c80050066 0x128a02ec7511205 0xb405240cf8516) (w 0x264c06783710b0e 0x4c5ff805f1276 0x64117807900ba 0x260203cc033000a)))) (q (q (q (w 0x2961fe805f0f8e 0x2940098df7021d 0xcc00c807901c6 0x1cc11b4005800a) (w 0x1ac40dd81968033 0x14a409a40338dea 0xca039c7d70852 0x23a2019c0d3018e)) (q (w 0x7a03cc0050caa 0x2d5c570401f99d6 0x155400f40a59076 0x25446c80c50956) (w 0x397c66740c591be 0x38ea067c6b11c9e 0x33c21480730f6e 0xa7423483ad074e))) (q (q (w 0x1a425a8669002a 0x9942238376819f 0xcc5b28e608217 0xce06380d3096a) (w 0x3532039c10b00e5 0x13b471d8ae701ee 0x1fd43fd89a50eca 0x33c063803300e6)) (q (w 0x3141eb80690bda 0x23940938015014a 0x194c4718669096a 0x1ce11088d28067) (w 0x23ac47480270066 0x16c403c8c9511ba 0x1446f801111b6 0x194447440118046)))))))) (q (q (q (q (q (q (q (w 0x16002801111da 0x22dc37480b51939 0x284c214829f061e 0x191c64186428023) (w 0x3c4720402393ae 0x278c0158af0804f 0x1e60a380168067 0x1200fcb95003d)) (q (w 0x140258903014e 0x11ea002c0050cae 0x25c03681590242 0xe0c28a406d820e) (w 0x74c0be8016812f 0x2d60be81aa814b 0x31607080e9002d 0x3a4067c19d00dd))) (q (q (w 0x7340ad80a481c3 0x83c14382db038e 0x223423640a5840e 0x182074c9f11c72) (w 0x57a030c005016a 0x6cc53b40b58616 0x309c0c5864d0972 0x27c44d584d3098e)) (q (w 0xeac1aa8d49100a 0x29c48141078cd2 0x7ac07380748217 0x1fe06e807e821f) (w 0x4861d98a971c85 0x1a34014c2050051 0x13344b5817512d6 0x144664135800a)))) (q (q (q (w 0x4f632a8134826f 0x101c008413f955e 0x26ac3b287c50ebe 0x203440288070e6a) (w 0x16b4294853708da 0x17a41af83550756 0x2d4576414b8cd2 0x4d432a8952816b)) (q (w 0x43c35e413f827e 0x17c1fe85470a12 0x4d44a9813f03fa 0x221c17d413f827a) (w 0x53603f80170102 0x46a09fc175027d 0x17ac01181550c3e 0x140dc835512c6))) (q (q (w 0x46e05388de8047 0x21240b081e91049 0x4f409f8952829f 0x144bb413d800a) (w 0x81c0e38daa827f 0x81c0e68e9682a3 0x73c20a84e082ab 0x7fc0388425018a)) (q (w 0x199a038c1b504f6 0x17f44c1415983fa 0x77c585415d920a 0x194c09e815d02bf) (w 0x23d20aec81103fa 0xac0ae82630bfa 0x57609e84e51022 0x20440fe815f15dd))))) (q (q (q (q (w 0x1394015815d0172 0x3d0a0aec811027a 0x9ec29383e9092e 0x5e40ed815718e6) (w 0x141400280e101ce 0x291c327415783fa 0xea4637899b0592 0x2a3c4d087671016)) (q (w 0x36f40e0878f0f26 0x17a41eb8da1115a 0x16b4585815711e6 0xf6c47d88ff11fa) (w 0x194c09e856b01f2 0x57433486751022 0x57e00282c7024e 0x1ce440e82c900f9))) (q (q (w 0x12d44ce812d0f1e 0x23d42a985ad1616 0x3e41ed813711fa 0x19a433a813d0ad6) (w 0x2044329815f00fb 0x5bc6b7413782ba 0x241209bc1371022 0x576408816f032a)) (q (w 0x2c08a84971ac1 0x300436c86ff008a 0xf4409680e714ca 0x2c2c0418bd91afa) (w 0x234c07c8bb70372 0x19a426085050cae 0x23f42f585ad11de 0x11600288fb0ca6)))) (q (q (q (w 0x1144798bff1add 0x4f40ae816f11fa 0x1164088653026e 0x654482807d1add) (w 0x2044329804502de 0x11440d8990808b 0x594087885080fb 0x1da041c045040a)) (q (w 0x6aa03bc1eb028e 0x31740eb8b2f0102 0x20b414a80e5013a 0x323c03b852702da) (w 0x214407381eb1192 0x9ba03bc00502ca 0xdbc02484e30276 0x3174094849f029a))) (q (q (w 0xa5408883a3013a 0x143c003816d105a 0x7ac07388c900ee 0x20741a6816510a2) (w 0x1142b584e501f2 0x14041807d027a 0x23a40ec868c800f 0x2532003c045000e)) (q (w 0x126003813d0836 0x25340b2852f0081 0x4bc18e868c8083 0x1c024804111d2) (w 0x1e022837d027a 0x54c0d484d50319 0x26e2024c5470083 0x2b42a3810f0082)))))) (q (q (q (q (q (w 0x5b401f88288083 0x194c020843917fe 0xfe163805f015a 0x562020c21119f9) (w 0x139401f85090176 0x1c02f813d07fa 0x14425403f808a 0x17a40208da080ef)) (q (w 0x2d1400283d70b5a 0x15ac138810f00ee 0x10633a80ad0ca6 0x1045ff84371689) (w 0x3e402f80ad0ca6 0x98c5ff85468083 0x4ac01f80410a12 0x1c02f83fd09ca))) (q (q (w 0xc201fc13d008a 0x1c01f804b015a 0x34e40d54007808a 0x25b40c982148063) (w 0x13540d4403f800e 0x2ffc46f81a30d86 0xfc47c805f0092 0x25ac329896512da)) (q (w 0xb5a01fc007027a 0x26a44df844301fa 0x1061aa813d01f2 0x17a41d4835f17b5) (w 0x58c0ab81671266 0x13044b38915042a 0x15c44b185ad0cea 0x1fd409e8e1f0ade)))) (q (q (q (w 0x194c4b280410f6a 0xfc334800711f2 0x82410a4045800a 0x2edc28283d10046) (w 0x1145ff85eb1266 0xfc4b18e1f0aca 0x194c4b2813d11f2 0x25ac08d8005000e)) (q (w 0x25aa011c00711f2 0x43c0a7403f800e 0x8c01f8007015a 0x32a43ce8dda8047) (w 0x12d420d8967122a 0x258c0118943027a 0x327201fc005000e 0x106c33484b51486))) (q (q (w 0x1c07c80231286 0x6fc3ca4045827a 0x11414f803f046a 0x1d143fa87811696) (w 0x10470f8355002a 0x16b4001805f11f2 0x3e44b5865312ca 0x106c3348963096a)) (q (w 0x4f400380231286 0x1e00389d9000a 0x8e002826b12a9 0x139409f81171a39) (w 0x1400389790046 0x329c1f2887c807f 0x3046b18225002e 0x1443184ab09f6))))) (q (q (q (q (w 0x1c2c9800e8083 0xdc07f400f800a 0x12d40288015126a 0x1c1aa800f128a) (w 0x25c433489731232 0xfc01189770ca6 0x195c470400f800a 0x3e0028977001e)) (q (w 0x25dc007822111f5 0x1ee40c7400f800a 0x1b400b40238cfa 0x31444440198032) (w 0x19540328eea806f 0xfe00385931602 0xfc022c1951205 0x1c2c98b01005e))) (q (q (w 0xfe05388e8805f 0x195401e40498caa 0x2c040178049008a 0x2c0410180070b26) (w 0x1a017c0070b26 0x494005404997aa 0x18ac3148103009a 0x243405b80870c76)) (q (w 0x1414984b10126 0x3042c08018809b 0x3bac003801996c2 0x267c231867a80a3) (w 0x1d940908e270816 0x201440389f11342 0x164c294853708da 0x1a41638127000e)))) (q (q (q (w 0x119404840658756 0x1c043b18097020e 0x43403280b5166e 0x49c33480f501e2) (w 0x1961d58355058e 0x1b844d58b4b134d 0x2034402874d0e6a 0x360c71f82a080db)) (q (w 0x1b6c38082d7193a 0x19403680e90e5a 0x19a40038593129a 0x1a41aa8987024e) (w 0x196163837d03f6 0x14403281c31dd5 0xbc024893b000e 0x2c6c2b64051801e))) (q (q (w 0x1604261406593e2 0x1a9c0dc83e280ef 0xb1c0938c4b03ca 0x28c436882c80fb) (w 0x2ac1c880a900fa 0x9c36a840b01de 0x1b843838767022a 0x1344050878b0f0e)) (q (w 0x11840f583ab00d2 0x7d469c8c14804f 0xe4410680ab023e 0x35438b407d83d6) (w 0x1d9c63b81b7133e 0x27c458d80650e06 0x86c4ad872d0e62 0x43403e834d0152))))))) (q (q (q (q (q (q (w 0x126c01380c301a6 0x1dc29180bf08c2 0x261c16381270b26 0x24ec1d5801b00d2) (w 0x9e2c08457129a 0x1cd41a680df00a9 0x26c4416878b013e 0x9c428853b02c2)) (q (w 0x4c2c08457129a 0x12449d80511206 0x1954017800f000e 0x9c32a8be6804f) (w 0x1262f7893a804f 0x391a014c0290942 0x17bc00c40518c06 0x240c2c080411276))) (q (q (w 0x3c00381c30052 0x1240094019804e 0x1c00c825517aa 0x6632a8027001e) (w 0x5ac41184b1083d 0x24c40a580230c02 0x2564488859301fe 0x195c46e800f0cd2)) (q (w 0x12ac00f4023800e 0x8c47b401f8a0e 0x250400f80250026 0xbc007812d00d6) (w 0x1c00c895d138a 0x58c11088f6803f 0x644ae801f108e 0x2f402b893a8033)))) (q (q (q (w 0x81c474801f95e2 0xea45ed4023800a 0x110c3fa87b502ce 0x387c45683d70ade) (w 0x3bac0968db11276 0x1c2c985ad06be 0x6407c8923130e 0x1304007866906aa)) (q (w 0x2b4c0bf804c804b 0x59c0b5830b105a 0x248c4c385930fea 0x154409684c11322) (w 0x2f5a013c00701ce 0x26fc22182d70462 0x9c77540299352 0x387c2b8856f0052))) (q (q (w 0x3e401280279302 0x1394011899106aa 0x81448180070032 0x2f5a017c20711d2) (w 0x26fc22182d70bba 0x5ac13940419352 0x2f6c38a83850e36 0x1e043da875f187a)) (q (w 0xd7c02087450fea 0xd5407c800f0b5a 0x15bc2b884b50cd2 0x24a024c0191c3e) (w 0xa4c0f6863b016e 0xf4441685e70962 0xd9412689dd02d6 0x15bc2b88bd70c3e))))) (q (q (q (q (w 0xa43fa80511c3e 0x261c49180491302 0x81c47480f906aa 0x814481802f129a) (w 0x139401189910cd2 0x1400780070032 0xf847838900809b 0xb5c0088d17037a)) (q (w 0x2014403873514e2 0x10a43a9804d101a 0x1e043af80510ee2 0x1244c080290fea) (w 0x58c70f85710ade 0x261c017894d096a 0x19a41aa80f91246 0x13940118991001e))) (q (q (w 0x81448180070032 0x3baa008c20711d2 0x1c2f4893b1b62 0x3e4013802f801e) (w 0x1394011899106aa 0x81448180070032 0x136008820711d2 0x1562eb85d513b9)) (q (w 0x20346ed873505d5 0x14402a8e6f0e7a 0x16b402087f50ebe 0x3c334835501f2) (w 0x15600c8e1f096a 0x3c1c38b83d90811 0xeac480816b0226 0x10a43ae80578be6)))) (q (q (q (w 0x1d843c080510ee2 0x1544c080290fea 0x253470f85710ade 0x26443348011009a) (w 0x240c07c83550046 0x164c103820511d2 0x64272800f000e 0x1c2008c923130e)) (q (w 0x8e0da80370392 0x23a40708f230149 0x2bc4011893b017a 0x1c2c98b01015e) (w 0x92011c00509ca 0x3e41aa8027005e 0x6400880230cea 0x1540244025807e))) (q (q (w 0x305c3978c20804f 0x30442a28146805f 0x20b414984ab056e 0xeac21e8900806f) (w 0x5ac01b87171276 0x3d1400385930616 0x387c2b78571096a 0x1fd402887810ec2)) (q (w 0x248c01389810052 0x253407c8355130e 0x440118669004a 0x9ca01bc00f0032) (w 0x19a41c2816b005e 0x1c6c1aa801901f2 0xbc02b8036805f 0x1dc438a84290eba)))))) (q (q (q (q (q (w 0x1d843c080510ebe 0x260401487450fea 0x387c2b8856f004e 0x1c2c980f906aa) (w 0x19a44918987001e 0x944a680110046 0x1fc03a40298032 0x33c791402f82aa)) (q (w 0xbc03f810302a2 0x10c0cd402f82aa 0x23a401782870332 0x253425a8f450052) (w 0x640088023004a 0x4400989028023 0xd3453e80a88023 0xed47694023813e))) (q (q (w 0x1d64357818b03c6 0x7a012c7130e22 0x224461401f800a 0x84c04d8cb705f6) (w 0x5ac41684b102f2 0x146d8855101ce 0x4746b981228053 0xbe05f8c1101ba)) (q (w 0x8e4146810300c1 0x187c6c7802f0502 0xf44737882d0aca 0x12ac036816b1c3e) (w 0xa44a6805b0fb6 0x7c4c886691dd6 0x1c1be835503f6 0x3e44c3801109ca)))) (q (q (q (w 0x5ca00fc01911d2 0x140f58db10aa2 0x256c30f80ea8053 0x1a0c300860512d2) (w 0x20b406581310266 0x1fd436c8161125a 0x23a407c89871b2a 0x3c01e89910cd2)) (q (w 0x24ec01488510032 0x1c00f89030132 0x18a403d402f8022 0xa546a08bc518ba) (w 0x15940b0882d0962 0xa4428803d005e 0x240c04c81191302 0x444748007003e))) (q (q (w 0xbe002801909ca 0x424315807b196d 0x142588295190e 0x2604017834d107e) (w 0x264014811910a2 0x64474801109ca 0x1c00f8903007a 0x87c1f780788053)) (q (w 0x26040f782bb017e 0x1a7c0d881b90c3e 0x2a3c39a880b05ae 0x19a407c899d0f2e) (w 0x7ac003803d1322 0x3c4466580fa805f 0x35f416b872d13e2 0x16b42f58bb70372))))) (q (q (q (q (w 0x2ab201bc4b501f2 0x2fc01b89810c52 0x15bc2d38dd10a46 0x4400c802f0aca) (w 0x264433488e9130e 0x3c00f8903007a 0x1c2558029129a 0xc409c402f800a)) (q (w 0x13c60f4031800a 0x1fc73c85650156 0x18c08f80310186 0xe44416820d0516) (w 0x6e0f5801b190e 0xf4c1ec80650e59 0x34c494852312b6 0x17bc03483ab1a6a))) (q (q (w 0x86c49d850d1aba 0x6c1a680a9005e 0x261c00884e5001e 0xf44c888e901f2) (w 0x12d4003801f1206 0xbe00c8029129a 0x20b42b28d830045 0x5845b387350dc2)) (q (w 0x3cac064853b0f16 0xa44a6802f10a2 0x7c481803d1322 0x6400388e901f2) (w 0x42a008c9870022 0x2ca008c0110096 0x164c0338141017a 0x1432b81fd09ca)))) (q (q (q (w 0x236c00188d8803f 0xc4a011c6571bc2 0x2a3c4f8880b1c72 0xe0427486050f1e) (w 0x23641eb82a7096a 0x3c70f8de111b6 0x19a432b81270032 0xea45ed80f28053)) (q (w 0x17a43fa87b506be 0x3e41aa85ad0082 0x236c1318949125e 0x19a409380070b26) (w 0x642b78571001e 0x24dc49c8026805f 0x194c0038593012a 0x20047374027824e))) (q (q (w 0x2ab4291861f1576 0x7746e880cd0b4e 0x3e40b18003109a 0x12d40038653001e) (w 0x3b8a018c0050032 0x3dc37c8e4f19ca 0xf5c2f487710852 0xc46f088e50046)) (q (w 0xbc25a80270702 0xa42b285710ade 0x49c0ac850301fe 0x7c33486750cae) (w 0x3c00380190022 0x23d414888d2803f 0x4c00f8a3b01c6 0x3fc0ac86570a06))))))))) (q (q (q (q (q (q (w 0x1c0088019001e 0x1405e8c948027 0xea477d8d48803f 0x26ac4048b4b14ce) (w 0x27543a687351342 0x6e41af87cb0f86 0x98c4a485ad166a 0x3c33485ef0032)) (q (w 0x1ac008402386aa 0x61c02c4027800e 0x9c00c84e50282 0x3422014c011000e) (w 0x8422a8a530116 0x19d4010c29b0856 0x1a4428384ab0052 0x44329801909ca))) (q (q (w 0xa60028027000e 0x7e0a0801f01b1 0x15bc40f8b0f006d 0x24e470f816b0aca) (w 0x44329892f126e 0x3c3348013000e 0xdea017c3550032 0x35742b787db0702)) (q (w 0xe8470f82f91752 0x3c0178bff0046 0x19a409380130ca6 0x440138029003e) (w 0x8e003801909ca 0x11a41c080151e1d 0x2b3c25a800310d2 0x236c47288d911c6)))) (q (q (q (w 0xa400f86690046 0x13940078007004e 0x4c00886530032 0x9200ac005024e) (w 0xd643268ddb1432 0xb540c2860306b6 0x2a3c7698c3105ae 0x1f2437f87b50e6a)) (q (w 0x27fc02383a50f96 0x19a46be861f1afe 0x17ac0dc80f9155a 0x234c4fe81410b5a) (w 0x17c1a4804511fa 0x139400783fd0956 0x49c00986530032 0x4428184c1002a))) (q (q (w 0x23f2007c005000e 0x1cc3298bff0442 0x4400c800f1476 0x82007c0150026) (w 0x194c34885070956 0x23a00fc005000e 0x98c47e83cb015a 0x28ec009865317fe)) (q (w 0x1c2c98001003e 0x4400a84e5001e 0x4400a80730032 0x692000c0110cae) (w 0x92406b800b0b16 0x2572003ccb302d2 0x264a007c0010306 0x42728af1000e))))) (q (q (q (q (w 0x3b2003c991001e 0x39c00b824f1082 0x19d456d8363003a 0x3bac0008993000e) (w 0x1458389928023 0x5bc4b585870002 0x19d4008816310a2 0x3c4c984e5000e)) (q (w 0x3444b540078002 0x44c9816f1dd6 0x1c49d8003129a 0x4fc00788e901f2) (w 0x264c0bb80011e62 0x9ec00440038002 0x66c062815b028a 0xc4ca81fd00de))) (q (q (w 0x55c10a40078002 0x1c33a893f16f2 0xc0fe89510072 0x5ac02940078002) (w 0x1c2f483d713da 0x26140fe865512c2 0x23b44bd80030ca6 0x194400280010072)) (q (w 0x147ae40078006 0x2de44b740098002 0x7f4328800f8002 0xc0b780011d56) (w 0x195414889608023 0x19440008653130a 0x260008df30012 0x195c00180070022)))) (q (q (q (w 0x44c940038006 0x240c102817a800f 0x1d44008c0070006 0x42001c0010006) (w 0x312009c0030732 0x1bc20981f90392 0x440fe865304e2 0x44a880390006)) (q (w 0x5e0088657002b 0x4c00180350021 0x4432880170982 0x5e32880108027) (w 0x66008805f0005 0x5c4a883bf0029 0x400980030022 0x4432b80088007))) (q (q (w 0x232001c0030032 0x36a004c1eb01ce 0x2ad2008c4af0076 0x4e000899300be) (w 0xd4c13483f10049 0xb5416b8641053e 0x61430086031b7e 0x1ed476985bb0e6a)) (q (w 0x11c1d287cb0dfe 0x2ab430f8d7f13fe 0x6e408289fd0282 0x261448385eb0b5a) (w 0x264c329805f001e 0x24ac4c688ed01f2 0x2584255850112f6 0x24fc009896f001a)))))) (q (q (q (q (q (w 0x3600080050006 0x344c981e7001d 0x36000893f0026 0x194448180090d19) (w 0x109c0b7800d0013 0x1124006400f801a 0x194449d400f801e 0x2532006c00f001a)) (q (w 0x36000800d05e6 0x404007c6531325 0x23b44b783fd02ea 0x4e00280030002) (w 0x42406281d1104d 0x241c097817100de 0x3401c8013014e 0x5bc21340138002))) (q (q (w 0x35e44b540158026 0x400a80130012 0xc5ff81748013 0x2e41318013800a) (w 0x34004894d1286 0x40422b89608013 0xff447689930ca6 0x264a00ac0010006)) (q (w 0x344a880150cae 0x3baa00ac0010012 0x52200bc0d10ca2 0x6613188db1656) (w 0x5400683fd002e 0x5e05380030012 0x3447689e71325 0x260200ec0010006)))) (q (q (q (w 0xff432888e90232 0x129c481401f8006 0x115c00f86530c4e 0x341fe801d0032) (w 0x2600180170012 0x26004865d0029 0x25bc47680131309 0x1304004400d8002)) (q (w 0x50c22d81468027 0x5465b8102802b 0x4200ac0110112 0x5ac416858703e6) (w 0x133449d816310a2 0x2a00bc0071206 0x61c0ee8dd11122 0x1400384cd0afe))) (q (q (w 0x240a005c9031dd6 0x2c1fe84cd010a 0x5da00cc007002e 0x64428853b10d2) (w 0x5c005895d0066 0xc004800712ee 0x1954005c0050026 0x19440008f36802f)) (q (w 0x2fec0f940198016 0x20642578011002a 0x23e44838b0b02da 0x19d42a1886911e6) (w 0x194c47e88fb0056 0x6400b88f70016 0x400280030012 0x2c00b8c2c8023))))) (q (q (q (q (w 0x3d7400540158002 0x20c200cc001000a 0x58c0b58855045a 0x194c28386510536) (w 0x2c00b802b0cea 0x4c00480010022 0xa440044005800a 0xb46e8847c802f)) (q (w 0x207c2588a310b0e 0x24fc0b1816b1086 0x6400b8011000a 0x2a002c001002a) (w 0x144c280118ca2 0x16000800b0ca6 0x400580111ae9 0x16000805d000a))) (q (q (w 0x2f5409a400b86fa 0x141fe805f12ba 0x75448781088023 0x163c1b8886b052a) (w 0x1744163816d105a 0x141fe805f1326 0x264a00ac0010006 0x6a00bc0011bde)) (q (w 0x4407c899306e2 0x1400483fd00be 0x20b2008c0010006 0x5842c38371013e) (w 0x544b5801110a2 0x141fe805f1326 0x17c4c940118002 0x5dc002800107fa)))) (q (q (q (w 0x141fe805f0022 0x560008a0c8023 0xb1c49f800f0019 0x16da006c0010022) (w 0x14bc33981eb0922 0x59420d84b510a2 0x4d41d585ef00d2 0x4409f893b12d6)) (q (w 0xc0048005001a 0x1a006c00d0ca2 0x121c00b400f8cb6 0xf6435487550d46) (w 0x3cac06380d307a6 0x143425a8d5d1252 0x1a41d5800f12ba 0x2c449d89870bde))) (q (w 0x441638127027e 0xc0048013001a 0x40400a40098016 0xc00486530022) (w 0x600486510002 0x600085b5000d 0x82210009 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h44 h58 h59 h64 h79 h116 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1041 u116 116),Z1822,Z2753⟩,⟨⟨Z284,Z4004,Z284,Z284⟩,(R u120 Z1218 120),(R u101 Z1999 101),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z550 79),Z4074,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1470,Z2260,Z3509⟩,⟨⟨Z883,(R Z4151 u60 60),Z883,Z883⟩,(R u16 Z1614 16),(R u79 Z2415 79),Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3907,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1079 21),(R Z1869 u116 116),Z2823⟩,⟨⟨(R u79 Z346 79),Z4023,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1251 57),Z2048,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u79 Z648 79),Z4092,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1519,(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨Z925,(R u101 (R u65 Z1692 65) 101),(R Z2482 u128 128),Z3755⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3948,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1129,(R u37 Z1906 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4040,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1338 u89 89) u122 122),Z2117,Z3339⟩,⟨⟨Z716,Z4114,Z716,Z716⟩,Z1544,Z2356,Z3610⟩,⟨Z956,Z1754,(R Z2566 u58 58),Z3784⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3986,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u85 Z1169 85),Z1958,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z495,Z4057,Z495,Z495⟩,Z1424,(R (R Z2168 u105 105) u122 122),Z3439⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z4132,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,Z1580,Z2376,Z3652⟩,⟨(R Z1011 u28 28),Z1788,(R Z2616 u59 59),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1060 85),(R Z1840 u44 44),(R Z2776 u56 56)⟩,⟨⟨Z288,(R Z4011 u60 60),Z288,Z288⟩,Z1222,Z2016,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u79 Z557 79),Z4079,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1496 u89 89) u125 125),(R Z2271 u76 76),Z3517⟩,⟨⟨Z898,(R Z4157 u60 60),Z898,Z898⟩,Z1643,(R u79 Z2421 79),Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3911,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1085 21),(R u37 (R Z1888 u5 5) 37),(R u120 Z2838 120)⟩,⟨⟨Z402,Z4027,Z402,Z402⟩,Z1296,(R u120 Z2053 120),Z3321⟩,⟨⟨(R u79 Z660 79),Z4100,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1529,Z2335,Z3570⟩,⟨Z930,Z1724,(R (R Z2486 u80 80) u128 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3952,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨Z469,Z4044,Z469,Z469⟩,Z1352,(R Z2139 u44 44),Z3359⟩,⟨⟨(R Z721 u80 80),Z4118,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1550,Z2362,Z3617⟩,⟨Z968,Z1760,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3791⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3992,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1182,(R u37 Z1969 37),(R u57 Z3106 57)⟩,⟨⟨Z505,(R Z4062 u60 60),Z505,Z505⟩,Z1431,(R (R Z2191 u44 44) u59 59),Z3449⟩,⟨⟨(R u16 Z793 16),Z4136,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u79 Z1585 79),Z2385,Z3658⟩,⟨Z1016,Z1798,Z2650,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),Z1851,(R u120 Z2792 120)⟩,⟨⟨(R Z296 u69 69),Z4015,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1226 120),Z2029,Z3211⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4083,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,Z1507,(R Z2275 u76 76),Z3524⟩,⟨⟨Z904,(R Z4165 u60 60),Z904,Z904⟩,(R (R Z1656 u80 80) u128 128),Z2429,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R u101 Z1892 101),(R u120 Z2842 120)⟩,⟨⟨Z406,Z4032,Z406,Z406⟩,(R (R Z1312 u28 28) u58 58),(R u120 Z2057 120),Z3327⟩,⟨⟨(R u16 Z683 16),Z4104,(R u16 Z683 16),(R u16 Z683 16)⟩,Z1536,Z2342,Z3577⟩,⟨Z936,Z1729,Z2541,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3958 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u101 Z1934 101),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u12 Z473 12),Z4049,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R Z1363 u28 28) u59 59),(R (R Z2143 u44 44) u58 58),Z3403⟩,⟨⟨(R u79 Z765 79),Z4123,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1557,Z2368,Z3632⟩,⟨Z979,Z1765,Z2594,Z3810⟩⟩,⟨⟨⟨Z177,Z3996,Z177,Z177⟩,Z1199,(R u101 Z1985 101),(R u57 Z3118 57)⟩,⟨⟨(R u12 Z515 12),Z4066,(R u12 Z515 12),(R u12 Z515 12)⟩,(R Z1441 u76 76),(R Z2196 u59 59),Z3491⟩,⟨⟨(R u16 (R Z801 u15 15) 16),Z4141,(R u16 (R Z801 u15 15) 16),(R u16 (R Z801 u15 15) 16)⟩,(R u79 Z1589 79),Z2399,Z3665⟩,⟨Z1027,Z1808,(R (R Z2668 u56 56) u60 60),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3903,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1865 u116 116),Z2796⟩,⟨⟨Z332,Z4019,Z332,Z332⟩,(R u57 Z1239 57),Z2044,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4087,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1515,(R u37 Z2287 37),Z3546⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),(R u16 Z2450 16),Z3742⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1110 85),(R u101 Z1898 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z429,Z4036,Z429,Z429⟩,Z1326,(R u57 Z2074 57),Z3335⟩,⟨⟨Z705,Z4108,Z705,Z705⟩,Z1540,Z2347,Z3593⟩,⟨Z945,Z1749,Z2560,Z3778⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,(R u85 Z1159 85),(R u101 Z1939 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z479,Z4053,Z479,Z479⟩,(R Z1367 u59 59),Z2161,Z3432⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4127,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1566,Z2372,Z3641⟩,⟨Z989,Z1774,Z2604,Z3820⟩⟩,⟨⟨⟨Z186,Z4000,Z186,Z186⟩,Z1214,(R u101 Z1995 101),Z3168⟩,⟨⟨(R u12 Z522 12),Z4070,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1446 u76 76),Z2252,Z3501⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4146,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u79 Z1599 79),Z2411,Z3684⟩,⟨(R Z1037 u116 116),Z1815,(R u37 (R u21 Z2719 21) 37),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),Z1828,Z2770⟩,⟨⟨Z285,Z4006,Z285,Z285⟩,Z1219,(R u101 Z2000 101),(R Z3183 u58 58)⟩,⟨⟨(R u79 Z551 79),(R Z4076 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u85 Z1475 85),Z2261,Z3512⟩,⟨⟨Z894,Z4152,Z894,Z894⟩,(R u16 Z1620 16),Z2416,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1080 21),(R Z1870 u116 116),Z2824⟩,⟨⟨(R u16 Z373 16),Z4024,(R u16 Z373 16),(R u16 Z373 16)⟩,Z1256,(R u120 Z2049 120),Z3317⟩,⟨⟨Z651,(R Z4097 u60 60),Z651,Z651⟩,Z1521,Z2329,Z3566⟩,⟨Z926,(R u101 (R u65 Z1698 65) 101),(R Z2483 u80 80),Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4041,Z459,Z459⟩,(R (R Z1339 u89 89) u122 122),Z2124,Z3341⟩,⟨⟨(R Z718 u80 80),Z4115,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1545,Z2358,Z3613⟩,⟨Z957,Z1755,(R Z2567 u58 58),Z3786⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3987,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1170 85),(R u37 Z1959 37),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z502,Z4058,Z502,Z502⟩,Z1425,(R Z2169 u122 122),Z3441⟩,⟨⟨(R u16 (R u12 Z789 12) 16),Z4133,(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,(R u79 Z1582 79),Z2379,Z3653⟩,⟨(R Z1013 u28 28),Z1791,(R Z2618 u59 59),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1061 85),(R Z1842 u44 44),(R Z2777 u56 56)⟩,⟨⟨Z290,(R Z4012 u60 60),Z290,Z290⟩,(R u120 Z1223 120),Z2018,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z562 u76 76),Z4080,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1500,(R Z2272 u76 76),Z3519⟩,⟨⟨Z899,Z4158,Z899,Z899⟩,(R Z1653 u80 80),(R u79 Z2424 79),Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3913,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u101 Z1889 101),(R u120 Z2839 120)⟩,⟨⟨(R Z403 u80 80),Z4028,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1305,(R u120 Z2054 120),Z3322⟩,⟨⟨(R Z669 u69 69),Z4101,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1530,Z2336,Z3572⟩,⟨Z932,Z1726,(R (R Z2487 u80 80) u128 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3953,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z470 12),Z4045,(R u12 Z470 12),(R u12 Z470 12)⟩,Z1353,(R (R Z2140 u44 44) u58 58),Z3378⟩,⟨⟨(R Z723 u80 80),Z4119,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1551,Z2365,Z3618⟩,⟨Z969,Z1761,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3792⟩⟩,⟨⟨⟨Z164,Z3993,Z164,Z164⟩,Z1187,(R u37 Z1970 37),(R u57 Z3111 57)⟩,⟨⟨(R Z506 u76 76),Z4063,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1433,(R (R Z2193 u44 44) u59 59),Z3470⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R Z4138 u60 60),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,Z1586,Z2388,Z3660⟩,⟨Z1020,Z1799,Z2651,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),Z1855,(R u120 Z2793 120)⟩,⟨⟨(R Z298 u69 69),Z4016,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1227 120),(R Z2035 u56 56),Z3227⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4084,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,Z1511,Z2276,Z3525⟩,⟨⟨Z905,(R Z4166 u60 60),Z905,Z905⟩,(R (R Z1657 u80 80) u128 128),Z2435,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u101 Z1894 101),Z2851⟩,⟨⟨(R u1 Z408 1),Z4033,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1313 u58 58),Z2059,Z3328⟩,⟨⟨(R u16 Z684 16),Z4105,(R u16 Z684 16),(R u16 Z684 16)⟩,Z1537,Z2343,Z3578⟩,⟨Z941,Z1732,Z2548,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1154,(R u101 Z1936 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u12 Z474 12),Z4050,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R Z1364 u28 28) u59 59),Z2154,Z3408⟩,⟨⟨(R u79 Z767 79),Z4124,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1558,Z2369,Z3635⟩,⟨Z985,Z1770,Z2598,Z3813⟩⟩,⟨⟨⟨Z179,Z3997,Z179,Z179⟩,(R Z1205 u56 56),(R u101 Z1986 101),(R u57 Z3124 57)⟩,⟨⟨(R u12 Z516 12),Z4067,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1443 u76 76),(R Z2218 u105 105),Z3495⟩,⟨⟨Z830,Z4142,Z830,Z830⟩,(R u79 Z1591 79),(R Z2404 u15 15),Z3666⟩,⟨Z1029,Z1810,(R (R Z2672 u56 56) u60 60),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3904,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z1866,Z2797⟩,⟨⟨(R u79 Z334 79),Z4020,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1242 57),(R u120 Z2045 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4088,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1516,(R u101 Z2304 101),Z3550⟩,⟨Z922,(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64),Z3746⟩⟩,⟨⟨⟨Z88,Z3945,Z88,Z88⟩,(R u85 Z1111 85),(R u101 Z1901 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u65 Z434 65),Z4037,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1328,(R u57 Z2076 57),Z3336⟩,⟨⟨Z706,(R Z4111 u60 60),Z706,Z706⟩,Z1541,Z2348,Z3598⟩,⟨Z946,Z1750,(R Z2562 u58 58),Z3780⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3983,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1166 85),(R u101 Z1940 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z484,Z4054,Z484,Z484⟩,(R Z1388 u89 89),(R (R Z2164 u105 105) u122 122),Z3433⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4128,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1571,Z2373,Z3644⟩,⟨Z990,Z1775,Z2607,Z3821⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4001,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1215 120),(R u101 Z1996 101),Z3178⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,Z1447,Z2254,Z3505⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4147,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1601,(R u79 Z2412 79),Z3689⟩,⟨(R Z1038 u116 116),Z1817,(R u37 (R u21 Z2720 21) 37),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1057 21),Z1834,Z2771⟩,⟨⟨Z286,Z4007,Z286,Z286⟩,Z1220,Z2009,Z3204⟩,⟨⟨(R u79 Z555 79),Z4077,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1481 85),Z2263,Z3514⟩,⟨⟨Z896,Z4153,Z896,Z896⟩,(R (R Z1628 u28 28) u64 64),(R u79 Z2417 79),Z3710⟩⟩,⟨⟨⟨Z61,Z3909,Z61,Z61⟩,(R u21 Z1081 21),(R u37 Z1875 37),(R Z2829 u56 56)⟩,⟨⟨(R Z400 u80 80),Z4025,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1288,(R u120 Z2051 120),Z3318⟩,⟨⟨Z654,(R Z4098 u60 60),Z654,Z654⟩,Z1524,Z2330,Z3568⟩,⟨Z927,Z1712,(R (R Z2484 u80 80) u128 128),Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨(R u12 Z462 12),Z4042,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1340 u122 122),Z2135,Z3351⟩,⟨⟨(R Z719 u80 80),Z4116,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1546,Z2359,Z3614⟩,⟨Z959,Z1756,Z2586,Z3787⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3988,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u85 Z1171 85),(R u37 Z1960 37),(R u123 Z3088 123)⟩,⟨⟨Z503,Z4059,Z503,Z503⟩,Z1427,Z2170,Z3443⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z4134,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,Z1583,Z2382,Z3654⟩,⟨(R Z1014 u28 28),Z1796,(R Z2620 u59 59),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R Z1843 u44 44),(R u120 Z2790 120)⟩,⟨⟨Z291,Z4013,Z291,Z291⟩,(R u120 Z1224 120),Z2022,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4081,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,Z1501,(R Z2273 u76 76),Z3521⟩,⟨⟨Z901,Z4160,Z901,Z901⟩,(R Z1654 u128 128),(R u79 Z2426 79),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3915 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R u101 Z1890 101),(R u120 Z2840 120)⟩,⟨⟨(R Z404 u80 80),Z4029,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1310 u28 28) u58 58),Z2055,Z3323⟩,⟨⟨Z671,Z4102,Z671,Z671⟩,Z1532,Z2340,Z3574⟩,⟨Z933,Z1727,(R u57 Z2490 57),Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z471 12),(R Z4047 u60 60),(R u12 Z471 12),(R u12 Z471 12)⟩,Z1355,(R (R Z2141 u44 44) u58 58),Z3380⟩,⟨⟨(R u79 Z761 79),(R Z4121 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,Z1553,Z2366,Z3619⟩,⟨Z970,Z1762,(R (R Z2592 u113 113) u122 122),Z3794⟩⟩,⟨⟨⟨Z173,Z3994,Z173,Z173⟩,Z1193,(R u37 Z1972 37),(R u57 Z3112 57)⟩,⟨⟨(R Z507 u76 76),Z4064,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1435,(R (R Z2194 u44 44) u59 59),Z3471⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z4139,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,(R u79 Z1587 79),Z2390,Z3661⟩,⟨Z1023,Z1800,Z2657,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),Z1859,(R u120 Z2794 120)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4017,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u120 Z1228 120),Z2042,Z3231⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4085,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,Z1512,(R u37 Z2278 37),Z3540⟩,⟨⟨Z906,Z4167,Z906,Z906⟩,(R (R Z1658 u80 80) u128 128),(R u16 Z2439 16),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u101 Z1895 101),Z2858⟩,⟨⟨(R u1 Z417 1),Z4034,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2067 57),Z3331⟩,⟨⟨(R u16 Z687 16),Z4106,(R u16 Z687 16),(R u16 Z687 16)⟩,Z1538,Z2345,Z3579⟩,⟨Z943,Z1734,Z2551,Z3775⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),(R u101 Z1937 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u12 Z475 12),Z4051,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R Z1365 u28 28) u59 59),Z2156,Z3417⟩,⟨⟨(R u79 Z768 79),Z4125,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1560,Z2370,Z3637⟩,⟨Z986,Z1771,Z2600,Z3816⟩⟩,⟨⟨⟨Z180,Z3998,Z180,Z180⟩,(R Z1206 u56 56),(R u101 Z1987 101),Z3158⟩,⟨⟨(R u12 Z520 12),Z4068,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1444 u76 76),Z2250,Z3496⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4143,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u79 Z1595 79),(R Z2406 u15 15),Z3668⟩,⟨Z1032,Z1813,(R u37 (R u21 Z2710 21) 37),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R Z1867 u116 116),Z2804⟩,⟨⟨(R u79 Z335 79),Z4021,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1245 57),Z2046,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u79 Z645 79),Z4089,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1517,(R u101 Z2311 101),Z3559⟩,⟨Z923,(R u37 (R u1 Z1677 1) 37),Z2462,Z3749⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3946,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4038,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1336 u89 89) u122 122),(R u57 Z2080 57),Z3337⟩,⟨⟨Z707,Z4112,Z707,Z707⟩,Z1542,Z2351,Z3602⟩,⟨Z953,Z1752,(R Z2563 u58 58),Z3782⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3984,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u85 Z1167 85),(R u101 Z1941 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,Z1421,(R (R Z2166 u105 105) u122 122),Z3436⟩,⟨⟨(R (R u79 Z774 79) u80 80),(R Z4130 u60 60),(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,(R Z1574 u15 15),Z2374,Z3645⟩,⟨Z992,Z1782,Z2613,Z3823⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4002,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1216,(R u101 Z1997 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z532,Z4072,Z532,Z532⟩,(R u21 Z1449 21),Z2255,Z3506⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4148,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1606,Z2413,Z3690⟩,⟨(R Z1039 u116 116),Z1818,(R u101 (R u85 Z2736 85) 101),Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1839 u44 44),Z2773⟩,⟨⟨Z287,Z4008,Z287,Z287⟩,(R u120 Z1221 120),Z2011,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4078,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1487 85),Z2266,Z3515⟩,⟨⟨Z897,(R Z4156 u60 60),Z897,Z897⟩,Z1637,(R u79 Z2418 79),Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3910,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1083 21),(R u37 Z1879 37),(R u120 Z2837 120)⟩,⟨⟨(R Z401 u80 80),Z4026,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1294,Z2052,Z3319⟩,⟨⟨(R u79 Z656 79),Z4099,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1527,Z2332,Z3569⟩,⟨Z929,Z1723,(R (R Z2485 u80 80) u128 128),Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z463 12),Z4043,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1341,(R (R Z2138 u44 44) u58 58),Z3353⟩,⟨⟨(R Z720 u80 80),Z4117,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1548,Z2361,Z3615⟩,⟨Z967,Z1758,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3789⟩⟩,⟨⟨⟨Z160,Z3991,Z160,Z160⟩,Z1180,(R u37 Z1961 37),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z504,Z4060,Z504,Z504⟩,Z1429,Z2188,Z3446⟩,⟨⟨(R u16 Z792 16),Z4135,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1584,Z2383,Z3656⟩,⟨(R Z1015 u28 28),Z1797,(R (R Z2643 u113 113) u116 116),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R Z1844 u44 44),(R u120 Z2791 120)⟩,⟨⟨Z293,Z4014,Z293,Z293⟩,Z1225,Z2024,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u12 Z567 12),Z4082,(R u12 Z567 12),(R u12 Z567 12)⟩,Z1504,(R Z2274 u76 76),Z3522⟩,⟨⟨Z903,Z4161,Z903,Z903⟩,(R (R Z1655 u80 80) u128 128),(R u79 Z2428 79),Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3916,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1105 85),(R u101 Z1891 101),(R u120 Z2841 120)⟩,⟨⟨(R Z405 u80 80),(R Z4031 u60 60),(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1311 u28 28) u58 58),(R u120 Z2056 120),Z3325⟩,⟨⟨(R u16 Z675 16),Z4103,(R u16 Z675 16),(R u16 Z675 16)⟩,Z1533,Z2341,Z3575⟩,⟨Z934,Z1728,Z2511,Z3769⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1143 21),(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u12 Z472 12),Z4048,(R u12 Z472 12),(R u12 Z472 12)⟩,Z1358,(R Z2142 u58 58),Z3384⟩,⟨⟨(R u79 Z764 79),Z4122,(R u79 Z764 79),(R u79 Z764 79)⟩,Z1554,Z2367,Z3620⟩,⟨Z972,Z1763,(R (R Z2593 u116 116) u122 122),Z3795⟩⟩,⟨⟨⟨Z174,Z3995,Z174,Z174⟩,Z1194,Z1983,(R u57 Z3117 57)⟩,⟨⟨Z512,Z4065,Z512,Z512⟩,Z1438,(R (R Z2195 u44 44) u59 59),Z3488⟩,⟨⟨(R u16 (R u12 Z796 12) 16),Z4140,(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,Z1588,Z2394,Z3663⟩,⟨Z1026,Z1801,Z2663,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1069 85),Z1862,(R u120 Z2795 120)⟩,⟨⟨(R u79 Z331 79),Z4018,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1229,(R u120 Z2043 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,Z1513,(R u37 Z2285 37),Z3545⟩,⟨Z908,Z1659,(R u16 Z2444 16),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),(R u101 Z1896 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4035,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1325,(R u57 Z2070 57),Z3333⟩,⟨⟨Z704,Z4107,Z704,Z704⟩,Z1539,Z2346,Z3591⟩,⟨Z944,Z1735,Z2557,Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3981,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),(R u101 Z1938 101),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,(R (R Z1366 u28 28) u59 59),Z2158,Z3427⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4126,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1562,Z2371,Z3639⟩,⟨Z988,Z1773,Z2601,Z3817⟩⟩,⟨⟨⟨Z183,Z3999,Z183,Z183⟩,Z1213,(R u101 Z1988 101),Z3166⟩,⟨⟨(R u12 Z521 12),Z4069,(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1445 u76 76),Z2251,Z3500⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4145 u60 60),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u79 Z1596 79),Z2409,Z3670⟩,⟨Z1036,Z1814,(R u37 (R u21 Z2716 21) 37),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3906,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R Z1868 u116 116),Z2806⟩,⟨⟨(R u79 Z343 79),Z4022,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1248 57),(R u120 Z2047 120),(R Z3237 u59 59)⟩,⟨⟨(R u79 Z647 79),Z4090,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1518,(R u101 Z2317 101),Z3563⟩,⟨Z924,(R u37 (R u1 Z1678 1) 37),Z2472,Z3752⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3947,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1128,Z1905,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4039,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1337 u89 89) u122 122),(R u57 Z2083 57),Z3338⟩,⟨⟨Z715,Z4113,Z715,Z715⟩,Z1543,Z2353,Z3608⟩,⟨Z954,Z1753,(R Z2565 u58 58),Z3783⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3985,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1168 85),Z1957,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z492,Z4056,Z492,Z492⟩,Z1422,(R (R Z2167 u105 105) u122 122),Z3437⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4131,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,(R Z1577 u15 15),Z2375,Z3651⟩,⟨Z993,Z1785,(R Z2615 u59 59),Z3824⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4003,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u120 Z1217 120),(R u101 Z1998 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z538 u15 15),Z4073,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u21 Z1452 21),Z2257,Z3508⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4149,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u16 Z1609 16),Z2414,Z3696⟩,⟨(R Z1040 u116 116),Z1821,(R u101 (R u85 Z2742 85) 101),Z3879⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
