import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2751764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211615) (lf 57349) (lf 57349)) (lf 121508719763613) (lf 69823216705591) (lf 6913040483)) (node (node (lf 40134926016521) (lf 116557896908816) (lf 40134926016521) (lf 40134926016521)) (lf 88255274414894044026257412) (lf 127008023060679) (lf 2023651)) (node (node (lf 1543675923) (lf 1925155) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 12396576851988690042896) (lf 3416479)) (node (node (lf 100615582834835) (lf 116561655005256) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036711974) (lf 9150562459341049888920) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (lf 855771900466610318) (lf 175926021685280) (lf 61029808365607)) (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 56628003282983) (lf 1477220814650114056) (lf 17114783927)) (node (node (lf 46730922074131) (lf 126455112319016) (lf 46730922074131) (lf 46730922074131)) (lf 4228243471) (lf 186922681647172) (lf 3457297)) (node (node (lf 1253401) (lf 139652204838996) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 123709890978005) (lf 3277119))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 10625756950164750401552) (lf 42336097181701) (lf 2040037)) (node (node (lf 112711552868493) (lf 13087506460) (lf 112711552868493) (lf 112711552868493)) (lf 8486322024707362447522) (lf 1925339) (lf 17114816731)) (node (node (lf 83418980840616371454885892) (lf 16644472884) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3959873587) (lf 1540282755446358038) (lf 3522841)) (node (node (lf 7969822190145161576596) (lf 15772450916) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685107355) (lf 69825498701911) (lf 3342663))) (node (node (node (lf 13355901063) (lf 3359103) (lf 13355901063) (lf 13355901063)) (lf 811043) (lf 125908377182341) (lf 7315693645)) (node (node (lf 927837190414786694) (lf 12215148598) (lf 927837190414786694) (lf 927837190414786694)) (lf 385069) (lf 6376005711) (lf 1148555360443547838)) (node (node (lf 117110136283269) (lf 14227767363) (lf 117110136283269) (lf 117110136283269)) (lf 11363464594523139899412) (lf 136903762043081) (lf 3326247)) (node (lf 981886983818403986) (lf 499741) (lf 140202699579599) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 8117414157133615939732) (lf 140200551866551) (lf 1876069)) (node (node (lf 79791760605869319544422404) (lf 9664552976) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 99517145063557) (lf 127008023044231) (lf 2056403)) (node (node (lf 5570224147) (lf 2031779) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 6107603027) (lf 3522821)) (node (node (lf 14429659287) (lf 126457259802696) (lf 14429659287) (lf 14429659287)) (lf 11437260579116744491030) (lf 6376087635) (lf 3424565))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 999903581619536014) (lf 1597507) (lf 13208364209366475784230)) (node (node (lf 7379454317793297612932) (lf 125354526933016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 56628540203047) (lf 972888033719779464) (lf 2040055)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 186922681532436) (lf 3277077)) (node (node (lf 1261021641035644936) (lf 14362173526) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101716973658265) (lf 123709890928797) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3539315) (lf 2617319431) (lf 2617319431)) (lf 10805780625) (lf 55531042086981) (lf 16711983273)) (node (node (lf 112711552966797) (lf 123155772080156) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 7315529805) (lf 25502367852)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 9076798002144061571270) (lf 3391773)) (node (node (lf 1269787) (lf 15772467302) (lf 1269787) (lf 1269787)) (lf 9224227824150620029082) (lf 12913153249393756520526) (lf 3457353))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 13745036271623) (lf 13745036271623)) (lf 1859747) (lf 8412670172895966150788) (lf 69826438291535)) (node (node (lf 44533509398537) (lf 13422362659) (lf 44533509398537) (lf 44533509398537)) (lf 10994736881380318609442) (lf 7449731143) (lf 2040033)) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (lf 101716973625493) (lf 136904298930389) (lf 3457321)) (node (lf 85835946946058649289785356) (lf 103916399665309) (lf 9371954918371161194702) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 14966595735) (lf 17114325175) (lf 1603340847750594596)) (node (node (lf 92919001325703) (lf 85772107743256) (lf 92919001325703) (lf 92919001325703)) (lf 125905692565637) (lf 8486466154191170060422) (lf 1728691)) (node (node (lf 14161191059) (lf 100066832859176) (lf 14161191059) (lf 14161191059)) (lf 12684992653) (lf 6107586579) (lf 3178761)) (node (node (lf 12282159251) (lf 139651399532616) (lf 12282159251) (lf 12282159251)) (lf 7010591510958326464662) (lf 14967087323) (lf 3359031))) (node (node (node (lf 9463472261) (lf 3178861) (lf 9463472261) (lf 9463472261)) (lf 2214830105) (lf 811075) (lf 1108012517094375590)) (node (node (lf 42333143965709) (lf 16644243480) (lf 42333143965709) (lf 42333143965709)) (lf 88859811120685952352403462) (lf 12175328519692063703106) (lf 16711884985)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 3288703017) (lf 990910679573217428) (lf 3277079)) (node (node (lf 101715094462601) (lf 125359358771296) (lf 101715094462601) (lf 101715094462601)) (lf 1116994424628740264) (lf 1008927827197329564) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (lf 123705863938201) (lf 97926681115943859833552900) (lf 16711753897)) (node (node (lf 9731956871) (lf 15771861020) (lf 9731956871) (lf 9731956871)) (lf 1333091880732508196) (lf 7315496973) (lf 25502253116)) (node (node (lf 99516339658901) (lf 125356540198966) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 9076798002144061472918) (lf 3244321)) (node (node (lf 10537361555) (lf 2031851) (lf 10537361555) (lf 10537361555)) (lf 499771) (lf 123710025162959) (lf 3195211))) (node (node (node (lf 40134925950983) (lf 85771570872336) (lf 40134925950983) (lf 40134925950983)) (lf 55528357437477) (lf 56630687899719) (lf 1007715)) (node (node (lf 82209907429036952849055752) (lf 14362001443) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1925293) (lf 14966972559) (lf 3195139)) (node (node (lf 47830433718279) (lf 15435874371) (lf 47830433718279) (lf 47830433718279)) (lf 828761849185206420) (lf 136903762026649) (lf 3195179)) (node (lf 88521223397525) (lf 103916332482716) (lf 193520556818464) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3375461) (lf 1597587) (lf 1597587)) (lf 12819062927) (lf 4228358177) (lf 15369543845)) (node (node (lf 110510650499205) (lf 98966247473176) (lf 110510650499205) (lf 110510650499205)) (lf 8412526037914533249156) (lf 40136939708425) (lf 16712130775)) (node (node (lf 7748434236364146507923) (lf 116559507521576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228259887) (lf 14698602707) (lf 3326221)) (node (node (lf 14429642887) (lf 126458065109076) (lf 14429642887) (lf 14429642887)) (lf 9076653869361651826838) (lf 16846151899) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (lf 2214797329) (lf 1859779) (lf 1892553)) (node (node (lf 95117487743109) (lf 92369446043676) (lf 95117487743109) (lf 95117487743109)) (lf 127005875314855) (lf 1695939) (lf 1007675)) (node (node (lf 46732801122309) (lf 125356405981236) (lf 46732801122309) (lf 46732801122309)) (lf 1466419) (lf 1761367) (lf 3408153)) (node (node (lf 119309428072601) (lf 16644833376) (lf 119309428072601) (lf 119309428072601)) (lf 4228341811) (lf 1826911) (lf 3342661))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (lf 1335331) (lf 117111478853765) (lf 876643)) (node (node (lf 113811198713999) (lf 11275624488) (lf 113811198713999) (lf 113811198713999)) (lf 11342766245) (lf 14832738445) (lf 1720444884832075838)) (node (node (lf 117110136316053) (lf 16644489270) (lf 117110136316053) (lf 117110136316053)) (lf 33538661720085) (lf 136903762043093) (lf 3326245)) (node (lf 120407060603027) (lf 4094074909) (lf 17114603743) (lf 3391821))) (node (node (node (lf 40133852209157) (lf 100065222246416) (lf 40133852209157) (lf 40133852209157)) (lf 55528894341157) (lf 56630687883271) (lf 811059)) (node (node (lf 87970662170764) (lf 15301640227) (lf 87970662170764) (lf 87970662170764)) (lf 1925307) (lf 53331750395977) (lf 3293443)) (node (node (lf 10256632912558071889926) (lf 2031683) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 34638307680295) (lf 136903761928345) (lf 3326251)) (node (lf 103914386186381) (lf 8523341883) (lf 15101305049) (lf 3539287))))) (node (node (node (node (node (lf 155653) (lf 3293535) (lf 155653) (lf 155653)) (lf 121508719730829) (lf 69823216672815) (lf 106993846205060452603936802)) (node (node (lf 40134926082057) (lf 117657408552976) (lf 40134926082057) (lf 40134926082057)) (lf 99517413531813) (lf 118210990497927) (lf 2023635)) (node (node (lf 1812111379) (lf 1335403) (lf 1812111379) (lf 1812111379)) (lf 3288702989) (lf 12396644407632502292496) (lf 3449251)) (node (node (lf 118207768879251) (lf 117661166649416) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711958) (lf 9150593986187843141784) (lf 3227955))) (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (lf 999887088542466190) (lf 1441185969645944864) (lf 61029808136231)) (node (node (lf 110512261177481) (lf 116558433779736) (lf 110512261177481) (lf 110512261177481)) (lf 30239321546759) (lf 1477224663142154248) (lf 16577781975)) (node (node (lf 29139004465171) (lf 11275165736) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 186922681647124) (lf 3522833)) (node (node (lf 18143619768341) (lf 123159664394326) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 123709890977949) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10805813401) (lf 55531042054213) (lf 1876169)) (node (node (lf 95118293049477) (lf 109961632350236) (lf 95118293049477) (lf 95118293049477)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 17114816699)) (node (node (lf 86321931657363) (lf 139650057355316) (lf 86321931657363) (lf 86321931657363)) (lf 3691405331) (lf 1540278906820018198) (lf 3195163)) (node (node (lf 7969822186296669536392) (lf 16644866148) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16845873339) (lf 69825498701903) (lf 3375433))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (lf 1351843) (lf 7822338331541218279556) (lf 7315693613)) (node (node (lf 26939175837705) (lf 1597475) (lf 26939175837705) (lf 26939175837705)) (lf 483373) (lf 7449747535) (lf 2089209)) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387141674136010772) (lf 119311441666201) (lf 3375401)) (node (lf 1286173) (lf 33538661785629) (lf 14967038159) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 8117414157133615939724) (lf 17114325179) (lf 55531981545509)) (node (node (lf 84122371432583) (lf 15771762704) (lf 84122371432583) (lf 84122371432583)) (lf 125906229469349) (lf 8486466157489772093634) (lf 2056371)) (node (node (lf 10134659219) (lf 17046683683) (lf 10134659219) (lf 10134659219)) (lf 7315234829) (lf 5704933395) (lf 3547567)) (node (node (lf 100615582834823) (lf 13422649416) (lf 100615582834823) (lf 100615582834823)) (lf 101717107859607) (lf 8255168603) (lf 3473717))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (lf 999903581216882830) (lf 565315) (lf 1612345298024710182)) (node (node (lf 7379454317793767399558) (lf 126454038577176) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 56628540137479) (lf 647245) (lf 2040025)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 104465350049934) (lf 119311307530389) (lf 3293461)) (node (node (lf 1261025489527685128) (lf 15772336214) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614280873) (lf 123709890863261) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (lf 15100813465) (lf 55531042021381) (lf 2040009)) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (lf 22542605918217) (lf 5436448781) (lf 208915397443644)) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 8191327264458147414166) (lf 3440925)) (node (node (lf 1270046982634954770) (lf 16644882534) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1548349) (lf 12913288357382577635406) (lf 3490121))) (node (node (node (lf 22541129293831) (lf 3506559) (lf 22541129293831) (lf 22541129293831)) (lf 1351717) (lf 1630279) (lf 69826438291503)) (node (node (lf 82208726765350394861289480) (lf 13423108168) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1433773) (lf 7449862223) (lf 17047683296)) (node (node (lf 30238247673875) (lf 15033983072) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 123709622493337) (lf 3506473)) (node (lf 10478020867438799962132) (lf 103915996946589) (lf 1843297) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 14966841505) (lf 17114325167) (lf 1603336999258325028)) (node (node (lf 110511187370119) (lf 10200834072) (lf 110511187370119) (lf 110511187370119)) (lf 125906229436549) (lf 8486466157489704943750) (lf 1126035161941164210)) (node (node (lf 12013723795) (lf 11274838056) (lf 12013723795) (lf 12013723795)) (lf 103365704188044) (lf 14430150867) (lf 3211529)) (node (node (lf 14429642899) (lf 117661971955796) (lf 14429642899) (lf 14429642899)) (lf 9076653869361651925158) (lf 14832853203) (lf 3408183))) (node (node (node (lf 10000343173) (lf 3309933) (lf 10000343173) (lf 10000343173)) (lf 53328528777241) (lf 1614019) (lf 1892581)) (node (node (lf 9887797121270329483268) (lf 139648178307096) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059377319) (lf 1695949) (lf 2056315)) (node (node (lf 29139004465157) (lf 116560312827956) (lf 29139004465157) (lf 29139004465157)) (lf 3288702993) (lf 972894631594852500) (lf 3293463)) (node (node (lf 119307280507017) (lf 126458870415456) (lf 119307280507017) (lf 119307280507017)) (lf 1116994424628641944) (lf 1008927827197264028) (lf 3178821))) (node (node (node (lf 79187223900077411688054791) (lf 3375485) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 123705863938193) (lf 117111747322053) (lf 1117019166727536808)) (node (node (lf 96216999387271) (lf 16644276252) (lf 96216999387271) (lf 96216999387271)) (lf 1333088032240467976) (lf 12249124497688531337228) (lf 2089087)) (node (node (lf 117108525703317) (lf 126456051843126) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 9076798001593970114710) (lf 3178789)) (node (node (lf 12550643867) (lf 17046683755) (lf 12550643867) (lf 12550643867)) (lf 4094124085) (lf 140202833862871) (lf 3244363))) (node (node (node (lf 13745036271621) (lf 10939924496) (lf 13745036271621) (lf 13745036271621)) (lf 29139809902597) (lf 47833655336967) (lf 1007699)) (node (node (lf 720655664502898824) (lf 14362632278) (lf 720655664502898824) (lf 720655664502898824)) (lf 1532079) (lf 122059683840142) (lf 3227907)) (node (node (lf 47832447000599) (lf 15436636262) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 136904298930377) (lf 3244331)) (node (lf 103914654638235) (lf 103915929829532) (lf 1585320401457250336) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 14966546575) (lf 4228259873) (lf 125909249589412)) (node (node (lf 92919001325701) (lf 100065759117336) (lf 92919001325701) (lf 92919001325701)) (lf 1368103) (lf 44535120453641) (lf 16712130743)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 7449485359) (lf 14430134419) (lf 3211535)) (node (node (lf 14429905047) (lf 14227955796) (lf 14429905047) (lf 14429905047)) (lf 9076653868811560468630) (lf 14967070875) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (lf 53328528744465) (lf 1613893) (lf 1892521)) (node (node (lf 112709673787525) (lf 98966515908636) (lf 112709673787525) (lf 112709673787525)) (lf 100617059360903) (lf 1794255) (lf 8523833435)) (node (node (lf 83417800140907063963435012) (lf 126455917625396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691421747) (lf 52232641470487) (lf 3424537)) (node (node (lf 119309428007049) (lf 139653010145376) (lf 119309428007049) (lf 119309428007049)) (lf 4228341787) (lf 53332690034775) (lf 3211591))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (lf 303139) (lf 125908377247941) (lf 1007723)) (node (node (lf 11745222791) (lf 12080021539) (lf 11745222791) (lf 11745222791)) (lf 11342766217) (lf 120960037978252) (lf 1720444884831944766)) (node (node (lf 99516339626117) (lf 139650191573046) (lf 99516339626117) (lf 99516339626117)) (lf 1387141674136125476) (lf 119311441764505) (lf 3211559)) (node (lf 12550627475) (lf 499765) (lf 140202699612375) (lf 3178833))) (node (node (node (lf 40134925950981) (lf 9664225296) (lf 40134925950981) (lf 40134925950981)) (lf 55528894275589) (lf 98531217785703672605851654) (lf 679987)) (node (node (lf 87970662170760) (lf 15302156388) (lf 87970662170760) (lf 87970662170760)) (lf 1053944579064430754) (lf 44535388905489) (lf 3318163)) (node (node (lf 10256777027746147745798) (lf 2031811) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 34638307680279) (lf 9150593986187843240136) (lf 3178801)) (node (lf 121506572230797) (lf 4228309039) (lf 15101272225) (lf 3359067))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 6936696433977169445004) (lf 11732696719070832541742) (lf 15504023779)) (node (node (lf 79791760533807327459983364) (lf 123154966773776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95119098552453) (lf 127008023109831) (lf 2023603)) (node (node (lf 5570207763) (lf 1925283) (lf 5570207763) (lf 5570207763)) (lf 7315267629) (lf 1728595) (lf 3457285)) (node (node (lf 10268893319) (lf 123158724870216) (lf 10268893319) (lf 10268893319)) (lf 1396146124410372118) (lf 9150593986187708924056) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3359079) (lf 4630585349) (lf 4630585349)) (lf 999903581619568790) (lf 175926021586976) (lf 1612349146651181126)) (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 1477224663142137864) (lf 16577781943)) (node (node (lf 46732801122323) (lf 15771959336) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 1531270608053633044) (lf 3178773)) (node (node (lf 13745439023113) (lf 125358687682646) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297257) (lf 121510733455517) (lf 3375425))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (lf 10805813393) (lf 46734143692805) (lf 1876137)) (node (node (lf 112710479093893) (lf 116558702215196) (lf 112710479093893) (lf 112710479093893)) (lf 8486322021408760414342) (lf 1679437) (lf 16846119099)) (node (node (lf 99516071190675) (lf 12214362166) (lf 99516071190675) (lf 99516071190675)) (lf 92484965266054652776169490) (lf 1540282755446259734) (lf 3293467)) (node (node (lf 7969822190145161576584) (lf 139653278580836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12819325083) (lf 69825364451415) (lf 3408201))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368227) (lf 8412634141899923931268) (lf 7315497005)) (node (node (lf 26940249612297) (lf 1335363) (lf 26940249612297) (lf 26940249612297)) (lf 876591) (lf 5436465167) (lf 17114800353)) (node (node (lf 7822122132367603810436) (lf 14362001475) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996995749) (lf 136903762043033) (lf 3408169)) (node (lf 33537051025429) (lf 4094074925) (lf 17114587351) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (lf 8117414157133615890572) (lf 12819292335) (lf 59930162274341)) (node (node (lf 92918464454791) (lf 16644177936) (lf 92918464454791) (lf 92918464454791)) (lf 99517413499013) (lf 7896134315035445444742) (lf 1859795)) (node (node (lf 10403094675) (lf 17046986878) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 6107619411) (lf 3358983)) (node (node (lf 118207768879239) (lf 15772221512) (lf 118207768879239) (lf 118207768879239)) (lf 105015642841255) (lf 6376087579) (lf 3506485))) (node (node (node (lf 4630814725) (lf 3506535) (lf 4630814725) (lf 4630814725)) (lf 1318945) (lf 581699) (lf 1612349146650951718)) (node (node (lf 7379454317793767399556) (lf 10201423896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 88858040197222780681601030) (lf 745549) (lf 2039993)) (node (node (lf 29138736029701) (lf 12080144436) (lf 29138736029701) (lf 29138736029701)) (lf 3288719401) (lf 121510330671253) (lf 3211543)) (node (node (lf 1261025489527668744) (lf 16644751446) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614280857) (lf 121510330736797) (lf 3506497))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (lf 15100813457) (lf 97926090784102505085681668) (lf 2039977)) (node (node (lf 1171471) (lf 126454307012636) (lf 1171471) (lf 1171471)) (lf 26940786647049) (lf 7315497029) (lf 25502367804)) (node (node (lf 117110136283283) (lf 117659958689846) (lf 117110136283283) (lf 117110136283283)) (lf 12550856883) (lf 9076798002144061571222) (lf 3490077)) (node (node (lf 1270064574820999186) (lf 139653412798566) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 4094124085) (lf 123710025195735) (lf 3539273))) (node (node (node (lf 22541666164743) (lf 3539327) (lf 22541666164743) (lf 22541666164743)) (lf 29140078370853) (lf 47834058006599) (lf 13503516619794991923246)) (node (node (lf 82209907429036952849072140) (lf 14227767331) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1417379) (lf 14966972615) (lf 3162371)) (node (node (lf 47830433718291) (lf 15301640259) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571364) (lf 136903762026697) (lf 3522857)) (node (lf 10478020867438799962124) (lf 103916332548268) (lf 53332689952801) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3228003) (lf 1597575) (lf 1597575)) (lf 10403111055) (lf 1144019321196298414) (lf 13134568224772871192612)) (node (node (lf 84122371432581) (lf 10939990040) (lf 84122371432581) (lf 84122371432581)) (lf 6641602578041397330052) (lf 1646665) (lf 17114800375)) (node (node (lf 14161207443) (lf 13087604776) (lf 14161207443) (lf 14161207443)) (lf 1433647) (lf 14698586323) (lf 3326217)) (node (node (lf 118209782145171) (lf 123159530176596) (lf 118209782145171) (lf 118209782145171)) (lf 9076653869361651925142) (lf 16846135515) (lf 3424567))) (node (node (node (lf 11074084997) (lf 3342701) (lf 11074084997) (lf 11074084997)) (lf 2214830097) (lf 1630403) (lf 16711999717)) (node (node (lf 9887797121271134814221) (lf 10469269532) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 127005338443943) (lf 1679555) (lf 1040507)) (node (node (lf 46731190509573) (lf 117659824472116) (lf 46731190509573) (lf 46731190509573)) (lf 3288670225) (lf 990909030104334484) (lf 3326231)) (node (node (lf 101715094446217) (lf 15033262176) (lf 101715094446217) (lf 101715094446217)) (lf 1116994424494424216) (lf 995415378645057692) (lf 3227973))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (lf 123705863905425) (lf 112713432342661) (lf 893035)) (node (node (lf 11745239183) (lf 139648446742556) (lf 11745239183) (lf 11745239183)) (lf 1333091880732508168) (lf 14832738501) (lf 69826438225983)) (node (node (lf 99516071190661) (lf 12214689846) (lf 99516071190661) (lf 99516071190661)) (lf 33538661834773) (lf 123709622509781) (lf 3227941)) (node (node (lf 14698127515) (lf 17047576702) (lf 14698127515) (lf 14698127515)) (lf 4094124061) (lf 15101321431) (lf 3293515))) (node (node (node (lf 22541129293829) (lf 92368640737296) (lf 22541129293829) (lf 22541129293829)) (lf 55528894308389) (lf 56629748359175) (lf 1007667)) (node (node (lf 720655664502898824) (lf 15033172003) (lf 720655664502898824) (lf 720655664502898824)) (lf 1925295) (lf 53331750412361) (lf 3252619)) (node (node (lf 47832446984211) (lf 1597547) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 123709622395033) (lf 3260715)) (node (lf 86322065875085) (lf 1564735) (lf 1585320401457250336) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 14966841499) (lf 4094042145) (lf 1892455)) (node (node (lf 110511187370117) (lf 10201096216) (lf 110511187370117) (lf 110511187370117)) (lf 30239724216359) (lf 1477224663142154308) (lf 17114783975)) (node (node (lf 15944596496403) (lf 123156577386536) (lf 15944596496403) (lf 15944596496403)) (lf 4228243495) (lf 14698569875) (lf 3293455)) (node (node (lf 118209782145159) (lf 15772319828) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974313) (lf 14698569883) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 6509830169) (lf 46734412161093) (lf 16711999689)) (node (node (lf 95118293082253) (lf 100066027552796) (lf 95118293082253) (lf 95118293082253)) (lf 127005875364007) (lf 1925327) (lf 8523833403)) (node (node (lf 83418980732527781374738436) (lf 12080472116) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 52232641372183) (lf 3473689)) (node (node (lf 6789122479188201341064) (lf 126459138850916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3227975))) (node (node (node (lf 13355835527) (lf 3506557) (lf 13355835527) (lf 13355835527)) (lf 319523) (lf 117111747289221) (lf 1925347)) (node (node (lf 13892706439) (lf 12080930868) (lf 13892706439) (lf 13892706439)) (lf 11342749833) (lf 1695823) (lf 1720444884026638398)) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (lf 1387141674136125460) (lf 123709622509769) (lf 3227943)) (node (lf 14698111123) (lf 4094009373) (lf 14967070935) (lf 3211601))) (node (node (node (lf 22541666230281) (lf 13087408144) (lf 22541666230281) (lf 22541666230281)) (lf 88253503491431971867082756) (lf 98531217821735768159698950) (lf 1666398938913718322)) (node (node (lf 87970662154376) (lf 15435874339) (lf 87970662154376) (lf 87970662154376)) (lf 1417261) (lf 53331750395921) (lf 3326211)) (node (node (lf 10256777044238822162438) (lf 17046683715) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 30239992635415) (lf 8265118743802991411352) (lf 3211569)) (node (lf 121508719730843) (lf 8523341879) (lf 1013431976714764448) (lf 3391835))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8117288054694580748428) (lf 12819325111) (lf 8634112179769926238370)) (node (node (lf 79791760605864921497911300) (lf 126453501706256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125905692598437) (lf 118211393151111) (lf 2056419)) (node (node (lf 1812127763) (lf 2031651) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 5839167571) (lf 3514795)) (node (node (lf 12282175639) (lf 125357748158536) (lf 12282175639) (lf 12282175639)) (lf 1396149973036613654) (lf 1794139) (lf 3391797))) (node (node (node (lf 2483134469) (lf 3408231) (lf 2483134469) (lf 2483134469)) (lf 999903581619568782) (lf 175925887369248) (lf 1612349146651181094)) (node (node (lf 7379454313395251101828) (lf 123155503644696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 56627600613383) (lf 110514274869385) (lf 16577650871)) (node (node (lf 15944596496389) (lf 16644374568) (lf 15944596496389) (lf 15944596496389)) (lf 11745419407) (lf 1531270608053633044) (lf 3227925)) (node (node (lf 1261025489527685140) (lf 126458199326806) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136901614297241) (lf 123709890928845) (lf 3408193))) (node (node (node (lf 1543577607) (lf 3506547) (lf 1543577607) (lf 1543577607)) (lf 15100813469) (lf 55530236715013) (lf 16711983305)) (node (node (lf 112711552835717) (lf 117658213859356) (lf 112711552835717) (lf 112711552835717)) (lf 1384489) (lf 5436448837) (lf 1144052309766652090)) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (lf 12282405043) (lf 122609976533143) (lf 3326235)) (node (node (lf 7969822190145161560200) (lf 15435915366) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16845889723) (lf 69825364418639) (lf 3424585))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 1466531) (lf 8412670170696942895236) (lf 13429720636300764741676)) (node (node (lf 44532435656713) (lf 1597603) (lf 44532435656713) (lf 44532435656713)) (lf 876603) (lf 6375989319) (lf 2089185)) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103916265447589) (lf 123709622493385) (lf 3424553)) (node (lf 33537319477269) (lf 4094074909) (lf 17114587343) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 10805764239) (lf 140200551833775) (lf 1603340847750594628)) (node (node (lf 110510650499207) (lf 139647641436176) (lf 110510650499207) (lf 110510650499207)) (lf 125906229502117) (lf 8486430125394151096454) (lf 1859763)) (node (node (lf 12013707411) (lf 98967321215016) (lf 12013707411) (lf 12013707411)) (lf 11611185293) (lf 5839151123) (lf 3383707)) (node (node (lf 118209782161559) (lf 16644636744) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 12765696389844703002650) (lf 3522869))) (node (node (node (lf 78582687194285503361908741) (lf 3539303) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 18143888220177) (lf 680003) (lf 15503777959)) (node (node (lf 1155085) (lf 15771828248) (lf 1155085) (lf 1155085)) (lf 88859811084653856798556166) (lf 876623) (lf 16711884985)) (node (node (lf 46730922074117) (lf 13087703092) (lf 46730922074117) (lf 46730922074117)) (lf 3288719377) (lf 990910679573217476) (lf 3227927)) (node (node (lf 88520954929289) (lf 139652339056726) (lf 88520954929289) (lf 88520954929289)) (lf 136901614182553) (lf 1008927827197329612) (lf 3522881))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (lf 88521223381137) (lf 97926681079912863791333380) (lf 1646761)) (node (node (lf 1216014783430647814) (lf 10469859356) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 10920688686960707141640) (lf 5167947789) (lf 208915397443644)) (node (node (lf 86321931657349) (lf 123157516910646) (lf 86321931657349) (lf 86321931657349)) (lf 12282388627) (lf 9076770979996205891734) (lf 3522845)) (node (node (lf 1270064576834265106) (lf 2031723) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 4094124061) (lf 15101321435) (lf 3162443))) (node (node (node (lf 40133852209159) (lf 83572547584016) (lf 40133852209159) (lf 40133852209159)) (lf 24741763391493) (lf 56630151028807) (lf 13503584176538449985582)) (node (node (lf 82209907429036952849072136) (lf 14228414548) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1532077) (lf 13893165199) (lf 3187075)) (node (node (lf 30238247673863) (lf 15302418532) (lf 30238247673863) (lf 30238247673863)) (lf 846777897163571348) (lf 119311307448473) (lf 3162411)) (node (lf 10478020867438799912972) (lf 103916332548252) (lf 193520556818512) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (lf 14966546583) (lf 4228358193) (lf 1603340847750348836)) (node (node (lf 92918464454789) (lf 92369177608216) (lf 92918464454789) (lf 92918464454789)) (lf 8412490009117514285188) (lf 44535120453701) (lf 16712130791)) (node (node (lf 14161240211) (lf 109962437656616) (lf 14161240211) (lf 14161240211)) (lf 3288719399) (lf 14295916691) (lf 3293453)) (node (node (lf 12282159239) (lf 125358553464916) (lf 12282159239) (lf 12282159239)) (lf 9076626847213796245654) (lf 14832853147) (lf 3473719))) (node (node (node (lf 13221568645) (lf 3211631) (lf 13221568645) (lf 13221568645)) (lf 6509830173) (lf 1728707) (lf 2040039)) (node (node (lf 86321394720901) (lf 10940022812) (lf 86321394720901) (lf 86321394720901)) (lf 100616656707719) (lf 1794253) (lf 1007707)) (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (lf 11215841098488869093392) (lf 990910679573102740) (lf 3375385)) (node (node (lf 119309428007061) (lf 15772418144) (lf 119309428007061) (lf 119309428007061)) (lf 4228358203) (lf 1008927826794610844) (lf 3293509))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (lf 1008894837687255184) (lf 125908377215173) (lf 909419)) (node (node (lf 13892722831) (lf 11274616867) (lf 13892722831) (lf 13892722831)) (lf 1333091880732491784) (lf 13758931085) (lf 1720444884832075870)) (node (node (lf 117108257235077) (lf 15772074038) (lf 117108257235077) (lf 117108257235077)) (lf 29140480991253) (lf 119311441764553) (lf 3309861)) (node (node (lf 102814874558611) (lf 17047683198) (lf 102814874558611) (lf 102814874558611)) (lf 4094074925) (lf 15101321423) (lf 3342667))) (node (node (node (lf 22541666164741) (lf 98965710602256) (lf 22541666164741) (lf 22541666164741)) (lf 55528088969221) (lf 56630687948871) (lf 811091)) (node (node (lf 79724123619464) (lf 15033720928) (lf 79724123619464) (lf 79724123619464)) (lf 1532067) (lf 53331750412305) (lf 3260675)) (node (node (lf 47832446984199) (lf 1925315) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 136904298930329) (lf 3309867)) (node (lf 121506572230805) (lf 4228341815) (lf 193520556703776) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (lf 14966513807) (lf 175926021685296) (lf 61029808365639)) (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 25841275035655) (lf 12101424440460528091144) (lf 17114783959)) (node (node (lf 29138736029715) (lf 125355600674856) (lf 29138736029715) (lf 29138736029715)) (lf 7449468967) (lf 1744981) (lf 3440913)) (node (node (lf 7896026202252887867526) (lf 16644735060) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 101717107974297) (lf 9224371956933029675162) (lf 3522875))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (lf 6509830161) (lf 55530505183301) (lf 16711999657)) (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298439) (lf 1794243) (lf 8255135803)) (node (node (lf 83418980840616371656237074) (lf 15772057652) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 3557187603) (lf 1540282755446358086) (lf 3490073)) (node (node (lf 7969714099905612644488) (lf 15301697636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819341499) (lf 53332690001999) (lf 3293511))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (lf 417827) (lf 125907840311429) (lf 2056427)) (node (node (lf 13892968591) (lf 12214255651) (lf 13892968591) (lf 13892968591)) (lf 828755251310133384) (lf 5436465223) (lf 17114816703)) (node (node (lf 117110136348821) (lf 13423370312) (lf 117110136348821) (lf 117110136348821)) (lf 1387137825643986964) (lf 123709622509721) (lf 3309863)) (node (lf 14698373275) (lf 499757) (lf 17114587355) (lf 3244369))) (node (node (node (lf 40133852274697) (lf 109960827043856) (lf 40133852274697) (lf 40133852274697)) (lf 88255274378863047984037892) (lf 118211393167559) (lf 2056439)) (node (node (lf 1204243) (lf 15436374118) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 53331750363153) (lf 3350935)) (node (node (lf 10268893331) (lf 17047249022) (lf 10268893331) (lf 10268893331)) (lf 34638307581975) (lf 9150593986187843240088) (lf 3244337)) (node (lf 88521223348365) (lf 8523341871) (lf 1859683) (lf 3490139))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14fa4ecc4710a7d 0xe624edc4770b7e 0x20321c8c3910d0a 0x277639d8399909a) (w 0xfac1ba49df8be2 0xe524f0c15b051a 0xa241ba49e3868e 0x1ad436d49e582b6)) (q (w 0x27a6283854093cf 0x27ae186830f0409 0x27b636486730a41 0x206a4f7c6730db5) (w 0x1fbc2a249f190ae 0x27ce0d587370e1e 0x27d634f85e10a91 0x1f0c4fbc8630fdd))) (q (q (w 0x11c4250854513f3 0x27f6431879093f7 0x215c42a49ff8e6e 0x1b24501c80b1403) (w 0x281e3308a058be2 0x28260368077000d 0x1cda505c173034d 0x283e2a08a0d93ee)) (q (w 0x1e6436d86750705 0x1fdc381870710ce 0xcd44934a118fe6 0x284e0458091111a) (w 0x14c250ac67b0a81 0xd3c20a4a178d12 0x141c2914a1986a2 0x287634f854c9437)))) (q (q (q (w 0x218c4304a1f8312 0x812511c8531443 0x6a512c1d10292 0x1542513c17f030a) (w 0x11fc2a5c54b0d06 0x11642994a298ba2 0xd72516c1611457 0x19ec517c3d90252)) (q (w 0xd3c1a681e09463 0x28d612581c49467 0x24ca51bc6010c49 0x28e64a089310ada) (w 0x28ee2b885791301 0x28ec4c7856f133d 0x22842b688a29477 0x261251eca3b1162))) (q (q (w 0x263a51fc5790aee 0x28fe51f89b90aea 0x22c44508573114d 0x215c3a44573947e) (w 0x29060ac8530947f 0x290e3f788630fc5 0x1d2e3c4884d0e95 0x1d24522c8570f4d)) (q (w 0x291e42887d08e93 0x2184524c8631011 0x19f2526c5f51497 0x249a420c70f1082) (w 0x1e22527c3a9075a 0x20fc3fa4a51909a 0x27f43c24a539056 0x295e208839094ab))))) (q (q (q (q (w 0xe5252cc6770c25 0x1f9252dc6a10822 0x297e4058a5d90ae 0x203a524ca490fdd) (w 0x29863d6880f9022 0x1f9a531ca450f0d 0x1c1c4354a65909a 0x29a6229852e94cf)) (q (w 0x293c48783af1281 0x29ae1a38a5a949f 0x1a7c2f284830aa1 0x29b6241854a8aa3) (w 0x1e92537c3fd0db5 0x21443a14a7190c6 0x29ce43188528e87 0x1e92396c72d02f1))) (q (q (w 0x90c1104a7593fa 0x22ec0ac88c494ef 0x29ee342836e94f3 0x88a53ec4530a6d) (w 0x1e441c04a7f8486 0x1a5434c89ae9503 0x24640ac890e9507 0x25040ac899e950b)) (q (w 0x1bee37d8732950f 0x2682399c7070e99 0x1f523a6c94302b2 0xba42588777100a) (w 0x2a2e1a5836e9513 0x120c00d4a8d829a 0x2a461418374951f 0x1de2549c3f50729)))) (q (q (q (w 0x14c23bcc2e90dfe 0x1a841ca4a958a26 0x2a664f7853e952f 0x287a54dc6790c25) (w 0x90c0df4a1f8bca 0x1cbe425872e953b 0x29e40a881531265 0x2a7e1a3836e94f3)) (q (w 0x1e1a39ac6ff0e69 0x25ec00d4aa190ae 0x20443c6497b9212 0x2a8e292835f0fd6) (w 0x2a962b185791359 0x2a944c785651305 0x207c41f87e8954b 0x184c554c525154f))) (q (q (w 0x2ab652f85f69557 0xe42557c4830a9d 0x102417d4ab18566 0x29c653888608813) (w 0x19ec2934ab3884a 0x14a21b0c361156b 0x20443f54aad955a 0x2a3e21a8a8e956f)) (q (w 0x152a55cc251037d 0x218c4124abb8baa 0x1b6a55fc819157b 0x1a441cb4ac18d76) (w 0x2afc3154ac38d06 0x2b163508396957f 0x167a3bbc77705d1 0x1502563c51d03b2)))))) (q (q (q (q (q (w 0x259c5134ac993de 0xe5a513c18911e6 0x99c4708acb8d4e 0x60400d4acd84ca) (w 0x2b3e4bf895b0316 0xe12568ca750841 0x2162569c70f0f22 0x2b561ae8a5194a2)) (q (w 0x2b5e09483e70d9a 0x216256cc5e51321 0x29443664adb909a 0x26ba56fc36315bb) (w 0x10841fe8ae18dc6 0x2b9635a86cc95c7 0x1a4a573c6e3135e 0x16b453e4ae98b2a))) (q (q (w 0x2bb605081be95d7 0x2682577c9fd10a5 0x2bbc1c04af18dc6 0x2bbe35a83fd0d9a) (w 0x2bce45183ad1265 0x2bd644c83a11135 0x2bd41d383ad1255 0x2bde1fe838095eb)) (q (w 0x2be61fe8ad10701 0x1084522ca4510a9 0x2bf61ed8aee95f7 0x71a57fc11b0385) (w 0x21343d44b01829e 0x166c2f44b038ece 0x8a411084ed160b 0x1b34385885e960f)))) (q (q (q (w 0x2c2e56e835a9613 0x1c3c586c8090be1 0x2c4629f8b0f8fde 0x42c00d4b138b82) (w 0x14bc298854d007e 0x2c5628985950b32 0x19b42588a47106d 0x2c6642986cc962f)) (q (w 0x14fc58dc7ef0e1e 0x2a6258ec5c10d6a 0x1c0c38388670fee 0x17041c087950f32) (w 0x21343f94a9987fa 0x14fc590c867163f 0x19d433d8a6f1647 0x1f1a54cc5c11532))) (q (q (w 0x2c9640687c7909a 0x2ca62fa8b278946 0x1e56433884d0f29 0x1bca595c6db0702) (w 0x1c3b98b2d9096 0x2cc64268766965f 0x12c40038b2d0fa5 0x2cce34586e0965b)) (q (w 0x2cd638088550d99 0x17dc59bca030d99 0x2cee19d835a9673 0xdc259ec84b0fa5) (w 0x170429f4b3f868e 0x1f9442b87c49683 0x2d1652f85209687 0xe025a3c3fd0849))))) (q (q (q (q (w 0x9d43094b498676 0x88c1e284149697 0x27f43e14b4d8452 0x1bf637f86fc969f) (w 0x183a37fc34b0231 0x206c5a8c5210cee 0xbea40dc7010fca 0xdc41b78407061a)) (q (w 0x214a5a9c34713c6 0x20443fb4b5593ee 0x2a2a5acc79916af 0x9d41684a8b8292) (w 0x2d761a682fa96b7 0x17c4366841913cd 0x1c0c404885310ce 0x14fc3f787f30e1e))) (q (q (w 0x72a20cc6b50a0e 0xff45a44b5f8206 0x2d8e1fe8b2a96c3 0x14fa5b2ca030bed) (w 0x10825b3c70f0fde 0x14825b4c5f114c2 0x141c29f4b6b8cf6 0x2dbe57d86cc96db)) (q (w 0xd745b8ca630841 0x2cde59b85f096e7 0x1b2a5bac6c305f5 0x2dde1ed8427148a) (w 0x1f2a5bccb590709 0x2dee3b587cb9022 0x1d025bec2d50946 0x2dfe0d687418e16)))) (q (q (q (w 0x6aa5c0c5dd0a99 0x110c2904b8382d2 0x2e1e09588ba970b 0x148a5c4ca6510b1) (w 0x1fac5c5c6cd0ce6 0x1e34381870710b2 0x1bcc00347078f12 0x1c3c54047898dea)) (q (w 0x1c0c3f385228fd7 0x1b341ae88590cf6 0x290c5a04a818e0e 0x6b25c6c5070a46) (w 0x74c11249df93be 0x2e4603e81aa971f 0x1e443f38b6b0701 0x214c42c870f0e06))) (q (q (w 0x2e4e04184a08fcf 0x2e5649884431271 0x2e5e09883db1501 0x25225ccc7791079) (w 0x1b225cdc9510886 0x2d741ca4b9d899a 0xdb25aec265057a 0xe643b34b9f868e)) (q (w 0x1d9e385876c8733 0x1e3a3b6c70b0f35 0x11144c3470b8e16 0x2cbc174478f8896) (w 0x2cbe1d08b3e8f37 0xd725d0cb250bed 0x2e8e33a87078e0e 0x2e5e5cb83db0262))))))) (q (q (q (q (q (q (w 0x1b8c4a14ba5921e 0x1dce3b982e8974f 0x148a5d4c6790701 0x19cc3644bab9712) (w 0x2eb63f188530a46 0x12c25d7c6710c1d 0xfa417d47d38fa6 0x19cc36643e987d6)) (q (w 0x1c043f288550a42 0x17dc592849c8fcb 0x2ece0ea859e9763 0x1ce25dac6c10bbe) (w 0x1f125dbc78710ae 0x91407e4bb993e2 0x2ef64f887649777 0x2a25dfc03d06dd))) (q (q (w 0xc341b74bc1806a 0x2f16098835e9787 0x1cf43e4c83f0f91 0x2e1e0988b86978f) (w 0x6b25e4c0bd0625 0x2d0c2924bcb978e 0x2bdc33a8a6e979b 0x2024387879110c2)) (q (w 0x2e7a387c23d0bea 0x1ea421247918742 0x20c03f8874979f 0x2f4e4ee85f697a3) (w 0x1bcc5044bd5835a 0xe844f14bd78dea 0x2f6e33a86da97b3 0x27fc0d54bdd95ee)))) (q (q (q (w 0x2f8652e873897bf 0x1bb40034be38a4a 0x74411246ed8dde 0x1da641f87688ddf) (w 0x28342a14be58e7a 0x2fa611985f097cf 0x10625bccb790a85 0x104437044198b82)) (q (w 0x2f163858bc497d7 0x69a5bac65f16e9 0x1b825f6c52317c2 0x1b325f7c6c10bbe) (w 0x21545734bf187c2 0x2b8e57187a70e02 0x1c573c16f0355 0x1bce37a86f31412))) (q (q (w 0x1ea437ac84d0e75 0x28262838bec8e77 0xc8c33683f91731 0xd7a5ccc6d70db6) (w 0x6b25f9c1ad176e 0xcec1c24bf580f2 0x1c0c4338a6e97ef 0x1ad42e087038fe6)) (q (w 0x1c0c2a247f39682 0x24a2381c6b50b82 0x19ec2a14bf98dc6 0x2ff604181aa97f7) (w 0x2dba584cb090f5d 0x1b225ffc6b507fa 0x6b2600c70110aa 0x9d41694c03825a))))) (q (q (q (q (w 0x2b465688b48980b 0x3e2603c5b90a99 0x19d43664c09817a 0x2154606c35d1817) (w 0x256a380c7010f0e 0x29242fa47878dc6 0x2f1c0d548558a8a 0x303e0418c04978f)) (q (w 0x304648d85c11251 0x304e28b834f0d25 0x52c60ac1d10231 0x46c5bf8812982f) (w 0x1e346064b7f8be2 0x29842fb4c0d90ba 0x3d260dc4251833 0x218c3b14c1d812a))) (q (q (w 0x30860ea8208983f 0x1c1a611c11b0381 0x2a02383c3e7026e 0x2dc41ad4c25826e) (w 0x30961f38c2496e3 0x2002613c5130a99 0x172c400c4b1148e 0x307605b8c1c948f)) (q (w 0x382614c3c107d9 0x2940e34c2b864e 0x88a1d7c579075e 0x5a42a14c2d83a2) (w 0x30c619a8426985f 0xe261c48b590a85 0xfca5acc30d07e1 0xd721f7c3ef05de)))) (q (q (q (w 0x29d41c343f394aa 0x2dec2504c33884a 0x2dee041844305aa 0x26ea61ac43b0a6d) (w 0x2e242904c378dd2 0x14ca61cc4430da2 0x8c42134c3b8a26 0x218c40c4c3d87c2)) (q (w 0xe9c0c38394987f 0x286c5c486cc9883 0xb52621c3e7026e 0x19dc3124c458106) (w 0x4ac50d4c478a86 0x312e06a80fa9893 0x219a430cc3f10c1 0x299c4f34c3f909a))) (q (q (w 0x1292626c73f14cf 0x2b6c40e4b439686 0x1e42627c6cb15b7 0x153a5dfc347177e) (w 0x314635381950a36 0x1fba629c19512f5 0x290c29147ef983e 0x1f443f4c5593d2)) (q (w 0x29cc4124c578106 0x2eae5d586cc94e7 0xdb262cca530a85 0x316e1778349052e) (w 0xe5a539ca730c49 0x83262ec06100c6 0x19ac5444c5f861e 0x19dc3154c618cd2)))))) (q (q (q (q (q (w 0x27e64fc84a098c7 0x2b0c1ca83250585 0x15c0e24c658d22 0x71c01a837098cf) (w 0x20b43154c6982aa 0x31ae3fb86791022 0xd8609b83e706c1 0xe262a18c6b0711)) (q (w 0x184240ec84d1039 0x198c13886cf15b6 0x31ae325898c8d9f 0x183a636c8111041) (w 0x30fc4144aa7954e 0x20ae41f882a987f 0x2602412cc1f1049 0x2745804c1f8c96))) (q (q (w 0x31be23586309603 0xd82638cc4f0c2d 0xe5a1b0c7e90f16 0x207a639c54f0c5e) (w 0xcc0e0481f907e 0xefc5ac4c75838a 0xf225acc37106de 0x10ec2544c7783a6)) (q (w 0x31ee2aa8c2698f3 0x31f6019803506e9 0x144c63fc1590a65 0x1bf637e80069903) (w 0x1292641c5cd0a95 0xafc1cb4c858102 0x32262388388990f 0x3ea645c0d50451)))) (q (q (q (w 0x103c2044c8d81a2 0x323e17983f08813 0xe5a648c29306e1 0x324e1a389e3064a) (w 0x278a64ac6010c4d 0x2f0c1b84c978d4a 0xa6c1fa83909787 0x326e37389d69933)) (q (w 0x8a23d7c7b10f5d 0x32762068391064e 0x83264fc40913c5 0x18043154ca18072) (w 0x324c5a94ca388e2 0x329619a888c96a7 0x13ca64fc6a1193d 0x299c3fb4ca781ae))) (q (q (w 0x299e636873e8fef 0x31b602b805b01e5 0x592088c1110d25 0xe4a654c0110012) (w 0x21344144cab80be 0x31562838c549053 0x702656c0370a65 0x1ad436c4caf830e)) (q (w 0x32ce1f088bc9963 0x230a65ac3e11199 0x2cf43da4cb787c2 0x296a59ec44f0962) (w 0xa5a65cc347030e 0x30aa65dc039061e 0x98c65d4c2b80b6 0xb1613282c49977))))) (q (q (q (q (w 0x1b1a160c2650581 0x10d424946c78cbe 0x122e21a848a8927 0x181a247c435091d) (w 0x10d424646078872 0x11a62198468891b 0x1192231c43308c5 0x10cc23344658866)) (q (w 0x28a62ae8a2888cf 0x1242161c2650585 0x98c14b4491886a 0xa561318294852f) (w 0x2f6214cc2630531 0xe7c65c4bd98d36 0x32062ad8c809973 0xab2333c6550ccd))) (q (q (w 0x97415842ad84ba 0xabe12e82ae8563 0x11421a2c25f0689 0x10ac22744518856) (w 0x11f6216847c889f 0x9f223dc42d08f5 0x195c337427d84b6 0x1136215844c8cdf)) (q (w 0x180a336c6570cd9 0x96c13f46038cb2 0xa0612d828084ff 0x2b3a2a8c1990aa1) (w 0xe845df4acf921a 0x310634d8c40977f 0x2d7260ec24f1839 0xbdc62d4b5d8d4a)))) (q (q (q (w 0x31963418c6498b7 0x318258ac4bf1629 0x1be40034c618cae 0x1bc637880068df3) (w 0xba003c6f7000d 0x1c2401746f78e0a 0x14e3868052805f 0xba2382c76f05d1)) (q (w 0x1dd417447098ee2 0xd163c1834485d3 0xef2386c79d0779 0x1f3c25843bd8f3e) (w 0x1dc63e884b08edf 0x12c23bac7d50961 0x1f6426944b18fae 0x1e0e3fd858e89a7))) (q (q (w 0x163a3cec7fd0b1d 0x2054301458f8ffe 0x180e40b86028f3f 0x19f23e7c8430cf9) (w 0x212433e47d1908a 0x19f6423867c8fab 0x1e0a029c86300a5 0x215c386478390c6)) (q (w 0x134e42b84d28e1b 0x1f3a3cec8570f39 0x20fc39047cf90ae 0x1bde41f86f68e43) (w 0x1cfa3e8c84d0fa1 0x20442c7473f9022 0x1d3e3d8874e8b1f 0xba391c7b10e45)))))))) (q (q (q (q (q (q (q (w 0x1ec41de402f8f62 0x1c164278704877b 0x1bc23b7c84f0edd 0x214438446f190a2) (w 0x1dc642887708e13 0x1d52393c84b0e4d 0x212c3ae47559096 0x1ec642587b48ebb)) (q (w 0xd123dac84b0f79 0x212c3cf43459096 0x1e41d80068f3f 0x1c5a174c83b05d1) (w 0x201438e4717900a 0x1cae402872a8e3b 0x1eda3a2c8050e89 0x20143df47b7900a))) (q (q (w 0x1efe40288028f7b 0x1dd237cc8050df1 0x1e8c3ac4775900a 0x1d1e3d187468eb3) (w 0x1c523b0c7a30ec1 0x1e8c38c47158f46 0x1e8e4bb801a8e33 0x6a25cc4b90035)) (q (w 0x10cc00d4437886e 0x1f5e471801a8867 0x6a3ecc9750035 0x10d400d44298852) (w 0x10e621c801a886b 0x6a25ac4b50035 0x245400d44bf897e 0x1ff64b7801a8ff7)))) (q (q (q (w 0x6a3ffc95f0035 0x25fc00d480392c6 0x20464b3801a900b 0x6a40ac9470035) (w 0x227c00d481792e6 0x20fe4b5801a9077 0x6a421c92f0035 0x230400d484590fa)) (q (w 0x6600c84c28037 0x130a423c8e70985 0x54261400f801e 0x130e4828846802b) (w 0x181a3d1c9050f45 0x9643eb460784d2 0x1f6648187d88faf 0x10e2214c8e50851))) (q (q (w 0x984301443984d2 0x1e7e130879e8c07 0x1ff23fdc8d90ff5 0x23ac3ff47fd91f6) (w 0x200e47788028fff 0x2042402c90d1009 0x238440a481191e6 0x205e47f8816902b)) (q (w 0x20fa41dc8951075 0x2374421483f91ee 0x211643988449087 0xe4200dc8b70035) (w 0x19fc58a484796ba 0x9d454d835a9093 0xcfc19e879a9097 0xd8c1ae8273109b))))) (q (q (q (q (w 0x2f0c01a8296909f 0x27c4425485186e2 0x644bd484b9542 0x215e4e8800f002a) (w 0x218e0c581810865 0x21ce0c5818112f5 0x21f6436876d0705 0xdba44fcb590725)) (q (w 0x1a2c3618bc307e2 0x23062048a96916f 0x238e0a381570ff5 0x195418284cd1511) (w 0x24ea473c6110c26 0x134a482c93108e2 0x198421f80b109f6 0x271422189908163))) (q (q (w 0xd1c144837089a7 0xf6c1f088ba922b 0x251e28b8432925f 0x1fea4afc5371482) (w 0x27a24b1c18b0302 0x31b41cb49679422 0xdb24b5c6a7033a 0x316c1a4896f807a)) (q (w 0x25d63d9844c92e7 0x2cb24bbccbb0419 0x14a24bfc50b0a12 0x2a6e0d68a9797c2) (w 0x2e842524b158256 0xc741db8a88965b 0x109c212850904e2 0x1ea429182d705aa)))) (q (q (q (w 0x1cf437a8a5d0ed2 0x184a5aec1ad0e72 0x46c33b837504d6 0x27c45d0c5290a42) (w 0x1b44bf4be194ba 0x32f62dc855298b7 0x2a8452e8ab506b9 0x2a065d18a80956b)) (q (w 0xa8615082a70f35 0xdba5d1c19b13c5 0x1e224b9c34912e6 0x16f45604cbf82d6) (w 0x330608381cc9583 0x3252661c1270359 0xd2463b4cc5854a 0x6ac1bf82d4998f))) (q (q (w 0x97412d82d09993 0x146c0c981189997 0x33360a481d10696 0x33263b387411991) (w 0x333e0be80070e61 0x4bc0908cd1809a 0x1d040d681ab05aa 0x316a669c7671996)) (q (w 0x4ac0d6852300ee 0x4840b786fc98b7 0x33560d681ab025e 0x335e0b58121034d) (w 0x336603b806d0df9 0x17c266dccd719aa 0x16f45608cdd9496 0xd040b5838299bf)))))) (q (q (q (q (q (w 0xa8c14e87790dfa 0xb5c16a827704e2 0x338e1a1838299c3 0x33646704ce582d6) (w 0x16f42f84cd999ca 0xdf430587ce99c3 0xdf60d582d705aa 0x297451089ef0a45)) (q (w 0x339e2f8880b1012 0xdca674c5db10ad 0xb5c675c11b04d6 0x33b659886f5035a) (w 0x32a394c0070e51 0x49c6684cef89ae 0x6b40d582d5023a 0x69a668c7670e82))) (q (q (w 0x1dca678c16b023a 0xfdc1fd8cc917ae 0x1ebc21383dd084a 0x1d0467887671996) (w 0x33ce152862a97af 0x33d66648083131d 0x27d267bc15f0a61 0x58429849f588fe)) (q (w 0x178c2ee885699f3 0x33f608e86f899f7 0xe0267fc0b701f9 0x110c2524d018cea) (w 0xa8c1c24d038106 0x3c00a88049a0b 0x26407e4d0793aa 0x23c6464d09816e)))) (q (q (q (w 0x32fe0b78cbe9a17 0xc4a536c19914d9 0xec2324d0d851a 0x57c106853509ae) (w 0x344632d86c89a1f 0x344e0af85570a61 0x345636686b7148d 0x152a557c199155d)) (q (w 0x1ae43664d178bc6 0x1b821eac3d51a33 0x342c4bd4d1b8d3e 0x16b442b4d1d9a12) (w 0x14c44fa85a51a3f 0x34860af85130aae 0x348e0c9819912f5 0x1b62629c19d18a5))) (q (q (w 0x1482692c3190636 0x6b2693c42f0856 0xd1c1d94d298236 0xb4a695c37506e6) (w 0x1d0403681ab009a 0x66c2a74d2d8ece 0xc5c6808d249a5f 0xac30b4d318632)) (q (w 0x1dbe3b787da8c2f 0x155c2a647db8a02 0xac0d64d338a26 0x10b42158b929a6b) (w 0x34e632c86109a6f 0xd161dc83450ee5 0xb4a1dcc6790c55 0x19546884d3b84ee))))) (q (q (q (q (w 0x34f630087ce9a23 0x34fe12e825b05a5 0x198c6a0c3010da1 0x1984224881a9a87) (w 0x35161e88d189037 0x19842638baf0d91 0x1ca639481409a8f 0x32526a4c04f0c55)) (q (w 0x6b26a5c31b062e 0x25fa6a6c077025e 0x349c29185290892 0x14e02987369a9f) (w 0x354627384eb0c49 0x352269ac0771a69 0x19e41c14d49809a 0x35561fa83809aa7))) (q (q (w 0x185a6abc6010c1d 0x66c1cd461784ee 0x1b5a6adc6a71ab3 0x1b6a6aec65b0cae) (w 0x35226afc3f90d7a 0x144c29a4d618c02 0x359604184a29ac7 0x170c2fa84e30dad)) (q (w 0x34e632a8d389acf 0x344a6b4c3f90841 0x2ebc3654d138a26 0x35ae2f2895a975f) (w 0x10ca6b6c1010e51 0x20c0d64d6f8082 0x34b467581ac9ae3 0x2b9a675c74100da)))) (q (q (q (w 0xa41694ae780da 0x48408485229a5b 0x35ce33386c88213 0xb5a6a0c3051a81) (w 0x35b26bac27700ee 0xb540d581ad009a 0x1cfc0d34d779996 0x1cf43b482d49af3)) (q (w 0x35f65f282d69af7 0x19c46b34d7f835a 0x25de4bb8d2a9b03 0x35ba6c1c3f50db5) (w 0x16e42a54d6f84c6 0x4843c487de9b0b 0x1b403e8d4f0a02 0x18343644d879a4e))) (q (q (w 0x25fc3e985210b16 0xb54084804d0f12 0x34446c381ab05ae 0x36262708d271a9a) (w 0xc743b9872f02f9 0x1ebc2128d451992 0xb540268d111996 0x6ac0d681010ece)) (q (w 0x1c643f0472f8e82 0x1c6626580b30a02 0x1f8632a86590c1d 0x16ca665c6bd0db1) (w 0x3e26c5c53309aa 0x542f1822303f6 0x3e20fdc19901a2 0x6421a4d8d81ae))))))) (q (q (q (q (q (q (w 0x131c26489ec9b1f 0x1dd4419866693db 0x364e41e866c9b23 0x35a26cac3df0f35) (w 0xcc43bb4d6987a2 0xffc5444d97865a 0x20426ccc42507be 0x26ac00c800f002a)) (q (w 0x17d459284a49b37 0x36763d78d68964b 0x367e3d28a210db5 0x333468ec2451a39) (w 0x368e19a888d1b43 0x6b469a81010281 0x20c6818b2d0356 0xd4c0f18da3131e))) (q (q (w 0x20343e388130e82 0x28046a28d970e56 0x241c4e785f71016 0x369e20284209b4b) (w 0x1e846d288d307c2 0x1ebc5008d4505d2 0x241c2fb88131016 0x36a6198832d139e)) (q (w 0x32ec07e8c6d1781 0x36ac5e482fa9b57 0xe6c11481d301aa 0x66c2088245044a) (w 0x242416381a11b46 0xd1c4d686a713a2 0xcd444685b913ae 0x34cc62d899e9b57)))) (q (q (q (w 0x21640cd874114ca 0x291c35b86cd10be 0x1a9c4bc89cf120e 0x316e1f085b9135a) (w 0xeec2e587bf1b2d 0x1ebc3a7842103da 0x198426586d110be 0x36b61f084e1095a)) (q (w 0x4040938ceb199d 0x217c3a081ab035a 0x1adc4c786cd0106 0xf846d68a4718b6) (w 0x36a42708dab11a6 0x26b44bc89cf120e 0x33ae4ac83471386 0x1f46d5cd1d1119))) (q (q (w 0x28044d6872f199a 0xf8446983df1016 0x36be40987af084e 0x263c0418d031aed) (w 0x109c6ba83e11b5e 0x1ebc3a087670f8e 0xd4c2fb8813101a 0x35143844db192f2)) (q (w 0x140453287dd10b2 0x361e03b807d1b0e 0x1094202c7a10809 0x1da46a287ab05d2) (w 0x361c66982d510be 0x1cfc66781aa9b67 0x2d743b5812f0242 0x2234022807d05aa))))) (q (q (q (q (w 0x241c1638d1d0586 0x36d614d8979139e 0xc546d983df0d9d 0x18e44e586011b6a) (w 0x66c208839b0536 0x241c52386b7199a 0xd1c3538979139e 0x267c4ac8db109c2)) (q (w 0x26b44c789d71a42 0x22346d089ac8d9f 0x263c6d886cf09fa 0x34cc5168c528d9f) (w 0x36244cf85130aae 0x280437a8b311a8e 0x1e9c3d48a5d13e2 0x1b3c46983e1084e))) (q (q (w 0x26b43538907131e 0x1b3e4ac8db10b72 0x25ec17d80b71a19 0x89406880d503a6) (w 0x66c20882450452 0x26b44e88909199a 0x314e4ac85b913ae 0xf842138ced0f51)) (q (w 0x13fc4468c5311a6 0x33ac6d886cf0106 0x314e4ac83471386 0x33ae4d68da91b61) (w 0x368c4698dad18b5 0x13844d689cf120e 0x128430587d098b7 0xd1413b8ccf009e)))) (q (q (q (w 0x6b414d810105a6 0x1f1c1cd84210356 0x10443d787410ece 0x1b3442f88590336) (w 0x13e452385890d6e 0xcc462d898f0106 0x273c4838353065a 0xd1c4d686a712f2)) (q (w 0x13841e589d712b2 0x280468a460b99d6 0x1b3c21384f90f4e 0xf2c67584e10c16) (w 0x270c4bc89cf18a6 0x204c3d78da68c17 0x351419682e90f42 0x273c2f8880b1402))) (q (q (w 0x502367c331120e 0x5f43ce80010a12 0x1dd435b81010396 0x20c27a81ab035a) (w 0x368c6d2898f1a8e 0x1d1436783e111a6 0xd4c6cb872b0df6 0x26b44bc89cf120e)) (q (w 0x35144f888130e82 0x182c2f8880b1402 0x36bc2f840019386 0x263c041872e8283) (w 0x421383df0282 0x204c40587af1402 0x2a22000c60b0be2 0x1ebc40d81419ad2)))))) (q (q (q (q (q (w 0x2d420bec8131016 0x1b2442c8a65103a 0x17dc3ed8661098e 0x263c699899f02fa) (w 0x1ad44bc89cf120e 0x10fc3d7814082fb 0x170c2fb8b2d1026 0x29146b441418b7a)) (q (w 0x13e40a0460b9a8a 0xcc40be8a890106 0x273c4838335065a 0x170c2dc860b12f2) (w 0x2c0c16a41418b7a 0xffc14f86cf884a 0x2b943c483df1512 0x2d7442f8121025e))) (q (q (w 0x1f4c3ed807d19a6 0xffc0be47a18c16 0x1e9c213842507be 0x267c3d084fd1036) (w 0x263c6d78d330bee 0x16e44bc89cf120e 0x66c0a085bd0b86 0x5f64d689590d4e)) (q (w 0x1d043b38cd11aed 0x2cb440984470886 0x2b923d0c0830bee 0x280467687d18796) (w 0x109a5a8c7a70f52 0x1e8427c8b511b32 0x66c0a0817d0106 0x241c1a985c30b7a)))) (q (q (q (w 0x26b43538979139e 0x5063058959068e 0x263a0bec41713cd 0x5f439780831b5e) (w 0x20241ef8a011442 0x17c459b88131016 0x270c00086b50282 0x73c09381ea8003)) (q (w 0x365c35b87450df2 0x2b9c6788d450d9a 0x202c3a0874f1402 0xef20a0c3e11026) (w 0x1c2442f83f70682 0x1adc2c687dd0d9a 0x13846d68a470a02 0x234c1f081410bee))) (q (q (w 0x273c483898f1b46 0xcb419a89ad12f2 0x504469417d8662 0x273c48385f71b4a) (w 0x34ec3c4458d92f2 0xfdc0b5837f0ee6 0x1d9c2108ae70356 0x1b3442f87af0e82)) (q (w 0x32ec5e080fc8e5f 0x25dc69585ad03f6 0x1bca0fdc24502be 0x2f8409781210e72) (w 0x267c2218a9b0de7 0xf843b988d303f6 0x1adc39783cb07a2 0x138427c8a470b0e))))) (q (q (q (q (w 0x5f424a80830b1a 0xcd41968331111a 0x25e44e889cf120e 0x68416383770766) (w 0x5f64e189ad0002 0x1ddc4cf8cd70df1 0x35141fd83df1a42 0x109c5738d7511a6)) (q (w 0x1d9c5eb8a01084a 0x204c40587af0e82 0x1e864bc89cf120e 0x27c45008d471a29) (w 0x25de27084270f4e 0x1ce466d88070b95 0x17dc2708a471036 0x9ac6be8ae698a7))) (q (q (w 0x48409783750f12 0x1dcc6c38b5d0236 0x1bd45988d8898b7 0x1e9c3d48a5d1402) (w 0x12b462d83fb084a 0x234c690899f18a6 0xf2c1e883e107be 0x1e842fb84e112ee)) (q (w 0x25e44e78907131e 0x35da629c9ad13ae 0x110c3a0876717ae 0x17dc5968813088e) (w 0xfec3674bd78106 0x1bcc5ae4c5b853a 0x161c0fd899f0886 0x234c62d8773148e)))) (q (q (q (w 0xf2c1e883e107be 0x13e427f8977111a 0x12540418bd709c2 0x241c1a9817d18a6) (w 0x26b44bc89d1139e 0x41bb83b31386 0x1e720bec1a1058e 0x72c13b8d3514b2)) (q (w 0x1dd40b586b70f12 0x263c04184f50356 0x351c3a288d31b46 0x16346cb81410ee6) (w 0x273c483832d0662 0x1d0457389f112f2 0x202c5008d451026 0x33d421241418be2))) (q (q (w 0x204c3d781410f42 0x270c4eb817d0be2 0x1bda0a0c001135a 0x132c13b80770c2e) (w 0x2b9c2fb8789098e 0x1d0440e880f19ca 0x216442d885d0eda 0x2a2433086c910be)) (q (w 0x5f619683310ee6 0x1b2466c86610961 0x1ea44fe8a011662 0x5f421287a50f4e) (w 0xff435a85c30b7a 0x3374537417d8c16 0x5040fdc6b502fa 0x25e44e789070002))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c37040019386 0x161e36986ea8283 0x1a9c241819d0a9d 0x215c22984a88b1b) (w 0x15242a785db00aa 0x120c289869f13ea 0x1a1e28985528c2f 0x1082379cb270bed)) (q (w 0xa6c16946f79b3e 0x357c54447a18736 0x2c9e284852092ef 0xbea5aec11b1795) (w 0x1cec0d64bcb880e 0x314e51086dc97af 0x365a668c7411a99 0x30fc36e4cd98df2))) (q (q (w 0x33b641282d499d7 0x13fc39e87c90949 0x111c2504cf18356 0x184c5de82d299eb) (w 0xe1a686c601054a 0x4bc54d4bdf97be 0x3314274862a9a2b 0x1dda690c2a50c02)) (q (w 0x36407d4d2b8806 0x3f410780f681b3 0x34d61fa89ee841f 0x2efa000c23d0001) (w 0x212421a86c70786 0x1524349819d032a 0x144c2ac86e30a9a 0x25aa424c3470d32)))) (q (q (q (w 0x240b28245017a 0x101c16182fb0022 0x2f646498b53072e 0x18dc30388490336) (w 0x315c34c82c70342 0xd1c041898d11d6 0xf0c4b9496b8742 0x181c34985990d8e)) (q (w 0x1a6428986e30c6e 0xfd408d8ce68787 0x296c5ec8b531322 0x16e41e189810336) (w 0xb1c1a383a112d6 0x20c4c688eb0d32 0x14cc26a846492d7 0x2c0a689738a62))) (q (q (w 0x34ee12280f498af 0x351e25d80d70b66 0x1b2257dcafb15c9 0x33744f34d778cc2) (w 0x361e27085f09afb 0x23a40fd86e31321 0x3626041895d1316 0x336c4ffc9ff19c9)) (q (w 0x336e3e984b10f12 0x25244c38d890001 0x339466c4d898106 0x1ebc3b68d69084a) (w 0x33661fe89e710da 0x25ae000896b1b11 0xf0c31b86071091 0xb4a6c4c3470742))))) (q (q (q (q (w 0x10841e58b9f04d6 0x1cf437a87690f52 0x46c14d8d99835a 0x2f645a9839707ea) (w 0x263447586990336 0x367e4a483a1068e 0x21266c4865d1091 0xf2c21087e50f4d)) (q (w 0x362654d811b06de 0xa5a533ca670359 0x36861d08b9f177e 0x1e426d1cbd70849) (w 0xb4c210826b0796 0x1cf437a87690f52 0x26745a9811b035a 0xe5c14d8bd907ea))) (q (q (w 0xb4a6d2c3470742 0x110c6c44da797ca 0x2f641fa83470742 0xb1c4248da51b13) (w 0x3662424c6990336 0x21244e08b530236 0x2b341cb83f50536 0xd1c1d0819b17b2)) (q (w 0x10ec25048498d32 0x1cf40b087c90a66 0x66423581ab086a 0x315c2a6854902d2) (w 0x366634c85130ab2 0x9c41ef866318e1 0x14245a28ce098e3 0x13d427c8c711512)))) (q (q (q (w 0x1ad41fc83ff165a 0x251446f86e312b6 0x1e0c4044b4592aa 0x16f42848ce10396) (w 0x13e43bb8a890e8a 0x2cb4638812109ea 0x36a658a86b51536 0x36b64a88b450001)) (q (w 0x1a4423586af0a91 0x208c5a884a11742 0x334c21287cd0fda 0x36a418a832d07d2) (w 0x255c46f86990c16 0x22f44aa894511c2 0xa7c16a4b15962a 0x1ea42908b3112fe))) (q (q (w 0xcb466984250fda 0x4bc6d484f509f2 0xa7e54d860b165a 0x36b43718b1512b5) (w 0x23846cc894b1736 0x25ac6cf884912a2 0x197434948498002 0x1a6428983c30cbe)) (q (w 0x36921e1c3a1068e 0xf0c34c88ef0336 0x13e44bb43c3858e 0x17d467084e3065a) (w 0x1ea440686dd084a 0x6b439b86f51442 0x2d4c17d811b05fa 0x26fc47c896d138a)))))) (q (q (q (q (q (w 0xfd42038d891382 0x66c5ec8acd1926 0xf0c1d085b90d32 0x14ca1e1cd9f0dc6) (w 0x32cc59b4b1596fe 0x2dfe007846496a3 0x334e299815f16a1 0x2dfc0af84d50a61)) (q (w 0x255c35a8cd316a2 0x14cc26a8b7e96a3 0x2d446b54cd38a62 0x144c2ac85dd0bc6) (w 0x2d1414f4b518b72 0x2d164aa894511be 0xa7c30583ff1b51 0x2e6c5a28d6a853f))) (q (q (w 0xf0c4a88b511296 0x25ac0008d9f1092 0x26444868d988787 0x184c21588e68c17) (w 0xd0414e82c91ace 0x109412f86750cf2 0xff41c183871582 0x27f439c89f10c16)) (q (w 0x20343d487371442 0x15340b481ab0dea 0x182e28986990ab2 0x182c47d8d99130d) (w 0x1db4417460b8dc6 0x2dba5a2c3811093 0x16f43ba4b5187c2 0x337436d4b6f8b86)))) (q (q (q (w 0x266c476817d1737 0x338635a83fd12c2 0x1f4a62dc32d18b5 0xdf26b5c5c30b7a) (w 0xd043a087671b2e 0x2cac43688650cf6 0x13d43e986bb1582 0x32fc37c8d6b0e1e)) (q (w 0x5bc0b58447087e 0x6aa1bec3fd17be 0x1aee65f878913fe 0x265c3718ce11341) (w 0xf0c4b580010c16 0x112c2248cda8c17 0x4bc3308cda93ff 0x1ad454d87e70d92))) (q (q (w 0x337c5ef816f13fe 0x1f9e4ae898b11d2 0x21b43a08d4d19b1 0x170c38784e30dba) (w 0x23a45ef816f0fce 0x26441fe895d1316 0x4bc66c470f8dc6 0xff40be87e799ce)) (q (w 0x1b8c4c8870f0546 0x5f6474898b12ba 0x1ddc25886b718e1 0x48409786f90dfa) (w 0x2cb454d84f509f2 0x32fc0d5470f8886 0xfec1fb870e93ff 0x13e4593877499b3))))) (q (q (q (q (w 0xb546818d9709ea 0x1cf452e87690f92 0x33626c4c4430e72 0x33661fb8d8915ce) (w 0xff46ccc6e313a5 0x3696371890a9b3f 0x33646d4c6e312f9 0x33661fe8d9f1b4a)) (q (w 0x1c3c1e886b90e5d 0x1b3c198872f98b6 0x1d8a6d2cbdf02de 0x33646d24dad8fd6) (w 0x1f1452e8d269b4b 0x325423e4daf9a6e 0x1f2c66a84a10f82 0x20644108741157a))) (q (q (w 0x12bc32b87e11046 0x2f7c0b784431b4a 0x184a257cdaf19b2 0x98469f8bbd977a) (w 0x9c416b4cd984b6 0x1eec3de87091b2e 0x340c25084f508fa 0x6ac39e87690f92)) (q (w 0x110c66c83f706fe 0x1eee151829d054a 0x336438782e30e5d 0x4bc66d470f8886) (w 0x2cb454d84f509f2 0x6468347bd99be 0x1f245c94d0393aa 0xa743874d078fd2)))) (q (q (q (w 0x110c66c84af0546 0x109416486129b4b 0x1f343e287af13e2 0x369469bc4311a6e) (w 0x110c66c84af0f76 0x288436c89d2895f 0x1f846cf88190dc6 0x110c257865b0cae)) (q (w 0x1b8c4e2417d82fa 0x36b416944af87fa 0x1d4c3b982810682 0x23e44df86ed197e) (w 0x1eee0b7816b12da 0xcc43dd84451a29 0x316c2578bdf0d9e 0x2022257c98706a6))) (q (q (w 0x2ca42fa84e918a6 0x1aec66d8d6b09ea 0x1ef466f878f087a 0x261c4b688f9137e) (w 0x1b8c4e286bb87fa 0x40be84af0546 0x5f61e1896b0c16 0x12be28985591629)) (q (w 0x2682305c43b1302 0x266c1be878f8bca 0x182c257842b11da 0x12821bec43b0b72) (w 0x1cf42a787c908d6 0x58425a81ad0332 0x178c6698b7f0236 0x179448689d50bba))))))) (q (q (q (q (q (q (w 0x15642578c5715b2 0x1a641fe878f0a26 0x2d74669460b8b72 0x11ac27685dd1726) (w 0x17942a7899113aa 0x1a643c785130ab2 0x27f45108bdc8f77 0x144c2ac85308f7b)) (q (w 0x2d763de8b0c962b 0x182c5ef81690f76 0xdf6000837d0b72 0xff45eec5e51389) (w 0x6b43de873698a7 0x17744e28cd30236 0x5a42a784ed0bca 0x144c2ac8c5317be))) (q (q (w 0x1a641be89c1132e 0x182a1bec5b90002 0x1e3c2dc84af0876 0x584669460b87fa) (w 0x6642ee85e3100a 0x144c2ac8c570f76 0x27542dc84af0876 0x2d423c7caf10bca)) (q (w 0x57c46187bb8d6a 0x26342ee85e319a6 0x279a3dec5590a26 0x314e3e1898d9442) (w 0x1d04336886d0db9 0x1ed40b488390356 0x19b6235847d0a9e 0x13d43368c531725)))) (q (q (q (w 0x12bc3de843b164a 0x434c85130ab2 0xa8c3c78ce10b72 0xdf4152860b053a) (w 0x31340d6437d8002 0x144c2ac8cd30236 0x27044cb85dd0bc6 0x182c2dc878f06fa)) (q (w 0x5f41e1896b0002 0x12be4f887e086fb 0x2dec5c98d970f8a 0x335437c87c108fa) (w 0x33645738cd71a9a 0x12bc6c4460b8886 0x110c66c860b0e72 0x2f7c0b7872e895f))) (q (q (w 0x12bc17182e707ee 0x274a173c44319b2 0x27fc3b944af8bca 0x182e2218cd91b12) (w 0xfdc5ef816f0e1d 0x9dc13884af0c16 0x316c27a82e71a1a 0x2b642218daf164a)) (q (w 0x29842f842e78b72 0x1c3c2f2897c8c17 0xa8c14e8ad9095e 0x2d72173cbdd05ce) (w 0x1f9a257c5b907fa 0x16e41fe898b12ba 0x1f844308d5c8cdb 0x19b42218d370e1e))))) (q (q (q (q (w 0xa7412e85b907fa 0x12bc15186bb0546 0xf0c0be837d05ce 0x33b4315417d92d6) (w 0x296a173c601054a 0x2f940d5437d8336 0x17da257c2d50787 0x98c1b6466d89fa)) (q (w 0x1a2c1b846bb84ce 0x5a423585528e1f 0x2f841e587e48e5f 0x57c0b0801a8f1f) (w 0x5f23f3c1990f7b 0x120c6c7417d847a 0xff45a8483988fe 0x27f41c148618d6a))) (q (q (w 0x108433a896b8f4a 0x10d24cbc3e116a2 0x144c51649ff829a 0x2b6635b86c8945b) (w 0x2522ca45084d 0x178c2a44b5d8dc6 0x114c41c4b7b88fe 0x14cc699854f0b36)) (q (w 0xd2c0a681930232 0x10ca2cdca2d0a26 0x1f9c29984530986 0x15242a785dd0326) (w 0x1f9e2898b7b145a 0x130a3dec14d0f79 0x2f7600d84350b4a 0x5c66688d10b35)))) (q (q (q (w 0x2c542298bdc8b37 0x28b43f387bd0a66 0x15842cd851316f6 0x1bd45e7459b8d32) (w 0x181e32e86068fcf 0xb524c6c98d0f49 0xa9461943998732 0x2f7615286ce979f)) (q (w 0x297e2f88a5f0a45 0x1b624b7c96f06dd 0x192c0be4be59442 0x1154254417d8002) (w 0x152a626c09908ab 0x10da629c483033a 0xf2c59b4c5b8a36 0x17c452586d699ab))) (q (q (w 0x336635a86d699af 0x166a66dc34706f9 0x158434c8513155e 0x2abe05f820c8b37) (w 0xdba670c0d501f1 0x2e0a68ac15f07d2 0xfd442f8bd90e82 0x8f41f08b5115ca)) (q (w 0xa6c6d34d378d6a 0x5a413583930356 0x34545a98b2f081a 0x8f40fd4d8982be) (w 0x8f4221829e83f7 0x36244c9429f8106 0x26ac69b88c7053e 0x26a44b288f111e6)))))) (q (q (q (q (q (w 0x26944c18083047a 0xd1c34d8b5d135e 0x40be894d0742 0x26a44b288f103f6) (w 0x5f45ae89af134a 0x7ee06880f282fb 0x60be864b0001 0x13d424e84e70be9)) (q (w 0xa7e24d81aa82fb 0x183a5aecd4b0849 0x17d269bc43f0cc2 0x1edc4194d519aa2) (w 0x17da6c4c667089e 0xaa41c04d879b0e 0xaac1c24d8f87f6 0x1ddc3b986f9197e))) (q (q (w 0x138c26f86249b3f 0x19ba6a8cd511b4b 0xc407c4da7906e 0xccc2134daf81f6) (w 0x36ce15983929b63 0x2e2a6dac5db0a91 0x9f26dbca5d1402 0x4bc2944db9860e)) (q (w 0x1acc3704dbb8896 0x1b2a6dfc6cd1b7b 0xf1c3634dc187b6 0x12dc2d846df8dbe) (w 0x20c433345b18b6e 0x17d26e1c7050b6f 0x32a6e2c23b09fe 0xc607c80fb0062)))) (q (q (q (w 0x382065c2370be1 0x38611282230652 0x371e04e8155038d 0x37260bf81850ff5) (w 0x149a643c6a5190d 0x1642474527956e 0x17ce50185f29b97 0x280e1cb80570385)) (q (w 0x15026e6c6730a81 0xe42524c5f11492 0x153c2a680630426 0x63c2a64dcf8a26) (w 0x1ad459a88649ba3 0xf9c6eac9e71ba7 0x37663398b369baf 0x258a6edc095038d))) (q (q (w 0x2b0c2a74963812a 0x13b42474ddd831e 0x37862a78ddf8a9a 0x1fea6f1c6990a36) (w 0x37960bf8185012a 0x9246f3c1850389 0x5fc3fd4de98116 0x19c0b481c29bd7)) (q (w 0x10430c82969bdb 0x70402a81c69bdf 0x2cdc3398a489be3 0x37d60c481c09be7) (w 0x113e37687b3089d 0xa5a5b2cb650da1 0x37e61b88df79786 0x14d26fdc0bd01f9))))) (q (q (q (q (w 0x318c4ec4dfd8a2a 0x50c0a787fa98c7 0x38062068c409bff 0x380e4ec8a431709) (w 0x18aa702c4710831 0x280441586cd0ce2 0x141c4ec87f10fea 0x2540de4e0788e2)) (q (w 0x3540794e09829e 0x6440cb87fa9c17 0x383e289854e9c1b 0x1fea708c1490ff5) (w 0x2f62709c161029a 0x32ae1a3869b1956 0xe4270ac05f0585 0x1d543e94e178536))) (q (q (w 0x386e529862a9c33 0xe4c0b4829b0a8a 0x110c5554e1d872a 0x155454a4e1f8c02) (w 0x27dc55e8c469c43 0x388e61f86d8988f 0x383a712c15b1921 0x110c2944e27833a)) (q (w 0x38460ad8e109c53 0x8461088217040d 0x85e2dd850d1491 0xf7c6a0cd41084d) (w 0x38b60b985429c57 0x1e32717c33b06b9 0xfc2984d799af2 0x2a5c0d34e318a5e)))) (q (q (q (w 0x38ce1188bfe952f 0x123a71ac2330bed 0x35ba71bc6510c7e 0x38e61ba836f0696) (w 0x25a271dc23d034d 0xff45084e3d8dd2 0x33cc4894e3f8b82 0x10b431b864d12e2)) (q (w 0x36a2720c82b0862 0x17040654e439682 0x391e0aa84289c8b 0x14da724c56b1481) (w 0x1b82725c15d08b2 0x37c1144e4d8d3a 0xea414583749c9f 0x144c2ad8a1e9ca3))) (q (q (w 0x39561f08ae49ca7 0x153a72bc4ff1659 0x10b46794e598d46 0x118429a4e5b8862) (w 0x115e22b85329cbb 0x1fa2727c5d71c9d 0x10ac5a54e419c82 0x19044b64e5f8862)) (q (w 0x14843f4881f1cbe 0x208a730c42b085e 0x13b42a74e638e16 0x15642a64e658a9a) (w 0x9245764e678d32 0x39ae1d6836e9cd3 0x1d2e1ae874b03d5 0x14ca736c7cf0f25)))))))) (q (q (q (q (q (q (q (w 0x14c2737c53109aa 0x25ac2104d8b9b16 0x39ce19a84249ce3 0x25e273ac6b514dd) (w 0x1f2c5c94e778dd2 0x169c29b4e79905a 0x39f632689129cf7 0x153273fc63712e1)) (q (w 0x349a740c54900c2 0x396c73f4e419c82 0x12843e18abd1cb7 0x3a16243854a9d07) (w 0x15647404e878332 0x154a744c6990a26 0x17c2a74e8b8332 0x2d5c4358e749d1b))) (q (q (w 0x10bc21687f29d1f 0x6aa3f9c9651b52 0xa9454c4da980fe 0x3a462e08e749533) (w 0x8a2749c6e312fa 0x29b274ac3f5019a 0x6140de4a6d8baa 0x3a6628b85309d2f)) (q (w 0x17f2742c18d1d09 0x91c2fe4e9b8bae 0xff41c14e9d8b56 0x3a8628c8e809d3f) (w 0x3092751c1470851 0x1f1c3d44c258d6a 0x3a9e1ed835a9d4b 0x3a8a754ca4d0db9)))) (q (q (q (w 0x2944284ea382ae 0x25940c48c269d57 0x390474985b912c2 0x1b8c354897d1cea) (w 0x244c72d882b10d2 0x39dc4b489450c9a 0x21a42b287f290d3 0x1fce73b8969128a)) (q (w 0x3a0a434c0bf01f9 0x2514215842d0106 0x192c4ae87f3113a 0x194a3f9c9791cfa) (w 0x8dc2104653858e 0x39062478548928b 0x2a560ac855b1529 0x15325c0c5191701))) (q (q (w 0xd3c1cb4e5b8a32 0x3a0e1d389789cef 0x24c0e24e938fe6 0x62c5014ead8316) (w 0x1646e781c49407 0x373e0c5869b1c4e 0xe6a757c2510381 0x1a845f54eb18d4e)) (q (w 0x1f3c19c8e1c97d7 0x21ac4f386b507ea 0x17045a087f116ae 0x10bc21686e312fa) (w 0x38763f9869b0862 0x1fcc74189791cfe 0x398673089129d67 0x153c27680631c6e))))) (q (q (q (q (w 0x2f64348892d0a9a 0x63c3538391072a 0x314a71bc5650fe6 0xb0c629cead0426) (w 0x1594192863d0ca2 0x39863268e609d6b 0x391c5974eb792f2 0xae415b82d91bc6)) (q (w 0xb662b287f3031e 0x152c723c2130389 0x1a9c1618c5d00ae 0xc941c68565031e) (w 0x24b416c86371d73 0x38dc3f98eb51d6e 0x2594749897912c2 0x398449642d99d66))) (q (q (w 0x258416c8397068e 0x3a4c3f9818f0d4e 0xb66759896512f2 0x144c2998dcf1d45) (w 0x25e42b28e930fe6 0x38f416c8eb312ca 0x25b472f8e7c85b3 0xb6616c89789b9f)) (q (w 0xdc2730c2b9072d 0x92c0e04e7d82b2 0xdc01f81c29d67 0x15c02c8ddc9d6b) (w 0x129c7234eb78d4e 0x146c62883950a9a 0xe9c0c7869b069e 0x19c57f836298a3)))) (q (q (q (w 0x208c3e284a10e16 0x192c6e7884b12ba 0x10b413a89790ae2 0x2bfe74986090856) (w 0x244c6e7c64d12f1 0x373c14b4aff95fe 0x56473e8bc30082 0x1fcc57f892d068e)) (q (w 0x2bfe749860905b2 0x2a7a613c6a7184d 0xf6c1f0892d14f2 0x2bfc1e5851f0fe6) (w 0x19044bc4a9f9d26 0x21ea54fca9f12da 0x1f2c25082490102 0x373c4898e5f1042))) (q (q (w 0x15c459781c7125a 0x25b44ae8e9312f2 0x3a8c230803708b2 0x62c0c088631ade) (w 0x10ac472842d153e 0x119a431c2d90fe6 0xb64472ceb50c82 0x10b4721496d90c6)) (q (w 0x30bc4b64a9f885e 0x10b454f89690aee 0x349c4b0496d885e 0x25b43f88a5d10c6) (w 0x63c2b288e492db 0x218c16c896d12ca 0x314c21448e58fe6 0x218c4b08c511c6e)))))) (q (q (q (q (q (w 0x15e43f9818f1d6a 0x259216cc8e505b2 0x1ba44b482d91c3a 0x3aac0e142d99cfe) (w 0x239612881bc90c7 0x46216cc2d912f1 0x3a0c16c496d83b2 0x10441cd42d98fe6)) (q (w 0xe741b74a9f8d42 0xe741458b3e95ff 0xa6c5998a9e985f 0xf6c2104c518c56) (w 0x349e04c84a898a7 0x200a663c40b198d 0x316a6e7c14502aa 0x1a8c2a5854d0912))) (q (q (w 0x16ac05f820698b7 0xfdc080879a9c3b 0x38de1c08d8f070a 0x328c23882cb0941) (w 0x390e35a8a048597 0x1894315831f0559 0xe840af83709c8f 0x1ad466b4e7f868e)) (q (w 0x49409c86fc9d07 0x145c0a686fe9d27 0xf161e281e09d47 0x27f40b98a150705) (w 0xefc17d4eab93ee 0x2136426835c877f 0x36d634f85191b69 0x88a75dc1851539)))) (q (q (q (w 0xf9c36643c5878a 0x1de46c94ebd8d6a 0x3b061f286cc9d7f 0x6f40e080a10af5) (w 0x63c2af854a9d87 0x29a62d38a689d8b 0x1d540bb8d0504fd 0x3b1e3bb87730df2)) (q (w 0xf941ad83070da1 0x3a9a764ca011542 0x27a2753c25b04be 0x141c2e0867d16ae) (w 0x23d2765c26104be 0x294c2a24ecd8dd2 0x3b2a767c4711946 0x33541b74ecb8d6a))) (q (q (w 0x17041d0834702be 0x2cda66ac6b5047a 0x335445a8ed187c2 0x23b411e85c10d6a) (w 0xfd46be4cd59d96 0x170466a816917b2 0x44266ac001047a 0xbec3eb8607078e)) (q (w 0x96414182b70572 0x44634d83471202 0x34fa1e3cc590c55 0x193446b80830786) (w 0x5a437488f5047a 0x1f5c32588e88faf 0x2bec52d890a8faf 0x22d411883cb07ea))))) (q (q (q (q (w 0x24045ec834707d2 0xe8434d87d71926 0xa2c08848b584b2 0x1f419a8da28223) (w 0x3ec0ff80f698b3 0x9641478bca83ff 0xd1c45a836d1202 0x2f641d0869b1926)) (q (w 0x335448542598fae 0x96437486e311ea 0xdb41cb811111ae 0xd1c45a836f177e) (w 0x2f641d0869b1926 0x1e3c3f841118fae 0x44465c889284b3 0x974238862a8faf))) (q (q (w 0x15c463f48b584c2 0x10ec22188ed1203 0x27c43e786130a0a 0x96e130825b04be) (w 0x63c6ee8eb917b1 0x18ac478846b0aca 0x23a412d8827116a 0x1934320864b11f2)) (q (w 0xe8434d826104ba 0x23f435a81111126 0x44631b87d71216 0x241a130c18f0a9d) (w 0x155c51641118222 0x22d622186128faf 0xacc476c40d0721 0x28b612a80fa91fb)))) (q (q (q (w 0xdc25e5c07d0359 0x155c22b4cd58d22 0x33ac31344578a26 0x34fe320800099d7) (w 0x368e1fe87950db1 0x3ae637086890aa5 0x23a4000825b1125 0x190432588d711f2)) (q (w 0x242c35a85390c9a 0x1b8c4858af70f26 0x97412f811111be 0x11ac65e425b9d9a) (w 0x1ad42e086d69127 0x1ad42e08b6291af 0x97c12e86e31216 0x96c478811111be))) (q (q (w 0x17da088c6e911ea 0x8bc0d6425b89fe 0x4460888906845f 0xf6c3718ae51215) (w 0x241c753870b10be 0x17c2088c11111b6 0x2adc291425d847a 0x2942bd425f8f1a)) (q (w 0x14d246dc1c1037a 0x46c61a48df8d12 0x23c605281be91d3 0x359c26f86731681) (w 0x1ad442f86cc91eb 0x23e2483c3db11f3 0x94c684490b8e16 0xb6616c889c96c7))))))) (q (q (q (q (q (q (w 0x180a3cfc4310f3d 0xe8465546038862 0x30d62898e66913b 0x373a536c55d14d9) (w 0xe7448a4cab82b2 0x373e3538e26997b 0x377270ec2531c39 0x446f14ddd8d4e)) (q (w 0x257e0ac895e9bc7 0x185a5a8c23716a1 0x8e462c46178aae 0x31ce3528c7298b3) (w 0x2b26a3c4b31a8d 0x315a055c0ab0012 0x28c44640ad8a2e 0x18045a540a3924e))) (q (q (w 0x4440938cfc98af 0x4046a4879a99fb 0xd7c1ad8319076e 0x1c2c5a4838505a2) (w 0xa9419d876d0ece 0xc041ad479b8222 0x1d9c385879b05a2 0xb423cdc2a50676)) (q (w 0xa946a583231b5a 0x40437c4dad998a 0x184c1c2802b1a92 0x2a844f889fd06be) (w 0x1fcc19d87650ec6 0xa9413a860106ee 0x841af4e278222 0x1fcc19d870b0f36)))) (q (q (q (w 0x142c3ea479b86ee 0x133437c844d0d6e 0x184447380250932 0x12c3cd88230c26) (w 0x1edc71382d305a2 0x34841bb87f30eee 0x36b430082a50c56 0x331432b82750676)) (q (w 0x14443ea47b78222 0x25fc3ea45118d7e 0x1f4c3d886b9089a 0x25d2226c111099a) (w 0x14443ea86ed0a12 0xc143db844d0d7e 0x184c3088499099a 0xddc3f9879b1046))) (q (q (w 0xb4466286571a42 0xa9431582d30096 0x1e7a226c1110c02 0xc8c1db877318c2) (w 0x1b244f386d70612 0x1f3c3ce886b1a22 0x27a43f88b571402 0x1fcc1a181750206)) (q (w 0x40e088850706ee 0xc2419183b70ee5 0x344436489e70dae 0x1fc45ab8a0110d6) (w 0x1bb423981770a86 0xddc3f987250e4e 0xedc69545118222 0x344436489e70612))))) (q (q (q (q (w 0x1fc45ab8a0110d6 0xc243b946bf8222 0x21944298d5d0d92 0xedc20187cf1082) (w 0x163a3cdc11106f6 0xd54258813b03ca 0x21ac50087cf1a22 0x180c3cd86db10ca)) (q (w 0x1afc29f846d08e2 0x5cc3c486f90dfa 0x14441bb87f302ee 0x100c6e141e58222) (w 0x1b244f38309076e 0x2d5c500886b1a22 0x40c0f289e90fe2 0x10f422284430a0e))) (q (q (w 0x180c42041038222 0x11c40ba837b0dfa 0x14fc2a089e708e6 0xddc3f989f71442) (w 0x40c29141e58222 0x79442987e30d9a 0x40e2838443088a 0xedc20183091d7d)) (q (w 0x1b24366846d08e2 0x14fc4f386d71aba 0x2adc4fb8a2110ba 0x141c08185210fc6) (w 0x9ec1af41038222 0x110c5a1852083cb 0x1b416943558a0e 0x444227437b854e)))) (q (q (q (w 0x14463038692889f 0x1f2440f82cb0c25 0x2e143f187e9157a 0x150a165c6010a0e) (w 0x11c42c7c50f02da 0xd7c73186128c07 0x1e6e50689e88d7f 0x19ec5d5479f834e)) (q (w 0x2ea431347b78cea 0x10430c84648f9f 0x239e23886248fab 0x12415649758c02) (w 0x28360b68540855b 0x59e008800902cd 0x27fa5a1c4710a85 0x14642a949ff82c2))) (q (q (w 0x90c0f04ba98d3e 0xe12690c2290456 0x1482695c1750686 0x36b65008a5d173a) (w 0x1484366802b1b29 0x4445008a5d0a46 0x1bb4392813a9b2b 0xea446d413b8222)) (q (w 0x389e17f82809b87 0x7026edc1551bb5 0x39f2731c183028a 0x3b3a6fbc1591bee) (w 0xcec57e4e6782d2 0x5d40bb813a95fb 0xd1c57f4ea782e6 0x3afe1ef86cc95ff)))))) (q (q (q (q (q (w 0x107a6d8c2391b61 0x25ae1fe833b12d6 0x8241948311077d 0xca61128a7f040e) (w 0xe0c1c0804d02f5 0x17c031854a877f 0x15402c854a9d97 0x349e22c8d269d9b)) (q (w 0x4442e285c71511 0x3b4e34685349d9f 0x31825ccc1111731 0x4444274c618222) (w 0xa8608882a0909f 0x1a376c1110dd9 0x44437840078222 0x25fe088897e8de3))) (q (q (w 0x1e2237ec1110df9 0x44437c47898222 0x1dde08887768df3 0x1dca3bcc1110ef1) (w 0x44438247738222 0x1c2608887088e0b 0x353a174c11105d1 0x4446674d4f8222)) (q (w 0x25de0888976999f 0xd12544c1111511 0x4446cb43458222 0x1ca608887289b2f) (w 0x32fa6b6c1111ad9 0x4446cf4cbf8222 0x38de0888e369b3f 0x3a4a426c1111099)))) (q (q (q (w 0x4447634e938222 0x22c42ad89ac8223 0x15642b888a49d8f 0x1a5c4a94ec79d8e) (w 0x264c2b288a29dab 0x50c0a7897a9daf 0x3b6e37c87769db3 0x3b763ed83331511)) (q (w 0x1d5a76bcec71dad 0x71276fc27f0df2 0x22c4446824f013e 0x17046734ee191a6) (w 0x3b8e2dd8a5e99cf 0x3b9634a86971399 0x640078015107d 0x1bf42584ee7936e))) (q (q (w 0x109c1fb8d969dd3 0x11b424e4eeb8842 0x19e43134eed89ea 0x1532777cabd070a) (w 0x3bc628d86a7032a 0x1c1a779c27506bd 0x324a77acc430cea 0x16740f04ef7873e)) (q (w 0x3b340df4117822e 0x63c613459d831a 0x316c247854a984f 0xd740148ede9df3) (w 0x1bc43964edf86b6 0xba617484048e5b 0x2bb2202c39d173d 0x40409d4aed8ac6))))) (q (q (q (q (w 0x16fc2dd87d29df7 0x5541cf8c909dfb 0x3c0620486e09dff 0x3982781c43d1dd1) (w 0x15bc29b4e618d4a 0x14d2782c45902ae 0x5cc1c14f0782c2 0x19e45a54f098676)) (q (w 0x3c3613a82d69e17 0xdbc71c869118fd 0x3a2a71cc1591be2 0x17040814e8b8912) (w 0x42c0e341038d6a 0xa945a44f0f838a 0x3c4e63086d89e23 0x3c3c0e2818d0f45))) (q (q (w 0x3c563a081a89e1f 0x1a6474485131c81 0x71c0ab8f0e9c83 0xe4c70a83949e1f) (w 0x364e3bc8d929c2b 0x348278bc1750a81 0x3c66008806100ba 0x3a9a02fc05f18cd)) (q (w 0x10d2633c5210056 0x10d201fc03f021a 0x93c0df814f0286 0xd1c1cf8df6821b) (w 0x2b0e561854c9bef 0x9f251ac1871469 0x8741044f1b8052 0x3c760cd8390843b)))) (q (q (q (w 0x3c7e1e683d70ef1 0x27dc51089ef13b1 0x107a791c7a51e43 0x28045724f2594c6) (w 0x107c794c7a71e4f 0xdc40a883f09e57 0xcfc1504f2d86da 0x20c3674f2f867a)) (q (w 0xf7c5444f31847a 0x315a79ac3d11e67 0x11c46314f378886 0x3ce611e842498c7) (w 0x2af41dcc3b90701 0x3c744ab4f3b8eda 0x152a78ec3f507fa 0x1a141b64f3d8312))) (q (q (w 0x153c6e581be86db 0x3cfe092872c9b97 0xb0c16080631b9d 0x3a360318e8c8583) (w 0x318e4fb8abd18c5 0x109a7a0c063091d 0x1564160435986b2 0x285443e86dc8583)) (q (w 0x17040b983fd1c7e 0x3d164fb8b429e87 0x391e72386f90ebd 0x1c0c50a86231655) (w 0xff47a185c11c7e 0x170459b470382e6 0x3d1e11e8f438d6a 0x20a44ec867711cd)))))))))) (q (q (q (q (q (w 0x170446b8867163e 0x3d26283852091cf 0x2ee63078bb90939 0x14bc29981530b65) (w 0x249632689249e97 0xf2c1ed8da1127d 0x190449282c705e2 0x368611e8b3685e3)) (q (w 0x23440c381530381 0x22bc59b822d046e 0x26744ab82f11b42 0x11c42e084191532) (w 0x18dc4e48c6b124a 0x1ad437489b70d56 0x2dc2178c6e313aa 0xb043498f1d0672))) (q (q (w 0x9d45cb899d0a26 0x8f4000893f07b6 0xb1c32e82f50cbe 0x27543548637124a) (w 0x270437489b70dc6 0x197617889ab0c82 0x32c787824311a1 0x153c407848f00b2)) (q (w 0x16e436d818910d6 0x144c1608e411e3a 0x249416384bd05ea 0x26dc35586a90c96) (w 0x275435a86370dd2 0x22bc17889ab0dc6 0x2f8449f465f8cba 0x17c41e583db1016)))) (q (q (q (w 0x105478c48d1966e 0x152c348848f18ba 0xbd42dc81890a9a 0xbd626084bd05f2) (w 0x6246f18c750f45 0x8b411f888b1bd2 0x26dc355864b0c6e 0x22bc17889ab0dd2)) (q (w 0x110c46842f98cba 0x2704635865f133a 0xbd44ea86b50c82 0xbc44d5865d115e) (w 0x1aac37186e9136e 0xbe431b864b0d52 0xbd6305842685e3 0x109a17cc5b91d95))) (q (q (w 0x285443e441597ae 0x5cc25ece751422 0x2e245c244c187fa 0xd6a32ec6c90c17) (w 0x197e19d8f1114aa 0xd6a178c6ad05e1 0xff45ee46a984ea 0x109c58182d68f47)) (q (w 0x222e538841e90fb 0x1492457c05d091d 0x5ac0d345258886 0x184c6dc860e91a3) (w 0x249608f8ee88c1f 0xe0249fc33d06b5 0x19a436b49578682 0x11ac6b2499d8b86))))) (q (q (w 0x17542aa85fc9357 0x110c59349b78b52 0x14342e2853e9383 0x1c1441849c988e2) (w 0x284637c8d9693ab 0x9c6138833105ad 0x314a281c76f0a05 0x64460b476f87ea)) (w 0x52ac517069e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(23,130868728892618215167950853),(24,7527046289180805177486),(31,7342691439533838475398),(41,84929621543246900267909127),(47,7969822193993922060423),(81,1117003217700716560),(85,900812294652559497),(86,8412688192242479177875),(88,15385039463372227321873),(101,193520556818461),(108,932341340871729288),(112,67102983767830900373586054),(129,4685909891720541708343),(132,1531270604228059155),(134,4381493223491685054086858595696774),(136,28317776298909169624835092882556359134184931999748),(139,116010960257179),(157,163423802254450952530827460612),(160,1148553160145223870),(179,954862087519248519),(190,106397573627092320303743008),(242,11363649242107861958661),(253,720655664368648327),(255,707147064845385864),(263,83022859829384),(264,8228238735114278961292),(267,436899197472735254),(270,67405731871198902352060564),(279,10330307299411780313096),(300,12655295196408769585220),(301,1585320400047570961),(302,193520556818457),(303,169880251416596),(304,74356907868128918665355417),(312,1333121018059104264),(318,10773132750418941878276),(319,10773348923201055662084),(320,10773348927599370608644),(330,810742502202318980),(331,1026915284316102788),(332,1026919682362613892),(335,84627796074365790785314838),(336,2150190453584585897409895756611588),(342,10846928735012546469897),(343,10847144907794660253702),(344,10847144912193109417990),(352,75264118741675602070536359),(353,1035923583082487942),(354,1035927981128999046),(357,31133566489239492303028265),(364,548888),(371,31133566412661804285370376),(372,38085074311363111413989420),(376,2040043),(378,436900844928368672),(380,972895728220299359),(404,38884422116383384638197439641393741972),(418,262462330902642123870004674578),(426,3726634162791524147208),(428,11806154924345126027285),(432,15643221817860978671645),(438,1112492474403037348),(445,10920936384940078211079),(446,1148536114828992690),(452,255041945254946268964603609110),(456,855785096552431766),(460,1589797059492626440),(471,9187383865151929393300),(476,108210298300744259745538086),(478,130870721258093759498174490),(479,767606847874518221259964350482),(481,1337586683192983560),(482,549711270947254737214635131022),(483,31133455808773400576704534),(490,25501851677),(500,8633927506343123763357),(503,12685050012),(505,1400652473018236948),(514,846777347407683748),(516,9408893424920318804130),(522,2213825479221123907592),(524,572010484829167686),(532,80273342496835),(537,887298196832829572),(538,896305396087570564),(539,950348591616016516),(540,124804368744580),(550,59488956659663841706005026728650768388),(551,247610980104290664207699984388),(552,11953940565911115702276),(554,7969916788280344510597),(555,1031442526463664276),(561,954875284611965060),(562,1026932878649892996),(563,1026937276696404100),(564,1026937276964839556),(573,12027736546106405347334),(574,12027736550504854511622),(581,1035945575865450695),(582,963883583378350214),(583,1035941177416278150),(584,1035945575462789254),(585,1035945575865442438),(599,14508622639543973983731720),(600,15053020595190753755202),(602,923326993851793540),(604,932334193106534532),(606,4685896380920115945494),(607,986377388634980484),(608,572008835561480217),(609,119860593524899),(617,9371972920119111884869),(641,262472305868950137102397882384),(648,9224480048822248685746),(658,12544240880419607224340),(659,1932090974889607188),(677,999917878962077846),(680,1148536666665328775),(697,119303454654488),(707,16644833407),(710,7969961829224622252167),(711,1540278906014343187),(717,9187446939738720083996),(718,67103352950413652806238343),(728,123160135106716),(731,1747456585514975276),(761,1715924790650994720),(769,12618036865012607426579),(771,15436906723),(773,1715926989070286921),(775,881501563282706316697627066372),(779,9408956488511255027847),(809,1117019166727536681),(814,4501491998275928735817),(815,31132127521588059002183716),(819,1639370194458083372),(822,1585320400316006417),(823,1648386740299874350),(830,1927607717301207090),(835,9076798001594171441302),(852,11363649245956354228265),(861,103366442524835),(863,30528992813381748808515604),(867,139654822838458),(871,2287612460464636952584),(879,16846110911),(886,1751936540138848260),(887,8191210140627708854419),(888,1769950938648330244),(889,3579028678406714949640),(890,3449113),(891,4686022485557973057568),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748447747163028619411),(896,229252201357332),(897,38387896242242555199545369),(898,1751958533056086060),(899,46732801359901),(900,1769972931565568044),(901,3547445),(902,126035017979635242799349786),(903,1130504673687797908),(906,3350793),(907,3318029),(908,24483625863555102978187268),(910,3318031),(912,3481873),(913,3547409),(915,3252501),(916,207993875794555023565875363844),(917,3318037),(918,19949268380100378662846468),(919,9076798001593969074199),(921,3514653),(922,3350807),(925,2629913),(927,3514649),(928,3547417),(929,3219739),(930,3318043),(931,3350811),(932,2629917),(933,18135842874288826334003220),(934,9371635122109512581172),(935,3547421),(938,3252517),(940,3350821),(942,3252519),(944,3350823),(947,3547433),(948,3481897),(950,3547447),(951,175934678671392),(952,14499618272979467206722),(953,1783483730447679532),(954,14942340130748496445506),(955,1819512527466643500),(956,1842030525603495980),(961,15237560095721782919194),(963,136901412503606),(964,1787965337157812228),(967,15385413319317783224388),(968,1121499673590669476),(970,3137847),(973,1265563178176782358),(974,15385134048311459332122),(975,28412966877236173258014740),(976,6004202366610951594332700040003592),(977,38387195049768031000723464),(983,3547457),(984,3252549),(986,3252551),(987,46733271130132),(989,69823149375517),(990,959366236432547868),(991,3318111),(995,3449161),(996,3481929),(997,3514697),(999,108210298332287599078989862),(1000,25502916735),(1001,14610298737421724516418),(1002,112163609419941),(1003,968391031363379333),(1004,80273342496875),(1005,262470492148165809933201719312),(1008,195720251220036),(1010,229253879201852),(1011,154485544845344),(1013,1860020734655873062),(1015,2810153),(1017,1491011),(1019,188574767759422),(1021,756685010740740136),(1022,1026900988382969956),(1023,900800198816596040),(1024,12950091770787864870978),(1025,954843394345042004),(1026,1143994578694602878),(1031,3514721),(1032,963850593599782998),(1034,819735405523927094),(1035,1035908187637710950),(1037,229254953082957),(1038,3449189),(1039,3481957),(1042,2941225),(1044,3449191),(1045,3481959),(1052,579421832775745762476176982148),(1053,684627416702812184),(1055,1008886589873487968),(1056,1860053722890649650),(1057,810728206269186100),(1058,657604719426961424),(1059,70730683699002957085638806),(1060,2941239),(1061,15385039458423552778281),(1062,51177427936563469212387987540404125700),(1063,51177427936563469212387987541813526534),(1064,68915560935102388437680265),(1066,29319919505397767626555414),(1067,136354073264332),(1072,69822679613469),(1073,4624924240484863793642370216673428),(1076,923325895078453384),(1081,1116993323170717828),(1086,2213825484169664528392),(1093,210560637960240),(1097,9076766473643772076103),(1102,1121500773102297223),(1103,609122116668432948570331775124),(1111,1035941177416278159),(1114,13134536697925339783204),(1115,9408969982265559056532),(1120,631420148985217471730276384918),(1128,10330424396850718212115),(1131,1720444884026662999),(1133,41210611658986026705938331489403060372),(1135,1130524467044843668),(1137,7859069664260307075112),(1138,68008866462291280396451976),(1139,4685968447312595968073),(1140,990910679572062229),(1142,828762948495523990),(1144,65289410611503914898604180),(1146,7748752081750438496603893685411872),(1148,28992069692),(1150,828762948495548566),(1152,9187437930889862357145),(1154,8486403092793753395252),(1155,28992069685),(1157,20737679420),(1162,6789226077374068719749),(1170,17614096554156082120614521895129235460),(1175,12080873533),(1183,1387141674538803236),(1186,1441205211233746973),(1187,7859263343234412232836),(1195,1396149973305188390),(1199,544758907138954726934582444164),(1201,55314555042511816999641128),(1203,38386863152510234679238678),(1205,4685743240939995267094),(1206,66196437058138960729112723),(1207,846777897163571333),(1209,68916741670855888258367620),(1210,13208364209366677250121),(1211,63473212927221098099327446318045315116),(1213,136349240836228),(1215,262468981064678267941168398340),(1222,176480139853886),(1227,279253415614455830),(1230,14093884496543895789647),(1237,12101960372664676982809),(1243,1013428127953846429),(1248,1531279404750774345),(1252,12618144960200965808201),(1258,1643872141999194156),(1260,12618036868861838114889),(1261,12618036870511105556559),(1262,2892057),(1263,3579091706258489769992),(1264,828761848849604741),(1265,9076653869361651949718),(1266,6936804533563372576901),(1267,210015244501054),(1268,1540282755446382614),(1269,6383316631413488566420),(1270,1711554781082427469),(1271,1720444882952806462),(1272,3416421),(1273,28412966809682178847457288),(1274,9408812373322977894601),(1275,3383639),(1276,1544774809060671496),(1277,31133308234815862963617800),(1278,3383607),(1279,7859209291242790887558),(1280,3416445),(1281,609131788111892360949530787975),(1282,549498534677430304),(1283,4501460470880117825568),(1284,3210116292387652419604),(1285,10330568524683647590420),(1286,12617996332616565071891),(1287,1265563178176757782),(1288,262463237744567271133242507268),(1289,1116976829422428209),(1290,1540282755446104086),(1291,1130524467246309524),(1292,1144019320726470803),(1293,186922815889428),(1294,9408839395470833500310),(1295,1148536666665402521),(1296,3383679),(1297,3137917),(1298,6936791011218812985484),(1299,84122774044758),(1300,1013428127551529110),(1301,7969952822025367224453),(1302,1013394038529835144),(1303,1387137825643929625),(1304,1387154318519672857),(1305,981885336094474395),(1306,8302007711856162185352),(1307,1612349146651205702),(1308,977380080823631924),(1309,119307279958088),(1310,119302649348120),(1311,3416349),(1312,8117540287063797440665),(1313,2810197),(1314,209460992016416),(1315,311992929939422362203222278210),(1316,3579091736498884837398),(1317,3137889),(1318,1724931989905735712),(1319,101715093651496),(1320,3121461),(1321,2941271),(1322,117110270566547),(1323,1148519072331514006),(1324,1603336998251692068),(1325,1148519072331612310),(1326,3416405),(1327,3579091735399373209620),(1328,2892097),(1329,2629941),(1330,3449173),(1331,1607802660835196936),(1332,8302007727800893153481),(1333,1148519072331636886),(1334,123709488177287),(1335,1720444884831944759),(1336,3137857),(1337,1715931938080702534),(1338,2629943),(1339,7010469897823791005838),(1340,689132662241525788),(1341,1112492474403037332),(1342,8117540287063462060180),(1343,8191061518541202309262),(1344,46733271146516),(1345,136905774579798),(1346,6198795141428650868776),(1347,1116976830227316788),(1348,262470492037476332793191841836),(1349,846777897163399315),(1350,959370087072440467),(1351,7933005284632488460420),(1352,6936804533563641110676),(1353,9076626847213796114495),(1354,990910129817165977),(1355,3136252754899148914708),(1356,38387195238940657773371433),(1357,3136252754899148898312),(1358,7969700589106730533000),(1359,1148518522240155798),(1360,3416373),(1361,25692699239112873404039188),(1362,119307279974472),(1363,1535786853340037188),(1364,1607831801718931476),(1365,30528992889958886600376340),(1366,3579051200253008281620),(1367,66498484090639526938181777),(1368,7010591510958125162646),(1369,210560637861920),(1370,15384967400829514850324),(1371,3514709),(1372,68010047053911997807755400),(1373,1013428677844189334),(1374,3383655),(1375,1607841698397339686),(1376,1720444883154198590),(1377,609133602681357522099328303254),(1378,9408668240540568174742),(1379,9224371956933029240979),(1380,115465033918152339079282710),(1381,7932928714643804045462),(1382,968375085894385718),(1383,9371635123209427206198),(1384,2287666511357753475104),(1385,1860016886029533206),(1386,1715904446934171668),(1387,549468294953017369),(1388,25502253147),(1389,3121509),(1390,20737638460),(1391,549472143445098516),(1392,136903559987286),(1393,9187442366310640967712),(1394,25502408764),(1395,10330424401798990340103),(1396,9076816019291618558130),(1397,7969952819276588228756),(1398,64987179116064012466552977),(1399,571990141716283430),(1400,136903425769556),(1401,9187433413538822389784),(1402,1121498015665127448),(1403,1396185707164614694),(1404,4685743240939793858592),(1405,69823149604896),(1406,69822679785510),(1407,846777347407683732),(1408,65289410679057909577621637),(1409,2629929),(1410,9371954918370892693659),(1411,628941247698974383220416757902),(1412,21542944828),(1413,549472143445213220),(1414,226505905651744),(1415,188572754493472),(1416,3579091736498885148704),(1417,4685909891720340357152),(1418,1121517267924459668),(1419,274854729019115366590001463342),(1420,27649851452),(1421,23019339836),(1422,4685909891720340357180),(1423,3449175),(1424,3137879),(1425,1724930340168548422),(1426,29319919473868721810046984),(1427,186923084324932),(1428,29319919473868721944264712),(1429,38387896201690914952200230),(1430,3579028678406580731912),(1431,1121496924677243028),(1432,3449129),(1433,1148553159809417395),(1434,27985395772),(1435,549492487161872416),(1436,549492486222348320),(1437,1387141674270367780),(1438,2150183033198643116711202311913476),(1439,828762948898160788),(1440,12618144956902162448454),(1441,12618036865013211799574),(1442,1616826354777866278),(1443,1441221703438303264),(1444,1396149973036736550),(1445,13134536697924198768681),(1446,76774980719648480066453646),(1447,2695479),(1448,67076719362077),(1449,609137228278080628430688403604),(1450,3121495),(1451,3514711),(1452,7047484998006233858196),(1453,10920927384338698674214),(1454,108210667235642776366735392),(1455,1270046982634954773),(1456,1396185707164639270),(1457,1013420427614232709),(1458,486442091439161376),(1459,1860038328989663302),(1460,436900845062684704),(1461,186922681532467),(1462,1540282755446382662),(1463,122408425186410819356295234),(1464,2287666510258040504352),(1465,2287666510258040471572),(1466,1148555905367113890),(1467,549498531724263456),(1468,26297162157928486757777430),(1469,9076770979996205965513),(1470,24181209932205710035435528),(1471,70730573144651400432124101),(1472,1108005919353659542),(1473,1261090910939324424),(1474,1531279404348096585),(1475,810733700538114069),(1477,1711554781082255380),(1478,4685909891720541683732),(1479,8191210155471317213334),(1480,10330361346455935041553),(1481,12101392913613734617113),(1482,8412616116498780954676),(1483,5704687641),(1484,945824577910286286126261583916),(1485,4686022487209387999264),(1486,208915397189701),(1487,846777897297813668),(1488,881516073602662532766835056708),(1489,9076766462650938220725),(1490,810740297608003609),(1491,136901278285876),(1492,9408839397120100843670),(1493,549485889286799380),(1494,226506643775508),(1495,14021128836867009577020),(1496,3579028678406715244576),(1497,9224371956933029675165),(1498,1148538865957093533),(1499,2531609),(1500,32644723813294625893433412),(1501,86321394712712),(1502,1337624621243465764),(1503,1121499673590669445),(1504,7379454324941129851014),(1505,828761849185280148),(1506,15975263202941212065817),(1507,1481701871268839432),(1508,846771848708595857),(1509,10330361346455935025169),(1510,1481731012152557588),(1511,31132127499066211769253910),(1512,756683907134595081),(1513,154487893917728),(1514,3579028655863706583048),(1515,1445673074249859080),(1516,1121500773102297238),(1517,1720444882952634419),(1519,18740379517029239962648584),(1521,1265558230038773780),(1522,1860056473280561214),(1523,1265559329550417942),(1524,1585320401456832537),(1525,140204511576247),(1526,3136315805293932101652),(1527,140204243116222),(1528,25502367773),(1529,16020111946448387969286152),(1530,10330505461644010881029),(1531,1396146124611698710),(1532,136900472979496),(1533,1540278906014556182),(1534,10330505466592283009046),(1535,69823015346208),(1536,27985395820),(1537,10330415389651463372805),(1538,10920927384338228887560),(1539,9076770979996205498463),(1540,779210707002597518),(1541,25501859891),(1542,235299515310100),(1543,89464237222577360865640473),(1544,9371909852130196578344),(1545,9224480046622218576019),(1546,7748434238013413949587),(1548,176478126473248),(1549,436893148481191968),(1550,707149263868641413),(1551,136903425425480),(1552,8117553784115428565140),(1553,7969822190145161576469),(1554,69824693051421),(1555,8191327264458348617881),(1556,103915929829531),(1557,113260906021007),(1558,8191075030989150511246),(1559,1031424932129874068),(1560,1441184868859117585),(1561,2287643989510319243286),(1562,1121518367436087446),(1563,139654687866976),(1564,3984951630218375274556),(1565,972895731307806868),(1566,175925081907225),(1567,3137895),(1568,1121500773102272665),(1569,549486988999696413),(1570,10920801280799883444249),(1571,15237506057473788264470),(1572,1531271707766267929),(1573,96218006036616),(1574,7969916788280344584325),(1575,196271013724220),(1576,59488125434957518210386168877912178758),(1577,175926021627936),(1578,423386199433068564),(1579,13134545706772720951337),(1580,279245718563225617),(1581,69823657410009289765077124),(1582,9076694401758298259591),(1583,66497856833789775383339156),(1584,314470321470415540720478142508),(1585,15237474527328594370598),(1586,569516195697485668369336287366),(1587,56493954600969034386773374402056871957),(1588,65288783476258500376731781),(1590,752189108433027207),(1591,1108012517094113351),(1592,549494684440174633),(1593,571993588077150685763036659862),(1594,7969822190145161576581),(1595,9224227824150620029085),(1596,972888033719287877),(1597,9076811516241478590614),(1598,846777897163235461),(1599,7969952822025031950489),(1600,968391031027835033),(1601,8302021240249378193558),(1602,12101424440460393652241),(1603,8523224525002509566087),(1604,255041945254959779763485720598),(1605,8191210148874247389329),(1606,87970662121607),(1607,103915594285212),(1608,8449437547608159715461),(1609,9076626847213997645974),(1610,1612349146651205670),(1611,8523251547150365401238),(1612,828762946816958503),(1613,16644841598),(1614,8191183131675536392342),(1615,631420148985217473379543826582),(1616,66497856797758229383905413),(1617,13208332683068834390054),(1618,136349105922089),(1619,122059683840145),(1620,954848893111279751),(1621,815235655193903188),(1622,7969952822021810364549),(1623,7969822202790015082644),(1624,210015244632126),(1625,100066027610166),(1626,126454307012669),(1627,109961632350269),(1628,140200014946457),(1629,125355601207437),(1630,824258248953725061),(1631,14647012062339038109700),(1632,1270064574820999191),(1633,10330320812410021150725),(1634,13208364209366676987945),(1635,9408965480865357799581),(1636,1072075116632156291904443719688),(1637,1720444884026376251),(1638,118209647976595),(1639,25994340335139282386731012),(1640,15975263196342934249477),(1641,4746648413806832134428326526255252),(1642,950360688592978068),(1643,4686022494356415168544),(1644,210015244632158),(1645,1148536114828992693),(1646,210562987048992),(1647,572010485097414688),(1648,96218006036620),(1649,1396149973036482579),(1650,1396149973036507155),(1651,38386973832974676936359956),(1652,9408956492909435797708),(1653,38387453520385336395939878),(1654,1616818657256849416),(1655,887303695062114436),(1656,240182433026473063270815244296),(1657,13208332681418425950249),(1658,12101519016052702380037),(1659,8117540287063797440669),(1660,8117540287063797440645),(1661,136354408882380),(1662,14942159953224739758086),(1663,720662261773959301),(1664,1396183508611162150),(1665,1144034165945630846),(1666,11437229051169969717255),(1667,12581008259530182959129),(1668,905311496568971397),(1669,110511657197703),(1670,31133566403654604560826376),(1671,4624934147632914851794182187778205),(1672,3113067),(1673,8117535783463566090397),(1674,579420320474669516182225436829),(1675,972895730905170070),(1676,25501859899),(1677,1148555358832877758),(1678,1117003219043762321),(1679,9150580475938649784477),(1680,549711270910478341008260219022),(1681,136353871487108),(1682,1720444884831576111),(1683,7969952817077363548293),(1684,1261089811427696648),(1685,1396163716931960851),(1686,10920657160112907026437),(1687,9076770979996205891767),(1688,14094708658021262041135),(1689,9076798001594171465878),(1690,1720480069539577939),(1691,1603336999258398793),(1692,195720251220004),(1693,707144865620787336),(1694,15385134053259932745778),(1695,9187293753571996409881),(1696,1711543784288133152),(1697,208913987674157),(1698,3113019),(1699,8265136754348713410696),(1700,1612345298024325127),(1701,1612345298225864751),(1702,10330559509787811454981),(1703,841831266974903526344485814276),(1704,108211847827261846859669536),(1705,1396170314471628822),(1706,1396220891536703526),(1707,1603340847884836932),(1708,9076766462650871070886),(1709,968378385771675814),(1710,210015244607582),(1711,210015244501051),(1712,1612345298225651719),(1713,990910129817288852),(1714,12101424440460527869977),(1715,115465402853049207104331808),(1716,175930383753248),(1717,119688342092277903713206338),(1718,207993875794555024665588318212),(1719,108312969494662),(1720,10330505466592283009044),(1721,14021164873360542892076),(1722,10920927381589449711621),(1723,208915397386317),(1724,1391629878721429524),(1725,1265537886321950728),(1726,572010485298741280),(1727,14508622630536774728974344),(1728,115465402853036562720612384),(1729,1720480069539807326),(1730,972895730300797023),(1731,193520556695584),(1732,32946918275626545650696196),(1733,67707889651730002742575252),(1734,113810192081036),(1735,1396172513025081391),(1736,269902968788186869195566759980),(1737,33551602663459632861003820),(1738,69288483996729366406633391283043975174),(1739,1819512527466668073),(1740,16711139435),(1741,981902380337037398),(1742,238052790722592),(1743,3456759802610970293228846808983953707041439748),(1745,1400689311288770615),(1746,1612345298024800335),(1747,1765480330611507246),(1748,10330505461644010897425),(1749,1117003219043762192),(1750,1878068120527716429),(1751,87970662170757),(1752,1441184869127495697),(1753,74355948497810652570968233),(1754,1148538315999994054),(1755,229253879136276),(1757,1531279404347629573),(1758,1148553159809417339),(1759,14020674049179068645436),(1760,208915397443637),(1761,41210611658986026595257867047145750676),(1762,12986944728737324933137),(1763,65289410679069454651039877),(1764,756688860172288040),(1765,334876068736615116461166612390952561721492),(1766,1540298698834763798),(1767,7969961830873688367239),(1768,74357129233564152391721113),(1769,25703735356),(1770,69825297104956),(1771,572008833883742237),(1772,436900846471970848),(1773,65288783476248604302254213),(1774,65289927250955564112724121),(1775,4990042280206309504225034221305990),(1776,609136020532996765652469596294),(1777,75264118746180302954217619),(1778,6198795142532256833576),(1779,7969822190145161461895),(1780,972878684850626695),(1781,6198795142531518595112),(1782,7969822186296534294537),(1783,108313439436965),(1784,7969822190145161560199),(1785,3579091736497408442390),(1786,7969961814928219381908),(1787,68916630855267512113897604),(1788,68915560935102388437680260),(1789,779210707002597512),(1790,990912328840544404),(1791,6198813158030546354216),(1792,1121496924476006553),(1793,31133566520765790011670601),(1794,4685936918815998386249),(1795,31133308234822460369240102),(1796,55616491367525793297211525),(1797,788217905451991176),(1798,824251100920053800),(1799,9076770979996407218326),(1800,6678478045741919027240),(1801,7859128219301800099880),(1802,609136019573626447386241253544),(1803,855785096552300583),(1804,10810269458237556883522),(1805,1544791303614152742),(1806,8301958157414907936913),(1807,31133566480230643780583444),(1808,1013430876867567764),(1809,1616862093402554430),(1810,8449437547608159789189),(1811,10773348927599706152964),(1812,1531279404348022804),(1813,208928684482592),(1814,12617964804669589348377),(1815,1387141674270367764),(1816,990910679573217413),(1817,571990141716111385),(1818,1585320400517308441),(1819,421967749342159458715783104809592705564676),(1820,65289853418943272866545817),(1821,1261061223655587860),(1822,16710893635),(1823,12655038445049581330454),(1824,616563660990074482535658275016),(1825,572016532814282784),(1826,1585336894333050909),(1827,59485042142221567771490256506192969732),(1828,8302025742199402438809),(1829,8117540287063193264261),(1830,1148555359436914878),(1831,8301967182757513920662),(1832,8449455562006065258644),(1833,140202162692249),(1834,25502408733),(1835,3578997150457994027016),(1836,8523368657784919343254),(1837,9076798003793396162710),(1838,8449599694789078581381),(1839,1603336997177827369),(1840,8523224525002509721750),(1841,65289927187903518518485139),(1842,9076770979996205965462),(1843,45640750174646680762785830),(1844,7969898747490334834833),(1845,9187325324955051303060),(1846,1400686560898859058),(1847,972894631594926228),(1848,2287666511357552099350),(1849,1441185968370745361),(1850,210015244501047),(1851,9076626847212990808211),(1852,13245091046183726817305),(1853,8302007727800557535380),(1854,7859141737249454194841),(1855,9187437916045448609949),(1856,9076798002144061571207),(1857,572017632325910560),(1858,8191327264457945718919),(1859,999917878962151559),(1860,1121518367436087431),(1861,9076838537839242788999),(1862,9076770979996205637767),(1863,188574767759415),(1864,1720444883154165815),(1865,15089819494550180372486),(1866,999887088273317903),(1867,6789122479188067025031),(1868,990910679572709523),(1869,1013430876934627488),(1870,1013431976446238877),(1871,1396185707164614678),(1872,9076798003793396162695),(1873,959366236768223379),(1874,2695489),(1875,215421516141055859897210675204),(1876,38387453493361538668937248),(1877,15237433991081979469849),(1878,65289410679070554162667655),(1879,68010047175511386971357332),(1880,7932955736241568268438),(1881,8302007711854148894868),(1882,7969880750134456926341),(1883,65289927187904617560219783),(1884,77078097798434203052261526),(1885,7969700589106596216967),(1886,208915732537373),(1887,25502367789),(1888,208915396993069),(1889,41210611658986026705897795244264685713),(1890,8302034750497363517593),(1891,119311306506264),(1892,229251731570733),(1893,999917878961823879),(1894,999917878961578119),(1895,2576128491667288936085707345477676),(1896,549492487161643037),(1897,1022438075987951764),(1898,1121532109115932726),(1899,1121515609998917656),(1900,1116979029519540358),(1901,262463237744553761983627837444),(1902,17614096561584327188257083268694155310),(1903,51177306242105847302383458256748167174),(1904,614083548268970816252791685136),(1905,29319808824936074953621524),(1906,136905774579814),(1907,1008926177124515936),(1908,262470492037476332790507159556),(1909,122113314174699270299787296),(1910,12101501009351378804804),(1911,124833028351988749761298454),(1912,999917878961954963),(1913,11363649242107862130708),(1914,47834460495901),(1915,9076622342514455814294),(1916,4503229787095005882048728666259588),(1917,163423802254450953630540414980),(1918,119687567288493311217205314),(1919,8449433044008532385925),(1920,631424986976121903157949595810),(1921,17614096571487847391846150224063021060),(1922,990909029500002437),(1923,8117526774614708363397),(1924,11437373172956055117849),(1925,13134536681430517702697),(1926,10920927384338698674184),(1928,11437445230550093045801),(1929,63473212966837899439544735333379162156),(1930,1950072384023330824),(1931,12617996332616565317651),(1933,10773132750418941878293),(1935,1842030525804879918),(1936,124826276812127629019258942),(1937,97020982960991158001016894),(1938,169878707732528),(1939,27985436732),(1940,21542985788),(1941,69823149604912),(1942,56221839829148782371831961),(1943,2150190453584401461496005454520324),(1944,29319144629539087008972825),(1945,262470492037476332793393266734),(1946,32039854985043497655443502),(1947,107598198429891477224464425),(1948,1441205211233648665),(1949,130881457447797740938911782),(1950,999917878962077849),(1951,1724168240718031684000146964660228),(1952,1035941177416278183),(1953,572010484828962848),(1954,15237474523479968129046),(1955,572010484828962841),(1956,186922815889476),(1957,554663032026972182470398083225)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751764,get4 s2751764 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751764 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e2613b844b0c25 0x1df25eec4f90bed 0xcdc03c806f0de2 0x305e1fc8cca97c3) (w 0x31ae3b982a30f11 0x1bf2665c50f0f11 0x1b2a6d0c16d02e2 0x278a6dcc6b907a6)) (q (w 0x8f46294f0f873a 0xffc1fc87769e33 0x3d3661582289e3b 0x14da7a7c5071b59) (w 0x22c75d4f51806e 0x3d5633886269ea7 0x1e227abc4c90da1 0xfdc3b94f5982ee))) (q (q (w 0x107c1648b489eb7 0xc7419186268593 0xefc00387308c4f 0x1cc61a78c14800f) (w 0x2e1452cc44314b1 0x39ce11f8e729ebb 0x23c27afc05d0445 0x4e43c448f18ac6)) (q (w 0xbc617889d09ec3 0x274603681710351 0x150a0f3c1e7083d 0x3d8e6d086fd08f2) (w 0x8a402d83270585 0x3d961238a9f0822 0x23527b3c4490a41 0x3d927b4c8bd153e)))) (q (q (q (w 0x13a466c4f658bb2 0x21a7b5c5c70a7e 0x198c36540878472 0xb5c18b82b09edb) (w 0x1b40d44f6f85a6 0x3dce02882d29ee3 0xb527bac3fd0db1 0x107a713c2d31c4e)) (q (w 0xf641b14f77863a 0xd8a7bdc2751ef3 0x21a7bec3d704f2 0xf7c7b640878096) (w 0x2b161cf8ac49edb 0x2b12696c0211a59 0xf5c1b14ac5868e 0x4e479f4f7f84da))) (q (q (w 0xc1416b4f3f85b2 0x1cb616c872c9f03 0x1b6a7c1c0d100c9 0xe6a7c2c6bd076e) (w 0xf4c49f4f878d42 0x3e26080872c927f 0x1d841584f8b809e 0x1d8623684710962)) (q (w 0x1b427c6c321019d 0x16c1614f8f899a 0x3dce0258f729f23 0x150c026804705a5) (w 0x9941c94f739ee6 0xf8c1b14f9384ce 0x1c425043e384da 0xa943164f9588e6))))) (q (q (q (q (w 0x338e0ba8ce29f2f 0xbea7ccc2a508f5 0xbc442342fb85e2 0x2d4e1788b52908f) (w 0x10221f4c2f107d1 0xbc464f440985e2 0x230617888c0993f 0x52007c2f1001d)) (q (w 0xbc400c401585e2 0x334e1788cd28033 0x34525bfc2f116fd 0xbc441c4d1585e2) (w 0xca617883289073 0x2102178c2f11e01 0xc2433348418682 0x210635c88409e03))) (q (q (w 0x210a70bce1705a5 0x65c1c84f9b801e 0x3e7e1fd87769f3b 0x3e8627384e10939) (w 0x3e6a7d1ca431685 0x7027cdc019002a 0x643fd4fa582d2 0x18043084fa7801e)) (q (w 0x3eae20982fa9f53 0x61406e83c50451 0x3ebe05b80429f5b 0xd6a7d8c3db0da1) (w 0xf5c3bb4fb38cea 0xf8445c43cd879a 0x3ece7d986cc9f6b 0x150a7dbc23910e1)))) (q (q (q (w 0x98c1b84fb988e6 0x18043094fbb84ce 0x224409b88989f7b 0x4c44544b87970e) (w 0x3f0620986e09f7f 0x5dc7dc4fc38d3a 0x90c12588c89f73 0x90c12488709f8b)) (q (w 0x3f2612188da9f8f 0xb7a7e5c2431171 0x1541c984090506 0x10241f48a909f9b) (w 0x15d40e14a91881e 0x1a40d54fcf814a 0x3f4e3a9827e9fa3 0xbea7eac5750bf9))) (q (q (w 0x10127ebc40d080e 0x35453b44058506 0x3f6e0e883289fb3 0x20ea6a5cd4b0845) (w 0x3f76448814902b6 0xd6a3cec6b70f39 0x3e9a7efc3d704f2 0xd1c7304fa7802a)) (q (w 0x371c6f88dea9fc3 0xc741574deb8382 0x17c27f1cd2b19c6 0x3e727f2c5c10346) (w 0xfd41144fe7856e 0x2ac67eb8ab09fd3 0x3f6a74bc0911d2d 0x15d47564fdb82fe)))))) (q (q (q (q (q (w 0x3c0e2228f029fd7 0x3fb60c88197107d 0x3fbe090812f0df9 0x3d9a7edc0171fb5) (w 0x3f140de4ff194ba 0xd6a7f9c11b026e 0x2e3c17d4ff5860e 0x349420f4b8f9fae)) (q (w 0x11c44fc853e9a4b 0x2bfe1f48afe93f3 0x32740e085771282 0x270a7fbc251030e) (w 0xf846178ae50c16 0x15dc2b988d31282 0x61c7594ff98342 0x227e1a3889e9d67))) (q (q (w 0x24227fccff91d65 0x3fee13188dd165e 0x3fde7fd8ff71ff1 0x1a6c7fcc18716a5) (w 0x3fec7fb89b9126e 0xfa47eb8db29fef 0xd1c34d836f1786 0x65c0c8897a9b67)) (q (w 0x29ec7eb89e29ffb 0x32741f483750506 0x3ffe48a8db31ffa 0x40065a18a531945) (w 0x3ffc801c6e91281 0x46c7fd85b9048e 0x234c09588b0a00b 0x1ff48008816a00f)))) (q (q (q (w 0x64414d82b90ffe 0x19441448169032e 0x1a6c5978b53113e 0x40145c38c2f200e) (w 0x16e42e08ff71ff6 0x232244fc5070236 0x24dc4538db30256 0x141c7fb889f1372)) (q (w 0x17042dc811b1ff6 0xe4c1598afe913f 0xd1c4eb86a11522 0x2d0a57fc6e91523) (w 0x15dc0e04a5394a6 0x36cc5484ff784a2 0x40165d389409b67 0x401a6d9cffb1b66))) (q (q (w 0x22ca804c9d71972 0x2d4c56788d50256 0x1b8c805c11b06ee 0x402434d8b2f0512) (w 0x227c6d990050236 0x3ffa44fc11b1ff6 0xfa410e4db3848e 0xfa210ecc9313c6)) (q (w 0x87453d8bc31562 0x175c2e788570b56 0x91c48a8db31ffa 0x365210ec3471ff6) (w 0x19ac405810107a2 0x3a0c2f88a49166e 0x106423c86b50a0e 0x8f446d88b09563))))) (q (q (q (q (w 0x3f844e58ab1045a 0x8744dc89151ffa 0x227c08d85390a3e 0x17ec0e148db92f2) (w 0x110c4fc8067037a 0x3f844e58fcf131e 0x30bc4e18507030e 0x29247c58b108bf7)) (q (w 0x17ec6e189b9045a 0x401c0958135030e 0x14e428f88db11a6 0x46c44f83770a0e) (w 0xd1c3e8836e826b 0x5a44f487f11402 0x46c34d8ffb16a6 0x400c09ac89f026a))) (q (q (w 0x8f41d788988bf7 0x24ec4828ab1045a 0x18fc20c892d0236 0x203c7f289e8875f) (w 0xebc49b47d196ae 0x4d44a0889f0bf6 0x26ec11e8a48826b 0x103c5678aff1166)) (q (w 0xacc649839302d2 0x2cbc1b7828907d2 0xddc2838a910d36 0x21cc64f43af868e) (w 0x1a4c08a84368bf7 0x22741c982b90c0e 0x402c45b8c9f0812 0x1a6c5978bc30512)))) (q (q (q (w 0xd1c61783af2012 0x227c09a90050236 0x3f2208ac11b1ff6 0x14e428f8187043a) (w 0xffc1fc8f32826b 0x3b8c6738b37140e 0x106411e89cb08ee 0x3ff44dc8fe10b82)) (q (w 0x4d4458821d122a 0x141c61789c30d6a 0x101209ac979022a 0xe442068fd707d2) (w 0x56c4bd82b71ffa 0x4d648481350292 0x87635a83e11755 0x4d428383af91a6))) (q (q (w 0x3f341cb4135822a 0x5240ad897b056e 0x1a8448483471522 0x3ff2202c13513ae) (w 0x227e1a38a5b197a 0x2adc2dc885d1b7d 0x141c1e5852318aa 0x42c0b2841112de)) (q (w 0x1a841a3851f02d2 0x101465c889f14b6 0xd1c08a813513ae 0x4d6374883e822b) (w 0x42c004818b02c9 0x456326811482cb 0x10640c5c6e9126d 0x250431f8651120a))))))) (q (q (q (q (q (q (w 0x4544a08ba7022a 0xe941ce8940822b 0x272a08ac115080b 0xb7c14d82b52002) (w 0xa244f2809b07d2 0x24240bf818512f6 0x9645a142b582d2 0x110c283863b1396)) (q (w 0x18fe4c7816904b3 0x227e1f0860b15c9 0x236e0bf818512f5 0x24562e08e8f13d1) (w 0xdc231fc64f0c7d 0x26c4bd834b05ba 0xb760a88e97037a 0x9624fcc5a310ad))) (q (q (w 0x263c16e88b102e6 0x9664ac864f048e 0x5cc45881511f91 0x147c12c89b9122a) (w 0x18fc08a89590a72 0x203c72289b884b3 0x401c4c7885d1f9e 0x87444f86cd0236)) (q (w 0x141c12c88d307c2 0x263a12cc63f0d6a 0x2dd466342b5856a 0x96464d42dd85f6) (w 0xa7e14f85f684b3 0x263c15a88b1047a 0x141c0b4854302d2 0x1e3c40587f10e72)))) (q (q (q (w 0x38b215ac98f0886 0xa7e0b9823d053e 0x3b8431fc23f04b5 0x1fc440582b5053e) (w 0x15ec221878f0e72 0x2564283851f131e 0xa7e4dc81e30a72 0xa7a15ace1b1c59)) (q (w 0xa7e08a82590c9e 0x18ec1fd8d4b1395 0x32c1ea85bb1512 0x202c413885d1dda) (w 0x198c33087a70f8a 0x2e1461c878f156e 0xf8411b85070886 0x2a461548a88913f))) (q (q (w 0x26e444f864f131d 0xa7c3f988d304b2 0x215a12cc11512b2 0x177c42b429f8bae) (w 0x141c7d18b84913f 0x2b3e3f88b429563 0x96612c86451385 0x1b3257fc17f1029)) (q (w 0x2eae1e5860b8c16 0xdd212cc64d04b1 0x3bf2617c15107d2 0x2adc5c24cc78f12) (w 0x352e374898499cf 0xe0a6cacfef0961 0x21c7164db38f26 0x1cfc5ab81a70352))))) (q (q (q (q (w 0x3c543fc408782e6 0x11e415583889b7f 0x370e1ff89e68713 0x1bf4043879919c9) (w 0x391637189cc810f 0x3d8c23c82ab1c35 0x3a5e23b88549d1f 0x2e9a770c18b1281)) (q (w 0x24ac4a08ee10206 0x3c5612c8931022a 0x3e2e2d185ab0031 0x2502553caa70a41) (w 0x96678a82590ca2 0x5cc4a08915174d 0x3a3e3008e8e9e2b 0x5cc7d1cab1131d))) (q (q (w 0x21047894fc99162 0x1f8c33186611442 0x1ad43008521154e 0x1c547f780869e27) (w 0x3c4c224844b0962 0x17142e38fc9092a 0xff40b9838912ce 0x293c3f985071162)) (q (w 0xeac08a8959058e 0x1847af408784b2 0x259e31d89ca8e2b 0x270c04382590756) (w 0x26e2043c2590756 0xeac4eb8f138dce 0x3ee2043c259010e 0x290e2838b851486)))) (q (q (q (w 0x12c43c48e8f12cd 0x85c4e187f31dfa 0x16fc5f6812f0242 0x25640b985071492) (w 0xb1c52788b1047a 0x21c08a82590756 0x1e4c6a98aa692cf 0x259c40d86610892)) (q (w 0x293c45881730a0e 0x270c08a8959058e 0x36c24b3c2590756 0x1b443ed885f0f5e) (w 0xf7c3318a4316ca 0x85c77e8a890f12 0x16fc5f6812f0242 0x8f40b985071492))) (q (q (w 0x354e42e86c89487 0x14845538ab70ce2 0x290a747c6610892 0x1fcc4b383f707f6) (w 0x21c747811512b2 0x293c1d588b11386 0x21e28382c704b2 0x21a3f3c7e70355)) (q (w 0x259e77080878c8a 0x2262521c7c90945 0xb1c12c8a4f1e2a 0x259c08a80871256) (w 0x4560a2897a810f 0x227a12cc5ab13f1 0x110c553489f8bce 0x39d45908b6c92cf)))))) (q (q (q (q (q (w 0x34924fcc5c708da 0x21747d84aa787fe 0x7444bd4b21956e 0x2bfe0c28afe96db) (w 0x27a2692c23f0a01 0x3a3e2e08ae516aa 0x3b862fb8a61084d 0x10d278ace231929)) (q (w 0x141c7014f5f98ba 0x3f2629e862a9c07 0x3a424eac9d50ccd 0x1082511cae51446) (w 0x7541034fcd97ae 0x3f862088c409f9f 0x3f9623c84771dd1 0x3ea7fdc0230941))) (q (q (w 0xfec1574fff81ae 0xaac23c8b78855f 0xfdc1fd8edaa007 0x402e19d8e9ea013) (w 0x23527cfc3f71f3d 0x5dc801500d826e 0x123602e848ca007 0x26f2642c4ff1909)) (q (w 0x2e42807c6370c82 0x8ec5e54b918476 0x404e33c8aaaa023 0x213a781c42b1e05) (w 0x171425843e387c6 0x225c2bc8916a02b 0x406606d82faa02f 0x113280dc09312f5)))) (q (q (q (w 0x27c43b4882b1712 0x9d430087930f2e 0x173c519501d8676 0xd8a80fc2290442) (w 0x32442b5021976e 0x408e104820d03aa 0x3c4280dc09d2035 0x2f6a80ec3fd203a)) (q (w 0x2be4210902594e2 0x8c4464502787fa 0x1b5c1fc8c60a053 0x28846c1502b8db6) (w 0x102e2058faa9b07 0x8a254cc4711531 0x3f5c4234fab9fae 0x40b627b85f4908f))) (q (q (w 0xe9c817c1870389 0x32be1d38caea063 0x3dce3b287f11ee5 0x3e9a819ccaf129d) (w 0x1b40d550358bbe 0x40e619e8a88a06f 0x105604182310829 0x2dca81dc26d06b5)) (q (w 0x3c941ae5025a04a 0x25ea792c33b07fa 0xec677503d8116 0x2ea62ed8ba899df) (w 0x3bfa613c55b184d 0x61c57f4eff868e 0x26de12389b695ff 0x25fa7eac2551fa9))))) (q (q (q (q (w 0xb6409d497f885e 0x113e215844e8277 0x3902178c6a105e1 0x1a9c5614e418ab2) (w 0x3bee16c8efa9587 0x3cfa16ec3e905b9 0x3eec5a94f3f8262 0x2cf62158b3c9f77)) (q (w 0x3eb2599c6851665 0x10b47f24fad8022 0xe260bb83889fcb 0x3b8a194c2430651) (w 0x147f14ee38a1a 0x113613a844c9fc7 0x2e623b0c4730ec1 0x110c1654b999aba))) (q (q (w 0x3eb625d8fac8597 0x1d827edc1431fb5 0x1ba44a74761885a 0x8e403f81aca07f) (w 0x264432389c4a083 0x2af43b4844ca087 0x411e05b8ffca08b 0x412633f868b0735)) (q (w 0x2e3a14fc5cf053d 0x452645cfd71916 0x92c7598c751d5a 0x4562ba839f030e) (w 0x3ab63f68f3b0fc5 0x297a79dc8490c55 0x8c40d3504b8a0e 0x2b4e5698736a09b)))) (q (q (q (w 0x1082827c1d50449 0xec2345025a04a 0x8dc11e8890a0a3 0xad433c8b78a0a7) (w 0x8e43f342b582e6 0xa9480047e780fa 0x415e4258764a0ab 0x3f020f3c1e70849)) (q (w 0x2f0c2fd4fc18bce 0x24241cf83471dfe 0x416604a81be8bf7 0x322282dc795070d) (w 0x4dc45e4c89854a 0x417e09b88caa0bb 0x1fd43b6882b0771 0x11e439643b98ff2))) (q (q (w 0x1f462e087d0a0c3 0xe6a831c1971009 0x9d45f950659fae 0x283c0d34bf38106) (w 0x5b46bc835e941f 0x5b45074d79867e 0x145c60a4a0f8a1e 0xd8c13d884ca0cf)) (q (w 0x3c74210427b9efa 0x27764ee81a6a0d3 0xe5a835c03d0a6d 0x211c836c26704ca) (w 0x85407a48478d4a 0x41c606b8228a0df 0x28cc11050738bae 0x2f5e0338bd69467)))))))) (q (q (q (q (q (q (q (w 0x41ba521ca430e79 0x1dda837c0b7048e 0x3ce21e7c3cf07ba 0xcf41ae5075865e) (w 0x41e60a58842a0ef 0x109a83dc14b12f5 0xf5e1eb836305fe 0x10ca83ec33505ad)) (q (w 0x116c26180150032 0x10dc29a507f88c2 0x540078b7f0032 0x10bc29f4b7f8986) (w 0x11cc4f95081885a 0x5c481b508380de 0x420e0b89082a06f 0x44613a826d0221))) (q (q (w 0xb3a1acc35905ad 0x1e54564508584da 0x17041fe900b1c7e 0x2b2611c8da88f2b) (w 0x109c21083f91b2d 0x1fcc19d8110a10f 0x2b1c00c411186ee 0x1ebc3b38358a113)) (q (w 0xec01b80f486b3 0x1bb4392813ca117 0x143c78b472585b2 0x423633d835a9e2f) (w 0x341280fc0d1203d 0x23a41b14d0582ee 0x4cc37c48e99096 0x424619d86a8a11f)))) (q (q (q (w 0x424e0d38bb71c5d 0x2a844fb8a1506b9 0x42560d387390e6e 0x8a284bc6770a7d) (w 0x3547ff8221160a 0x42660b98b90960b 0x426e446807f131d 0xe4c1ca829b1ccd)) (q (w 0x290e52181ac9ccf 0x301276ac69b1da9 0x6b2412cca3104a 0xf640949021a042) (w 0x2f1e5e384a2a13b 0x2de41c286771e75 0xad615a867b16f3 0x184a79dc2a51945))) (q (q (w 0x424a84fc277088e 0x5cc15a50a182e6 0xad2851c2a5056b 0x58a15ac2a508e2) (w 0xfcc78450a58216 0x8c413a909c87e7 0x429e26184369e13 0x3bf2854c67b1685)) (q (w 0x1dc2855c5f109f2 0xbac01850ad89f2 0x42c61e78eeaa15f 0xfec859c32d0849) (w 0x210a858d0b1216b 0x41f285bc0950116 0x35c018507d8102 0x42ce1ff90b2a173))))) (q (q (q (q (w 0xc607c83110061 0x237285dc2331415 0xe7c7fc46bb8d76 0x342c3fd50bd82b2) (w 0x3432685c2451a12 0x6f203ac27700ea 0x1dc6d050bf8116 0x330e03b8cc2a183)) (q (w 0x17d2861c0771805 0x23d651089f711ea 0x109a857c0d5215d 0x1eca1eec3dd0662) (w 0x2543ff47b38dda 0x431e1cf8fbaa18b 0x3d62864c0290e49 0x1243c44f5982ea))) (q (q (w 0x195c4ba89c6a197 0x1dc418f8da6a19b 0x369e86689751946 0x128c24e802508a1) (w 0x4b408f86fca19b 0x418e0c89062a19f 0x1b62868c4711725 0xfe415050d38cd6)) (q (w 0x435e0a98530a1ab 0xf3a86cc1732015 0x14545da50db99fa 0x43763a688b2976b) (w 0x33d286fc1970735 0x143c5064cf580f2 0x11c43018e46941b 0x311c1bf862c9c8f)))) (q (q (q (w 0x294c315462d957a 0x33f45fa86f894a7 0xbe13b802e97eb 0x1c92623c2bf21bd) (w 0x2af472341018202 0x1e440490df93ee 0x11c459485f500de 0xcdc382877aa1c3)) (q (w 0x438e2868b108ef7 0x5cc3818e3f1b99 0x8fc4384dcd8b82 0x298c3544e3f846e) (w 0x298e11b83d9084e 0x439649483fd1221 0x2aaa873c5970b5d 0x9d422186bf0cf6))) (q (q (w 0x36666cc89ce9557 0x34e440f885b1b81 0x34e632d865504ea 0x123a874cf410721) (w 0x16e436e50eb8c96 0x2b0e1c88ac307ea 0x3a34276862f21d5 0xe54348854d0a9e)) (q (w 0x15941d3818f0d4e 0x1f84221899aa1d7 0x31cc4df898b0a26 0x33ac4e386350c7a) (w 0x1b7443289f10cb2 0x15941d3818f0cae 0x43ac1c683f50536 0x271c7118628871b)))))) (q (q (q (q (q (w 0x16e42a5846b0c5e 0x196432b865b071a 0xfd414d8565031e 0x3004432438da1d6) (w 0xe9c2b2838d1586 0x63c32b865b0caa 0x273a1c6c955139e 0x66c63d46298dd2)) (q (w 0xfd40cd83948c5f 0x195c32d86d90cb3 0x5a45a946dd8d4e 0x18d432482c08fc3) (w 0x1a9c1d08c93072e 0x30fc36e4649868e 0xe5c4e3829b192a 0x66c35386571cc2))) (q (q (w 0x26fc0008923073a 0x2eb21cec3471352 0x1b744cd811b1442 0x19541d0864916a6) (w 0x273c1a386a71206 0x26a44da839d0336 0x2e5c4cd439d915a 0x24f42dc819b186a)) (q (w 0x196c32a8a048c93 0x19264e7823d0c92 0x22b431489b5073a 0x25544d48d99071a) (w 0xe761f38b36871b 0xd6a314c29d18d5 0xcec3b6870b0222 0x196e3718c368223)))) (q (q (q (w 0xe6a059c4d10165 0x138484b44d1831e 0x35c51646dd9b4a 0x266e11f85f49207) (w 0x26fe2a785e3091d 0x100e20182a91e29 0x2b0e33f868518ed 0x9a613382690d25)) (q (w 0xb5a5d6c0630735 0x9d40418c05062e 0x30fe2218d56862f 0x982635c04d199d) (w 0x1a3431842618d4e 0x31ce1f081ee8d1b 0x4bc0d680250a51 0x202c52e88130e82))) (q (q (w 0x2ed62d28bb498ef 0x32560d58021034d 0x8f419883df10f9 0xf7c1e88ece90fb) (w 0x6ac07485f499d7 0x5cc75587371012 0x325486581aa9b33 0x1db43a08ce5070e)) (q (w 0x16fc258866d1026 0xcbc3b987791b32 0x108421283df07a2 0x3ba26ccc173042e) (w 0x32540d5866d0092 0x203c67283870b7e 0x1eb44fe8eab0dea 0x85c6cc87a50f52))))) (q (q (q (q (w 0x35143b9404982e6 0x11c6a74d999c56 0x353e6dd81a7035a 0x28404e817f1089) (w 0x21fc0bf90c4908b 0x71c0e08df1108a 0x39861f2903a908b 0xfc2755c6911cdd)) (q (w 0xf041f84ee983b6 0x944bf4f1583fa 0x6b42948523008e 0xcbc3ed503b834e) (w 0x1f946a28f32a12f 0x57c71050c59402 0x1a1434885489c43 0x10d421b8548a197))) (q (q (w 0xf8453c836ea1d7 0x17a876c3530796 0x2f646558ecb0426 0xe9c1a3818f072e) (w 0x3b5c0c78b530d36 0x68434d88ef1326 0x23bc7fc4b53874e 0x2c32477c69b074e)) (q (w 0x2bc42e08c1f18c6 0xafc02f8999045a 0x32ac0b283970536 0xe9c34d88ef02a2) (w 0x2d4c3748995068e 0x23be1a38fe082cb 0x29e479088090195 0x61c6208fbb07ea)))) (q (q (q (w 0x28f41a383531332 0x26544d085c10342 0x5944778b530dd2 0x32aa0b2c69b074e) (w 0x61c1cb8fbb057e 0x1a6c1d38165068e 0x1c2c42f8ebc82cb 0x2c3627f8b2891df)) (q (w 0x2c62578c5c115e1 0x3c8258cc6b507b6 0x268458c8c631932 0x59449983a70dc6) (w 0x2bc431b8999030e 0x2bc63748995183e 0x31d40e28eb71005 0xcd45228ebc9633))) (q (q (w 0x9241218881118a 0x378c1ed8b19045a 0x2464371864b1342 0x18dc0c38933074e) (w 0x2bc476b899302ca 0x369a0b2c64d0342 0x2af469b8b430b12 0x1cdc27089f113ee)) (q (w 0x27cc0d58bc70e72 0x162623886010c3a 0x8f435a83db166d 0x8e461848818b82) (w 0x5a408d8fba95e3 0xfca58cc1ab035a 0x28c45a143f38676 0x1ce439b8aa113ee))))))) (q (q (q (q (q (q (w 0x14925a9c129209a 0x1aa260fcaab0cee 0x3cb264cc3db1216 0xbdc131826705da) (w 0x20541d38acc9957 0x2b36009800d002e 0x2b3232fc3fd0cbd 0x3400b8815031e)) (q (w 0x9d432f4acd8026 0x19343fe87fb0cbf 0x4c00680170c82 0x18dc47f4ecb87b6) (w 0xeb46554ecb9d96 0x243476588dd1957 0x3cea566cacd0dc6 0x2362765cf111092))) (q (q (w 0x3cb61fe8ecb0c9a 0x1a6c1d38aff20d9 0x4c0068017102a 0x3cb432588ea95ff) (w 0x2b34479890d15fe 0x340098cab1086 0x2422475c6e3002e 0x242447588ff0c6e)) (q (w 0x23ac32088fa91d7 0x119244ac8951212 0x20042e448eba0fe 0x63c4df8c269003) (w 0x23ee2ad85130d4e 0x369447fc46f0939 0x2b367378464937f 0x1a57fc5ab0bf9)))) (q (q (q (w 0x32ae19d81250272 0x3ae26d2c4e71511 0x3ae6114869f09de 0x23c60e088f10761) (w 0x2a22796c1251ec1 0x142c2914f6189f2 0x38427782229ff3 0x1b8c40240e18a96)) (q (w 0xff46ac8814a0db 0x4c0068267002e 0xdca132c3f504ca 0x307a3dec8dd0f7a) (w 0x41143c54c1f8262 0x14da6acc33b0f0a 0x174c63d50458b52 0xdc40af83f0a1df))) (q (q (w 0x98c13382ed0d76 0x1ef2176c8dd05ee 0x99c1e583db07c2 0x2a7a131c2630026) (w 0x8e45e542678336 0x1aee2d48e2085ef 0x2aea3dec19b1915 0x154a55dc55f0312)) (q (w 0xf7c7cf4bcb8bca 0xcec1ed8e709c43 0x10d45138552a1e3 0x1be2879c539086e) (w 0x14ca87ac121025e 0x155429750f78ab2 0x43ee05e8204a1f3 0xb0a87ec5a90a5d))))) (q (q (q (q (w 0xc3462f4c9d993a 0x5cc8704c5f8c36 0x3d2a29dc6770a76 0x16a429a4f4b8ae2) (w 0x43fe2b59044a1c3 0x3eb62eb824b1f59 0x259a880c6730a85 0x10924b3c6730ce2)) (q (w 0x1b22881cd971f3e 0x554408496792ce 0x5641b75105828a 0x23960a888e4a20f) (w 0x442604a808b1021 0x2d72885c11f0de1 0x7ea5aec6010c4e 0x2804368510d811e))) (q (q (w 0xad44ad510f8f4e 0x444634d8a831dca 0x1f5673787d50a65 0x28047d9511386ea) (w 0x280460586a8a22b 0x8fc6184c0b9542 0x445655091149863 0x29744f88a590a41)) (q (w 0x1a44325911294b3 0x15c41d69107222f 0x256c82a8990a233 0xbcc4e68e150c96) (w 0x1a0c28289af0c6e 0x32040b48b5907e2 0x1040e182010a66 0x27146fc885118d2)))) (q (q (q (w 0xc344948571075a 0xd96320911906ca 0xc341b28def0a6d 0x24021b2c5712232) (w 0xd92566c571159a 0x250c4d0874d0c9a 0x38b467a8e4686cb 0x20844fb8abd0f96)) (q (w 0x1d3623886011032 0x1cdc2dd8abd1b4d 0x6ac4f984f509f2 0x391e238861d178e) (w 0x415603c806f21bd 0x275a86fc64d13ad 0x411446a51198c6e 0x26ec2b482311bde))) (q (q (w 0x41161b5830d047a 0xad472387e112b5 0x192c4e289910106 0x26ec4be890d0c82) (w 0x14cc3418513135e 0x1ba44948def1166 0xd9c1b588b3208a 0x44644e686ab061a)) (q (w 0x1acc5a8430d93ae 0x3f5c14786070d26 0x201446a889d07ea 0xdbc546815f0a56) (w 0x256c1a383a1177e 0x187423891112146 0x26bc2b489bb121a 0x24a42b689910ab2)))))) (q (q (q (q (q (w 0x14ae831839686d7 0x1f862df846d13e5 0x2732486c81317b9 0x22cc1b58e478c6e) (w 0x411615a899086d7 0x2fc2831d11706dd 0x391c15283850cea 0x1ce439b8a0113fa)) (q (w 0x46c0af81a711aa 0x275c4d0817320c6 0x3da5f8c9291286 0x14ac447805700b6) (w 0xfd43208cbb18b2 0xdbc402811b113a 0x256c34d8347177e 0x24a44598d3f17e2))) (q (q (w 0xc343568a8d06d6 0x275c4a1836521be 0xd94459823d1342 0xad4772430d93ae) (w 0xc3461b43659506 0x8c484e430d93ae 0x14ae1528bf686d7 0x153c61a84ed1a05)) (q (w 0x23540b485a50b5a 0x144c11e836b0356 0x1a6c04187391507 0x2fde1ed911497e3) (w 0x2644494826b17e2 0x1ba44dd88b30c96 0x9ac5fb4bf193ae 0x1e2485585f69977)))) (q (q (q (w 0x6ac601811f02e2 0x1ce4405823d035a 0x274c5f889af1976 0x2644494808312fa) (w 0x1ba44dd88b30c96 0x5cc4d74bf193ae 0x2fdc39c8a830356 0x2fc44ad8365047a)) (q (w 0x9ac32589910106 0x1ba44dd88b31252 0x104835436593ae 0x2fc632082989507) (w 0x275c1a983651506 0x2b3a1b2c9d70d56 0xf6c4c886aba22a 0x5a44d7864b1c8e))) (q (q (w 0x14cc0e185050a26 0x9ac0ab80350082 0x2b3e1a98bf10ae2 0x30c25b8c3db16e1) (w 0x2de25f8c4ff1832 0x2b3a5bcc2a508e2 0xd964eb83650d5a 0x2152356c3331f3d)) (q (w 0x6aa567c5bf09ea 0x2b4e03782ab15a6 0x43da5fbc51321ed 0xf62898041007a) (w 0x275c186864d06c9 0x13b483f40419342 0x144c62d854f0b22 0xf0c602430d8d46))))) (q (q (q (q (w 0x169400743658106 0x180435f43c38b5a 0x30660948f788d7f 0x1df40b88fd1066d) (w 0xc643bb87090df2 0xba265dc4270842 0x159c2fe4d038632 0x391e0e882069a7f)) (q (w 0x832772c2431fb5 0x1142614c2071852 0x8d42134451898e 0x9d435f4f7987c2) (w 0x3f462e68e5a8d7f 0x14c27edc5dd20fd 0xa9455f50638b4a 0x356255fc60118ae))) (q (q (w 0xcec3548abf088e 0x41ae0a990fe957f 0x42761d385710381 0x14c269fc5a91a7d) (w 0x113a851c517029a 0x4240368083099e 0x330c0d681ef0a52 0x1cfc3998ab7034e)) (q (w 0xbfc1b141098256 0x175477c444f8602 0x27ae4f582949df3 0x71c2988037128d) (w 0x9442d4906b1be2 0x42ae1968f38928f 0x16ca86fc1830a9d 0x3a87bc4b30976)))) (q (q (q (w 0x39ea41cc83908fe 0x374c73a4e7b88b6 0x68457a8dd3925e 0x44460a781bea1ff) (w 0x3de2711ce231989 0xb2c4985117a21e 0x243c31b864b1276 0x203c4104087810e)) (q (w 0xa946808e22a237 0x3406662882f0eda 0x2f4e27f8bd32081 0x316c0cc819321d5) (w 0x388e2828c0698b7 0x1f3e3b688290f9d 0x39e63008e790c55 0x1282317c6a70c5d))) (q (q (w 0x2f943f150eb88ea 0x44761a0862897cb 0x12044988b951725 0x1f3c433511f88d6) (w 0x4623e7c6d910da 0x1664349435186a2 0x43e085810f0a9a 0x165418681130d25)) (q (w 0x144c08785310a66 0x17da087c6050d46 0x2c087430d93ba 0x36d4750848e8017) (w 0x66c3538552821f 0x1e403787888b33 0x37463538dd093bb 0x62472d4ea18ac6))))))))) (q (q (q (q (q (q (q (q (w 0x12611e8048a243 0x448634c85652241 0x1a642ac85130a91 0x8f48908898a247) (w 0x17742f18f9aa24b 0x2cf60158b3ca24f 0x1482894c0c509b5 0x22c0fd512b887a)) (q (w 0x1294025847ca25b 0x9143de447d893a 0x170c27a85ee8f7b 0x4bc4bf8520a25f) (w 0x44ce7818520a263 0xe5a244c4891cb1 0x3966353834f032a 0x19a44ec8ccb0fa5))) (q (q (w 0x55c6564ccb8b82 0x3d460ab8f50995b 0x23aa89ace531285 0x2fdc7378591094e) (w 0x1644218147162a 0x30d4656854f1cca 0x156c28989410d32 0x198c54844a78312)) (q (w 0x355c69b8d450c56 0x20244f88a01157a 0x2ae2475c6011016 0x29e454e4a9182a6) (w 0xe4254ec51f1176 0x2b9449588531b06 0x18dc3258f411ba6 0x78c1f090ff0d6a)))) (q (q (q (w 0x39942dc9135153a 0x250434c8c350a9e 0x144c2ad84a70312 0x24dc2dc825c894f) (w 0x39ba12ec4a71132 0x243c89380831a52 0x97440987410c9a 0x24dc11e85131262)) (q (w 0x192c25388990dd2 0x2a760ae907884bb 0x1d543098b9304f9 0xf443b989f10f8e) (w 0xc24335880b101a 0x281466b85f1166e 0x2816300823d0d6a 0x24ac43b88eb04b5))) (q (q (w 0x28142de819b1a8e 0x25cc00e80370076 0x3e6c41c84dd1262 0x8f446e893d125a) (w 0x129c44c86e9126e 0x10ec737846b1272 0x96e28985310a66 0x1a4c22c81131085)) (q (w 0x96c25d85951c82 0x1a6428985330a62 0x3a2489186071276 0x390212dc25d186a) (w 0x429471890f70c96 0x3a2461a825b153a 0x1ba4253851304ba 0x30d4085843484b7))))) (q (q (q (q (w 0x243a12ed1231d12 0x190412d45958c9a 0x914497425b8c6e 0x24be12685fc91d7) (w 0x33641918f851e65 0x7ea502c6b50db6 0x16945d94a9d80b2 0x14bc01f859e9573)) (q (w 0x96e12d8940807f 0x36a25d9c5a51f9d 0x15644a04d298476 0x34407c425b84b6) (w 0x36a62308d629b07 0x1564718825d1629 0x94c2fe4f338a26 0x3f3e4ee87d29f0b))) (q (q (w 0x41e64a0825b174d 0xe7287fc3fd1ce5 0x28045d7439d8d6a 0x135c2314baf93e2) (w 0x54445051358076 0x442a89bc9311186 0x137c36e510b825a 0x23d62e088f48dbb)) (q (w 0x74c1cd8c2b0441 0x18746d34c2b869a 0x3b4611b8ed09b4f 0x111c2868d611995) (w 0x34dc30989d90a8a 0x219c4f88b1f1052 0x11c430085c110ca 0x111c7fd461391ce)))) (q (q (q (w 0x34dc026850d1996 0x328c4ec89750a8a 0x27c42e084710c26 0x20a43e38b1f10ca) (w 0x136a309c60110ce 0x2ba24bac45d0176 0xcb4174451d8a3a 0x311e3528c4695d3)) (q (w 0x1eda665c28f0c35 0x234a6b0c707026e 0x1c1e4cf89410e0e 0x3de23cec5090f39) (w 0x13245444f79866a 0x109c21086d10632 0x8ba7fdce2b1a8a 0x40dc3c4422f8252))) (q (q (w 0x28f44224cc39986 0x42fe0c290bea273 0x43ba89dc67b1f71 0x44c429450ef8d3e) (w 0x107c18286caa263 0x15dc818513d87be 0x169c42b513f8496 0xf8479551418b42)) (q (w 0x74c1134f2b87fa 0x2ce18580b2a287 0x4482185c5d50c5d 0x934839462f8bba) (w 0x29a62b38a68a0e7 0x43f2268c6a709a1 0x146c86f50fd8ad2 0x2a462b58a90a1bf)))))) (q (q (q (q (q (w 0x3ae255cc5151571 0x1a8c62d4eb98bce 0x35861f38d6098b7 0x11326c9c6571b25) (w 0x914645444d8676 0x2b360ac8acc9917 0x2962567c46d159d 0xcd43f34a598886)) (q (w 0x35e608f8d788fcf 0x425a80fc197203d 0x16e487942e585ca 0x43ce1f09116a12f) (w 0x44e25e9c23b17a5 0x39946e551178342 0x28260958a089b97 0x2b4a478c56311e1))) (q (q (w 0x20c82a4ad382de 0x2fc611f8bf0a0ab 0x3662172c2e51db9 0xb646554d999a22) (w 0x10be217853a9957 0x3fea29dcd5d1409 0x344459e4a059a22 0x17f259ec5210a46)) (q (w 0x34462f585751f8a 0x2cf26aec3df1b61 0xbac6474b3d9e9e 0x10dc1308814991f) (w 0x1adc3664261886a 0x1ad489e8d729b63 0x2194500886d0f5e 0x6ac0b78fee9ae7)))) (q (q (q (w 0x3fbc4684edd835a 0x3b7403c806f0dfa 0x8f40b98a4891a3 0x3b247cf8b689dbb) (w 0x3a9c37c83db0676 0x5d452e85210056 0x297c524880b02ee 0x18427fdc5070be2)) (q (w 0x2fc886512185fe 0x3a660a58e98a21b 0x109289cc6e9131d 0x43d46cb8eeb1c42) (w 0x1d043d790371416 0x1dc09781a89c43 0xde489e8628a28b 0xde61a183410cea))) (q (q (w 0x31d40e280591df1 0x62455d855f0496 0xe0c1bc83869df3 0xde61bb87f307fa) (w 0x114625184510941 0x177c827c243209d 0x25fc4ee90eaa28f 0x142428589bf0fa6)) (q (w 0x14962838524937f 0x149a875cf030941 0x27488845278cee 0x3bcc096844ca223) (w 0x20ac3b487931542 0x452e1c291498f2e 0x2f362838bcd21a1 0x2aac3f686791789))))) (q (q (q (q (w 0x2f160988275183e 0x3eea3d9c7b308a1 0x404c5514c1f8742 0x404e2d48e4a9547) (w 0x167e0ea85a30b3d 0xb263b687af0591 0x23d22d1c34f1881 0x453639b87411026)) (q (w 0x33466d08cd10fd9 0xf1a8a7c44b1ab1 0x1b3a1e3c47902ee 0x276c6d35151866a) (w 0x40c28a9c9f7157a 0x18e424951558af2 0x32b43488c68a2af 0x14542d08e48a2b3))) (q (q (w 0x32b401a8cd49c93 0x5147af4cad82b2 0x42fa8adc34702aa 0x142c78150bf8492) (w 0x457629485230a12 0x2ab2565c3471595 0x2d4017515f8936 0x2d637489ac805f)) (q (w 0x180423a8d371b29 0x277e04189de9b2b 0x36840368053206d 0x2fb2029c12f1fde) (w 0xc84029852319a2 0x2a246cb8f39063a 0x141c11e84b10eea 0x4012029c5bb0b7e)))) (q (q (q (w 0x202c668c5f10b82 0x40128b0c23d14ba 0x17dc4058f4f0d6a 0x8f48b08521098e) (w 0x458649989350a0e 0x43d43bb90b32009 0x1ebc3a08e2b206e 0x148c11e892d127a)) (q (w 0x24d44998d450a0e 0x40144098cd0a00b 0x17c2668c935047a 0x203c81b8cc7998e) (w 0x334442f885d0e82 0x24f42918121025e 0x24d4283823d125a 0x69a668d1611266))) (q (q (w 0x16ec29e84b11fde 0x17c46a280530b7e 0x202c42e8e2b206e 0x297455b87af0e82) (w 0x24cc8b08cd10fda 0x24d411e892d127a 0x69c86081ac80a7 0x198c887842699a3)) (q (w 0x370a802c33107be 0x1acc5f550c18b82 0x14e28f8052a2c3 0x17da8b1c17121e9) (w 0x198432e5165847a 0x13042e0818a8cbb 0x62e49586e31286 0x39c28b3c5c10981))))))) (q (q (q (q (q (q (w 0xe0a8b4c3d10682 0x2fee4fe89f717f6 0x44928b5c45d0a6d 0x42dc0df51258bba) (w 0x153c28285230236 0x8f444c90df0312 0x2b9443b85f111d6 0x2974500880f21fe)) (q (w 0x21b4432886b0f5e 0x250c12d8e751266 0x1a6437489370bca 0x23ae2dc864d121e) (w 0x18dc161824300bd 0x153c3488395064a 0x1a640c783a71bba 0x18f45ca405f8c9a))) (q (q (w 0x1e74815893b0c6a 0x297c29081210396 0x449c2a784c50a0a 0x42cc3bb87450336) (w 0x20243d78a5d1442 0xc241e888131016 0x8f47218b370be2 0x3b4445d805f1132)) (q (w 0x1ba449b892d127a 0x16e4326890f0d32 0x24cc35a88eb1256 0x17e2f2894304b6) (w 0x353c31ac1210541 0x24ec300899d0c56 0x13143338609223e 0x42cc3828831224e)))) (q (q (q (w 0x2af451087c707a2 0xc243d7874114ba 0x20244068c77166e 0x17c472188131016) (w 0x24b449e8899047a 0x193448786e9126e 0x1ad402f846b0b72 0x17944a1825b1266)) (q (w 0x1e745af8a5e8613 0x3c7463087450a12 0x3a0c40583d107be 0x17c459b8ed11736) (w 0x24b449e863d8d6a 0x96c49985b9126e 0x179437484c51286 0x142c038813a8ccf))) (q (q (w 0x2e1471482770942 0x203452e8a590f8e 0x2e542f88ed11016 0x182437489371262) (w 0x24ec33391268f3b 0x1934487879d0902 0x1ad402f846b0b72 0x17944a1825b1266)) (q (w 0x432240c3090342 0x812333c4830142 0x7440a187e50796 0x25425088430f8a) (w 0x11ac46e810d00ce 0x199c4988b95153a 0x3e6c43b88bb017e 0x8b4892823f046e))))) (q (q (q (q (w 0x24dc46e86090902 0x17c2a384ed0dd2 0x17944a1825b1266 0x190449c405f8612) (w 0x43fa02fc05f021b 0x2e12184c86d0f5e 0x152c282846b1a0e 0x105c25744818a9a)) (q (w 0x1ce41528bdf0fca 0x5a40cd81ab1256 0x41e44998b950902 0x243c34c823d0106) (w 0x192c498805f0c9a 0x190449c86e9126e 0x3192240c6371276 0x33cc4958af518ba))) (q (q (w 0x11ac5c287e3157a 0x15342a586910a0a 0x226425389330312 0x24e449d86010902) (w 0x1a6446e86410c6e 0x24c402f864d121e 0x12ec2d7405f8c96 0xd1469e44818966)) (q (w 0x5b440584e91b26 0x17c458883d107fe 0x40147a18b9b1492 0x170435a823d19ae) (w 0x2a246ce886c894f 0x29147b644ed92ee 0x42ca2a3c3df0662 0x24f425345af94e2)))) (q (q (q (w 0x1ba449b818b06ee 0x42cc53890c08317 0x1eb440788f4894f 0x16947cd46678f4a) (w 0x6b408d85311cde 0x35a43b9878900ee 0x13748a690370cce 0x143428784a709da)) (q (w 0x22ec2a3818b0a0a 0x1ad42e08a071da2 0x24d411e892d127a 0x193448780531266) (w 0x2e9c374893700be 0x9be137887c8317 0x24c2086c18b0219 0xf84770418b8c96))) (q (q (w 0xc2474844a7846e 0x13b6328890e8613 0x24ac0c382432139 0x18dc49d86131d22) (w 0x62c45d892d127a 0x1ba449b805f126a 0x43444c8a791266 0x24d449e8087174e)) (q (w 0x21e320893900be 0x24d43718f431285 0x21c1f0823700be 0x251202fc6e9126e) (w 0xac77d408787fa 0x2c7c50d85210a82 0x2e64432886714ba 0x11c40c3884705fa)))))) (q (q (q (q (q (w 0x2bd4239846d120a 0x40c20c8ed11256 0x68449886b50b82 0x24cc28386e9126e) (w 0x17c2b289350ae2 0x2f720c5cba7021b 0x1e766d686679016 0x1d0440d88d10961)) (q (w 0x24ac7ba886d10ca 0x24dc11e892d127a 0x3c72418c6b50dd2 0x21946b98a011d7e) (w 0x2ca2419c8330d6a 0x2d1a236c4f508da 0x234418d873f0f5a 0x8f4496892b1062))) (q (q (w 0x3d02418c6e9126e 0x1a2436385990976 0x2e146308be49087 0x1a4a3cec6b50f3a) (w 0xf44421879d0a0a 0x3f5c2038afb05fa 0x66c1ca839707ea 0x206c333479d8da6)) (q (w 0x431439c88d08ccf 0x12c43ce88311256 0x18f42dc85c30b7a 0x147c5ca857d0cce) (w 0x17c496893d11ba 0x62c44c823d1262 0x181c49c86e9126e 0x399a2bec6371276)))) (q (q (q (w 0x184c49589e707ea 0x96c49a91670b82 0x24b449e857d1266 0x226449886e9126e) (w 0x24e431b893b0316 0x2ec212dc05f0d5e 0x2a6a2bec4f508de 0x1e7623a8fef22be)) (q (w 0x1f0c418cabd1b4d 0x183c287874c9087 0x128467a806f13ba 0x24f43e9884321a2) (w 0x8f42be8601125a 0x2ee23a6c6e9126e 0x438a421c4f90cc2 0x1d643a648778b76))) (q (q (w 0x24f42be88430962 0x8f443b8601125a 0x20223a6c6e9126e 0x17c40b986f320aa) (w 0x18042df8acf09ea 0x1fd44158da69177 0x180c4ee85888feb 0x12c43e98da10fea)) (q (w 0x1d3421f84471176 0x8f4496893d10ee 0x2e123fac6e9126e 0x297455e87c9137e) (w 0x1ce439b873d025e 0x23763008bfd152e 0x17c212dc25b174d 0x1f244058b931126))))) (q (q (q (q (w 0x39e2449c7e914ba 0x224c8988475009a 0x8f42be88dd02d2 0x24cc5ca86670b2a) (w 0x17c496893d0ab2 0x24dc0c58899047a 0x24ec49889390dd2 0x96e12d86910c6e)) (q (w 0x3d0c2e086130a75 0x22ec43b874d0a77 0x210c11e892d127a 0x15f637489370c02) (w 0x3db42cacadb1aad 0x1704309902b0cc6 0x15f444c46138d6a 0x241449889390316))) (q (q (w 0x18dc49d825b126a 0x1fd411e853a8afb 0x24b449e88bb10ee 0x24dc0c58899047a) (w 0x96c49a89050dd2 0x15f421f86371276 0x62e32089311272 0x21743648ebf1b21)) (q (w 0x18f489885bd156e 0x11d411e84f9092e 0x1dda12dc6b508de 0x457487a8f1d21a6) (w 0xf441ef8a5d1442 0x459459c880b1012 0x96c24bc6b5047a 0x226212dc46f08ea)))) (q (q (q (w 0x24d435a810d0e06 0x1a6449589431276 0x62c34d86950d2e 0x13b2086c6e9126e) (w 0x15e451c889900a6 0x17c08684950ac2 0x17d2029c6e9126e 0x53c82c405f89ea)) (q (w 0xf8450285f6821b 0x13b63508c508317 0x14ee2a28c951fc9 0x15f62f784c90d91) (w 0x18aa029c0531281 0x141433b83850e5e 0xfec38246958cf6 0x32c2dd818a8d2f))) (q (q (w 0x8dc0c54703846e 0x1d3627788ae8e5f 0x13bc3a684c31071 0x1fd68ac895e8987) (w 0x1af41a084010e19 0x210e89d8d048803 0x91411381f919c1 0x1a0c86341f981aa)) (q (w 0x70404f83b09127 0xfec7ad4899837e 0x1d54395813d19c6 0x9fe014827f0eae) (w 0x270a395c5a51841 0xc7c6c948af8dd2 0x1c2c1648b3a9177 0x23762f08ce88593)))))))) (q (q (q (q (q (q (q (w 0x1222475c5a722d5 0x22dc0294489831a 0x6cc0d79158916f 0x6ce1a1911c835f) (w 0x24161a3839f1cf9 0x1afa487c0931bcd 0x1afe19d8ef3229e 0x452a495c1311501)) (q (w 0x4524788492d854a 0x294476049318676 0x31846c949339cc2 0x24de2e0904a926b) (w 0xf4c191804f1db5 0x49409c8b9b07ca 0x1ad47a18e831492 0x141c2e089371626))) (q (q (w 0x23be4778c188647 0x167a496c33b1259 0x2b1c547459f8b9e 0x362249cc6c10bb6) (w 0x176c72d493b899a 0x169c53e493d8d3e 0x250e2ba81591283 0xb0a4afcd871a9d)) (q (w 0x13c411049bf9c16 0x455c22a4a39844a 0x12cc0048575013a 0x15c02a8390813b) (w 0x25062b3894088ab 0xcaa528d0bd00a5 0x25b2069c2bb01a6 0xc1c1b1496d869e)))) (q (q (q (w 0x2a7601984b894fb 0x8a2563c1090f59 0x4b44924b1380c2 0x2d7e1ed86cc924b) (w 0x421a5c9ca010d6a 0x228a5cad0b3079a 0x44544054ba782ca 0x117c0074bb18be2)) (q (w 0x2ee633a8dc088bf 0x71a587cb0f0a89 0x258e1d3909d12c6 0xd725f2c3df0ef1) (w 0x2a844744bb99772 0x3b4439448e984ea 0x32540d389e90ce6 0x283440987411492))) (q (q (w 0x8f42f8880913ee 0x2f746018cc68e53 0x339c3c64c21a06e 0x1e2c40f8f5c98a3) (w 0x308262ec78d156e 0x20c60587391016 0x1f4a610c2751af2 0x47c0d289dd159e)) (q (w 0x60008052834b 0x19de55586771545 0x2aae050824922a9 0x212a632c90b1ef5) (w 0x1ce2663c44307b6 0x149c5a54cd79e4e 0xd841b1881f0f1a 0xd8613a83e7026e))))) (q (q (q (q (w 0x22f2293cc5d06b5 0x2f745b74c5d9da2 0x8f45ca8ce78be2 0x110c13a867699d3) (w 0x3c6467482e88cef 0x1eb4409893f062e 0x1cfc3a08aa10ed2 0x20c43e87390e7a)) (q (w 0x33d61e18e30862f 0x2f62683cb970001 0x34f657d83f50336 0x3c626a7c85315c9) (w 0x13c79f498d931a 0x355e3ba9102809f 0xddc3f98bdd1c56 0xf6c1ae4d739a8a))) (q (q (w 0x439c1024d878676 0x36766d8818a9b13 0x2a226eec73f1819 0x22c21b43bb8776) (w 0x14c26f3c1bf021a 0x390e2b883ad19aa 0x39c2733c6710d99 0x203c6064ec19f3e)) (q (w 0x33d667a89729dc3 0x3c4600783c322d5 0x1cfc50087ad1a81 0x45a26a0c3df0e72) (w 0x11cc2a24f2787ee 0x1ba44534f5b82ee 0x5dc01486f89ebb 0xd6c1ae8fdf1f3e)))) (q (q (q (w 0x1c2c5a483851a56 0xcec1bb87f30eda 0x3e6e37489a29693 0x32aa7efcf2d1df9) (w 0x319c50d404d809a 0x21941ed8a5d122a 0xddc3f98e911446 0x13480549158a0e)) (q (w 0x2bf4572885f0eda 0xe02633c3db07fa 0x13619d8383009a 0x6cc1c34cab8eda) (w 0x412e1bb87f30706 0x23e61ed82c911f1 0x345a346c0570d19 0x2e8402950558312))) (q (q (w 0x418e28a90629743 0x44b283cc5c11af9 0xff447c50878492 0x39ae735805291f3) (w 0x42de19d827516e1 0x246285ec1531171 0x89a860c9170886 0x43ea113c0d50826)) (q (w 0x74411382dd07d2 0x2f416e50c58292 0x18a2863c227040a 0x45141bc50d39aea) (w 0x1e9442987370eda 0x5cc7168bfb0ff2 0x28221bcc50707fa 0x45148254a098462)))))) (q (q (q (q (q (w 0x429e00790a6a1c7 0x434a719c3e11c65 0x3352869cc4507a2 0x2a0e67c81611506) (w 0x2ffa67cc3e1118d 0x13ac40050e79f6a 0x2b9c6a68eda9003 0x1d046b490b319ca)) (q (w 0xddc3f987af0eda 0x19ec57b4ce587fa 0x429e00a90a69db7 0x43ee1fe86b516a1) (w 0x2b1e1f08ac71879 0x440e48b85611235 0x42ae3bb83fb2155 0x457288ec23312bd))) (q (q (w 0x2edc0f2511f94ba 0x79609680791806 0xa8e0b782a306c9 0x264a1b2c5b91869) (w 0x17747735125972e 0x374e1a98dd29dcf 0x368e35a8da32015 0xa8c08f887d2011)) (q (w 0x20c5f98275216e 0x8f40f283770fe6 0x27740d541e58676 0xf947fa86ca8547) (w 0x3fd637489b490fb 0x2dda1d5c3ab00a5 0x16a474c4b778d6a 0x146c0c9854ca013)))) (q (q (q (w 0x449e1fe90f0a16f 0x2dca7dbc2311f6d 0x1a5a896c33b07fa 0x26fc1c9469787ee) (w 0x38347eb8bc1016e 0x2cbc7dd8bc3032e 0xd1c34d863711b2 0x11ac63c49bf848a)) (q (w 0x21d45e88cf09783 0x16e47998c1097a3 0x23644958b371232 0x14ba495c9290d6a) (w 0x1c542494c79a0fe 0x33c671c80528e2b 0x46c54290bb112d 0x44c60a98aea9c73))) (q (q (w 0x14a81ac5e72069 0x179c838496f92de 0x14ce3448532a277 0x452623f856320a9) (w 0x30228a5c47f20a9 0x2ecc5bf514f8e9a 0x2dc6b18da908ba 0x28125bfc2450786)) (q (w 0x42f444b4a059b62 0x1aee35d80529b53 0xf6c85ec15f00a5 0x36347d351559f6a) (w 0x457e35b860aa2b3 0x27046dd8e190c1d 0x1442307ca5d13e2 0x3d0417986430d8e))))) (q (q (q (q (w 0xd7419c8eb10582 0x40941fa89070e16 0x66c7078c350b72 0x12cc31b912d1222) (w 0x24a41ed8699096e 0x144c737811b0dc6 0x8f46d442c18ab2 0x144c73782c1046e)) (q (w 0x2bb46f142c18ab2 0x2fc8438dff0ff6 0x8fc45c8875021a 0x159431b822d046e) (w 0x192c7a045118312 0xe9c34883910a9e 0x2bec1fa90e51882 0x225c2b281890a22))) (q (q (w 0xf6c1608919172e 0x24a434c84b30c6e 0x37a424742c18dc6 0x16e431f854b10ea) (w 0x43043c7863d1016 0x248449189131232 0x159426284b30c6e 0x241e0c48917075a)) (q (w 0x12cc289815919a5 0x14444834aed896e 0x192c320891f15da 0x144637189290aca) (w 0x18ac4688b5d0559 0x1ce43e288270942 0x4304307879d0f4e 0x244c320891f0c02)))) (q (q (q (w 0x8f431b89211246 0x12c43ae8919122e 0x18f42de8d6b0b86 0x248449189131232) (w 0x4392156c23d0c6e 0x6645cd83f517b2 0x390473785b91c26 0x131425982ad0a26)) (q (w 0x1b8c49486b50c6e 0x14c2888897047a 0x36544af42ad8c96 0x27c4414880f146e) (w 0x21ac419874114ba 0x1b64436886510ce 0x2bec1ef83d118c2 0x2e8a307c23d0d6a))) (q (q (w 0x183c1fa90e50742 0x18f42de85c316de 0xab42ac91031232 0x14c2888897047a) (w 0x244c37189290582 0x131431b89211246 0x29aa156c6990a72 0x24440b48c110742)) (q (w 0x42ec0d38be90583 0x1ea43d686f5101e 0x16fc5f445119236 0x1d046a08a891026) (w 0x5cc1fb8e39042e 0xfd418c889d1222 0x414c2888421084e 0x57c70988971172))))))) (q (q (q (q (q (q (w 0x244c08d9155150a 0x14c28f891b1246 0x14462b68aea82bf 0x5cc4f980671775) (w 0x26fa3cec8b9047a 0x2fc3ce89110742 0x245c2388dc510ea 0x24845f488b90a22)) (q (w 0x13140af80530c6e 0x307a3cec91b0342 0x5a40b989110d36 0x27dc506853a9053) (w 0x1e7440988090e82 0x57c41482171246 0x18dc4908053098a 0x304229dc91b047a))) (q (q (w 0xab429d879d8dc6 0x385437190e48a77 0x22e45ac8c8f128a 0x1a0c6f785370b5a) (w 0x441c73e8bc321da 0x15c45278eab1cde 0x147c31b853b112e 0x1314156815f00a6)) (q (w 0x24447488bf88a77 0x16b45ac8c8f1c2a 0x2f0c3418def0a6e 0x3aac73791071cfa) (w 0x18dc44b8571149e 0xab40af80531236 0x14ec3d28a21098a 0x234688086cc9067)))) (q (q (q (w 0x22e47da811d1fca 0x248410b84c51246 0xab448d823d0c6e 0x2b3c3018fce920f) (w 0x32544838511122e 0x20a410b81a70356 0x280437a8833047a 0x1e943d387a913ee)) (q (w 0x244c029815f0a76 0xab448d84c51246 0x23420afc6371242 0x1f24250453b88e2) (w 0x300c810873d005a 0x1f4c6d089dd025a 0x131449189130962 0x13d4217483387b6))) (q (q (w 0xf6c29d883313b6 0x245c3018471047a 0x10be31b89210a22 0x1f4c6d089dd1805) (w 0x16fc02f453b8962 0x1f4c29d82a280bf 0x21743a0880f00be 0x244c301842f10be)) (q (w 0x11c443b84c51246 0x248411e8511122e 0x6940d542a38c6e 0x5b441941a5834e) (w 0x1d04404805f034a 0x21dc15187f913ee 0x244c288891708e2 0x18dc49084c51246))))) (q (q (q (q (w 0x7c3c4405f847a 0x7bc0b8816d1dfa 0x1ccc0d381ad17d2 0x1c0460687391016) (w 0x342c43a41a58252 0x27743c4891700e6 0x9140fd42a39226 0x17d40748875017e)) (q (w 0x248c48982a31dfa 0x19c0b68045098a 0xf6c38087a6885f 0x113c19e87728a77) (w 0xa8c409870b06ba 0x3c642138319085e 0x8f40d288b90a76 0x244c49184c507b6))) (q (q (w 0x3772151c16d008a 0xa8c0d6442f87b6 0x52c3fd842f034e 0x22e402f811b02ba) (w 0x248c489823d034a 0xeea02fc3db098a 0xc642dd85bf0606 0x109c06581ef03d6)) (q (w 0x1e9c40587330842 0x52e1ed8701181a 0x3a640d2cebb0ff5 0x22e40a985ad1e22) (w 0x12cc49189130296 0x225c2b884b7098a 0x3c440d242a380be 0x39bc28b84b70966)))) (q (q (q (w 0x69644b85710236 0x1c4458884710111 0x2263c486ed1dfa 0x1ebc50088090e5d) (w 0x16fc3fc87f113ee 0x11c43b8b110a86 0x22e4091808908f2 0x847378505034a)) (q (w 0x244c03382a30236 0x18dc49084c51246 0x22602f88970ae2 0x3f84488833b2005) (w 0x244c5888efd0f12 0x24a431b89211246 0x3b420d2c3db1e86 0x6947f286b70b76))) (q (q (w 0x248449181230266 0x454c3e141a58c6e 0x247c43b86130942 0x245c21d845b08e2) (w 0x22e42d685110a6e 0x3aac7378505034a 0x131449189130236 0x225c2b886371242)) (q (w 0x20c20d2c08900be 0x128459287c30b7e 0x21d443b861309fe 0x116c0458471123e) (w 0x14dc3fd89170876 0x16b478885111d32 0x52c15188b902a6 0x248c4898089034a)))))) (q (q (q (q (w 0x248425b84c50966 0x17c44b85710c6e 0x37246f340899236 0x16b47888e6f1d32) (w 0x8fc45c887502a6 0x15c4044822d046e 0x23640af805f112e 0xab448d84b70966)) (q (w 0x254107810c80bf 0x2fc10381d10ff6 0x5a435540899ea6 0x10c086891704d6) (w 0x57e05f8095189a 0x380c0d2c641123d 0xcec8018f2d1dfa 0x39a41d389171222))) (q (q (w 0x13540af8dc90382 0x244c7a984930112 0x12cc31b89211246 0x22e41168507098a) (w 0x2a0411f8875046e 0x2464156891b07b6 0x295c488408980be 0xc1c76f90030d62)) (q (w 0x44545c286d106ae 0x244c5508a5d1402 0xf6c54081250a0e 0x248423884191252) (w 0x10645fc415f8c6e 0xc1e80b82a388e2 0x246c31b89210112 0x68402f8919055a)))) (q (w 0x18dc15189208113 0xd5c80b884486af 0x8b411f8089149e 0x17c48c82ad1236) (w 0x3d0c5fc40898342 0x37ac1218fb506af 0x293c04482ad1236 0x3bb80a6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412152194057900466201),(3,51509329287318229683920247373133037572),(5,571997517233665424539738456211),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,4828476134962264234462901205556925385846882309),(24,7527122850374470475918),(30,1121514519010779269),(31,340319257460493890709275695937201821098118),(32,139649050722388),(36,262472607989657013525521047569),(38,767548819398283230912360677397),(39,3136266277794537988117),(41,1474612),(47,9187437928139203551272),(58,31133566403654604560670725),(67,11806488217657130016797),(68,616556103211169767524734926881),(78,8301998716202987495557),(81,1117003217700716560),(85,900812294652559497),(86,8412688192242479177875),(88,15385039463372227321873),(89,1207024624592855044),(90,15101247574),(101,193520556818461),(105,855784546259574919),(108,932341340871729288),(112,549710667369788644338594611334),(128,25388475337674377253666820),(129,4685909891720541708343),(132,1062182779988563372643218333721),(134,65287897924442826694860933),(135,5172623584951930333818784113606856),(136,589386673542727774707744133008072867201028),(138,9150598480989296959641),(139,116010960257179),(154,1121476580557750368),(157,15717068780756244143063044),(160,1148553160145223870),(165,2150175604651639207695842080432148),(175,4650044331189805421240494654145185125394456616),(178,1121512867729973332),(179,954862087519248519),(190,106397573627092320303743008),(197,7708187255892936311700969947922461),(210,136900472766504),(215,64382089111533783996244101),(217,262463237633895815541051154436),(242,262473817284443030977853595673),(243,1441185968840482837),(252,8191210156571835474065),(253,720655664368648327),(255,707147064845385864),(263,83022859829384),(264,8228238735114278961292),(267,436899197472735254),(270,572003887423397908),(275,9408839372927153684625),(279,10330415388002196004872),(300,1117016417478754461),(301,21103644623549401376742774254093221913),(302,75263823593770421912248452),(303,169880251416596),(304,534855082711522775972787028022),(305,14295523389),(306,1108003716772913215),(307,1148536114761842854),(308,137455463973027),(311,3578871034824550842373),(312,1333121018059104264),(317,6247244631740855176926266120110086),(318,10773132750418941878276),(319,3456759802112935789784061863175748916099612693),(320,10773348927599370608644),(330,810742502202318980),(331,1026915284316102788),(332,1026919682362613892),(335,136354543165644),(336,2150190453584585897409895756611588),(337,616544918249009367507584753704),(342,9187446935338458292264),(343,88859811161223296868212742),(344,10847144912193109417990),(346,3800421132487614603289),(352,5050849884356171958792653241647127),(353,1035923583082487942),(354,1035927981128999046),(356,15975159623998408925225),(357,3800484190580992712745),(364,548888),(366,9408654724793481052317),(370,2150158271677774314972788484948017),(371,31133566412661804285370376),(372,38085074311363111413989420),(374,117110337724468),(376,9408965499556786962594),(378,436900844928368672),(379,1261030437329993745),(380,972895728220299359),(381,102266259734690),(387,5050857308065000680592779610751000),(388,4685909891718528180241),(389,123709488275639),(390,3579028655863706599444),(395,382494994738842535469920532197090781331481),(401,314468810091766587698415312928),(404,549711874340239876355876110484),(418,262462330902642123870004674578),(424,7748474768760792842387),(426,3726634162791524147208),(427,75261830813916429172408352),(428,130868175544350745624223752),(432,3726625146244608368669),(434,1121514519010656351),(437,238710573406298120),(438,1112492474403037348),(444,314468809722822690777894035481),(445,10920936384940078211079),(446,1148536114828992690),(452,3800421137435886804999),(454,7181353014),(456,855785096552431766),(460,1589797059492626440),(462,4685909895566684586013),(469,136901614182452),(471,9150287691926500687892),(476,12654930343813439741990),(477,41376602876896066133179256061940891688),(478,130870721258093759498174490),(479,767606847874518221259964350482),(481,995412629462950021),(482,549711270947254737214635131022),(483,31133455808773399570071559),(486,1819512527668027438),(487,1819512527667970077),(490,25501851677),(491,11807303344999421444116),(494,1441176622521909277),(497,51177427936563469212387985891740778502),(500,851279847053607069),(503,12685050012),(505,26296424243129542303227924),(512,15385156547615750807578),(513,38387896273771052065546287),(514,101717107875892),(516,1148522920622260386),(517,140200551743650),(522,22065110033451151633096724),(524,572010484829167686),(532,80273342496835),(535,18858024980),(537,887298196832829572),(538,896305396087570564),(539,950348591616016516),(540,124804368744580),(550,886454532439467932373360123908),(552,812186592452325402544458235908),(554,855785096552194183),(555,1031442526463664276),(559,1031444175261311109),(561,954875284611965060),(562,1026932878649892996),(563,1026937276696404100),(564,1026937276964839556),(566,29319919505397218072068104),(573,12027736546106405347334),(574,812187196989031197201966637124),(576,123160135106767),(580,8523368657784918974599),(581,1035945575865450695),(582,963883583378350223),(583,1035941177416278150),(584,1035945575462789254),(587,172881056756109264811079190642355308011526),(595,53331683049501),(599,14508622639543973983731720),(600,15053020595190753755202),(602,923326993851793540),(604,932334193106534532),(606,4685896380920115945494),(607,986377388634980484),(608,572008835561480217),(609,8486484176836352336015),(616,7932955736241568268441),(617,9371972920119111884869),(630,7261734054629727131314445433454662),(641,262472305868950137102397882384),(654,9076816019291618295955),(658,12544240881519320178708),(659,30528513220557678989164580),(661,11437445226701668032534),(665,1130522268021588116),(675,549494682896637984),(677,999917878962077846),(680,1148536666665328775),(697,119303454654488),(702,14021110830164813267021),(707,16644833407),(708,20937430271891785886033951411335774216),(710,7969961829224622252167),(711,1540278906014343187),(714,1715930838569099332),(716,999917328870719671),(717,9187446939738720083996),(718,67103352950413652806238343),(719,1126023616599310493),(721,1121500773102067859),(727,1724948479425716256),(728,123160135106716),(731,1747456585514975276),(761,1715924790650994720),(765,77078171616918101954863252),(769,12618036865012607426579),(771,15436906723),(773,4501460464282242719804),(775,36904332584222244731752755298366030256680911487001),(779,9408956488511255027847),(787,1612345298024652847),(788,2150098843603716459575852614696964),(790,124825649622825273462874167),(791,136903896260761),(794,144296839109091881226960008858410225410052),(798,2576128494085509591271679747178528),(799,193520556646417),(804,7932924209390143938585),(809,1117019166727536681),(812,9076766459352336187455),(813,16711139424),(814,4501460464282242752585),(815,38387195256940211869229097),(819,3726679198787596525600),(822,1585320400316006417),(823,1648386740299874350),(827,3726625148993387438100),(830,1927607717301207090),(835,9076798001594171441302),(838,9076838531790787387527),(842,7261870235288784176542525006733350),(843,1751958533391704108),(852,11363649245956354228265),(854,14905446627756126642193),(861,1013428127953821748),(863,31133566480215799031472148),(867,139654822838458),(871,2287612460464636952584),(878,13209409044479287631951),(879,16846110911),(887,8191210140627708854419),(888,1769950938648330244),(889,3579028678406714949640),(890,3449113),(891,4686022485557973057568),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748447747163028619411),(896,229252201357332),(897,940940827135368200462667366429),(898,1751958533056086060),(899,1117009267901300786),(900,1769972931565568044),(901,3547445),(902,126035017979635242799349786),(903,1130504673687797908),(906,69521425946093487897444506),(907,3318029),(908,24483625863555102978187268),(910,3318031),(912,3481873),(913,3547409),(914,25388475337673277540712452),(915,3252501),(916,240188780588155452105884352518),(917,8080633274370245238932),(918,1992356458997280194564),(919,940940827135368202111934808093),(920,7748456756011550802067),(921,3514653),(922,3350807),(925,2629913),(927,3514649),(928,3547417),(929,3219739),(930,3318043),(931,3350811),(932,2629917),(933,18135842874288826334003220),(934,126457260597391),(935,3547421),(938,3252517),(940,3350821),(942,3252519),(944,2150158273491089243907087965470759),(947,3547433),(948,3481897),(950,3547447),(951,175934678671392),(952,14499618272979467206722),(953,1783483730447679532),(954,14942340130748496445506),(955,1819512527466643500),(956,1842030525603495980),(957,32038674262801896899411984),(961,15237560095721782919194),(963,136901412503606),(964,1787965337157812228),(967,15385413319317783224388),(968,1121499673590669476),(970,4685909891718528278550),(973,1265563178176782358),(974,9187442411393101062184),(975,28412966877236173258014740),(976,6004202366610951594332700040003592),(977,38387195049768031000723464),(983,3547457),(984,3252549),(985,54500376276137908035091755152999235588),(986,3252551),(987,46733271130132),(989,69823149375517),(990,67103315912816914985099409),(991,3318111),(995,3449161),(996,3481929),(997,3514697),(999,38387896273771049448300582),(1000,129661980063560699528552469),(1001,14610298737421724516418),(1002,7969952822025300254868),(1003,968391031363379333),(1004,80273342496875),(1005,262470492148165809933201719312),(1008,240186664672854735527751106568),(1010,229253879201852),(1011,279245718563242001),(1013,1860020734655873062),(1015,2810153),(1017,1491011),(1018,36558151411977649267391562606741364870),(1019,188574767759422),(1021,756685010740740136),(1022,1026900988382969956),(1023,900800198816596040),(1024,274854728797776962301364633666),(1025,954843394345042004),(1026,1143994578694602878),(1031,3514721),(1032,963850593599782998),(1034,819735405523927094),(1035,1035908187637710950),(1037,229254953082957),(1038,3449189),(1039,3481957),(1042,255046176679795866753950859272),(1044,616548849656229528212619862039),(1045,3481959),(1052,8043748802220925706402),(1053,684627416702812184),(1055,1008886589873487968),(1056,1860040527677186103),(1057,103374594950229797806350343),(1058,65288783381669163500634128),(1059,1040432681274671254),(1060,2941239),(1061,15385039458423552778281),(1062,51177427936563469212387987540404125700),(1063,51177427936563469212387987541813526534),(1064,68915560935102388437680265),(1066,29319919505397767626555414),(1067,136354073264332),(1072,69822679613469),(1073,4624924240484863793642370216673428),(1076,923325895078453384),(1081,1116993323170717828),(1083,436899197473046560),(1086,14020912671778255814701),(1088,572010484828905497),(1093,210560637960240),(1097,7785350257353310781588),(1098,1335320),(1100,5030572426815351890409900714655889),(1102,1121500773102297223),(1103,140204377366732),(1111,15302664292),(1114,13134536697925339783204),(1115,9408969982263881269300),(1117,4095636594410358407207),(1120,77075810226508334890238102),(1131,1720444884026662999),(1133,136349710737540),(1134,1148554259388358860),(1135,1130524467044843668),(1137,7859069664260307075112),(1138,68008866570379870677942408),(1139,4685968447312595968073),(1140,1032508491654038715962998825001),(1141,8302007727800557142149),(1142,828762948495523990),(1143,571986292150345753),(1144,5030569956677744839870975373918356),(1146,124834577955048838641868832),(1148,69822679785513),(1149,69521167687169556727668870),(1150,828762948495548566),(1151,12101528027100852330564),(1152,9187437930889862357145),(1153,1013423725880680584),(1154,959367338091905177),(1157,20737679420),(1158,1945608370505981984),(1159,7969898764533436194951),(1162,4685909891720541560860),(1170,2150158270771006118239077379776518),(1173,42208039730906783979561167827461472281),(1174,31133566345106709893292054),(1175,1013431976714764433),(1176,31133566376633007601950745),(1177,549468294953148457),(1178,2576140869556192473976843096408108),(1179,4685909891720541372436),(1180,5172559208745083154613084496306308),(1181,4021840607618468773892),(1182,1148538315999994006),(1183,169328750534692),(1184,1013427027905683604),(1185,8301994212603360354457),(1186,1441205211233746973),(1187,557138307531822040482724389012),(1195,1396149973305188390),(1201,41376602896697666595588602578634678312),(1203,1711427238807380041),(1205,4685743240939995267094),(1206,66196437080656958865965203),(1207,846777896961876020),(1209,68916741670855888258367620),(1210,990909029768372357),(1211,63473212927221098099327446318045315116),(1213,136349240836228),(1215,32039670540121858879045636),(1222,4685909895567288737817),(1227,279253415614455830),(1229,1585320401457250321),(1230,14093884496543895789647),(1237,12101960372664676982809),(1243,123709488275613),(1248,1531279404750774345),(1252,12618144960200965808201),(1256,10330568516986596392967),(1258,32947139744644019507281964),(1260,12618036868861838114889),(1261,12618036870511105556559),(1262,14647043593583743614985),(1263,29319919442325929816432660),(1264,828761848849604741),(1265,9076653869361651949718),(1266,6936804533563372576901),(1267,210015244501054),(1268,1540282755446382614),(1269,445709195115306919975552450692),(1270,1711554781082427469),(1271,1720444882952806462),(1272,3416421),(1273,28412966809682178847457288),(1274,9408812373322977894601),(1275,3383639),(1276,4685864854624353722423),(1277,31133308234815862963617800),(1278,3383607),(1279,7859209291242790887558),(1280,3416445),(1281,609131788111892360949530787975),(1282,114859759144431400910290976),(1283,4501460470880117825568),(1284,391859898771775510),(1285,10330568524683647590420),(1286,1540282755445891091),(1287,3468379716618840866835),(1288,262463237744567271133242507268),(1289,1116976829422428209),(1290,1540282755446104086),(1291,1130524467246309524),(1292,1144019320726470803),(1293,186922815889428),(1294,9408839395470833500310),(1295,1148536666665402521),(1296,3383679),(1297,572010484828962871),(1298,6936791011218812985484),(1299,84122774044758),(1300,1013428127551529110),(1301,7969952822025367224453),(1302,1013394038529835144),(1303,1387137825643929625),(1304,1387154318519672857),(1305,539799287857172058024212349070),(1306,8302007711856162185352),(1307,1612349146651205702),(1308,932349587209011350),(1309,119307279958088),(1310,119302649348120),(1311,3416349),(1312,8117540287063797440665),(1313,24181209932196912868524040),(1314,209460992016416),(1315,311992929939422362203222278210),(1316,3579091736498884837398),(1317,3137889),(1318,1724931989905735712),(1319,101715093651496),(1320,9076757451601916141620),(1321,255045269985471699175778598934),(1322,117110270566547),(1323,1148519072331514006),(1324,1878056575655551012),(1325,1148519072331612310),(1326,3416405),(1327,3579091735399373209620),(1328,2892097),(1329,30528955852337957577236509),(1330,3449173),(1331,1607802660835196936),(1332,1013427028241260745),(1334,123709488177287),(1335,1720444884831944759),(1336,3137857),(1337,1715931938080702534),(1338,2629943),(1339,7010469897823791005838),(1340,689132662241525788),(1341,1112492474403037332),(1342,11363685274753373151252),(1343,8191061518541202309262),(1344,46733271146516),(1345,8117540287062052610181),(1346,6198795141428650868776),(1347,1116976830227316788),(1348,262470492037476332793191841836),(1349,846777897163399315),(1350,959370087072440467),(1351,7933005284632488460420),(1352,8301994186211859808392),(1353,9076626847213796114495),(1354,990910129817165977),(1355,3136252754899148914708),(1356,38387195238940657974698025),(1357,3136252754899148898312),(1358,7637681711578803675270),(1359,1148518522240155798),(1360,3416373),(1361,30528513261094473681895444),(1362,119307279974472),(1363,14094753694022032130095),(1364,1607831801718931476),(1365,1121506820416020625),(1366,3579051200253008281620),(1367,66498484090639526938181777),(1368,3800484190580992712726),(1369,210560637861920),(1370,15384967400829514850324),(1371,3514709),(1372,1126021967331893405),(1373,123709488152729),(1374,3383655),(1375,255046176163273525740431646761),(1376,1720444883154198590),(1377,1112493574183149725),(1378,9408663735840623763606),(1379,30226281653053584241303577),(1380,1261048029516054545),(1381,7932928714644005372054),(1382,616563056195096252048049643652),(1383,3579060206902842753046),(1384,2287666511357753475104),(1385,31132533327436932286980103),(1386,1715904446934171668),(1387,549468294953017369),(1388,25502253147),(1389,3121509),(1390,20737638460),(1391,549472143445098516),(1392,136903559987286),(1393,9187442366310640967712),(1394,25502408764),(1395,10330424401798990340103),(1396,311992928758686608703602655273),(1397,7969952819276588228756),(1399,571990141716283430),(1400,1441184868859060241),(1401,9187433413538822389784),(1402,1121498015665127448),(1403,1396185707164614694),(1404,4685743240939793858592),(1405,69823149604896),(1406,69822679785510),(1407,8302034751047588905117),(1408,65289410679057909577621637),(1409,2629929),(1410,5152286701149666038394332898271368),(1411,628941247698974383220416757902),(1412,21542944828),(1413,549472143445213220),(1414,29319919442341872734969864),(1415,3579091736498079531030),(1416,3579091736498885148704),(1417,8191250689517230866567),(1418,1121517267924459668),(1419,274854729019115366590001463342),(1420,693320777726945331002627792904),(1421,23019339836),(1422,4685909891720340357180),(1423,3449175),(1424,22885007413),(1425,1724930340168548422),(1427,186923084324932),(1428,29319919473868721944264712),(1429,38387896201690914952200230),(1430,3579028678406580731912),(1431,1121496924677243028),(1432,3449129),(1433,140202632265907),(1434,27985395772),(1435,549492487161872416),(1436,549492486222348320),(1437,1387141674270367780),(1438,567654133250246493398491649119592932556872),(1439,828762948898160788),(1440,12618144956902162448454),(1441,12618036865013211799574),(1442,1616826354777866278),(1443,1441221703438303264),(1444,1072088114281993254781722206246),(1445,13134536697924198768681),(1446,76774980719648480066453646),(1447,2695479),(1448,67076719362077),(1449,31133049917337438513209366),(1450,3121495),(1451,3514711),(1452,7047484998006233858196),(1453,10920927384338698674214),(1454,13209309965288424726560),(1455,25502367797),(1456,1396185707164639270),(1457,1013420427614232709),(1458,486442091439161376),(1459,1860038328989663302),(1460,436900845062684704),(1461,186922681532467),(1462,1116979029653635204),(1463,122408425186410819356295234),(1464,279252317310844960),(1465,2287666510258040471572),(1466,1148555905367113890),(1467,572016529861115936),(1468,31133049917338539434254358),(1469,9076770979996205965513),(1470,24181209932205710035435528),(1471,532378599793567361825581965445),(1472,1108005919353659542),(1473,1261090910939324424),(1474,1531279404348096585),(1475,810733705034899477),(1476,13134536697925339521029),(1477,1711554781082255380),(1478,4685909891720541683732),(1479,549700692219197857197966205078),(1480,10330613552982870114321),(1481,27985436725),(1482,122113314269300151107788832),(1483,5704687641),(1484,115457101795687044351639596),(1485,4686022487209387999264),(1486,208915397189701),(1487,846777897297813668),(1488,881516073602662488785296064564),(1490,810740297608003609),(1491,1121512867729408024),(1492,1148538315932745878),(1493,6973418754547791839305),(1494,74356280566225577106915463),(1495,1878060425019949116),(1496,3579091721653531738144),(1497,8080633258976881049740),(1498,140202431127709),(1499,2531609),(1500,14020912664082144206868),(1502,1337624621243465764),(1503,1121499673590669445),(1504,972888029558005829),(1505,828761849185280148),(1506,3726625148993387438105),(1507,24181209932196912868540424),(1508,846771848708595857),(1509,9408947481311798935702),(1510,255041945365640247503338283028),(1511,31132127499066211769253910),(1512,3407801369463939477298595286425622),(1513,436889297707237393),(1514,3579028655863706583048),(1515,1445730799080120340),(1516,1121500773102297238),(1517,1720444882952634419),(1518,1585320400316342304),(1519,18740379517029239962648584),(1520,12130544221903226470881691335905116169),(1521,1265558230038773780),(1522,1842030525804920878),(1523,1265559329550417942),(1524,1585320401456832537),(1525,140204511576247),(1526,3136315805293932101652),(1527,140204243116222),(1528,436889300056219665),(1529,250085952787434856848778534932),(1530,8215069157966257656968425051930630),(1531,1121514519011033236),(1532,136900472979496),(1533,15237402456538739040278),(1534,10330505466592283009046),(1535,69823015346208),(1536,27985395820),(1537,10330415389651463372805),(1538,10920927384338228887560),(1539,9076770979996205498463),(1540,779210707002597518),(1541,1878056573977665577),(1542,235299515310100),(1543,89464237222577360865640473),(1544,9371909852130196578344),(1545,9224480046622218576019),(1546,7748434238013413949587),(1547,210015244632123),(1548,1387137824704405529),(1549,436893148481191968),(1550,707149263868641413),(1551,9187586534833151721620),(1552,144296507045533848257745379835751134658585),(1553,7969822190145161576469),(1554,69824693051421),(1555,999917329071923353),(1556,66497561681378247422673036),(1557,4989982851225372839189438702731408),(1558,8191075030989150511246),(1559,55617266207344130883035289),(1560,1441205211099373585),(1561,2287643989510319243286),(1562,1121518367436087446),(1563,139654687866976),(1564,3984951630218375274556),(1565,972895731307806868),(1566,175925081907225),(1567,13134568225872584286281),(1569,549486988999696413),(1570,10920801280799883444249),(1571,1040435979809603719),(1572,1531271707766267929),(1573,96218006036616),(1575,196271013724220),(1576,1391667815899611209),(1577,175926021627936),(1578,423386199433068564),(1579,13134545706772720951337),(1580,279245718563225617),(1581,8523395679932774629508),(1582,6715317471448866209846),(1583,567044850418962585529831628948),(1584,314470321470415540720478142508),(1585,15237474527328594370598),(1586,38387121285312483078414356),(1587,38386567995581362793021461),(1588,65288783476258500376731781),(1589,25994340335148078815395844),(1590,752189108433027207),(1591,1108012517094113351),(1592,549494684440174633),(1593,1279039888305586188),(1594,7969822190145161576581),(1595,1589817399853654021),(1596,69219120722233432773116110),(1597,9076811516241478590614),(1598,846777897163235461),(1599,7969952822025031950489),(1600,968391031027835033),(1601,8302021240249378193558),(1602,12101501001654058950673),(1603,8523224525002509566087),(1604,255041945254959779763485745174),(1605,67102135271651103778979985),(1606,87970662121607),(1607,12685009052),(1608,8449437547608159715461),(1609,9076626847213997645974),(1610,1261025489527685125),(1611,8523251547150365401238),(1612,572012681570435113),(1613,16644841598),(1614,4665503909834666873650400097124486),(1615,77075810226509984157679766),(1616,66497856797758229383905413),(1617,13208332683068834390054),(1618,136349105922089),(1619,122059683840145),(1620,954848893111279751),(1621,1072082069062486778537545236501),(1622,65289853400927223210385541),(1623,9187451426842921345172),(1624,210015244632126),(1625,100066027610166),(1626,126454307012669),(1627,109961632350269),(1628,140200014946457),(1629,29233154995240032919033185300244865282274670821380),(1630,824258248953725061),(1631,14647012062339038109700),(1632,1270064574820999191),(1633,8052809885368284702762095335383058),(1634,13208364209366676987945),(1635,15385039467770274029609),(1636,1072075116632156291904443719688),(1637,1031448572636602541),(1638,118209647976595),(1639,25994340335139282386731012),(1640,1012719580152844817852717539348),(1641,564566552341255224669725327508),(1642,950360688592978068),(1643,18858631228),(1644,210015244632158),(1645,1148536114828992693),(1646,210562987048992),(1647,572010485097414688),(1648,96218006036620),(1649,1396163717401862163),(1650,8782597827190822194161359450800153),(1651,1002837821979234539649605582880),(1652,58492522500078277034006700630145835033),(1653,314468810017979606455774847022),(1654,1616818657256849416),(1655,108313439338637),(1656,65289853418943271457202228),(1657,13208332681418425950249),(1658,564565947767651439914572292244),(1659,8117540287063797440669),(1660,117658213859389),(1661,136354408882380),(1662,14942159953224739758086),(1663,720662261773959301),(1664,38387453520386983515840553),(1665,38085074311363111414013996),(1666,11437373169107428777991),(1667,8412152194060115058713),(1668,905311496568971397),(1670,31133566403654604560826376),(1671,4624934147632914851794182187778205),(1672,8302034753246343667740),(1673,8117535783463566090397),(1674,64382089111547529435299997),(1675,972895730905170070),(1676,25501859899),(1677,1148555358832877758),(1678,1117003219043762321),(1679,9150580475938649784477),(1680,549711270910478341008260219022),(1681,136353871487108),(1682,101553347880813606199689249),(1683,7969952817077363548293),(1684,10330613570575056158737),(1685,1396163716931960851),(1686,1333088032240345093),(1687,9076770979996205891767),(1688,14094708658021262041135),(1689,9076798001594171465878),(1690,1720480069539577939),(1691,1603336999258398793),(1692,58830650515497),(1693,707144865620787336),(1694,75263565195220607367086112),(1695,8302034749398053027997),(1696,18857959456),(1697,208913987674157),(1698,3113019),(1699,8265136754348713410696),(1700,1612345298024325127),(1701,136902620217416),(1702,10330559509787811454981),(1703,27649892412),(1704,108211847827261846859669536),(1705,28723593324),(1706,1396220891536703526),(1707,435579043755355389315240134569050794958880),(1708,93393320049403090404974596),(1709,968378385771675814),(1710,175924880547857),(1711,210015244501051),(1712,5704687645),(1713,990910129817288852),(1714,12101424440460527869977),(1715,115465402853049207104331808),(1716,175930383753248),(1718,207993875794555024665588318212),(1719,108312969494662),(1720,10330505466592283009044),(1721,517287690242274546539372097997271048986656),(1722,10920927381589449711621),(1723,208915397386317),(1724,3209972179399069605907),(1725,1265537886321950728),(1726,572010485298741280),(1727,14508622630536774728974344),(1728,115465402853036562720612384),(1729,87970662154375),(1730,972895730300797023),(1731,169328482099220),(1732,4543806984795933870967810870640780),(1733,67707889651730002742575252),(1734,113810192081036),(1735,1396172513025081391),(1736,269902968788186869195566759980),(1737,4095636594410358423596),(1739,1819512527466668073),(1740,1783634381123207200),(1741,981902380337037398),(1742,7708187255892936257651176947056669),(1743,3456759802610970293228846808983953707041439748),(1744,15089828501747556081668),(1745,572017629507002390),(1746,2150170653798176453410861072367660),(1747,59485508650031222213458178638443257922),(1749,1117003219043762192),(1750,1878068120527716429),(1751,87970662170757),(1752,25502113852),(1753,1873531533537984534),(1754,1148538315999994054),(1755,229253879136276),(1756,208914457518133),(1757,1531279404347629573),(1758,1148553159809417339),(1759,1544748417559986184),(1760,208915397443637),(1761,210015244501039),(1763,65289410679069454651039877),(1764,756688860172288040),(1765,40878426359450087458611458900663386260),(1766,4685936918815998140441),(1767,7969961830873688367239),(1768,8191327264458147291289),(1769,702631367166844981),(1770,69825297104956),(1771,572008833883742237),(1772,436900846471970848),(1773,65288783476248604302254213),(1774,154485410668564),(1775,4990042280206309504225034221305990),(1776,609136020532996765652469596294),(1777,75264118746180302954217619),(1778,6198795142532256833576),(1779,35893435875760034625076810092987433105),(1780,972878684850626695),(1782,7969822186296534294537),(1784,7969822190145161560199),(1785,3579091736497408442390),(1786,7969961814928219381908),(1787,68916630855267512113897604),(1788,68915560935102388437680260),(1789,779210707002597512),(1790,990912328840544404),(1792,1121496924476006553),(1793,3800484194429417726025),(1794,4685936918815998386249),(1795,31133308234822460369240102),(1796,55616491367525793297211525),(1797,788217905451991176),(1798,824251100920053800),(1799,9076770979996407218326),(1800,6678478045741919027240),(1801,7859128219301800099880),(1803,732917934022602877949127720968),(1805,1544791303614152742),(1806,8301958157414907936913),(1807,31133566480230643780583444),(1808,71946615422703817642537930996089880601),(1809,9076770979992178516051),(1810,8449437547608159789189),(1811,732948758531360015135107252228),(1812,1531279404348022804),(1813,208928684482592),(1814,12617964804669589348377),(1815,1387141674270367764),(1816,990910679573217413),(1817,69822679588889),(1818,1585320400517308441),(1819,421967749342159458715783104809592705564676),(1821,1261061223655587860),(1822,16710893635),(1823,85771571437601),(1824,75264118773201901591314632),(1825,75263749797769335767507092),(1826,136904633729126),(1827,8117288054694178087052),(1828,1013430326977274009),(1829,8117540287063193264261),(1830,1148555359436914878),(1831,8301967182757513920662),(1832,8449455562006065258644),(1833,140202162692249),(1834,25502408733),(1835,3578997150457994027016),(1836,968375087236694163),(1837,9076798003793396162710),(1838,8449599694789078581381),(1839,1603336997177827369),(1840,1387137825644060713),(1841,65289927187903518518485139),(1842,9076770979996205965462),(1843,25502179388),(1844,7969898747490334834833),(1845,9187325323304106098740),(1846,1400686560898859058),(1847,972894631594926228),(1848,2287666511357552099350),(1849,1441205211233591313),(1850,210015244501047),(1851,9076626847212990808211),(1852,255046176163273530137538510873),(1853,8449622214436684669076),(1855,9187437916045448609949),(1856,9076798002144061571207),(1857,572017632325910560),(1858,8191327264457945718919),(1859,999917878962151559),(1860,1121518367436087431),(1861,9076838537839242788999),(1862,9076770979996205637767),(1863,4685909891720541601814),(1864,1720444883154165815),(1865,15089819494550180372486),(1866,999887088273317903),(1867,255044968012293734397450125334),(1869,1013430876934627488),(1870,1013431976446238877),(1871,1396185707164614678),(1872,8191322758109136871577),(1873,959366236768223379),(1874,2695489),(1875,215421516141055859897210675204),(1876,38387453493361538668937248),(1877,972894631259168916),(1878,12581143367518601535526),(1879,68010047175511386971357332),(1880,7932955736241568268438),(1881,8302007711856162185364),(1882,7969880750134456926341),(1883,65289927187904617560219783),(1884,9408807865323961450646),(1886,208915732537373),(1887,25502367789),(1888,1000287590490664064107017404438),(1889,41210611658986026705897795244264685713),(1890,8302034750497363517593),(1891,119311306506264),(1892,229251731570733),(1893,255046176679795871702692831273),(1894,999917878961578119),(1895,2576128491667288936085707345477676),(1896,67076719624221),(1897,1022438075987951764),(1898,136905774383158),(1899,1121515609998917656),(1900,1116979029519540358),(1901,1396185709043703846),(1902,3579091736498885025817),(1903,51177306242105847302383458256748167174),(1904,194067829268500),(1905,3579078225700204052500),(1906,999920074092650643),(1907,8265145765950108827744),(1908,851274898043265171),(1909,122113314174699270299787296),(1910,12101501009351378804804),(1911,124833028351988749761298454),(1912,999917878961954963),(1913,11363649242107862130708),(1914,47834460495901),(1915,9076622342514455814294),(1916,68010010381126072934875289),(1917,15717068780757343856017412),(1918,119687567288493311217205314),(1919,1031424932129742981),(1920,1639370194458083389),(1921,262470492295739760873408970758),(1922,990909029500002437),(1923,8117526774614708363397),(1924,3726481016211514793992),(1925,13134536681430517702697),(1926,10920927384338698674184),(1927,9076653868811761819798),(1928,65894427121817113412665477),(1929,17114792032),(1930,121508719853723),(1931,1540282755446136851),(1932,1441205211233689625),(1933,10773132750418941878293),(1934,1819524075560099884),(1935,1842030525804879918),(1936,124826276812127629019258942),(1937,97020982960991158001016894),(1938,4685743240939995267092),(1939,32439284269078),(1940,21542985788),(1941,69822679744541),(1942,14647097636781151133702),(1943,2150190453584401461496005454520324),(1944,29319144629539087008972825),(1945,9187478468785342161058),(1946,32039854985043497655443502),(1947,107598198429891477224464425),(1948,1441205211233648665),(1949,108202661339699891323461673),(1950,999917878962077849),(1951,3136189716049103593478),(1953,572010484828962848),(1954,15237474523479968129046),(1955,572010484828962841),(1956,186922815889476),(1957,616561847453757594453954560153),(1958,67102983902946036691419280),(1959,1878068120661958733),(1960,8117540287059971874949),(1961,7969700589106596290695),(1962,1612356293946564646),(1963,208912645726268),(1964,14647106643980540108804),(1965,12617996332615961337863),(1966,136899398991896),(1967,609126650177158998776142250116),(1968,17614238560735380225243086713983975468),(1969,8296352310013454361379438493581316),(1970,631418941572030871145016434838),(1971,1531279404348096589),(1972,53803323994527483543601180),(1973,14094852773211485651023),(1974,208915397386285),(1975,732949363068065805943653335046),(1976,10330361342607443001351),(1977,15348082927576656674823),(1978,1720444884832075831),(1979,1441184869329002535),(1980,175924612145169),(1981,11363649242107258052628),(1982,1387164214124453908),(1983,1387137825308483604),(1984,10920963408737201324040),(1985,7305658333200229924999),(1986,8302034753247350333585),(1987,9408695262138332397718),(1988,1992356458997481521156),(1989,1013431426018943123),(1990,1216014784571498502),(1991,208912377225276),(1992,1035923583082487951),(1993,1107989974287311011),(1994,12101455965657785245703),(1995,13208364209364596613161),(1996,807160482324201356930176049158),(1997,136903559741526),(1998,855785096552431751),(1999,1819512527802261548),(2000,1477232909882040388),(2001,74960779977662785447960598),(2002,7969822190145161560087),(2003,981897982156013608),(2004,1603340847884836900),(2005,67102135271651103980306574),(2006,1013423726082072711),(2007,59243416400319521383055493),(2008,25502253109),(2009,1711537187218432036),(2010,92369446215720),(2011,85771570913305),(2012,12617964804669790674951),(2013,9076626847213997441172),(2014,1603338098971279396),(2015,8412399899736201928725),(2016,1148555360443424943),(2017,1148555359436914863),(2018,88520954478620),(2019,88520953921552),(2020,108202661326193491427246103),(2021,756693258352263196),(2022,2287666498711490560008),(2024,9076811514592278274198),(2025,14315123785353289572356),(2026,8302034753246343667857),(2027,105015642783906),(2028,57430433499270498303000721),(2029,8449613206687674122437),(2030,6678405983748827086872),(2031,17614238573116594265094239237217361926),(2033,93702598165064096694992915),(2034,262474421489161483201370275844),(2035,855785096552456327),(2036,999887088273965119),(2037,68009493773203469805756551),(2038,1008906931979452512),(2039,15089819494548301324294),(2040,1878056575655624781),(2041,455608181404255965173260918805),(2042,16710983776),(2043,75263934134592488791523476),(2044,186922681139219),(2045,2150175606767665305966606035451932),(2046,136351724003460),(2047,113810192081032),(2048,31133566489237843035340822),(2049,3800421137435417001991),(2050,55528357437472),(2051,1116978479696093205),(2052,1013428677709635731),(2053,1396185707164639254),(2054,9371648620261259255829),(2055,16710942820),(2056,10330613552982870097937),(2057,8302007727800288780421),(2058,1010197459362780702218998349890),(2059,9187455922190305001496),(2060,837764099563708551),(2061,1117003218775326857),(2062,38387195256953955764576297),(2063,557130448407167381872800047239),(2064,18135842811238431282331656),(2065,614084758006532751171349880980),(2066,38386863039906499495460884),(2067,4685896366076239069216),(2068,1008892084880678937),(2069,7748194942240954539450896461873196),(2070,12986944728737727643665),(2071,7969822202790015082632),(2072,9187451426842921345160),(2073,616561847379731896039025410102),(2074,1148540514217558056),(2075,10330568516987066195975),(2076,2150158270771006118239079124811820),(2077,6896712543703238274698767224741908),(2078,9150274191577006022788),(2079,136901412257846),(2080,1261048029516038161),(2081,1144051203006300232),(2082,628933990896997336276363714585),(2083,9150409305613543809165),(2084,1130507972356915350),(2085,767554863178799545422083964932),(2086,1261023840260243476),(2087,8191340761509577040022),(2088,1026937276964839565),(2089,85772108308513),(2090,972895730905170073),(2091,10957820880733260390441),(2092,65287897906426778783719557),(2093,1724912745834659862),(2094,6715317451105015078933),(2095,8412417914134711410709),(2096,255041944849045820856086970372),(2097,986407079945412756),(2098,74355690216365974753656982),(2099,7859114702455671259283),(2100,122113314269300151577575456),(2101,1013427027301343385),(2102,1121476580557750398),(2103,68007870329103000978653317),(2104,8191286718314249896081),(2105,1013423728363749521),(2106,11806353090425982754833),(2107,1387141674538803220),(2108,572010484828979232),(2109,9150544413602230616196),(2110,1333105624627838993),(2111,1031444175731146949),(2112,188022797295683),(2113,3468379739159299039239),(2114,89462466222551896017911816),(2115,84122371457159),(2116,75566055071188231870718099),(2117,887297097254158469),(2118,1387154318989631524),(2119,122406174444905658178486278),(2120,11363649245956488470569),(2121,18135916674775919785852948),(2122,232759023736076107084845989908),(2123,609131485068645592466734481503),(2124,84628386433217748785111057),(2125,1117002668414541833),(2126,75263491408232769402355860),(2127,13134536697924534214661),(2128,26296350433634148407255060),(2129,990910679572979859),(2130,6641530511650326749316),(2131,981900731069595794),(2132,12618036865012607639574),(2133,8194885793540530644027615652159513),(2134,973052910991602402545413726274),(2135,918830541989707921),(2136,122113314174696520581120029),(2137,1441221702901375008),(2138,1441182120482775072),(2139,1108007568621101203),(2140,7637870875408476635281),(2142,117108525670452),(2143,828746454008995975),(2144,7822320299544079278120),(2145,10330415394599735599109),(2146,631416522096983577911708770449),(2147,42373645526096368761749253812720402577),(2148,25388807397082652290990086),(2149,999917878962077875),(2150,812186592452325406393152118854),(2151,15089733919008555704326),(2152,99135717629532080812924953),(2153,3300654585889090928967947576314385321760595986),(2154,21103644623539124252712787714802597892),(2155,8117540287063797244057),(2156,11437553330685045284889),(2157,262463237855234218180017823750),(2158,9371617095063800545304),(2159,9076770979995400216723),(2160,8301994215351803682964),(2161,51513264173823492832552645276297535510),(2162,1144014372185038888),(2163,6198808640130958819360),(2164,569514685130579030131716055190),(2165,54500497985454437489177164987538407430),(2166,6789217068524472270909),(2167,1148541614467752086),(2168,279253417023766550),(2169,59376849362961),(2170,14942245541958624911366),(2171,123160135065756),(2172,8302025743299115630788),(2173,69825498374173),(2174,9187491975735597891741),(2175,11806488217656794357777),(2177,9187455922191244787752),(2178,7896021699202881994838),(2179,7859159753297432559769),(2180,7895895594564756512854),(2181,14499438108649850052614),(2182,7564070381717485133959),(2183,21542830140),(2184,65289410570969868984828037),(2185,534854480019712092009903071380),(2186,229252201357348),(2187,55616491349508641578876944),(2188,17047543934),(2189,2924897),(2190,58492928527080002236423593118786592788),(2191,126034427787417572067147782),(2192,13134568224772871036973),(2193,1121518367436087494),(2194,963886874261626905),(2195,571987392802848790),(2196,990904631117979781),(2197,1531270608053706825),(2198,4685743240939995136020),(2199,1585336894332985417),(2200,7969952819276588228761),(2201,6896281735733863701920086403203078),(2202,116561655931021),(2203,7379368705414207340568),(2204,15101132872),(2205,9408771827179080302737),(2206,1711543788449021997),(2207,1121520014555553928),(2208,1117016417478811854),(2209,8191210155471317213326),(2210,10330559509787341668357),(2211,9408825870374407446678),(2212,118211393167513),(2213,972895730905194649),(2214,10367642179909597126688),(2215,69520614221782105707487377),(2216,2287580933617575141384),(2218,959359089606369320),(2219,963883583445459078),(2220,65893984197272071578943528),(2221,609126650177159000425409749141),(2222,102762605759835960454053894),(2223,3726652177190167846972),(2224,140202632208507),(2225,122406949352292283289100309),(2226,193520556703769),(2227,572010484828921881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751764 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24841dd82a3122d 0x246c02f89190c6e 0x400c79642a3855a 0x29244888efd0676) (w 0x248c4898169030e 0x400c7ef43bb8a0e 0x113e283833b1ff6 0xe9c7e583bb0381)) (q (w 0x3584540844f1222 0x248c48982a307b6 0x246431b8921098a 0x224156891b00be) (w 0xe9c64e8a568113 0xeec7968911008a 0x35845408fcb089e 0x2484491891307b6))) (q (q (w 0xc1c04442a38c6e 0x246431b89210342 0x226156891b00be 0x45944ee80690a01) (w 0x1f743a088090356 0x150c3b887f913ee 0x3f942df8efd0f12 0x85c524812f0242)) (q (w 0x8f45d2882917da 0x248c4898089112e 0x141c31b8921098a 0xab448d805f1232) (w 0x282c16085f08113 0x1d0411e8ba5034e 0x286c52e880b0fda 0x54402942c19236)))) (q (q (q (w 0x304445c82a3060f 0x297c0c587d30b72 0x1ebc49189131dc6 0x276c55b885d0fda) (w 0x248428387e313ee 0x286c52e880b0c6e 0x46c16088971236 0xa8e1ed8a808317)) (q (w 0x8dc45c815100a6 0x46c16088970316 0xab402f89190112 0x8dc6ce405f898a) (w 0x14c0a888b91f6a 0x202c42e89db0546 0x297455b87af13ee 0x141c50d87ed0fc6))) (q (q (w 0x46c31b89211226 0x17dc26581ee8113 0x1c04606880b0e66 0x54c45c82370296) (w 0x22448c8a8522aa 0x22608d89231226 0x52e73285dd1f4d 0x144c4718e81031a)) (q (w 0x452c7d3418b9232 0x2442156c5650c5e 0x8dc69e83bba1ce 0x1784742444f9172) (w 0x113c494893d1f4e 0x5147da87fb031a 0xa8c029815502a2 0x246c34c85650316))))) (q (q (q (q (w 0x22608d805f0112 0x6640cd8e110775 0x38447da844e82a3 0x3e9c2f1854b090e) (w 0x1b8c49481511702 0x8f402f8b9700a6 0x54634c8089112e 0x144c34c814b1869)) (q (w 0x244489380528297 0x5a40cc819b1c26 0x36f20a5c23d0296 0xcec7388ad707ea) (w 0x57448880531172 0x9740b4819b1c26 0x23642f28c351d12 0x455434c8897047a))) (q (q (w 0x17c44b814b1252 0x52e04481511232 0x8a20a8cbd900a5 0xd5a0c5c22b03e2) (w 0x246c160891922aa 0x7fa0f8c23d0236 0xb0c654805700b6 0x18dc1d08acb1926)) (q (w 0x24645d281f10d32 0x45620ffc169112e 0x34411181d503ea 0x2fe20face11048a) (w 0x7fc488823d21ce 0x440c08d8bd310ea 0x7c40a585590a72 0x2e940fa8089112e)))) (q (q (q (w 0x24645e9887502d2 0x156429c91030236 0x22444b81f10296 0x18f449441f580be) (w 0x244c0fa85b90bca 0x8f431b89211246 0x7c40a585591232 0x30020fac089112e)) (q (w 0x13d439c8d411b22 0x69c33985092182 0x7d45f68a97061a 0x8f408d89231226) (w 0x246429c91030ac2 0x225c0f8814b0ab2 0x13e455641f58112 0x440c48c81f5087a))) (q (q (w 0x7c429c814b0ab2 0x46c0448897047a 0x1bc24b8bf88113 0x18dc49089231226) (w 0x24a412d849e8297 0x20343e386e30296 0x199c21e8bdd09f2 0x18dc49089231226)) (q (w 0x192c48b414b8956 0x20e468b414b8296 0x7c646c8b811f4e 0x17c0a582ad112d) (w 0x245c33381a48297 0x379c6e5414b8296 0x62415685651bc6 0x8f445c8875112e)))))) (q (q (q (q (q (w 0x23641168237047e 0x41620d2c6990c6e 0x1dbc52741f58492 0x36420ffc1c10452) (w 0x3ed459c8b650d6e 0x2e1471581ff0486 0x202c3d78a5d1402 0x21d427f863f1026)) (q (w 0x141426187fb03ea 0x178c73290551d0a 0x6247d38de309ba 0x18dc49189130c5e) (w 0x2240d2814b0d32 0x24642b2891700be 0x1a640cd8c1e83ff 0x170c5b7860e84b7))) (q (q (w 0x24a48728cdf0c7a 0x248c31b89211226 0x225c5d2825b0dc6 0x6940a5891703fe) (w 0x7fe48c805f0112 0x3184154905b1ee9 0x2ffc25883df0ef2 0x1ad466f863d0b86)) (q (w 0x3c9c371892921ca 0x7c40b4819b1222 0x18dc49089231226 0x7fc2b081a50d32) (w 0x22448c81a50296 0x176c087414b80be 0xf2c889410f8976 0x449c5ff8053149e)))) (q (q (q (w 0x30d46e881691222 0x3e9a0f8c5130ab2 0x7c40ffc5910bc6 0x52c58a805f034a) (w 0x7c637189290112 0xdc01d8d4717a1 0x39040b481930ff6 0x225c0ff8c351d12)) (q (w 0x17ac31b891703e2 0x2fdc21d805f034a 0x696044814b162a 0x1fec41c81130a39) (w 0x236461a8e892246 0x116430381ff0d32 0x2fdc58a81a508ae 0x22402f86370296))) (q (q (w 0x225c26089108227 0x246c4948dc91c1a 0xd2c029414b8b72 0x7c66ec8b10834b) (w 0x29544948a231221 0x1bfa0ffc3db0bce 0x8f444b81d11b92 0x293c2b8911284b7)) (q (w 0x20a40f888970796 0x11c45888b0f0a0a 0x14c31b8921122e 0x225c52790be84bb) (w 0x97411f823d10ea 0x225c2b88f52855b 0x7c411f823d10ea 0x245c23882ad07b6))))) (q (q (q (q (w 0x225a156c6371242 0x8fc11e8875183a 0xf6c0ff81f10ff6 0x7020ffc4f10b72) (w 0x293c2b88c1d0296 0x8f443a88970bce 0x7fc12e822d047e 0x192c48b8471055a)) (q (w 0x16447d385b309e2 0x246c044805f0bd6 0x16e431b89210226 0x37c43fa81c683ff) (w 0x8f444b8a4f0ae2 0xab602988d9045a 0x1a44160c6191bf1 0x390c5418a410a6e))) (q (q (w 0xd2e0298a4f0ae2 0x14dc54182c119a9 0x24a2160c5310d22 0xe844888dcd0bce) (w 0x14c428a8fa70582 0xd2c44b86371242 0x15b412e434b80a6 0x9762dc82ad0696)) (q (w 0x8f4156c42f0359 0x11c411e81f08697 0x15b42b88917112e 0xf6c2dc86371242) (w 0xf6c2f3892a83e3 0xe9c50143bb847a 0xf5c81c835c889f 0x115e21084270632)))) (q (q (q (w 0xd5a22cc6b7166d 0x379a243c91b07b6 0x21d42f3908b0296 0x8b411b823f1172) (w 0x13c41dd8897090e 0x14c428a85171f4e 0x7fc12e81f10a6e 0x246c044805f11b2)) (q (w 0xe9c422414b8226 0x1064488823f08e2 0x40d449489150646 0x248449189130486) (w 0x22e45cb88970c6e 0x381480b41f19ac2 0x2e5c81a81f11252 0x225a0f8c6371242))) (q (q (w 0x3eec0b481870e52 0x2454488869b0742 0x1ad420c8ed108f2 0x248448990351252) (w 0x7c402985b90c6e 0x22402f814b1232 0x1ca20a5c1131236 0x3ca0f8cb0f08f2)) (q (w 0x14dc3fd8f510076 0x15c47a9822d1dca 0x225c11b88b90296 0x22411f8875047a) (w 0x29fc6f280f283ff 0x351a12ec0bd03fa 0x8140e887fb012a 0x3d4c2f580bd04ba))))))) (q (q (q (q (q (q (w 0x35c0ff82371172 0x225c04485710296 0x8fc43a822d047a 0x450c19582fa83ff) (w 0x288c49481ff0816 0x244406b88d907b6 0x246c0a58f53058a 0x258c11b88b90226)) (q (w 0x8f444b80890ae2 0x18dc11f8875045a 0x7046ed8dc883ff 0x15c40ff8053149e) (w 0x8fc43a822d0112 0x421a0ffc23d112e 0x40c494840b017a 0x8a41d390171222))) (q (q (w 0x1fec6e490bf1ea6 0x8dc45c822d11b2 0x21d406b823d112e 0x12047728c1d047e) (w 0x17ac06b81ff1232 0x224089891b0296 0x8fc43a82371172 0x33fa0ffc23d112e)) (q (w 0x97645c8875012a 0x1e4c20f8d8f066d 0x6fc80b815f0f4e 0xf6c44b86371242) (w 0x30e43308efc82bf 0x118c30d891f1c06 0x1dfc0af80a1122e 0xa8c2058f2d05fa)))) (q (q (q (w 0x1a3c50c900307b6 0x244402989eb0672 0xb0c4b6825b0232 0x34406a85930ff6) (w 0x413c111832907ea 0x2464283825d1b92 0x248446c89231226 0x8fc43a822d0c6e)) (q (w 0x3e9c0ea823d112e 0x57e48d82371172 0x3e9c0af857120c5 0x8f445c889703fe) (w 0x44c044805f046e 0x13f45b2405f8296 0x3d3c405414b8cc2 0x304435a863d0be2))) (q (q (w 0x248c48986e31252 0x17c48d86371242 0x39d45fc415f8226 0x24442f888091442) (w 0x1e7448c8571195e 0x121a0ffc1e31f96 0x7c212dc05f0226 0x14c41486e31822)) (q (w 0x57c0ff889704b6 0x246c31b89211226 0x22602f80890226 0x2247da83571235) (w 0x14a02fc11300be 0x19d45b94089977e 0x44e1ec8b51046e 0x57e2b5815711d5))))) (q (q (q (q (w 0x7c63f6885f1715 0x7fe0f8874f03dd 0x14a12dc3eb00a5 0xa0c029425d851a) (w 0xa361d680528507 0x14a162c37100a5 0x278c029432393c2 0xd5e1b780528653)) (q (w 0x14a1b7c3a100a5 0xdcc029415982b2 0xdce1ba805286e3 0x14a1baca2500a5) (w 0xd4c0b143a193ca 0x56e0ad805282c7 0x14a0a4c14900a5 0x5340294145828a))) (q (q (w 0x5560aa8052829b 0x14a0b0c16100a5 0xea4029436986d2 0xa2614480528753) (w 0x14a1cfc39f00a5 0xd240294347868e 0xa2e14580528693 0x14a147c28f00a5)) (q (w 0xd4c1da42938526 0xec61a983b0875b 0xa6214ac3530529 0xd4c1f7429986a6) (w 0xeee1a983ec876b 0x14a1b3c36700a5 0x1e4402943eb973e 0xfbe7dd805287db)))) (q (q (q (w 0x14a1f4c3e900a5 0x31f40294463965e 0x121e65c80528903 0x14a249cc7f00a5) (w 0x2f0c02944979902 0x12ce5ac80528957 0x14a25bcc9f00a5 0x31a402944c39926)) (q (w 0x1406648805289e3 0x14a288cccd00a5 0x343c029453b90a2 0x2b605680528ac3) (w 0x14a2c8cd1500a5 0x371c0294593913a 0x178666d80528bb7 0x14a307cd1300a5))) (q (q (w 0x3944029459b8b36 0x186671280528c27 0x14a355c86300a5 0x3a8c02946b18dfe) (w 0x1bfe3eb80528ddb 0x14a388cb3f00a5 0x39fc0294729952a 0x1dc673180528edf)) (q (w 0x14a3bfcddb00a5 0xd4c0b3479193fe 0x1e76783805282cf 0x14a1b6c36d00a5) (w 0x3bdc02947d79bee 0x1fd677f80528fbb 0x14a3fdcf0f00a5 0x325c0294829958a)))))) (q (q (q (q (q (w 0x20ce1a98b869063 0x14a41ccfdd00a5 0x2a2c02942dd85ba 0x214653d8052908b) (w 0x14a431cc2f00a5 0x17ec0294115822a 0x21d658c80528bf7 0x192244bd0ed00a5)) (q (w 0xd4c852464986a6 0x22e61a988f0913b 0x14a468c8e500a5 0x2b3402948d9a20e) (w 0x2396851805291c7 0x14a475c3531851 0x240402948f1a226 0x241e54680529203))) (q (q (w 0x14a383c3530e0d 0x392402949119996 0x245e56580529227 0x14a387c70f00a5) (w 0x32f4029491999aa 0x24868ad8052923f 0x14a491ccad00a5 0x44140294905920a)) (q (w 0x224e44980529253 0x14a1a9c3531131 0x250c02941af835e 0x1e3e3c780529133) (w 0x14a495d0c500a5 0x2a0c029493da18e 0x257e67b80529287 0x24a2029c2c100a5)))) (q (q (q (w 0xb060e081c50126 0x3dc20b3c1671be1 0x20044f3492982de 0x3eba400c6b50db2) (w 0x1fc1174963829e 0x1b0c1a48692845f 0x15542898c788693 0x251e2b5894692db)) (q (w 0x263a343c69f0d0d 0xf445f249bf9ae2 0x278e2f28f3c93c3 0x24f649e822707d1) (w 0x27960778e950849 0x41ea2f9c5f31d79 0x155c4fa49eb9c96 0xe7c19449ff8a26))) (q (q (w 0x282e08e8a0e9407 0x330c3a088130195 0x3b4250cca0b12f2 0x28045dc4a258ce6) (w 0x217c3684a419542 0xf6433a8a2f0e16 0x297e2898a68945f 0x157463d8e311139)) (q (w 0xfc00c4a6b8a26 0x58c514854b002e 0x157433f8e31113a 0x25ea01fca5f0a26) (w 0x320c00a489d8dd2 0x120e241855d1452 0x642e6803f1cb5 0x44472810b1452))))) (q (q (q (q (w 0x25ea01fca5f0aba 0x144c2ae86991c62 0x2272085c03f14da 0x42c5358a6d0dfe) (w 0x120a01fc03f0baa 0x22542978433031a 0x15740d08f05028e 0xfa085ca5f0a26)) (q (w 0x1574298810b136e 0x64c514403f8a26 0xfc2d385a10032 0x12a47668a9c8217) (w 0x28ac25c41938a5a 0x242423f85130326 0x42c01f855d14da 0x1ba48a085d10dd2))) (q (q (w 0xcd43d1403f807e 0xe0433c8cf28217 0xc148904193957a 0x11fe34282c48703) (w 0x3e02241c11b0589 0x6340df452d84da 0x39c2297c0930ac6 0x33a22d0c33b07b2)) (q (w 0x302c4c187a71016 0x21744078ce69457 0x297e7948b9516be 0x29ae1ed86b5047a) (w 0x269253dc2a515f9 0x260c79b8a838c82 0x207461888831556 0x1b3442f88590f5e)))) (q (q (q (w 0x1ad41ed8b97114a 0x4422542ca7b129a 0x92484e9031028e 0x302c3d38c311106) (w 0x15c40c38641134a 0x192c5154a8b87b6 0x22941ed89651352 0x253454289931516)) (q (w 0x26b448d8a8314f6 0x269c31b89ac9457 0x110c1b04a2b9456 0xb4c0128c5686c3) (w 0xa941fe87ce804b 0x2a1663382a29507 0x108a545c64d1359 0x1b8c4d64a8d9e52))) (q (q (w 0x2a5e28b8972952b 0x26ba54ec6971fa5 0x207c7de4aad952a 0x2b2e1ed8ad0958b) (w 0x28ac19483f51519 0x9244418335045a 0x90c67c8a8b1236 0x1a6c1d380b51346)) (q (w 0x26b45708187135a 0x33e41168ae2951b 0x90c546894d135a 0x315c015844c951b) (w 0x2ab2226c33b1de6 0x2a2c05a89a31456 0x120e13584829457 0x6bc0538d8d1b35)))))))) (q (q (q (q (q (q (q (w 0x71c6f885ad0406 0x33c483180530382 0x2a2c0d089931dae 0xc1c4d6828d151a) (w 0xcc48958a8880a7 0x2674168867b0682 0xa941fe8aef1582 0x25343b38a2114ca)) (q (w 0x380442f885310b2 0xf2c1f48ae5062a 0x26a41628e6b04d6 0x246c146896511e6) (w 0x28ac35a83071516 0x268c4d68637134e 0x10741684203816a 0x1da4407826b17ba))) (q (q (w 0x1e5c3cc837318c2 0xf2c1ef83d10b7a 0x2bbc59587cf15ee 0xd1c4a682a507fa) (w 0x26bc35a82030672 0x25941838053152a 0x2d44d18a2b051a 0x269c545891b092a)) (q (w 0x2b82029c9ad0c6e 0xd1c4a682a515f2 0x2a2c48d8a2b0672 0x33e44d68637134e) (w 0x268c02988c7046e 0x120c45a4203816a 0x13c43eb44839c52 0x207424189931dae)))) (q (q (q (w 0x1804572885914ca 0xa3454681a1134a 0x18dc4d38a8b1456 0x33e44d68641135a) (w 0x2a544d7820300a6 0x80c5ff894c8407 0x33e411b8a95135e 0x2d44d18053118e)) (q (w 0xb042ed8a2680a7 0x2a340298983154a 0x14e4d68a2b051a 0x419a05ac4610f39) (w 0x6941ab4203834a 0x120e18381c68583 0x1c020bdc34302f5 0x145485344f187ce))) (q (q (w 0x1845d645158a2e 0x506340814080c3 0xa94340c6331395 0x330c08e8cd08faf) (w 0x7a4013836291e7 0xdc2013ca3f1542 0xdc20f4c25b04ba 0x13fc4cd491b851e)) (q (w 0x289e05f8ce09337 0x2aba515c0b71b19 0x1ba44934a8b8b5a 0x247402f8926951b) (w 0x56c106405f951a 0x6340de491d816e 0x4c402649278116 0x10f427c849c809b))))) (q (q (q (q (w 0x27542758c16951b 0x1148ae44eb9b22 0x146c0ca8552952b 0x13546c44aad8d4e) (w 0x457226ac5b1226a 0x131c81d45b19e5a 0xe7c1f74aaf8a52 0x13841ed8a04959b)) (q (w 0x29745008b3c940b 0x183488a4ad18a0e 0x28041ed8fb10fca 0x39c07484268c1b) (w 0x3a62e6885681cf 0x8840e88c1d12f5 0x110c56287e895af 0x1be45ca4ac59c52))) (q (q (w 0x25bc4bd4ae3a186 0x242447e83e9108a 0x23f62028fe7068e 0x23f47fe815b123d) (w 0x25c046897a91fb 0x5745bf491f80be 0x140c3d890cc92df 0x103475847b18fa6)) (q (w 0x30ea576c19d0576 0xcf41de4afd8066 0x2c3e0409150877b 0x1274010804b0275) (w 0x6441cd4021894a 0x135626a820c8097 0x90427d80e5093d 0x14f43a887d31e06)))) (q (q (q (w 0x3ee45378f590b8a 0x2194210841f2016 0x1e9c3c987c50fe2 0xf6c09c81251726) (w 0x40c35a8c430a0e 0x4082072c2a313f2 0x2b8a081c12d00ee 0x1ebc3a0876706f6)) (q (w 0x127e02884a08483 0x26e227dc24920e1 0xa2c02f47518aca 0x2c5634883568517) (w 0xb02424c84919e5 0x63c3ee42c1828a 0x60c0c6897a9633 0x16458a854e964b))) (q (q (w 0x278a58ac18d0386 0xf845f84b2f80b2 0x924121888d11a6 0x278c547898f167b) (w 0x2400881a1112a 0x6fc34f8b15149e 0x2c56029818d165e 0x2cbe2e9824b0b39)) (q (w 0x14c5978b151371 0x270c1358a58962b 0xea61d4861306e6 0xe7c7af88930aa5) (w 0x440d08895068e 0x35ca309c18d0012 0x27f4500880f0f4a 0x22323ccc7930f32)))))) (q (q (q (q (q (w 0x2cfe19a8b2f991a 0x2d665ee8a470be1 0x41439a8f9f077d 0x44ac40387bf0cf6) (w 0xefe16c8a470b96 0x10f40828a250041 0x280452e89ed2256 0x45746a283bf1aae)) (q (w 0x297450087c71c56 0x204c405880d0f5e 0x273c16c879916b2 0x30ca082c6d3008a) (w 0x3bec19683fb053a 0x3afc22289d507c2 0x27046d88ad91a8a 0x2974500915d164e))) (q (q (w 0x2cba1dfc6b7095a 0xefc08245cb8c7e 0x1092082c045139e 0x20407743bf967e) (w 0x334068888d066a 0x13d41df83f50452 0x202c3d78723020a 0x6340d085cb1026)) (q (w 0x2cba082ca4f00a6 0x6e40dd8105047e 0x267c2af89b9154a 0x1a7c30989590ab6) (w 0x2044f2410580a6 0xea402f8b3d066a 0x204c40587af0e46 0x223411f84ff0c7e)))) (q (q (q (w 0x17940c68105217e 0x157c4dc855b133e 0x4160298b15154a 0x6366258dfb05b9) (w 0x17a0dccba7133d 0x193402f40918122 0xefe1528b7c8753 0x159431b81831bc5)) (q (w 0x172e0a989468307 0x26e2309c3e70da1 0xe7c25b47358c6e 0x178c77344b7831e) (w 0x203632189b08f33 0xc1c288892712f5 0x1de2493c1891c12 0x108421383f90662))) (q (q (w 0x2db23bcd0b31e3e 0x251e114822501a2 0xfa2080c0290201 0xd1c7c983930566) (w 0xd470549e5880a 0x20ec16e80b715b3 0x20e40c884630956 0xd1c1b7859302a2)) (q (w 0x21bc82988b10822 0x8b411b823f090e 0x159c8094b15912a 0x229c37288b0965f) (w 0x3e42372c487162a 0x104411487fb01aa 0xddc7db8f690bb2 0x1a84369822d068e))))) (q (q (q (q (w 0x3d923fdc6e50462 0x296a3fdc7fb068e 0x1fee1a387fb080a 0x1fec20881511371) (w 0x3ca3fdc6e5047a 0xb0c30c80d50a76 0x56c0cb83470716 0x26e2079cfed016e)) (q (w 0xd1c079839306de 0xe82079c4110d42 0x1044079840513ca 0x1a8446488851fda) (w 0x8f411887fb0dce 0x3ce11686e50472 0x1b9c31b823d1371 0x3cc31b88b101e6))) (q (q (w 0x8dc00d40f3890e 0x40a4453401b907e 0x8d444643a1a0a6 0xe5c34d88d30a77) (w 0x61c1a3808b00ae 0x141c10e46e5873e 0x2a1c4eb89ad043b 0x6f489f811b11a6)) (q (w 0x3eb47f58ef90dca 0x22541cf80f3045a 0x25ea372c1870342 0x6f489f8155028a) (w 0x215a3fdc187073e 0x12d425c84bf0dd2 0x68444a8155028a 0xb0425583f08973)))) (q (q (q (w 0x15dc4bd86b103b6 0x3f5c70b42c1812a 0xd1c38884ab04d6 0x8d4160888c87e3) (w 0x3acc449857711a6 0x61c37287fb0972 0xb061cf822d068e 0xd1c22a84ab1fad)) (q (w 0x3f5c23f83288973 0x12e44bd8323006a 0x3fdc46888930e62 0x68444a839f030e) (w 0x2322160c2c1060e 0x218c71f8885046a 0x25401a847f0fba 0xe7c1168155037a))) (q (q (w 0x61c16081a1112a 0x12e4398883e8dcb 0xe7c18381bd1126 0xfba3eec1a1112a) (w 0xe7c4dc87fb8d36 0x268a4f2c2c1030e 0x1d4410ec995043a 0x5640a2801b1bd2)) (q (w 0x8d444289e50236 0x8b44dd87dd1192 0x61c160839f01e6 0x11c45c647518dca) (w 0x15942bc88c7226e 0x321c6f488cd11a6 0x29e471f88d50036 0xd1c08d8307028a))))))) (q (q (q (q (q (q (w 0xb040d0839f01e6 0x6e11b86e5030e 0x6c3fd823711a5 0x3ce1cf81870ea2) (w 0x12e420680d515ad 0x22541a38591111a 0x8b40de823f0342 0x61c3a8801b0ff6)) (q (w 0x3b0a25cc0f3073e 0x3cc25c888d124e 0x1d4411f801b0ff6 0x61c160839f045a) (w 0x120483782048037 0x8f444240f3816e 0x8fc453420590de 0x31b441f42c18472))) (q (q (w 0x3f5c0ad8149017a 0x1a6c0a887fb072e 0x12061a388f71372 0x3f5c41c80bd18d9) (w 0x1a6c0a887fb072e 0x120411e88951162 0x8140f1822d068e 0xfa2240c01b0582)) (q (w 0xd5c16280b715b2 0x225441c883b0973 0x12e2372c1e3068e 0x8f447b8fed02b6) (w 0x12040cb81910dca 0x8b41a382c1040a 0x2dc07c44818036 0x1ba47fe44b981aa)))) (q (q (q (w 0x3ca25cc4b90dcb 0x3ce1f486e502b6 0x3cc372c6e91211 0x3ce11684810972) (w 0x6c25cc6e91161 0x1ba444647518902 0x3cc3a8c7510472 0x1d4424040f38902)) (q (w 0x1f7637484808ea3 0x115414f80bf03f5 0x3446048fd71916 0x2fc42b47fb9212) (w 0x1a0c161859f19c2 0xe4483988fd0cfe 0x20c63fd83291062 0xfa4191884512f5))) (q (q (w 0x1fec418840d1fae 0x3cc3a887dd1212 0x22c2079c22d0902 0x1ba4118c8d30462) (w 0x3ce00d80f30742 0x1e22240c4ad0b91 0x6c11844ad941a 0x22c22e4c0f306de)) (q (w 0x6e079836f0036 0x251c645825b1239 0x2474636897a8ea3 0xa7c05f8ce107d2) (w 0xe6c83982590ea2 0x9641054751868e 0x2f46048d8d0432 0x82e2068fd707d2))))) (q (q (q (q (w 0x2b0c05f8ce105f5 0x3443a8829f1812 0x24744bd8ffd128e 0x2fc14f47518416) (w 0x3e60fc80d501f2 0x36bc7fe47dd87d2 0x20e683980d71063 0x52410448fd84b2)) (q (w 0x23f43a8891d83a2 0x82e446820b0fba 0x82a3a8c0d10441 0x1724079836f045a) (w 0xdbc484801b0472 0x6c11e89b901e6 0x10ca00dc0f306de 0x1f1486840f38dca))) (q (q (w 0x1726320897a8417 0x341c328c65100bd 0x1b8c402863d0b82 0x18dc44a8817047a) (w 0x20fc21984290fb2 0x1314233880301e6 0x1b32214c97b08d2 0x315c40f885b04c6)) (q (w 0x10ec326805f0002 0x205c3fe80f3107e 0x144c13486b30c6e 0x204448486990852) (w 0x3ce21988950866 0x2422131c8950865 0xbb2134c4330c96 0x23844f88c5706de)))) (q (q (q (w 0x205c86882b50f8a 0x1ff4219843b0c6e 0x25ec13180f30852 0x24241d482690ffe) (w 0x3ce4bd86410866 0x2f2a131c64f00bd 0x20fa134c69f0312 0x178c74344298002)) (q (w 0x119e2ea87988867 0x3902102c2c10409 0x93c08642c18c6e 0x11a61278e08821b) (w 0x1cc231ec2452219 0x574788464d8322 0x6be0d881ae82bb 0x3e12087c69f021d))) (q (q (w 0x2544b141b18b56 0x1b961cf89208c9f 0x2752227c69b089d 0x93480f47318caa) (w 0x1f661ed88968f33 0xf1a201c66b0805 0x195c58b43c78556 0x195632a8d908caf)) (q (w 0x24aa236c5bf08d9 0xf6c52047dd802e 0x9e099802690b7 0x2a9a203c4071855) (w 0x93c6f348978d6a 0x23f6122893c91c3 0x17a142c28500bd 0x191402f42838506)))))) (q (q (q (q (q (w 0x18ee31d805e8c8b 0x17a1d2c3a500bd 0x29402f409f813e 0x26e04d805e814b) (w 0x17a04bc09700bd 0xa2402f408d811a 0xe8e1d1805e8513 0x17a202c40500bd)) (q (w 0xacc02f42db85b6 0xae615c805e8567 0x17a143c28700bd 0xeac02f42b7856e) (w 0x17e16f805e8757 0xa5a161c2c70585 0xb1c14a4297858e 0xa661638298852b))) (q (q (w 0xeca055c2c70155 0xb1c05342df858e 0x2a616380a8814f 0xec21d6c2c70759) (w 0x8f450c42c7858e 0x4ae095911c8763 0x25ea1d9c5e50d0d 0x1c450846878752)) (q (w 0xd1c1cf88d89243 0x11c420c906c91b3 0x204441f87ff1006 0x15942bb85790ae2) (w 0x15de4bd8637102e 0x15e648a83e11445 0x10dc34c81890a9d 0x6844bd8895086a)))) (q (q (q (w 0xb2c408454f8aee 0x3cc48088030a9e 0x18dc44a8437102e 0x19043fe86870342) (w 0x153e4bd864b0ffe 0x212c5518f731e7d 0x9d422185071562 0x3d2a425c3db0cbe)) (q (w 0x204442588030dd2 0x205c079865f04c2 0x225425f84b5086e 0x1ffc2bb81a10c6e) (w 0xf6c32087fd0c96 0x41b44bd86870a9e 0x2e5c41d426192f6 0x10d469744b584c2))) (q (q (w 0x2bec5ff8265102a 0x10d61ed8bfe84cb 0x201411e83db04c9 0x20fc2ac86990dc6) (w 0x3cc5fb816321fa 0x20ec25a88030a26 0x41a20b1c97b04c2 0x2012132c2391aba)) (q (w 0x20ec11e86e31e86 0x227441f83db04c2 0x2d920b1c1631022 0x12c47cf84f90cca) (w 0x1e246cc44b58df2 0xf6c13d812d023e 0x153e78c8319047a 0xd5a0b1c16312f5))))) (q (q (q (q (w 0x24dc7a1811b0796 0xd1c1b786e3100a 0x1ba441f823d02c6 0x41b22bbc2611076) (w 0x15dc40a865f9b9a 0x98441d86e9107e 0x205a2bbc637102e 0x98441d86370cbe)) (q (w 0xb0c3434135826a 0x1b7c363839305e6 0xbb421b84bf0d26 0xd1c34d836f0dc6) (w 0x15dc4018135102a 0x58c4bd86370872 0x20ec3748428826b 0x1a1c09a816304c2))) (q (q (w 0x438209ac97b0b92 0x94c07e42ed8a2e 0x3d32179c0b704a7 0x66c54f84111d72) (w 0x2e404b80fc8853 0x12fe15b81348873 0x234c11881292125 0x7a22bbc3db1162)) (q (w 0x1be20f4c68b02b6 0x271a2e4d0f51ff2 0x2d6a32fc9cf0c6e 0xb4a343cc051242) (w 0x1f143b28071093e 0x25fc628835a893f 0x365c27c84df067a 0x110c78684a50942)))) (q (q (q (w 0x49409c86f904ea 0xcf429344a58cee 0x17fc31844df84ea 0x110c3c5881f1696) (w 0x42447bb82b08a4f 0x11bc4e586a30a4e 0x1bc43ad87a700a6 0xa6c37c8d9708d6)) (q (w 0x9d424f84df0d0e 0x4e43b283db0886 0xb644e78677024a 0x42345c242b18342) (w 0x315c40f87e90f16 0x1f0424d82b108fa 0x127c25286771d26 0x1f141ed844304ea))) (q (q (w 0x68416c89cf0eca 0x207c785835a8563 0x14843f687e90e16 0x127454684f512fe) (w 0x1f141ed849f0562 0x4e413a8443139e 0xb1c05242b18cee 0x3eca23ec1c1037e)) (q (w 0x1fb455b870b10ba 0xb6c73b81348937 0xb6e1d1809b0122 0x4d2074c5d101d1) (w 0x3e00c8015001e 0xb0a00cc51321f1 0x28fc639449f81a2 0x129608d81ad0e72))))))))) (q (q (q (q (q (q (q (q (w 0x28fc0f744df8106 0x4192293c1ad0e72 0x6ac16981690536 0x11443e687410ece) (w 0x49c08e86fd0f72 0x10dc02283e10a4e 0x137c29a86830a2e 0x147c1358295068e)) (q (w 0x11c44bc89090c12 0x22c415a89590106 0x272c2b3898f0ad6 0x169c22d8019135a) (w 0x129476941278ad2 0x8c446981270c36 0x136c05780bf0182 0x20c2d3845b12ea))) (q (q (w 0x15ac4588567131e 0xb43d941278ad2 0x180c62282d7054e 0x20c2388b1f1662) (w 0x33a14ac7c721a2 0x1c741768135008a 0x234c3bb90bd018a 0xc847bc8d5d07b6)) (q (w 0x273c5788425076e 0x3c427283350472 0x1c7c26d80af01d6 0x8e419a82950f52) (w 0x147c0418127111a 0x15ac45889790c12 0x116c00c89ad1396 0x15a42b3898f0b4e)))) (q (q (q (w 0x14d200cc6330c8a 0xcc05440cf9232 0x40bc22a81348067 0xb5e0488134824f) (w 0xe42176c1430269 0x43a2190c2b7033a 0x1a9c2898e0f1cca 0x129604f81c4876f)) (q (w 0x7140e08eb705d9 0x137e63a82ed831e 0xd7a272c3fd1261 0x392a1afc11f067e) (w 0x169449c43c38786 0x149e4ff83c31b6a 0x15a60c2817f0269 0xd422ffc51b0c99))) (q (q (w 0x179421441d783ae 0x188431184ec86a3 0x13b637189b88853 0x14de2d6845b0a6d) (w 0x4d21dbc18f076d 0x18863488517089e 0x2af442f8e6719e5 0x346a318c7850e16)) (q (w 0x2af467986791aaa 0x383a33bc2a513fa 0x5cc49646879bbe 0x1b1e2308c3a8d27) (w 0x1b7e2a5874d0451 0x140238fc461092d 0xa241b9450182aa 0x18843ea475b82aa))))) (q (q (q (q (w 0x4d2310c159120a 0x118a3c5cf5f1b9e 0x1b6201ec161007a 0x144c34347b39566) (w 0x378402c8e0e8d0f 0x1f5634c86370a26 0xb0a3fec03715f9 0x65472c8395064a)) (q (w 0x8744644325869e 0xbea10ec11b060e 0xd341c887ff8566 0x12fa401c8c10812) (w 0x12fe52d8a57069e 0x4d2402c3fd01c9 0x8a40e881d32032 0x1d9c5ad4811844a))) (q (q (w 0x3cec55f8417105e 0x205623882a51d96 0x205e34d88f714a1 0x205c10e818707dd) (w 0x1b8c4dd85390d36 0x5d4899421d851a 0x141c4fc8c890712 0xff41dc89c91d5a)) (q (w 0x221240bc2a508e2 0x8b412480670216 0x2de2085c1c10386 0x56408581692152) (w 0xee440b89950ae2 0x8744a782a507fa 0x11c41d489b5051a 0x18dc4d9864b130a)))) (q (q (q (w 0x1142085c6e31376 0x1ee40f38b3b059a 0x1be437e8725079a 0x3e5c3358d871a5a) (w 0x1da43e4882b0f4a 0x27f40bb81751542 0x3945bc87930f2e 0x20541fe833b16c2)) (q (w 0x11c44da8969054a 0x140a072c6371366 0x19044d841e7898e 0xf6c1d4810b0d52) (w 0x1ec7c4421d8216 0xb0c8008825008a 0x61c70083970536 0xe9c34d86371366))) (q (q (w 0x26ec08580e5129e 0xea432589850dc6 0x26c433d83390342 0x242c10e40e58c82) (w 0x26ec08583db01ca 0x1c0441340e58dc6 0xcf413982a10c56 0xd741b18679067e)) (q (w 0x11c44da89691efe 0x192c4c286371366 0x42c1ed80e50752 0x26ec08583db1216) (w 0xa2c38840e58dc6 0x39607289b88217 0x150210ec3d320ed 0x31ba145c54309ce)))))) (q (q (q (q (q (w 0x255a0a0c3f50282 0xb361988d971f3e 0x2f40fdc08d03f5 0x91452a8c8b026a) (w 0xffc3358cb0867b 0x1408f884c879b 0x9d412f8362800b 0x2f9c4e8425f8a0e)) (q (w 0x4d21b1c17108f2 0x34406b83c38786 0x33643138da488a3 0x180463086d9146e) (w 0x9e430844e78d6a 0xf943318c4f0cc6 0x41fc2d68d6284f3 0x127e06a849e87cb))) (q (q (w 0x1846048809b02c5 0x189e0c0814507dd 0x101415b819d122d 0x1c4607289a28db3) (w 0x102a392c28310c5 0x21a400747b9a29e 0x8f400d889a902b 0xf2c08d84d49077)) (q (w 0x10ec89a87e50a52 0x35c00744d594ba 0x1ae41a0870c907f 0x1df43a18709039a) (w 0x4c09a41cd866e 0x4122006c017001a 0x1c9416e4013856e 0x44ec0074017949e)))) (q (q (q (w 0x120a386c249228e 0x15d40528a4f04a2 0xe3e1c7805e8907 0x37ea392c711114d) (w 0xbac1784743848a 0x1df606a82c285e3 0x152c344846b0ced 0xb0a426c69f0a9a)) (q (w 0x1a2c7264863864e 0xd2417d489586fa 0x56c65083708693 0x230612d891a913b) (w 0x49a0fac18903e9 0x1df4110412798ea 0x8461088fc28443 0x1df62ef81d511f9))) (q (q (w 0x1b82431c05b10c5 0x1d3247bc69f0d12 0x242647b82691d42 0xb4419c829b09a1) (w 0x3ec2268c26d1cc2 0x2422485cec91276 0x63c50149098bca 0x133626687309237)) (q (w 0x447a490c0711e05 0xcec730492789ea 0x1f946a284cc9257 0x13361ed8a011f62) (w 0x63c12789090451 0xf4c68c49098bca 0x24b639886c887a7 0x1be487a816b1c75))))) (q (q (q (q (w 0x2c2a498c3770fe6 0x2540b1493987b6 0x32406881d101fa 0x1c341148c8b044a) (w 0x4d249dc245030e 0x61c386493d811e 0x28ac04a88148e1b 0x255e2df902c928f)) (q (w 0x2f82164c3db0591 0x7440b1496380fe 0x2fc0468097040e 0x123a0b1c8690b5a) (w 0x36e24bfc74d1626 0x1662171c2e30caa 0x225416149d1a29e 0x295c345806305e2))) (q (q (w 0x10440cd859906fa 0x1814488834880c7 0x3ae43a680d520fe 0x144c34f85530452) (w 0x28ac4b742f1801a 0x1ee41784349848a 0x4d474581990aa6 0x144c34f82450692)) (q (w 0xbc60068bb50a22 0x39ba130c15704c1 0xd26289855b02b2 0xdf61d1818f0379) (w 0x914434883f01f5 0xdf23dcc09f0c0b 0xd3c3088135029e 0xe8c3538321072a)))) (q (q (q (w 0x30242f18faa8643 0x34122819b01ae 0x17b43bc84b0907f 0x128a2f6c5bd09f2) (w 0x193a251c49d1242 0x14421b82d304d6 0x10ec7818499008a 0x154c55685050a42)) (q (w 0x16f42f684a308d6 0x340c786a70b72 0x1c415382d280a3 0x39843548730886f) (w 0xe941d188b08933 0xbf41a687fe8947 0x20421a6c3950722 0x3405b80bd0816))) (q (q (w 0x1ebc38583d68c9f 0x1de6033860487af 0xff42108a750099 0x6b43bc888c809b) (w 0x90c1904779a082 0x270a190c18f07ea 0x19a475447ff8c8a 0x354244ac5c309ea)) (q (w 0x204c417886d1b02 0x13fc3dc888c9223 0x136026912c9243 0x28c4b7c6051119) (w 0x9e01387a693ab 0x27966c38bb70ef1 0x149c4f58aeb10ad 0x144c2ab861713ea))))))) (q (q (q (q (q (q (w 0x3b1c86b49eb801a 0x27d628985391162 0x3c72501ca550269 0xd3600683f5069a) (w 0x18a50cc4c5001d 0x3522031c00d0bca 0x47c6678241105e 0xc5c810810317fa)) (q (w 0x54c45543178c02 0x178c7ed4a23919a 0x42fc23481348bc7 0x14bc88881349457) (w 0x15941d384de8a5f 0x3efc4a88243031e 0x28fe37489b289bf 0x290617b873b15e1))) (q (q (w 0x1a6431b80110649 0x17744e887bc864b 0x177600682450a32 0x167a4e8cbd70841) (w 0x146628c8fd10cfe 0x9442af85d50bf9 0x68425182ec8cff 0x684251818f18ea)) (q (w 0x129612a84a48947 0x299a07ac74d01e9 0x2492528cc570106 0x2672533c46f08ea) (w 0x2c32526c4f5149a 0x29d64c7888d2136 0x17362e685d112d9 0x38ba4b6c2b7072d)))) (q (q (q (w 0x16940074a7995ba 0x13fc5ea45a58b5a 0x2a364c7888d2136 0x3a551cd8d10ad) (w 0x27ac4ff85270b5a 0x3e7a293c00d0aae 0x28bc5fa8c3d060a 0x5bc0b587a70e72)) (q (w 0x15dc08984f114f2 0xf6411e8979139e 0xc1645888d30252 0x333c19f81070e95) (w 0x15de2788738820f 0x1e44bc8539020d 0x15dc82681ad008e 0xc1409483d9047a))) (q (q (w 0x263c4dc88b111a6 0x41e11e8434808f 0x1c0439c8bb50ef1 0x28142fb430587b6) (w 0x28043d688130be2 0x1d2e39c873f0e82 0x3c691864f1b19 0x9143028163012e)) (q (w 0x17c444685b9176a 0x27ae11e87798c7e 0x367c2f28e4d1395 0x1b341fa83fb0d66) (w 0x28047648f1907a6 0x204c40587af0eda 0x46c096811f13d6 0x41c4eb83db060a))))) (q (q (q (q (w 0x26e411e8979139e 0x2e5c4cf43058676 0xc164c7830513d7 0x17c42dc87430f79) (w 0x1c040d6880b00ce 0x8f43a583db151a 0x340a517c00d12f2 0x3c6421383d31c56)) (q (w 0x204c40587af1402 0xf6c11e89cf0ef2 0x161c517811b13ae 0xc144ac898f1372) (w 0x11e458804713d6 0x66c69985b90739 0x98c02343058d4e 0x20c2bb81ac808f))) (q (q (w 0x26e41198047131e 0x73a1e9c8b10252 0x1c5c3a280b30006 0x1adc7bc8c3d1b2e) (w 0x7bc1ea86130d9a 0x1c2c399885f03d6 0x13c460c8c0d0f4e 0x190c4e1827507ce)) (q (w 0x234c119812907a6 0x11c4dc88b1139e 0x16345bd83c28007 0x155c28986a714aa) (w 0x73e3a581ac8167 0x8f44bc898f0106 0x2cc21a89588787 0xf0c1e9c52713ae)))) (q (q (q (w 0x11c4dc88b1047a 0x1ad452f43c38006 0xf94007452787b6 0x7946c689c307cb) (w 0x1794031864f12b2 0x91429389d7176a 0x2ff45f88169111a 0x25e44e7874b07b6)) (q (w 0xf4c4c7823d0a26 0xf0c08d823d075a 0x11c4dc88b10006 0x11e6b0899e8007) (w 0x1b24284843d0ca9 0x297450085230a52 0x7965c0800e80c7 0xe458800313d5))) (q (q (w 0x166434888631d61 0x146442b43c38e9a 0x3a1e9c55d1452 0x14662ae8a291fa2) (w 0x2dd217dc00d05f5 0x341f44529801a 0x1026006840887d3 0x1e422abc00d0b21)) (q (w 0x347eb4577801a 0xb7600682dc8b23 0x322a309c00d171d 0x343de4779801a) (w 0x1ef60068c5a8f23 0x2a431c00d212d 0x34205400b801a 0x28a60068f328817)))))) (q (q (q (q (q (w 0x2382372c00d0dc9 0x3447e48e1801a 0x172e00685ca91fb 0x632517c00d151d) (w 0x3425b418d801a 0xfc600683f0896f 0xcf2408c00d1021 0x3400b433d801a)) (q (w 0x1e2e006878a802f 0x1df2401c00d1005 0x3449d477d801a 0x402c0d18434801b) (w 0x1c2c18589591b0e 0x275c572885f0eda 0xf6c45880030dce 0x8a2001c8b113d6))) (q (q (w 0x51c308493b8786 0x104447b8a1e94bf 0x24ea47bc5630bca 0x63c7e8824b078a) (w 0x1d342af8ef10d4e 0x394c00143c59d8a 0x121482a4a1f93ae 0x2a3e72989d6951b)) (q (w 0x2a4e19c8a9317b5 0xcec0918133000d 0xc4308a8e800f 0x1c1a091c8d3046e) (w 0x2a9e09187078676 0x1db438580071b0d 0x2b94577885f0556 0x326c19d83d907fa)))) (q (q (q (w 0x234c0d089790a72 0xc4e58aa71372 0x356c1248a32800f 0x13fc5c083f5111a) (w 0x8dc4c785f31bae 0x383c02e8e8d11a6 0x14e40d08ec70b72 0x309c353818f0a26)) (q (w 0x1c4ac800311f6 0x1764dc8003151e 0x11a155c4f511fd 0x38202ec8d300ba) (w 0x7242ea824b02ce 0x2b9442f874f03d6 0x8d4001855f07b2 0x234c4cf8137111a))) (q (q (w 0xe8c252830b1936 0x157c0038959031e 0x1720b3c00300ba 0x394c4cf405d8c76) (w 0x273c4bc852683d7 0x1744698237131e 0x234c0238a1f1372 0x17631d8166808f)) (q (w 0xf120b3c30b008d 0x267c61289d70ba6 0x234c003895902ce 0x1e02e8003008e) (w 0xd841e2c6331385 0x23e44ac8167133e 0x1c02e88d3131e 0x267a003c0471936))))) (q (q (q (q (w 0xf6429c8123009a 0x11e4eb88d3046e 0x234c11b8305000d 0x190c63289c2809b) (w 0x98c026899f026e 0x1c4eb804712b2 0x1a023c8d307b2 0x190c4e1404d84c6)) (q (w 0x267c09b86bf00bb 0x48e00388d30246 0x13409188f712b1 0xc00389cb008e) (w 0x11e00386391372 0x1c2c0268f7b00b9 0x275c1ec8ae510be 0xfc4cf88d3026e))) (q (q (w 0x11c3738007008e 0x154c3a68a7e800f 0xfe0c4851b03a2 0x273c08d8a951db1) (w 0x2674525912e808f 0x372c28d88e0809b 0xdf401f86108247 0x29944f380470b72)) (q (w 0x216435383211442 0x2b94026895910a6 0x90c1ed86b5150a 0x263c00381a10a72) (w 0x156c4cf89cb13ae 0xd6488f40478006 0x204c405847508de 0xcd411f863f0de6)))) (q (q (q (w 0x16c209bc08109fe 0xa843b982d500e2 0xfd41fc841b09a2 0x1f1c1e680510db6) (w 0x1d9c3858a2114ca 0x217c42988590f5e 0x1344ac81250272 0x2a14151852715ca)) (q (w 0x4dc44683db0d6a 0x14e42ad899f008e 0xc0d089cf12f2 0x272c4eb898f000e) (w 0x33ec0e880e0808f 0x16b41a986110122 0x6244fa84a3037e 0xc0d081530486))) (q (q (w 0x2a144ac4051800e 0x1444cf82430946 0x1c00181a10a72 0x6243538dca80a3) (w 0x144c53d89590486 0x272c003800302a6 0x46c353812280e3 0x62454282a312b2)) (q (w 0x267c09b888d1f8e 0x275c023805100e2 0xc0d089cf0a72 0x263c4e5800703c6) (w 0x44543068a9c808f 0x204c4058cab1d92 0xa8c09c833b07b6 0x193c07a8ba880a3)))))))) (q (q (q (q (q (q (w 0x2562038c5e50c0a 0x36dc028811b06fa 0x1c4446863f1016 0x179401f861107b6) (w 0x273c29c82430312 0x1a7c4c780070342 0xc2ad899f008e 0x42fc234897a80a3)) (q (w 0xb1c208890880e3 0x4dc08d888d00e2 0x6242f2803f0546 0x263c4e58007139e) (w 0x156c4cf80470d3e 0xa8a01fc0510006 0x267c30881bf0236 0x6242f28e53216e))) (q (q (w 0x1a7c00380030486 0xa028c03f008e 0xa8a070c04703d6 0x1b7c20882c71846) (w 0xc12181890bca 0x14401f8047000e 0x25ea01fc9b901c2 0x11e04981b50bfe)) (q (w 0x1da4415844d00b9 0x1e4c3cb8aa113e2 0x14619d82a515ee 0x141421d8aa918ad) (w 0x3b64517858d0952 0x270c0df811b0286 0x267c1768643008e 0x1c12180b32222)))) (q (q (q (w 0x2564001818f0ac6 0xfc13189d700a2 0x3b6445c40479396 0x90c0c4855111ee) (w 0xfc0018563000e 0x10cc76c403f808e 0x19fc0c48259037e 0xc00382510abe)) (q (w 0x1d346168610808f 0x6242ea8abb008e 0xc01f800704a2 0x107c41f8ca4808f) (w 0x1b7c0e083f5058e 0x17447428ed90312 0x2b9442f87af04b2 0x19fc37389d707b6))) (q (q (w 0xc2af8251008e 0xf4a023c007007e 0x157c0c485d515fe 0x1c01f804704a2) (w 0x11e31d803f8006 0x144c4fa8e651a3d 0xac2028c6a31702 0x11c0018539198e)) (q (w 0x142023c9b9131e 0x1460c481a10ab6 0x32049c633007d 0x24c4e140b38822) (w 0xc028899f008e 0x962023c03f000e 0xc33f8abb090a 0xe023803f000e))))) (q (q (q (q (w 0xe0018639007d 0x17b2003c19b1275 0xd942f8403f8e76 0x1c040d3880b02d2) (w 0x2cd40d18db2808f 0x1ad421a83fd14f2 0x3a028c3db0676 0x24e2e885cd0b4e)) (q (w 0x252a070c3d90829 0x1da460740f582ca 0x111c180873d1e5e 0x40846bf81ad17e6) (w 0x50e041827514a2 0x26520b3c7ed22b9 0x254a0dac9b1178a 0x7ae4e6805180a2))) (q (q (w 0x2732158cb971301 0x6b2176c9710a4e 0x20c11e89df007e 0x1b54539403f89ea) (w 0x2b942168431166e 0xf6c29386b515f6 0x4c401f8bd48603 0x20c11e89711332)) (q (w 0x28da01fc23d0602 0x16f436a8abd14ce 0x254442984f9008e 0x2bec3a58b37071a) (w 0x10d435a8ae51672 0x1fcc11e853907b6 0x2a22023c63703d6 0xc0417641eb8b7a)))) (q (q (q (w 0x8f431b80470c92 0xdec37c40478006 0x4b408f8f1d0eca 0x1ad456f8afb222a) (w 0x261c13a900507b6 0x11c4ae898b1312 0xc1d486410c6e 0x1d2c5fe4047847a)) (q (w 0x33d47328169060b 0x50c784811b11aa 0x274c4c889c50106 0x156402389cd12fa) (w 0x190434c86370a26 0x11e11e80030752 0xac4083838d007d 0xc1d486370a72))) (q (q (w 0x2f144e2403f808e 0x11c01f89911342 0xfe00183a90c82 0x11e4d9830b12a5) (w 0xa820a1c30b1361 0x24fc1af909f1cbe 0x9d43008c0f04e2 0x2074023903f0286)) (q (w 0x21641c687670e16 0xf6c57288f910be 0xc31b85390106 0xc1d486411a96) (w 0xfc0018c37007e 0x352c37481b4808f 0xea4320803f008e 0x3994669403f8006)))))) (q (q (q (q (q (w 0x2b7c0cd811b1702 0xf6c53d86b51136 0x22cc31b88ab0d32 0xfc45483a904ea) (w 0xc2ac85130c82 0x177450c87d2808f 0x2c9c4198f2d107e 0x22b416c8ac50556)) (q (w 0x228445184431156 0x41f421b886f1eba 0x20843b387cb156e 0x407479b889b1046) (w 0x22a413a80471146 0xfc45588a11166 0xc31b86410752 0xc32580030dc6))) (q (q (w 0x40c410983b6807f 0x2bc8434047874e 0x22f443c823703de 0x361c31889cc836b) (w 0x1ccc61881b51ba6 0xf6c3808c0d0f4e 0x39bc08d8153008e 0x39942dc846b002a)) (q (w 0x30d470786870faa 0x159434c86370a26 0x5631781890752 0x21e2023cfc70245) (w 0x8b408d905d0246 0x252c18082a3026e 0x23e41c6894912a6 0x11c44741b58a72)))) (q (q (q (w 0x4dc6b0811b201a 0x26444d083db1502 0x18dc0da89cd13a6 0x6241d485650d32) (w 0x19ec49c4047802a 0xf6c35a82750c16 0x417a09bc989137a 0x6d679b82a309be)) (q (w 0x37a45498c7510c5 0x261c43f86a90492 0x288440e8c31036a 0x214c42c87af0e16) (w 0x4dc1ed8ae510be 0x60c2b286990c6e 0x5941d383770312 0x46c7e38cae826f))) (q (q (w 0xf6c1518d6117e2 0x19040b281371322 0xea42b28015008e 0x11e47c8952802b) (w 0x2b7c32082750285 0x54c6e986b5129e 0x16e42338e6f0236 0x15942898c3507b6)) (q (w 0x1ba41d489bb0312 0x3f148194137802a 0xa8c61288f90236 0x26ec1d48137132a) (w 0x1b8c00a85650dd2 0xe001803f0c96 0x561c5849f0451 0x24ba01fc1d305f5))))) (q (q (q (q (w 0x50e31e8137853e 0x29d200cc0191cf5 0x136a0b2c88d0476 0x10bc0d341b58192) (w 0x2774867834a8427 0x21dc2df8efd0962 0xfa11dc471047a 0x3ff44bd8a3901a6)) (q (w 0xfe06b8c091b5e 0x3bf2069c93f0541 0x202c4ee8be917ba 0x5b421784f1035a) (w 0x273c4bc812916a6 0x8f4001898f135a 0x2b3c25a42a19162 0x2b4c096811f219e))) (q (q (w 0xcec4f2817321e2 0x22044eb8bb507b6 0x263c11e847110ee 0x25e44e78003135a) (w 0x234c4588b97133e 0x84a158c9cb0542 0x3ff40094213847a 0x2fac299846101e6)) (q (w 0x426a009ca550822 0x4a079c0670c0a 0x27cc08d89c30b72 0x8f44bc82130b12) (w 0x3cc4c789ad08e2 0x2e5c4cf89d7176a 0xa8446980030b06 0x2ce2009c8b11372)))) (q (q (w 0x16e411d84f922c2 0x263c4d689cf12f2 0x22c41ed823d0006 0x8ee48f86048427) (w 0x5c40b6821302ca 0xac44ac8a550026 0x267c44089d7176a 0x26e415088d3172e)) (q (w 0x26b44e584711162 0x22c2009c98f0006 0x6aa0b2c3db1e8e 0x25e44ac81730e96) (w 0x22c411e8003135a 0x543 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,1761333),(2,51177427936563469212387987540739776516),(3,569519521387264314459261501481),(5,69823915677937673894011027),(6,631416522429119545181119586357),(7,14631420108),(9,74961887327297193120276520),(10,4665503911648129457602633107906601),(11,9408623190248964653096),(12,1031448024021835924),(13,12281348129),(16,6652828442469438759262264615936018),(18,7221270710536817952140875106910213),(19,97018510872071210799415301),(23,4828476134962264234462901205556925385846882309),(24,7527122850374470475918),(25,7379382258549992243241),(30,9187446939737511731252),(31,614080828407300668122662584465),(32,139649050722388),(35,8486321998864409075753),(36,262472607989657013525521047569),(37,9076653868811560468627),(38,4686022490508124348489),(39,3136266277794537988117),(40,8486321998864409075737),(41,14362550358),(46,16644644964),(47,828753601908244520),(48,9076694405056833142919),(49,8458066892318613987752246702866452),(56,614073875866217661653094383761),(58,31133566403654604560670725),(67,11806488217657130016797),(68,1121499673590276148),(70,79723788034088),(72,84121834545192),(73,8449622218285310992597),(75,79723788017704),(77,84121834528808),(78,8301998716202987495557),(79,84122371432488),(81,1117003217700716560),(82,110511187370024),(83,7379346223155702169641),(84,7379382251952721133609),(85,900803498022608937),(86,8412688192242478899252),(88,15385039463372227321873),(89,77077212179046390668861493),(90,8449599694789078458420),(101,193520556818461),(103,66498779274586697919266868),(105,419245490406791950403391823703691338334212),(108,932341340871729288),(112,22064851779034119699374100),(114,123155570753623),(115,1441196415006154761),(116,1117016417613045964),(121,9150566955240403443721),(122,1121512865716142134),(124,614086268573515963798251610257),(128,25388807397082652425232390),(129,18135842833758628912242693),(130,631424380373024951038085087284),(131,572010482681421849),(132,1062182779988563372643218333721),(133,8449437548705657290792),(134,7969700589106730508421),(135,9408875425917187055816),(136,589386673542727774707744133008072867201028),(137,436883252272406548),(138,9150598480989296730164),(139,116010960257179),(145,334876068736615113437154769240965877235857),(147,534847527736942039470343110802),(149,7140250064340820585500926894383129),(154,9798992004),(155,9150598491436872204433),(157,15717068780756244143063044),(160,77078097838970445840834623),(161,614086269680442219704213446791),(162,84122639949876),(164,86321663205428),(165,3726679194388408827921),(166,117107988783156),(168,1121500773102043188),(170,84122639835188),(172,117108257234996),(173,86321663090740),(174,8043753310768690602117),(175,1013427027905290373),(176,117107988668468),(177,527424420087492496954375970856),(178,9150269677528796553269),(179,130567899610972431472295942),(189,84023517550923424347643910),(190,106397573627092320303743008),(193,1121514518138265747),(197,8191210138977971642510),(198,9408560139853645283380),(201,1022632168001088806074351689766),(210,12013690932),(215,7859002109165579575348),(216,8302034751047588880529),(217,262463237633895815541051154436),(218,990904631118110877),(220,116560514154520),(230,38091568484944134254295981725026645924534653435920),(231,29318886334580861262004232),(235,7748474770410060284051),(242,9076770979995937505430),(243,262472305868950137101928120336),(244,1130498624762978356),(245,21103644608692609047026881622062776364),(248,237500216344596),(250,7969961797884983779461),(252,8191210156571835474065),(253,720655664368640040),(255,3136216726102398369804),(257,7859020123015071555636),(258,123155504037921),(261,125732085661053922656460825),(263,83022859829384),(264,5172633488774402086597522269307020),(265,347129224384161617852396263105822623678470),(267,436899197472735254),(270,169328750534676),(272,4665424676533369262663500282511401),(275,9408839372927153684625),(279,10330505473189151449105),(280,136349912072225),(285,9150566931600166232104),(288,589390163151688957842448584464515022921746),(297,1013396237553074312),(300,1117016417478754461),(301,103915459944500),(302,95118829854772),(303,30528587061577169355743252),(304,959350843269857414),(305,1646632),(306,122113314269300151577419793),(307,1148536114761842854),(308,1148536116573946009),(311,3578871034824550842373),(312,1333121018059104264),(316,549494686453506093),(317,6247244631740855176926266120110086),(318,10773132750418941878276),(319,3456759802112935789784061863175748916099612693),(320,10773348927599370608644),(321,95118829191208),(322,95118829854760),(323,125905692565544),(324,90718635196456),(325,1540278906820091926),(326,136901614051380),(327,125905692565556),(329,125905155432500),(330,69952712613984679026650989721618292761),(331,1026915284114505769),(332,1026911433608568873),(335,136354543165644),(336,9150404799261512736776),(337,5704687636),(341,12101528036446701166660),(342,238708374114566152),(343,88859811161223296868212742),(345,100617059360808),(346,3800421132487614603289),(347,100616522227752),(348,127005875298344),(352,9187478466036428816584),(353,1035923583015108649),(354,828760198978109492),(355,1116994424627699753),(356,1950092727203307561),(357,3800484190580992712745),(358,122112945239815046927032358),(363,689131016531509288),(364,548888),(365,9076622327119615172648),(366,1148513574035103796),(367,1116994424628510761),(369,940864656323144630477227778101),(370,2150158271677774314972788484948017),(371,31133566412661804285370376),(372,38085074311363111413989420),(374,5152301523785893355077064888492064),(376,5172581492572484710212749510189108),(377,1013396237553041541),(378,436900844928368672),(379,1261030437329993745),(380,972895728220299359),(381,12483674284),(386,240182432952780671364915994646),(387,86321931657268),(388,4685909891718528180241),(389,123709488275639),(390,3579028655863706599444),(395,6378185218345171950004465005679459244725526271691779565887496),(401,828757449729155124),(402,9187446923794593243177),(404,9076653869361651695668),(414,549709759494818799651061268520),(418,262462330902642123870004674578),(419,12282388532),(420,968391031631585332),(421,436878302590959624),(422,8194702601991943144583629829038120),(424,9408807852129016610960),(425,5030572426814613989120105539313717),(426,3726634162791524147208),(427,846777896961998900),(433,31133049957863237821300743),(435,103916265316404),(436,101715899752500),(437,238710573406298120),(438,1112492474402897972),(439,136901614297140),(440,846774597487591476),(441,846777896022474804),(442,6936696433976699617332),(444,314468809722822690777894035481),(445,10920936384940078211079),(448,1603336999258169389),(452,3800421137435886804999),(454,7181353014),(455,57732997112666570104045608),(456,855785096552431766),(460,1589797059492626440),(462,4685909895566684586013),(463,101717107744820),(464,123155772538913),(465,101717107744808),(466,136901614297128),(468,2039848),(469,136901613223976),(470,1116994422614433833),(471,9150287691926500687892),(472,982999348172499781774869766169),(473,1148536116775272598),(474,12684853301),(476,12654930343813439741990),(477,103916332482613),(478,130870721258093759498199066),(479,255039829302720546188015509512),(481,4665503919204469264050269549879337),(482,16644890724),(483,3800470679781909127175),(486,210015244574767),(487,1819512527667970077),(489,74961702819326261690867862),(490,25501851677),(491,1950087778729721876),(494,1441176622521909277),(497,51177427936563469212387985891740778502),(498,69219046921744689315160212),(500,103915527053364),(501,846777897297674292),(502,1121499673590530100),(503,9076626847211917049908),(504,732916120596831347971469942792),(505,26296424243129542303227924),(512,15385156547615750807578),(513,4686022490508392587311),(514,101717106917416),(515,609128765908023778923515134096),(516,140200551833772),(517,17114325164),(522,22065110033451151633096724),(524,572010484829167686),(532,7261734054629727131314445970366503),(540,779210706197192744),(551,75263602088707107264299143),(552,65289853477475222266454159),(554,855785096552194183),(555,435612607086797223265232412327411653541908),(556,436900847008841760),(559,1031444175261311109),(561,1121496923536261172),(562,1026932878649892996),(566,3579060206902842753032),(573,12027736546106405347334),(574,5030572432557823320555684132716597),(575,1112490274037334068),(576,12913153249393488019533),(577,8301940143016330559528),(579,140200014716980),(580,8523368657784918974599),(581,1035945575865450695),(582,963883583378350223),(583,1035941177416278150),(584,1035945575462789254),(585,7969952822025031721012),(587,968391031027605556),(588,6247252051825083146680399672229929),(589,187470759501860),(595,53331683049501),(597,828760199582089268),(598,983027757818548724374880436228),(599,14508622639543973983731720),(600,15053020595190753755202),(601,7047484996355489955892),(603,9408807852128613900340),(604,15100739608),(606,4685896380920115945494),(607,9408668240538688847912),(608,572008835561480217),(609,9076626847213594787892),(614,15385034964169304424492),(617,9371972920119111884869),(618,1032509700432225883990611173461),(626,38387195256937462955843609),(627,520010942184133841243005992726611813154860),(629,519972560360672178024530102026839299309612),(630,17114595424),(637,8191286718313780134033),(640,8449437545957214429236),(641,262472305868950137102397882384),(648,118208037281844),(650,117112150016204),(652,9076811512392449597590),(654,9076816019291618295955),(658,12544240881519320178708),(660,140204578291884),(661,11437445226701668032534),(662,10920963413135516311560),(663,4381532849360079625978780190933138),(665,1130522268021588116),(667,8449581680390233628820),(669,136349105791005),(675,549494682896637984),(677,999917878962077846),(679,517282373086902492841244457659132973096966),(683,7859141735599918260276),(688,4624934147632914851794180778467380),(692,10268893316),(697,119303454654488),(699,959376132037197876),(700,572010484829167671),(702,14021110830164813267021),(707,16644833407),(708,20937430271891785886033951411335774216),(711,1540278906014343187),(712,12819292332),(713,1121500773101920308),(714,1715930838569099332),(716,999917328870719671),(717,9187446939738719027228),(718,67103352950413652806238343),(719,1126023616599310493),(720,2287643992258695634966),(721,1121500773102067859),(722,121510330744989),(727,1724948479425716256),(731,1747456585514975276),(740,122416283404793580322078724),(741,1013427026496037017),(749,65289410679057909309022260),(750,69521315270129345658855569),(752,1148536114828992564),(753,1031446924644491461),(765,77078171616918100075774004),(769,12618036865012607426579),(770,119857304707208),(771,15436906723),(773,4501460464282242719804),(774,229254953082933),(775,8117535783463565893684),(776,689131016530862120),(777,67102135280663800793243798),(779,9408956488511255027847),(780,8449437545957482864692),(784,616559429417592362816523763764),(787,9076626847212118368308),(788,2150098843603716459575852614696964),(790,124825649622825273462874167),(792,11400551746801056014377),(794,144296839109091881226960008858410225410052),(797,1892392),(799,193520556646417),(802,1876008),(806,945856537599049875),(807,77077212075463599038013581),(808,16711753768),(809,1117019166727536681),(810,32946918338680239438708780),(811,33551455035463848864268334),(812,9076766459352336187455),(813,16711139424),(814,4501460464282242752585),(815,876646),(819,3726679198787596525600),(822,1585320400316006417),(823,1648386740299874350),(827,8377266591294230477644013226090537),(830,1927607717301207090),(832,16644874342),(838,9076838531790787387527),(841,31133566489222998286213145),(842,7261870235288784176542525006733350),(843,1751958533391704108),(853,4624924240484863780117827237871668),(854,14905446627756126642193),(856,7748326147773932134452),(861,1013428127953821748),(867,8449581681490282053765),(871,2287612460464636952584),(876,968374534258720808),(878,13209409044479287631951),(879,569519521424225362099119063190),(882,9076694401206528942132),(886,959351393092788276),(887,8191210140627708854419),(888,1769950938648330244),(889,3579028678406714949640),(890,3449113),(891,4686022485557973057568),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,968391031362986036),(896,229252201357332),(897,940940827135368200462667366429),(898,1751958533056086060),(899,1117009266289860661),(900,1769972931565568044),(901,3547445),(902,77076548127799228436258961),(903,1130504672546816052),(904,123159664861280),(906,69521425946093487897444506),(907,3318029),(908,24483625863555102978187268),(910,3318031),(911,8449577176787116400692),(912,3481873),(913,3547409),(914,123159664394264),(915,3252501),(916,990910129816936500),(917,8080633274370245238932),(918,1992356458997280194564),(919,940940827135368202111934808093),(920,4021840609816753848364),(921,3514653),(922,15503982688),(925,2629913),(927,3514649),(928,3547417),(929,95118293082248),(930,3318043),(931,3350811),(932,2629917),(933,1265564826034675744),(934,126457260597391),(936,7010483408622471749767),(938,3252517),(940,3350821),(941,6936804518167793008680),(942,3252519),(944,2150158273491089243907087965470759),(947,3547433),(948,3481897),(950,3547447),(951,9187437916044307701812),(952,65289927187891973176582196),(953,1783483730447679532),(954,14942340130748496445506),(955,1819512527466643500),(956,8191178622027387027601),(957,32038674262801896899411984),(958,9408825852231861542964),(959,65288783381669163299807284),(961,15237560095721782919194),(963,136901412503606),(964,1787965337157812228),(965,4990007617582904154594447344156804),(967,15385413275336244232244),(968,8191322743263783526545),(970,4685909891718528278550),(972,68009087940328049276493959),(973,1265563178176782358),(974,8117526774614707970100),(975,28412966877236173258014740),(976,6004202366610951594332700040003592),(977,38387195049768031000723464),(983,3547457),(984,3657466508899893954608362630820915448084185104),(985,4686022494354065981472),(986,3252551),(987,46733271130132),(988,981871040698392616),(989,69823149375517),(990,1040453574210543748),(991,3318111),(995,3449161),(996,3481929),(999,38387896273771049448300582),(1000,129661980063560699528552469),(1001,14610298737421724516418),(1003,1117018605360586791),(1004,828760198239387709),(1005,262470492148165809933201719312),(1006,77077212075463598836686900),(1008,240186664672854735527751106568),(1010,229253879201852),(1011,279245718563242001),(1013,1860020734655873062),(1015,2810153),(1017,1491011),(1018,1031424930250530868),(1019,188574767759422),(1021,5030594710340632617528804766785671),(1022,972895731307323525),(1023,16643817512),(1024,7748194937404992988558750296588350),(1025,9408668240540165390376),(1026,2576128489249363496369355074478104),(1030,123158792011872),(1031,3514721),(1032,67102393526067036201074820),(1034,8043708245632070328456),(1035,314468810313127516583399710761),(1037,229254953082957),(1038,3449189),(1039,3481957),(1042,255046176679795866753950859272),(1044,9408663727593414115380),(1048,9150409307262811250830),(1052,74961702783289766882574481),(1053,684600473298567201),(1055,968387731620339857),(1056,1860040527677186103),(1057,103374594950229797806350343),(1058,846777895552704564),(1059,1040432681274671254),(1060,11474338738489728098345),(1061,314467903544975829316680458281),(1062,8377266582831528379438565226373161),(1063,51177427936563469212387987541813526534),(1064,1112492474402766900),(1066,29319919505397767626555414),(1067,136354073264332),(1069,229255422582804),(1072,69822679613469),(1076,923325895078453384),(1081,1116993323170717828),(1082,693320777726945260084127801352),(1083,436899197473046560),(1086,14020912671778255814701),(1088,572010484828905497),(1093,210560637960240),(1097,7785350241959946649652),(1098,38387195238936259928244256),(1099,1720550988039290927),(1100,8301994212603360124980),(1102,66497856856305024539598900),(1103,140204377366732),(1111,15302664292),(1114,13134536697925339783204),(1115,9408969982263881269300),(1117,4095636594410358407207),(1120,8449410521610939695156),(1128,68008866462291280396353588),(1131,1720444884026662999),(1132,959370087005102132),(1133,136349710737540),(1134,1148554259388358860),(1135,1130524467044843668),(1137,616563056195096252046170423348),(1138,990910679572701236),(1139,4685968447312595968073),(1140,1032508491654038715962998825001),(1141,66497266479428222669914165),(1142,828762948495523990),(1143,571986292150345753),(1144,534854480019712092009902800948),(1145,8296488536912743199085680914571289),(1146,124834577955048838641868832),(1148,69822679785513),(1150,77077212061951150754242612),(1152,9187437930889862127668),(1153,1013423725880680584),(1154,959367336950964276),(1155,959370087072161844),(1157,1032556844406543650889256026116),(1158,1945608370505981984),(1159,7969898764533436194951),(1160,15938558893469087686688),(1161,1013430326977044532),(1162,4685909891720541560860),(1163,7932928714642998607924),(1164,950360687451996212),(1165,9076766462650870865972),(1166,8117414157133615882292),(1167,1116972981668618280),(1168,614084151735684356859524358184),(1169,65289853400911828973822004),(1170,2150158270771006118239077379776518),(1171,1032474032877278137742098857990),(1172,10330424401798520537095),(1173,1387138925357015081),(1174,114852454319345504799277100),(1176,1002816060207582233216747094020),(1177,549468294953148457),(1178,2576140869556192473976843096408108),(1179,4685909891720541372436),(1180,67073766473764),(1182,905303799182205060),(1183,169328750534692),(1184,1013427027905683604),(1185,8117540287062052216884),(1186,1441205211233746973),(1187,8043501078399675408517),(1195,12986944724889436946449),(1199,8117540287063797243956),(1201,1480779323962796200058800211902473),(1203,1711427238807380041),(1205,4685743240939995267094),(1206,74355727132375417770532904),(1207,1117012564892516368),(1209,68916741670855888258367620),(1210,990909029768372357),(1211,63473212927221098099327446318045315116),(1213,136349240836228),(1215,69521425910061392343842976),(1222,4685909895567288737817),(1227,279253415614455830),(1229,1585320401457192977),(1237,12101960372664676982809),(1243,123709488275613),(1247,84633957858827069777190932),(1248,1531279404750774345),(1252,12618144960200965808201),(1256,5054687132360810635284),(1258,9150566955790159380496),(1260,12618036868861838114889),(1261,12618036870511105556559),(1262,14647043593583743614985),(1263,29319919442325929816432660),(1264,224857241919534),(1265,1148536666665304217),(1267,210015244501054),(1268,1540282755446382614),(1269,136353669357593),(1270,1711554781082427469),(1271,1720444882952806462),(1272,3416421),(1273,28412966809682178847457288),(1275,3383639),(1276,4685864854624353722423),(1277,31133308234815862963617800),(1278,3383607),(1279,1148536116775346377),(1280,3416445),(1281,959367336481046660),(1282,114859759207483444960862240),(1283,4501460470880117825568),(1284,391859898771775510),(1285,3468379716619109343251),(1286,1540282755445891091),(1287,3468379716618840866835),(1288,262463237744567271133242507268),(1289,1116976829422428209),(1290,1540282755446104086),(1291,1130524467246309524),(1293,186922815889428),(1294,9408839395470833500310),(1296,3383679),(1297,8486461622547485261848),(1298,53332622860317),(1299,923334141617086609),(1300,1121518367771648213),(1301,55616380669045303128768657),(1302,1013394038529835144),(1303,968384434159108228),(1304,1387154318519672857),(1306,8302007711856162185352),(1309,119307279958088),(1310,119302649348120),(1311,136904633532512),(1312,270238519308484625),(1313,24181209932196912868524040),(1314,209460992016416),(1315,311992929939422362203222278210),(1316,3579091736498884837398),(1318,314473646016451016044577366048),(1319,101715093651496),(1321,255045269985471699175778598934),(1322,117110270566547),(1323,1148519072331514006),(1324,1878056575655551012),(1325,1148519072331612310),(1326,3416405),(1327,7859002108066067292200),(1328,2892097),(1329,30528955852337957577236509),(1330,3449173),(1332,1013427028241260745),(1333,314468810091703526857399148569),(1334,123709488177287),(1335,1720444884831944759),(1336,3137857),(1338,614078711089628541882651115545),(1339,7010469897823791005838),(1341,572013781216305193),(1342,11363685274753373151252),(1345,4686022494356817502249),(1347,1116976830227316788),(1348,262470492037476332793191841836),(1349,64382863906313925882445969),(1350,1040450275608486041),(1352,8301994186211859808392),(1355,68916741670850387210559620),(1356,38387195238940657974698025),(1357,3136252754899148898312),(1358,262473513798528459466831339524),(1359,1148518522240155798),(1360,3416373),(1361,9150566957439629009036),(1362,119307279974472),(1365,1121506820416020625),(1367,6896712543703238288210665618481172),(1368,3800484190580992712726),(1370,15384967400829514850324),(1371,3514709),(1372,1126021967331893405),(1373,123709488152729),(1374,3383655),(1376,1720444883154198590),(1379,30226281653053584241303577),(1380,1261048029516054545),(1381,279253417023815712),(1382,9076622327119615262772),(1383,3579060206902842753046),(1384,1032478868691259581998532509768),(1386,1715904446934171668),(1389,3121509),(1391,549472143445098516),(1392,136903559987286),(1393,435607955214782188189993338397725831610374),(1394,25502408764),(1395,10330424401798990340103),(1396,311992928758686608703602655273),(1398,968374537145409671),(1399,571990141716283430),(1400,1441184868859060241),(1401,9187433413538822389784),(1402,1121498015665127448),(1403,1396185707164614694),(1404,4685743240939793858592),(1405,69823149604896),(1407,8302034751047588905117),(1408,65289410679057909577621637),(1409,2629929),(1410,5152286701149666038394332898271368),(1411,628941247698974383220416757902),(1412,21542944828),(1415,2693503880481030275089),(1416,3579091736498885148704),(1420,9076766458802043297844),(1421,23019339836),(1422,4685909891720340357180),(1423,3449175),(1424,22885007413),(1425,1724930340168548422),(1426,1117010915356762244),(1428,29319919473868721944264712),(1429,38387896201690914952200230),(1430,3579028678406580731912),(1431,1013427027636887685),(1432,3449129),(1433,140202632265907),(1434,27985395772),(1435,549492487161872416),(1436,549492486222348320),(1437,1387141674270367780),(1440,12618144956902162448454),(1441,12618036865013211799574),(1442,1616826354777866278),(1443,1441221703438303264),(1444,1072088114281993254781722206246),(1446,76774980719648480066453646),(1447,2695479),(1448,67076719362077),(1450,3121495),(1451,3514711),(1452,58488587660618966618668486763624284192),(1454,13209309965288424726560),(1457,1013420427614232709),(1458,486442091439161376),(1459,1860038328989663302),(1460,436900845062684704),(1461,186922681532467),(1463,122408425186410819356295234),(1464,279252317310844960),(1467,572016529861115936),(1468,31133049917338539434254358),(1473,1261090910939324424),(1474,1531279404348096585),(1476,13134536697925339521029),(1480,10330613552982870114321),(1481,27985436725),(1482,122113314269300151107788832),(1483,5704687641),(1484,115457101795687044351639596),(1485,4686022487209387999264),(1486,208915397189701),(1488,881516073602662488785296064564),(1491,1121512867729408024),(1493,6973418754547791839305),(1495,1878060425019949116),(1496,3579091721653531738144),(1497,8080633258976881049740),(1498,140202431127709),(1502,1337624621243465764),(1504,972888029558005829),(1507,24181209932196912868540424),(1508,846771848708595857),(1510,255041945365640247503338283028),(1511,31132127499066211769253910),(1513,436889297707237393),(1514,3579028655863706583048),(1518,1585320400316342304),(1519,18740379517029239962648584),(1521,1265558230038773780),(1525,140204511576247),(1526,3136315805293932101652),(1527,140204243116222),(1528,436889300056219665),(1530,8215069157966257656968425051930630),(1531,1121514519011033236),(1533,15237402456538739040278),(1534,10330505466592283009046),(1535,69823015346208),(1537,10330415389651463372805),(1539,9076770979996205498463),(1540,779210707002597518),(1541,1878056573977665577),(1542,235299515310100),(1545,9224480046622218576019),(1546,7748434238013413949587),(1549,436893148481191968),(1550,707149263868641413),(1552,144296507045533848257745379835751134658585),(1560,1441205211099373585),(1561,2287643989510319243286),(1563,139654687866976),(1565,972895731307806868),(1566,175925081907225),(1567,13134568225872584286281),(1569,549486988999696413),(1570,10920801280799883444249),(1571,1040435979809603719),(1572,1531271707766267929),(1573,96218006036616),(1577,175926021627936),(1578,423386199433068564),(1580,279245718563225617),(1582,6715317471448866209846),(1583,567044850418962585529831628948),(1584,314470321470415540720478142508),(1585,15237474527328594370598),(1589,25994340335148078815395844),(1592,549494684440174633),(1594,7969822190145161576581),(1595,1589817399853654021),(1597,9076811516241478590614),(1602,12101501001654058950673),(1606,87970662121607),(1607,12685009052),(1610,1261025489527685125),(1612,572012681570435113),(1613,16644841598),(1617,13208332683068834390054),(1619,122059683840145),(1620,954848893111279751),(1623,9187451426842921345172),(1624,210015244632126),(1625,100066027610166),(1626,126454307012669),(1627,109961632350269),(1629,29233154995240032919033185300244865282274670821380),(1631,14647012062339038109700),(1632,1270064574820999191),(1633,8052809885368284702762095335383058),(1634,13208364209366676987945),(1636,1072075116632156291904443719688),(1643,18858631228),(1644,210015244632158),(1646,210562987048992),(1647,572010485097414688),(1648,96218006036620),(1649,1396163717401862163),(1650,8782597827190822194161359450800153),(1651,1002837821979234539649605582880),(1653,314468810017979606455774847022),(1654,1616818657256849416),(1655,108313439338637),(1657,13208332681418425950249),(1658,564565947767651439914572292244),(1662,14942159953224739758086),(1664,38387453520386983515840553),(1666,11437373169107428777991),(1668,905311496568971397),(1670,31133566403654604560826376),(1672,8302034753246343667740),(1678,1117003219043762321),(1680,549711270910478341008260219022),(1681,136353871487108),(1682,101553347880813606199689249),(1683,7969952817077363548293),(1684,10330613570575056158737),(1685,1396163716931960851),(1686,1333088032240345093),(1688,14094708658021262041135),(1690,1720480069539577939),(1691,1603336999258398793),(1692,58830650515497),(1693,707144865620787336),(1695,8302034749398053027997),(1696,18857959456),(1697,208913987674157),(1698,3113019),(1699,8265136754348713410696),(1700,1612345298024325127),(1701,136902620217416),(1702,10330559509787811454981),(1703,27649892412),(1704,108211847827261846859669536),(1705,28723593324),(1708,93393320049403090404974596),(1709,968378385771675814),(1710,175924880547857),(1711,210015244501051),(1712,5704687645),(1713,990910129817288852),(1714,12101424440460527869977),(1715,115465402853049207104331808),(1716,175930383753248),(1718,207993875794555024665588318212),(1719,108312969494662),(1722,10920927381589449711621),(1723,208915397386317),(1724,3209972179399069605907),(1725,1265537886321950728),(1726,572010485298741280),(1729,87970662154375),(1730,972895730300797023),(1731,169328482099220),(1733,67707889651730002742575252),(1734,113810192081036),(1737,4095636594410358423596),(1739,1819512527466668073),(1743,3456759802610970293228846808983953707041439748),(1744,15089828501747556081668),(1745,572017629507002390),(1747,59485508650031222213458178638443257922),(1749,1117003219043762192),(1750,1878068120527716429),(1751,87970662170757),(1752,25502113852),(1755,229253879136276),(1757,1531279404347629573),(1759,1544748417559986184),(1760,208915397443637),(1761,210015244501039),(1766,4685936918815998140441),(1770,69825297104956),(1771,572008833883742237),(1774,154485410668564),(1780,972878684850626695),(1782,7969822186296534294537),(1784,7969822190145161560199),(1785,3579091736497408442390),(1786,7969961814928219381908),(1790,990912328840544404),(1793,3800484194429417726025),(1795,31133308234822460369240102),(1805,1544791303614152742),(1806,8301958157414907936913),(1807,31133566480230643780583444),(1808,71946615422703817642537930996089880601),(1809,9076770979992178516051),(1811,732948758531360015135107252228),(1813,208928684482592),(1814,12617964804669589348377),(1817,69822679588889),(1818,1585320400517308441),(1819,421967749342159458715783104809592705564676),(1822,16710893635),(1826,136904633729126),(1827,8117288054694178087052),(1830,1148555359436914878),(1831,8301967182757513920662),(1833,140202162692249),(1834,25502408733),(1835,3578997150457994027016),(1838,8449599694789078581381),(1842,9076770979996205965462),(1844,7969898747490334834833),(1846,1400686560898859058),(1848,2287666511357552099350),(1849,1441205211233591313),(1850,210015244501047),(1852,255046176163273530137538510873),(1853,8449622214436684669076),(1857,572017632325910560),(1863,4685909891720541601814),(1864,1720444883154165815),(1865,15089819494550180372486),(1867,255044968012293734397450125334),(1869,1013430876934627488),(1870,1013431976446238877),(1871,1396185707164614678),(1874,2695489),(1875,215421516141055859897210675204),(1877,972894631259168916),(1878,12581143367518601535526),(1879,68010047175511386971357332),(1881,8302007711856162185364),(1882,7969880750134456926341),(1887,25502367789),(1888,1000287590490664064107017404438),(1889,41210611658986026705897795244264685713),(1891,119311306506264),(1895,2576128491667288936085707345477676),(1896,67076719624221),(1897,1022438075987951764),(1898,136905774383158),(1900,1116979029519540358),(1901,1396185709043703846),(1902,3579091736498885025817),(1903,51177306242105847302383458256748167174),(1904,194067829268500),(1906,999920074092650643),(1908,851274898043265171),(1909,122113314174699270299787296),(1910,12101501009351378804804),(1911,124833028351988749761298454),(1914,47834460495901),(1918,119687567288493311217205314),(1920,1639370194458083389),(1921,262470492295739760873408970758),(1922,990909029500002437),(1926,10920927384338698674184),(1929,17114792032),(1930,121508719853723),(1931,1540282755446136851),(1933,10773132750418941878293),(1934,1819524075560099884),(1936,124826276812127629019258942),(1937,97020982960991158001016894),(1938,4685743240939995267092),(1939,32439284269078),(1940,21542985788),(1941,69822679744541),(1942,14647097636781151133702),(1944,29319144629539087008972825),(1946,32039854985043497655443502),(1948,1441205211233648665),(1951,3136189716049103593478),(1953,572010484828962848),(1954,15237474523479968129046),(1956,186922815889476),(1959,1878068120661958733),(1961,7969700589106596290695),(1962,1612356293946564646),(1963,208912645726268),(1964,14647106643980540108804),(1965,12617996332615961337863),(1968,17614238560735380225243086713983975468),(1969,8296352310013454361379438493581316),(1971,1531279404348096589),(1973,14094852773211485651023),(1974,208915397386285),(1975,732949363068065805943653335046),(1977,15348082927576656674823),(1978,1720444884832075831),(1980,175924612145169),(1982,1387164214124453908),(1985,7305658333200229924999),(1987,9408695262138332397718),(1989,1013431426018943123),(1990,1216014784571498502),(1991,208912377225276),(1994,12101455965657785245703),(1996,807160482324201356930176049158),(1997,136903559741526),(1998,855785096552431751),(1999,1819512527802261548),(2000,1477232909882040388),(2001,74960779977662785447960598),(2002,7969822190145161560087),(2004,1603340847884836900),(2006,1013423726082072711),(2012,12617964804669790674951),(2014,1603338098971279396),(2016,1148555360443424943),(2018,88520954478620),(2019,88520953921552),(2020,108202661326193491427246103),(2022,2287666498711490560008),(2024,9076811514592278274198),(2026,8302034753246343667857),(2028,57430433499270498303000721),(2033,93702598165064096694992915),(2034,262474421489161483201370275844),(2036,999887088273965119),(2038,1008906931979452512),(2039,15089819494548301324294),(2040,1878056575655624781),(2041,455608181404255965173260918805),(2042,16710983776),(2046,136351724003460),(2047,113810192081032),(2049,3800421137435417001991),(2050,55528357437472),(2051,1116978479696093205),(2052,1013428677709635731),(2055,16710942820),(2056,10330613552982870097937),(2058,1010197459362780702218998349890),(2061,1117003218775326857),(2065,614084758006532751171349880980),(2066,38386863039906499495460884),(2067,4685896366076239069216),(2069,7748194942240954539450896461873196),(2071,7969822202790015082632),(2075,10330568516987066195975),(2078,9150274191577006022788),(2079,136901412257846),(2081,1144051203006300232),(2082,628933990896997336276363714585),(2083,9150409305613543809165),(2085,767554863178799545422083964932),(2087,8191340761509577040022),(2088,1026937276964839565),(2089,85772108308513),(2091,10957820880733260390441),(2093,1724912745834659862),(2096,255041944849045820856086970372),(2097,986407079945412756),(2101,1013427027301343385),(2105,1013423728363749521),(2106,11806353090425982754833),(2108,572010484828979232),(2110,1333105624627838993),(2111,1031444175731146949),(2112,188022797295683),(2113,3468379739159299039239),(2114,89462466222551896017911816),(2115,84122371457159),(2116,75566055071188231870718099),(2119,122406174444905658178486278),(2120,11363649245956488470569),(2122,232759023736076107084845989908),(2124,84628386433217748785111057),(2125,1117002668414541833),(2127,13134536697924534214661),(2128,26296350433634148407255060),(2133,8194885793540530644027615652159513),(2134,973052910991602402545413726274),(2135,918830541989707921),(2136,122113314174696520581120029),(2137,1441221702901375008),(2138,1441182120482775072),(2139,1108007568621101203),(2140,7637870875408476635281),(2142,117108525670452),(2143,828746454008995975),(2148,25388807397082652290990086),(2149,999917878962077875),(2151,15089733919008555704326),(2152,99135717629532080812924953),(2153,3300654585889090928967947576314385321760595986),(2154,21103644623539124252712787714802597892),(2156,11437553330685045284889),(2157,262463237855234218180017823750),(2158,9371617095063800545304),(2159,9076770979995400216723),(2161,51513264173823492832552645276297535510),(2165,54500497985454437489177164987538407430),(2167,1148541614467752086),(2169,59376849362961),(2170,14942245541958624911366),(2171,123160135065756),(2173,69825498374173),(2175,11806488217656794357777),(2181,14499438108649850052614),(2183,21542830140),(2186,229252201357348),(2187,55616491349508641578876944),(2188,17047543934),(2189,2924897),(2194,963886874261626905),(2195,571987392802848790),(2196,990904631117979781),(2198,4685743240939995136020),(2200,7969952819276588228761),(2201,6896281735733863701920086403203078),(2204,15101132872),(2205,9408771827179080302737),(2206,1711543788449021997),(2208,1117016417478811854),(2210,10330559509787341668357),(2211,9408825870374407446678),(2212,118211393167513),(2214,10367642179909597126688),(2219,963883583445459078),(2222,102762605759835960454053894),(2223,3726652177190167846972),(2224,140202632208507),(2225,122406949352292283289100309),(2226,193520556703769),(2227,572010484828921881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751764 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc12009c63b0025 0x5b410942b1847a 0xad44ac82b102e2 0x26e44e78a6b13ae) (w 0x4c4588003135a 0xd2a109c979131e 0x420c59484f9124a 0x11c443b846d0426)) (q (w 0x26b44e789791396 0x4c041823d0006 0x84e4dc88b1131e 0xc0611e8129039d) (w 0x30844e186330425 0x26b41ed89cf047a 0xc4dc898f0026 0x14ca009c9791162))) (q (q (w 0x2e4c39c421388c2 0xc860098c9b060b 0xf6c606873303dd 0x19c12680fd015e) (w 0xc8411781ad111a 0x234c0948013131e 0x326a117c8b10462 0x26b44ac8173224e)) (q (w 0xc8600988b10006 0x1cac36283110775 0x393a1a5cab91766 0x3c7457d4359881a) (w 0x215c1ac861305fa 0x1be425884c50696 0x5a40b88da1133e 0x300c08d8131023e)))) (q (q (q (w 0x273c4bc81ad0356 0x4c12383db1162 0x171c2e285b90642 0xf6c66b8003135a) (w 0x312c7fe861286bf 0x426c1b0c2f30e86 0x1b9c4eb835f00ce 0x91c2dc88b10642)) (q (w 0x732190c013045e 0x2a84500811f10fa 0x368c3c983f30636 0x5cc86c83fd12d6) (w 0x73635a83db0676 0x267c52a834b0475 0xc6e458811b0262 0x6a61ed8ddd0351))) (q (q (w 0xcf47c585810bf9 0x302421c891f01ae 0x5a419ec7790e86 0x7344ac831b0352) (w 0xc4d689cf0b8a 0x8bc12381e30b72 0xc8411c888d0026 0xd844ac43659162)) (q (w 0x17141b281cd00ce 0x8e444686e713ae 0x26b44e782470642 0x16e400988b10006) (w 0x6b20e6c22f03c6 0x234c1188129060a 0x22c44c781cd0106 0x23ac8238778845f))))) (q (q (q (q (w 0x215c4ba80a8860b 0x302430280d701a2 0x267c2d4834b060a 0x91c2dc811b0262) (w 0x8bc1af8239111a 0x23e44ac80130106 0xc16458898f039a 0xdc0ea912910ad)) (q (w 0x96401980a9040e 0x302405e80d704a6 0x5a43bc87fb0643 0x23e44ac83050352) (w 0x91c1af8239111a 0x20c2dc8013045e 0x7341d688b1131e 0x272a0e6c0131936))) (q (q (w 0x28c44ec822f8c76 0x1ce439b8aa113ee 0x234c1188129035a 0x22c4001898f135a) (w 0x138c7c64305839a 0x1c8466c80eb01e2 0xccc3d287ab1442 0xfe41ff877704ca)) (q (w 0xa7a075c6b50dee 0x3ac446831b02c6 0x1ddc17e88eb015e 0x267c37c871b0b52) (w 0x4c4096811f2216 0xffc1fc82ad0236 0x273c4bc90830dee 0xc1412383db131e)))) (q (q (q (w 0x13044ac86b50026 0xc4d688b1039a 0x3ff448f82f281d7 0x91c19e41638322) (w 0x247c52a89ea8637 0x58c18d829f10d2 0x25640758239111a 0x22c400189ad0982)) (q (w 0x4c1828247039a 0x2842075c0131936 0x1bdc070827307f2 0x4a41b58a0b2106) (w 0x273c4bc88d30462 0x7341ed88b1131e 0x1ad400189ad01d6 0x1e9c136911481c3))) (q (q (w 0x47c37c8b951e3a 0x420c37b82ad025a 0xc82182c6b507b6 0x289c161431b848e) (w 0x1de44238391053e 0x91c3fd831b0b22 0x81c2d4899e8643 0x74c0d4811b0262)) (q (w 0xc6c05b8ce105f6 0xc840b481971ffa 0x91c1828239111a 0x25e4260895901c2) (w 0xc4c789ad139e 0xeb40e680131162 0x3860098c9b01d6 0xf5c42f8f6d0ffd)))))) (q (q (q (q (q (w 0x282c37b86f91e3a 0x25e446982310252 0x1bc0e683db139e 0x263c070808300f2) (w 0x1ad400189ad1162 0x1e62e7877880df 0x1bc302874302c6 0xc4d684c112b2)) (q (w 0x263c0418067039a 0x4c45880e12136 0x2b7a009c0131936 0x190c13189c304ea) (w 0x4a41ec80130d6a 0x1f6a037c8b111a6 0x7bc71a80e70996 0x1c04399880f0f4e))) (q (q (w 0x16ec2df8301181a 0x275c789812907b2 0x25e4469823100de 0x22c400189ad139e) (w 0x27aa037c013092a 0x17044dc82471a7e 0x1bc2dc88b1135a 0x19b2070c0030026)) (q (w 0x1cc3c48efd1dc2 0x69c0b8816d1b56 0x256452a874b035a 0xf6c4e789792142) (w 0x22c45cb899f047a 0x4c00189ad00de 0x73611e874a81d7 0x36840f7c14b0961)))) (q (q (q (w 0x25e44ea81cd0356 0x16ec11e83db139e 0x3844eb8bb50b7e 0x267c32189c3135a) (w 0x4c001806f172e 0x73645880eb025a 0xc0652d868b17d5 0xa843a581ab02d2)) (q (w 0x16e44bc81cd075a 0x22c407089d7047a 0x1a486781ee839b 0x3ac0e6806712de) (w 0x267c3218bb51386 0x8f42dd85bf172e 0x22c44d689cf12f2 0xc009806f07b6))) (q (q (w 0x326a037c0e113ae 0x1be03789b901c2 0xf640378ee10195 0x38645888d30252) (w 0x1cfc3d38ae304c5 0x270c13d878d1542 0x275c81283ff0c86 0x5c400989cf12f2)) (q (w 0x8c4094909502da 0x26b446983d900de 0x26e437388b10006 0x3db449a40e181c2) (w 0x203c42f8cd911ea 0x1e143c6870b1442 0xffc1fc8a0704f6 0x25e44eb898d0d6a))))) (q (q (q (q (w 0x42540b88459139e 0x26b41ed806f047a 0x22c432189c30006 0x8f40e740eb8026) (w 0x1eb42a784268253 0x1ce439f8aa11402 0x2d9a0e6c23d07b6 0x32ec50387a51fca)) (q (w 0xd7410e86750cf6 0x5c40e6816d08b2 0x7361ed823d212a 0x203c3d380e70be9) (w 0x272a073c78d1542 0x39c7be8073039a 0x27544bc89cf0252 0x8f407080eb176a))) (q (q (w 0x1bc1ed8003135a 0x2e5c4cf86431386 0x2a7a0e6c0131162 0xd740e683390572) (w 0x25e44ea812901ce 0x5a485089590026 0x2e5c4cf80eb176a 0x1bc11e909501c2)) (q (w 0x22c400189ad07b6 0x39c5208daa81cf 0x42844cf895914aa 0xc4d6823d172e) (w 0xf6c07080131162 0x2ddc5508a7c81cf 0x1dcc13283330f4e 0xf6c03987890df2)))) (q (q (q (w 0x27543a1807880e7 0xbf44234079911a 0x1fec3c482c30ee6 0x1e41d680770722) (w 0x19c039888d1896 0x283c0b48171055a 0x4c4e78979212a 0x3841238003135a)) (q (w 0x44b44ac80e71372 0x40941fc83ff07ea 0x275c03783db1162 0x28c0b1807880e7) (w 0x2cbc5014077911a 0x223412387fb13d6 0x13044ac8077075a 0x8e400189ad13ae))) (q (q (w 0x26e403788b100e6 0x1de00980e101ce 0x256403b81911a39 0x26b400980e10982) (w 0x22344eb806f0006 0x1ce45880730472 0x1ce03980e71e25 0x275a03bc2630025)) (q (w 0x1e600189ad02ca 0x2504123829f1a7d 0x38400980791372 0x1cc098899f0236) (w 0x1cec5c840739162 0x9d45d8407995e2 0x4c32189c300ee 0x22c411e83db00de))))))) (q (q (q (q (q (q (w 0x1232009c0731e26 0x275a037cb0709de 0x15f424c40739d1e 0x214c3c288090d96) (w 0x38630881bc80ef 0x2ca2073cb230dad 0x236c40840eb88e2 0xd6c0bb81008253)) (q (w 0x245438587951b0e 0xf6c7488dd710da 0x4c0d0833b07fa 0xc4d689d70b82) (w 0x170479189448263 0x5960a3826082c7 0x8dc1ce41cd81a2 0xc4d689d70b82))) (q (q (w 0x90c52a80e0839f 0x3860a983a3030e 0x275c2388419133e 0x256400189ad131e) (w 0x73c46980130262 0x13fc07541ef845e 0x298461840eb8102 0xafc7c1421d9336)) (q (w 0x1bc69a853e84c3 0x1be51089f708d6 0x215a13dc0952079 0x279c1fa8869007e) (w 0x98409a80b71766 0x234c0a98a5504f6 0x61c0378a21111a 0x8747e3813112b2)))) (q (q (q (w 0x4c0e7898f03de 0x26b42f589d70b82 0x3cfc151406f8006 0x267c039841908e6) (w 0xc4d6898f0262 0x21a4551426193ae 0xa8600981531766 0x275c130806f1a9d)) (q (w 0x9862068b0480df 0xbec06881d314ed 0x2dc05e897b0b22 0x295413d82610542) (w 0x272c2388419133e 0x22347e3818700de 0x275c2e08013043a 0x26b44c7813112b2))) (q (q (w 0x234c0f785eb0006 0x8fc075406f839e 0x1be1ed806e81d7 0x54c0f7d01b037d) (w 0x12544cf8a3b14aa 0xa8a130c243030e 0x10641ed8073009e 0x26b40e788d304c2)) (q (w 0x25644eb80130006 0x2a72027c06f0262 0x44540588c530266 0x1ae454487af0e02) (w 0xccc19788131016 0x25e4253863f1672 0x25641ec8237139e 0xc4d685bf0b76))))) (q (q (q (q (w 0x3f2037c98f09fe 0x2ec07e40738182 0x3540ef82fa8163 0x13ec114822510ae) (w 0x8546d741318492 0xf2434286e0839f 0x1b040e7822705f6 0x102c09890b910ae)) (q (w 0x9240f180b10872 0x1d2421040b1813e 0x2bc1fa81c903da 0x3440fd82290446) (w 0xbec0398856815f 0x89406a81db03ba 0x27c12484fb0452 0x3bf469b8ede8263))) (q (q (w 0x4cc3c48aa113e2 0xbf433881770f4e 0x2d4473884210226 0x3fc09883f50816) (w 0x2c446d80af026a 0x1bc4468249076a 0x4c4e789790b72 0xf6411b81e3009e)) (q (w 0x26b44c789590676 0x2d2476f406f8006 0x5dc1bf82ff0e16 0xbd45d8881302ea) (w 0x1bc0658df316d2 0xf6411b89cf12f2 0xc4d689590676 0x2ce44998f6080df)))) (q (q (q (w 0xfd41fd8e4d0d66 0x2de42d08f271396 0x263c02789cf12f2 0xf6411b8003135a) (w 0x9c85840af8676 0x131477e87751eb2 0x6f413d81dd10ae 0x89406881c902ca)) (q (w 0x273c4bc84fb0452 0x16ec2dc83d9046e 0x92400189ad0b7e 0x18a2013c1690026) (w 0x2b2c17e86b904e6 0xfd42058b5116e2 0x22340578175004e 0x16e42dd85bf17e2))) (q (q (w 0x8dc02789cf12f2 0x3bd44cf833b07b2 0xc4d6898f12b2 0x442013c06f058e) (w 0x204c0ba83fb04e6 0x37cc5b48bb10d72 0x1bc0138ed10196 0xc4d689cf12b2)) (q (w 0xc02013c3d9046e 0x10a037c1870746 0x31c4cf815708ba 0x1bc2dc889f1c0e) (w 0xae404d82851396 0x295c25f88030536 0x2faa037c1870746 0x92411480d50a52)))))) (q (q (q (q (q (w 0x3f2057c411030e 0x25405780b18172 0xa6418940af8492 0x215c00a80c10c66) (w 0x77452d8a9f05f6 0x2bc09a834f03b6 0x8a411280d501a2 0x2fc444682492276)) (q (w 0x61c20881e3076a 0x13c1ec802700de 0xc4d6898f0026 0xc6419882e8815f) (w 0x3b445b482f50d72 0xddc03780af0b72 0x1b4c00989cf004e 0xc4d6898f009e))) (q (q (w 0x2c42013c3d9046e 0x236a057c237144a 0x3b0c0e380b9812a 0x109a060c2a30236) (w 0x31e1ed8c530d5a 0x4f42878b431fc5 0x361c59d80291eb2 0x1e9c4fe89f71542)) (q (w 0x1c9c3ae80c70f4a 0x16ec1ed8efd0eea 0x9fc88a40298b7e 0x1984332876d0e02) (w 0x2f745b288131016 0x3d6c86440c787b6 0x27dc6c38b3b1e2e 0x17d440988090e16)))) (q (q (q (w 0x31c3dc888d0052 0x25e428f8bb51242 0x13c00981a1139e 0xf6c01388d3131e) (w 0x1ffa014c003135a 0x3bf42f840c78c1a 0x202c7dc8bdd1e5a 0x141c15180c70fe2)) (q (w 0x273c4bc8029133e 0xa600189ad131e 0x3b0207fc3db17e1 0x24ac6c38b3b0202) (w 0x1e9c4fe8aa11a0a 0xf6c19d8eeb0f4a 0x30241fa81288223 0x204c06b82c9183a))) (q (q (w 0x1dd42628bdd10ae 0x16ec2df80ff111a 0x90c4c789790b72 0xa428f8111176a) (w 0x9c4ac804f11a6 0xc4d680130342 0x391c03840ff939e 0x215c2d28169017e)) (q (w 0x54c12184dd159e 0x5dc08087008227 0x2f746f98bb11016 0x116444681130eea) (w 0x2ed408880ff043a 0x6844e789790a3e 0xb1c1ed898f0026 0x26b401388d30052))))) (q (q (q (q (w 0x3fe4ac8003009e 0x22340e380b90381 0x15ec1518bf10236 0xa416380ff133e) (w 0x263c00983db0486 0xc01388d30bd6 0x1d7c157402992b2 0x1be41c183851686)) (q (w 0x1fc41a98fb902d2 0x31c08d81250f26 0x15ec28382a30272 0x25e43dc8bb5133e) (w 0x26b44c7804f0026 0xc01388d30bd6 0x223411689590676 0x169205cc029047e))) (q (q (w 0x193c0388ee51b1a 0x2dc15040c782a6 0x22341168013012a 0x3fe01388d3047e) (w 0x227c05f85ad040d 0x236c4bd80c703a2 0x4c0a990bf01fe 0x8b401388d3009e)) (q (w 0xb1c014823f111a 0x15ec06040c78172 0x2e416380c7133e 0xa4116823f111a) (w 0xa62f580030026 0x4c01388d301c2 0x1c8406680ee8173 0x30c42dc87ab0452)))) (q (q (q (w 0x20427f8335043a 0x9ec05f82a08183 0x2954060888d0e1a 0x4c1218411030e) (w 0x234c01483db131e 0x2e605c804f004e 0x263c027806f0025 0xc4d683db0052)) (q (w 0xcc413a84cc80df 0xbd45d8880b0632 0x31e1ed85f116d2 0x223406385b90165) (w 0x267c1ed806f17e2 0x263c02780130172 0x1be014802711a6 0x2fc84380ff1405))) (q (q (w 0xa402784110e1a 0x8fc446802711a6 0x126a059c01300de 0x270c05ccb8504ea) (w 0xd3c54f82c30c66 0x15ec28381bf04f6 0xf6c76c80b3133e 0x1ee405f908719c2)) (q (w 0x10440c391470e1a 0x1bc116823f111a 0x263c01388d30052 0x26b402785eb0026) (w 0x1ae45a840278006 0xa63ba8a891f3e 0x71a037c263004d 0x2841248de902ca)))))))) (q (q (q (q (q (q (q (w 0xb1c5318335111a 0x256419d88d300de 0x190c4e180130ade 0xb1c13140b3804e) (w 0x90c23e88db1602 0x9c2b780b302a6 0x29947a440b38026 0x28141728859098e)) (q (w 0x314c21385f707ee 0x16ec1ed87a71016 0x183448540cd8b7e 0x4e41ed8a010fca) (w 0x3342f840e18546 0x273c4bc80e11016 0x256419d8027092a 0xc4d680b3133e))) (q (q (w 0x5fc2058130819b 0x3be0508d1d0e86 0x1f042a1852b08f5 0x34147618e9302d2) (w 0x16e42df80ef058e 0x141c02785eb12f2 0x1c1c12182a30236 0x33411f888d0026)) (q (w 0x267c07087f10f26 0x12544ac833b0166 0x3fe00189ad004e 0xb1c4ea85df01dd) (w 0x3fc4f48169037a 0x223405080e10fe2 0x46c12180cd047e 0x2cc4cf82a30e0e)))) (q (q (q (w 0x13c00989590676 0x9c24a8003135a 0x6fc0e680fa8167 0x455a066c1870492) (w 0x15bc7828d2721ee 0x223405080cc81df 0xf6488a87a71ef2 0x9d4009856f11a6)) (q (w 0x9c32189c300de 0x4c28f82610166 0x38207fc0b3004e 0x1e9c6058ad10cea) (w 0x16fc006888d1862 0x125400985b90b76 0x358446983db004e 0x26b407f899f00de))) (q (q (w 0x2cc02784110006 0x22340508604801b 0x451c00680c7047e 0x9c0098411030e) (w 0x3584469804f0166 0x3607f899f00de 0x9e0e0809b11b5 0x13e89481b51021)) (q (w 0x27c51681cd06a5 0x17f2037c24b0ad6 0x1bc10f80d72282 0x8d4446809f145a) (w 0x92c37389d710c2 0x344dc856b12b2 0xa7c2fe406f8026 0x9442b5815f0167))))) (q (q (q (q (w 0x402430840c78b52 0x15ac06388db1522 0x234c009800d1372 0x201464d406f80de) (w 0x25e44c7806f133e 0x4c0d089ad139e 0x2564001800d1372 0x297c817406f84c6)) (q (w 0x15ac1d1824b1d66 0x4c037800d1372 0xa1c70f89c281ff 0xe442c8805f04d6) (w 0x234c0de8ed9056e 0x1ad46218fc51fe6 0x267c28383a3001a 0x1bc31d89cb01fe))) (q (q (w 0x263c00189ad0026 0x61c00689b91936 0xb6a080c01300de 0x74476c81190d06) (w 0x267c35a8c4311a6 0x6041a7809101fe 0x4c03781010c22 0x26e464d8003135a)) (q (w 0x29451a40ff801a 0x1bc1d180ff0aea 0x1be00689b90026 0x2960fb80dd0445) (w 0x4a07fc471077d 0x40600689b90496 0x46c0b28a131e49 0xf6408081c50382)))) (q (q (q (w 0x256403788d3058e 0x4c00689b90ad6 0x54c16381c08203 0x15ac037810104a2) (w 0x406009800d1372 0x3a7c3c98a011ca9 0x172a088c33b11a6 0x4040b48111058e)) (q (w 0x344dc895900de 0x3478941018026 0x40608089d70223 0xee429089c91e05) (w 0x44e23885071d5a 0x273c4bc880513ad 0x25644c780130342 0xc4d68101133e))) (q (q (w 0x2960528ed88203 0x344dc86e70201 0x15ac77a899e8203 0x26e40098003135a) (w 0x3ca47bc4119801a 0x234c4eb83e70253 0x332098c88d00de 0x4c080814704f6)) (q (w 0x33400c8652819b 0x4c408c806f026e 0x336469800d1372 0x175c06b849109e5) (w 0x267c06691411f5a 0x234c00189ad1dea 0x4c00689b90262 0x1bc094888c819b)))))) (q (q (q (q (q (w 0x311a099c9d707ce 0x19c3d0413d8f32 0x4f40b281bf1d56 0x1d9443286db07ea) (w 0x16e44e182751816 0x1a9409b85fd0c66 0x267c1f381870d6a 0x1bc4eb81011dea)) (q (w 0x95408c8003135a 0x26e446980cd0266 0x364a08cc013001a 0xbf40e48897077a) (w 0x88c3d78a211962 0x217c42983f50b22 0x13742eb907301ae 0x61c08c914115ca))) (q (q (w 0x4cc12a8ef5133e 0x33430e83e70d6a 0x4c00189ad13ae 0x234c080800d1372) (w 0x23a43b240cd8222 0x116c05941119e1a 0x41ac1ed81111386 0x204128856b0b52)) (q (w 0x3340378335131e 0x446009800d1372 0x10ec2508b350f89 0x30c14881bb0086) (w 0x3b6416181350722 0x2042388d2101ba 0x3b9425d83db0d6a 0xd642eb861305de)))) (q (q (q (w 0x212c4e18251030e 0x40400689b9019a 0x272c088899f0026 0x26b44eb898f00de) (w 0x19546e040c38006 0x27dc5008f4f1392 0xfd420f87a50f4e 0xd6430982fd0186)) (q (w 0xcd412884dd0bae 0xf6c35a89791096 0x26e40668003135a 0x4444cf8187001a) (w 0x275c4c7806f1396 0x2d0a061c1010026 0x11455a89f71e7e 0x12844bd87c50f86))) (q (q (w 0x215c027843b08be 0x11c41288377209e 0x26b41ed898f0a0e 0x61c00689b90006) (w 0x3340098ee50202 0xf342758dc0809f 0x3c845008f4f1392 0x1e943d389f71442)) (q (w 0xfd42c8841f05fa 0x40aa08cc3db0d6a 0x21ac83e8db104da 0x1fc45ab87671402) (w 0xa7c4ec84c50ff2 0x1ad428389790b72 0x1bc088899f07b6 0x26e400189ad131e))))) (q (q (q (q (w 0x30c74d4133801a 0x270c0408251009e 0x33419a884b0232 0x344dc81010026) (w 0x25e44e78003135a 0x1bc088899f0266 0x13e4eb89cb131e 0xbf420f90d505a9)) (q (w 0x4e430987af0ece 0xa8c1ac885f024a 0x4cc027825915ca 0x4444cf83db030e) (w 0x273c4bc8081066a 0x344dc80cd04a2 0x272c4eb80130202 0x2a42027c98f00de))) (q (q (w 0x4040c38a5504f6 0x344dc8013019a 0x9ec05e82528187 0x4660c38ee50ef2) (w 0x136c52e843b0a41 0xa7c4ec80bf0fe2 0x267c28381190b72 0x4c08080cd0186)) (q (w 0x263c4e58003135a 0x344dc804f111a 0x35c60487788187 0x16ac12c8187053e) (w 0x13c44680c30267 0x344dc80cd04a2 0x415a027c0130202 0x267c1e28f0d0886)))) (q (q (q (w 0x20402783db0222 0x1bc4468335131e 0x23ac10d8c08809f 0x2fc8438ed91c3a) (w 0x9440808119053e 0x26e40278013019a 0x9440278133001a 0x40400689b9019a)) (q (w 0x344dc86e70026 0x53c46d80a4809f 0x30e5848f78814b 0x107c80d83f50ddd) (w 0x217c0c387af037e 0x23e457280a512b2 0x344412c833507b6 0x9440f1857500de))) (q (q (w 0x4c027800d1372 0x190c12f89c2814b 0x1bc00189ad0236 0xa7c1ed9131133e) (w 0x15d44eb888d014a 0x13c00689b90262 0x101c1dd40cd8026 0x81c10486830192)) (q (w 0x6fc80d81d10c9a 0x236c47c8959019a 0xa7c2eb809d0b56 0x15d40378003014a) (w 0x4c4128888d13ae 0x4c027800d1372 0x275c47c806e813b 0x9d402e40a592b2))))))) (q (q (q (q (q (q (w 0x6fc08d86b515be 0x234c4eb83e7030e 0x15d405080a500de 0x26e404e8255009e) (w 0x71a02ec013001a 0x3b62052cde91db2 0x240c0df82590286 0x1bc05282c7030e)) (q (w 0x95402780a10aea 0x4c00689b9013a 0x344dc86e700ba 0x4e1398102801b) (w 0x32ba027c0531149 0x65c09a405d8486 0x27627c86f280df 0x1ea2052d0451399))) (q (q (w 0x64409a40c9852a 0x33625f8197097e 0x4062a090610a7d 0x38dc16680852109) (w 0x1e4c3b287131862 0x38437c86f10f4e 0x141c19d9003054a 0x4e40928b9707b6)) (q (w 0x38607a88a2810b 0x115a07ac5c31499 0x1e9c2de84f90e16 0x1c0459b8b3910be) (w 0x8f407a83db15ca 0x2ecc30241038d6a 0xd32088c097016e 0x1f4c3ba89dd1706)))) (q (q (q (w 0x2ce43a585bd09f2 0x40c08f8afb166e 0x18dc4d3898301ea 0x1a6c11e86b507b6) (w 0x26a4083894d074a 0x1944006800312ca 0xc0068f9b001a 0x41e530863e8207)) (q (w 0x34001810315c1 0x29ac32189828207 0x40c4d48965134a 0x20c18b41198006) (w 0xf6c4d489651306 0x4c613a8a7b047a 0x914684893d01f5 0x1e9c618888308a2))) (q (q (w 0x2954098856d1816 0x46413a88ef118e 0x18dc4d38a7b129a 0x341ed81031326) (w 0xc0068ae10006 0x3ee001800d1f36 0x3ec28f80032249 0x40e088813481f7)) (q (w 0x142088c3a90019 0x40fa028c00d0c6e 0x344408051056a 0x11a028c11101f6) (w 0x25da08cc00d0c6e 0x21b4488845907fe 0x1ad44c68a0704f2 0x18046bc824107b6))))) (q (q (q (q (w 0x2524321895104ea 0x8f42e08dcd12aa 0x14408c80fb0fe6 0x139440641318222) (w 0x464374894f130a 0x3408880510262 0x3431b8e4480a3 0xad43c3411980a2)) (q (w 0x3ec028800d0232 0x190c4e241318222 0x4f637181339322 0x3ec09e86930f0d) (w 0x444006813100a2 0x8f417640518232 0x18dc4e386d30222 0x3431b8a3f001a))) (q (q (w 0x8f42e08bb08233 0x1ba413a83db1366 0x4644c48643137a 0x3ec00681110c6e) (w 0x2d0414d8e1a8233 0xce433c867b0736 0x2d041fa87f68263 0x34a098c67b0262)) (q (w 0x180441282790e16 0x34e08f87f904ea 0x43445ca84c70ee9 0x1cf439f87c90f5a) (w 0x11c40418bc70356 0x2b8a08fc5c70b8a 0x335c0b681711e52 0x20c18283db023e)))) (q (q (q (w 0x43440f38d64823f 0x171c57288590f8e 0x1cc209ec4710b8a 0x225c4f3852d07f2) (w 0x28044358dc1173a 0x1fc45ab87af0ece 0x11c44fd85450ff2 0x2b520a1c6b507b6)) (q (w 0xf6c4ec8ae50cf6 0x14b444b884e828f 0x1d9c385885b10d6 0x1fe43f88b570f5e) (w 0x5c40d1814707b6 0x4b406941478106 0x51c0d485450286 0x1ad408f8239027a))) (q (q (w 0x2204238808307b6 0x34e07d81110232 0x34a08fce3d0019 0x34440811f1fea) (w 0x220407d40d381f6 0x2b8c1988004823f 0x1ebc38590b3084e 0x335c81b8ae510be)) (q (w 0x352a002c3db0026 0x1ba44d8412d8c86 0x19847d4412d825a 0x288440e893f09ce) (w 0x214c42c870b157a 0xf6c2e28ae510be 0x1ad4300827904ea 0x3c746ba86f8827b)))))) (q (q (q (q (q (w 0xdec50689e70836 0x302c3b287f110ca 0x3ec1ed8005027a 0x1804088827904ea) (w 0x1ad408c80d3025a 0x38f469c800d023e 0x444069811f025a 0x11dc0734005801a)) (q (w 0x3912069c5c70cd2 0x39e0068637000a 0xac46d0809d0961 0x11b41ed88770026) (w 0x8f4041800513a6 0x3ec07384710222 0x466371800c8027 0x16e421440138026))) (q (q (w 0x4204312862b02d2 0x1d044fb8abd17fa 0x434420887cd0f86 0x4c215843112fa) (w 0x3ec11e80e708e2 0x4e00280510222 0x3400980050cb5 0x146374800c8027)) (q (w 0x4c073c64b1321 0x1162002c00d000a 0x1b8c00240138b76 0x432459d4005801a) (w 0x49a07dc33b06ba 0xe741fa822d0b46 0x1fc208fc1871bae 0x326433d8b411816)))) (q (q (q (w 0xf6c0018005009e 0x170458d8544824f 0x13c23886b507b6 0x24e2096c003000a) (w 0xb8a09ec72d04e6 0x214c40480770afa 0x143c09e82a718c6 0x170416c89c91682)) (q (w 0x19ac35a83db1532 0x11c447381270cd2 0x4b40018005009e 0x1dc4358d5e827b) (w 0x170409e89f716ae 0x239c33586b507b6 0x1de0018005009e 0x1a6c09681690262))) (q (q (w 0x22ac2388a991136 0x1704088800d0c6e 0x4b60018005009e 0x47c4668a2300b9) (w 0x44431b8047074e 0xc002804f0b82 0x176006812d0ae2 0x9246f48165195d)) (q (w 0x1dc33d8b1c823f 0x44402e847107b6 0x1760018005009e 0x18dc4cc8a9901c1) (w 0x444006805d00ef 0x1760018005009e 0x24ac1f1908f1f3d 0x8dc565863107f6))))) (q (q (q (q (w 0x3ea096c2a507b6 0x5d40bb812d0c62 0x274c16c833b16f2 0x3431b89cd08e2) (w 0xf6c0018005009e 0x47a07dc11100ba 0x30c444783a70ae2 0x19044e28c0b0f4e)) (q (w 0x26841ed80fb12b6 0x34088805d1166 0x17600686e3000a 0x273207dca970269) (w 0x47e006863711f2 0x356441187650049 0x9d48488b491816 0xa9453d89d30266))) (q (q (w 0xc02783db023e 0x192c4504025800a 0x18dc3258988823f 0x19043258986825b) (w 0xcfc0bc8a148263 0x3c7464c84790df6 0x1ad413c89e7024e 0xc002804f0b82)) (q (w 0x21940738d390c02 0x4b40988c0b0fe2 0x174006802507b6 0x9600686e30222) (w 0x9402ec6e90e49 0x960018005001a 0x2e4093d00f0019 0x14027850707b6)))) (q (q (q (w 0x4b601281110006 0x2e400686411389 0x11c420c811107b6 0x13c0128507025a) (w 0x17408c8003000a 0x1760068003000a 0x2e6002800d023e 0x3bf42f88d250bdd)) (q (w 0x2c847a441198fbe 0x40208fc4490cc2 0x410c2e08ae516aa 0xf6c02e8507001a) (w 0x13c1518139024a 0x49c0128003000a 0x23e44e980848203 0x17416c81270202))) (q (q (w 0x1402781110546 0x3437180250006 0x1402780b901ca 0x2aac02340858006) (w 0x18dc4c489cd110e 0x11e05c805d001a 0x3dcc7968d390231 0x202c618804713b6)) (q (w 0x183415187a70fe2 0x141c16c811104ea 0x39408f83db00ba 0x13c01280850172) (w 0x343718003000a 0xacc1c9400380a2 0x362ea8006800b 0x1272012c23719cd))))))))) (q (q (q (q (q (q (q (q (w 0x4d2023c4f91f1e 0x28340e5405181a2 0x16ec28686b70f06 0x167c007405d93ee) (w 0x250474d8a170a2a 0x1e22042c5a90ace 0x91c04240b982da 0x1a9c57f8518810b)) (q (w 0xd3c02541018336 0x44601d80fc8097 0x79208ccbb50f71 0x47e2b181892292) (w 0x3a092c6231ee9 0x4d2093c72b1516 0x2f405b85910ea2 0x2de52a81d51766))) (q (q (w 0x41fc3bc8ed318bd 0x2de05b85a50bd2 0x2d32096c08b0269 0x437c09a4131a15e) (w 0x4ce3518489090a 0xfc209cc18f1599 0x318c0de876300ce 0xfd41c8829b0492)) (q (w 0x1fd4439839f02c6 0x18cc4e580eb111a 0xf9209ec0030b82 0x50e319883f0bba) (w 0x144467780f704ad 0xf0c03081350152 0x11842f18599000e 0x16440cd86a70a26)))) (q (q (q (w 0x1b1a0a3c003068e 0x1af437b414f82c2 0x2fd43b990db1e3a 0x1d041ee90b3035a) (w 0x282c2f888130f5e 0x273c2e090830762 0x54e11e808312f2 0x55e36985eb0dd5)) (q (w 0x4d4005813320fd 0x125c2ad85130912 0x2232005c0030e3e 0x2ffc11682350262) (w 0x152c469874d07c2 0x26e40748b250d76 0x156c1a4871f0016 0xc32186d306ee))) (q (q (w 0x80a005c15700a6 0x16a405940e98006 0x14ea059c56b04a2 0x12442798bff01ae) (w 0x234c1f0829f1f5a 0x244c00785390166 0x39ec32186330006 0x55c072856b02b2)) (q (w 0x2e458800b0006 0x3a409a808b0319 0x90c0ac89470ad2 0x2872059c003176a) (w 0xd2438f88dd164a 0xc0278ec70a26 0x20419a80fe81cb 0x27f40c940ff89fe))))) (q (q (q (q (w 0xa944a287a50263 0x20dc8568b388267 0x18b4679866f0ce2 0x21dc1bb87f3157a) (w 0x11c544415788e2 0x1e9442987c307ba 0x4cc1fd83f702ae 0x8dc05788770b7e)) (q (w 0x223405988d307c2 0xddc3f9847101fe 0x1a04023c9d7139e 0x190c29c8711131e) (w 0x19144eb80e50dce 0xb12005c8b10016 0x53a072c1a5029a 0x2f7479a414f8006))) (q (q (w 0x204c1e68ac10842 0x1cfc3a08a210f5a 0x57e35a80f50e6e 0xfec5ee8d411511) (w 0x1cdc3a08bfb1026 0x42f483180f30356 0x273c1bb87f311a6 0x3c9c0d085390b06)) (q (w 0x5cc11e8acf042e 0x58e00189b9131e 0x3e62072c00301c9 0x143c695858f0516) (w 0xddc3f987b50f12 0x132432a416582e6 0x31ec7e8809282f3 0x1aec2c340938aaa)))) (q (q (q (w 0x26ac2a9417f8006 0x3cc466481690f9a 0x223427f8335095e 0x20c15285e505e2) (w 0x190c2898645131e 0x2c35d89b9047a 0xc0bf89d70d3e 0x42c20bfc8d30d02)) (q (w 0x1fcc3d2873717ea 0x6060b7816b06ee 0x1b0445b814d03c1 0x8ac0c086770d86) (w 0x11ac3a6813307ea 0x8cc0f181690766 0x4ce00185e50c3a 0x1a5c3688bdd0b6d))) (q (q (w 0x1d046a08a011026 0x4cc0d58bdf0e72 0xf8487d82df13ae 0x20c4e781a106ee) (w 0x18241528233131e 0x1914321800b02fe 0x43ba099c9ad0d02 0x2c71989d71a46)) (q (w 0x26e42aa814f02fe 0x1a02099c9ad0266 0x4cc4c78645056a 0x4e2005c6430016) (w 0x4ce00186a702b2 0x53c0ca819d0269 0x24e35385550126 0xd1c15d81971f0d)))))) (q (q (q (q (q (w 0x2ac03241398006 0xaec06d848b024e 0x8240e982fb06b2 0x65c12385a9217a) (w 0x3a451540658006 0x4f407588d3111a 0x272c321898f0b82 0x42c3fa88730c66)) (q (w 0x23641e589d7073e 0x5642fd8133135a 0x2ae001800b12b2 0x2ac392856b1d65) (w 0x25640ac8133073e 0x2ae00188b10016 0x25644d680930b0d 0x13fc37940db8016))) (q (q (w 0x50c1d9888d08d6 0x191404190bd0336 0x6c32180ab131e 0x2c4ac80931372) (w 0x51c6b1410b8006 0x15dc16190f705d6 0x99c1d98061091e 0x18cc321819b0822)) (q (w 0x1a9c05581a1068e 0xc00589590126 0x191406d89d70216 0x164401f4093935a) (w 0x42f446080e9016e 0x29d44698169048a 0x1b4c2e0815313e6 0x17ac00d8539068e)))) (q (q (q (w 0x256431989cb08e2 0x191404180930016 0xc0558643131e 0x3f04109897a807f) (w 0x295416e88570272 0x42f4460853720c6 0x256420886a1068e 0x1b4205bc0030016)) (q (w 0x1ce46a08a010caa 0x2dc46983e111e6 0x160c304803f13ae 0x1f4c0d085390bd6) (w 0x11c404e88770962 0x272c23689cf12f2 0x2ac32280830c66 0x6c321898f0126))) (q (q (w 0xfe001800b12b2 0xd1c032889d12f5 0xc1238a550b52 0x204428a80b480cb) (w 0x6412385a91c9e 0x3d1205ac003217a 0x11843ce87370a0a 0x2d40b48ffd0356)) (q (w 0x164414f806507d2 0x42f446085a90032 0x68431989cb068e 0x14e44c786450106) (w 0x6c05586430126 0xfc4dc800b12b2 0x77c42b40658006 0xcd40648f78816b))))) (q (q (q (q (w 0x89483980b4816f 0x3d5a05ac29f049a 0x171c2e285031402 0x6ac4f98bc70e72) (w 0x164405a82fa8193 0x145472e80a8816b 0x34406b80fd2282 0xa3c1b880310622)) (q (w 0x190c00c90af016a 0x6840058959068e 0x66001824d0156 0x1b743d8844121a1) (w 0x2af43e486f91392 0x1cf41fc8d9713ee 0x3f3420a8a430e6e 0x5c400c811b035a))) (q (q (w 0x2234064816902da 0x19446983e1016e 0x25e44e7851f0c12 0x11c405586450106) (w 0x272c321898f0126 0x2c4ac801b0c66 0x326c001803f1372 0x2e320803f1372)) (q (w 0x445a00cc46b19e5 0x2a64450828d1f8e 0x3e9425e40318006 0x22ac443828d049e) (w 0x147c0f190bd0062 0x170418483fd0c6e 0x43ec46140318006 0x32d4043403f9532)))) (q (q (q (w 0x1ebc018803f119a 0xc631b8e9110da 0xfe00185a912bd 0x28f44558a990e49) (w 0x19ec52940658a72 0x11c41528b790cf2 0x24e4fe8eee810f 0x278437b826f1e39)) (q (w 0x19ac3ba84b11b42 0x3d443b809d13e6 0x20c11e85c111ce 0x1282054c6b508e2) (w 0x1d8c03d82d3005a 0x293c458402d8f86 0x13543c940ab8006 0xce43478af70c36))) (q (q (w 0x2c57283cb06e2 0x44ca05ac0030bd6 0x19e433d83431a92 0x299457b83871582) (w 0x21643b68abd1442 0x2de1fe885f10a6 0x142c57b8b4f0041 0x1ad40318dad0cf6)) (q (w 0xe1a010c003087a 0x843c98af702f6 0x1bec27c8135008a 0x2d43bb87310526) (w 0x2dc6a28ebf0d92 0xa940268a830cd6 0x1ad41fe8b510c12 0x90c18386810006))))))) (q (q (q (q (q (q (w 0xff45a888d30a22 0x25644eb898f0d6a 0x2c321899f139e 0x8600186450fe6) (w 0xc1c12185110a5d 0x11600181890ac6 0x20419a83990c7d 0x9ec6c68814809b)) (q (w 0x624288877d0c9e 0xc183824f0bca 0x1e9433a87ea80c7 0x8dc1f08b510842) (w 0x45c1e08370816b 0x1b7c13481b70d22 0xfd489d822512fe 0x17940c48249016a))) (q (q (w 0x326001806311a6 0x6ec43480d9001d 0x93c09181d905f6 0xc28d86b103ae) (w 0x9a489d897e81b3 0x2d41fa85e50492 0x4d428d80d911a6 0xda41b38b25020a)) (q (w 0x2234064828f0526 0xa94321898f009a 0x1a7c4ac86331396 0x8600186450042) (w 0x1c4446810721fd 0x234c18385110312 0xc1fe86b516a2 0x1c403189d680e3)))) (q (q (q (w 0x18e4c7804d111a 0x1a4428d85010269 0x25fc114826901a2 0x17940c482492276) (w 0x18c46980b507ea 0x272c152804d111a 0x263c03889d70c66 0x191401089590c86)) (q (w 0x8645889ad0006 0x230416e840b1fb1 0x4d446d81a503a2 0xc1c3be8f53128e) (w 0x1a02031c0030486 0x1c64c7895901fe 0x3c0c0ab87e31e91 0x381c0bb81750b7e))) (q (q (w 0x18cc4e58013010e 0x8dc1f080b507f6 0x1c4446806311a6 0x1f5c321898f0af6) (w 0x275c45885eb0c8a 0x267c4e789590af2 0x8601085390016 0x17c42fb85bd02f1)) (q (w 0x9140c640639ace 0x18c36440718006 0x204c42f886d00c7 0x1ad45ff83df19ca) (w 0x38ac85540c9847a 0x280457389311a8a 0x202c63b87af0e82 0x360a06cc23d1026))))) (q (q (q (q (w 0x36e12280550c9e 0x36bc30c82191665 0x36c019813511fa 0x223403882450fba) (w 0x190c2dc898f0c7e 0x3244eb80d90be2 0x273c005899f0c12 0x19140d082df047a)) (q (w 0xc01089590fe6 0x1b2478086cc8067 0x5ac00f8d9e8193 0x272c1fd83f70606) (w 0x251461e81a7035a 0x1e9c3c987390c72 0xf846db81ff0f6e 0x8cc4e7800b133e))) (q (q (w 0x5ac4df896281b3 0x69c0d683fb0606 0x1e9c39c8945187a 0x263c1f08db703fe) (w 0x8cc005899f01b2 0x2adc2648d5281b3 0x36e8088aaf0fb6 0x2c4cf900701b1)) (q (w 0x256401988d30342 0x2daa010c7f30042 0xce3d38af914ba 0x4d2010c6410041) (w 0xc1c1278df10efe 0xd1433e40d98006 0x1f441ef861f07fe 0x10646be8e830242)))) (q (q (q (w 0x1ad42e089371e86 0x3d60018507047a 0x1d04532892922b9 0x41636681f110b2) (w 0x6b45ea89270e71 0x42e2b28df4820f 0x23e04780990269 0x2c4ca86e9133d)) (q (w 0xc12d40998042 0x48e001825c822f 0xc8a093c0030589 0xc19441398006) (w 0x50e0018356827b 0xdca0a3c00306e1 0xc1ba414f8006 0x55e00190bc82a7))) (q (q (w 0x5320a2c0030289 0xc0aa414d8006 0x586001816082ab 0x9f20bbc0030349) (w 0xc09f41798006 0x5ee0018346827f 0xa3a0bfc0030501 0xc14941818006)) (q (w 0x64e0018a86831b 0x2bca0cac00307d5 0xc1f641978006 0x5460018150833b) (w 0x2bd20d2c00307dd 0xc1f441a98006 0x6de0018462836b 0x121a044c0030111)))))) (q (q (q (q (q (w 0xc24941c98006 0x73600184968397 0x12ca0e7c0030955 0xc26141d38006) (w 0x766001851083af 0x22da0edc0031741 0xc2b041dd8006 0x2b600180ac83bf)) (q (w 0x20f0c0031ad9 0xc2ab40018006 0x79e001859283cb 0x17820f6c0030bb5) (w 0xc30741f18006 0x7ee001859a83ef 0x1bb2101c0030d55 0xc37f42078006))) (q (q (w 0x84e00187288413 0x4ea10ac0030edd 0xc753413b8006 0x86e00187708433) (w 0xdb210ec0030efd 0xc3fa421f8006 0x89e0018e26844b 0xb72114c0031051)) (q (w 0xc422422d8006 0x8d600188508467 0x17ea08ac0030229 0xc86e42418006) (w 0x956001887484a7 0x238a12dc00311a1 0xc472425d8006 0x98600188f084bf)))) (q (q (q (w 0x241a134c0031201 0xc48b426d8006 0x9ce001870e84df 0x1b9213ac0031231) (w 0xc49142798006 0x9fe001890484fb 0x6ba140c0031125 0xc44c41af8006)) (q (w 0xa1e001895e850b 0x522145c0031225 0xc3c741498006 0xa46001839e851f) (w 0xa32149c00306dd 0xc47e428d8006 0xa660018306852b 0x250a0acc00302b1))) (q (q (w 0xc3ee429f8006 0x56e001815a8543 0xeaa151c00308fd 0xc52742ad8006) (w 0xa260018288855f 0x6a158c0031239 0xc25b401b8006 0xaee00184048573)) (q (w 0x1882141c0030505 0xc58c42bf8006 0xb1e001875a858b 0x5a164c0030905) (w 0xc31340178006 0x33e00180ce85a7 0x1b6216dc0031e35 0xc01e42dd8006))))) (q (q (q (q (w 0x7a600181e8807b 0x2302171c0031075 0xc44e42e58006 0xbbe001834885db) (w 0x229a001c0031235 0x19044dc42f18972 0x43409642fb8042 0x2aea086c299037e)) (q (w 0xce457b40198032 0x3c543b1814713fa 0x63419a85fd05aa 0x19c053888d05d6) (w 0x4342ce8b4d0446 0x17540ec874d037e 0x94414c8abb0312 0x4b636986e90abe))) (q (q (w 0x19e44298abd0031 0x234c1f08aef15ca 0x190c152861d025a 0x663748c9b0dd2) (w 0x21c1c481750225 0x1ba44e7898f13f2 0x141c15283fd0c86 0x1ba464d4087809e)) (q (w 0x1e4c5008d448227 0x4c2096c2cd1b2e 0x21c0894131854a 0x26432282fb0032) (w 0x70200cc02105e2 0x7b42b48135028a 0x1cd44d94087921e 0x51a04cc0190042)))) (q (q (q (w 0x1ba434041ed84d6 0x236c60a813484a3 0xb3634286830532 0x6604c801904a1) (w 0x36b43d5913d1259 0x2663b287691402 0x94646483a110c1 0x1ddc39887bf0901)) (q (w 0x2182178d13d0d92 0x4d217ec8d30462 0x43d40b3415b82b6 0xcc4096816f19ca) (w 0x20c1fe86cf17be 0x26420e8c44825b 0x68c33d8341020a 0x1ad41fe838715ee))) (q (q (w 0x35141788e748133 0x1db450087a510da 0x4b404c879313fa 0x263c541866b0cd2) (w 0x1fcc30482a50c86 0x1ad41fe85390042 0x1914005899f139e 0x1a0400c82fb0dd2)) (q (w 0x1ba464d82fb0dd2 0x3d3c675409985f6 0x59e35a873919ae 0x6c409b8ca704b1) (w 0x1304235888d0b72 0xbf41bc81730fce 0x267c4e789ad0b02 0x1ba40d8c3fd0342)))))))) (q (q (q (q (w 0x26400586450c86 0xbec089801905f6 0x25e04b82f28033 0x1d6437e82a7044d) (w 0x32641a80c88133 0x26609781210131 0x644a786e912b1 0x36fc30140198042)) (q (w 0x2722010c6fd1b42 0x8425880c916aa 0xd8c5e68445087a 0x20c28386b501a6) (w 0x3d3c5ce820a8043 0x2643f78f628227 0x266090812f0a0e 0x27ba089c1130191))) (q (q (w 0x3a7a105c505180e 0xf4420087471982 0x89e54484b10682 0x1f3c33a8b451ea9) (w 0xbc60bb8134854f 0xbce3de815503e9 0x267a17dc24d0029 0xfd40af43018016)) (q (w 0x26540cd825502a2 0x6c37186e91342 0xddc29c838d0d4e 0x20c319899912c2) (w 0x191414986471302 0x640058301174e 0x1f46bd82f682bf 0xc167f789be85ef)))) (q (q (q (w 0x3632182470019 0xa64183c7bb11a5 0x21cc00181a507ea 0x1a9c00d82250522) (w 0x6045e443138032 0x6419a888d0f22 0x27b463043178c8a 0x2974500880f22ca)) (q (w 0x10943d987a70f5a 0xf2c1ef83d1062e 0x337c57d88d30b72 0x25e400d8b511736) (w 0x57c18988b10d6a 0x26e400c86331396 0x5412290068633 0x335c2de84f901b6))) (q (w 0x2ce45b785b90b86 0x105c6cb888d166e 0x14e41c6801b066a 0x191435a897906ee) (w 0xfd41ca8d5b07f2 0x66c353817b0632 0x18cc0af83131162 0x6dc0191372))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1026874047126118425),(1,1108003718585311385),(2,74355948497810652570968104),(3,569519521387264314459261501481),(5,1876181),(6,569521637376451075528918802473),(7,14631420108),(9,436899197472964640),(10,4665503911648129457602633107906601),(11,1148513573028438056),(12,1876150),(13,1499169),(16,172881056756116693055962257650208280354836),(18,1002837821979234539649605582877),(19,614083548268930285513466781736),(20,17614238560734473457059868201753870365),(22,15200445917995127324677),(23,4828476134962264234462901205556925385846882309),(24,41376602896702803017405187641793912856),(25,794795891752239671255859773472),(30,1121514519010926725),(31,1013428677710069917),(32,139649050722388),(34,118210990153881),(35,41210388401425706850928720753027637289),(36,262472607989657013525521047569),(37,1107989974220062867),(38,436889298781126673),(39,14362001432),(40,80274080784516),(41,14362550358),(46,1022623705299085164121885474841),(47,828753601908244520),(48,9076694405056833142919),(49,63478344985927296119054332367766650912),(50,38219848675879470237024666455193755672),(55,100615448576132),(56,140198269821064),(57,923333042105360520),(58,31133566403654604560670725),(59,5050844916272896769773550717706264),(60,3578938588818961514513),(66,1013427027636887700),(67,972888032779960473),(68,136901815623813),(70,79723788034088),(71,110510717673609),(72,84121834545192),(73,15237506057471640518678),(75,1013396237553016872),(76,67958870620307305254157228335786270728),(77,84121834528808),(78,3579015167607832838152),(79,84122371432488),(81,1117003217700716560),(82,628943060570866151695617171481),(83,7379346223155702169641),(84,2576128494085509559739884614524953),(85,136351857311768),(86,1026939476592099475),(87,436900846740488221),(88,779210706197217413),(89,1148535013505179793),(90,436883252406698013),(91,63307059427750703956594546680460140582),(92,119989097627472091896922116),(96,3854054010844685934932600067194897),(97,549472142639734801),(99,9150598487584621666437),(100,1837677563364540492),(101,193520556818461),(102,1148519072331235368),(103,8117526766917321523348),(105,4686022490507453284431),(108,7969822188495894102161),(109,9150616508034337202225),(112,1121512861085384728),(114,117110337732755),(115,139654687866952),(116,959353042360238227),(117,31133418946813199529615377),(119,4543789653937504505964140147294341),(121,9150566955240403443721),(122,314468810313172553679990341657),(124,614086268573515963798251610257),(125,68916741670850387210453124),(127,31133418915280304348667921),(128,557140121031371559899413872797),(129,527410819561300834437745917992),(130,20272877081611337564340009058227658772),(131,2150175604047065464286303936905222),(132,1062182779988563372643218333721),(133,9187446923793049788564),(134,65287897924442826694869137),(135,9408875425917187055816),(136,887297097254109317),(137,67798335402768600268083798450056273945),(138,1117016416136388761),(139,12684992669),(140,9408798830634432864296),(143,1108003719524982937),(145,11611185285),(146,115457101795687592563761191),(147,101167016476820),(148,571990140776587281),(149,7140250064340820585500926894383129),(150,172881056390978846596562207282521732022297),(152,15237474514132776968233),(153,118211795673241),(154,9798992004),(155,9150598491436872204433),(156,101166680875141),(157,1033125766064871882756),(158,1107989974287310998),(159,10182981046451145187346),(160,77078097838970445840834623),(161,103366442500244),(162,10268876947),(163,103366039732372),(164,10537312403),(165,3726679194388408827921),(166,14295408787),(167,103366442385556),(168,136901949841558),(169,846764701413171340),(170,10268876933),(171,14295474325),(172,14295441557),(173,86321663197318),(174,8043753310768690602117),(175,15369691220),(176,14295408773),(177,5030592243225893099462214679756825),(178,65969876642460020214227671083705745412),(179,695760689384294112395090477102),(187,1466515),(188,1315075283132653572),(189,1499315),(190,106397573627092320303743008),(191,1315106069726666756),(192,15369347237),(193,1121514518138265747),(197,8191210138977971642510),(198,15369281669),(201,136349710721108),(202,103366442541220),(203,1121512867863625752),(206,136901815623844),(210,1107986675685048468),(212,136901613240344),(215,959350843404001413),(216,5030594719408646355922284775284761),(217,262463237633895815541051154436),(218,12685000861),(219,136901479923860),(220,116560514154520),(228,17114259609),(229,972894631594852505),(230,118211795779737),(231,101167016550548),(233,860288695844176020),(235,1107986675685253270),(236,14429692051),(237,107606942578450010838048836),(238,1148555906038071444),(239,564567156693471051244406833309),(240,25389877308238377689071620),(242,959367887646474397),(243,136901949841543),(244,138000320405637),(245,21103644608692609047026881622062776364),(246,103366039601189),(247,614083548896119584019725844626),(248,140202162454711),(250,7969961797884983779461),(251,990910129817329821),(252,8191210156571835474065),(253,1121514519011074076),(255,3136216726102398369804),(257,564565947324812473158914457748),(258,123155504037921),(259,117108324352147),(260,118211795820677),(261,945860546921898625951481880638),(263,83022859829384),(264,5172633488774402086597522269307020),(265,120960709206169),(266,1121513417485877405),(267,436899197472735254),(268,26296571794549288422514692),(269,7969961814928219381907),(270,7969822190145161535621),(271,135802304004260),(272,4665424676533369262663500282511401),(274,125906363555973),(275,4650127345132261480061202332826576026830471196),(276,1148518521434742934),(278,140199410892957),(279,16643833896),(280,136349912072225),(281,103366442328211),(282,135802304004244),(285,9150566931600166232104),(288,9408956496205822763156),(296,8264843990135156244535),(297,1143996227424780312),(298,84633883999871246226628616),(300,1117016417478754461),(301,8301863581822666064008),(302,75264044945690460454854788),(303,120960776315027),(304,65289853518031261231677588),(305,1646632),(306,122113314269300151577419793),(307,1148536114761842854),(308,1121513419298078873),(310,117110606332051),(311,968375087236694166),(312,1333121018059104264),(313,138001058660500),(314,116010826104980),(316,1107994922022281365),(317,1116976830026489993),(318,7969952807728494747781),(319,117110270623897),(320,950360136958001300),(321,11611185192),(322,1013427027905683609),(323,990910679573217437),(324,11074052136),(325,123709756711065),(326,16711622809),(327,1878102206461943876),(328,12416639129),(329,16711622839),(330,9408839363031146332305),(331,1026915284114505769),(332,10537345173),(335,990910679573004421),(336,9408839364680615092369),(337,135802035404948),(339,4685968447310246895654),(341,12101528036446701166660),(342,16711622696),(343,12416393256),(344,990895282853224595),(345,100617059360808),(346,3800421132487614603289),(347,100616522227752),(348,1148536114761793689),(349,12416639016),(351,75263602223827192726626436),(352,9187478466036428816584),(353,1035923583015108649),(354,1108003718115483801),(355,846777895284154408),(356,1013420427614298152),(357,3800484190580992712745),(358,9150697535989829648516),(361,1107986675685073043),(363,689131016531509288),(364,548888),(365,1315075283132653589),(366,118209782013992),(367,1116994424628510761),(369,83569393713185),(370,1031422182813835412),(371,31133566412661804285370376),(372,38085074311363111413989420),(374,8117414167029421940869),(375,118211795853465),(376,12013584516),(377,8523395679932774555793),(378,436900844928368672),(379,1771072099553237958673),(380,972895728220299359),(381,4665511348959956203258048813342761),(382,1116978479696437303),(384,16644874324),(386,67962460973271555382698941644059910150),(387,1116978478018183200),(388,4685909891718528180241),(389,123709488275639),(390,3579028655863706599444),(393,1117018616098922623),(395,74961850424810095200411697),(396,9150616508034337202238),(402,9187446923794593243177),(424,9408807852129016610960),(426,3726634162791524147208),(433,31133049957863237821300743),(444,314468809722822690777894035481),(448,1603336999258169389),(454,7181353014),(455,57732997112666570104045608),(456,855785096552431766),(464,123155772538913),(468,2039848),(471,9150287691926500687892),(483,3800470679781909127175),(486,210015244574767),(487,1819512527667970077),(489,74961702819326261690867862),(490,25501851677),(494,1441176622521909277),(513,4686022490508392587311),(516,140200551833772),(517,17114325164),(551,75263602088707107264299143),(554,855785096552194183),(562,1026932878649892996),(566,3579060206902842753032),(576,12913153249393488019533),(598,983027757818548724374880436228),(600,15053020595190753755202),(604,15100739608),(606,4685896380920115945494),(608,572008835561480217),(617,9371972920119111884869),(630,17114595424),(641,262472305868950137102397882384),(654,9076816019291618295955),(658,12544240881519320178708),(660,140204578291884),(675,549494682896637984),(677,999917878962077846),(692,10268893316),(697,119303454654488),(700,572010484829167671),(702,14021110830164813267021),(707,16644833407),(708,20937430271891785886033951411335774216),(712,12819292332),(714,1715930838569099332),(722,121510330744989),(727,1724948479425716256),(740,122416283404793580322078724),(741,1013427026496037017),(770,119857304707208),(771,15436906723),(773,4501460464282242719804),(777,67102135280663800793243798),(779,9408956488511255027847),(788,2150098843603716459575852614696964),(794,144296839109091881226960008858410225410052),(799,193520556646417),(802,1876008),(806,945856537599049875),(811,33551455035463848864268334),(812,9076766459352336187455),(814,4501460464282242752585),(815,876646),(819,3726679198787596525600),(822,1585320400316006417),(823,1648386740299874350),(838,9076838531790787387527),(842,7261870235288784176542525006733350),(843,1751958533391704108),(871,2287612460464636952584),(889,3579028678406714949640),(890,3449113),(891,4686022485557973057568),(892,1823994134176776196),(894,1842008532686258180),(897,940940827135368200462667366429),(898,1751958533056086060),(900,1769972931565568044),(904,123159664861280),(906,69521425946093487897444506),(907,3318029),(908,24483625863555102978187268),(910,3318031),(913,3547409),(914,123159664394264),(915,3252501),(919,940940827135368202111934808093),(920,4021840609816753848364),(927,3514649),(928,3547417),(930,3318043),(938,3252517),(942,3252519),(944,2150158273491089243907087965470759),(947,3547433),(948,3481897),(950,3547447),(953,1783483730447679532),(954,14942340130748496445506),(955,1819512527466643500),(956,8191178622027387027601),(957,32038674262801896899411984),(964,1787965337157812228),(965,4990007617582904154594447344156804),(968,8191322743263783526545),(973,1265563178176782358),(975,28412966877236173258014740),(977,38387195049768031000723464),(983,3547457),(985,4686022494354065981472),(989,69823149375517),(995,3449161),(996,3481929),(1001,14610298737421724516418),(1004,828760198239387709),(1005,262470492148165809933201719312),(1008,240186664672854735527751106568),(1010,229253879201852),(1011,279245718563242001),(1017,1491011),(1022,972895731307323525),(1024,7748194937404992988558750296588350),(1031,3514721),(1035,314468810313127516583399710761),(1037,229254953082957),(1038,3449189),(1039,3481957),(1048,9150409307262811250830),(1052,74961702783289766882574481),(1055,968387731620339857),(1056,1860040527677186103),(1057,103374594950229797806350343),(1060,11474338738489728098345),(1062,8377266582831528379438565226373161),(1066,29319919505397767626555414),(1081,1116993323170717828),(1083,436899197473046560),(1093,210560637960240),(1098,38387195238936259928244256),(1103,140204377366732),(1111,15302664292),(1114,13134536697925339783204),(1117,4095636594410358407207),(1131,1720444884026662999),(1133,136349710737540),(1135,1130524467044843668),(1142,828762948495523990),(1158,1945608370505981984),(1168,614084151735684356859524358184),(1179,4685909891720541372436),(1184,1013427027905683604),(1186,1441205211233746973),(1195,12986944724889436946449),(1203,1711427238807380041),(1206,74355727132375417770532904),(1209,68916741670855888258367620),(1227,279253415614455830),(1243,123709488275613),(1247,84633957858827069777190932),(1248,1531279404750774345),(1252,12618144960200965808201),(1256,5054687132360810635284),(1263,29319919442325929816432660),(1264,224857241919534),(1265,1148536666665304217),(1267,210015244501054),(1268,1540282755446382614),(1270,1711554781082427469),(1272,3416421),(1275,3383639),(1276,4685864854624353722423),(1278,3383607),(1279,1148536116775346377),(1280,3416445),(1283,4501460470880117825568),(1284,391859898771775510),(1285,3468379716619109343251),(1289,1116976829422428209),(1293,186922815889428),(1296,3383679),(1300,1121518367771648213),(1303,968384434159108228),(1310,119302649348120),(1312,270238519308484625),(1314,209460992016416),(1315,311992929939422362203222278210),(1316,3579091736498884837398),(1322,117110270566547),(1324,1878056575655551012),(1325,1148519072331612310),(1326,3416405),(1330,3449173),(1332,1013427028241260745),(1334,123709488177287),(1335,1720444884831944759),(1336,3137857),(1348,262470492037476332793191841836),(1350,1040450275608486041),(1352,8301994186211859808392),(1357,3136252754899148898312),(1359,1148518522240155798),(1362,119307279974472),(1367,6896712543703238288210665618481172),(1368,3800484190580992712726),(1371,3514709),(1373,123709488152729),(1374,3383655),(1379,30226281653053584241303577),(1380,1261048029516054545),(1389,3121509),(1394,25502408764),(1395,10330424401798990340103),(1396,311992928758686608703602655273),(1398,968374537145409671),(1399,571990141716283430),(1400,1441184868859060241),(1405,69823149604896),(1409,2629929),(1415,2693503880481030275089),(1423,3449175),(1429,38387896201690914952200230),(1430,3579028678406580731912),(1432,3449129),(1433,140202632265907),(1435,549492487161872416),(1443,1441221703438303264),(1448,67076719362077),(1452,58488587660618966618668486763624284192),(1454,13209309965288424726560),(1457,1013420427614232709),(1458,486442091439161376),(1463,122408425186410819356295234),(1474,1531279404348096585),(1476,13134536697925339521029),(1480,10330613552982870114321),(1484,115457101795687044351639596),(1485,4686022487209387999264),(1493,6973418754547791839305),(1495,1878060425019949116),(1498,140202431127709),(1502,1337624621243465764),(1504,972888029558005829),(1511,31132127499066211769253910),(1513,436889297707237393),(1518,1585320400316342304),(1521,1265558230038773780),(1525,140204511576247),(1526,3136315805293932101652),(1527,140204243116222),(1528,436889300056219665),(1531,1121514519011033236),(1533,15237402456538739040278),(1534,10330505466592283009046),(1535,69823015346208),(1540,779210707002597518),(1545,9224480046622218576019),(1549,436893148481191968),(1560,1441205211099373585),(1561,2287643989510319243286),(1563,139654687866976),(1565,972895731307806868),(1566,175925081907225),(1567,13134568225872584286281),(1570,10920801280799883444249),(1571,1040435979809603719),(1572,1531271707766267929),(1578,423386199433068564),(1580,279245718563225617),(1582,6715317471448866209846),(1584,314470321470415540720478142508),(1589,25994340335148078815395844),(1592,549494684440174633),(1594,7969822190145161576581),(1602,12101501001654058950673),(1606,87970662121607),(1607,12685009052),(1610,1261025489527685125),(1613,16644841598),(1617,13208332683068834390054),(1619,122059683840145),(1620,954848893111279751),(1624,210015244632126),(1625,100066027610166),(1627,109961632350269),(1631,14647012062339038109700),(1633,8052809885368284702762095335383058),(1634,13208364209366676987945),(1643,18858631228),(1646,210562987048992),(1647,572010485097414688),(1648,96218006036620),(1649,1396163717401862163),(1650,8782597827190822194161359450800153),(1653,314468810017979606455774847022),(1654,1616818657256849416),(1658,564565947767651439914572292244),(1662,14942159953224739758086),(1664,38387453520386983515840553),(1668,905311496568971397),(1670,31133566403654604560826376),(1678,1117003219043762321),(1684,10330613570575056158737),(1685,1396163716931960851),(1686,1333088032240345093),(1688,14094708658021262041135),(1691,1603336999258398793),(1693,707144865620787336),(1697,208913987674157),(1698,3113019),(1699,8265136754348713410696),(1702,10330559509787811454981),(1704,108211847827261846859669536),(1709,968378385771675814),(1710,175924880547857),(1716,175930383753248),(1719,108312969494662),(1722,10920927381589449711621),(1723,208915397386317),(1726,572010485298741280),(1730,972895730300797023),(1733,67707889651730002742575252),(1739,1819512527466668073),(1747,59485508650031222213458178638443257922),(1751,87970662170757),(1752,25502113852),(1755,229253879136276),(1757,1531279404347629573),(1761,210015244501039),(1770,69825297104956),(1780,972878684850626695),(1782,7969822186296534294537),(1784,7969822190145161560199),(1785,3579091736497408442390),(1790,990912328840544404),(1793,3800484194429417726025),(1806,8301958157414907936913),(1808,71946615422703817642537930996089880601),(1809,9076770979992178516051),(1814,12617964804669589348377),(1818,1585320400517308441),(1830,1148555359436914878),(1833,140202162692249),(1835,3578997150457994027016),(1842,9076770979996205965462),(1844,7969898747490334834833),(1846,1400686560898859058),(1849,1441205211233591313),(1850,210015244501047),(1852,255046176163273530137538510873),(1867,255044968012293734397450125334),(1870,1013431976446238877),(1871,1396185707164614678),(1874,2695489),(1879,68010047175511386971357332),(1882,7969880750134456926341),(1887,25502367789),(1891,119311306506264),(1895,2576128491667288936085707345477676),(1896,67076719624221),(1898,136905774383158),(1901,1396185709043703846),(1902,3579091736498885025817),(1906,999920074092650643),(1908,851274898043265171),(1910,12101501009351378804804),(1929,17114792032),(1934,1819524075560099884),(1939,32439284269078),(1941,69822679744541),(1948,1441205211233648665),(1953,572010484828962848),(1956,186922815889476),(1959,1878068120661958733),(1964,14647106643980540108804),(1971,1531279404348096589),(1973,14094852773211485651023),(1974,208915397386285),(1975,732949363068065805943653335046),(1978,1720444884832075831),(1980,175924612145169),(1990,1216014784571498502),(1994,12101455965657785245703),(1998,855785096552431751),(1999,1819512527802261548),(2000,1477232909882040388),(2001,74960779977662785447960598),(2006,1013423726082072711),(2014,1603338098971279396),(2019,88520953921552),(2020,108202661326193491427246103),(2022,2287666498711490560008),(2026,8302034753246343667857),(2036,999887088273965119),(2038,1008906931979452512),(2040,1878056575655624781),(2046,136351724003460),(2047,113810192081032),(2050,55528357437472),(2051,1116978479696093205),(2056,10330613552982870097937),(2058,1010197459362780702218998349890),(2061,1117003218775326857),(2065,614084758006532751171349880980),(2067,4685896366076239069216),(2075,10330568516987066195975),(2085,767554863178799545422083964932),(2088,1026937276964839565),(2089,85772108308513),(2093,1724912745834659862),(2097,986407079945412756),(2106,11806353090425982754833),(2108,572010484828979232),(2113,3468379739159299039239),(2116,75566055071188231870718099),(2124,84628386433217748785111057),(2125,1117002668414541833),(2127,13134536697924534214661),(2136,122113314174696520581120029),(2137,1441221702901375008),(2138,1441182120482775072),(2139,1108007568621101203),(2149,999917878962077875),(2153,3300654585889090928967947576314385321760595986),(2161,51513264173823492832552645276297535510),(2165,54500497985454437489177164987538407430),(2169,59376849362961),(2170,14942245541958624911366),(2171,123160135065756),(2173,69825498374173),(2175,11806488217656794357777),(2183,21542830140),(2188,17047543934),(2189,2924897),(2200,7969952819276588228761),(2204,15101132872),(2206,1711543788449021997),(2208,1117016417478811854),(2210,10330559509787341668357),(2214,10367642179909597126688),(2223,3726652177190167846972),(2224,140202632208507),(2225,122406949352292283289100309),(2226,193520556703769),(2227,572010484828921881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751764 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2804510880f00c5 0x1ad43b287630ed6 0xb54011817e80c7 0x1dcc3aa806305a2) (w 0x3afa031c6450c12 0x36c03183df148a 0xffc1fc8d5b0536 0x5ec4dc831907ea)) (q (w 0xddc29c838d0036 0x18e00c86b512f2 0xf8446985d5062d 0x6400d8afb0796) (w 0x201c24040db80c6 0x351436489e10e62 0x28044f38afb1d7e 0x1e9c33586691442))) (q (q (w 0x36c21287b30f4a 0x14e41c6801b0c12 0x18cc4e586b506ee 0x36e03185eb0032) (w 0x191400c863305f5 0xbdc006900682ff 0xa6c0bf888d066a 0x66c2ea8d5b072a)) (q (w 0x5ec03180db07ea 0x57c00c86a70c66 0x3632283131162 0xcd42118db70f4d) (w 0xf8418880f7111a 0x16c02b88d3032a 0x4d408d82990302 0xb4c12082b90452)))) (q (q (q (w 0x1914112829110e6 0x57c00c86a70036 0x1082031c00d13ae 0x18241f081090f5a) (w 0x36e32280190036 0x104413385e50029 0xcd4446824503e2 0x64322863302f6)) (q (w 0x3220bfc00d13ae 0x162c6d8831513c2 0x46c1728a47045a 0x17c427089ed155e) (w 0x280437a880f22ca 0x1e9c3d487ad14ba 0x36c469817f1e72 0x5ec30480631162))) (q (q (w 0xddc29c838d0036 0x344eb89790032 0x2172031c15f1372 0xba44698d450212) (w 0xcb4198817f082e 0x14e41c6801b0c12 0x22c4322800d06ee 0x1a9c03183f50006)) (q (w 0xb92064c15f0032 0xb0c116805b0316 0x191400c863302f6 0x6340f9814681b7) (w 0xc9c09a818b0456 0x95c0ec80db15da 0x66c353800306a2 0x179400c817b04ce))))) (q (q (q (q (w 0x91456388d281b7 0x99c2f280db002a 0xc45880c903e2 0x5ec304806307ea) (w 0x1a9c00d86450c66 0x344eb815f0032 0x190400689d70dce 0x561fa81e6801b)) (q (w 0x18e08d83cb0285 0x326320800d1359 0x2e00c800b0371 0x170449b8063166d) (w 0x18e35a801902f6 0x36e08d8299075d 0xb0c64782cd0349 0x6f42c884550722))) (q (q (w 0x92c06d8143039e 0x5ec031871110e6 0x3400d86450c66 0x6414882250a0e) (w 0x340e489d6801b 0x32400c800b1162 0x3680383ae8017 0x1f1c81b89c921d5)) (q (w 0x214c42c874113ee 0x48404c811310be 0x182404184710042 0x1ad428380d30c8a) (w 0x84321898e8043 0x18cc4e589790036 0xc0406489cf0032 0xd8c08340218016)))) (q (q (q (w 0x21dc04e84b10132 0x263c041847108da 0x6c30489b90c86 0xc04283800b0c8a) (w 0x6431989cb12f2 0x275c37380c9139e 0x71a005c6410042 0x25cc13e82c70402)) (q (w 0x156c0ac851304c6 0x44200cc00b0426 0x144c4b98c3b0ffa 0x1812010c00b02ae) (w 0x344046822303aa 0x80a031c2450332 0x3ad44b9811f0d0a 0x734177855b0312))) (q (q (w 0x236005851302b2 0x7640ab80630205 0x27620e90d28133 0x3260a681610269) (w 0x584068c289024d 0x66157801881a7 0x29744e0881b1001 0x3b40348f8c8207)) (q (w 0x3a94642406981e2 0x3fc43ba40eda1fe 0x17c41e786731016 0xff466f90271736) (w 0x3fc43b68eda81e3 0x945b788131016 0x42c41e78032804b 0x225433580f1004a)))))) (q (q (q (q (q (w 0x110c1fe8d01054a 0x142c3148b2a804b 0x14846a282770cf6 0x219452e8a0114b2) (w 0x1ad422183fd1cea 0x6f404d82d68067 0x554646813481e3 0x27c12481bd028a)) (q (w 0x41e11d888c813f 0x297437a880f0255 0x4263d387a90f5a 0xe5409a81390b21) (w 0x1a9c0bd819b03b2 0x1962088c2dd0576 0x53a089c6a702f6 0x9b409a81610512))) (q (q (w 0x46c0b481a4823f 0x5160a4815a8257 0x53669b911b17b9 0x50a0adc3a90b0d) (w 0xfd41e581e7028a 0x5ec35a8b9b166e 0x5861f0860a82bf 0x6941cb82b70191)) (q (w 0x606510810282ff 0x62e51490f70581 0x144c2ac815712e5 0x78c0fd418d8016) (w 0x80413041958b0e 0x1ff4450828d038e 0xa1c0ca818d0002 0x1564289815b02ae)))) (q (q (q (w 0x226a0cac00b0b0e 0x6e6000889121f6 0x161a0e6c00b051a 0x43ec4a441d58c96) (w 0x230c00088a10266 0x2c0ad819503aa 0x814587886e8267 0x226c6a383fd054a)) (q (w 0x18dc14680011156 0x656005815b0b0e 0x444d820517fd 0xf2c1008021038e) (w 0x1ff401d819504c2 0x6345fb8cf5007a 0x144c0ad8157050e 0x4cc24a85870ab2))) (q (q (w 0xa4c0e640218016 0xf601e878a831b 0x6562ac869902f6 0x56c0c6808d0372) (w 0x2c2c38559015a 0x8609984950042 0x5a42358849070d 0x4ce152854d0a92)) (q (w 0xff45e78ded0f45 0x6e60c781a4831b 0xcd411f818d1292 0x63614c80d910fe) (w 0xfd44f382f90585 0xc1628a2104de 0x1b344a48853031e 0x6344618cb721f6))))) (q (q (q (q (w 0x159414681830d6a 0x7544c480011142 0x161c34c815b0c6e 0x19840f5418d8016) (w 0x31c44b38d450066 0x110c45680b70d6a 0xa9415386690cd6 0x2de00583fd1152)) (q (w 0x1fcc44d81971156 0x18dc149828d0002 0x634010815b0b0e 0x90c08541978016) (w 0x7362c3810b8532 0x18dc45582d9016d 0x56c00088a30b0e 0x2f407b40b78016))) (q (q (w 0xb0c02b805b10de 0x9bc0eb8c850b22 0xa3c0cd87c502a2 0x228c45484430d32) (w 0x2dc44d800b0c6e 0x7340ad85870002 0x2c010818d032e 0x37a410e813480af)) (q (w 0x110c07688711f8e 0xff45a888c51196 0x388a02dc00b0d6a 0x25443058ed10312) (w 0x2de0058cb3117a 0xfd413c8d851af9 0x6c0c780030372 0x82a05bc6b5016e)))) (q (q (q (w 0x63c001886507ea 0x16c05b80e08007 0x12540c185650d32 0x32a4161405b8342) (w 0x66c13781a503ae 0x22ac44880251136 0xb6445188a9115a 0x16c005800120a6)) (q (w 0x18dc0c6819700ae 0x842c3869902b6 0x16e44368a6e8043 0xa941c381330eda) (w 0xc9401e402587fa 0x944a7817b0526 0x169473286b502d2 0x1a642898559050e))) (q (q (w 0x844d989b10c02 0x2c0ad85870c6e 0x161c146810a804b 0x6640a28146807b) (w 0x182a02bc54b2196 0x16e35a8aef0cf6 0x16c1e586af00ad 0x9ac019846b0b72)) (q (w 0x110c6868c711cf2 0x1ad432589850106 0x944ca89b512d2 0xa9401e88a71362) (w 0x844d98293129e 0x2c0ad85870c6e 0x10743b28c4480af 0x110c096805b051e))))))) (q (q (q (q (q (q (w 0xa9c334864b130a 0x26544d889b512d2 0xff401e88a7004a 0x18dc01089b3054a) (w 0x2de005815b0b0e 0x1ce439b83f50301 0x1a640cd825502a2 0x6c2c389b512d2)) (q (w 0x2c4d8815b0106 0x253c32580bd930a 0xf44538057016e 0x842c38025132a) (w 0xf6146808c804b 0x253a02bc2a500b5 0x15c147860b0006 0x261401e89950886))) (q (q (w 0xa3432586b507c2 0x26cc4d886990aca 0x23240ad85870c6e 0xe0058021004a) (w 0x84001802504a1 0x192c05e8994804b 0x253c1498325032a 0x56c00188a7004a)) (q (w 0x2292001c5870042 0x268c0ad80530002 0x270a001c00b0006 0xacc47640218016) (w 0xadc7ce40258576 0x380c4a4403d8576 0x1a6c76a895100a7 0x14c4a940578016)))) (q (q (q (w 0x254a029c00b12a2 0x16e4aa894b01ea 0x141c49b812b1491 0x5a4524408d8b82) (w 0x2de0e581c30a0a 0x4fc03d8447005d 0x1ddc3938f590e2e 0x35140ba82d90ee6)) (q (w 0x21b43d7913d0612 0x170473a88651402 0x7b2017c3fd0d6a 0x6d459582d10672) (w 0xbc18a832d053a 0x15f4074810d147a 0x1d9c500880f02d2 0x219443584bd049e))) (q (q (w 0x39d41fe888d10da 0x22c40c989cf0612 0x270c76888d30a3e 0xbe00586b50b82) (w 0x6c14887d91e85 0x22c4017895902f6 0xbe0ad851f0006 0x202205ec23d20f1)) (q (w 0x170463085f100ba 0x215400e80b880bb 0x13a42718135206e 0x272c5cc8c47229a) (w 0x281c4bc88d700ba 0x25640bd823d0a8e 0x17044e18ed122ce 0x295466e800b0d6a))))) (q (q (q (q (w 0xfe478e87730e8a 0x151c4e780bd07ea 0x234c8b38959047a 0x1ad42e089c31da2) (w 0x16bc6e1401d8016 0x170411e801d00bb 0x760ad802f0006 0x6f4326901b0af5)) (q (w 0x90c0c382810382 0x3b444ac88d30522 0x22c4283857901b6 0xc2e08539133e) (w 0x458c78e402f8d6a 0x401449b8a491afa 0x270c4cf823d0a0e 0x740178979139e))) (q (q (w 0x2c0ad80030b82 0xbe0e78296803b 0x19205cc64b0039 0x18dc00180310ae2) (w 0x3ac43c40318a3e 0x31744a4895301b2 0x35bc13e80b680cb 0x6c13f844f057e)) (q (w 0x564056806502f6 0x19600586370ae2 0xb8c768815f1121 0xc40d480651136) (w 0x56c00185c10172 0x254a018c6b5003a 0x1fcc4a489550152 0x233c0544065a2ce)))) (q (q (q (w 0x3b4446188bf119a 0x2a205bc6b50b82 0x21fc444888710f6 0xfd41c983271a76) (w 0x1bdc01c803500f2 0x6941e5829702d2 0x8540f28143039e 0x1a6c14980b702ae)) (q (w 0x8f4325806502f6 0x56c00185c10062 0x2c35a801d0c6e 0x2340af88c48063) (w 0x16c768869b0526 0xc2e09167047a 0x260202dc6b50c6e 0x6c046406580ee))) (q (q (w 0x15e402b80530352 0x170402d80b900ca 0x7431b815b0006 0x1a444b9401d8062) (w 0x2fec09283868063 0x1c940b989fd1442 0xff40018539003a 0xad4325898480a7)) (q (w 0xc29c87250752 0x15e00e86371366 0x328c14d8fed072d 0x744d88003157a) (w 0x5fa02dc00b02f6 0x740698fed02f6 0x19634d829302f6 0xfd414d8fc913cd)))))) (q (q (q (q (q (w 0x5ec0b48151072e 0x288455e869b0526 0x2241e58cd680ef 0x1c9403b805b0356) (w 0xa4c4d886010a72 0x26cc001869b0036 0x16e005801d0c6e 0x20c02d873704a9)) (q (w 0x1a6c032864b130a 0x15c4a782930036 0xc29c87251372 0x32540b24057803a) (w 0x3b3a02dc17315ce 0x141c4da89691ece 0x26c402b89950006 0x3a7a032c00b003a))) (q (q (w 0x265435a85071cda 0x14e4392817300ae 0x416a03cc003003a 0xd0403283cd0552) (w 0x214c3f1913d00f2 0x14c26083fd0f4a 0x26e431b89b30c02 0x26c429c872502e6)) (q (w 0x2c001801d0d6a 0x16440fc81b480a7 0x46c44281cf0286 0x59c0d581a700fa) (w 0x28244f488c90b72 0x27dc51083cd00ee 0xa4c0bd89b512d2 0x14c4a7801b0c02)))) (q (q (q (w 0x15c4ca85390e4a 0x18dc4d9815b0006 0x2c00e89b11372 0x40dc2e4877680cb) (w 0x1f8c6b490b31a9a 0x151c03287a50e6e 0x14e4392801b02b6 0x1ad44d889b512d2)) (q (w 0x253c0018057132a 0xe005801d00a6 0x15a200ec00b115e 0x14e0e081c70136) (w 0xc2b582af0496 0x55c042405782b2 0x2954037802480cb 0x1be0bd80d303ca))) (q (q (w 0x172a03bc6e90005 0x31d416b4079855e 0x92c0c4821b038a 0x216001855f055e) (w 0x272c54682590bf9 0x19c446833505ce 0xa640ec81bf021a 0x92c2ea86e90abe)) (q (w 0x22655d846b0312 0x214c09882f31395 0x3cac19a8ae5111a 0x11ac04488d307c2) (w 0x157c37485d51576 0xff4042801d0006 0x22614c8eae810b 0x63c1488113060e))))) (q (q (q (q (w 0xc2af89590036 0x12e400180850dd2 0x4d2042c003009e 0x2d1a031c09700c6) (w 0x27f43d28239066a 0x2d8c0b48387111a 0x272c09a83d3054a 0x29b431c81d91d3a)) (q (w 0xff417e82630baa 0x236001855d0342 0xf443bb8d31168d 0x29643c988650f4e) (w 0x1d5c5ff83df02f2 0x426c54d812f21ea 0x110c4e783770fe6 0x25e0b7898f133e))) (q (q (w 0x18e0ec85d500c5 0x2b2439c81810e6d 0x18c4468239012e 0xc2f589b7133e) (w 0x263c4e783770fe6 0x68417e83fd011a 0x76a031c01d010a 0x2ffc3f688230796)) (q (w 0x25e35a854719ca 0x2740198fa10209 0xa3c63887650f8a 0x1fcc35a816b0346) (w 0xce221809706ee 0x1d04500913d21c5 0x21b443287af0eda 0x451413881b2812f)))) (q (q (q (w 0x1ce43b283871d3e 0xcc04b81030f26 0x1ad400185eb133e 0x20c1fe89cf0fe6) (w 0xce0d0837705be 0x18c01989b705f9 0x2344c781a10006 0xc374801d010a)) (q (w 0x17542ae81008067 0x31ac3f34063848e 0x964811408d961e 0x234446883f0f22) (w 0x25e42ea8afb0796 0x263c08882470036 0x236001895900c6 0x6d43098123028d))) (q (q (w 0x1c62382bd026a 0x48404683f51ab6 0x110c54d811b025e 0x444031898f0106) (w 0x5ec2ea81d9048e 0xc185899f0336 0xbea003c9590036 0x3de44df888d0c72)) (q (w 0x356c15d87af0e82 0x2b941fa811310be 0x234c80383e115f6 0xc2c4cf801b000e) (w 0x17540d0895902f6 0xc01986e90006 0x26b2003c01d010a 0x14a003c00700ee)))))))) (q (q (q (q (q (q (q (w 0xce125856b02b2 0xb5a029c0571161 0xb1c46d825b0466 0xb2489c8bab055e) (w 0x1ad4283801d0006 0x1c029899f1162 0x263c2b9808680af 0x21645328b851162)) (q (w 0x15c46983e115ca 0xabc00185eb0496 0x14c4cf85071162 0x234a029c01d000e) (w 0x34dc675405782c2 0x2fec429881915ca 0x1944c784c108e2 0xc300840305fa))) (q (q (w 0x5cc4bc89cf0342 0x7435a83fd000e 0x32c41a088ba80c7 0x27f45108e9f070e) (w 0x18c117407787fa 0x14c15d895900c7 0xe1c3118cb0810b 0x2364fe8a2117f6)) (q (w 0x107c3c08265066d 0x3db47b38ceb0eea 0x2343d288530fc6 0xff40b9801d0806) (w 0x17142e385070d6a 0x25e11780070982 0x25e44e78085133e 0x21602982bb12b2)))) (q (q (q (w 0x234a031c06300a5 0xf2c1f0814302ae 0x73c7748206813b 0x34c08f80c9026a) (w 0x46c4e8805e8153 0xfd42c881d30506 0x3ff405482b7007a 0x6c069809d00de)) (q (w 0x214031895902f6 0x273c04b405f80a6 0x14c02f899f12f2 0x4f41448ffc80c7) (w 0xf40a28235029e 0x940688ffc80df 0xf40378145036a 0x25b40a2402582f6))) (q (q (w 0x4e410f814f1ffa 0x942c88283022e 0x34031895902f6 0x68402f899f0a0e) (w 0x960038053010a 0x21c0e081af01f5 0x56412581c71be2 0x77a01ec00b0ad6)) (q (w 0xa4401e40538d22 0x51c1878296807b 0x2c0ab820d05da 0x22340508ffe80bf) (w 0x3c46983e10186 0xa2c35a828500ca 0x222a031c0030496 0x17c50989e70796))))) (q (q (q (q (w 0x17f43488a910b72 0x16a401f88db026a 0x15ac056824b018e 0x375201fc00b0006) (w 0x35c6d7406f87c2 0xcd407d888d010b 0x17f48a08f2b1f5a 0xfc469806f0b72)) (q (w 0x15ac0ac824b00c6 0x22c41fe80250006 0x3514630403f8016 0x18e35a8d771eda) (w 0x214c098853d0119 0x171431c89cb00c6 0x25e400e86db1eea 0x944ac83fd0d6a))) (q (q (w 0x412a031c98f000e 0x1484291844b0432 0x1db452e8a01227a 0x18c43688650f5e) (w 0x7435a8979139e 0xfc4cf850707fa 0x18e003802512b2 0x1dc16a807b1eb1)) (q (w 0x2e143f687e30ece 0x195c170832d053a 0x1b6c7ba85c50fa6 0x1ad432e89f907fa) (w 0x18c40b801d0a0e 0x273c4ac803f133e 0x1be4bc8007004a 0x89c09d829d1a59)))) (q (q (q (w 0x338c29289c11086 0x29745008b1f227a 0x219c3d7876d0ece 0x1974037886d10ca) (w 0x25e44e7806313f2 0x141c1fe801d0d6a 0x944ac803f133e 0x41442544063800e)) (q (w 0x16d42cb86390e2a 0x3f5407e8fff09b2 0x17ac4c785730142 0x182c00588b10496) (w 0x223451086db0b72 0x3cac572833510a6 0x141c03181e307c2 0x25641fe803f133e))) (q (q (w 0x7435a85390006 0xa01fc007004a 0x1d84250403d807a 0xc7c3d485c50f8e) (w 0x1b3c21287b30db6 0x29c01a82a280c7 0x1be0bd8455072a 0xfd42128a7100c5)) (q (w 0xddc446833500de 0x15a031c0670036 0x1974031827b0c9a 0x44e414081bd0886) (w 0x454125818701b6 0xa4401e899f0a0e 0xc45886b5007e 0x273c0128007003a)))))) (q (q (q (q (q (w 0x6d402981e4807b 0xa5c067403f8016 0x33846d780bf08ca 0x223401f82eb01aa) (w 0x1942d481570fce 0x422201fc00b048e 0x45c70e829704e6 0x34740a482b103a2)) (q (w 0x2c12c824716c6 0x11ac44685b9194e 0x6c41bc87e70982 0xb7c17e803f133e) (w 0x9429c800307fa 0x25640b981a1139e 0x17a01fc007007a 0x49a029c1df0d22))) (q (q (w 0x4a2017c00b005e 0x1a0c030405787c2 0x114c53484a90192 0x97c09b808f1282) (w 0x20e48a0406182f6 0x15c446824d00c2 0x19446987bb07ea 0xc00d80250ace)) (q (w 0x2c0c1ee4057807e 0x40dc0f0406184e2 0x2cc437a8d751592 0xcd45788a410f52) (w 0x18c07c888c80c7 0x17c1e581b5081a 0x25e446982470b52 0x17e28f801b02f6)))) (q (q (q (w 0x27c43b48fbd1edd 0x1ce439e8277088e 0x282c8418cc30f12 0x330a031c75d0106) (w 0x2ebc39c81ab02da 0x18c7678661087e 0x1eec1ff83f90ee6 0x1ad42a3805f07c2)) (q (w 0x7402b898f0106 0x25e44e78025000e 0xc00d8377007a 0x3dac80a4057807e) (w 0x27dc5108f4f13ce 0x5c43d287a70dfa 0x1f9c212812f0242 0x1ad4283833518b2))) (q (q (w 0x353481b84ac80bf 0xf443a08b1f0ee6 0x279c37b886d10ce 0x347202ec6b500ba) (w 0x10340fc40638562 0x20c43bc4065836a 0x18c12c80d71812 0x223402e85b900ca)) (q (w 0x6c4bc89cf00be 0x684283800d048e 0x1e6c0d5400d8006 0x112c5f18d4c80c7) (w 0x5c40b690f50df2 0x1b487a40658a0e 0x43d2031c0630f3e 0x3d3c5f68739206e))))) (q (q (q (q (w 0x3c7403280631d9e 0x151c28383ff07f2 0x18e00e80070d6a 0x20c32e850306a9) (w 0x342e385c5131e 0x151c031805f00ba 0x15c4cf85070d6a 0x25e401e803f0036)) (q (w 0xc2f58025139e 0xc3748007003a 0x1e01381c68007 0x36382875302f1) (w 0x16ca00ec2ad0155 0xbbc00c8213021e 0x62404f40199d8e 0xa3c405863f111a))) (q (q (w 0x263c00c899f0886 0x8430e85eb04c6 0x26b445889d7003a 0xc4eb8f130006) (w 0x962d281f68033 0x14c46c581770a39 0x1082013c0c9026a 0x41d201ec3d107ee)) (q (w 0x138438c403f87f6 0x17c418180e3003e 0x202c61e81ad1c6a 0x36dc0ff81090e72) (w 0x6848038231139e 0x7e4cf88d307c2 0xac3a08cbf1a51 0x18fc5e98b2d1026)))) (q (q (q (w 0x13fc6ae803f0ee6 0x8f401e898f139e 0x2234122809880af 0x1794079805700bb) (w 0x25644eb87f3176a 0xc00c8263135a 0x18fc2f2805c80bf 0x275c02f87ad101e)) (q (w 0xc131898f135a 0x2cb427f810680bb 0x43c4c781d901e6 0x1744cf85850886) (w 0x26b44eb81a10c3a 0x8f42f58021131e 0x176001801904c6 0x15e4c7807f00ad))) (q (q (w 0x1dec1c08adb1a85 0x30f401e805707f6 0x273c30087f3128a 0xf84131823d12b2) (w 0x17446980190042 0x32c6a88a4680af 0x2af4500880f1b62 0xf843d287a70f5a)) (q (w 0x17446980570006 0x18043f9823d029a 0x98c4c789cf0032 0xc4eb8f130042) (w 0x267c0b48fa28033 0x7403c80890592 0x11dc05740579162 0x3a4078405d8b7e))))))) (q (q (q (q (q (q (w 0x2cca02fc2430532 0x223411f88550b72 0x5c20981191242 0x34c00189d7176a) (w 0x263c02f816911b6 0x1c2bd801d1162 0x7429c85eb0486 0x64131898f08e2)) (q (w 0x3b92003c8b10532 0x2442ec81350bf2 0x2ac40b4825b0136 0x26e403c8057133e) (w 0x275c00c8021000e 0x98c4c788b1003a 0x203c39740078006 0x209c41687af1402))) (q (q (w 0x16ec0a68da7105e 0x1804057823700ba 0xca00bc00308e2 0x5c4dc88b1003a) (w 0x98c4c7800711a6 0x1e3f980210032 0xaa401186630019 0x328c25088b5187e)) (q (w 0x2af442087c9103e 0x110c29087e30fd2 0x11c4003899f0a0e 0x843008263131e) (w 0x1e4ac89cf0032 0x362df84f71d2d 0xb6c03484cf0c29 0x202c186872313e2)))) (q (q (q (w 0x198433684fd1026 0x1a5c544871d0ea6 0x8f41ef84171f3e 0x443c6ae401d87f6) (w 0x740a58a890cc6 0x180402483fb001a 0x1c200ec23d02e6 0x3c9c00e888d0146)) (q (w 0x1b9c4dc823d042e 0x275c4e780210fe6 0x644ac800702e6 0x131c2ca40238006) (w 0xce3308b650da2 0xa43ed866316c9 0xbfc3bd404987c2 0x1ebc40e84270c2a))) (q (q (w 0x1b44263885f10b2 0xf84024866116ca 0x3c9c00e899707f6 0x5cc300805d042e) (w 0x8c46982311e26 0x275c4e780210fe6 0x644ac80070342 0x326a00ec003092a)) (q (w 0x58a011c9b90006 0x267c0f184710bd6 0x8400e898f1562 0x644ac800702e6) (w 0x1e00189d71e26 0x1c46980170045 0x8400c801d131e 0x77460940078fe6))))) (q (q (q (q (w 0x103c0024019826a 0x1635082bb02f6 0x6635080c90031 0x1542048283071d) (w 0x6415b83970726 0xaec0bd80d303ca 0x53a00cc0050d42 0x26b200ec145036a)) (q (w 0x1c4eb82bb03e2 0x72445840238006 0xc00389d700ab 0x275c15d80cc80af) (w 0x1b3202fc003000e 0x16e400189d722c2 0x5ec52d816918aa 0x21741f081a1200e))) (q (q (w 0x744698c49156e 0x1402f80090512 0x275c00c899f0576 0x8c30e8607000e) (w 0x8bc005800300ae 0x1e4ff8024800b 0x275a002c3a90009 0x192c4eb40198006)) (q (w 0x267a00ec0031322 0x1c4c740238dc6 0x1ac37c4007935a 0xb4416a8d2b04ee) (w 0x24c41787630eda 0x1c2441b866f198a 0x3c9c1fd90051f3e 0xcd44e782a51866)))) (q (q (q (w 0x7ba012c003000a 0x55c0b4824301d2 0x9611f802480af 0x15c01280b31119) (w 0x418c898800f09ba 0x55c16c8a3d131e 0x1e0118021000e 0x263c012c6391395)) (q (w 0x5dc0174007800e 0x1e00388b080af 0x185c1048607004d 0x26b431c85130d3e) (w 0x740118a3d131e 0x61407740278016 0x2d202fce690ad2 0x18e00283fb053a))) (q (q (w 0x1adc032c9571511 0x203c33083d50d9a 0x1e9c3d690f31402 0x40141f08f79066a) (w 0x2232034c005046e 0x234c031806900be 0x5644e78a3d131e 0x8c4dc802105b2)) (q (w 0x22c40138539003a 0x25644dc801d000e 0x740e4801d0dc6 0x860478070800f) (w 0x7437180071161 0x22c2003c01d0dce 0x8c4d040278dc6 0x1400580008047)))))) (q (q (q (q (q (w 0x2234033807080bf 0x140b990990356 0xfc6ae806480cf 0x8f410b8f270cda) (w 0x204c39f87ad02e6 0x342402b403f8e82 0xfc44682451a3a 0x8f44e7815700ce)) (q (w 0x16a02bc0050dc6 0x214c3b6874113ee 0x12433086d110be 0x37cc03487730b7e) (w 0x234c03183e1200a 0xb7c793821700ae 0x273c3f981a1047a 0x17c0b986e31386))) (q (q (w 0x2c0028007003a 0x13b400e86e312b2 0x18045de4049803a 0xac14d89cb059e) (w 0x78454f863904ee 0x40dc5c8901102d2 0x78c4bc89c302f6 0x2954010888d00fa)) (q (w 0xae00580050dc6 0xba4135831d059d 0x35741e583d1028e 0x1da43d68e731862) (w 0xcd4015873d0e7e 0x2954010888d00fa 0x8f40bd837702ae 0x1b8c4e780070002)))) (q (q (q (w 0x2c0018005003a 0x17401987d28057 0x330c01283e10026 0x25e44e7816d00af) (w 0x8f437180011386 0x15a02dc00b000a 0x273c02d81a7023a 0x8f400089c312f2)) (q (w 0x15e00580050dc6 0x35142138ae91289 0x1ce439f8a010f5a 0x234c1f0900500ae) (w 0x1b8c4e789c30056 0x74003823d06ee 0x1240058003000a 0x263a003c01d09da))) (q (q (w 0x1e00e80070dc6 0x8c00386e70039 0x42d400240078006 0x3ad4107888e803b) (w 0x97402680370076 0x273413a82a504d2 0x275c31b828d0ae2 0x10424a88b304a6)) (q (w 0x14001895b1376 0x4464052402b8016 0x26ec24a802b0002 0x2c002800312b6) (w 0x32400a8fcc8057 0x6740db83cb0236 0x22cc041801b13ae 0xac002800304fe))))) (q (q (q (q (w 0x5600180070082 0x25404580e50269 0xbc4017402b8376 0x140dd80950116) (w 0x25cc02c868c806f 0x3f201dc00b01f6 0x4d428b853509ae 0x3f2020c159191a)) (q (w 0x2fbc007804109b2 0x14411140418d3a 0x177c6fe8597040e 0x102c0398465001e) (w 0x2c2b481590082 0xac01d40419ffe 0xae34e81590082 0x10e22e80bb0085))) (q (q (w 0x3c5f780b10815 0x25402180850d3a 0xea015c1590056 0x1a740ac8041006e) (w 0xd401c80fc806f 0x302015c02b006e 0x8fc1e581170816 0x2c0294035800a)) (q (w 0x3747f44037800a 0x16b42d28c1b113e 0x3a409a8035006e 0x90c0ab849511b6) (w 0x1411f833509fe 0xd446f82108073 0xdc22e80c5036a 0x55c24a85a5001e)))) (q (q (q (w 0xa6c0a0400f976a 0x20402686f31836 0x1a7411f833509fe 0xe400785e7000a) (w 0x256402780ff1396 0x1b8c729888d1372 0x9c00280b30486 0x2234124802a801f)) (q (w 0xf840238bf11396 0x26e44ac88d3009e 0x1424a86e31ca6 0x17940c5402b8006) (w 0xd400b804e806b 0x224445886371156 0x3c01588a9114e 0xb6400a8007092a))) (q (q (w 0x724013400f8016 0xba007c015001e 0x9e002800b0062 0x50c06f81fd0455) (w 0x179c2058b33045a 0xa7c0ae8139033e 0x55c83180270012 0x160c16f800b015a)) (q (w 0x745444009800a 0x1eb4409827117ba 0x1cf439f87410ed2 0x3c9c10b865f137a) (w 0x5cc15a8bfd0fc2 0x1411e80010106 0x27c484f40278016 0x1f4c6d38789104e))))))))) (q (q (q (q (q (q (w 0x53443b816d02e2 0x1804238858908da 0x9c4aa895112a6 0x8f429c80090c6e) (w 0x20c0d084950002 0x2c00180050fe6 0x1c00a800f09da 0xa43a0890c8013)) (q (w 0x18c10b846d17fa 0x2564469817300c2 0x1fcc04189cf1386 0xae00580050002) (w 0x254445e801712a5 0x40158637004e 0x5e002800b0fe6 0xd44d982b51345))) (q (q (w 0x5c4a789b90c6e 0x1c24a80090742 0x1400781a1002a 0x1e2414d802c8013) (w 0x369c3e98a9f157a 0x21dc0b4816d02e2 0x18042388589029a 0x25e44e7817b1396)) (q (w 0x1404189c308da 0xcaa00bc00b0006 0x7a429480df057a 0x3ec0ae85e717d6) (w 0x5ec6238157176a 0x365a013c00b0822 0x277c17a8cfd0d72 0x39342dc90831da2)))) (q (q (q (w 0x234c6c583e10d12 0x311c0138bef0192 0x273c2c18979002e 0x1a840bd81a1092a) (w 0x429c84110036 0x13b4371800b000a 0x54003800f0012 0x1c0018022800f)) (q (w 0x1c37489d6800f 0x1e00386e70006 0x14000803f2131 0x44dc40098016) (w 0x1a007c0050016 0x3de444640158a3e 0x234c3d2815503ea 0x11485b884d145e))) (q (q (w 0x272c2f2818913c6 0x1a7c4c789590c72 0x2a9400280191162 0x5e00789ad1162) (w 0x2a24662881b104d 0x1c10b800d0cde 0x1d2006c003000a 0x20f40068f590896)) (q (w 0x7401e89e10ee6 0x1411f8c31200a 0x284038400d800e 0x286c5c4813a803b) (w 0x27f452e89f11a56 0xf1c00687a50f4e 0x142838601054a 0x1364158400d800e))))) (q (q (q (q (w 0x34012402382a6 0x273c0f1801d111a 0x2c45889791386 0x1740198028801b) (w 0xf84009900500c6 0x234c0128005046e 0x270c4bc89cf001a 0x26e400b898f0016)) (q (w 0x2f02006c01912b2 0x7447a48e2d011e 0x388414a87ed0ff2 0x3c9c2dc811b111a) (w 0x3b745f680090afe 0x68411e8173003e 0x5c29c8507001a 0x270c4bc89cf131e))) (q (q (w 0x1c00c89591372 0x260058015000a 0x3600280811cad 0x32009c27b00e1) (w 0x764009888d047e 0x6445889c30886 0x182a006c00b000e 0x5f43ba86b70a12)) (q (w 0x1e9c3e2880b2162 0x8dc1f086670fca 0x25e44e7800d11a6 0x1c4e1844312b2) (w 0x3c4d6800b000a 0x6d2006c0091372 0x227c05f802319c2 0x4e12480130542)))) (q (q (q (w 0x4c458823d1c41 0x3514446870311a6 0x202c42e8eed190a 0x297455b87af0f92) (w 0x347a487ed0fd2 0x273c4ac80090886 0x644dc89c312f2 0x260058007000a)) (q (w 0x64004800f00a9 0xc746768b5c801b 0x30c473983d105d2 0x14802807d066a) (w 0x644110400f8006 0x914008804b03a2 0x1420886a10042 0x351431a82d48023))) (q (q (w 0x28045988a1b1b76 0x3c3d387a914ba 0x44446807d066a 0xddc4bc89cf1396) (w 0x6c0e488b1200a 0x2c00380051386 0x724458801f0c72 0x344c780091386)) (q (w 0x2c00a80191372 0x12c418288b0801f 0x3e542f885bb0392 0x1d043e4880b1dda) (w 0x199c3f687e914ba 0x25e44e7800d1e92 0x110c24a80090036 0x644dc800f1386)))))) (q (q (q (w 0x1b9c0058005000e 0x1a548af40098032 0x1c29c82a516b2 0x152a006c0050006) (w 0x256c0c781b904f2 0xf8406585b9001a 0x223c06c88d5046e 0x202c4138c850556)) (q (w 0x60c14787930f8a 0x1594325899109a6 0x14e400088b3051a 0x27344be89d30d32) (w 0x1400189c50c6e 0xc61b800b000e 0x1b8c00440018012 0xb2c07340018002))) (q (w 0x18dc4e289cd135e 0x1400380090002 0x24371800b0006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h32 h44 h46 h58 h59 h62 h64 h79 h116 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u116 Z2890 116) 120) 128)
  have u118 := (R u128 (R u120 (R u116 Z2896 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2902 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2903 116) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3752,(R u1 Z3 1),(R u1 Z3 1)⟩,Z713,Z1566,(R u57 Z2490 57)⟩,⟨⟨Z160,Z3907,Z160,Z160⟩,Z908,Z1799,(R u121 Z2936 121)⟩,⟨⟨(R u1 Z408 1),Z4006,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),(R Z2034 u56 56),Z3331⟩,⟨⟨Z541,Z4103,Z541,Z541⟩,(R (R Z1363 u28 28) u59 59),Z2273,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u79 Z771 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2607⟩,⟨⟨Z185,Z3928,Z185,Z185⟩,Z943,(R (R Z1842 u44 44) u52 52),(R u121 Z3038 121)⟩,⟨⟨Z463,Z4027,Z463,Z463⟩,(R u21 Z1143 21),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3395⟩,⟨⟨Z565,Z4123,Z565,Z565⟩,Z1424,Z2356,Z3610⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z799 u15 15),Z1725,(R u120 (R u116 Z2684 116) 120)⟩,⟨⟨Z289,Z3948,Z289,Z289⟩,Z984,(R u101 Z1901 101),(R u121 Z3143 121)⟩,⟨⟨Z484,(R Z4047 u60 60),Z484,Z484⟩,(R u57 Z1248 57),(R (R Z2193 u44 44) u59 59),Z3439⟩,⟨⟨Z614,Z4143,Z614,Z614⟩,(R u85 Z1481 85),Z2388,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R u1 Z849 1) 21),Z1758,(R u62 Z2770 62)⟩,⟨⟨(R Z349 u69 69),Z3986,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1044 21),(R u37 Z1960 37),(R Z3263 u119 119)⟩,⟨⟨Z505,Z4081,Z505,Z505⟩,(R Z1313 u58 58),Z2257,Z3506⟩,⟨(R Z669 u69 69),(R u62 (R u32 Z1516 32) 62),Z2425,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,Z720,Z1592,Z2541⟩,⟨⟨Z165,Z3912,Z165,Z165⟩,Z923,Z1811,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z421 1),(R Z4012 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1085 21),(R u57 Z2070 57),Z3338⟩,⟨⟨(R u79 Z545 79),Z4107,(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1367 u59 59),(R u37 Z2287 37),Z3566⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u79 Z775 79),Z1659,(R Z2617 u52 52)⟩,⟨⟨Z191,Z3932,Z191,Z191⟩,Z954,(R Z1866 u104 104),(R u128 (R u116 Z3083 116) 128)⟩,⟨⟨Z471,Z4033,Z471,Z471⟩,(R u85 Z1169 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3417⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4127,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1434,Z2368,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3841,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u79 Z808 79),Z1729,(R u116 Z2688 116)⟩,⟨⟨Z293,Z3952,Z293,Z293⟩,Z990,(R u37 Z1908 37),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z491,Z4053,Z491,Z491⟩,(R u121 Z1268 121),Z2217,Z3452⟩,⟨⟨Z618,Z4149,Z618,Z618⟩,Z1496,(R Z2404 u15 15),Z3656⟩⟩,⟨⟨⟨Z146,Z3884,Z146,Z146⟩,(R u85 (R u65 Z875 65) 85),Z1763,Z2823⟩,⟨⟨Z372,Z3993,Z372,Z372⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z512,Z4085,Z512,Z512⟩,Z1328,Z2261,Z3512⟩,⟨Z692,Z1532,Z2429,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u79 Z757 79),(R u79 Z1598 79),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z175,Z3918,Z175,Z175⟩,Z928,Z1815,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z441 65),Z4018,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1110 85),(R u57 Z2083 57),Z3351⟩,⟨⟨(R u79 Z550 79),Z4113,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1388,(R u101 Z2304 101),Z3572⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3810,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z789 32),(R u37 (R u1 Z1678 1) 37),(R Z2646 u119 119)⟩,⟨⟨Z262,(R Z3937 u60 60),Z262,Z262⟩,Z962,(R u37 (R Z1888 u5 5) 37),(R u116 Z3098 116)⟩,⟨⟨Z475,Z4038,Z475,Z475⟩,(R u32 Z1193 32),(R Z2166 u122 122),Z3427⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R Z1442 u96 96),(R Z2378 u126 126),Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,Z816,Z1737,(R u116 Z2693 116)⟩,⟨⟨(R u79 Z331 79),Z3956,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1915 37),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,(R u121 Z1280 121),Z2221,Z3471⟩,⟨⟨(R u79 Z645 79),(R Z4157 u60 60),(R u79 Z645 79),(R u79 Z645 79)⟩,(R u62 (R u32 Z1504 32) 62),Z2413,Z3663⟩⟩,⟨⟨⟨Z151,Z3896,Z151,Z151⟩,Z896,Z1773,(R u57 Z2923 57)⟩,⟨⟨Z379,Z3997,Z379,Z379⟩,(R u85 Z1064 85),(R u101 Z1999 101),Z3319⟩,⟨⟨Z521,Z4089,Z521,Z521⟩,(R Z1338 u122 122),Z2265,Z3519⟩,⟨Z698,(R (R Z1550 u96 96) u126 126),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3775,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u79 Z764 79),(R u32 Z1609 32),(R u116 Z2583 116)⟩,⟨⟨Z180,Z3923,Z180,Z180⟩,Z933,Z1822,(R u121 Z3028 121)⟩,⟨⟨Z455,Z4023,Z455,Z455⟩,(R u21 Z1131 21),(R u121 Z2102 121),Z3380⟩,⟨⟨(R u79 Z556 79),Z4117,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1392,(R u101 Z2316 101),Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z794 32),(R u101 (R u65 Z1704 65) 101),(R u120 (R u116 Z2679 116) 120)⟩,⟨⟨Z285,Z3943,Z285,Z285⟩,Z971,(R u101 Z1894 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z479,Z4042,Z479,Z479⟩,Z1235,Z2170,Z3433⟩,⟨⟨Z610,(R Z4138 u60 60),Z610,Z610⟩,(R u21 Z1458 21),Z2382,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,Z830,Z1753,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z336,Z3982,Z336,Z336⟩,(R u116 Z1019 116),(R u101 Z1940 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z501,(R Z4062 u60 60),Z501,Z501⟩,Z1305,Z2252,Z3496⟩,⟨Z651,(R u32 Z1512 32),(R u79 Z2418 79),Z3672⟩⟩,⟨⟨⟨Z156,Z3902,Z156,Z156⟩,Z901,Z1785,(R u57 Z2927 57)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4001,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,(R u85 Z1073 85),Z2022,Z3325⟩,⟨⟨(R Z533 u15 15),(R Z4097 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1352,Z2269,Z3525⟩,⟨Z705,(R u32 Z1557 32),(R u128 Z2473 128),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3755,(R u1 Z5 1),(R u1 Z5 1)⟩,Z717,Z1571,Z2511⟩,⟨⟨Z161,Z3908,Z161,Z161⟩,Z920,Z1800,(R u121 Z2937 121)⟩,⟨⟨(R u1 Z411 1),Z4007,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1079 21),(R Z2035 u56 56),Z3333⟩,⟨⟨Z542,Z4104,Z542,Z542⟩,(R (R Z1364 u28 28) u59 59),Z2274,Z3557⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u79 Z772 79),(R (R u32 Z1630 32) u64 64),Z2613⟩,⟨⟨Z186,Z3929,Z186,Z186⟩,Z944,(R (R Z1843 u44 44) u52 52),(R u121 Z3039 121)⟩,⟨⟨Z465,Z4028,Z465,Z465⟩,(R u21 Z1144 21),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3399⟩,⟨⟨Z566,Z4124,Z566,Z566⟩,Z1428,Z2359,Z3613⟩⟩,⟨⟨⟨Z87,Z3835,Z87,Z87⟩,(R u79 Z804 79),Z1726,(R u120 (R u116 Z2685 116) 120)⟩,⟨⟨Z290,Z3949,Z290,Z290⟩,Z985,(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121)⟩,⟨⟨Z486,Z4049,Z486,Z486⟩,(R u57 Z1251 57),(R (R Z2194 u44 44) u59 59),Z3443⟩,⟨⟨Z615,(R Z4145 u60 60),Z615,Z615⟩,(R u85 Z1482 85),Z2390,Z3652⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R u65 Z862 65) 85),Z1760,(R u62 Z2771 62)⟩,⟨⟨Z365,Z3990,Z365,Z365⟩,(R u21 Z1046 21),(R u37 Z1961 37),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z506,Z4082,Z506,Z506⟩,(R (R Z1314 u28 28) u58 58),Z2258,Z3508⟩,⟨Z671,Z1517,(R u79 Z2426 79),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,Z721,(R u79 Z1595 79),Z2551⟩,⟨⟨Z172,Z3913,Z172,Z172⟩,Z924,Z1812,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z434 65),Z4015,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1086 21),(R u57 Z2074 57),Z3339⟩,⟨⟨Z546,Z4108,Z546,Z546⟩,Z1375,(R u37 Z2290 37),Z3568⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u79 Z776 79),(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z192,Z3933,Z192,Z192⟩,Z956,(R u37 Z1873 37),(R u128 (R u116 Z3095 116) 128)⟩,⟨⟨Z472,Z4034,Z472,Z472⟩,(R (R Z1180 u88 88) u119 119),Z2147,Z3418⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4128,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1435,Z2370,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u79 Z810 79),Z1732,(R u120 (R u116 Z2690 116) 120)⟩,⟨⟨(R Z298 u69 69),Z3953,(R Z298 u69 69),(R Z298 u69 69)⟩,Z992,(R u37 Z1909 37),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨⟨Z492,Z4054,Z492,Z492⟩,(R u121 Z1271 121),Z2218,Z3454⟩,⟨⟨(R (R Z639 u5 5) u15 15),(R Z4151 u60 60),(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,Z1500,(R Z2408 u15 15),Z3658⟩⟩,⟨⟨⟨Z147,Z3885,Z147,Z147⟩,Z883,Z1765,Z2824⟩,⟨⟨Z374,Z3994,Z374,Z374⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u128 (R (R Z3313 u96 96) u126 126) 128)⟩,⟨⟨Z515,Z4086,Z515,Z515⟩,Z1331,Z2262,Z3514⟩,⟨(R Z694 u46 46),Z1543,Z2435,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u79 Z760 79),(R u79 Z1599 79),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z176,Z3920,Z176,Z176⟩,Z929,Z1817,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1128 u88 88) u118 118),(R u121 Z2093 121),Z3352⟩,⟨⟨(R u79 Z551 79),Z4114,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1389,(R u101 Z2307 101),Z3574⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3816,(R u65 Z63 65),(R u65 Z63 65)⟩,Z790,(R u101 (R u65 Z1692 65) 101),(R u120 (R u116 Z2674 116) 120)⟩,⟨⟨(R Z270 u5 5),Z3939,(R Z270 u5 5),(R Z270 u5 5)⟩,Z967,(R u101 Z1889 101),Z3105⟩,⟨⟨Z476,Z4039,Z476,Z476⟩,(R u32 Z1196 32),(R Z2167 u122 122),Z3428⟩,⟨⟨Z600,Z4134,Z600,Z600⟩,(R Z1445 u96 96),(R Z2379 u126 126),Z3632⟩⟩,⟨⟨⟨Z113,Z3873,Z113,Z113⟩,Z818,Z1749,(R u116 Z2697 116)⟩,⟨⟨Z332,(R Z3958 u60 60),Z332,Z332⟩,(R (R Z1013 u28 28) u52 52),(R Z1931 u46 46),Z3211⟩,⟨⟨Z498,Z4058,Z498,Z498⟩,Z1288,Z2222,Z3488⟩,⟨⟨(R u79 Z647 79),Z4160,(R u79 Z647 79),(R u79 Z647 79)⟩,(R u62 Z1507 62),Z2414,Z3665⟩⟩,⟨⟨⟨Z152,Z3899,Z152,Z152⟩,Z897,Z1774,(R u57 Z2924 57)⟩,⟨⟨(R Z400 u88 88),Z3998,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u85 Z1066 85),(R (R Z2009 u104 104) u119 119),Z3321⟩,⟨⟨Z522,Z4090,Z522,Z522⟩,(R Z1339 u122 122),Z2266,Z3521⟩,⟨Z700,(R (R Z1552 u96 96) u126 126),(R (R Z2459 u46 46) u64 64),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u79 Z765 79),(R u32 Z1614 32),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z181,Z3924,Z181,Z181⟩,Z936,Z1825,(R u121 Z3029 121)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R u21 Z1133 21),(R u121 Z2106 121),Z3384⟩,⟨⟨(R u79 Z557 79),Z4118,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1393,(R u101 Z2317 101),Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,Z795,Z1712,(R u120 (R u116 Z2680 116) 120)⟩,⟨⟨Z286,Z3944,Z286,Z286⟩,Z979,(R u101 Z1895 101),(R u57 Z3117 57)⟩,⟨⟨Z480,Z4043,Z480,Z480⟩,(R u57 Z1239 57),Z2183,Z3434⟩,⟨⟨Z611,Z4140,Z611,Z611⟩,(R u21 Z1461 21),Z2383,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R u1 Z836 1) 21),Z1755,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z343 79),Z3983,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u116 Z1025 116),(R (R Z1957 u104 104) u118 118),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z502,Z4064,Z502,Z502⟩,(R (R Z1310 u28 28) u58 58),Z2253,Z3500⟩,⟨(R u79 Z656 79),(R u62 (R u32 Z1513 32) 62),Z2420,Z3689⟩⟩,⟨⟨⟨Z157,Z3904,Z157,Z157⟩,Z903,Z1788,(R u57 Z2928 57)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4002,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R u85 (R Z1075 u69 69) 85),Z2024,Z3326⟩,⟨⟨(R Z534 u15 15),(R Z4098 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,Z1353,Z2270,Z3545⟩,⟨Z706,(R u32 Z1558 32),(R u128 Z2480 128),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,Z718,(R Z1579 u15 15),(R u121 Z2516 121)⟩,⟨⟨Z163,Z3909,Z163,Z163⟩,Z921,Z1808,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z415 1),Z4008,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1080 21),Z2064,Z3334⟩,⟨⟨(R u79 Z543 79),Z4105,(R u79 Z543 79),(R u79 Z543 79)⟩,(R (R Z1365 u28 28) u59 59),Z2275,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u79 Z773 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z187,Z3930,Z187,Z187⟩,Z945,(R (R Z1844 u44 44) u52 52),(R u121 Z3040 121)⟩,⟨⟨Z469,Z4029,Z469,Z469⟩,(R u85 Z1166 85),(R (R Z2141 u44 44) u58 58),Z3412⟩,⟨⟨Z567,Z4125,Z567,Z567⟩,Z1429,Z2362,Z3614⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,(R u79 Z805 79),Z1727,(R u120 (R u116 Z2686 116) 120)⟩,⟨⟨Z291,Z3950,Z291,Z291⟩,Z986,Z1905,(R u121 Z3150 121)⟩,⟨⟨Z488,Z4051,Z488,Z488⟩,Z1256,(R (R Z2195 u44 44) u59 59),Z3447⟩,⟨⟨Z616,Z4147,Z616,Z616⟩,(R u85 Z1487 85),Z2394,Z3653⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,(R u85 (R u65 Z868 65) 85),Z1761,(R u62 Z2773 62)⟩,⟨⟨Z370,Z3991,Z370,Z370⟩,(R u21 Z1052 21),(R u37 Z1962 37),(R u128 Z3296 128)⟩,⟨⟨Z507,Z4083,Z507,Z507⟩,Z1319,Z2259,Z3509⟩,⟨Z677,(R u62 Z1518 62),(R u79 Z2427 79),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,Z723,(R u79 Z1596 79),Z2560⟩,⟨⟨Z173,(R Z3915 u60 60),Z173,Z173⟩,Z926,Z1813,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z437 65),Z4016,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),Z3340⟩,⟨⟨Z547,Z4109,Z547,Z547⟩,Z1378,(R u37 Z2291 37),Z3569⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,(R u1 Z45 1),(R u1 Z45 1)⟩,Z777,(R u37 (R u1 Z1672 1) 37),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z193,Z3934,Z193,Z193⟩,Z957,(R u37 Z1875 37),(R u128 (R u116 Z3096 116) 128)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,(R u32 Z1187 32),Z2161,Z3424⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4130 u60 60),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1436,Z2373,Z3618⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u79 Z812 79),Z1734,(R u120 (R u116 Z2691 116) 120)⟩,⟨⟨Z300,Z3954,Z300,Z300⟩,Z1001,(R u37 Z1911 37),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z495,Z4055,Z495,Z495⟩,(R u121 Z1274 121),Z2219,Z3456⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4153,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R u32 Z1501 32),Z2409,Z3660⟩⟩,⟨⟨⟨Z149,Z3886,Z149,Z149⟩,Z894,Z1770,(R Z2829 u56 56)⟩,⟨⟨Z377,Z3995,Z377,Z377⟩,(R u85 Z1061 85),(R u101 Z1995 101),Z3317⟩,⟨⟨Z516,Z4087,Z516,Z516⟩,(R Z1336 u122 122),Z2263,Z3515⟩,⟨(R Z695 u46 46),(R (R Z1548 u96 96) u126 126),Z2444,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3769,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u79 Z761 79),(R Z1601 u96 96),(R Z2566 u58 58)⟩,⟨⟨Z178,Z3921,Z178,Z178⟩,Z930,Z1818,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z447 65),Z4021,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1129,(R u121 Z2096 121),Z3359⟩,⟨⟨Z554,Z4115,Z554,Z554⟩,Z1390,(R u101 Z2310 101),Z3575⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3817,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z791 32),(R u101 (R u65 Z1698 65) 101),(R u116 Z2675 116)⟩,⟨⟨(R Z271 u5 5),Z3941,(R Z271 u5 5),(R Z271 u5 5)⟩,Z969,(R u101 Z1890 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z477,Z4040,Z477,Z477⟩,(R u32 Z1199 32),(R Z2168 u122 122),Z3430⟩,⟨⟨Z605,Z4135,Z605,Z605⟩,(R Z1446 u96 96),(R Z2380 u126 126),Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,Z821,Z1751,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z334 79),Z3960,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1936 101),Z3231⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,Z1294,Z2250,Z3491⟩,⟨⟨(R u79 Z648 79),Z4161,(R u79 Z648 79),(R u79 Z648 79)⟩,(R u62 Z1510 62),(R u79 Z2415 79),Z3668⟩⟩,⟨⟨⟨Z153,Z3900,Z153,Z153⟩,Z898,Z1775,(R u57 Z2925 57)⟩,⟨⟨(R Z401 u104 104),Z3999,(R Z401 u104 104),(R Z401 u104 104)⟩,(R u85 Z1068 85),Z2016,Z3322⟩,⟨⟨Z528,Z4093,Z528,Z528⟩,(R Z1340 u122 122),Z2267,Z3522⟩,⟨Z702,Z1553,(R (R Z2460 u44 44) u64 64),Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,(R u79 Z766 79),(R u32 Z1620 32),Z2594⟩,⟨⟨Z182,Z3926,Z182,Z182⟩,Z941,(R (R Z1839 u44 44) u52 52),(R u121 Z3036 121)⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,(R u21 Z1140 21),(R u121 Z2109 121),Z3388⟩,⟨⟨Z558,Z4119,Z558,Z558⟩,Z1422,(R u101 Z2320 101),Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z796 32),Z1723,(R u116 Z2681 116)⟩,⟨⟨Z287,Z3945,Z287,Z287⟩,Z980,(R u101 Z1896 101),(R u57 Z3118 57)⟩,⟨⟨Z481,Z4044,Z481,Z481⟩,(R u57 Z1242 57),Z2188,Z3436⟩,⟨⟨Z612,Z4141,Z612,Z612⟩,Z1470,Z2385,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R u1 Z842 1) 21),Z1756,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u79 Z344 79),Z3984,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u116 Z1031 116),Z1958,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z503,Z4079,Z503,Z503⟩,(R (R Z1311 u28 28) u58 58),Z2254,Z3501⟩,⟨(R u79 Z657 79),(R u32 Z1514 32),(R u79 Z2421 79),Z3690⟩⟩,⟨⟨⟨Z158,Z3905,Z158,Z158⟩,Z904,Z1791,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4003,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,Z1076,Z2026,Z3327⟩,⟨⟨(R Z538 u15 15),Z4101,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1355,Z2271,Z3546⟩,⟨Z707,(R u32 Z1560 32),(R Z2483 u104 104),Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z719,(R u79 Z1591 79),Z2537⟩,⟨⟨Z164,Z3911,Z164,Z164⟩,Z922,Z1809,(R u121 Z2939 121)⟩,⟨⟨(R u1 Z417 1),(R Z4011 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1083 21),(R u57 Z2067 57),Z3337⟩,⟨⟨(R u79 Z544 79),Z4106,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1366 u28 28) u59 59),Z2276,Z3564⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u79 Z774 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z190,Z3931,Z190,Z190⟩,Z946,Z1848,(R u121 Z3041 121)⟩,⟨⟨Z470,(R Z4031 u60 60),Z470,Z470⟩,(R u85 Z1167 85),(R (R Z2142 u46 46) u58 58),Z3415⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4126,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1430,Z2366,Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3840,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u79 Z807 79),Z1728,(R u116 Z2687 116)⟩,⟨⟨Z292,Z3951,Z292,Z292⟩,Z989,(R u37 Z1906 37),(R Z3155 u126 126)⟩,⟨⟨Z489,Z4052,Z489,Z489⟩,(R u121 Z1265 121),Z2214,Z3449⟩,⟨⟨Z617,Z4148,Z617,Z617⟩,(R u85 Z1488 85),Z2399,Z3654⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,(R u85 (R u65 Z873 65) 85),Z1762,(R Z2776 u56 56)⟩,⟨⟨Z371,Z3992,Z371,Z371⟩,(R u21 Z1057 21),(R u37 Z1969 37),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z510,Z4084,Z510,Z510⟩,Z1325,Z2260,Z3510⟩,⟨Z683,(R u62 Z1519 62),(R u79 Z2428 79),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u79 Z755 79),Z1597,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z174,Z3917,Z174,Z174⟩,Z927,Z1814,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z440 65),Z4017,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),Z3341⟩,⟨⟨Z548,(R Z4111 u60 60),Z548,Z548⟩,Z1384,(R Z2299 u46 46),Z3570⟩⟩,⟨⟨⟨Z61,Z3792,Z61,Z61⟩,Z788,(R u37 (R u1 Z1677 1) 37),(R u116 Z2630 116)⟩,⟨⟨Z247,Z3935,Z247,Z247⟩,Z959,(R u37 Z1880 37),(R u128 Z3097 128)⟩,⟨⟨Z474,Z4037,Z474,Z474⟩,(R u32 Z1190 32),(R Z2164 u122 122),Z3425⟩,⟨⟨Z596,Z4132,Z596,Z596⟩,Z1440,(R Z2376 u126 126),Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,Z814,Z1735,(R u120 (R u116 Z2692 116) 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3955,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R Z1010 u28 28),(R u37 Z1912 37),(R u62 (R (R Z3183 u46 46) u58 58) 62)⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,(R u121 Z1277 121),Z2220,Z3458⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4156 u60 60),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u32 Z1503 32),(R u79 Z2412 79),Z3661⟩⟩,⟨⟨⟨Z150,Z3895,Z150,Z150⟩,Z895,Z1771,(R Z2830 u56 56)⟩,⟨⟨Z378,Z3996,Z378,Z378⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z3318⟩,⟨⟨Z520,Z4088,Z520,Z520⟩,(R Z1337 u122 122),Z2264,Z3517⟩,⟨(R Z697 u46 46),(R (R Z1549 u96 96) u126 126),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u79 Z763 79),(R u32 Z1608 32),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z179,Z3922,Z179,Z179⟩,Z932,Z1819,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z450 65),Z4022,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1130 21),(R u121 Z2100 121),Z3378⟩,⟨⟨(R u79 Z555 79),Z4116,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1391,(R u101 Z2311 101),Z3577⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3820,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z793 32),(R u101 (R u65 Z1703 65) 101),(R u120 (R u116 Z2678 116) 120)⟩,⟨⟨Z284,Z3942,Z284,Z284⟩,Z970,(R u101 Z1891 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z478,Z4041,Z478,Z478⟩,(R Z1205 u56 56),(R Z2169 u122 122),Z3432⟩,⟨⟨Z607,Z4136,Z607,Z607⟩,(R u21 Z1449 21),(R Z2381 u126 126),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z829 u96 96),Z1752,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z335 79),Z3981,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1938 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z500,Z4060,Z500,Z500⟩,Z1296,Z2251,Z3495⟩,⟨⟨Z650,(R Z4166 u60 60),Z650,Z650⟩,(R u32 Z1511 32),(R u79 Z2417 79),Z3670⟩⟩,⟨⟨⟨Z155,Z3901,Z155,Z155⟩,Z899,Z1782,(R u57 Z2926 57)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4000,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u85 Z1069 85),Z2020,Z3323⟩,⟨⟨Z532,Z4094,Z532,Z532⟩,Z1341,Z2268,Z3524⟩,⟨Z704,(R u32 Z1554 32),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u79 Z768 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2606⟩,⟨⟨Z184,Z3927,Z184,Z184⟩,Z942,(R Z1840 u44 44),(R u121 Z3037 121)⟩,⟨⟨Z462,Z4026,Z462,Z462⟩,(R u21 Z1142 21),Z2117,Z3394⟩,⟨⟨Z562,(R Z4121 u60 60),Z562,Z562⟩,Z1423,Z2325,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z797 32),Z1724,(R u116 Z2682 116)⟩,⟨⟨Z288,Z3947,Z288,Z288⟩,Z982,(R u101 Z1898 101),(R u57 Z3124 57)⟩,⟨⟨Z482,Z4045,Z482,Z482⟩,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),Z3437⟩,⟨⟨Z613,Z4142,Z613,Z613⟩,(R u85 Z1475 85),Z2387,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R u1 Z847 1) 21),Z1757,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z346 79),Z3985,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1036 u88 88),(R u37 Z1959 37),(R u128 Z3241 128)⟩,⟨⟨Z504,Z4080,Z504,Z504⟩,(R (R Z1312 u28 28) u58 58),Z2256,Z3505⟩,⟨(R u79 Z660 79),(R u62 (R u32 Z1515 32) 62),(R u79 Z2424 79),Z3691⟩⟩,⟨⟨⟨Z159,Z3906,Z159,Z159⟩,Z906,Z1796,(R u121 Z2935 121)⟩,⟨⟨Z406,Z4004,Z406,Z406⟩,(R u21 Z1077 21),Z2029,Z3328⟩,⟨⟨(R u79 Z539 79),Z4102,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1358,Z2272,Z3547⟩,⟨Z708,(R u32 Z1562 32),Z2488,Z3739⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
