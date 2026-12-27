import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550545711156) (lf 57349) (lf 57349)) (lf 11745419407) (lf 14698569875) (lf 16577781975)) (node (lf 2951695242168969052172) (lf 1107986125593821334) (lf 53332690034775) (lf 17249050873)) (node (lf 14698373275) (lf 17114325175) (lf 61029942616135) (lf 3309863)) (node (lf 1035923583082487942) (lf 5436448837) (lf 1648386740299874350) (lf 3228003))) (node (node (node (lf 10000343173) (lf 136352327729216) (lf 10000343173) (lf 10000343173)) (lf 11879702673) (lf 1098999269653250196) (lf 13946306041455445753914)) (node (lf 14161191059) (lf 35738222026805) (lf 15101321423) (lf 3318163)) (node (lf 1843361) (lf 1153027620231151776) (lf 9076870068535266164902) (lf 3195197)) (node (lf 97318121808009) (lf 5436465223) (lf 17248886961) (lf 3309935))) (node (node (node (lf 13355786375) (lf 125359358771296) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 8255152219) (lf 68726725247036)) (node (lf 954862087049461892) (lf 139101174472877) (lf 53332488618016) (lf 3178773)) (node (lf 95119098552453) (lf 125908377182341) (lf 16712016103) (lf 3293509)) (node (lf 3288703013) (lf 16040714383) (lf 2056437) (lf 136349106503696))) (node (node (lf 9731907717) (lf 1098981675319574676) (lf 12839366271999406669900) (lf 69826371108926)) (node (lf 118209782145171) (lf 11732696719620923899950) (lf 55531981545509) (lf 3178785)) (node (lf 56628540153895) (lf 14027382921) (lf 1639370194458083372) (lf 3260753)) (node (lf 12684992653) (lf 15101206733) (lf 16712114405) (lf 100066832859176)))) (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 51132995510293) (lf 1153058410315284712)) (node (lf 7674638256168252850312) (lf 4094124083) (lf 69825498701903) (lf 17249018081)) (node (lf 855771900466610318) (lf 35738356260897) (lf 56631493189671) (lf 3244331)) (node (lf 22542605918217) (lf 7315497029) (lf 17114718415) (lf 3211625))) (node (node (node (lf 11074183301) (lf 123159530176596) (lf 11074183301) (lf 11074183301)) (lf 11879686289) (lf 51682885648406) (lf 17114816731)) (node (lf 1220629) (lf 68723839311925) (lf 17114587355) (lf 3211529)) (node (lf 15101075617) (lf 1613893) (lf 57731273498665) (lf 3326269)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 1071986469257216176) (lf 3195259))) (node (node (node (lf 13355901063) (lf 139653010145376) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 14967087323) (lf 9445872513899808129212)) (node (lf 1252030384766599174) (lf 1564735) (lf 9445746397716005126304) (lf 3326229)) (node (lf 125905424130181) (lf 56630687883271) (lf 1908965) (lf 3227975)) (node (lf 3020201997) (lf 53331750395921) (lf 2056439) (lf 1474612))) (node (node (lf 1187977) (lf 1499191) (lf 139103322218715) (lf 9445881521099733975230)) (node (lf 10805764245) (lf 140200686117051) (lf 486445941139456068) (lf 3293473)) (node (lf 10846928735012546469894) (lf 127556637982856) (lf 15906676909) (lf 3244381)) (node (lf 4228259887) (lf 15101206673) (lf 16980549845) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 136351656640566) (lf 1409359877) (lf 1409359877)) (lf 35737416605737) (lf 414377900465750036) (lf 140754200477928)) (node (lf 3422724115) (lf 8254906427) (lf 12913288357382577635406) (lf 3162371)) (node (lf 999903581619536014) (lf 35738289143840) (lf 468430992672604198) (lf 3178801)) (node (lf 26940786647049) (lf 14027432133) (lf 1144045712428351662) (lf 3244397))) (node (node (node (lf 1543577607) (lf 138552693194836) (lf 1543577607) (lf 1543577607)) (lf 3691421747) (lf 999917328870719638) (lf 68727732019293)) (node (lf 1243039678052057092) (lf 11658900736126696767532) (lf 17114587343) (lf 3178765)) (node (lf 29139809902597) (lf 1459221259950268420) (lf 1621353597059760168) (lf 3277119)) (node (lf 385069) (lf 7449731087) (lf 1007715) (lf 3342715))) (node (node (node (lf 22541129293831) (lf 139653278580836) (lf 22541129293831) (lf 22541129293831)) (lf 33538661720085) (lf 1810525) (lf 69827243663455)) (node (lf 14429642899) (lf 69823350956087) (lf 6913040483) (lf 3293463)) (node (lf 810742502202318980) (lf 15503843527) (lf 15638241449) (lf 3162443)) (node (lf 7315234829) (lf 1712335) (lf 2056419) (lf 1753174))) (node (node (lf 112161729912964) (lf 34638307581975) (lf 139103322218701) (lf 141304359002361)) (node (lf 10738647188) (lf 12953575599) (lf 486445941139210276) (lf 3227941)) (node (lf 96218610196615) (lf 745549) (lf 139104127590605) (lf 3211615)) (node (lf 7449468967) (lf 5704933395) (lf 16443416757) (lf 100067638165556)))) (node (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (lf 11215908654132681342992) (lf 990909030104334484) (lf 8389615707)) (node (lf 5570224147) (lf 16845873339) (lf 123710025162959) (lf 3227907)) (node (lf 158336117121040) (lf 106115557105825) (lf 9076870068535266394310) (lf 3227955)) (node (lf 468396903785332744) (lf 15906480325) (lf 17248936113) (lf 3211631))) (node (node (node (lf 4764917767) (lf 126458199326806) (lf 4764917767) (lf 4764917767)) (lf 3691405331) (lf 9076798001593970114710) (lf 68727664902236)) (node (lf 12147925125) (lf 139101174472891) (lf 53332622934096) (lf 3162383)) (node (lf 55528894275589) (lf 15369674949) (lf 128108608659625) (lf 3178821)) (node (lf 1433773) (lf 14966972615) (lf 811059) (lf 116557896908816))) (node (node (node (lf 11342520455) (lf 138555109113976) (lf 11342520455) (lf 11342520455)) (lf 32988905898004) (lf 53332555767885) (lf 69827176546398)) (node (lf 12282159239) (lf 11732417495893935570990) (lf 1876069) (lf 3244315)) (node (lf 30239724216359) (lf 127008023109831) (lf 16712016041) (lf 3293515)) (node (lf 15906250925) (lf 14027448465) (lf 1859763) (lf 2031736))) (node (node (lf 927837190414786694) (lf 34088551759894) (lf 1135030266232520908) (lf 17249067257)) (node (lf 155035032051730) (lf 140200551866551) (lf 9003056068993060733092) (lf 3162407)) (node (lf 127004935774343) (lf 1794253) (lf 69826438291535) (lf 3318163)) (node (lf 11879702695) (lf 14698586323) (lf 16712130743) (lf 123157382692916))))) (node (node (node (node (node (lf 155653) (lf 139650057355316) (lf 155653) (lf 155653)) (lf 16040452263) (lf 1744981) (lf 16577781943)) (node (lf 7674566190327676371080) (lf 1107989974220062870) (lf 69825498701915) (lf 17249050849)) (node (lf 119859250946194) (lf 17114325167) (lf 57731273252903) (lf 3326247)) (node (lf 1035927981531652230) (lf 6241787981) (lf 17114718439) (lf 3309923))) (node (node (node (lf 11074084997) (lf 138551351017536) (lf 11074084997) (lf 11074084997)) (lf 106114751766697) (lf 1761367) (lf 17114833147)) (node (lf 10403111059) (lf 68723839311931) (lf 17114603743) (lf 3326211)) (node (lf 15101075617) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 3244349)) (node (lf 128104447385737) (lf 6376005711) (lf 17248690353) (lf 3342703))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 12148170899) (lf 6376087635) (lf 9445872513900345131228)) (node (lf 1237015) (lf 139100905971885) (lf 1153045214564942032) (lf 3227925)) (node (lf 125905692598437) (lf 1026937276964839556) (lf 136904835915945) (lf 3342661)) (node (lf 4094042157) (lf 8781650092566125265038) (lf 2007267) (lf 138548129792016))) (node (node (lf 11342520453) (lf 1098977826827436180) (lf 12839492374438441861196) (lf 572024230268092478)) (node (lf 14429642887) (lf 11732696719070832541742) (lf 59930430971973) (lf 3211553)) (node (lf 56627600613383) (lf 127557309087940) (lf 1639378441399271468) (lf 3293521)) (node (lf 15906349229) (lf 123709085556881) (lf 16712114389) (lf 105564391079976)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 50583239802948) (lf 1153058410315284712)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 69825364451415) (lf 17249018049)) (node (lf 999887088542466190) (lf 35738356162593) (lf 61029808136231) (lf 3260715)) (node (lf 57727112241189) (lf 5167947789) (lf 17114718383) (lf 3342697))) (node (node (node (lf 13221666949) (lf 125358553464916) (lf 13221666949) (lf 13221666949)) (lf 12953460905) (lf 47834259308566) (lf 17114816699)) (node (lf 46732801122323) (lf 68723839311917) (lf 140202699579599) (lf 3227913)) (node (lf 1351717) (lf 55531042086981) (lf 66527500754985) (lf 3162431)) (node (lf 1044928033423917192) (lf 5302181903) (lf 1153052362329948336) (lf 3219847))) (node (node (node (lf 13356032135) (lf 126459138850916) (lf 13356032135) (lf 13356032135)) (lf 33538661834789) (lf 16846135515) (lf 9335178535360133824700)) (node (lf 1252047976952643590) (lf 35738356244535) (lf 1153045214564843680) (lf 3211543)) (node (lf 99517413499013) (lf 1468220762757849094) (lf 15638241449) (lf 3260743)) (node (lf 7315234853) (lf 1513262256791076940) (lf 2023651) (lf 1490998))) (node (node (lf 1384585) (lf 34638307680295) (lf 139103053766869) (lf 9445881521099197104318)) (node (lf 10805747849) (lf 106115691372719) (lf 486445941139456036) (lf 3326241)) (node (lf 10847144907794660253702) (lf 127557309087880) (lf 16980484301) (lf 3277149)) (node (lf 7449485359) (lf 1728595) (lf 16980549813) (lf 126455112319016)))) (node (node (node (node (lf 2483101701) (lf 138550679928886) (lf 2483101701) (lf 2483101701)) (lf 26941055115281) (lf 50583239688212) (lf 140754200461544)) (node (lf 5570207763) (lf 4501284810151336230938) (lf 123710025195735) (lf 3187075)) (node (lf 1318945) (lf 292768064666468384) (lf 495453140528185382) (lf 3244337)) (node (lf 57727649128485) (lf 14832771277) (lf 17248936173) (lf 3260781))) (node (node (node (lf 2617319431) (lf 139652204838996) (lf 2617319431) (lf 2617319431)) (lf 3959857203) (lf 1108007568553951382) (lf 68727732019261)) (node (lf 12147925139) (lf 11658900734477227950124) (lf 1843297) (lf 3244301)) (node (lf 55528894308389) (lf 14295867589) (lf 15638257893) (lf 3309887)) (node (lf 483373) (lf 14027448519) (lf 1007699) (lf 1179664))) (node (node (node (lf 1188959098322862084) (lf 136354877866086) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 32988906012708) (lf 53332555817045) (lf 69827243663423)) (node (lf 1237127) (lf 69823350956079) (lf 194620404039779) (lf 3326231)) (node (lf 1026915284316102788) (lf 15503909063) (lf 2040041) (lf 3195211)) (node (lf 11879686309) (lf 14027448465) (lf 2056403) (lf 1835104))) (node (node (lf 1216014783430647814) (lf 34088551858214) (lf 139103053717709) (lf 17249067261)) (node (lf 10067542152) (lf 140200686117039) (lf 9003074085041039229124) (lf 3260709)) (node (lf 127005338443943) (lf 745551) (lf 139104127590573) (lf 3244383)) (node (lf 4228243471) (lf 6107619411) (lf 17114800375) (lf 105565196386356)))) (node (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (lf 106114751783081) (lf 1098999269653364884) (lf 8389615675)) (node (lf 3025491222364862709779) (lf 12819325083) (lf 140202833862871) (lf 3252619)) (node (lf 158336117375009) (lf 141300197728417) (lf 9076870068535266394278) (lf 3309875)) (node (lf 468400752277372936) (lf 15906611405) (lf 16040730801) (lf 3244399))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (lf 3959840787) (lf 1794139) (lf 68727664902204)) (node (lf 14295408773) (lf 139100906021045) (lf 436900847076114464) (lf 3211535)) (node (lf 10773348923201055662084) (lf 14295801989) (lf 16712016103) (lf 3195205)) (node (lf 1532077) (lf 16040714439) (lf 679987) (lf 117657408552976))) (node (node (node (lf 1122439) (lf 139654620758136) (lf 1122439) (lf 1122439)) (lf 103915996881045) (lf 68725987057749) (lf 69827176546366)) (node (lf 14429642887) (lf 96114251527134608856891438) (lf 57731139264549) (lf 3277083)) (node (lf 25841275035655) (lf 127008023044231) (lf 1941613) (lf 3342667)) (node (lf 12684992677) (lf 15101206733) (lf 1728691) (lf 2064508))) (node (node (lf 26940249612297) (lf 855784546461073558) (lf 1135028616763703500) (lf 17249067233)) (node (lf 155037179535378) (lf 17114325179) (lf 9003074083391570215076) (lf 3211559)) (node (lf 127005875364007) (lf 1794255) (lf 69826438291503) (lf 3342687)) (node (lf 12819243183) (lf 14295916691) (lf 17114783975) (lf 125356405981236))))) (node (node (node (node (node (lf 155655) (lf 105565330604086) (lf 155655) (lf 155655)) (lf 12819226767) (lf 51132995625029) (lf 16577650871)) (node (lf 7674638247921714299016) (lf 9076653868811560468630) (lf 53332690001999) (lf 17249050817)) (node (lf 12819112087) (lf 1581121) (lf 61029808365639) (lf 3162411)) (node (lf 1384489) (lf 7315529805) (lf 16040911055) (lf 3342691))) (node (node (node (lf 13221568645) (lf 139650862661696) (lf 13221568645) (lf 13221568645)) (lf 11879686313) (lf 52232641372183) (lf 16980599003)) (node (lf 14161207443) (lf 68723570860085) (lf 140202699612375) (lf 3350935)) (node (lf 12953329809) (lf 1153027620231053472) (lf 1908841) (lf 3277117)) (node (lf 792726454291169416) (lf 7449747535) (lf 1153052362330144976) (lf 3252619))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (lf 12550856883) (lf 8255168603) (lf 9445872513900345131196)) (node (lf 47832446984211) (lf 864795044787683500) (lf 1013431976714698912) (lf 3277077)) (node (lf 99517145063557) (lf 1630279) (lf 15638257833) (lf 3162439)) (node (lf 7315267629) (lf 1712209) (lf 2007251) (lf 139647641436176))) (node (node (lf 1122437) (lf 9002857884217955877012) (lf 12839492372788973043788) (lf 9445881521099734106334)) (node (lf 14429905047) (lf 106115691405495) (lf 57731139018789) (lf 3244321)) (node (lf 56628540203047) (lf 114362498449544) (lf 16980484325) (lf 3342673)) (node (lf 1433647) (lf 1843409) (lf 16712114357) (lf 117659019165736)))) (node (node (node (node (lf 9798992004) (lf 125356540198966) (lf 9798992004) (lf 9798992004)) (lf 35737416622121) (lf 50583239802900) (lf 140754200477940)) (node (lf 1204243) (lf 4228341811) (lf 69825364418639) (lf 17248821441)) (node (lf 999903581619568790) (lf 35738221944865) (lf 495453140528414790) (lf 3309867)) (node (lf 26940786663433) (lf 7315628109) (lf 140203773452495) (lf 3178861))) (node (node (node (lf 13221798021) (lf 126458065109076) (lf 13221798021) (lf 13221798021)) (lf 11879653521) (lf 51682885550102) (lf 16846119099)) (node (lf 46732801122309) (lf 68723570810925) (lf 14967038159) (lf 3293449)) (node (lf 29140078370853) (lf 55531042021381) (lf 66527500738601) (lf 3211583)) (node (lf 1044931881915957384) (lf 7449862223) (lf 1153052362061512880) (lf 3277179))) (node (node (node (lf 7305658333200028598407) (lf 136354743648356) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661834773) (lf 14832853147) (lf 9445872510601273245884)) (node (lf 1237139) (lf 69823350956091) (lf 1153045214430625952) (lf 3227927)) (node (lf 125906229502117) (lf 1468229558850871302) (lf 16712016101) (lf 3293511)) (node (lf 4094009357) (lf 1513254010252525584) (lf 2023635) (lf 1572928))) (node (node (lf 1207006484530044932) (lf 34638307680279) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 87970997764232) (lf 12953575607) (lf 468429893160960036) (lf 3178789)) (node (lf 10847144912193109417990) (lf 127557309071496) (lf 16980484269) (lf 3293533)) (node (lf 4228243495) (lf 5839167571) (lf 16443547861) (lf 138549740404776)))) (node (node (node (node (lf 4630585349) (lf 139650191573046) (lf 4630585349) (lf 4630585349)) (lf 35737416605713) (lf 121510330671253) (lf 2056315)) (node (lf 1812127763) (lf 12819341499) (lf 140202833862875) (lf 3195139)) (node (lf 53330676293649) (lf 35738289045536) (lf 128108608413863) (lf 3260721)) (node (lf 216195324652584968) (lf 15906513101) (lf 16040960177) (lf 3309933))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (lf 3557187603) (lf 1108003719927611542) (lf 68727731888189)) (node (lf 14295408787) (lf 11658900736126696718380) (lf 53332690051105) (lf 3260685)) (node (lf 55528088969221) (lf 15369609413) (lf 136904835916005) (lf 3326271)) (node (lf 483375) (lf 14966989007) (lf 1007667) (lf 98965710602256))) (node (node (node (lf 1188972292462395396) (lf 138553901154406) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 32988906012692) (lf 68725987057755) (lf 69827243532351)) (node (lf 1499287) (lf 69823216705591) (lf 15504023779) (lf 3162395)) (node (lf 1026919682631049348) (lf 14430036103) (lf 16712016041) (lf 3244363)) (node (lf 12685025453) (lf 15101206735) (lf 2056371) (lf 1867876))) (node (node (lf 13892722831) (lf 34088551858198) (lf 1008927827197329612) (lf 141304359002337)) (node (lf 10738647176) (lf 17114341567) (lf 9003074085041039229092) (lf 3309861)) (node (lf 100616656707719) (lf 181425459019852) (lf 1135037413527748780) (lf 3277151)) (node (lf 7449600047) (lf 5839151123) (lf 16712130791) (lf 116560312827956)))) (node (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 11879702697) (lf 1098995421161226388) (lf 8523833435)) (node (lf 10134659219) (lf 16845889723) (lf 15101321431) (lf 3260675)) (node (lf 1319057) (lf 869299194305052832) (lf 8781695141208057757862) (lf 3326259)) (node (lf 468400752277356552) (lf 14832738445) (lf 17248919761) (lf 3260783))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 11289668611578937106450) (lf 6376104027) (lf 68727664771132)) (node (lf 14295670933) (lf 106115557138605) (lf 53332622934048) (lf 3244303)) (node (lf 10773348927599370608644) (lf 15369543813) (lf 1908967) (lf 3227973)) (node (lf 12483674284) (lf 13893165199) (lf 67076786634802) (lf 125353990062096))) (node (node (node (lf 11342520455) (lf 139654889193596) (lf 11342520455) (lf 11342520455)) (lf 846776247694688404) (lf 68725987057741) (lf 69827176415294)) (node (lf 14429905047) (lf 11732696719620923932726) (lf 59930162520133) (lf 3293467)) (node (lf 56628003282983) (lf 1035945575865442438) (lf 68726792429645) (lf 3178833)) (node (lf 11611185293) (lf 1712333) (lf 9224480056518695862450) (lf 2080894))) (node (node (lf 2951623176328392572936) (lf 1107989974220161190) (lf 1135030266232471756) (lf 17249067201)) (node (lf 155037179789339) (lf 12819292335) (lf 9003074085041038983332) (lf 3227943)) (node (lf 127005875298439) (lf 14631420108) (lf 1648386740300070990) (lf 3162467)) (node (lf 16040468655) (lf 14698602707) (lf 17114783959) (lf 126455917625396))))) (node (node (node (node (node (lf 141838207991812) (lf 116560447045686) (lf 141838207991812) (lf 141838207991812)) (lf 16040583343) (lf 46734814781461) (lf 2039929)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 69825498701911) (lf 141304224555201)) (node (lf 14966595735) (lf 35738356260913) (lf 61029808365607) (lf 3195179)) (node (lf 26940786663461) (lf 6241755205) (lf 16040911023) (lf 3178857))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (lf 12953460909) (lf 51682885648454) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 35738221977645) (lf 14967070935) (lf 3178761)) (node (lf 15100813457) (lf 1153027620096835744) (lf 66527500755045) (lf 3309885)) (node (lf 1044931881915957412) (lf 6375989319) (lf 1153052362330144944) (lf 3187075))) (node (node (node (lf 11208417415) (lf 138553498501216) (lf 11208417415) (lf 11208417415)) (lf 12282388627) (lf 4501428942933745877018) (lf 9445872513900345000124)) (node (lf 47832446984199) (lf 1135012671898730668) (lf 1153045214564941984) (lf 3293461)) (node (lf 125906229469349) (lf 56630687948871) (lf 16712016101) (lf 3211591)) (node (lf 4094009381) (lf 53331750412305) (lf 2007219) (lf 1376296))) (node (node (lf 11342585993) (lf 1098981675319459988) (lf 123709890978005) (lf 9445881521099734106302)) (node (lf 118209782145159) (lf 12953575611) (lf 59930162274341) (lf 3277089)) (node (lf 56628540137479) (lf 1044949476048404616) (lf 15906676941) (lf 3178845)) (node (lf 3288719399) (lf 1712273) (lf 16980549861) (lf 123156577386536)))) (node (node (node (node (lf 1089541) (lf 126456051843126) (lf 1089541) (lf 1089541)) (lf 26941189333009) (lf 46734747664404) (lf 136905708437736)) (node (lf 1543675923) (lf 4228341787) (lf 12913288357932669026382) (lf 9482770506747171569856)) (node (lf 999903581619568782) (lf 35738289143856) (lf 495453140528414758) (lf 3326251)) (node (lf 57727649128487) (lf 6241755149) (lf 140203773452463) (lf 3195245))) (node (node (node (lf 7231862348606289805445) (lf 136353669906516) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1466419) (lf 1108007568553951430) (lf 2072701)) (node (lf 1243022085866012676) (lf 11658630518499585720364) (lf 17114587351) (lf 3326217)) (node (lf 55528357437477) (lf 1459212463857246212) (lf 13282196222757368004648) (lf 3244351)) (node (lf 1044931881915941000) (lf 6375989263) (lf 1153051262549885104) (lf 3309947))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 29140480991253) (lf 9224371956933029675162) (lf 2089087)) (node (lf 12282159251) (lf 35738356211759) (lf 1859683) (lf 3277079)) (node (lf 125906229436549) (lf 14430101703) (lf 136904835899561) (lf 3342663)) (node (lf 7315365933) (lf 15101206735) (lf 2023603) (lf 1736788))) (node (node (lf 112161729937549) (lf 30239992635415) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 87970997764232) (lf 140200686117047) (lf 486444291670442020) (lf 3195173)) (node (lf 100617059377319) (lf 647245) (lf 15906480301) (lf 3342685)) (node (lf 3154436111) (lf 6107603027) (lf 16443547829) (lf 139649252048936)))) (node (node (node (node (lf 1409392645) (lf 116561118134336) (lf 1409392645) (lf 1409392645)) (lf 35737416572945) (lf 1098999269653364932) (lf 8523849851)) (node (lf 3422740499) (lf 12685107355) (lf 15101321435) (lf 3219847)) (node (lf 158333969637392) (lf 35738154827808) (lf 131407143297191) (lf 3162419)) (node (lf 468400752277372964) (lf 14832738501) (lf 17248936145) (lf 3342701))) (node (node (node (lf 2617434119) (lf 125358687682646) (lf 2617434119) (lf 2617434119)) (lf 3959873587) (lf 1108007568553853078) (lf 68726792364093)) (node (lf 117110136283283) (lf 106115557187765) (lf 53332689952801) (lf 3326221)) (node (lf 55528894341157) (lf 13758931077) (lf 15638257893) (lf 3350935)) (node (lf 163831125229612) (lf 16040730831) (lf 811091) (lf 100065222246416))) (node (node (node (lf 9731907719) (lf 139653412798566) (lf 9731907719) (lf 9731907719)) (lf 29140413874196) (lf 68725718605909) (lf 69826438225983)) (node (lf 1761431) (lf 69823216672815) (lf 15436906723) (lf 3195163)) (node (lf 1368103) (lf 15503777927) (lf 1908905) (lf 3260747)) (node (lf 11879686285) (lf 123709085573265) (lf 1859795) (lf 1884262))) (node (node (lf 13892968591) (lf 30239925518358) (lf 1135030266232520916) (lf 141304359002305)) (node (lf 10738630792) (lf 12819325111) (lf 8707908163813707907236) (lf 3326245)) (node (lf 127005875314855) (lf 1695949) (lf 1957999) (lf 3293535)) (node (lf 4058562945784431820814) (lf 14430150867) (lf 16712130775) (lf 117659824472116)))) (node (node (node (node (lf 9463472261) (lf 126456722931776) (lf 9463472261) (lf 9463472261)) (lf 12953460911) (lf 9003002017000365523092) (lf 8523833403)) (node (lf 10403094675) (lf 1548349) (lf 140202833862863) (lf 3293443)) (node (lf 1581217) (lf 1153027620231151792) (lf 9076843046387410583718) (lf 3178813)) (node (lf 92919941079177) (lf 1695823) (lf 17248919729) (lf 3285391))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 12282405043) (lf 6241869907) (lf 563017030879117372)) (node (lf 117110136283269) (lf 139101174472885) (lf 53332622835744) (lf 3326223)) (node (lf 99517413531813) (lf 125908377247941) (lf 15638257833) (lf 3260741)) (node (lf 1417261) (lf 16040845519) (lf 2023669) (lf 126453501706256))) (node (node (lf 9731907717) (lf 1098981675319574692) (lf 68725718556749) (lf 572024230268092478)) (node (lf 14429642899) (lf 11732696719620923932718) (lf 59930162520101) (lf 3326235)) (node (lf 30239321546759) (lf 13356277897) (lf 68726792429613) (lf 3244369)) (node (lf 15906218149) (lf 14027432081) (lf 16980582645) (lf 98967321215016))) (node (node (lf 2951695233922430500872) (lf 1107989974220161174) (lf 1826911) (lf 141304358772929)) (node (lf 14698111123) (lf 140200551833775) (lf 1892455) (lf 3260711)) (node (lf 819750800968704134) (lf 1679437) (lf 1648378493358686254) (lf 3195235)) (node (lf 12819226791) (lf 14430134419) (lf 17114783927) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217e1a38485084d 0x9ee13d85cf0505 0x97612e85c704cd 0x1972141c23f04fd) (w 0xfb421448618c2e 0x18e42d9840a90c7 0xba417981bc90cb 0xbce2d9865c85d3)) (q (w 0x1922433c54506cd 0x10ba324c64d0b82 0x9da326c5fd0956 0x13f2434c5110b72) (w 0x9ca27bc4f70b86 0x4ec0db82d702b2 0x1a4c34d86ed0e12 0x13f600386910d32))) (q (q (w 0x146a104c20900f1 0x1992435c5cf0bb2 0x9d2436c5cd0ba6 0x125c1be486f8b6a) (w 0x21ce2dd842890e3 0x106621085c50831 0x190a210c23104e9 0x103243ac5e90c46)) (q (w 0x17f4219487787da 0x3243dc0d710f3 0x10da43ec0cd01a6 0xd3c218c4310b9a) (w 0x16fc13044378932 0x2fc19d841c90ff 0x1bfe3cf86fe9103 0x220e40085650ff5)))) (q (q (q (w 0x221641885651055 0x221e42381231045 0x6f2444c12101e9 0x3d2173c2e705e2) (w 0x134428642f1823e 0x188c33b86469117 0x223e05e841a911b 0x1842448c3ed084d)) (q (w 0x1d4a308c6130b7e 0x1e7c3c946138f56 0x224e1f284c28f27 0x225615f85eb1119) (w 0x128c44bc67f098d 0x226e09080ee9133 0x19d431182c30c8d 0x227e18181bc913b))) (q (q (w 0x1842450c30104f5 0xc0413f48a38ab2 0x159427948a58bfe 0x22a62a884f2914f) (w 0x10ca455c3530869 0x16cc32c48ad893a 0x105a458c427115f 0x188c32248b38666)) (q (w 0x223e2f8888e916b 0x197245bc3550861 0x149c42048b985a2 0x1b5e3d586d69177) (w 0x184245ec6cb0191 0x2f43e748bf8aa6 0x1b2c06548c18f92 0x231611181bc9187))))) (q (q (q (q (w 0x7be0f981ef04e5 0xc9a463c3330831 0xf9426648c98456 0x233611882569197) (w 0x233e2f285df1001 0x1922468c5f90c1d 0x1a8436848d38aca 0x200c05e88328d43)) (q (w 0x1c343bc87588da3 0x6f246ac1b706ea 0xae416088d78b16 0x236e2fc860c91b3) (w 0x237605b824304c1 0xec61d583b11161 0xc7a458c5590c1d 0xd5400648df8456))) (q (q (w 0x238e2c585a691c3 0x17ac472c2bf0c8d 0x47c17a832491cf 0x6dc352870e91d3) (w 0x183c2e284348e1f 0x9fa475c5f706aa 0x5d413d48ed8bfe 0x1360ba804c91df)) (q (w 0x6f2478c5b909d9 0xb2418a48f38c4e 0x21ee257887a91eb 0x982366c7a50d99) (w 0xe441b548f7847e 0x1a94369439186d2 0x23e60e981bc8da7 0x3247dc56b0c91)))) (q (q (q (w 0x5bc13d48fd848e 0xbe617c81bc91ff 0x24063fc81290fe5 0x103a481c55b0c91) (w 0x124c45b490587da 0x242624e8430920f 0x113a485c61d0cb9 0x27c084490d8c4a)) (q (w 0x24462b285a6921f 0x103a489c5ff0501 0x1c340db49158b76 0x48425184ca8e1b) (w 0x15140bc81ac922f 0xd5c47e82809233 0xdf247ec1770c06 0x13341dc8449072e))) (q (q (w 0x171c321491b8996 0x88c09f81ae923b 0x24861798428923f 0x32491c6050501) (w 0x6b2492c0d9019e 0x952493c5570456 0x112c2ee49298462 0x24ae03480ee8897)) (q (w 0x18f2496c06901e9 0xb44139492f8c2e 0x24ce154892e9263 0xccc49ac3dd06d9) (w 0x24e62da863c926f 0x109a49dc2c904e5 0x1a04304493d890e 0xdd43098798927f)))))) (q (q (q (q (q (w 0x18224a1c57f1283 0x16d445c49458cf2 0x25262438931128f 0x1a624a5c6230cc9) (w 0x1c384894d8f4a 0xaec16181bc929f 0x1c4a6875492a3 0x740cc494d86ea)) (q (w 0x1a5434b88bc92a7 0x8c41294697800e 0x25563d28754917b 0x24f24abc5b109d5) (w 0x15c4279495987da 0x256e11882728ae3 0x1a8a4aec13309d9 0x90c05346a38d4a))) (q (q (w 0x13d42cf81ae8d4b 0x2a4209495f828e 0x102c2db84e892c3 0xbdc0ed81bc92c7) (w 0x8fc141826304c2 0x102c19484f292cb 0x25a6099819692cf 0x256a4b5c2450379)) (q (w 0x156c2d2496d85a2 0x24f24b7c6170c72 0x16d41394971868a 0x25d622d892e92e7) (w 0x18f24bbc1571261 0x12bc33249798552 0xecc2b7837c92f7 0x16924bec5ad0b4e)))) (q (q (q (w 0x15d44bfc5ad03b2 0x18ac0de49818b4a 0x261625384329307 0x18e24c3c3c50981) (w 0x116c4bc49898c2e 0x1a4c6c6171317 0x103234cc69b0d32 0x9fa34dc2570b76)) (q (w 0xe542ba498f85da 0x9e24c8c5a70b5a 0x1c3c3d149938186 0x265e1c48638932b) (w 0x5ec4ccc96b04fd 0x267611f825e9337 0x196a4cfc1730379 0x1a2c40249a18592))) (q (q (w 0x253e4a781b69347 0x9524d2c14d1339 0x19e440149a78b6a 0x1c2638481b69353) (w 0x18e24d5c5b904e5 0x18e24d6c40d0b66 0x16c427449af8b6a 0x1d563aa83749363)) (q (w 0x18f24d9c2b70379 0x26de20589b58b66 0x26e633c868110b9 0x95a4ddc56509e9) (w 0x76c13049bd922a 0x27062b984f4937f 0x1a4e1c5b50cb9 0x208a348c6930d22))))) (q (q (q (q (w 0x30c21646938d16 0x18a4254866e938b 0x272623f84bc938f 0x199a4e5c3290815) (w 0xfb421549cd8c46 0x15fc1668994939f 0x274632c865d03ea 0x13e24e9c23104ed)) (q (w 0x121c25e49d58682 0x27662e3827e93af 0x9524edc93904a9 0x1e9c36a49dd845e) (w 0x277e117827e8dab 0x183a4f0c2fb0cdd 0x3b24f1c5150bea 0x25644dc49e581aa))) (q (q (w 0x279e2f1860e9373 0x177c41889b91079 0xd141a9860f0c22 0x26e62fa851513ce) (w 0x18424f4c0670111 0x47407a49eb8a2a 0x24f43ee49ed80d2 0x27be3e883ed068a)) (q (w 0x27be4f785e30f9d 0x1a2c3e688b90fb9 0x27ce30b87dc93e3 0x35c219847f13e2) (w 0x26e42fa89ef0b8a 0x185c4bc89a293df 0x27bc403881508b6 0x10324bcc5e31372)))) (q (q (q (w 0x116c31e49a38152 0x262e4c587ce93df 0xbb44f985e30f9a 0x25e42fa80d513b2) (w 0x10ca4bcc9e31372 0x85c18b49b987ee 0xdd4309877093c7 0x18ac4f046138922)) (q (w 0x27c6100807893c3 0x10aa4f9c06b01ed 0x19e44bc49f58186 0x27de2f2860e92f3) (w 0x1fd41a289591351 0x1fdc2fa851513ce 0x26ca3fac97906a6 0x76c16347f7857a))) (q (q (w 0x26a62ad864092f3 0x1fd24d9c22d13d1 0x27ac28a85f513ee 0x114408984c88a2b) (w 0x27a609582588feb 0x10624fcc49d0989 0xecc26249fb8652 0x1454344884893fb)) (q (w 0x44c18849ff93d6 0x27ac33c89fe9403 0x27fe2dc84ea93d7 0xe542d34a0384ae) (w 0x154c3074a058b5a 0x28262a3860a940f 0x19142ea81d304bd 0x87c1924a0b83b2))))))) (q (q (q (q (q (q (w 0x283e344860a941b 0x10ba508c58f0379 0x10d2509c3fd0926 0x285630280e107fe) (w 0xc9a50bc2270379 0x1eac39d4a19844e 0x9040a9825e8e77 0x12c14041bb8376)) (q (w 0x15ec46a4a1b8092 0x16dc2884a1d8af2 0x28861f2836c943f 0x183a511c53b0c21) (w 0x8c1314a258a82 0x1842513c0b901ee 0x87c3fb4a298d12 0x286615e8a189457))) (q (q (w 0x1912516c3db0999 0x151c4064a2f8ab6 0xc9c11382e69463 0xf542654a338642) (w 0x15dc1a28522946b 0x28e61648860946f 0x28ee07a802101e1 0x183a51ec0bb0835)) (q (w 0x17d429a8a3f8bc2 0x290e3448a229483 0x98c130829512f1 0x29160fc832492f3) (w 0x2a432385d504c1 0x291e205840f08a2 0xc9c17282eb142d 0x287c2154a178642)))) (q (q (q (w 0x17fc177827c943f 0x292e19484ec9493 0x2936010802304b9 0x1912527c5770a31) (w 0x7ec47c4a518aca 0x984133824111f3 0x2f420e4267864e 0x29562e8866694a7)) (q (w 0x97a52bc2e91419 0x199252cc5c30bb2 0x17641314a5b8b06 0x1a8c0034a5d8b86) (w 0xc9410385aa8d47 0x180428f4a5f843e 0xa02530c4d50a66 0xbac3fb4a6382fa))) (q (q (w 0xbe2532c327064a 0x53c13142f985fe 0x80c13e4a678bde 0xa0c0ff828094d3) (w 0x189c0de8a6b847e 0x13442874a6d8b92 0x29c6301828294df 0x21e24dfc9bf04c5)) (q (w 0x159427d48798936 0x29d60fc827a94e7 0x144253bc2f90505 0x29ac4b24a7989a2) (w 0x29de2ff8a7692cb 0x29ee17785ff0505 0xdaa53ec9830ccd 0xc9253fc3e50a7a))))) (q (q (q (q (w 0x2832540c12305ce 0xae40de4a0d85d6 0xd145274a838582 0x2a1626a8518949f) (w 0x29d61758a750649 0x9ea543c5770a45 0x3540784a8985da 0x2a3630b865a9517)) (q (w 0x260a547c35714fd 0x2a4633686690b16 0x1cf2549c2c90cd1 0x2556198837512aa) (w 0x2a5611f80d51149 0x160c4f0889f1521 0x28ac50b4a978bf6 0x174427d4a2b94ca))) (q (q (w 0xbec3344a658c86 0xc8254cc983037a 0x19b2133c2bf04ce 0x822335c66b0b92) (w 0x10c4f842098782 0x27c634488be8cdb 0x227243fc5cf10fd 0x17448c489d8bd6)) (q (w 0x27062f389c09233 0x27624eac5ed13a9 0x17c452949d98bf2 0x29962f38a6494a7) (w 0x266a505c2c31415 0x12341d8499b8c06 0x257e2f2895e8763 0x1a523c5eb148d)))) (q (q (q (w 0x1a54003469f8d3e 0x1e34e80068d2b 0x6da34ec705036d 0x1c2c0db47058e0e) (w 0x1c1e38c823c836f 0x8f2385c71b0479 0x1c7411e47178e2e 0x1c663a88374847b)) (q (w 0xdd238dc75306e9 0x1d641ba471d8eae 0xdd63ad83748ea3 0x134a3a9c78109a5) (w 0x1dfc26947578f0a 0x1d6e3c184d28eb3 0x1882269c77d09a5 0x1ec4310477d8f5a))) (q (q (w 0x1e063d486208eff 0x1caa310c7af0c41 0x1e9c35c472b8f4e 0x1be63d386f88d73) (w 0x1a723a2c7a70e89 0x1e9c38b469d8f4e 0x1c663d387188e2f 0x1bba269c7a709a5)) (q (w 0x1eac39046ef8f56 0x1e0e3d5878e8e43 0x1c1234ac7ab0d29 0x1eac38d47058f56) (w 0x1d663d587588e37 0x1aaa3c0c7ab0f01 0x1e9436146ab8f4a 0x1bc63d286f08d87)))))) (q (q (q (q (q (w 0x1cf237ec7a50df9 0x1e943a4473d8f4a 0x1c1e3d287068e93 0x1bca3a9c7a50ea5) (w 0x1e7c3ce46f38f3e 0x1cfe3cf873e8f0b 0x1c5235ac79f0d69 0x1e7c3a547158f3e)) (q (w 0x1d863cf87608e97 0x6da003c79f000d 0x1e7c38e41b78f3e 0x1ab63bc86ac8e3b) (w 0x1b72363c7790d8d 0x1de437446dd8ef2 0x1d063bc87408dd3 0x1d8a3a6c7790e99))) (q (q (w 0x1de43b647638ef2 0x1dde3bc87768edb 0x1d4234fc7790d3d 0x1cdc39a47518ef2) (w 0x1afe39b86be8e6b 0x1b7a37bc7370ded 0x1cdc38146df8e6e 0x1abe39b86ae8e07)) (q (w 0x1ca2364c7370d91 0x1cdc35b47298e6e 0x1bae39b86ea8d6f 0x282a11ec7370479) (w 0x266c13d47378bd6 0x1e3e2a7895e8ef3 0x13ea3cec1331405 0x175c3cfc6410ab6)))) (q (q (q (w 0x17b420c841d08a2 0x1e9e09984f08f4b 0x1ea609988f104a5 0x1f6a3d5c05b151d) (w 0x8cc4a747ad8552 0xce41b647af846a 0x8c0a947b18a92 0xdb2478c263137e)) (q (w 0x257e2a483e5067a 0x266e0bb86030a3d 0x16bc31382250589 0x179c2b286490c86) (w 0xf842d24a038a96 0x127c1be4a0b8ace 0x78c3234a9b892a 0x6ac0e98154953b))) (q (q (w 0x2a7e0bc85451232 0x18ac4df82c704c1 0xbe447642c78baa 0x2d405d800c9543) (w 0xf942ab836a9547 0x7141c488d4954b 0x169a553c4eb09da 0x2aae29f8aa98b06)) (q (w 0x98a556c0d90019 0x17041634aaf828a 0x2ac615487c8858f 0x2ace24f83d50985) (w 0x2ad644783fb0019 0x97a55bc329083d 0x6ec1208ab98052 0x1cdc0fd81bd0377))))) (q (q (q (q (w 0x1cde13383270642 0x2aee27585b10c71 0x2af61f883ef1299 0x23ca55fc91504a9) (w 0x766324864703b2 0x23ce0ae8163129d 0x1cda560c6230cd1 0x54a39bc2bf0bd6)) (q (w 0x97c130802903be 0x2b0e32486470baa 0x6ee12081bb04c1 0x242a562c2c90639) (w 0x25407d490b8906 0x2b1e0b08a6e812b 0x9d2564c3890825 0x3944c74acb8472))) (q (q (w 0x16f24c7c605047e 0x114c2054acd89ba 0x114c24184bc959f 0x2b4e0b6819695a3) (w 0x17f456ac4af1581 0x2b662fe8ac095af 0xb8256dc4511205 0x205216ec2dd036a)) (q (w 0xdf2170c2ed05ea 0x189c3234add894a 0x2b860db872495bf 0xbd456c4ae38566) (w 0x54a572c677095e 0x5842884ae783a6 0x19361a7864c95d3 0x9da575c4731165)))) (q (q (q (w 0x19dc5604aed82be 0x2bc6228840c95df 0xc72579c2f50645 0x38c45b4af585da) (w 0x2be638f82ae95ef 0xb7c57dc1b70e61 0x16f257fc28715fb 0x12b42184b01846e)) (q (w 0x2c1630d863c9607 0x2202583c5fd0cdd 0x38c00648818be2 0x7ac32d40e381be) (w 0x7ac3304b0983d2 0x1e342b14b0b83d2 0x2c3e0e28b0d8e32 0x7a40f389731611))) (q (q (w 0x2bce33e8af292e7 0x2c4610c869d0e21 0x1d72589c01b09e1 0x158a58ac3cd0e32) (w 0x1a8c3a14b17838a 0x252a197c01b065e 0xc045604b198ce6 0x2b6258ec6731637)) (q (w 0x1c1c3844b1f8ce6 0xaf45484b21851a 0x2c8e33e82ef063e 0x9e2592c5b90a21) (w 0x9ca593c1e903ce 0x1c1c2de4b2983d2 0x2cb626885bc9657 0x258a597c1c30c81)))))))) (q (q (q (q (q (q (q (w 0x2c124b1c55d0656 0x137c2de4b318546 0x2cce257882489bf 0x29ba59ac0390a21) (w 0x215259bc1eb03ce 0x13aa59cc66b0b06 0xcac55e4b3b89a2 0x143259ec40d0826)) (q (w 0x1f6a59fc3a7075a 0xafc47b4b41857e 0xdc59a4b438bd6 0x17f42578668966b) (w 0x209440286230602 0x12bc42e4b459046 0x2d2614882de968f 0x13a25a5c5830b59))) (q (q (w 0x4d45894b4d89a2 0x17ac15f899c9627 0xdcc1b883cc969f 0xe1c1c684f096a3) (w 0x1814072828496a7 0x2d5e1fb841a96ab 0x2d6613285d50c8d 0x2d6e58b870f0f2d)) (q (w 0xb345aec61f0cb9 0x19cc342882496bf 0x208c33e885c96c3 0xe342744b6196c2) (w 0x2d662f58b5896c7 0x14625b2c5830cd5 0x160c29e8b6786a6 0x2dae2688b3496d3)))) (q (q (q (w 0x2b525b6c3e706cd 0x196256ac5fd0ce6 0x2dbe24484bf074a 0x2dc62af81c30c75) (w 0x18ea26fc63109bd 0x12bc40a49b19362 0x2dd626f89b096e7 0x2dc25bbc02d0019)) (q (w 0x54a5b8c55f12ae 0x640cc4b798ada 0x2cbe0e28b2e96f7 0x22aa5bec5830cdd) (w 0x14f41b34b7f87ee 0x188c33986469703 0x21825c2c5eb1707 0xb2432e4b8788fe))) (q (q (w 0x2e2e09584f09713 0x19725c6c2290b55 0x187c32d4b8f8912 0x10741cb84789723) (w 0x2e562c4894a9727 0x17ac161856d1169 0x2e362bb8b8c972f 0x21925ccc0fb0525)) (q (w 0x15fa5cdc381070a 0x186431e4b9d8f46 0x14f42c1851a973f 0x834108870c9743) (w 0x2e9616983149747 0x2e9e2c3817b0a35 0x2a425d4c673172d 0x17fc1778b23044e))))) (q (q (q (q (w 0xbb418f4b238cfa 0x2eb617183109757 0x14625d7c73105c5 0xd4c2c184390bae) (w 0xa7c4974bb18a7a 0x2ed62e8866e9767 0x18141aa80e70869 0xf741998364976f)) (q (w 0x10d4252803d06fa 0xfdc2fe864d085e 0xbe4334464d86aa 0x2ee63118673172e) (w 0x102a5ddcb5f11a9 0x187c32f4bbd87de 0x251e4a382748cbf 0x2efe33e82e91521))) (q (q (w 0x89c10f82e914f9 0x1e842bf4a7d8cfa 0x2f0e1c286389783 0x14a456383a90a21) (w 0x28125e2c16109a2 0x13aa5e3c53d0b06 0x29f45e34bc9838a 0xdaa5e3c67d0b06)) (q (w 0xdf25e5c53d06a6 0x19125e6c3d107ba 0x81c54c4bcf8c4e 0x2b665cb8ad91296) (w 0x19125cbc2d110c1 0x2f460de89510ada 0x2f4e33285d10a31 0x1d425eac3031521)))) (q (q (q (w 0x24c25ebc4890906 0x15dc3304bd98b6a 0x2b3e1f78ace97b7 0xdf25eec45b0979) (w 0x22925efc4a7095a 0xf242604be181ca 0x89c10f81bc8793 0x30c1a2843897c7)) (q (w 0x2f9e22d881297cb 0x22025f4c34f06f9 0x186431c4beb87ee 0x2fbe1a9843097db) (w 0x2fc61c8834306d1 0x5fa4a3c2d1128d 0x2fce28f85190406 0x15e02b83e706d5))) (q (q (w 0x2fd61b5802506c5 0x9825fbc34306c5 0x5840cb4ab99572 0x2fee01e836497f3) (w 0xd924c9c9930861 0x2ff6030833707be 0x10c2517c29f145d 0x325ffc35501ce)) (q (w 0x185c32c4c0187fe 0x301611f8be09807 0x260c0de82fb0ccd 0x2602603c2290442) (w 0x11cc43a4c098b12 0xc0c3334c0b8ad6 0x301c2d64c0d8b16 0x25162f98944980f)))))) (q (q (q (q (q (w 0x97a607c41504c9 0x173c3228ab916f2 0xaac18b4b798b92 0x304e271840a9823) (w 0xd2a59fcb3f097d 0x1d043ca4c158076 0x6c60bc5610662 0x2ef260cc40d039e)) (q (w 0xcac4324c1b89c6 0x5941394c1d8aba 0xe842864c1f859e 0xc5a59fcb3f074a) (w 0x12942174c21842a 0x2da62fe8b689847 0x16c433785770a1d 0x146a612c63d0c2a))) (q (q (w 0x17cc327851913d6 0x309e154863a93d7 0xde623e837908ed 0x11de34e878d0ac1) (w 0x11f62a9868b0c21 0x21c044801f00e1 0x30a62508a34803f 0x434085820500f1)) (q (w 0x30ae1de835c80f3 0x75c013839d00e1 0x32013c0830112 0x3d4059807180b6) (w 0x2e407b408381e2 0x17ac133408980ca 0x99e2ff89cc83af 0x109a616c6830c85)))) (q (q (q (w 0x15943214c2f88fe 0x2a0c1904c318bce 0x30ce06a82ed14ea 0x298a61ac67b098d) (w 0x160c53e4a638c06 0x35c4564a7d8bf6 0x30de2b385ae915b 0x183261cca870cc1)) (q (w 0x374219460d8d02 0x30f633b89cc9877 0x1842619c6851865 0x177c3064c3f8cf2) (w 0x28fe2a68a3e8c1b 0x32620c0d301e9 0x151c3084c43819a 0x18362fb860c988b))) (q (q (w 0x311e50c82e90641 0x3126078803d01ed 0xcc2625ca5d09f1 0x19ba626c6910e72) (w 0x26fc0a94c4f8412 0x804301818098a3 0x31561d4834c98a7 0x313a62bc6850641)) (q (w 0x17c41304c4f8baa 0x15a40a684f498b3 0x146428a851a98b7 0x317626a84f48a2b) (w 0x29a262fc6791411 0xfdc21a4a69840e 0x17cc2f08c5e98c3 0x14d426a851498bf))))) (q (q (q (q (w 0x178450445358bea 0x318e1a983629413 0x105a632c3f7082d 0x7e40c04c678672) (w 0x31ae1f285ae98d3 0x31b622a84810979 0x31be1558b2f062d 0x1032638c3e50995)) (q (w 0x28f2221c43d0886 0x58413b4a3d8bc6 0x31d634484c298e7 0x132263bc58b0cd5) (w 0x1944af4c7987d2 0x31ee1f284c492bf 0x14625bec5fb16f9 0x17ec52d4c7d86a2))) (q (q (w 0x31fe1458b0094b7 0x16f2640c3f710f5 0x12644fe4c838462 0x2d9e3008b6693fb) (w 0x32162c4849f0cd5 0x294248bc67b122d 0x47c0784a518bce 0x32263008434990f)) (q (w 0x23a2645c1df02a1 0x323e33e8c8d8456 0x3ca648c11f01ed 0x18044554c9380d6) (w 0x325619c841c9157 0x325e2c484b10cd5 0x30325fbcbf517ed 0xb441874c998c46)))) (q (q (q (w 0x327609480f09937 0x24aa64fc5f70865 0x154c4a2492b823a 0x47403380ec9943) (w 0x106c1cb841c9947 0x2e4e5c9841a994b 0x10ca653c2170629 0x1822654c42f0092)) (q (w 0x32ae34085df0bee 0x32b62fb83f71951 0xdf249fc5df127d 0x10d421883b507fa) (w 0x11c2fb836b0722 0x17dc5074caf807e 0x32c60238434941f 0x170c4f5c58313d5))) (q (q (w 0xdf2659c53b0c16 0x5844a44cb587c2 0x32de2438b969293 0x325265cc0a904a9) (w 0x17a45754c958bda 0xc7265dc3f715d7 0xf441b64cbd85ce 0x16c0774cbf8686)) (q (w 0x114408984bc9983 0x33161ab83689987 0x331e3438129098d 0x22de06d849d116d) (w 0xd92620c05b1881 0x31c2664c3db066a 0xafc4694ccb8936 0x7f42d24ccd8d0e))))))) (q (q (q (q (q (q (w 0x2f419c8418999f 0x90c1ff80a699a3 0xdf2053c0d10166 0xdb2483c437120e) (w 0x15945e74cd380d6 0x33560fd85aa979f 0x36c1aa8cc9120d 0xfec64a4cc980b6)) (q (w 0x336625084c499af 0x2392486c4931219 0xd4c29048e58d0e 0x4a42654cdb8c02) (w 0x337e168827499bb 0x94a670c5430c1d 0xffc4554ce38552 0x2fcc657851e99cb))) (q (q (w 0x2fce2a083530bee 0x16b2657c06b11e1 0xedc2d34ce787a2 0x1b0c39143b78b5e) (w 0x32663398c9899d3 0x325256cc67315b1 0x116c2054ceb817a 0x26161fe898499db)) (q (w 0x13ca677c3fd0865 0x322c2794cf18bae 0x322e2e285d709f2 0x335a679c1770355) (w 0x16c07a4cd7816a 0xc5a67bc0d919eb 0x1a0c4694cf9822a 0x1594339864299f7)))) (q (q (q (w 0x144267ec5e70c46 0xbbc13d4cff82ae 0x340e0bb82809a03 0x341605e85f104c5) (w 0x3ca683c12101e1 0x279a684c0250056 0x17fc58e4d0b8bf2 0x34362fc8a3e963b)) (q (w 0x98a687c4510c95 0x3d2688c23f0bde 0x32bc0794d1380d6 0x127e24f8b94995f) (w 0x5b25cac291061d 0x1841b24d158dfa 0x2fd41cc834280c3 0xf54604439986c6))) (q (q (w 0x9da604c67b06ee 0x2e40064d1790e6 0xd6c6004d198166 0x300630084310866) (w 0x9dc165808f129d 0x28fa68dc273183e 0x90412f4a3f8c0a 0x86c4624d1d828e)) (q (w 0x5cc10e81ac8437 0x347e301827c918b 0xd0a49fc5f5127d 0x14621a1c02b082a) (w 0x10f41ba4d218bf6 0x18045bf4d23871a 0x160c2fd852096ff 0xb5416b88d49a4b))))) (q (q (q (q (w 0x34a601681509a4f 0x34ae0d781f90355 0x1a8a696c12315e5 0x26da697c0ab015a) (w 0x2dc3524d3188b6 0xff448646a587f6 0xa6c081490d88d2 0x34ce1e78cb48207)) (q (w 0x6f2133c2f904cd 0x191c32181e3052a 0x34de06a827a9a6b 0x1ebc12a4d398cda) (w 0x17f41fe8c228f5f 0x34ee156863c9847 0x1a5a69ec0b9137d 0x9641188235003a))) (q (q (w 0x10c269fc40904aa 0x11b44594d4181ba 0x137c0e584769167 0x350e31e863b071a) (w 0x1bc40638aed0275 0x351638687090d3e 0x94c6a3c1cb0c81 0xec2154d49855a)) (q (w 0xd326a5c0c704ee 0x121c4904d4d8742 0x474076492185a2 0x35463a886209a9f) (w 0x16f26a9c48710c5 0x2e45334d5587da 0x17c405f8aae94cf 0x355e24d8d40955f)))) (q (q (q (w 0x6ba6acc0e50501 0xd4c5304d5b80d6 0x343e687840a94c3 0x2da26aec8af0851) (w 0x15ac45a4d5f89aa 0x358e0a689c09ac3 0x35962c185fb1399 0x69a6b3c6af00a5)) (q (w 0x174c21c4d69827e 0xc92337c66f1ad7 0xaf41744d6d8252 0x279c2e78d049adf) (w 0x185c24386589ae3 0x35d622d88769ae7 0x19a26bbc5610c75 0x28ec6004d798bf6))) (q (q (w 0x22aa6bdc12101ae 0x47c65e4d7d81ae 0x17bc15b8d1c997b 0x360608989c89aff) (w 0x311c50c8a570fed 0x36402c80ec94af 0x339e2c48ce6988f 0x27d26c1c0c301e1)) (q (w 0x14ec4f349f5868a 0x116c2064d858bea 0x240e14f89029b0f 0x1c926c4c06b01d9) (w 0x1c9615883310e7e 0x27ea305c5f90c15 0x18742de49fb8152 0xe842d9893c9b17)))))) (q (q (q (q (q (w 0xf1425f4d8d96de 0x32ce33c8cb29b1f 0x2b6a4f5c53b13d5 0x3446724adb853e) (w 0x364605480f099cb 0x364e09383e90995 0x2d5a1a1c3970685 0xfdc64f43978bc6)) (q (w 0x327e3398d6496af 0x2aca659c5fb1965 0x149c53c4ab38cf6 0x35962938a6e94f3) (w 0x14525b5c52716d5 0x179c5e745158bea 0x23962f588e4979f 0x24fa462c53f1189))) (q (q (w 0x17bc68e493f8a82 0xb1e31182c69a3b 0x2cea5d8c5fd1761 0x117c60e4d958a4e) (w 0x2a7e0048a9e983b 0x2f1a5dcc5ff1771 0x16fc5bc4bc78bf6 0x2b0e2f58ac296f3)) (q (w 0x2f4252bc67d14ad 0x14a45634bd18bd6 0x2dc60e08b70958f 0x147628e85cb0a41) (w 0x258a02ec05d153d 0x117c5cd452188be 0x2a7e2fe8ad892c7 0x2b661b4802b17e1)))) (q (q (q (w 0x2e6e295852d1095 0x365e3de85270f7d 0xdd26ccc1331199 0x25726cdc45308b2) (w 0x3676293895d89a2 0xa1c0478b35129d 0x65c12b825303d2 0x584118895b04ee)) (q (w 0x65c0e182529b3f 0x367e0b082311b3e 0x95a6d0cb37032d 0x6641188d9f0022) (w 0x13440b085291b3f 0x16f26d2c1331b47 0x4e412b4da78eae 0x36ae33a894a9b53))) (q (q (w 0x22fa63cc67b18f1 0x17fc58d4dad8d02 0xa1c14482729637 0x26ae4d5850e9b5f) (w 0x35e26d8c1eb03d2 0x19226bcc6230cee 0x364a6d9c56d0586 0x2a5442e4d938936)) (q (w 0x6aa6dac8011026 0x1fba6dbc05902ea 0x240604db98a5a 0x1dc4247400b8016) (w 0x115c2054dbb8e36 0x1a8c6268dbd86ea 0x31411c82769b7f 0x117c4cb840a9b83))))) (q (q (q (q (w 0x1a4436080ae9b87 0x371e0e0813c9b8b 0x3c26e4c6ed0279 0x34126e5c0d10166) (w 0x2f4628c5f118a2 0x373e09480f69b9b 0x374655785db1101 0x3da0d2c1710349)) (q (w 0x6b26e9c3190342 0x374e05e8dd300d6 0x16410d81a50379 0xaf415b8243001a) (w 0x2f42f8825d04c6 0x67c64841a59ba2 0x249a0cfc1a5017a 0x984121800d00b2))) (q (q (w 0x67c6e880bd0be2 0x374c0d18c909ba3 0x2f40d2819f1ba2 0x13a40e58562833f) (w 0x37120d2c5b709da 0x10e2648c0c5018e 0x18f221cc5fd0936 0xdc0654dd18556)) (q (w 0x10c26e9c27504e6 0x284a020c03d0082 0x182509c60106a6 0x122c32c40618676) (w 0x21bc32d4dd58c3a 0x37663a7834c9baf 0x2352578caf10989 0xdf26edc48b091a)))) (q (q (q (w 0x2c6a1ebc3e307ae 0xe0c25e43e38cea 0x153c4684ddd897e 0x1640ba81ac9bbf) (w 0x378e09b8a1c9bc3 0x379634f870102d5 0x379e4068527101d 0x23526f4c71d0ed5)) (q (w 0x12fc6ee8b15042a 0x356e2ac8d5a842b 0x7742d483c10109 0x74c2d44deb8ada) (w 0x1a443534ded83be 0x4ec34f86f49bdf 0x37ce24686609be3 0x16f459e84411aa1))) (q (q (w 0x35462438660967b 0x215a3bec5bd0efa 0x16926fac5f30bea 0x2e8a6fbc56b07ba) (w 0x37e618883170596 0x37ee13b85b90a1d 0xffc30280e10865 0x192431284749bfb)) (q (w 0x4cc12b4dff8c8a 0x380e46c8c3c9c03 0x38160d68023034d 0x118248ec5d51239) (w 0x37c2230c7190ece 0x381e12982550032 0x94a5d7c1b7175d 0xd6c28f4e09826e))))))))) (q (q (q (q (q (q (q (q (w 0x3712705c60102f2 0x12043aa4e0d811e 0x7ac2bf4e0f890a 0x2a840b7896a9c23) (w 0x180c681496b84f6 0xcec05d84189a07 0x218c0548d829c27 0x385e24388609c2b)) (q (w 0x294a70cc5330a35 0x1d241a64a538bb6 0x5841394e1b8eaa 0x387e0b0819a9c3b) (w 0x253270ec2311c39 0x22046e64e21818e 0x373e05d8dce9c47 0x3762712c5fb0ccd))) (q (q (w 0x1c3c5ce4e278d46 0xa141a289c49c53 0x13d469484f2938b 0x38ae3a985bc9a53) (w 0x30f2716c0c50851 0x3340784c3d8bf6 0x38c605a80f09c5f 0x3732719c0dd01e9)) (q (w 0x1a5c2154dcd847e 0x38de4e182729c6b 0x1ac71cc0d51111 0x292e525841e9c77) (w 0x9f271ec0ad1b51 0x109413c427d847e 0x13aa720ca791c7f 0x34da721c1c7039e)))) (q (q (q (w 0xa9c3874e458602 0x39266cd8e478542 0x24c2725c06906d5 0x22b2726c161164a) (w 0x2352727c3f70c0a 0x230a728c2a30556 0x4c40ce48c38d2a 0x395633d85a49ca7)) (q (w 0x287a6f7cdef00a5 0x18e250fc349018e 0x9ca72bc61908ae 0x10c2592c161164a) (w 0x11fc71b4e5981ae 0x397605586969cb7 0xb447268e3f1c6d 0x12c6584e3f82c2))) (q (q (w 0x397e09582529963 0x2872730c6170c75 0x4cc1294e6388aa 0x399e24384b89ccb) (w 0x542734c3ed0815 0x8cc1294e6b8052 0x12242bc86589cdb 0x39c628581989cdf)) (q (w 0x39ce09782110339 0x39d609a832d09d9 0x39de0b1834914f1 0x1a6273cc2871519) (w 0x18e273dc70902be 0x3f273ec619087a 0x1c1437d40fd851e 0xb34386428f82d6))))) (q (q (q (q (w 0x25047084e7f85a6 0x2dae5b589ce9283 0x66c06380130d31 0x370a740cdc1032e) (w 0xea41ba4e8387da 0x22b62e288ac9d0b 0x2a92743c67f11d1 0x7041294e8980d6)) (q (w 0x44c5ee4e8b9c0e 0x3a3e2d8850e9d1b 0xf22748c1611b81 0x31c34c43c988ba) (w 0x3a5616587089d27 0x143a74bc18712b5 0x3ca74cc1ed03ea 0x1d8c1e64e9b8176))) (q (q (w 0x3a7e2578b7c9d3b 0x3a864ad818704a5 0x1b3a751c231061e 0x367a752cdd3000e) (w 0x329a6cfc13309a2 0x1140854ca7822a 0x3aa62f384f49d4f 0x3aae164815712b5)) (q (w 0x66a756c0ad0d31 0x3abe1a680350076 0x109c758c0391c19 0x273a759c3ed10c6) (w 0x1d240578eaf011e 0x3ad61ba87550d92 0x3ade00881350339 0x10aa1f1c4a307c5)))) (q (q (q (w 0x740ce4eb99c36 0x3af61d3842a9d77 0x102a560c6751581 0x10f45de4ebf989a) (w 0x3b063a183750662 0xd240cd8031139d 0x39fc6f9416382c6 0x3b0e19889550e82)) (q (w 0x1c2c1468289061d 0xcac5b1840a9d8b 0x29e41d4858096c7 0x2c5c6ca818714de) (w 0x2cde59b87970f46 0x36f63a183311b79 0x2872763c5810a1d 0x3b265378197025e))) (q (q (w 0x109c765c3a91805 0xd245b54ecd891a 0x1c743b5846296d7 0x160c2fd894a8e3b) (w 0x3b461b984629d9f 0x31e2769cd4d084d 0xc0464f4c798946 0x3b5e7088b909dab)) (q (w 0x1c2276cce7f091a 0x196a3cdc79b1dae 0xdd47088b630b62 0x2d8c38d4ed78f46) (w 0x15fc14987990b72 0x1c3c07d8b910c3e 0x2e7a5b1ced70dbe 0x1dd42474b9f88ae)))))) (q (q (q (q (q (w 0x2d8e5b18dba9daf 0x12f41d084530ea9 0xfb425f84271bba 0x3b76195840a9db7) (w 0x3b7e0b08dc11299 0x3b86343865d1049 0x1f32771c2bf0f99 0x3b963ee87cb14f6)) (q (w 0x2052773cb851049 0xb84446885714e2 0x20141f188249dd3 0xafc7744eeb9036) (w 0xa0a774c5eb1dd6 0x204c411860305da 0x79c0b64eed90aa 0xc82777c199033a))) (q (q (w 0x2d04443885d0cfe 0x3bce52487dc9de3 0x1c62778cef1108d 0x12347754ef5874e) (w 0x10ac0618ee89def 0x66277cc3a7091a 0x1a1c5614efb8076 0xbd46bc4efd857e)) (q (w 0x1d9e3b384629af3 0x3bfe09e81b30e15 0x1e34780c61b1aed 0x3c0e22b871911aa) (w 0x5b2782c61b0c75 0x371c09e819b0362 0xafc57a4f079dde 0x3c26544881295eb)))) (q (q (q (w 0xdd4785c7031ddd 0x1d9a786c50b0752 0x3c023b3c7191e06 0xb4432d4f018546) (w 0x3c4631187dc9e1f 0x18842de4f139862 0x9e40af8e269e2b 0x10ac1d382d11c7e)) (q (w 0x225440a4f1787da 0x371c0cd4f199026 0x7d416f4f1b8332 0x3c7e00a8c4c9e3b) (w 0xb446eb850b04f1 0x1a547138771091e 0x142c4b44f21874e 0x3c9645288029e47))) (q (q (w 0x20043fc83e31005 0x2b841584f278fe2 0x1982794c1c315c3 0x73c2b14f2b8a16) (w 0x3bba797c2591e5b 0xea446a4f318a16 0xd1c46a4f339806 0x1c2e34f870a9e6b)) (q (w 0x123430b8e8306e9 0x14347774f378916 0x235438283ad0df6 0x3ce60cc819d03ce) (w 0x3cee153813704b1 0x197433084411d09 0x3cf634f8e859cfe 0x300c43081f51e65))))) (q (q (q (q (w 0xd343a68bc09e67 0x25c2de84d11783 0x375445c82d30d2e 0xdcc21380390cba) (w 0x218c1f684410f9a 0x33dc0064f3f865a 0x201409080891e83 0x37ca7a1c08d018a)) (q (w 0x201430182830592 0x109c1a3881f0752 0x2f240cb4f4587da 0x9c416b870d025e) (w 0x19646f985b10c3e 0x1a8c1ba83a91e8a 0x30c40d8f430d3e 0xcb41f684270072))) (q (q (w 0x48451d8f409793 0x3d1609781969e87 0x1c047428ba302da 0x1a0c4654e8596be) (w 0x3d0c09088131e8f 0x202c53888429e93 0xb4434b808d1e92 0xea41a38df30592)) (q (w 0x11440618bc90e3a 0xfb42138039070e 0xd325e4c32d10c6 0x1a8c3a48097165a) (w 0x185c1d483750eaa 0x3d1a596c0391806 0x1fe44008f498242 0x114479f8b2d1792)))) (q (q (q (w 0x218c213840d070e 0x2f261f6840f065a 0x1a7c3518b371d89 0x2cde26885bd012e) (w 0x7b4159c2b3061d 0x65c0b681b50362 0x13847778053042e 0x16f439087030d5e)) (q (w 0xd3404b87470e9e 0x2cde01c8b371c4e 0xaca762c387084e 0x8dc5d18197025e) (w 0x13440b085bd04da 0x31434f8e270e4e 0x109c01c87cd1d8a 0xfb41b9844108ae))) (q (q (w 0x29ba159c32d10c6 0x2c3c2c08d95030e 0x202c54a88489d8b 0x10341c3871c9e7f) (w 0x3d361f68f4b881e 0x3d3e29e83e506c5 0x22747a8ca770f95 0x227622880c30fba)) (q (w 0x3d4e09084a318f5 0x11447a48f5590ba 0x3d5e1f68bc9081a 0x19cc5c28c0d12a1) (w 0x211c42186230bf6 0x3d341a38f571092 0x2f241598451084e 0x3d361f6840d081e))))))) (q (q (q (q (q (q (w 0xd141a38f4f0ff9 0x1a8c0628f269eaf 0x3d343fc8f5706ea 0x109c01c83870652) (w 0x2f24159832d10c6 0x3d361f6840d081e 0xb8c0ae81f514dd 0x186c31a8ba3061e)) (q (w 0x1a8c04b85bd0f9a 0xd1c1ba87510e6a 0x215a7abc03909a2 0x3d6e1948f599e9e) (w 0xfb47ab8f4f0fad 0xcb41a283870652 0xd1c7a98f5a9eaf 0x3d5c06286a306ea))) (q (q (w 0xe41a2838708a2 0xcb443183ed084e 0x2f247a687d30566 0xace1f6840f081a) (w 0x2f2609480890105 0x211c15f86851585 0x136443180c31792 0x20044808f469e9b)) (q (w 0xc147a68f578ff2 0x4a444c87dc9e9b 0x115c59688998fa6 0x109c43182b31e9a) (w 0xcb4206838708a2 0x16f2159c3ed081e 0x11046ea834d0a0a 0x1da42318b2d86e6)))) (q (q (q (w 0x25c39c873d0e8a 0xe41c38c4d0662 0x15242d74f4d884e 0x188c6184f5b8aca) (w 0x386a7afc6751ebb 0x255400a801d1ce2 0x3d8622b8c030752 0x3d361f68f4d10c5)) (q (w 0xb243018f2b103d 0x55c11f827b0502 0x14dc5ed851c9e57 0x20141388161103e) (w 0x30c3f9881d1e56 0x55c1f68427068a 0x5b45968f3497b7 0x1c1437d87090e0e))) (q (q (w 0x38fc62a8660965b 0x2e8c3a68b2d05a2 0x79c5ed8b5f0422 0x5400e819d0332) (w 0xe41c38f4d0006 0x3d8443183ed084e 0xfb42138039070e 0x13c4444b2d90c6)) (q (w 0x11042de85091e36 0x1bdc1f6834712aa 0x2f6e1c383310e86 0x3146da889d1e4d) (w 0x3cfc1c38039189a 0xe1c62680c51e4e 0x244c3e5489d8072 0x3d7c3fd4c558fba))))) (q (q (q (q (w 0x3152795c8011006 0x8be22085bd045e 0x1b363aa86cd0191 0x1d5a62acf2b0ff1) (w 0x3c2e0cc85091e16 0x1c04795c6a10191 0x8bc36683471dde 0xe406183ed1e16)) (q (w 0x1d6a117c19902ae 0x11041a685bd0e9a 0x3d4c7ac46cd86e6 0x3cd629b8d249e17) (w 0x3c2c42088491086 0x55c11781611e17 0xc00a801d0332 0xca42288863113a))) (q (q (w 0xfb42138345070e 0x3b943f9422f965a 0x7b409e8196913b 0x2e8c18782e30362) (w 0x1bdc2de861b0c6a 0x1d0c3a0872b09a6 0xcc41a380970e72 0xe41c38955189a)) (q (w 0x235415187668e57 0x3c04382476788ae 0x3bbc37d87838f06 0x79c1088767068e) (w 0x5400e819d0332 0x22743958f01870e 0x115c01c80c307da 0x5844a98c4c8e57)))) (q (q (q (w 0x55c785489d9e3e 0x2274626801d0332 0x8bc39580c51e3e 0xe1c1948451165a) (w 0xe41a2840d081e 0xacc43183ed084e 0x1bdc2848f1a845f 0x25c22087430b7a)) (q (w 0xe1c62689550662 0x29d4409472b8072 0x1a3419382bf0fee 0x1a1446949538252) (w 0x254c4208847057e 0x740ce820b1eae 0x1144061872b12a7 0x109c1a3830510c6))) (q (q (w 0x14146ea472b87da 0x255404b84410b7a 0xd1c39580151e3e 0xfb42138039070e) (w 0x1bdc783472b90c6 0xcc439c87430df2 0x30c182895314eb 0x254e01c838708a2)) (q (w 0x1cac4a9804f05e1 0x218c1f684270186 0x386c1d48df28e57 0x664138826f0d9a) (w 0x227478f8c4d003a 0x1cac1c38039018a 0x1cae43183ed084e 0x212442e85c911c9)))))) (q (q (q (q (q (w 0x3c6411f8a7b0502 0x200c68087f091cb 0x1d0419848e591ca 0x371c596c6f512a7) (w 0x34060cd8199003a 0x22547748bdb1091 0x3c7c04b8db51e4e 0x23940ab8d01002a)) (q (w 0xe41c384510186 0x1a1c1934bdb860a 0x3a1c42e4d01857e 0x2122680c1291a02) (w 0x34066808847112a 0x200440184a3198d 0x6741058d010ff2 0x31478f8c4d003a))) (q (q (w 0xe1c228872b17b6 0x218c1f684270072 0x74738834c8e57 0xea43aa89550e92) (w 0xfb421380391806 0xc147724bdb90c6 0x35bc1924d018f92 0x4a43ee867f064e)) (q (w 0x11445ed88989adf 0x2f6e3958457070e 0x3141d48c031a01 0x2f6c00a8f1f12aa) (w 0x30c117872b08ae 0xe4206840f070e 0xacc43183ed084e 0xace3518f3c845f)))) (q (q (q (w 0xea425f830b1be5 0x2d7c10688d50742 0xd1c0ae88d48e57 0x345668a870897b7) (w 0x386c1d48df305a6 0x39cc395819b17b6 0x662738c7cd16be 0xb54138870d025e)) (q (w 0x366c1d48df305ae 0x39c406286a30d3e 0x218c1f684270072 0x8443954e7188a6) (w 0x390c67c80528e57 0x3b246cd8bdb0d5e 0x33e622984d1068e 0x14c35786ad1d09))) (q (q (w 0x12fc6f9811505a6 0x33e470d83a10752 0xe43e68b5f0e56 0x114c43183ed084e) (w 0x3d143844cf99ce2 0x1ec16b82d504e2 0xe841d484bf1be6 0x37bc35186991b36)) (q (w 0xe47388cf9018a 0xe1c43183ed084e 0x1e84762407b865a 0x33e610687511c36) (w 0x39c63ee8ba91ea1 0xa2c5ca4e859b6a 0x2cde3a88b370c42 0x3b9a5cac0c31d09))))) (q (q (q (q (w 0x13aa742c8231dc6 0xa4c13985b1030e 0x2e8c185830d046e 0xc3c14585bc9d0f) (w 0x9c413784e10e1a 0x3a1c0cd819d02b2 0x37bc743ce730ac6 0x2547428edb022a)) (q (w 0x1a6434f87970db2 0x11445ca80c50d46 0xfb42138039070e 0xcb422d845310c6) (w 0x2e043fe4b9580f6 0x1ed442f806907ce 0x2e061a2821719f2 0x2cdc42f8ed50ff9))) (q (q (w 0x2cde40188010fe2 0x25408a80531d0d 0x1e5c36c8edb0d52 0x1a8c34c86950d3e) (w 0x1fcc5c08b37018a 0xca4196807b172a 0xfb42138039070e 0x1ee22d845310c6)) (q (w 0x255436980030191 0x9c46f946d99b36 0x386c00e83a90332 0x31444e8f1f189a) (w 0xe1c36c4b378072 0x359c3a146d988a6 0x3aea53ac33114ea 0x45453a8b81802a)))) (q (q (q (w 0x1b6442f83a1097e 0x114c59b80390e56 0x218c1f68427070e 0x2a543ee472b8f9a) (w 0xd9a5cac7cb14eb 0x215c03483e70a6e 0x1f5267cc8510f8a 0x21526b3c6731eba)) (q (w 0x359c742c84f1e6a 0x66410b815719f2 0x3c7c626801d033a 0x11445ca80c5113a) (w 0xe41a283870652 0x220c2794cf988b6 0x217c3fe84d50a6e 0x3a1e40087fb0bce))) (q (q (w 0x386c36c80031139 0x1f3467c8e8712aa 0xe1c194807b0e56 0x218c1f684270072) (w 0x2a9a03dc45b08a6 0x15ec50e8ec9025e 0xb62395c4d10a16 0x1cac537866102ba)) (q (w 0x134404b85bd0c3e 0x366c70d87350d46 0x1cae229803907da 0xb243e58a710fad) (w 0x1cac42f83a91be6 0xc141f684270186 0x1c241058f448e57 0xb5416b8271063a)))))))) (q (q (q (q (q (q (q (w 0x12fc6f981130592 0x1a646cd83a10752 0x2d0439580c50d46 0x116c1f684270072) (w 0x1f72395c8630f92 0x1f2444ac7db112a 0xe1c228832d0e56 0x315a395c07b08b6)) (q (w 0x12fc6f981130592 0x217c1d083a91dda 0x2cdc18280c312aa 0x9ec3e54c57884e) (w 0xea42858e1a99f3 0x55c67c82c90cc2 0x315c00a801d0332 0xe459b80c31682))) (q (q (w 0x225259bc7c9084e 0x2cdc3e4845b08a2 0xfb4431807b0e56 0x8bc22d8453070e) (w 0x1ee1f6840d081e 0x147a117c8950f99 0x2e2413f417d82fa 0x6f2395c5c90c2a)) (q (w 0x9fc44ac2e505d6 0x2d642ad8b8a966f 0x11447a34b598c92 0x2e2e40d81211713) (w 0x6725bdc01116f5 0x384262bc0110032 0x3acc62b8211132a 0x198471b83a903e2)))) (q (q (q (w 0xfb42138e3f05a2 0x9c4798499596be 0x643a881990e02 0x218475983a90022) (w 0x208c22f84571806 0x109c01c807b1716 0x2e8a5c5c86307da 0x23c62b8cf99e56)) (q (w 0x2654743c6970072 0x1ec0478b8b16be 0x218c1f684270072 0x19ec263881a9717) (w 0x206c41281210946 0x8fc4894ebb88a2 0x3b263ee87cb1d8b 0x3b564098ec510b9))) (q (q (w 0x640cc81571d91 0x218c0618eb30022 0x3b9e04080529d93 0x1f4c3d9812118f1) (w 0x1f12774c7dd18f3 0x14f46924f079256 0x85c63c8f069a4b 0x11440548eb318ae)) (q (w 0x3aec63cc8630186 0x39c25c5c07b1716 0x39c60618ed50186 0x17643308a871085) (w 0x291c13086870b9e 0x2d0c3e5827102c2 0x109c1a285eb057e 0x300a523c15707da))))) (q (q (q (q (w 0x1f6c22f84571e1a 0x4400c81990072 0x109c124807b1d66 0x1f6a543c86307da) (w 0x291c543827110c2 0x3acc00880190332 0x218c03d84090152 0x1a5a523c2491716)) (q (w 0x2e2e2138a878072 0x2e2a76ac1611c4d 0x75a5c5c86307da 0x2d0c40581290d0e) (w 0x83e10787089e0f 0x32f4076814b00e1 0x984121825d023e 0x3ac2785c5eb057e))) (q (q (w 0x218c20584270036 0x3c3603d8eb187da 0x962523ca470492 0x270a78cc12d054e) (w 0x95c12c819d060e 0x3972795c015003a 0x3cac1594e5d815a 0xace2078f19070e)) (q (w 0x1c245d182a71935 0x3a1a795c6990d3e 0x3a1e5af808f0072 0x3a1a798c01b1c4d) (w 0x291c03d87f3132a 0x265643183ed084e 0x3a1e09681c304b1 0x19741d4861d06e9)))) (q (q (q (w 0x33ec40e4f358cc2 0x18741d4871c9e7b 0x39fa7a2c65d0cc2 0x3cf44a9cf4512a6) (w 0x954099812d053e 0x109c5c5823504ae 0x103c1c384510c5e 0x313279ec3ed081a)) (q (w 0x3144668f458266 0xe1c43184270072 0x3d1e1f6840d081e 0x8d412b813312a5) (w 0x3cf440d8f190566 0x218c21380391e8e 0x103420783870c5e 0xa7c67d4f3d87da))) (q (q (w 0xacc12c881b103a 0x3cf40018131065a 0xe4206840f08a2 0x3cf643183ed084e) (w 0x2d7c4b681591e55 0xfb421380390f9a 0x265405580ad10c6 0x265479e8e5d1e57)) (q (w 0x218c1f684270072 0x3d361d4857e9e7b 0x187c139866302c2 0x198e0da82d5046e) (w 0xd8e1f2854906c5 0x1ec18289011c29 0x1e7270aca471e7a 0x3d1a797c1331e5e)))))) (q (q (q (q (q (w 0x20327a3c8cd0262 0x1a1c0948cfb142e 0x4cc7a8c29f142f 0x2e2c11a825704aa) (w 0x3d4e1f6840d08a2 0x4c41968f5104b1 0x1034228840f1ea6 0x3b27a8cf4707da)) (q (w 0x2c5c6ca4f538252 0x3d4c0278eef033a 0x1ea27a9c7970656 0x2b6e20587a715b6) (w 0x18bc1f681331ea6 0x30cc4064f538d0e 0xca409483631eaf 0x172459b4f59868a))) (q (q (w 0x1f2c2b28c31123a 0x1a1c7ab8a170582 0x3d6420584510252 0x2b434a86fb1ea6) (w 0xe40548d2f0156 0x218c06183ed084e 0x2046f74a179ea2 0x7347a9c19d166f)) (q (w 0xb5432f4f578386 0xea41d58f570562 0x1a643918d4d1c4e 0x4cc6d182530cbf) (w 0x94a7acc2310c5e 0x1c24039812d1eae 0x389c70e82d705aa 0x1d0c198836f0702)))) (q (q (q (w 0x2b434c86bd1a5e 0x13f27afc2310156 0x197a7b0c231025a 0xac40e1819702c2) (w 0x3d847b1c2530cbf 0x8c408d8f590cc6 0x1e8c3728723142e 0x2ac69786990e9e)) (q (w 0x109c01c8f51015a 0xc14317886307da 0x2e2a50bce151e7a 0x4cc1968257046a) (w 0x30ca7a8c3ed081e 0x3d964058f59823e 0x4cc7b04f679e8e 0x198c08d8f631ec3))) (q (q (w 0x1b943918f650462 0x34bc34c874f0f46 0x285c7b380ad0156 0x18bc79e83051c2a) (w 0x218c1f684270072 0x26540948d90942f 0x30c523807b0ff2 0x254c411499590c6)) (q (w 0x10342078387084e 0xa94799495387da 0x9544a98a4788ae 0x4cc0968b8b046a) (w 0x103c1c384270262 0x3cca4a9c3ed081a 0xacc4118457055a 0x95c12c82350466))))) (q (q (q (q (w 0x218c213803912a6 0xfb4206840f070e 0x66c02780f492a7 0xc7413d820b02ae) (w 0xc14409888705da 0x95414f8a471c2b 0x109c43180c3046a 0xfb4206840f070e)) (q (w 0x300c1584a4792a6 0x1bf438f8eef0a16 0x79c74387090d3a 0x9640cc819d0466) (w 0xe4098801504ae 0xfb42078863084e 0x95c0968a469e67 0xc147998b8b046a))) (q (q (w 0x109c01c8e5d12a6 0x3d1a4a9c86307da 0x265450b89531e56 0xab416b8708948f) (w 0x46c32f4f2b90c2 0x94c7958a47060a 0x1b9439186631ec2 0x34bc34c874f0f46)) (q (w 0x8c40628f47015a 0xe450b899512a6 0x197e1f68863084e 0x1c6c37f885f1ddd) (w 0x3bba4a9c6cb0d9e 0x1c245ed89958dfa 0x254c0644a178332 0x642058acf08b2)))) (q (q (q (w 0xe475980110036 0x218c04783ed084e 0x19841d4894092a7 0x2b3c138816108b2) (w 0x6462b81990816 0x254c75980110036 0xfb4213886300f6 0x217c4aa49418cbe)) (q (w 0x187c143865c92a7 0x11642298e1a948f 0xea476187249e7b 0x9544a98a471e7a) (w 0x4c40968b8b046a 0x103c43184270072 0x116c7a8845908a6 0x2e2a761c3ed081a))) (q (q (w 0x95c11a82b31e66 0x109c01c840d1d86 0xe472e886307da 0xace43183ed084e) (w 0x9c415881c3032d 0x5647a64b8b85a2 0x2e2c70e895b0cc2 0x198c7b082531e56)) (q (w 0x34bc34c87a30e46 0x8c40628f47015a 0x109c01c89410566 0xace32f886307da) (w 0x14cc2c184d51a41 0x21041f188508cbf 0x4c434b4663901a 0x33e40ce49418072))))))) (q (q (q (q (q (q (w 0x95c1198a87002a 0x3d124a0c0391282 0x158a5c5c3870262 0x31343ce8e430c6e) (w 0x103c1c386a30f2e 0xfb42138039081a 0x95c2dc825910c6 0x1c7c22b82b099f3)) (q (w 0x3a1c0f3869d142e 0x33e400a8199033a 0x2e2c12b82590466 0x103420783871282) (w 0x218c1f684270072 0x198c2f38a729717 0x11042de84cf0652 0xd8c4274a7387da))) (q (q (w 0xd141948a73108e 0x29ce15481330256 0x118c3b5873f0661 0xaa45398cf9870e) (w 0x115c3924a738266 0xd1c2694725870e 0x16f419889550e72 0x3b0e1c38cf90c6a)) (q (w 0x66c02983cb0101 0x21247708a808103 0x179c27d888d0ae6 0x208a2b9ceeb0cc6) (w 0x20410585731c2a 0x1d7c039806d0236 0x1ae435786b70dd6 0x142439c87430e7a)))) (q (q (q (w 0xa1c26786cd0662 0x115c39285bd036a 0xfb476183730882 0xa7c1c3832908a2) (w 0x4ac099812d14e6 0xc11a825704aa 0x103420780c31716 0x218c1f684270072)) (q (w 0x1ea22b9c2b300f6 0x17fc14246b79e5a 0x209464e88488d73 0x117c22b87548d9b) (w 0x83e109820e8e4b 0x84e2b2854909ed 0x83c0f38def0331 0x39b239ec6990e12))) (q (q (w 0xd8c40e475f854a 0xdbc7684a739036 0x327603e82189717 0x2cdc0cd4e158796) (w 0x23cc39e8196966f 0x16f428481969cdb 0xab4158877f0386 0x3b4634c87231cda)) (q (w 0x1ea471386371715 0x2b420487a712ba 0x15ca770cd2f0ede 0xfb421380391cba) (w 0x23c34b4f2b90c6 0xfb421380391e5b 0x24ac3da4f3390c6 0x3ccc62b82171d92))))) (q (q (q (q (w 0x15cc06180a90566 0x3272764cf2b10c6 0x340475d4f458322 0xacc799801b0816) (w 0x218c1f680c30ae6 0x1c222b9cec91e56 0x3b260cb8d0182b2 0x103420783871899)) (q (w 0x346e0b08d1a9e57 0x3afe1b78b8b1d7d 0x1106220828b0efd 0x2332799c159032d) (w 0x3caa7a3c0ad0262 0x3d367a383ed1b32 0xa9c1508ba31d91 0x3afa7a8c23104a6))) (q (q (w 0x20275fc6a30ede 0xe0c59b408180da 0x7bc040c081071e 0x1a6435986a30eca) (w 0x2027b1c6950d52 0x1a8c3b28f6300e6 0x1aa434c86bd0d66 0x20671381610d2a)) (q (w 0x327270ac06d1c29 0x1cc70a838f0706 0x1d940408db10322 0x1c4c35e86b30d46) (w 0x1b9408d8e2702c2 0x7cc03940818d32 0x2cdc6d88f448323 0x102c62683810716)))) (q (q (q (w 0x4b468d811b0102 0x58438986e50462 0x3afc7138e1d0322 0x20634c86bd07da) (w 0x6460e18daf0e79 0x584040819704a6 0xfb41188ebf1c4e 0x3d4c0c68c9c8103)) (q (w 0xe2e0da8daf03e7 0xeac7ab806d0562 0x389c6a6811b0656 0x368c1298f510816) (w 0x8c404081331dc2 0x1a8c3a7869f07da 0x1c8c38986e50d66 0xb3c38440818d32))) (q (q (w 0x85c2de830f0522 0x37e468d81190eb6 0x8c47a882a9025a 0x340459b438f8dca) (w 0xeac2de806d0c36 0x389c6a6875b06de 0x1acc351874f0d3e 0xe2432046bd8d32)) (q (w 0x1c946df840b1a03 0x7a43844f638d32 0x61c30d895b1ecb 0xd1c3ad86bd0b7a) (w 0x8c409682511ec6 0x3d9e34f869907da 0xab439e8e6d0d79 0x46c7b38253054a)))))) (q (q (q (q (q (w 0x1a7c1f68231071e 0x3d4a35ec6990dca 0xa9408d83ab0e7a 0x35247138d4d00da) (w 0x368c60e82531ea2 0x20435e81331dc2 0x1d3c35986e51e9a 0x3d1c35186990d3e)) (q (w 0x20606380c50462 0x214442584a3152d 0x9bc0fb87088d7b 0x16f2770c23704da) (w 0x211a7b3c2730522 0x3c2e40d87f91e16 0x1ea7b4c9af04e5 0xfb421380811d66))) (q (q (w 0x3aea7b5c57310c6 0x102c2288c791132 0x20403d8f6b0036 0xfb42b98863084e) (w 0x3d7440e40818566 0x134c3be45739046 0x1ce439f82a10612 0xea41988255097e)) (q (w 0xc11a885f0742 0x109c01c89410db2 0x1164229886307da 0x3147a6473f8812) (w 0x109c431873f0072 0x394a39fc40907da 0x1d6a3becc4d1e3e 0xac414585bd12a6)))) (q (q (q (w 0x1d0c3a0812d0e52 0x8d4198825504ae 0x79c50b48998006 0x3a1c12b81990466) (w 0x3c7c3be81311e8e 0x102439f8899189a 0x218c1f684270072 0xc3a39fc45908a6)) (q (w 0x3d440cd825104e2 0x3b6c08a86971bde 0x23c056869f0d32 0x218c1f684270072) (w 0x94c74b86968efb 0x3b6c11982a10616 0x2b434f86991746 0xfb42138039011e))) (q (q (w 0x1cfc20788630efa 0x45c25f477d87da 0x256c036818900fe 0x110414881b304a6) (w 0x3cb411885bd0efe 0x217c1d083ab0eb6 0x1a6437286b30d3e 0x6262138039011e)) (q (w 0x1dfc22082911d41 0x1d6c79682310b7a 0x1df46cd885f0312 0x23c0568d2f0d3e) (w 0x114c22c873f081e 0x218c1f684270072 0x31341c084b88313 0x1034205808f015a))))) (q (q (q (q (w 0xfb421380390312 0x626159808110c6 0x34bc1d083811b79 0x103420584b9015a) (w 0x109c01c818908b6 0x62604083ed10c6 0x200c3fd8cfd1001 0x1df66b387dc8e7f)) (q (w 0x5843be8e8510b9 0x55c1a2873f1ce2 0x4400c8199084e 0xacc1f688631d66) (w 0x1ec040845b08a2 0x15cc412477d8312 0x15ce5b0873f11ce 0x6263be81891e19))) (q (q (w 0x20523becee50f91 0x3cba44cc8031686 0xcb411a86a30f2e 0x95c22c845b1283) (w 0x254e099840d081e 0x1a7c34c8f510d2d 0x218c1f684270072 0x102435b87a69687)) (q (w 0x254c697879708b2 0xfb421388630072 0x31e669287d68d6f 0x359e0cb8daf041d) (w 0x359c0ab8c790fb9 0x94c6a684bb022e 0xacc54382311b46 0x1b94697874f068a)))) (q (q (q (w 0x2b40558b430d32 0x109c431803912a6 0xfb404086b70266 0xa945cf42b38312) (w 0xe846a68e6d06ea 0x307455d84b90abe 0x2ac3a782b308b6 0xe44a980ad1a5e)) (q (w 0xfb40998863084e 0x12fa159c1890102 0x25414982b5061a 0x1be4394816d04e2) (w 0xe843c687970daa 0xe45878b1716b6 0x16c426881c503ce 0x39d458981990b72))) (q (q (w 0x3acc00880191d6e 0x624040845308b2 0x109c43182b300f6 0x353425c418987da) (w 0x1ec0c48eb0856b 0x116c75841898566 0xacc03d80810312 0x20644c885c80f7)) (q (w 0x33f40c4cb1d1019 0x1ae402181808567 0x19ac2ea858b0b06 0x299225dc5ff0cd2) (w 0x1594469829f13d2 0x11fc22882b28d6f 0x252c14a88d68d73 0x13cc0ed85cb1522)))))))))) (q (q (q (q (q (w 0x15942f385490426 0x1be6339862314a2 0x102c0c4832908fe 0x62623f83ed0d72) (w 0x35418084bb0221 0x1ec0c487da8977 0x1db45c546b98fba 0x158c5868795090a)) (q (w 0x1e742218f1916a6 0x226609983ed081a 0x31c246bcb1b1015 0x27a646b89538242) (w 0x27a2586c0351df5 0x203a4f4c67308fe 0x1a6473b8b1b1d9e 0x19cc56d832b1c1e))) (q (q (w 0x2b44f4847f07da 0xc40cc49e98156 0x22644f487da95b7 0xdc56d489980f6) (w 0x1f7256dcb0d0856 0x46235cc6b91132 0x39fc1878311042e 0x31c244cc12d04a2)) (q (w 0x1f4c586c1210d06 0x2d0e312837c961f 0x1ec243847f161d 0x4846c84c798d72) (w 0x31e440980d5108e 0x122c24383ed1e96 0x1ae635c807b091a 0x31e61ba8b531db9)))) (q (q (q (w 0x208c409811f0975 0x2d843ee81891acf 0x1a1440d418988fe 0xf545a14da38d06) (w 0x2c3c3ed4b4387c2 0x62623f8189090e 0x103c12b8b531281 0x359a4a0c133081a)) (q (w 0x11fc5b087dd13d2 0x6240998adb1282 0x27a61f6807b0d72 0x27a4245848d18f1) (w 0x4cc56d89411a5e 0x1ec1f686b90312 0x1ae646b88488313 0x206a343c6871091))) (q (q (w 0x209246bc6770cea 0x1a8a343c8d70d0e 0x95c1968d23046a 0x4cc206840f0f3a) (w 0x25061d38e3491af 0x95c46b832d046a 0x235e09983ed081e 0x26a4f4c2331cd9)) (q (w 0x12144aa409b818a 0x110c1c38cf9161f 0xfb47a3840d081e 0x1dec75f848e98f3) (w 0x16f444c844519f3 0x3d440968d1b0eae 0x1b8434c869f1a5e 0x352c63c80ab0d22))))) (q (q (q (w 0x22667a383ed0462 0x16026b3ced504ed 0x58470e851303ea 0xdcc1b88ec09b7b) (w 0x16f4148877e9bdf 0x8c44ad85130eae 0x34bc6f78cf88523 0xa4a71ac3ed0156)) (q (w 0x94427e82d50c3e 0x144a27ec231025a 0x195e0b08e1d0cae 0xac40d880731ead) (w 0x195c3ab85bd0516 0xe0427e82530563 0x122c24680fb06ea 0x8c408d8e351ebe))) (q (q (w 0x1c7c3708d2f07da 0x1aec00386db0d22 0x33e232bc0ab0d2a 0x33e60558d2f07da) (w 0x9d40b086551b4d 0x10941584da784ee 0x3ec27e82531b4e 0x2e2c1c18cf90236)) (q (w 0x195c205843d08c6 0x1b84697876f1132 0x1c36d86910e3e 0x31e405586950d76) (w 0x8c46a58f4700f6 0x7dc18907da 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,116560313360519),(15,62871669684270893737582734),(19,66800826099900788803485832),(32,122060220211335),(38,59848580340445931772117127),(43,127556637565063),(46,1040456870329131143),(48,959381083127947397),(56,9799016580),(60,67102983767830900373586054),(61,50779349004306307181355049),(64,76773910655343426886090804),(65,99516540960900),(68,12148015237),(74,155037179535383),(77,26297162090371741957390355),(83,118209647952019),(113,14429642884),(125,27916303229887011406265732749775511593),(126,155037179830299),(129,119859586490514),(177,31435871731119442756968455),(190,74357498236005667501957255),(196,3407751859117066763501077770182697),(200,17281201308377944275131632634707361796),(207,117110941851817),(210,110016824845891427021455428),(219,220455974060076),(221,9003038032051945513128),(235,9445872482560035258516),(236,77380587606836832189685934),(247,30239925592079),(249,1863592407040327320802473164888560019342452231946153017348),(260,131401304367238),(263,1783457341564592145),(265,139103590449316),(266,1967626491485306608785084436037664),(269,106115355779241),(279,990891432280555584),(286,15089697890763104739346),(302,103366241058964),(307,9445881522748464226476),(317,104465886920854),(318,1107989974220185766),(321,1107989974220185750),(327,30829748429675369062522886),(328,4549523543418440531103224419810784822532939814),(345,9408979010358151512118),(346,98531217871284161563123718),(355,1148555906575147156),(366,1432213955031851062),(368,106115690905654),(371,12953575596),(372,140200686117036),(376,12953239688),(377,69825297276990),(380,140200551833772),(407,3099395315889445421062),(417,125359158239381),(433,125909182496964),(442,224306412503116),(444,138553499295956),(453,15266548998474361579289868424012430600009929339460535109861380),(455,302344864238084695661921659899303082341692455551811588),(456,127557107761288),(459,1121517267924459668),(460,8744801651410431770822),(472,69824827482127),(475,1153051262549876912),(484,563003284902903825),(491,123709689569425),(497,140204712927415),(524,120960574849172),(528,34088551882774),(536,122060220711062),(539,123709488226454),(540,9408852905719624155286),(544,15053110685878018875453),(545,52232909922324),(549,74357940935342691024781490),(560,3542193746401240399948),(571,4021840609816753848364),(574,2040001),(591,9445881522749001441487),(605,9445881505702342885536),(617,213861857525859),(623,37782953708079925550268453),(635,1062977070777794724),(650,9187550532977523703905),(654,1071984270166769830),(656,563007134804648013),(666,1121527164602982497),(696,76473561146694288360972484),(697,626473225859263247584059719732),(773,1153058410180968631),(774,16980582615),(776,17181909224),(777,4649007398023202455628),(784,14905536733288342437946),(804,1153060608667254972),(806,140202162692231),(815,140203236565190),(817,9335079391288017813558),(821,1153061708313116862),(822,113260906021007),(823,631423777755100336306609701014),(835,1157564200911634496),(840,213856219611140),(841,1157563659410440256),(842,216055242866692),(843,243207025469734916),(844,218254266122244),(845,414377898519330836),(846,213858904293420),(847,222652312633348),(848,3318039),(849,224851335888900),(850,959366236768223379),(853,3252489),(854,3318025),(855,3350793),(858,3285261),(859,77380587539282838314983444),(860,77380587516765934992490550),(862,77379665184038361351635044),(863,3350799),(865,3252501),(867,3318037),(868,3350805),(870,9371621610760874754112),(872,1143996227424780340),(873,3350807),(874,3186971),(875,3219739),(876,2028481148843450010019422204518406),(878,3318043),(879,3350811),(884,3318049),(885,3350817),(887,3219749),(888,3252517),(889,3285285),(891,3350821),(892,1148557008570138820),(894,3252519),(895,3285287),(897,3350823),(898,216057927548972),(899,14646976032994075500562),(900,217707194990636),(901,17531416866987303042596868),(902,222105241501740),(903,224854020571180),(906,3285297),(907,14351828127814722674706),(908,213861052039244),(909,216060075294796),(910,4575224926977527496780),(912,3219773),(914,1783494178157273166),(916,3350845),(917,9261089781600605954142),(922,3350847),(923,77380587534764394274947232),(925,3219781),(926,2109514214635295616627473402347524),(927,8117378109642684268596),(928,3318085),(930,3187015),(932,3252551),(933,3285319),(934,3318087),(936,222657145061452),(937,218259904036963),(938,217709342736460),(939,224307217989731),(940,216060880781411),(941,222108194734179),(943,68723436593188),(944,3285329),(945,3318097),(947,20771215912812273885561248038315737132),(950,3318109),(955,3318111),(956,1040435979809554582),(958,675609217633534004),(959,15053110685878018850874),(960,14499708363666732302394),(961,118781573913557492344143916),(962,3285359),(967,77682671420237203461447816),(969,3285357),(973,980486898272281048092235907116),(974,3984965149811403989012),(975,604183958513249628683049336892),(978,69218862368708617372147772),(979,3984965149812410720297),(980,3837377668281373466665),(981,15503990919),(982,138542827675701),(983,18135842856281024290144260),(984,125908377272456),(1018,9445746397715198877729),(1019,106115557138606),(1071,463924093772251215),(1072,69827377741886),(1073,51682885672982),(1074,563009333223923780),(1075,8523332619641111781512),(1076,3837386676579804168214),(1077,1071984270166614182),(1078,1153061708313116883),(1079,67624126308374),(1080,123710025089228),(1081,51682885394454),(1082,9445881522748330311893),(1083,50583374045204),(1084,1148541614467727510),(1085,17114521810),(1086,1237124),(1087,135802303979668),(1088,117112082702469),(1089,1067452076055625780),(1090,1067469668241670228),(1091,1134995625105686592),(1092,15100723336),(1093,495453140528439366),(1094,9408979022452780179644),(1095,120960574963893),(1096,51682885673030),(1097,140752589668572),(1098,106115691372716),(1099,9408852909568585900192),(1101,123705125666952),(1102,2109625644653816218670690182774790),(1103,140200551858348),(1104,140200014823574),(1105,17181909161),(1106,140200014921878),(1107,9335151507164830122180),(1108,9003074083391570215081),(1109,127008023134358),(1110,135256373731543),(1111,69826371108947),(1112,136905708437673),(1113,1099002018432434381),(1114,9445881522748867313852),(1115,15101255815),(1116,572024229194113079),(1117,8412724170455587283040),(1118,32989040255012),(1119,2097401),(1120,9999908916),(1121,387322213545590788),(1122,127005338443912),(1123,120960574922900),(1124,1153027620096778400),(1125,140752589652128),(1126,30240126828564),(1127,136905640345652),(1128,136905574121655),(1129,1153060608197492924),(1130,3320765255823988736044),(1131,17282012703808779903450896921719373830),(1132,1148557009240989885),(1133,140754200461495),(1134,1098995419684708499),(1135,1153027620231151785),(1136,118210855846020),(1137,9445881513402212679855),(1138,4462608007834487754805459173163060),(1139,9445872513898734166197),(1140,140754602696880),(1141,1121523864993710215),(1142,1148522370866495638),(1143,855784545856962695),(1144,73752887527039391577047177),(1145,31131979875570177766735876),(1146,105007722922016),(1147,1098981675453816980),(1148,105015844151461),(1149,1153060607593390268),(1150,8523292078996316143748),(1151,855784546259771542),(1152,810736450055700532),(1153,1153060607592603709),(1154,47834460618772),(1155,1013428127349784711),(1156,123709488152726),(1157,69825498669118),(1158,1139534415481462938),(1159,7010483406423381401742),(1160,9445872507302470000816),(1161,1148518522240155798),(1162,46733808001044),(1163,17114603728),(1164,127005405552775),(1165,9445746390018014355616),(1166,1153060608667254963),(1167,8560158544446727987336),(1168,4685909891719199383574),(1169,968374537145335958),(1170,12282159236),(1171,106114214838408),(1172,32989040254996),(1173,10067542161),(1174,10738647185),(1175,69827377725500),(1176,571992890495352870),(1177,572025878327337013),(1178,127557107744904),(1179,127557644689544),(1180,68725651243059),(1181,105007051849766),(1182,572010484829143110),(1183,16980582631),(1184,235234904626420712562334154756),(1185,4095636601008770613294),(1186,140204444647656),(1187,572008834085085206),(1188,38387195238940657437827113),(1189,9445881522749001547998),(1190,3320765255821304053764),(1191,2140029502323630850052),(1192,139100905971886),(1193,17181712606),(1194,3689754181594427990020),(1195,554002134774620196),(1196,572010484829167686),(1197,34088551882790),(1198,3837386693623106936873),(1199,15369773189),(1200,81919790981188),(1201,68725181653069),(1202,9076897063191639670932),(1203,604186074354943536038968729682),(1204,3837377660034230853670),(1205,9408695262137929769110),(1206,571992890495377446),(1207,77380034150464824210858076),(1208,896286151345365074),(1209,69822679752751),(1210,572025878663045180),(1211,752170961121763378),(1212,76171329511625752231428244),(1213,9445881521099734106327),(1214,77380034150470326601253037),(1215,1153052362061512877),(1216,77380550686333686760734924),(1217,140204578291884),(1218,135254628819094),(1219,114905475416096),(1220,69827377856604),(1221,7821982504282990583861),(1222,4686035998007666155573),(1223,118210453495989),(1224,77380550686333686760472748),(1225,8191322751502737924134),(1226,982955827027280926587477884934),(1227,563017029805252677),(1228,9076653868811292082326),(1229,8560329705973257527465),(1230,1098981675453816996),(1231,1040433780048076967),(1232,105011884277870),(1233,81919790981202),(1234,9003042535651304448173),(1235,67623992074260),(1236,130300517253180),(1237,4058752127206357917734),(1238,563009333223923732),(1239,68726725247027),(1240,4612172464368527114300),(1241,936841641964216462),(1242,68725651431484),(1243,563000536661000252),(1244,1108007568553975958),(1245,9335151507164830122148),(1246,382843355278901268),(1247,1098977826827509908),(1248,9335097462319832473764),(1249,69825297104947),(1250,609126650398519927660924878935),(1251,1148553160883396798),(1252,122602056810528),(1253,108308070047826),(1254,9445881522749001547966),(1255,47834460635158),(1256,38387896237737305700835372),(1257,30240126844950),(1258,8560320698775009263749),(1259,572010485164728352),(1260,1121531010141839510),(1261,563000534983155732),(1262,98410317651988),(1263,1107989974219931699),(1264,1148553160883421371),(1265,292766963879641105),(1266,100616052572296),(1267,136905708339413),(1268,17282053164630142061751699875391651844),(1269,140204444541154),(1270,1228945),(1271,563017030140862524),(1272,2040033),(1273,11342708884),(1274,109411541114962),(1275,136905708339381),(1276,1013430876867526816),(1277,120960573808661),(1278,8302025743298712887456),(1279,486445941139071012),(1280,88515048620092),(1281,633901773121805018082743582889),(1282,1153052362061488304),(1283,16712122612),(1284,140754200477925),(1285,9445804950009323200717),(1286,1153027619761283232),(1287,1121530463204942039),(1288,1148549312122667180),(1289,127008694296791),(1290,118210789040275),(1291,9500764294615695641006561732046626002703617163270),(1292,1153027619627049120),(1293,1107994922022486151),(1294,38387490413869084560539692),(1295,3837386685925653004295),(1296,127558449922184),(1297,17181909223),(1298,136905708437735),(1299,1098977826827403397),(1300,16712007905),(1301,1153027619761332384),(1302,1153045214430601376),(1303,9445872513900344090685),(1304,1121524412534521910),(1305,140750441906336),(1306,1153045214564835488),(1307,9076838540034976899143),(1308,105011884302430),(1309,10738647173),(1310,1121517267790217349),(1311,136904567349431),(1312,16711999717),(1313,16711999713),(1314,9445602264932722991264),(1315,69825297096763),(1316,1148524020133937318),(1317,4949452701291341344343972727504932),(1318,103366240837765),(1319,9076843046387409870919),(1320,1153060609606852796),(1321,117111143178419),(1322,9445881518900173889726),(1323,140200686035104),(1324,124807187701924),(1325,1153061709118496990),(1326,124806717800596),(1327,9445795929613512597664),(1328,127008962699430),(1329,1040432131183132807),(1330,77380587570812985120686244),(1331,125906229543045),(1332,1108016912255041711),(1333,1107986125795221654),(1334,9335183005420965167254),(1335,495453140528439334),(1336,1040435979809628310),(1337,7305793464275774996544),(1338,12282404990),(1339,1148518522441531542),(1340,544992186539229222),(1341,1148524020133961878),(1342,140203236270257),(1343,127008694124680),(1344,1153045212618424492),(1345,139101174472878),(1346,9076870068535266418886),(1347,319785261900906500),(1348,106115154362518),(1349,12282232980),(1350,69827377872958),(1351,127008693616775),(1352,9445881518899099844780),(1353,9445881521099733975103),(1354,17114259637),(1355,1153061707843354796),(1356,9445881518899099713708),(1357,140202833862860),(1358,77380587633871627382128813),(1359,1148557008100319413),(1360,1148518522240204950),(1361,14295408774),(1362,123708347064456),(1363,2109620692289712716710386317246500),(1364,9445881513402213130416),(1365,9445881513402145570985),(1366,100615448576132),(1367,959366238378991749),(1368,98964435640381),(1369,140202833838287),(1370,990909028157669508),(1371,9003002017000365129797),(1372,1098981675319574661),(1373,4612172464368527310884),(1374,3136320334185749331972),(1375,382843355748802580),(1376,9408979023552627589310),(1377,77380587534779238151790760),(1378,869298093987987519),(1379,495452590638030889),(1380,490942942623146004),(1381,34088551628819),(1382,4501496501875354673202),(1383,53332421550148),(1384,572010485097603104),(1385,5963285945831363328468749115490310),(1386,140204712845502),(1387,1153061709319692478),(1388,8560316187477793742984),(1389,3837314625581896466439),(1390,1148540514956067020),(1391,9445872510600199241915),(1392,4575080794195117850668),(1393,4575067281746565644332),(1394,140204712845505),(1395,1026918033095172228),(1396,3837386691973973729321),(1397,139102516822221),(1398,247725470047715335),(1399,9408979023552426025150),(1400,68010268644528307246350356),(1401,1148524020469465248),(1402,9334921796642577711264),(1403,14899929223),(1404,14314961665113761153068),(1405,175375997321260),(1406,4648867771589467684908),(1407,4648867771589669011500),(1408,549493036112371767),(1409,118211393142934),(1410,68725651243067),(1411,9408965508355497582782),(1412,69827176046639),(1413,69825296998447),(1414,16980386014),(1415,247617327813488455542446268420),(1416,2361444477154332344336),(1417,3984965149810598518789),(1418,405368501919383568),(1419,1639378441399271473),(1420,1148557009711120606),(1421,1153061709319749815),(1422,140204712902839),(1423,1148557008100319422),(1424,19042574141505591390339090),(1425,1148539963723669685),(1426,3837386676580274069545),(1427,30239858483222),(1428,247725470584791078),(1429,982961267046021349965711179794),(1430,1319609671501783044),(1431,68725651152941),(1432,68725651284027),(1433,1004420927289540672),(1434,468430992672219143),(1435,141570757892725433503970415326413419757572),(1436,77380661429843023692267622),(1437,486445941273698340),(1438,11510708177673530382704159784512483238466725920772),(1439,3837386691975785865248),(1440,106115557138556),(1441,139105067081937),(1442,77379185420048368298098742),(1443,1135029716073300092),(1444,11732696752056584101934),(1445,9445881511203122577584),(1446,486445941273698372),(1447,1139516820879220900),(1448,184724061036560),(1449,468429892825489444),(1450,968378385771675814),(1451,1121518367436087446),(1452,5192923322692562900758818080989252),(1453,37480722140567033904218156),(1454,69825297104955),(1455,69825297129531),(1456,141295700901952),(1457,5223173977608334417053136836360970976406827531616642388033554),(1458,1153061707843354814),(1459,1071984270166999255),(1460,140203236540631),(1461,4464575992130507022343),(1462,1044943978355630216),(1463,572024229395554336),(1464,563007134804353069),(1465,1004420926618452022),(1466,2535558722513438571090238933188645),(1467,108312969494662),(1468,77380587620352029118341288),(1469,468396903785209861),(1470,1148555359436914878),(1471,127008023158934),(1472,468412297619251205),(1473,1148557009576755388),(1474,1148557007965880501),(1475,122604070346814),(1476,139103321718877),(1477,1567320846489067599),(1478,9445795929612170174575),(1479,572024229395554366),(1480,69826370846779),(1481,76171329655755785862004884),(1482,12147736630),(1483,572025878461554743),(1484,698235057715145910666859528210),(1485,1035953266741813289),(1486,1837529677708247086),(1487,68725584339004),(1488,1148553160413692070),(1489,1819489987478298665),(1490,571992890025566240),(1491,9076843046387410460847),(1492,140204712566957),(1493,1153027620096893104),(1494,787367948547166693104191651872),(1495,4648863265240792809516),(1496,1148544913472413846),(1497,103912372674652),(1498,9408947493957323702462),(1499,118211594346631),(1500,1148557008100057269),(1501,314465183056012789434441646124),(1502,50583642480708),(1503,1148553159809441964),(1504,4095636594411230838790),(1505,563017029805285453),(1506,463926292258414633),(1507,140203236368577),(1508,123708011618454),(1509,127008023117960),(1510,1786065),(1511,1153060608197230779),(1512,9445872513896452366510),(1513,633902378211985201893505482950),(1514,9445881518899099721900),(1515,1824027674583752780),(1516,572024777003687974),(1517,2089311044680134223620899460161575),(1518,563003286044188704),(1519,14967038156),(1520,140202162446514),(1521,12953534641),(1522,9076798001593969074199),(1523,9297978721614351212598),(1524,119861197504711),(1525,118211795656837),(1526,68726725247067),(1527,127008492937366),(1528,8560316187477793636484),(1529,9187519004480523124904),(1530,127557309087877),(1531,8560316187478465282246),(1532,3837386668332997222436),(1533,936857587298787463),(1534,112713230590085),(1535,122060220588167),(1536,1040453574142902404),(1537,69827377872990),(1538,140202162446517),(1539,77380661402830224840327313),(1540,9408974512256620175567),(1541,1153061709319676109),(1542,1153061709118619823),(1543,604181540181999570305777287332),(1544,562985690770808864),(1545,4021863141561068068946),(1546,1468220762757849127),(1547,4021840609817492029444),(1548,269901155104287026273338302525),(1549,4021863141561068118101),(1550,68726255427661),(1551,463906499438460975),(1552,292766964148076561),(1553,140202431144134),(1554,42374132388109497791028127430919815206),(1555,563017030878896181),(1556,140752589545632),(1557,1035945575395221638),(1558,9335178535360133865692),(1559,122601385640006),(1560,1153060609606852828),(1561,139101174423712),(1562,1148541614937571488),(1563,9445777926760882086064),(1564,609136323133309965396133789758),(1565,1108007568553951415),(1566,9408979019154983493822),(1567,17114800360),(1568,1310855),(1569,10134536324),(1570,17181909221),(1571,824251651279978631),(1572,10738630791),(1573,73753035317174659844440212),(1574,3689691126247949647876),(1575,631423777164660390964994629766),(1576,68916630846258663591673988),(1577,9113515823514512384134),(1578,66497561474192869528698932),(1579,468400752277233669),(1580,959370086871089300),(1581,9003056068993060610221),(1582,9003074085041173471396),(1583,17114800357),(1584,1108003720128938134),(1585,1044962121573073092),(1586,1098999269787607236),(1587,1099004217925476562),(1588,1035925232349929606),(1589,1153051262550024368),(1590,563003285842878496),(1591,563000535318634528),(1592,140752589668512),(1593,463901001544704022),(1594,1121520017173348560),(1595,1153061707239112879),(1596,2515266407575862540776915798925332),(1597,123709958095008),(1598,9076870068535266394319),(1599,441397847553171511),(1600,17114521813),(1601,549493036112338997),(1602,1153061707440578750),(1603,12953239700),(1604,1040449725517054102),(1605,70126147096801536703266948),(1606,140754602696873),(1607,17114341545),(1608,3209981195393813356548),(1609,11342626964),(1610,125908377288852),(1611,140754602811582),(1612,140204713099439),(1613,571992890830938160),(1614,50512286591066231371096169223242743816),(1615,140204712976574),(1616,17114800372),(1617,92918800089233),(1618,1098995421161300116),(1619,436884902143926289),(1620,1108007568553951367),(1621,139104932921559),(1622,1121518367436087431),(1623,9003038028203050582164),(1624,1108003719927357575),(1625,17114800359),(1626,123709689569486),(1627,4686035998007800373303),(1628,81917643235378),(1629,139102651064525),(1630,106115489988780),(1631,70126110207823037835837572),(1632,87970997764231),(1633,121506840191070),(1634,1044962120297414791),(1635,1139534415682830529),(1636,125909182636167),(1637,1153061707440644256),(1638,9335083949321524617397),(1639,9445795942808658780335),(1640,125908847075509),(1641,127557309071529),(1642,9445804952206936891567),(1643,15369674899),(1644,1013430876397756576),(1645,1071984270166909094),(1646,1153045214564843713),(1647,571992890495352854),(1648,1121531563521925289),(1649,562985691106394148),(1650,15503909011),(1651,1153061707910340784),(1652,2597141),(1653,125908377288885),(1654,563003285440184388),(1655,1108007568822427798),(1656,9003074085041039106244),(1657,8560329682331811217544),(1658,10738647175),(1659,12282232967),(1661,1139536614907412668),(1662,140204712960220),(1663,752158319288533062),(1664,563000536124137532),(1665,1040432131183288470),(1666,117110136520868),(1667,15100723348),(1668,13221675141),(1669,136904768659639),(1670,16711983287),(1671,626473226745202394264494555204),(1672,1031424932129833108),(1673,11342708886),(1674,30829748465705265861550086),(1675,423386197419933718),(1676,12147925126),(1677,2089249138005804045391750877986820),(1678,1031427681311695017),(1679,1040435979809603750),(1680,9408911461862038323398),(1681,1837528577726980174),(1682,140203236311206),(1683,38386715538020300621275180),(1684,604186074354943536044875022504),(1685,1044931332160127112),(1686,1148541612991152304),(1687,1842018980395655174),(1688,563003285440069692),(1689,15101280465),(1690,77380587633871626241040558),(1691,12752183462),(1692,927845989125062799),(1693,563017029805056045),(1694,1098977826827509893),(1695,28110661563314022130049030),(1696,122060220711095),(1697,309521885084379590869811314725),(1698,16617114660564635238629881849370001412),(1699,563000534983090213),(1700,563000534513369133),(1701,391858251249369095),(1702,1468229559052197894),(1703,82473305383048),(1704,572017632325853246),(1705,572010484829167638),(1706,549493036448129074),(1707,1148541614467629239),(1708,1108003718115508390),(1709,136901010202788),(1710,572017632124526614),(1711,140203236565207),(1712,9445881522748867059900),(1713,9335097462319832539309),(1714,544996034964398118),(1715,1582203753194983695835123941425156),(1716,8560104498502420471974),(1717,9261373532570748764310),(1718,1153045212618539184),(1719,1013416031178588286),(1720,1121523864859746468),(1721,572025879535558743),(1722,563003285574426644),(1723,110016861820443817507520556),(1724,1148557008704356545),(1725,127008694321367),(1726,15503909074),(1727,1031430430090764457),(1728,122606351818844),(1729,10738630679),(1730,16711999701),(1731,563003285440184340),(1732,92919471194260),(1733,572011034853392434),(1734,4685909891720273322016),(1735,114905475432480),(1736,10738647061),(1737,1153061707440644241),(1738,544994935452770340),(1739,8486529173794392449040),(1740,454893802491289620),(1741,1837521980522930254),(1742,4464575992129231691817),(1743,31435871794153345201283110),(1744,31435871794148946349441060),(1745,141304223498304),(1746,463926290647785513),(1748,454892702778163205),(1749,9408979023553500029150),(1750,2072825),(1751,33539064520742),(1752,3837386668333064380454),(1753,1153060607593193645),(1754,1134976383651856436),(1755,1044935730206638215),(1756,9371702663459204046949),(1757,4649011904371877331020),(1758,7423673907262282981572768793272361),(1759,2535548814157015163209898149330948),(1760,47832447107091),(1761,563017029335531597),(1762,234198726703366148),(1763,10773348927599706152964),(1764,14315123789751604518916),(1765,118209648001171),(1766,8412674664949647474820),(1767,1013427027099844741),(1768,563017029805154349),(1769,10256777048639016419346),(1770,69826371084375),(1771,572017629976780822),(1772,1837524728295251974),(1773,38386900045993434027507756),(1774,53332622811168),(1775,1121530463003271337),(1776,1044935730676441223),(1777,2576140873486050001007670894960677),(1778,30829305680793252013326340),(1779,8486529194685113376822),(1780,191870819483724),(1781,5132024096773881398442093855252616),(1782,1071984268623061157),(1783,15052993576342641090564),(1784,30224768984008543076139012),(1785,572017631654699070),(1786,136905774579814),(1787,1153060608801571021),(1788,14905261978522136944672),(1789,4058752127205888016406),(1790,122060220588179),(1791,633901773675279406685503455420),(1792,454892702778335252),(1793,9408979023550479843517),(1794,1044931881915957381),(1795,247606143699950350403966746630),(1796,454896551270432813),(1797,8560329705974398263431),(1798,234199826416320516),(1799,1783478785128718412),(1800,1648378493358686257),(1801,14765695109),(1802,251452821192849715973377900993368749080881072063971332),(1803,572025878663061566),(1804,9076870067985376362662),(1805,3763541157889266212870),(1806,463904850171043881),(1807,3837386668332997222408),(1808,222855504085979446974875844612),(1809,8412674679793054531752),(1810,9445881521099197178046),(1811,3763487110841554223108),(1812,4095636594410358423596),(1813,14647264289761727758386),(1814,423386199232012307),(1815,10738630803),(1816,117108727005331),(1817,118209782218888),(1819,572008833883758630),(1820,15100993672),(1821,15100993705),(1822,454910295165779973),(1823,38387232159450402621153321),(1824,299612623073587295913683378214),(1825,468429893160902701),(1826,17114259622),(1827,1842007985816510510),(1828,240188478282967622498522669102),(1829,127557309087889),(1830,38387232159441056772317225),(1831,123709488275639),(1832,37782252628212986168188974),(1834,9408911464061128679632),(1835,68726725238869),(1836,14899929286),(1837,1004372540053184550),(1838,3136189716049103593478),(1839,90713736257586),(1840,69827377856572),(1841,2576175538225075449395465706487852),(1842,454896551270432809),(1843,572010485164728400),(1844,50583374045252),(1845,810742502202318997),(1846,2109625631958914394985129966616580),(1847,572024229798355023),(1849,3837377666631099293704),(1850,3837377684775725506565),(1851,4464575992130506661895),(1852,572025879535263803),(1853,143617668984422448746939432964),(1854,68726725271643),(1855,1819524072808636460),(1856,982955826473883111824445194263),(1857,563017029469773901),(1860,15101116585),(1861,247606143699950353152745816070),(1862,725148265993715797),(1863,554003234286264358),(1864,463918594066292755),(1865,14647106637931078631428),(1866,14610114074992051601452),(1868,468430992672546863),(1869,117108055801989),(1870,1824002384541089808),(1871,1148555359436857534),(1873,2398355985748178935849),(1874,25994192765705135744663556),(1875,8191250673024153862279),(1876,9335115478367811158180),(1877,105014568083509),(1878,14647097629632178044934),(1879,98531291680769657035685929),(1880,3468402264857574277141),(1882,1159777600484875878942155208648704576020717572),(1883,3837377657284981858309),(1884,252566972055261712116812529670),(1886,427889798859579414),(1888,123314123377395616809844740),(1889,136128899390811753019663568973790565515268),(1890,1148518522441482390),(1891,906210193757602914019672703014),(1892,980479945325401194999694303268),(1893,572025878461669447),(1894,572025877991931983),(1896,167847792802907513046433987860251034981789222236491692641378942980),(1897,98531217857769513719308294),(1899,14757962765303624187982),(1900,67133437463520789185177407016944410668),(1902,454914145604223053),(1903,2089311044680208033113542966165508),(1904,980481758603432138102689423374),(1905,139100905971776),(1907,5354754220278617142819318164144132),(1908,120954735558672),(1909,9334917261701163778102),(1910,76169005032684441536299062),(1911,727940178934492589958258294790),(1912,623980117481206033226576691264),(1913,869295345343185022),(1914,1751952487889862727),(1915,626455691859946673250234794038),(1916,344402312765242517258131465708996911431734),(1918,76472970819353782246613160),(1919,8194816467083355486296141260275716),(1920,93545605664988381443473181798442994169172045189922821),(1921,2535548816574977482903601574953004),(1922,68726724984891),(1923,9334921795540850835510),(1924,9298028299147228971062),(1925,554650335870603229872374939700),(1927,572024230267854903),(1928,16980598910),(1929,1153060608197492862),(1930,1000293637481139055464473378866),(1931,172880724286826282951558387770916390191108),(1932,292763115857453076),(1933,722988418703555085364703068164),(1934,11732696745459514335290),(1935,3689691126247949672454),(1936,15952663001182005286527008519512702980),(1937,274854124593148583168899940393),(1938,6752319076777224814644),(1939,6641395388264651079732),(1940,4575080794195117875246),(1941,30226281806164425760096260),(1942,243207025671061508),(1943,901257829137542566309928443924),(1944,30830486412042050748956678),(1945,3837170491702525632548),(1946,15053115172981817532478),(1947,15053115190025522962517),(1948,9500853508487851755403542096947454462464077398022),(1949,454899300049461268),(1950,30831187487404843432730630),(1951,1008905830789808182),(1952,100616052555908),(1953,123707340275858),(1954,413796651754014567392019858821846929621004),(1955,382836208453361669),(1956,16980386012),(1959,127008694124740),(1960,1000375239235944641954280972324),(1961,141570757892725432899507505519098832404484),(1962,1135030815920472188),(1963,141570758156406662778598415596082377572356),(1964,16980123831),(1965,1153060608197394608),(1966,1153061709319807196),(1968,2576009637333004807194080471728132),(1969,2535548814157015163201102056308740),(1970,1783460090947706924),(1971,3615931166055800913958),(1972,4612172457768839995430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa441388187061d 0x346c1a6857d0856 0x1a7c7a8812d04a2 0x120424387a30e9e) (w 0x2ac34c8d2f090a 0x8c46a58f4718f2 0x10946b3429187da 0xe0e10987d48563)) (q (w 0xbd427ec5831c49 0xe0c42e882310aa 0xa2c129812b16c2 0x1d5c2de86150efe) (w 0xa441588dbd0462 0x12046cd840b0652 0x1e8c07d8485090e 0x1ec63c80ab1a5e))) (q (q (w 0xfb41188d4b1e8e 0x63470a40fb8312 0xf2c7ab806d1ea6 0x63634887110d62) (w 0x188c33485fb0fad 0x564039818c8517 0xcac34a86bb0266 0x63634886e10236)) (q (w 0x646099819112d1 0x6360c887650319 0xebc7ab806d03e5 0x6440ac818d0746) (w 0x34bc099832b0236 0x1a4438886e10d62 0x10f4231418d8156 0x634205419196a6)))) (q (q (q (w 0x1dbc09983ed0322 0x366c76e418d9a5e 0x3d440c684851c1e 0x2ac697869f0d32) (w 0x3ec09988cd04a6 0x6241188f471a96 0x313207dc07b07da 0x28742894189846a)) (q (w 0x1d4c3b8815d091e 0x6363aa871b11aa 0x144a0c8c7430661 0xcc439c84d302ba) (w 0x6341d681910e1e 0xa9431a8ec30b7a 0x62412b8255025a 0x110c206845f08b6))) (q (q (w 0x35da0c4c3ed081e 0x63619887410f2a 0x2b6c09685b50496 0xcc43a0875a83e7) (w 0xeb401b85130497 0x3b0c4aa85bd0856 0x6240f982550c6a 0x110c206845f08b6)) (q (w 0x3ce20c4c3ed081e 0x8cc15681e7142e 0x9640cc819d0b72 0x4098801504ae) (w 0x103c221845f0312 0x31320c4c3ed081a 0x16d4204863f0712 0xfb41278adb049a))))) (q (q (q (q (w 0x1c920f9c0ab015a 0xfb456d86991282 0x102c148c0ab015a 0x6241f6824f03e6) (w 0x93e1c4856083e7 0xaa46a482b18c82 0x11142de43838f2e 0x13542c18e1888c7)) (q (w 0xbbc334457d8bf6 0x3b4471346578bfe 0x3d8c2158251054a 0xcc41b783710d2e) (w 0x34bc3a18f370706 0xfb40f980ab015a 0x203a35dc1890812 0xb8432b86690bf6))) (q (q (w 0x158432047118f9a 0xcc43a087950e3f 0x9440968409015a 0x94468083ed15b6) (w 0xfb420486bb15b6 0x1aee03d80fb0312 0x1dfe1d380c90855 0x34bc00383750d9e)) (q (w 0x226605580ad07da 0x250622f820d1e05 0x25041878e7f091d 0x116c3a8871b0ee2) (w 0x2eb24a0c45f087a 0x6dc37487310232 0x1d4c3c84a178e1a 0x3c142de8bad8ac2)))) (q (q (q (w 0x85c1068a170c36 0xc401b819b0a26 0xe9c1d6848d0856 0x117c22d83ed1282) (w 0x123c30b8d769283 0x1d4438d87950ee2 0x31e622f843d08b6 0x2eb62de8bad0c75)) (q (w 0x202c40d867d0cad 0x33e433d871099f3 0x2e62388cbad0c2a 0x144c3884cf985ba) (w 0x10ac06180370d9a 0x31e41d383ad091a 0x4b412888991282 0x116c21e845f0522))) (q (q (w 0x2a40f986bb0816 0x3ec03d847f0312 0x157c4f4418987da 0x389c2688d950b7a) (w 0x1a5c1b984450856 0x235c05680ab1132 0x624099852115b6 0x62607d807b07da)) (q (w 0x3b0c21580c51899 0x110c12a845b08be 0x352c7a3840d081e 0x144a0f9c3ed0462) (w 0x7a459b429182c2 0x1b46a2815912b6 0x1a443588231025a 0x1ac431a82528d63)))))) (q (q (q (q (q (w 0xa443ab85bd0c36 0xebc1d6838f0236 0x117c39283a70746 0x1a6434f8d2f08b6) (w 0x7cc05586910dc2 0x3d1c1f682311a96 0x34bc7a38dee871f 0xfb41188d4b03e6)) (q (w 0x83c799870c8d63 0x190408b8251054a 0xe041c484c11a92 0x1dec1188375091e) (w 0x94c096871e8d77 0x65a366c36f0462 0x1c340ac895b03d2 0x186c3668251055a))) (q (q (w 0xeb414887570b7a 0xe0c35886bb074e 0x3cdc370838f0816 0x1a4434f86990f2e) (w 0x1ec0f980ab1a5e 0x8c46a58f4701f6 0x256a0f9c18907da 0x1c340ac896903d2)) (q (w 0x2ac15282ad0d3e 0x7cc09988cd04a6 0x6241188f471a96 0x3bba07dc3ed01f6) (w 0x1bd477f41898dfe 0x206c5a787f883e7 0x29b21c1c8471016 0xe1c6dd438f81aa)))) (q (q (q (w 0x30c453688148d63 0x212235dcf5d1b66 0x198c35d86730d06 0x10ac7938db50186) (w 0x198e22886b1074e 0x2e42358c6830ff1 0x8445d1850b1cfe 0x3bbc0ce81990856)) (q (w 0xc00e80150192 0x1c6c36589550e02 0x1ec24683ed0ea2 0x110c07d8663070e) (w 0xfb4206840f00f6 0xdc5968f1a8cc7 0x41d3842b0062 0x1b3600089550d77))) (q (q (w 0x35448e85c904fd 0x1ac42f38c2d05da 0x1fec3f888830fe6 0x333440246ff8ff2) (w 0x2552388c80d1016 0x103c221840d070e 0x47c57a471f87da 0xd1453986ff0e22)) (q (w 0x3240ce842b0416 0x1c7c001801d002a 0x1b3438d86cb0652 0x110c2068451070e) (w 0x314a37fc3ed081e 0x3c2414187118086 0x221c17680d50222 0x1bfc40088131046))))) (q (q (q (q (w 0xe1c366866308fe 0x3ec2078443081a 0x239237fc3ed00f6 0x3be477b851302ae) (w 0x10ac7938db50186 0x1bfc1d383ad091a 0x11441c386cd0cc6 0xfb4206840f0886)) (q (w 0x1f72331c0fb00f6 0xfb420684510566 0x198c2438db508fe 0x195a331c0fb00f6) (w 0x200c3f887f30c46 0x11fc3588c708caf 0x2552358c7f90242 0x174427946ff8036))) (q (q (w 0x220e23f89528e3f 0x15244b285cb09e5 0x2266420856501aa 0xca42f580a91106) (w 0x235e4a9880a9107 0x2262441c47f1106 0xca42f580a90d06 0x2396341880a9133)) (q (w 0xe3a441c8831132 0x254c4208c311b66 0xfb4205845108fe 0x1f4a1c7c47f11ae) (w 0x1ac4441838f0d06 0x1fc44808a8a871f 0x220e06a8d068d63 0xe3c44cc813108e)))) (q (q (q (w 0x198c07d807b0152 0x200c58e87f0871f 0x235e243847f0cc7 0x121c23f8bb90fb9) (w 0x209246bc8d70f96 0x19dc32b491d952a 0x36d232bc8030fe6 0x1ec1c7848711ae)) (q (w 0x123438e438f81f6 0x110c2288c5511af 0xfb4206840f070e 0x27a632a85bc9283) (w 0x1af2536ccc70fe5 0x191c32181e31862 0x210235ec5eb0c46 0x188c33986bd1862))) (q (q (w 0x29ce29984f28d7b 0x214442b84d50aca 0xeb414885eb0d7a 0x2b2a5a7cdbb074e) (w 0x3b645d14acb818a 0x7400a819d0422 0x1d441ba87a10d46 0x38fc565848d0d9a)) (q (w 0x314e1948b4f05a2 0x27a611c89e91595 0x239c32185651039 0x9bc2154c558bd6) (w 0x7400a8199069a 0x1d6c4f485bd0d46 0x66263cc48d07da 0x3704351801d002a))))))) (q (q (q (q (q (q (w 0x31566d18c54999b 0x33340b08c790c2a 0x1d4438d83750e8e 0x2d3c24683ed0d9a) (w 0x1144221894118a6 0x103420783870652 0x3d54423494187da 0xe1c4a088d7169f)) (q (w 0x1034207844308a2 0x15f43fe48d787da 0x75a4a0c7fb1006 0x1a1c42488250252) (w 0x5842be885483af 0xd478d4c5382ae 0x10aa68dc15f1a03 0x1a54063815f1a02))) (q (q (w 0x3ec3e44d018dde 0x35de0b0834c9acf 0x1ce468d8ccd0e8a 0xdc476083310dee) (w 0x19aa6d3c01b1b47 0x14442bb85b91276 0x31326dec1610522 0x369c215808f018e)) (q (w 0x3ec03d83ed06e2 0x35dc2154da78036 0x1d2c00280c51b82 0x123c3b887751a02) (w 0x3ec03d83ed1b4e 0x23c6264d778036 0xdbc1d386bb0856 0xfb400d8d771b4f)))) (q (q (q (w 0x1ec07d838f11ae 0x16e41678ec69aef 0x37be0b0827704f2 0x37bc35ec6bd0fb9) (w 0x109424787750f0a 0x1e1621e8451074e 0x340462b82171dd1 0x10f4228848f0ee2)) (q (w 0x102c3c2842b011e 0x1af26f7c8d707da 0x1e146f783ad0522 0xfb46bb840b08a2) (w 0x359c03d80fb071e 0xb445658f168d7b 0x359e00d8c910f0b 0x1e6462b82110e09))) (q (q (w 0x57c0ac857f1b8a 0x9d413c8dd7046e 0x4641884d7785a2 0x187c0db8ae30dce) (w 0x9bc3cd87530b7a 0x6641068211042e 0x3244008801918ae 0xb445658e3f1aee)) (q (w 0x1b9e46b83ed091a 0x123a3cdc1570af9 0xfb468087711b46 0x37bc3cd8dc09bdf) (w 0x3c823cdc85d109e 0x5841a48dc11b46 0x1e6e212879b10aa 0x65c095853309f1))))) (q (q (q (q (w 0x16f411b826f1746 0x17bc42a875709aa 0x36f270ac801109e 0x123c2228e150cf6) (w 0x3404351869f0ee2 0x1e6c215808f018e 0x2174423847f07da 0x6c19486e70d7a)) (q (w 0x1ec07d838f11ae 0x385430a86648f37 0x1a7c2fd867b0b06 0xa4404788550d46) (w 0xe9c1d686bb0856 0xca400d879b06de 0x211c46b847f07da 0xe3c37386bd10ba))) (q (q (w 0x2d3a3cdc07b01f6 0x1e6c2058b4f88a2 0xe3c1f686e70d7a 0x200a35ec07b01f6) (w 0xb2414541d783ae 0x6c23f8def1596 0xa2e05481d70d0e 0x37040038da31dad)) (q (w 0x6c14581610692 0x123c1b88c4c800f 0x23c0638d010ee2 0x6c1f680070856) (w 0x1e00d83ed1b4e 0x2c42145c4d514e5 0x1bc4593820f0382 0x2b6c68d8eaf046e)))) (q (q (q (w 0x34043a38f311a96 0xd32107c01b07da 0x27a43ad83498e9a 0xfb410786e7800a) (w 0x235c0038425091a 0x102c22885728f37 0xfb40eb80070c46 0xe3c46b80a90d7a)) (q (w 0x61403d80fb0c5e 0x75e53687f8800f 0x33ec3ea457388a2 0x3b8c62b820b1e16) (w 0x10ac06185731922 0x235c05486bd08fe 0x102c228807b01f6 0xfb40c2862f071e))) (q (q (w 0x16f41358dd68ae7 0x1d643d086150afe 0x2c9c3a3874d18aa 0x6462b834d0332) (w 0x1c22536c0010022 0x8dc3788b270382 0x352c56d8d1b1d5e 0x29b46808e270e8e)) (q (w 0x102c2288007091a 0x1af42b9842507da 0x3ec317838f11ae 0x1234373818500f6) (w 0xfb4317838f000e 0x75c0c2807b0ae6 0x11fc1f6840b08a2 0x1ec31786bd01f6)))))) (q (q (q (q (q (w 0x32442154007830a 0x1c00d879b03af 0x3ec1c788d707da 0x61403d862f0d7a) (w 0x15ce5bd8dc4800f 0x1c0b08dc1143e 0xe3c07d807b11ae 0x3d9a003c1850c5e)) (q (w 0x6c6e246e7846e 0x29b60c280fb0f37 0x29b4063820f0855 0x18bc1c780fb07da) (w 0x61403d8007090a 0x200c6bc87fc841f 0x2d242de4a6d8fe6 0x1d3c3ac873514e7))) (q (q (w 0x10ac0ac834d0e8e 0x3140488dc11596 0xe3c1f6820f000a 0x1c24384850c5e) (w 0x3712107c18500f6 0x58407d8dc1143e 0x614317838f0036 0x2d84789420f841e)) (q (w 0x2ba5a4c62f0faa 0x2d2262acdc116f6 0x83c2058b4988a2 0x1ec003848707da) (w 0x2d24206420f830a 0x1c24383ed041e 0x3aba107c18500f6 0x9e41c084c10616)))) (q (q (q (w 0x31c0af86cd0856 0xfb468087470f36 0x1214317838f01f6 0x83c0c2807b0902) (w 0x2d2600d8409000e 0x1e063ac87810b79 0xb2c3c087470699 0x3140488acb0856)) (q (w 0xe3c1f68b49000a 0x120424384850c5e 0x83c0c2807b000e 0xc5413585bc8f03) (w 0x2d2663f8ba30c42 0x1b243ad8df918aa 0x12d422c8d9b0ea2 0x3ec1f687810816))) (q (q (w 0x121c1078481090a 0x1ec317838f000e 0x2d246664781830a 0x1d44366875b1bf2) (w 0x103c25a84591b36 0x3ec1f68781081a 0x121c242862f071e 0x83c0c2807b0902)) (q (w 0x116444e420f800e 0x287c2b9840d081e 0x1c10781611b82 0x3ec1f6862f071e) (w 0x29cc5654007830a 0x333435181590122 0x1b34107c7350036 0x12141ba8e0f0ea6))))) (q (q (q (q (w 0x295a3c0c481090e 0x2004411885d023e 0x83c6ec842a913b 0x16d42d88d4b1922) (w 0x3ec1f6889d1d06 0x1ec2438485000e 0xfb43c0801b030a 0x1e060c280fb00f6)) (q (w 0x6c459781c715a5 0x1d3c3908703055e 0x3834215834d0e8e 0x1b14379813c8e43) (w 0x2b6c05781c714e7 0x190430d8721000a 0xe3c37f83891d06 0x121407d83ed0f02))) (q (q (w 0x10240c2807b0902 0x72c09e47218036 0x1c8467687da8f03 0x16f2390c00707da) (w 0x1ce43a084d303e6 0x2b6c002801b0662 0x7cc22286fe83e7 0x3ec03d83ed0d76)) (q (w 0x134c2de41f3830a 0x36fc19880910e72 0x1ec1f686ff088a 0x7cc00d8185071e) (w 0x134c7968ebc89a7 0x61400d807b03e6 0xc478d41f387da 0x3abc269c42b006e)))) (q (q (q (w 0x10aa3a0cadb1b8e 0x1d047968ad3869a 0x1dc43ba86ef0e96 0xdc41c48989091e) (w 0x1ec1f681f306de 0x10240c2838f01f6 0x2d2639081f38036 0x1c6437983a709a5)) (q (w 0x405786c10d8a 0xe9c70d44d3800a 0x33ee796842b18ff 0x1c0438d86a10efd) (w 0x4400c8eef0df6 0x1dfe2698cfb0006 0x33ee06a860312c9 0x102c21e845f0efd))) (q (q (w 0x3ec1f6838f1692 0x10aa5a4c18500f6 0xfb406386cd1b46 0x34060c280fb00f6) (w 0x6cc14385610c7d 0x1d4c39a879105be 0x36ec22285bd0eae 0x26240e78d269a37)) (q (w 0x56468d848b125e 0x37140488dc11596 0x324421583a71a02 0x61407d807b07da) (w 0x6c2048b490e42 0xc842c787f69a03 0x346e33f82f50cd6 0x1d54351875313d1)))))))) (q (q (q (q (q (q (q (w 0x122c24686cd06ea 0x211c4438d1b10ba 0x3404400882310aa 0x1ec23f80fb07da) (w 0x2d243908007030a 0x1d041074d018036 0x1dec37787590e96 0x6c24787710eea)) (q (w 0x312462180f08e83 0x262440088870112 0xdbc1b883890e82 0x3ec03d83ed1a02) (w 0x1c840548007030a 0x210a3a0c4091692 0x2172680c8410afa 0x215442388871a36))) (q (q (w 0x36ec22f88011046 0x196a6bcc43d08fe 0x37141358c571c22 0x57c3d089e90b7a) (w 0x1b2462a87510ea6 0x3cdc30b845f0e4a 0x1ec21e80fb07da 0x35e43ed826b830a)) (q (w 0x1c0c280fb00f6 0x2d243a0840b0e42 0xd8428f49e987da 0x17ec29b84c501de) (w 0x209440f812109aa 0x34021b0c81d1036 0xd844a087dd1ade 0x315c5bd820b02ae)))) (q (q (q (w 0x2a423f80fb1922 0x123420584510e42 0xe9c21580c30e82 0x2d240c2807b13d2) (w 0x186c580436187da 0x200c33e84ba8e43 0x1bcc6e344bb8fe6 0x37143628adb02c6)) (q (w 0x61407d83ed015e 0x4ac105819682c7 0x3bca18ec25d063a 0xc7440a8157047e) (w 0xc763e682e114ae 0x61418e84bb0fe1 0x44c14f81631d22 0xe041c484c10c82))) (q (q (w 0x116c676801b0dfe 0x2a423f80fb07da 0x1204243848506c2 0x121c44e818500f6) (w 0x1c0c280fb00f6 0x12ee48e8804863b 0xe9c35d8f2d0855 0x19ec63846bb86de)) (q (w 0x1d0609487d28de7 0x1f4c3e5868d1455 0x3ec35887cd023e 0xc7618e80a9030a) (w 0x287c0c280fb0ae5 0xc741b081611b82 0x1d240b08c78863b 0x3cfc3fc4361999a))))) (q (q (q (q (w 0x1d0452b87dc8ae7 0x1ac618e87cd1aea 0x1fe448088971005 0x35d420684510d62) (w 0x1ec23f80fb07da 0x1ac63e6831d030a 0xbd45a08b610641 0x1ac4400885d023e)) (q (w 0x1f34003818501f6 0x9fc38881108d63 0x8fc06a82ed04f6 0x47c0c287cb0e23) (w 0x1b341b0489d8f92 0xfb479b87250ea2 0x1ec246848b01f6 0xd8622f8617030a))) (q (q (w 0xfb443b840f113a 0x1f3418e847f01f6 0x22760c2807b0d62 0x121c44e88d7071d) (w 0x3ec03d831d0d62 0x574757431d830a 0x1a9c38287450d63 0x3cb4029842b0d52)) (q (w 0x227656d8197033a 0x14c21586b10335 0x1b1c0578005011e 0x1bd43a2869d0d5a) (w 0xc3444e813d0dda 0x130432081150556 0x3ec37f83810712 0x2cc403d8481090a)))) (q (q (q (w 0x6c18e818508b6 0x58a358c3ed19da 0x57c3cd47459d22 0x2c3a3cdcacb04f2) (w 0xc24320489d8902 0x22741c083890982 0x6c3588c910f36 0x1ec1f6845b19da)) (q (w 0x1ac618e818501f6 0x1c1409e815d032d 0x1bbc5d186410556 0x36ec3b887770712) (w 0x3ec03d81f3091e 0x102c00d8b310d62 0x1bbe1f68185063a 0x1456d8a73015d))) (q (q (w 0x1e0410681968ee3 0x3b0428486f70e1e 0x2446e8842b0b7a 0xdc42228e7d011e) (w 0x1ec0f986ef02c6 0x6c59886b101f6 0xfb40c2831d0816 0xfb4205801b0d76)) (q (w 0x7ce0c280fb00f6 0x1aee21583a71b75 0x1ac407d83ed1c1a 0x117c0c2807b087a) (w 0x3243c186ca8ddf 0x1d9c1d3842b0f03 0xc62b820d0422 0x10f422f84d30dde)))))) (q (q (q (q (q (w 0x3ec03d83ed03e6 0x7ce358831d030a 0x1dd43a98463091d 0x37040ac81b70e12) (w 0xe9c3b88dc50122 0x36ea0dbcc910856 0xaac5cf86410712 0x1d1459886b1036e)) (q (w 0x6c648842b074e 0xc740f980fb0816 0x6de0c2807b07da 0x3ec1f68c910d75) (w 0x1ec21e81f30d62 0x118e0db845f030a 0xa8c31a8e2b0e11 0x4643748ba28ddf))) (q (q (w 0x1bbc5d683110c36 0x10ac137c26f04e2 0x85c0b08767074e 0x315c5bd820d0422) (w 0xfb40db845f08c6 0x1ac418e818500f6 0x350c0cb41b783e6 0xb3473f82170556)) (q (w 0x3c6c546805305a6 0x10ac2de85090a0a 0x134c0b18e0d0122 0x3a0c3bf848d0ea2) (w 0xfb407d848b0c2e 0x6dc79b86af0dee 0x58e0c2831d00f6 0x315c10682110ecd)))) (q (q (q (w 0xfb437f840b02c6 0x1ec246848b0d62 0xc740db86171d06 0x9ac2054163830a) (w 0x12340b18d671c7e 0x3ec03d83ed036e 0x16f20b1c31d030a 0x6420dbc6350496)) (q (w 0x6dc289815d0e1e 0xeb42158697012e 0xa8c3668dbb074e 0x85c50b41918556) (w 0x2cb409e41b7841a 0x7b468a41f3832e 0x186c0db830f03e6 0x46418b41f3975a))) (q (q (w 0x14342d8818c8497 0x1cec198418d83e6 0xc3c17181f38e5a 0x6340d981b10422) (w 0xeb42158697012e 0x6443668dbb074e 0x1ec221840f01f6 0x58c206845f1aea)) (q (w 0x6360c2831d07da 0x10ac10682110f01 0x7400a8f01033a 0x103c3668d750006) (w 0x58c221840d08be 0x61403d80fb063a 0x12344aa419187da 0x110c2078191031a))))) (q (q (q (q (w 0x58c206845f00f6 0x1c320c6c18507da 0x1b347954191859e 0xe9c21580c501f6) (w 0x110c20783611b76 0x58c206845f1aea 0x6341f6818500f6 0x84410b826e84d7)) (q (w 0x540ce8199041a 0x10ac148826b003a 0xd846dd83a7075a 0x117c6ba8443081e) (w 0xc740c683ed081a 0x58e0c2807b02c6 0x10ac42a83450cbd 0x102c00d8c910e8a))) (q (q (w 0xe3c07d83ed081a 0x1af4243885d109e 0x1c0c2807b063a 0x314c427418d82c6) (w 0x1b34666426b90ba 0x1b241358c55081e 0x12040c684591b36 0xe3c35e8485090e)) (q (w 0xfb4003831d02c6 0x1e0c280fb00f6 0x58e0cd80310855 0x23520c6ce43055d) (w 0x157c135cbdb1b42 0x186c0c6864109ce 0x10ac70d84d10b7a 0x2bc002808f0122)))) (q (q (q (w 0x383c1ba86c30e52 0x1204676832d0656 0x1ec07d83ed090a 0x3682137c007030a) (w 0x9ac70d42e397b6 0x2b6c706842b074e 0x190430d84e70abe 0x3ec03d8b9f0c7a)) (q (w 0x102c1968521030a 0x632135c00707da 0x2446e2431d8c36 0x139c26e8adb0b7a) (w 0x18e21b0c4451cfa 0x13842738727063a 0x3cb40578adb0d8e 0x36ec1d3842b011e))) (q (q (w 0x1ec07d826b06c2 0xcb4290826f030a 0x9be00383ed0816 0x137405780910b79) (w 0x185c79b89890d92 0xfb4205832d04de 0x1c0c280fb00f6 0x36ea137c3ed081a)) (q (w 0x6d464e431d887a 0x1b9438b806d0236 0x1b0c26f86b50e2a 0x2b6c0cd86c10d8a) (w 0x3cb401b8031015e 0xe8c1d7842b011e 0xe3e2af831d074e 0x1b5c382872f19f1))))))) (q (q (q (q (q (q (w 0x79c77786fb0dfa 0x39d45bd85b909a2 0x400880191d6e 0x18c42af838f0006) (w 0x1ec21e83ed1362 0x3ec003845b08be 0xe3e1378409030a 0xfb4231c08f0d75)) (q (w 0x116c22f807b087a 0x66a269c18504de 0x6d47a280370062 0x1b4157811b0856) (w 0x1b941d383a3075e 0x1c6435a87150e4e 0x1b0436286c70d86 0x4bc26980af1b8a))) (q (q (w 0xe3c31b8b1309e2 0x117c03d843d07da 0x61407d800708b6 0x2a321c7c26f0812) (w 0x2c240cb81f103da 0x134470d44d38c2e 0x23c048842b0b7a 0x3bba357c617000a)) (q (w 0x4400c8e7509a2 0x1abc358c0af0002 0x123479b87030d92 0x1ec21e83ed071e) (w 0x61407d800708be 0xb8c386438f84de 0x18c42af85bd0476 0x2b32171c4d109d6)))) (q (q (q (w 0x1a7457c46af8c62 0x10ac061877c8d6b 0x117c03d831d074e 0x3ec137845b07da) (w 0x139c17146bd830a 0x25c0c6842b0c76 0x1b1626885bd0476 0x2dc47088e790e19)) (q (w 0x1384269816d032e 0x25c35785bd0c76 0x143628e1b0856 0x1b163a887a10c2e) (w 0x16f431d82890479 0x1a8c56d84e109ce 0x3cdc38187290d8a 0xcb435e848d0c2e))) (q (q (w 0x10f422f838f081e 0x3ec03d83ed04de 0x14a11ec007030a 0x29bc0cd81f5194e) (w 0x3ad4387800502ba 0x1b0c5d182ab015e 0x2cc4196826b0d56 0x35d470783750ea2)) (q (w 0x1214240845b19da 0x148407d807b07da 0x58a137c185000e 0x1a745d183a702b6) (w 0x371436086c70e32 0x2b344c4415b815e 0x56c04884630c2e 0x9ac19682ab06c2))))) (q (q (q (q (w 0xfb443b840b1662 0x1c29080fb00f6 0x21aa0b1c26f030a 0x1ff448985830a7a) (w 0x55c5ca87f11006 0xd865d1826b832e 0x85c38480531329 0xd84356826b041a)) (q (w 0x16c431d82a30556 0x2052135c32d09d6 0xc5c0898f430de6 0x16f430d8635036e) (w 0x222c135812f09c2 0x15cc06180970d5e 0xc741d383ad0856 0x3ec1f6808d000a))) (q (q (w 0x614290807b08fe 0x1c11e816304de 0x6de78281b684d7 0xa8c31a8b2b0e11) (w 0x1384273820d036e 0xc456d8e730336 0xe9c2158697006e 0xfb4196826b1b76)) (q (w 0x9bc003852101f6 0x1ec11e8163087a 0x137c27441b7830a 0x118a135c4d105c6) (w 0x1bf4358431d887a 0x62436743618d86 0x2b6c6e280c90022 0x46459083108313)))) (q (q (q (w 0x66c4d8821709be 0xdc01881b50546 0x640978dc502b6 0xeb4215888b0312) (w 0xd843728725074e 0xfb40db840f063a 0x9bc003852101f6 0x1ec11e8163087a)) (q (w 0xb8c70d4189830a 0x18ea0dac0050ea2 0x10ac04b86af1ca2 0x6d630b84d3036a) (w 0x8ec04b8a1d1d71 0x138473f85bd0cb6 0x185c1f681b5025e 0x1c290848d0ea2))) (q (q (w 0x140c2807b087a 0x10ac1358e1a836b 0x6d4207808f0122 0x12343a883ed000a) (w 0x58c21e80070a42 0x61411e807b0312 0x18ec1518706836b 0x2b6c27084e70b7a)) (q (w 0xd84207832d0d32 0x123430b8755036a 0xfb40b1843d0312 0x1c29080fb00f6) (w 0x18fa0c4c185047a 0x83c16f84dd050e 0x3764222848b0e6a 0x2b2c0ac81611c36)))))) (q (q (q (q (q (w 0x103429080051b82 0xfb400381890816 0x6d60c2807b074e 0x9e40978f650335) (w 0x57c56d8035046e 0x2bc6e286c31a96 0xcb4648842b036a 0x3ec1f6840d0816)) (q (w 0x6d60038189030a 0x31fa0dbcd271b75 0x3146e0842b02c2 0x62429083ed000a) (w 0x61403d843d000e 0x1c8439e8ee0841f 0x1a6426e855f0d5e 0xabc036838a8477))) (q (q (w 0x1c4c359863b1eae 0x13ac2d886990e46 0xeb4215811b0476 0x1c941d383a3075e) (w 0xfb456d86990dca 0x116c0c4852100f6 0x6d4107818501f6 0x18ea11dc007065a)) (q (w 0x2cdc0f482730b6a 0xe8c1d781590236 0x1c94384806d031a 0x1a6435986e50e46) (w 0x3ec22d852100f6 0xcb40da820f030a 0x138439084e7025e 0xfb40c480070476)))) (q (q (q (w 0x9e41d381b680db 0x1b4063815f0856 0x14841f6823b025e 0x10f422d80070312) (w 0x1b60c2807b036a 0x1ec1f681b716c5 0x1c0c48521030a 0x1f608d807c831b)) (q (w 0x6de3868b110dd2 0x1c54370807d0431 0xa4c04a86db0daa 0xebc2158271036e) (w 0x5640c683a70746 0x4400b8eb716f6 0x18dc2dc84d11b8a 0x13b456d86310abe))) (q (q (w 0x10f422d80fb09e2 0x6d4107818500f6 0x6241f6806d081e 0x3bd43604017800e) (w 0x6464880af0856 0x83c036840f002e 0x1ec1f681b5087a 0x624290818501f6)) (q (w 0x1cf47644017800e 0x13742af872100db 0x1a64036407d8d32 0x2560b1801680db) (w 0x1f62738adb00f9 0x18ec15182ab00d9 0x1b656d84eb0b62 0xeb40ac82cf03ed))))) (q (q (q (q (w 0x1c943848ba3075e 0x1aea0b1c6990d3e 0x1c840b180c70f0a 0x1f4036812f09c2) (w 0x62429083ed065a 0x10f422d8017000e 0x254107818500f6 0x1b5c5cc870480db)) (q (w 0x9c418881190dc6 0x85c0c683a70856 0x371475b8b7b041a 0x13b456d85b909a2) (w 0x10f422d801701f6 0x103c107818500f6 0x18c40c483ed00da 0x25431b80070abe))) (q (q (w 0x137c11b815a80fb 0x3ec2af807d0032 0x1ec21e80170a42 0x103c04a820f030a) (w 0x1c0c483ed00da 0xa8c155815a80fb 0x103c03e89b11626 0x25421e820f00da)) (q (w 0x61407d807b07da 0x5e00b80070a42 0x195c771867716f1 0x1f341708db515de) (w 0x1f3423f84870102 0x1f6c783865680db 0x3b9c0ce407d8f9a 0x365455381d10796)))) (q (q (q (w 0x5745ed8073025e 0x16f4328861f14de 0x1bac3ae84d10236 0x1c6470d86ab0d7e) (w 0x1f4245875506ea 0x23c21583a700da 0x1420680a90122 0x1ec23f80fb07da)) (q (w 0xcb400b84d9030a 0x972036c0070656 0x2b6c25d812b057e 0x383c6da86990cae) (w 0x3baa039c47f090e 0x1cc6da8f271e0e 0x204c06a8eec80fb 0x2a2c3f840819e0e))) (q (q (w 0x33ea040c11f0102 0x208c402881f0bd6 0x1a6473b80810fe6 0x1f4245848d0eaa) (w 0xcb4195806d00e6 0x1c0c280fb00f6 0xfb420680a9002e 0x2b4a036c3ed0816)) (q (w 0x1ce00280c51dbe 0x4bc75781e90e19 0x39dc215823704f2 0x31c6a5815f15b6) (w 0x1d443a480730d32 0x1ce24284811c1e 0x2d0419086871de1 0x206536880080fb))))))))) (q (q (q (q (q (q (q (q (w 0x122c3e6811f00fa 0x58416483a71c36 0x3146e08acb0856 0x1f623f83ed000a) (w 0x5843738f1d1c81 0x215204ac4d1158e 0x466423885d1a36 0x47c08c86870e6d)) (q (w 0xfb404a87cd0102 0x46626c847f030a 0x1cb408c411b8e5e 0xe9c75781e90e0a) (w 0x10ac11b8279025e 0x352c0af8adb1cee 0x46c3a48699018e 0xcac196807300fa))) (q (q (w 0x1b400383ed0816 0x61403d80fb002e 0x4bc16b8dda8233 0x57c56d823704f2) (w 0x1d5434c80c71a96 0x1f408c848b091a 0x102c196832b00e6 0x3ec03d83ed00da)) (q (w 0x1b600b8007030a 0x121c6da822f0cad 0x3203ec45108fe 0x3545e441198112) (w 0x2b9a08dc813108e 0x202c1c18af50052 0x47c08d8f071dfa 0x1fe466388008237)))) (q (q (q (w 0x13643e6811b02b7 0x1ec23f80fb00fa 0x114400b8007030a 0x8bc040407d80da) (w 0x121c6cd8735012a 0x11fc07d83ed090a 0x1ec0368451002e 0x1f6003807d030a)) (q (w 0x2f2406680d30231 0x47c00b88470103 0x1f43e9409580fa 0x1c26c80951dfa) (w 0x56c0c2806d08a2 0x114400b847f01f6 0x61403d807d00da 0x208c5c4806c812b))) (q (q (w 0x25440d8121002e 0x2e54331406d80fa 0x5c23f80fb1b6a 0x1f60c2807b090e) (w 0x102c196832b00e5 0x614003807b07da 0xcb4039409580fa 0x1c0c2807b07da)) (q (w 0x46604a845900fa 0x1cc75b8b171625 0x1d443ca8119081e 0x120403e809508b2) (w 0x1c03d83ed090a 0x36d2039c185002e 0x1f60c2801701f6 0x32ba04ac6751125))))) (q (q (q (q (w 0x205408cc23f01aa 0x484614837c8237 0x19d404a846908e2 0x17ac2b9811b012b) (w 0x136403d847f01f6 0x61420680a900e6 0x3c9c03e800707da 0x614039801701f6)) (q (w 0x17ac08c87ca80fb 0x1034054889909b2 0x5c039800707da 0x3404683608233) (w 0x484077805b00ca 0x4643fc87f101aa 0x1f4245848d0eaa 0x103420580a90656))) (q (q (w 0x1c07d807b07da 0x1f6a03ec073030a 0x23c44f24119802e 0x3d243e9411b847e) (w 0x46403e845100e6 0xcac0398dba80fb 0xe9c00383ed0816 0x245a08cc18500f6)) (q (w 0x217408c843b1a66 0x75c0398017108e 0xfb4206840b065a 0x61403e800701f6) (w 0x4660398017169e 0x2c320adc0730fa5 0x56c08c807b08fe 0x38843c24119830a)))) (q (q (q (w 0x122c003832d0656 0xb44565807b091a 0x1f40c2806d0232 0x324400c8b5282b7) (w 0x102c2078d770e3a 0xb4471f8acb02b6 0x1f408c848b091a 0x1ec1f6806d00e6)) (q (w 0x5c003818501f6 0x5e1808d1e800f 0x352a036c0070f8d 0x323c03640738462) (w 0x1f60398d2e80f7 0x1a341158a191501 0x1ac2ab8a2081f7 0x2a944fa80f28233))) (q (q (w 0x17bc625415b80d6 0xba20b1c1470a96 0x62619083270446 0x63652e829f0f3d) (w 0x97203dc07b0fb9 0x6360a385ef031a 0x3540dac30112d5 0x22942ea8668836f)) (q (w 0x7462ff80d50602 0x44203dc07b0f99 0xc044528ca3189e 0x83e2ff8c4701aa) (w 0x23a40c482b90435 0xc920c4c677023e 0xc0c63b42198436 0x1f2117c9510447)))))) (q (q (q (q (q (w 0x31c593407d87da 0xb3c56583150d32 0x2cc4637870c8477 0x16d472f84f6847b) (w 0x8f2135c63d0ab6 0x1fb43f0826f8476 0x10ac04780ae8527 0x1ac2ab8367068a)) (q (w 0xa4c00d832907da 0x2a5436182490036 0xe0425b8e0f0ea2 0x12042428007078a) (w 0xa4e1f6840b10ee 0xb8e033855716d9 0x190218ec3290f6e 0x16f431083618abe))) (q (q (w 0x5ac284870d0dfe 0x370416782cb0612 0x2bc00282391596 0x383c3a886c30dfa) (w 0xe0e00d8481090a 0xca419582e30f79 0xe0c54a831c85c7 0x30c215834505c6)) (q (w 0x4543e381631b12 0x92414984c10226 0x102c19480a9000e 0xa4e03d887707da) (w 0x1bc4171c4e70275 0x16d470782531a92 0xaa4320863d0712 0xc4218ec7ed0fbe)))) (q (q (q (w 0xaa411e831703d2 0xe3e3f888130717 0x1f411d823d1001 0xfb4205801b071e) (w 0x30943fe423b90ee 0x2284558815702ee 0x17fc40080d50602 0x8f41c587da847b)) (q (w 0x383c1ba87510476 0x121423f8381096e 0x21dc00d831d0902 0x8ee00383ed0816) (w 0x1f464883830855 0x120424283750f96 0xe0e1f6840b0036 0x204c1c5c2a90c81))) (q (q (w 0xc24437438f8fe2 0x32441d7ce830c82 0x102c1c4801b1002 0xe2c3ed43cb87da) (w 0xe0c1c4838f0796 0x44c10783ed0816 0xa4c18e823b0982 0x6c054847f000e)) (q (w 0x1ec43b83ed0816 0x204c0c6880c8477 0x102c1c483ae831b 0x58c427429387da) (w 0xc762da825282c7 0xd9a11dc23b0fb9 0x56c40543838aae 0x21dc05480070fc2))))) (q (q (q (q (w 0x341c3f343af87da 0x44c6c443cb800e 0x75e1d381d688c7 0xfb4205801b0492) (w 0xb3c13c44b790ee 0x3714360803b0d3a 0x1c3c3ab44d3815e 0x16f416784dd0a12)) (q (w 0x134c0488acb1b82 0x39f46e88c910856 0x12dc222cdbb088a 0x8ec03d8b31075e) (w 0xfb4205801b0492 0x4844f943af90ee 0xebc3f68847096f 0x21dc054823b000e))) (q (q (w 0x1dcc3bb826e875f 0x6c648848f0526 0xfb4205837106de 0x9240c6816304df) (w 0x102c19583290152 0x9bc3f0416387da 0xebc12481630fda 0x21dc11d807b000e)) (q (w 0x143429c880e82c7 0x20341d383ad09ee 0x94c09584e71b76 0x18f45cf85b50b62) (w 0x1fc41c782a90ab6 0xca411d80070fc2 0xfb403d81630816 0x94c2738e06831b)))) (q (q (q (w 0x8c41c582a91a92 0x102c20680ab00e6 0xfb40eb429387da 0x1c0c68293088a) (w 0x1034205801b0476 0x63603d8b3107da 0xe241c7838b04dd 0x102c206823b031a)) (q (w 0x58e1f6807b02c6 0x94c70381c1061d 0x75e284816a831b 0x109413a8277059e) (w 0xa84153870c84df 0x58e0b187da871f 0xc7431e43af94ea 0xaa4269c4e7088b))) (q (q (w 0x18863ef84df8716 0x137c1f6815b0ff1 0x14dc3f5415b8c42 0xeb4095850d09ee) (w 0x16c46dd8253074e 0xe2431e8b9f0b6a 0x1fa41c582a90ab6 0xebc0ad83290fbe)) (q (w 0x21dc05483ed0816 0x137e003807b0476 0xebc23f823d1005 0x58e0b184df00f6) (w 0x35241298b2d0275 0xaa41c4863d0b6a 0xebc0ad81630716 0x21dc054840b0036))))))) (q (q (q (q (q (q (w 0x8ec03d800707da 0x159427b415b8fb6 0xb2c78a41638a96 0x244565842b04de) (w 0x2460578c91000a 0x24211dc0950fcd 0xdd436186fd00fa 0x12141f68e0f0ea2)) (q (w 0x18bc003832b0902 0x1034205801b02b6 0x1f2c3ea807b07da 0xca40ad847f0df2) (w 0x1f4a03dc3ed0816 0x1ec0ad847f012a 0x24609087d280f7 0x1eca03dc07b0fb9))) (q (q (w 0x2c7403d4095823a 0x1ee3ee847f02b6 0x56e339822f1709 0x116c228847f0fb6) (w 0x27cc3f6422f80f6 0x9be25b87d2847b 0x103c054823d0476 0xfb46dd845f070e)) (q (w 0x1ec21e847f000e 0x222211dc22f0122 0x2cc05c800d00b2 0x1f1c3e984b7047b) (w 0xe9c00389cf0186 0x8be3e4822f0476 0x23ba11dc05901e9 0x8940de43af81b2)))) (q (q (q (w 0x116c3e944df843a 0x3f404d462180f6 0x103c00e86991596 0x1cc118807d04ae) (w 0x1ae204dc6df07da 0x3f6423847f0ce6 0x2dac3398a5b101d 0x18c640986230566)) (q (w 0x18c431bcb1d0fb5 0x1884228847f1a5e 0x366c22c87550136 0x1ec21e822f090a) (w 0x13441508b3c8c7f 0x296c11a880f04aa 0xacc19686730d32 0xfb44098623081e))) (q (q (w 0x201431f845108fe 0x204c00387e10312 0x11643aa809b0c42 0x1ec21e84851b36) (w 0x114423f8631045e 0x11643aa809b0c42 0x10f411784851b36 0x188423f863700f6)) (q (w 0x3f631080fd0567 0xe1c3bd8d2f081d 0x123e21e8dbb091e 0x2e2c3b7809b0ed1) (w 0xfb4039843d091e 0x188415980fd0137 0x4ea07ec22f00f6 0x19fc0e842b38dda))))) (q (q (q (q (w 0x1f32247c7cb0f9a 0x11fc24746218252 0x2a46c4448f81fa 0x18de33a84c68c63) (w 0x83c45280a913b9 0x48423f82a901aa 0x83e00387c70f96 0x48410786370fb5)) (q (w 0x1ec228847f091e 0x1f82107c0fd045e 0x30d2247c7ed07c6 0x1ec310845108fe) (w 0x70403f463781fa 0x36241e5463f8392 0xf2e06180a90122 0xe9c154842b1252))) (q (q (w 0x10f422f8dbb0c6e 0xfb407e84b300f6 0x16f222fc22f041e 0x117c04d41d783ae) (w 0x83c07e84b300f6 0x51c4ce407b845e 0xbdc0de409b8bde 0x1ec3ee40fd85fa)) (q (w 0x83e061886280f7 0x8be1f68eb10819 0x21dc05484630979 0x16f217bc8630186) (w 0xbf635184e10882 0x24a4207801d1e56 0x6243ed445f919a 0x1ec03682f708b6)))) (q (q (q (w 0x118e2bb888a8313 0x19142d781fd12a1 0x17ac2b583dd1bee 0x12a4258837c89c3) (w 0x137c2c585aa8c6f 0x19141c982bb12a2 0x17ac311856b0c86 0x117e118845e8c8b)) (q (w 0xbf20c4c1890f99 0x103c12b82551b52 0xe843b283cc85fb 0x8bc08a8d2f0702) (w 0x12f443b84b90816 0x218c1f684270072 0x4541f387b4845f 0x18dc0ad465786ce))) (q (q (w 0x1f1c3e486730c8a 0x116c22880070fb6 0x191603d8189045e 0x624117845b0fb5) (w 0xe472e466380f6 0x327a355c4270d0f 0x1922356cd251d56 0x8942b681af03b6)) (q (w 0x1f2c0da86730aae 0x1ac33184510186 0x1ec0c4822f10c6 0x1ab43eb46b180da) (w 0x117c6978d9b10be 0x191433186b1018a 0xd1401c822f08b6 0xfb40c48863084e)))))) (q (q (q (q (q (w 0x18c443b418980f6 0x117e0618c92845f 0x8f6061806d047a 0x1f4a318c20b11e9) (w 0x6243e48863047a 0xca408c423d80f6 0xf942ab85ac8c8b 0x1ac6322840e8cc7)) (q (w 0x7431d84e71e55 0x96420785b5046a 0x92a359c3ed04aa 0x1540e481c100fe) (w 0x2dd41d083ab1c0e 0xa4c1298d3f0e4a 0x1aa43718e5d0462 0x23c05686950d32))) (q (q (w 0x1c1f682a90d66 0x6243e941c98072 0xa4e1538e088497 0x1f6a1d5c2471a05) (w 0x83c68943e387c6 0x1ec00386210f8e 0x49c3d9420f8496 0x1ec1e588628c43)) (q (w 0xfb435843cb8312 0x109c0e48007091e 0x624125807b10c6 0x8f410783ed0796) (w 0x741538df08497 0x314466825505fa 0x1034207824b0462 0x109c01c81c90796)))) (q (q (q (w 0x62411e820f10c6 0x1ee03d800707da 0x1f720c4c45b05ed 0x14fc4cd407b80f6) (w 0x340a0e4cd030bb2 0x7b40b5420f847e 0x195416b81d6847b 0x1d6a0ebc27504ee)) (q (w 0xa3435785bd0a0a 0x185c32c8a471e0a 0x47c07d87d28497 0x6ba07dc07b090e) (w 0x51c6bf85510436 0x3ee07d806c851b 0x1ec24384b71035 0x340698d1285ef))) (q (q (w 0x48417b80b30172 0x121c03680fb1036 0x218a07dc7c900f6 0xbde07d811f1b06) (w 0x218c061823b0019 0x47c17b80b30172 0x1f243e680fb00da 0x5ac3818b9c81f7)) (q (w 0x142c0f8803b02d7 0xfb42158dd704f2 0x1c03d82d1091a 0x142c0f8816a8477) (w 0xb443308e370752 0xfb42138039000e 0xc5a0b5c07b10c6 0x121c13742f78382))))) (q (q (q (q (w 0x34da137c06d00f6 0x3d043e542fd81fa 0x14e40d543cb8122 0x484689448f82f2) (w 0x2cc05c83ca896f 0xf2e03d848704de 0x30c354c0911b11 0x1ac60488d128d5f)) (q (w 0x6ac42184cf19fd 0x51c2a8848f09f2 0x16444488410bde 0x1a8c1968329001a) (w 0x21dc207838706ea 0x9bc05480b30172 0x2b2c0618425018e 0x12341e582d10476))) (q (q (w 0x3ec1f684870916 0x15fa137c06d00f6 0x390c18943cb83ea 0x19842bd8a1d042a) (w 0x5a4537421589a2 0x16f410a82d30ca6 0x32436c809709a2 0x218a0b4c453070e)) (q (w 0x856036826f08be 0xc4e43180c30d61 0x34d4325859d0705 0x134395820512a2) (w 0x1ac11f85eb075e 0x6243e587db001a 0x103c22883290626 0x2a405980b910ee)))) (q (q (q (w 0x218c061806d042a 0xfb41378427068a 0x3ec137816b00f6 0x1c71d87de809b) (w 0x1ec24387f90fe2 0x324c3ef4189809a 0x81605480c3000e 0x6241f68863081e)) (q (w 0x8144314215809a 0x155c32b8168840b 0x1c0c035803916be 0x3a243fc8d9b0da6) (w 0x7243fe83470652 0x21dc43180c3068a 0x1fc41f68427040a 0x62410a80070fbe))) (q (q (w 0x5a603d80fb009a 0x362405483e515e1 0x8ec3fc80c30242 0x5a40b5847f090e) (w 0xfb407d804d0fbe 0x3b2026c07b000e 0x103c07dc0a90122 0x121c1f6806b01aa)) (q (w 0x114463d416980f6 0x484205880b08fe 0x121c1f681691016 0x5a600387c700f6) (w 0x1ec2438e3b0fa5 0x81605486a88313 0x5a40c486451015 0xb8a0b4c07b090e)))))))) (q (q (q (q (w 0x18ec12c81cb003a 0x5a43e341898552 0x1a643924169800e 0x103c20580ab015a) (w 0x92c0c482d8842b 0x1c6c3a886f10e5a 0x3a0c20484570e4a 0xea410a81f50c2e)) (q (w 0xfb421380391806 0x2ac056894e8313 0x24bc2068d3b148e 0x300c01c81f50312) (w 0x185c4308863084e 0x13403d800707da 0x1aac207418982d2 0x5a402683ed10c6))) (q (q (w 0x109c1a28e88842b 0x72211dc16907da 0x12fc421424b91fa 0x39fc50e866084df) (w 0xb8c1538d3e85c7 0x1f4a171c3870ea2 0xd1c171431388a6 0x5dc13742e38072)) (q (w 0xb2412a827b0612 0xea432c86610b6a 0xc4c1718e1b0742 0x30c1c3840916be) (w 0x7243eb426f8072 0x44c61987da8393 0x155c1b383c5097e 0x30ca171c71d00d6)))) (q (q (w 0xb8c22988470e82 0xca40e483470f9a 0x9bc0618345070e 0x1ec1f68863084e) (w 0x8540c48169009a 0x218a0c4c7cb0476 0xfb420681690d56 0x5a6036804d0312)) (w 0x1d342de85090699 0x9dc13a87010caa 0x626246842503ae 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,544992735355641897),(5,116560313360519),(11,1148544910854865062),(15,62871669684270893737582734),(19,66800826099900788803485832),(32,122060220211335),(38,544992735355641908),(43,127556637565063),(46,1040456870329131143),(48,959381083127947397),(54,756671264831758421),(56,9799016580),(57,391858251249393671),(60,67102983767830900373586054),(61,567520080482197589),(62,15089828512194930057237),(64,123708011618464),(65,99516540960900),(68,12148015237),(72,1319008),(74,1318928),(77,1031427681043259561),(83,118209647952019),(113,14429642884),(125,82472499675157),(126,12819292332),(129,119859586490514),(140,15101100201),(141,73752887536048240099328148),(173,1148557008100360373),(177,1139536612960837796),(180,544992735355641910),(181,36573843389496063555018807),(190,74357498236005667501957255),(196,2576101254568388528525618132090886),(198,2028401911310838193864330094723078),(200,14905261980171605827628),(207,117110941851817),(210,110016824845891427021455428),(218,1148518521837527190),(219,140200014872745),(221,9003038032051945513128),(232,140754602934455),(236,77380587606836832189685934),(247,30239925592079),(249,1436703261813415940),(258,92918799663125),(260,131401304367238),(263,1040432131384615062),(265,139103590449316),(268,9445602264933461205152),(269,106115355779241),(273,140754602934447),(279,6235720155323754537045),(286,10847144917140509089798),(293,1040432130579153028),(295,1639370194458026028),(302,103366241058964),(307,9445881522748464226476),(309,574473396463276071850569334837),(317,104465886920854),(318,1107989974220185766),(321,1107989974220185750),(325,1099008066954502340),(326,1031430429688012936),(327,30829748429675369062522886),(328,4058752127206894788649),(329,454899300049502253),(344,110016861721360227189096492),(345,14315123785353289572356),(346,98531217871284161563123718),(355,1148555906575147156),(366,1432213955031851062),(368,106115690905654),(371,12953575596),(372,140200686117036),(376,12953239688),(377,69825297276990),(379,292766964148117536),(380,140200551833772),(382,12282331302),(398,67623992074276),(407,3099395315889445421062),(417,125359158239381),(420,1824013929413140486),(432,563005484933021741),(433,125909182496964),(442,224306412503116),(444,138553499295956),(453,563009333223759925),(455,1819489987679658030),(456,127557107761288),(459,1121517267924459668),(460,8744801651410431770822),(469,1040432130579153043),(472,69824827482127),(475,1153051262549876912),(484,563003284902903825),(485,1648378493358686271),(491,123709689569425),(497,140202833535100),(524,120960574849172),(528,34088551882774),(536,122060220711062),(539,123709488226454),(540,9408852905719624155286),(544,15053110685878018875453),(545,52232909922324),(546,563000534983155748),(549,74357940935342691024781490),(559,11342610455),(560,3542193746401240399948),(561,1076417492459233350),(571,4021840609816753848364),(574,2040001),(591,9445881522749001441487),(603,15100878998),(605,864790642713690166),(617,37782953708079374922121269),(623,12483698857),(624,9445872513899539570869),(635,1062977070777794724),(638,1153061709118496958),(650,9187550532977523703905),(654,1071984270166769830),(656,563007134804648013),(666,1121527164602982497),(696,76473561146694288360972484),(697,1008875592206434356),(702,140203236565158),(773,1153058410180968631),(774,16980582615),(776,17181909224),(777,4649007398023202455628),(784,15100813328),(792,105015239254048),(795,17114587340),(799,2951681734118866010120),(804,1153060608667254972),(806,140202162692231),(815,140203236565190),(817,1153052361591488681),(821,1153061708313116862),(822,113260906021007),(823,631423777755100336306609701014),(835,3136266277794537988117),(840,213856219611140),(841,1157563659410440256),(842,216055242866692),(843,243207025469734916),(844,218254266122244),(845,414377898519330836),(846,213858904293420),(847,222652312633348),(848,3318039),(849,224851335888900),(850,959366236768223379),(852,92918800089184),(854,9408979015304477073461),(855,92918665445399),(858,2361457992901419450412),(859,77380587539282838314983444),(867,3318037),(868,3350805),(872,1143996227424780340),(873,3350807),(876,2028481148843450010019422204518406),(878,3318043),(883,441397847418920998),(884,3318049),(888,3252517),(892,1148557008570138820),(895,3689754181594427990037),(897,3350823),(898,216057927548972),(900,217707194990636),(901,17531416866987303042596868),(902,222105241501740),(903,224854020571180),(904,8191223664072585445536),(908,213861052039244),(911,9261364533069216522436),(923,77380587534764394274947232),(925,3219781),(927,8117378109642684268596),(928,12953329760),(933,3285319),(934,3318087),(936,222657145061452),(937,218259904036963),(938,217709342736460),(939,224307217989731),(940,216060880781411),(943,68723436593188),(944,3285329),(945,3318097),(950,3318109),(955,3318111),(956,1040435979809554582),(967,77682671420237203461447816),(969,3285357),(974,3984965149811403989012),(978,69218862368708617372147772),(979,3984965149812410720297),(980,3837377668281373466665),(981,15503990919),(982,138542827675701),(983,18135842856281024290144260),(984,125908377272456),(1018,9445746397715198877729),(1019,106115557138606),(1071,463924093772251215),(1072,69827377741886),(1073,51682885672982),(1074,563009333223923780),(1075,8523332619641111781512),(1076,3837386676579804168214),(1077,1071984270166614182),(1078,1153061708313116883),(1079,67624126308374),(1080,123710025089228),(1081,51682885394454),(1082,9445881522748330311893),(1084,1148541614467727510),(1085,17114521810),(1086,1237124),(1087,135802303979668),(1088,117112082702469),(1089,15100993684),(1090,1067469668241670228),(1091,1134995625105686592),(1093,495453140528439366),(1094,9408979022452780179644),(1095,120960574963893),(1096,51682885673030),(1097,140752589668572),(1098,106115691372716),(1099,9408852909568585900192),(1101,123705125666952),(1103,140200551858348),(1105,17181909161),(1106,140200014921878),(1107,9335151507164830122180),(1108,9003074083391570215081),(1109,127008023134358),(1110,135256373731543),(1111,69826371108947),(1112,136905708437673),(1113,1099002018432434381),(1114,9445881522748867313852),(1115,15101255815),(1116,572024229194113079),(1117,8412724170455587283040),(1118,32989040255012),(1119,2097401),(1120,9999908916),(1121,387322213545590788),(1122,127005338443912),(1123,120960574922900),(1124,1153027620096778400),(1125,140752589652128),(1126,30240126828564),(1127,136905640345652),(1128,136905574121655),(1129,1153060608197492924),(1130,3320765255823988736044),(1132,1148557009240989885),(1133,140754200461495),(1134,1098995419684708499),(1135,1153027620231151785),(1136,118210855846020),(1137,9445881513402212679855),(1138,1157564204669730870),(1139,9445872513898734166197),(1140,140754602696880),(1141,1121523864993710215),(1142,1148522370866495638),(1145,31131979875570177766735876),(1147,1098981675453816980),(1148,105015844151461),(1149,1153060607593390268),(1151,855784546259771542),(1153,1153060607592603709),(1154,47834460618772),(1155,1013428127349784711),(1156,123709488152726),(1157,69825498669118),(1158,1139534415481462938),(1159,7010483406423381401742),(1160,9445872507302470000816),(1162,46733808001044),(1163,17114603728),(1164,127005405552775),(1165,9445746390018014355616),(1167,8560158544446727987336),(1168,4685909891719199383574),(1169,968374537145335958),(1170,12282159236),(1171,106114214838408),(1172,32989040254996),(1173,10067542161),(1174,10738647185),(1175,69827377725500),(1176,571992890495352870),(1177,572025878327337013),(1178,127557107744904),(1179,127557644689544),(1180,68725651243059),(1181,105007051849766),(1182,572010484829143110),(1183,16980582631),(1185,4095636601008770613294),(1186,140204444647656),(1187,572008834085085206),(1188,38387195238940657437827113),(1189,9445881522749001547998),(1190,3320765255821304053764),(1191,2140029502323630850052),(1192,139100905971886),(1193,17181712606),(1194,3689754181594427990020),(1195,554002134774620196),(1196,572010484829167686),(1197,34088551882790),(1198,3837386693623106936873),(1199,15369773189),(1200,81919790981188),(1201,68725181653069),(1202,9076897063191639670932),(1203,604186074354943536038968729682),(1204,3837377660034230853670),(1206,571992890495377446),(1207,77380034150464824210858076),(1208,896286151345365074),(1209,69822679752751),(1210,572025878663045180),(1211,752170961121763378),(1212,76171329511625752231428244),(1213,9445881521099734106327),(1214,77380034150470326601253037),(1215,1153052362061512877),(1216,77380550686333686760734924),(1217,140204578291884),(1218,135254628819094),(1219,114905475416096),(1220,69827377856604),(1221,7821982504282990583861),(1222,4686035998007666155573),(1223,118210453495989),(1224,77380550686333686760472748),(1225,8191322751502737924134),(1227,563017029805252677),(1228,9076653868811292082326),(1229,8560329705973257527465),(1230,1098981675453816996),(1231,1040433780048076967),(1232,105011884277870),(1233,81919790981202),(1234,9003042535651304448173),(1235,67623992074260),(1236,130300517253180),(1237,4058752127206357917734),(1238,563009333223923732),(1239,68726725247027),(1241,936841641964216462),(1242,68725651431484),(1243,563000536661000252),(1244,1108007568553975958),(1245,9335151507164830122148),(1246,382843355278901268),(1247,1098977826827509908),(1248,9335097462319832473764),(1249,69825297104947),(1250,609126650398519927660924878935),(1251,1148553160883396798),(1252,122602056810528),(1253,108308070047826),(1254,9445881522749001547966),(1255,47834460635158),(1256,38387896237737305700835372),(1257,30240126844950),(1258,8560320698775009263749),(1259,572010485164728352),(1260,1121531010141839510),(1261,563000534983155732),(1263,1107989974219931699),(1264,1148553160883421371),(1265,292766963879641105),(1267,136905708339413),(1269,140204444541154),(1270,1228945),(1271,563017030140862524),(1272,2040033),(1273,11342708884),(1275,136905708339381),(1276,1013430876867526816),(1277,120960573808661),(1278,8302025743298712887456),(1279,486445941139071012),(1280,88515048620092),(1281,633901773121805018082743582889),(1282,1153052362061488304),(1283,16712122612),(1284,140754200477925),(1285,9445804950009323200717),(1286,1153027619761283232),(1287,1121530463204942039),(1288,1148549312122667180),(1289,127008694296791),(1290,118210789040275),(1293,1107994922022486151),(1294,38387490413869084560539692),(1296,127558449922184),(1297,17181909223),(1298,136905708437735),(1299,1098977826827403397),(1300,16712007905),(1301,1153027619761332384),(1302,1153045214430601376),(1303,9445872513900344090685),(1304,1121524412534521910),(1305,140750441906336),(1306,1153045214564835488),(1307,9076838540034976899143),(1308,105011884302430),(1309,10738647173),(1310,1121517267790217349),(1311,136904567349431),(1312,16711999717),(1313,16711999713),(1314,9445602264932722991264),(1315,69825297096763),(1316,1148524020133937318),(1317,4949452701291341344343972727504932),(1318,103366240837765),(1319,9076843046387409870919),(1320,1153060609606852796),(1321,117111143178419),(1322,9445881518900173889726),(1323,140200686035104),(1324,124807187701924),(1325,1153061709118496990),(1326,124806717800596),(1327,9445795929613512597664),(1328,127008962699430),(1329,1040432131183132807),(1330,77380587570812985120686244),(1331,125906229543045),(1332,1108016912255041711),(1333,1107986125795221654),(1335,495453140528439334),(1336,1040435979809628310),(1339,1148518522441531542),(1340,544992186539229222),(1341,1148524020133961878),(1342,140203236270257),(1343,127008694124680),(1344,1153045212618424492),(1345,139101174472878),(1346,9076870068535266418886),(1347,319785261900906500),(1348,106115154362518),(1350,69827377872958),(1351,127008693616775),(1352,9445881518899099844780),(1353,9445881521099733975103),(1354,17114259637),(1355,1153061707843354796),(1356,9445881518899099713708),(1357,140202833862860),(1358,77380587633871627382128813),(1359,1148557008100319413),(1360,1148518522240204950),(1361,14295408774),(1364,9445881513402213130416),(1365,9445881513402145570985),(1366,100615448576132),(1367,959366238378991749),(1369,140202833838287),(1370,990909028157669508),(1371,9003002017000365129797),(1372,1098981675319574661),(1373,4612172464368527310884),(1374,3136320334185749331972),(1375,382843355748802580),(1376,9408979023552627589310),(1377,77380587534779238151790760),(1378,869298093987987519),(1379,495452590638030889),(1380,490942942623146004),(1381,47832917008403),(1383,53332421550148),(1384,572010485097603104),(1386,140204712845502),(1387,1153061709319692478),(1388,8560316187477793742984),(1389,3837314625581896466439),(1390,1148540514956067020),(1391,9445872510600199241915),(1392,4575080794195117850668),(1393,4575067281746565644332),(1394,140204712845505),(1396,3837386691973973729321),(1397,139102516822221),(1398,247725470047715335),(1401,1148524020469465248),(1403,14899929223),(1405,175375997321260),(1406,4648867771589467684908),(1407,4648867771589669011500),(1409,118211393142934),(1410,68725651243067),(1411,9408965508355497582782),(1412,69827176046639),(1413,69825296998447),(1416,2361444477154332344336),(1418,405368501919383568),(1420,1148557009711120606),(1421,1153061709319749815),(1423,1148557008100319422),(1425,1148539963723669685),(1426,3837386676580274069545),(1428,247725470584791078),(1431,68725651152941),(1432,68725651284027),(1433,1004420927289540672),(1434,468430992672219143),(1436,77380661429843023692267622),(1437,486445941273698340),(1439,3837386691975785865248),(1441,139105067081937),(1442,77379185420048368298098742),(1443,1135029716073300092),(1445,9445881511203122577584),(1446,486445941273698372),(1448,184724061036560),(1449,468429892825489444),(1450,968378385771675814),(1451,1121518367436087446),(1452,5192923322692562900758818080989252),(1453,37480722140567033904218156),(1454,69825297104955),(1455,69825297129531),(1456,141295700901952),(1458,1153061707843354814),(1459,1071984270166999255),(1460,140203236540631),(1463,572024229395554336),(1465,1004420926618452022),(1467,108312969494662),(1469,468396903785209861),(1470,1148555359436914878),(1471,127008023158934),(1472,468412297619251205),(1473,1148557009576755388),(1474,1148557007965880501),(1475,122604070346814),(1478,9445795929612170174575),(1479,572024229395554366),(1480,69826370846779),(1481,76171329655755785862004884),(1482,12147736630),(1483,572025878461554743),(1485,1035953266741813289),(1487,68725584339004),(1488,1148553160413692070),(1489,1819489987478298665),(1490,571992890025566240),(1491,9076843046387410460847),(1492,140204712566957),(1493,1153027620096893104),(1495,4648863265240792809516),(1496,1148544913472413846),(1497,103912372674652),(1498,9408947493957323702462),(1499,118211594346631),(1500,1148557008100057269),(1501,314465183056012789434441646124),(1502,50583642480708),(1503,1148553159809441964),(1504,4095636594411230838790),(1505,563017029805285453),(1506,463926292258414633),(1507,140203236368577),(1509,127008023117960),(1510,1786065),(1511,1153060608197230779),(1512,9445872513896452366510),(1513,633902378211985201893505482950),(1514,9445881518899099721900),(1515,1824027674583752780),(1516,572024777003687974),(1518,563003286044188704),(1519,14967038156),(1520,140202162446514),(1521,12953534641),(1522,9076798001593969074199),(1523,9297978721614351212598),(1524,119861197504711),(1525,118211795656837),(1526,68726725247067),(1527,127008492937366),(1528,8560316187477793636484),(1529,9187519004480523124904),(1530,127557309087877),(1531,8560316187478465282246),(1532,3837386668332997222436),(1533,936857587298787463),(1534,112713230590085),(1535,122060220588167),(1536,1040453574142902404),(1537,69827377872990),(1538,140202162446517),(1539,77380661402830224840327313),(1540,9408974512256620175567),(1541,1153061709319676109),(1542,1153061709118619823),(1543,604181540181999570305777287332),(1544,562985690770808864),(1545,4021863141561068068946),(1546,1468220762757849127),(1547,4021840609817492029444),(1548,269901155104287026273338302525),(1549,4021863141561068118101),(1550,68726255427661),(1551,463906499438460975),(1552,292766964148076561),(1553,140202431144134),(1554,42374132388109497791028127430919815206),(1555,563017030878896181),(1556,140752589545632),(1557,1035945575395221638),(1558,9335178535360133865692),(1559,122601385640006),(1560,1153060609606852828),(1561,139101174423712),(1563,9445777926760882086064),(1564,609136323133309965396133789758),(1565,1108007568553951415),(1566,9408979019154983493822),(1567,17114800360),(1568,1310855),(1569,10134536324),(1570,17181909221),(1572,10738630791),(1574,3689691126247949647876),(1576,68916630846258663591673988),(1579,468400752277233669),(1580,959370086871089300),(1581,9003056068993060610221),(1582,9003074085041173471396),(1583,17114800357),(1584,1108003720128938134),(1585,1044962121573073092),(1586,1098999269787607236),(1587,1099004217925476562),(1588,1035925232349929606),(1589,1153051262550024368),(1590,563003285842878496),(1591,563000535318634528),(1592,140752589668512),(1593,463901001544704022),(1594,1121520017173348560),(1598,9076870068535266394319),(1600,17114521813),(1601,549493036112338997),(1602,1153061707440578750),(1603,12953239700),(1604,1040449725517054102),(1605,70126147096801536703266948),(1606,140754602696873),(1608,3209981195393813356548),(1610,125908377288852),(1611,140754602811582),(1612,140204713099439),(1613,571992890830938160),(1615,140204712976574),(1616,17114800372),(1618,1098995421161300116),(1619,436884902143926289),(1620,1108007568553951367),(1621,139104932921559),(1622,1121518367436087431),(1623,9003038028203050582164),(1624,1108003719927357575),(1625,17114800359),(1626,123709689569486),(1627,4686035998007800373303),(1628,81917643235378),(1629,139102651064525),(1630,106115489988780),(1631,70126110207823037835837572),(1632,87970997764231),(1633,121506840191070),(1634,1044962120297414791),(1636,125909182636167),(1637,1153061707440644256),(1638,1012666387416795292665098059782),(1639,9445795942808658780335),(1640,125908847075509),(1641,127557309071529),(1642,9445804952206936891567),(1643,15369674899),(1644,1013430876397756576),(1645,1071984270166909094),(1646,1153045214564843713),(1647,571992890495352854),(1648,1121531563521925289),(1649,562985691106394148),(1650,15503909011),(1651,1153061707910340784),(1652,2597141),(1653,125908377288885),(1655,1108007568822427798),(1656,9003074085041039106244),(1657,8560329682331811217544),(1658,10738647175),(1659,12282232967),(1662,140204712960220),(1665,1040432131183288470),(1666,117110136520868),(1668,13221675141),(1669,136904768659639),(1670,16711983287),(1671,626473226745202394264494555204),(1672,1031424932129833108),(1673,11342708886),(1675,423386197419933718),(1676,12147925126),(1678,1031427681311695017),(1679,1040435979809603750),(1680,9408911461862038323398),(1681,1837528577726980174),(1683,38386715538020300621275180),(1684,604186074354943536044875022504),(1685,1044931332160127112),(1686,1148541612991152304),(1687,1842018980395655174),(1688,563003285440069692),(1690,77380587633871626241040558),(1691,12752183462),(1692,927845989125062799),(1693,563017029805056045),(1694,1098977826827509893),(1696,122060220711095),(1698,16617114660564635238629881849370001412),(1699,563000534983090213),(1700,563000534513369133),(1701,391858251249369095),(1702,1468229559052197894),(1703,82473305383048),(1704,572017632325853246),(1705,572010484829167638),(1706,549493036448129074),(1707,1148541614467629239),(1708,1108003718115508390),(1709,136901010202788),(1710,572017632124526614),(1711,140203236565207),(1712,9445881522748867059900),(1713,9335097462319832539309),(1714,544996034964398118),(1716,8560104498502420471974),(1717,9261373532570748764310),(1718,1153045212618539184),(1720,1121523864859746468),(1721,572025879535558743),(1722,563003285574426644),(1725,127008694321367),(1726,15503909074),(1728,122606351818844),(1730,16711999701),(1731,563003285440184340),(1733,572011034853392434),(1734,4685909891720273322016),(1735,114905475432480),(1736,10738647061),(1737,1153061707440644241),(1739,8486529173794392449040),(1740,454893802491289620),(1741,1837521980522930254),(1742,4464575992129231691817),(1743,31435871794153345201283110),(1746,463926290647785513),(1748,454892702778163205),(1749,9408979023553500029150),(1750,2072825),(1751,33539064520742),(1752,3837386668333064380454),(1753,1153060607593193645),(1755,1044935730206638215),(1756,9371702663459204046949),(1758,633902377325937933076073472041),(1760,47832447107091),(1761,563017029335531597),(1764,14315123789751604518916),(1765,118209648001171),(1766,8412674664949647474820),(1767,1013427027099844741),(1768,563017029805154349),(1769,10256777048639016419346),(1770,69826371084375),(1774,53332622811168),(1775,1121530463003271337),(1776,1044935730676441223),(1777,2576140873486050001007670894960677),(1778,30829305680793252013326340),(1779,8486529194685113376822),(1780,191870819483724),(1781,5132024096773881398442093855252616),(1782,1071984268623061157),(1785,572017631654699070),(1786,136905774579814),(1787,1153060608801571021),(1789,4058752127205888016406),(1790,122060220588179),(1791,633901773675279406685503455420),(1792,454892702778335252),(1793,9408979023550479843517),(1794,1044931881915957381),(1797,8560329705974398263431),(1798,234199826416320516),(1799,1783478785128718412),(1801,14765695109),(1803,572025878663061566),(1805,3763541157889266212870),(1806,463904850171043881),(1807,3837386668332997222408),(1809,8412674679793054531752),(1810,9445881521099197178046),(1811,3763487110841554223108),(1812,4095636594410358423596),(1814,423386199232012307),(1815,10738630803),(1816,117108727005331),(1817,118209782218888),(1819,572008833883758630),(1820,15100993672),(1822,454910295165779973),(1823,38387232159450402621153321),(1825,468429893160902701),(1826,17114259622),(1827,1842007985816510510),(1828,240188478282967622498522669102),(1829,127557309087889),(1830,38387232159441056772317225),(1831,123709488275639),(1834,9408911464061128679632),(1835,68726725238869),(1836,14899929286),(1837,1004372540053184550),(1838,3136189716049103593478),(1840,69827377856572),(1841,2576175538225075449395465706487852),(1842,454896551270432809),(1843,572010485164728400),(1844,50583374045252),(1845,810742502202318997),(1846,2109625631958914394985129966616580),(1847,572024229798355023),(1849,3837377666631099293704),(1850,3837377684775725506565),(1851,4464575992130506661895),(1853,143617668984422448746939432964),(1855,1819524072808636460),(1856,982955826473883111824445194263),(1857,563017029469773901),(1860,15101116585),(1861,247606143699950353152745816070),(1862,725148265993715797),(1863,554003234286264358),(1865,14647106637931078631428),(1866,14610114074992051601452),(1868,468430992672546863),(1869,117108055801989),(1870,1824002384541089808),(1871,1148555359436857534),(1873,2398355985748178935849),(1874,25994192765705135744663556),(1875,8191250673024153862279),(1876,9335115478367811158180),(1877,105014568083509),(1878,14647097629632178044934),(1879,98531291680769657035685929),(1890,1148518522441482390),(1893,572025878461669447),(1894,572025877991931983),(1897,98531217857769513719308294),(1905,139100905971776),(1927,572024230267854903),(1928,16980598910),(1929,1153060608197492862),(1932,292763115857453076),(1935,3689691126247949672454),(1937,274854124593148583168899940393),(1938,6752319076777224814644),(1940,4575080794195117875246),(1941,30226281806164425760096260),(1942,243207025671061508),(1943,901257829137542566309928443924),(1946,15053115172981817532478),(1949,454899300049461268),(1950,30831187487404843432730630),(1955,382836208453361669),(1959,127008694124740),(1964,16980123831),(1965,1153060608197394608),(1968,2576009637333004807194080471728132),(1972,4612172457768839995430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95c1c3801d1299 0xb5c79a41c9881e 0x71c35186990e12 0x7220ebca47003a) (w 0x30c062806b01f6 0x122c24681890856 0x1cc1188007090e 0x5a4026807b07da)) (q (w 0x9541c381d68393 0x75e118840f04ae 0x1fe0e681c300fd 0x45c03f863f04a5) (w 0xb5c16a84bf0e12 0x366c79a83a10762 0x1b94448823108b2 0x1a4435380550d52))) (q (q (w 0x2a4056807d0d32 0x218c06180c503ae 0x1c0e4889102d6 0x13403d83ed00e6) (w 0x1abc215405582d2 0x8c400384870312 0x103403980a900f6 0x1340b483ed00aa)) (q (w 0xdd42688d8a800f 0xe841c08d4d0662 0x218c06182050972 0x1d0c3a780071122) (w 0x102c20680ad00fa 0xfb4039823100aa 0x1b40b4804d00f6 0xf6c19b8364800f)))) (q (q (q (w 0x1560e786b4809b 0x116c4eb406d83ea 0x1fe00387d880f7 0xa040ba8d1912c9) (w 0x17942fc823f01aa 0x25444bc416980fe 0x19e4305416b84c2 0x2f740898d128313)) (q (w 0x233c4f887f9090e 0x22c20e4c0070ffe 0x1c0b487ff0bf2 0x7260b480d50392) (w 0x6220e6c5c71e49 0x72440181cd0ab2 0x1c0b487ff01aa 0x6260a189c082d3))) (q (q (w 0x34aa0e4c5870a35 0x5c40d641cd8aae 0x12a41be41d7843a 0x856254866a840b) (w 0x6f211dc6831861 0x254468e8a591382 0x15440d581af03f2 0x28a2137c14700d6)) (q (w 0x155469542e38aaa 0xd1e6c387d28627 0x60a1b3c377197d 0x98c0fc8ad90096) (w 0x1ac2ac8d5b0356 0x179445885f50b9e 0x210c49e8df48707 0xdb419484ed09a2))))) (q (q (q (q (w 0x17d41f681210b46 0x1240d680f50faa 0xd141b3835d0096 0xe0c095814517e2) (w 0x172c2fa86110f1e 0x100c2ac88b100d6 0x1fc2f281690846 0xd9e01d8e2682d3)) (q (w 0x6f21c1c5f519c1 0x98412e8241027e 0x2a040ed8326875f 0x5a43e443b18246) (w 0x10960248ea682d3 0x2a621b0c2ab06c1 0xcd427b448f97aa 0xbec26f44cf8ace))) (q (q (w 0x11a4238837c8a13 0x16761188cde8ab3 0x12dc07b802b10f9 0x12de03581210232) (w 0xda41b683b306b9 0x18ee2bb851c8c17 0x167406380c50319 0x18fe11882a905a2)) (q (w 0x13e2322c01d157d 0xe2a329c5bf0b96 0xaa4698825309ce 0xf3232ac23108b6) (w 0xe9c1b34657822a 0xfb4215886304ee 0x383c15a889086cf 0x202c2ce8848856b)))) (q (q (q (w 0x214432a88148d47 0x35435182a912ea 0x12dc06181690cf2 0x268c079465580fe) (w 0x1f4c22d83ed00d6 0x3cc05489da8d47 0x116c0b482a900d6 0x195425b86a28d53)) (q (w 0x1a8e33c88488cab 0x1f6a355ca1b0019 0x17846ef46558caa 0x18fa357c07f0caa) (w 0x5a426c86a3030a 0x195403f84b71016 0x14d40c141698d5e 0x6bc0d583130b32))) (q (q (w 0x33400680630292 0x60a066c54f01a6 0x33432a418383f2 0x1aa40b486af00fe) (w 0x2082066c7db02d2 0x5a600388450d1a 0x5a4344868b1035 0xa7c5624169819a)) (q (w 0x12de0f68afe8627 0x19f442d453584ee 0x33441080c31aa6 0x8ba2a7c169000e) (w 0x116c42d84871d1a 0x5a42a7867d10b2 0x5a600380cd1042 0x5a434580cd0f99)))))) (q (q (q (q (q (w 0x3a2448d8118819b 0x3b4c25c416987ca 0x153e1ee85ae845f 0x1fa0b4c12102d1) (w 0x336066863f9146 0x18ea32ac2311aa9 0x74207463b868a 0x21aa351c2571e56)) (q (w 0x1aa668f82451422 0xc357c45912a9 0x1a8e351840f081a 0x95412b82a70275) (w 0x1abe00086ae8d63 0x33ca07dc0d501f5 0x30a443846b38a8a 0x64616581908d73))) (q (q (w 0xb0415c82e70431 0x6f210cc11f1192 0x176412286bb8392 0x1af630180fd050a) (w 0x8ee11d8b431405 0x71e14381c715c1 0x8ac2b68895063d 0x334340807e8d7f)) (q (w 0xb9c190407f8c7e 0x18fe0988f60819b 0x1b0e324855b0f4d 0x13aa362c29f0f51) (w 0x20a366c4d10266 0x1e72041c08910fa 0x33236ac2591206 0x161428e40cd8246)))) (q (q (q (w 0x1b6e2b682e88daf 0x1b7e64f856d05f1 0x22d2370c2190fd5 0x1692371cc9f0db6) (w 0x31c21446e58b0a 0x1bbe6d687d88dd7 0xcd46ff46f3800e 0x1bde2b285e709e6)) (q (w 0x160c64f86db0b4d 0x135437b46db94fa 0xcf40a784f88def 0x1c1e16082e68dfb) (w 0x10341178d2f0e9d 0x170c28c422f87da 0xc8c32385950b7e 0x12fc16486150226))) (q (q (w 0xea41d08df30cb2 0x116422986491c36 0xd1401c822f08a2 0xfb4243893d10c6) (w 0xcd41db837c8b2b 0xede279862517c6 0x2a0c3ea85871221 0x1c4e29287c70a5a)) (q (w 0x1c563f3852d1081 0x1f9a38bc0cd1081 0x2f3c38b852d019a 0x1c52066c22717c6) (w 0x149419381290dee 0x1c5e2f389ba8def 0x14942ca80cd0ded 0x33637986ef0806))))) (q (q (q (q (w 0x33415c8be30e25 0xc9a066c6ef0de6 0x1c4e1158595823e 0x38142d3856502a9) (w 0x2a0c4cf8587034e 0x8ac38982c10572 0x86c0d6471b8492 0x149438d80cc8e3b)) (q (w 0x17441db40cd8de6 0x15942f38a51179e 0x33606687d6876f 0x1b6c38dcdb910a1) (w 0x2142390c525076e 0x161c29685a70aca 0x2f8c36d8a830fde 0x30f236dc2b90a4a))) (q (q (w 0x1b6c39047258b1e 0x163e2c7851a8db7 0x238a36dc2190db5 0x294415c8a8317c6) (w 0x188c2928b9b0aca 0x1b6e36d88570dc2 0x33637786f3019a 0x1c863fd852d0fbd)) (q (w 0x2f8c22889d70ded 0x1cdc0dd8ac30226 0xedc20187210bd6 0x33437786f30a4a) (w 0x2f8c2c385a68def 0xafc3908a830aca 0x1bcc29286f70572 0x161e10c80cd0dde)))) (q (q (q (w 0x1b8429283b71735 0x1bcc2c387fd057e 0x1bcc36d80cd0dde 0x33c3bc40cd8dde) (w 0x1a140664587912a 0x8641db87e8819b 0x149c34280070a4a 0x33437780070a56)) (q (w 0x1b8608f8a0c8db7 0x159438e82030b4d 0x1f5410d806b1506 0x149436d82b90f8e) (w 0x1bbc00385270a56 0x259a066c685019a 0x234c52884510ba2 0x1c9236dc5e70aca))) (q (q (w 0x1bce54182c105d2 0x3d6a1dbc549076d 0x139448246f787ca 0x2f8a272c007119a) (w 0x16141be471d979e 0x33606687cc8e43 0x1c960d6822505f9 0x163a36bc3510dad)) (q (w 0x163e2fd81bd133e 0x1f8a2b8c3350ae1 0xbec0de472784de 0x1cae2c28c7c8e53) (w 0x1b3239ac1f90b4d 0x14a459d46cd8a52 0x1d161688e1c8e7b 0x1cd23a4c3d106f9))))))) (q (q (q (q (q (q (w 0x1d143e542038406 0x232c61485588e6b 0x454029475b8242 0x34a40e984f480a7) (w 0x1d960ab863a8ebb 0x197432c82cd1439 0x1da617d889e8ecf 0x17443138ba70379)) (q (w 0x133604884cc8c4f 0x12fa3b7c53318b9 0x35407a4771878e 0x1dd634f838e8ee7) (w 0x103a3bcc6371635 0x1a8e351840d0d5e 0x2352357c63f04a5 0xa54162477b8466))) (q (q (w 0x1dfe09682528efb 0xcf4077802909f1 0x8fc557402980ca 0x1e0e11f8a668f03) (w 0x133a220c6350881 0x14f436b44cf8a92 0x127e33a849e8c6b 0x364a33ac52912b9)) (q (w 0x17bc37e46d78cf6 0x1bde34186f68dfb 0x1caa3c2c603174d 0x12bc54f472b8a7a) (w 0x1e560e28b5a8f1f 0x35ea3cdc52b1c3d 0x1a1435f479f893a 0x1e9e0b28db08d7f)))) (q (q (q (w 0x3c7a3dac2291bd5 0x47c3884035806a 0x1ed61ec87b48e23 0xc0c3ffc2fb17a1) (w 0x27b43df48018c46 0x21661648e1c908f 0x162467385090cd5 0xca438f864a8a13)) (q (w 0x1524453471f88a2 0x3dc1a1836490e3 0x17ac15d81ba8687 0x7ec224866a90ef) (w 0x152427085a708ea 0x25442c58c310aca 0x11d6339862314a2 0x254426f816f0359))) (q (q (w 0x13862f588f70576 0x1faa1d7c951075d 0x1fa65cd87e90a4e 0xfb4482871f0819) (w 0x1c7e37780070a4a 0x1f9e3f3852b1085 0x1f1c444c52d0fa9 0x14ac42b4899800e)) (q (w 0xc244d3489d8fde 0x19643308e5d113f 0xe41d083a9097e 0xfb42438429127a) (w 0xe479e822e9143 0x24f445083ed0852 0x1982117c3ed090e 0x121c49e8e370eca))))) (q (q (q (q (w 0x1cac2b8837c9147 0xdf2453c4d50bce 0x23262e486250e56 0x233e2b285e71a1d) (w 0x19642da8e5d0d45 0x218c01c85011baa 0xfb4243893d1142 0x162c2d246a3800e)) (q (w 0x11d452883e512a2 0x11d62b286230ce6 0x228a46bc3cf19b1 0x226437748e385a2) (w 0x1d6e341875a9133 0x14943ae8aa90fb9 0x15942f386ef000e 0x233a3aec89909aa))) (q (q (w 0xca46b189510c4e 0x180c2b285e709e6 0x1d72313c4d50f0a 0x7223aec7dd0ce6) (w 0x11441018c310b92 0xca436d840b12a2 0x15942f384d509e6 0x80e33987dc8393)) (q (w 0x14941f6875d0392 0x72644c86ef000e 0x23c01c83811899 0x11fc21484270972) (w 0x102c00d83290df2 0x227467e8451081a 0x1c1f681c90fce 0x72644c84d90dde)))) (q (q (q (w 0x233c2e48625114d 0x13cc194876f03b6 0x22642b285e709aa 0x1bbc1f680070a4a) (w 0x149447187ca8df3 0x1bbc06683ed000e 0x34a431381c90fa6 0x15942f384d50df2)) (q (w 0x1bbc00385251132 0x14ac3e341c987da 0x1bbc00381c90fae 0x11c42c4837c8393) (w 0xf9467e85a508d2 0x1a0c2b28525113a 0x30b423487208c4f 0xcd41f288c90b4a))) (q (q (w 0x149431384d509e6 0x15942f386ef000e 0x189e0e486831132 0x13543b781db1a51) (w 0x44c14b810e8df3 0xc5c0de83bf0592 0x7f42c883c1061e 0x1bdc2d2820b03aa)) (q (w 0x179c29286f907ca 0xa7c32786830aca 0xf9466786f6821f 0x189c36d810f12a2) (w 0x22642b281c90d06 0x1c066852507da 0x238c117410f8dde 0x726003852507da)))))) (q (q (q (q (q (w 0x12a426f897d0b1d 0x160c52d82fb1a42 0x7f63118673193e 0x1bbc00385250fba) (w 0x15b4555422f821e 0x326417d84df037a 0x43c3ee8673193e 0x273a117c22f0b96)) (q (w 0x1af44cd80c3068a 0xefe003852502ee 0x215a1e0c101089d 0x1ff226fc8510a4e) (w 0x1f5a2c7c7fb0a4e 0x189e37780070a4e 0x8be11786bd8faa 0x1c9236dc8bb1085))) (q (q (w 0x1c0bb852500d6 0xa1416486608e43 0x147c28e85d90aee 0x24f421483450186) (w 0x13ba142c4870c06 0x16c4195840b1a46 0x37cc32d825106ea 0x7c464d8dd50cc2)) (q (w 0x2b46978de512e6 0x25b427280731596 0xfb40e4880b05a2 0x238c3fc41c989fe) (w 0x238c40644e58fe2 0xfb427281c91082 0x61439080070a4a 0x1bbc066822f021e)))) (q (q (q (w 0x1a0c0b4810e8393 0x189c0e4c1c902d3 0x24f4281896c89df 0xfb442588410d46) (w 0x7242c784ef000e 0x1bbc066822f000e 0x1104641416982d2 0x1f420582530eae)) (q (w 0x24141df88150462 0x10a20e4c4ff07da 0x121c471893d150e 0x241405580ad0fa6) (w 0x136406683ed0392 0xca43b7812b0312 0x7f42f3856509e6 0x1c292810f09aa))) (q (q (w 0xefc27241c98dde 0xfb40fe81c91006 0x43c26a8189019a 0x1bbc003852502d2) (w 0x726492824a8313 0x11c41be83e50dc9 0x624341823b08d2 0x33418280070a4a)) (q (w 0x5a42b2810f0dde 0x114467e87dc8313 0xfb427983290816 0x15942f380070a4a) (w 0x22943ee41fd8dde 0x5a40fe85d901aa 0x217c03e8d9a83fb 0x114467e8857102a))))) (q (q (q (q (w 0x5a41f689050816 0x2b43ba422f8312 0x1cc60f82530156 0x215c40a8231119a) (w 0x22f43e543bf87da 0xefc33988b5053e 0x8bc19481630256 0x5a42b285e7021e)) (q (w 0x7f43e980cd0312 0x82c4c385ae83fb 0x7f43e4422f862e 0x103436c840e83fb) (w 0x228421480391cba 0x13641f68487127a 0x4ac0b143bf819a 0x103c14f832904b2))) (q (q (w 0x179c08783ed0e3e 0x140421341638aca 0xefc03580fa8883 0x379207dc10f04d2) (w 0x25b4330850303e2 0xefc4a3803905a2 0x1c1f68487127a 0x1bbc066810f030a)) (q (w 0x5943ba818c877f 0xb444b6823100e6 0x3ec1df88431016 0xfb40b180ab015a) (w 0x5a426c810f030a 0x1f2406681fd0312 0x15641dd8e8881f7 0x1a0c1f285a50476)))) (q (q (q (w 0x14940b4856501f6 0x1bbc0668305000e 0x23141d740cd821e 0x33407dc5eb00d6) (w 0xeba0b1c0a9021e 0x168c43341698bd6 0x3448c835703b2 0x25440b480b90166)) (q (w 0x1034228806b118a 0x43c1f689050652 0x58e0b180cd0bd6 0x6263eb85270fa9) (w 0x43c13781630d79 0x2b7c0de40cd819a 0x1b52087c5eb12a2 0x4e43d741638266))) (q (q (w 0x109a0c6cf3b04b2 0x1d343a88d4d087e 0x5b6019816c83b3 0x11ac0fec47306f9) (w 0x188c54e88748477 0x1e743ea426f8bd2 0x95416489de875f 0x2b6c34b43bb8622)) (q (w 0x10fe1068ba4877f 0x13aa0fdc1fb0379 0x5244ea44e58f2a 0x21ac4e2414989aa) (w 0x196416485770a3a 0x121c14285b305e6 0x11bc3e742858c06 0xb4c184818c89d7)))))))) (q (q (q (q (q (q (q (w 0xfcc30e8446831b 0x8cc12a44478916 0x148c2ec8d1e89df 0xbcc1a285770592) (w 0x180c214842d1aba 0x189e3b28d5c8a03 0xbde15382f704b1 0x1b8a15cc2b917c5)) (q (w 0xbcc45146978de6 0xec21646a3890e 0xdf235ec0c704ee 0x5dc142433f867e) (w 0x4cc0968d44850b 0xc441668ba28dab 0x8c436a46d9862e 0x12a425881fc8dab))) (q (q (w 0x327c52d8c0d1a6a 0x1b8e2fd86230ce6 0x2c2372c3f30851 0x94a377c6910d82) (w 0xa12379c6ef0032 0xfd471642858a8a 0x3cb41fa84288e3f 0x18ec49e43f58dde)) (q (w 0x24c4179866102ae 0x256a31dc2d1090e 0x109a390c2d702b2 0x33c1d54725946e) (w 0xbcc39286608757 0x1d5e0638aec8e4b 0x484341846f1195 0x1d764ff8e6488df)))) (q (q (q (w 0x4cc3d489fb04b1 0x1bce37989288ecb 0x232a3bac46f0fa5 0x20a434180cd09d6) (w 0x1dba275c0cd0eea 0x484275476f8bce 0x13ae06687751052 0x2a0a3bac2311cc9)) (q (w 0xc9e192832703fe 0x22523cac0b50835 0x16be18f85af0ada 0x2f4444081b902a5) (w 0x98443b85d50bb6 0x67c15f83b704ba 0x173c711479d8bd2 0x33c464a47af8b9a))) (q (q (w 0x17a42b283390a92 0x96411a832e8ff3 0x11ac1fc841690cf 0x16242d3486b8bd2) (w 0x33f42b2854b0476 0x22661188c7290ef 0x12a444688d90cd5 0x302c2f4837d0476)) (q (w 0xb12446c2f5192e 0x113c13786470202 0x19a41be85cd08d6 0x302c31b85e9192e) (w 0xf442d548a18c46 0x15b42c488b503aa 0xbec23581bd06fa 0x18dc11188a11a6a))))) (q (q (q (q (w 0x188c12485e9111a 0x1ac49348a19816 0x159429986f89147 0x160466687a28df3) (w 0xfac2db8a4a914f 0x200c368879c9177 0x303c27d46d1819a 0x1b4644686d08f3b)) (q (w 0x2f441be82fb192d 0xb041748e0285f7 0x15b40ea85aa85d3 0xc0c69a43b5876a) (w 0x2a435b43038c46 0x107a35bc5e9083e 0x1de227dc4fb1cd6 0xed44a547799816))) (q (q (w 0xed62c485ff04ce 0x982462c49514b5 0x12c411148c9817a 0x17a455b8b58919f) (w 0x236647385d3057e 0x8ac2ab83d10b5d 0x238e17a8c968b5f 0x191c20d829f1971)) (q (w 0x4a461948e78bd2 0x43e6d9810e91df 0xbe2478c1611b3d 0xb5438648f592fe) (w 0x325c467872891fb 0x12c411d83028e53 0x17a43eb8a5b193e 0x99c3e549018c46)))) (q (q (q (w 0x17a414f88b50ada 0x2e8c56d869e84cf 0x16ec11982350036 0x4cc73287a904b2) (w 0x11ac17d49038a5a 0x1ff431b815b0446 0x56a17dcc0b0c46 0x325c1be846b0952)) (q (w 0x3ca462b48019002 0x1c84523871f0dde 0x24461188757090e 0x1cda368c6d11049) (w 0x1cde05e88d91986 0x23660dc8221003d 0x46e05e811d0235 0x106c07783fb00e1))) (q (q (w 0xcbc22886c287f7 0x1b0e0668ddd097a 0x1d72489c8a10fb9 0x191c43a829f0ab6) (w 0x1d7631181330bd2 0x23c361832f0d89 0x2a445d842915b6 0x377425e845102c6)) (q (w 0x4cc29685e9019a 0x1b4444687f282c7 0x302c400432f9226 0xcbc12486d10d87) (w 0x36644888e64865f 0x14b4066862f0462 0xfee70983fa8d8b 0x1b143e68f590f95)))))) (q (q (q (q (q (w 0x384c43e83fa8d8b 0x121c39b87c887f7 0x1f1c36287cd0a5a 0x1b467098dcc8d8b) (w 0x1f4c3ea86c5065d 0x149c47887c68d8b 0x1f8239bc7dd1202 0x1f723bcc7ef0ef2)) (q (w 0x2c6c3e5475d8eba 0x8ec3ee84b10fba 0x1de4296875d0963 0x233c3ff47378e6e) (w 0x1f7a3aec623192e 0x852361c7ef0d86 0x325c563837d0aee 0x302c37183030ffa))) (q (q (w 0x13a210ac5e91006 0x5845638bc5114e 0x327c17d84d11cee 0xbee29682c9059e) (w 0xc4408980bd07f5 0x2e142ad829f05f6 0x1f7410a85e910ea 0x1d7411d42158d86)) (q (w 0x85417dc7c90fba 0xed41028b1a842b 0x17a43238b950fe2 0x1f742588c0b0c46) (w 0x8563628737042a 0x142c0f883a91781 0x19844e18273127a 0x248416880c705e6)))) (q (q (q (w 0xc344814303890e 0xed662b83f48753 0xed4700818d1385 0xea44b4819d0066) (w 0x1f1c296813302c6 0x58e1818487019a 0x6363e486d10f95 0x58c24384bd08a2)) (q (w 0x23041fd43a98606 0x1f2408d87ca8d87 0x58c1d481150f66 0x1b142f482150606) (w 0x13ea08dc7d30faa 0x174c16082bf0672 0x17a461888d30ba2 0xb5435741638aca))) (q (q (w 0x85611887570e3e 0x30c42e983390d6d 0x58c77187f28583 0x18fa0b1c8d30582) (w 0x854129875716ba 0x2a0a10ac2310e3e 0x16aa1d4c11314be 0x185432c85770e3a)) (q (w 0x121c2b283a914a2 0x21c0f0801e8753 0x21e14b8108803f 0x18540de8b8d0cb1) (w 0x1f320f0ca51179e 0x12f425c83c50752 0xcbc243816308a2 0x96c20f41638236))))) (q (q (q (q (w 0x16aa12dc5e914ca 0xb043e4432f9b1e 0x21f4535810e8583 0xd0424388b90f96) (w 0x185478982c104b6 0x30c446985c90ba6 0x216464b425b8aca 0x1f7411d87d70962)) (q (w 0x9242f486f90f8e 0x22d43ee42c184b6 0xb062b285e90582 0xb143be80d5010d) (w 0x7c10a82290f96 0x23640f08249053e 0x1f1c11d87b300ea 0x12f41e28113022a))) (q (q (w 0x159416084870972 0x96c2398451060a 0x21c17d825a810f 0xf64110801e83c3) (w 0x8ec3d9895100ee 0x275c08981150f92 0x6f200fc47308a2 0xf6403a814d11b2)) (q (w 0x1f2411d87b30f3a 0x17544eb8113022a 0x7c5288bcf0ba2 0x1144239808703c2) (w 0x15942f4816304b6 0xefa00fc7d30236 0x16ec11a88730036 0x1ea40998e6504b2)))) (q (q (q (w 0x1c7c3774077842a 0x46e034836c810f 0x23220b1c0d51511 0x5846fd41e194a6) (w 0x39fc6c68e9c842b 0x85c18884bf1bba 0x88624383170422 0x12cc00f86850f99)) (q (w 0x96e6f484648453 0x4cc73288670f51 0xb166c684be8583 0x25a40ce80330769) (w 0x2c52019c1331e5e 0x96c25e84b9022a 0xbee11480cd0c5e 0x1e8c0cb870302d9))) (q (q (w 0x27442bf812f1ce6 0x4d4385416d9172 0x142c2de8197012e 0xc2403b816d09a2) (w 0x10a421380390616 0x76203bc2d31172 0x8841c783071e46 0x12fc25e82d30a5a)) (q (w 0x1dc25e8451031a 0x18744858dd51172 0x10a401c820316be 0x7c17d83f3084e) (w 0x1f1c29682290966 0x16c426889d080ef 0xe1c2748135825e 0x13c20b6c38d16a6))))))) (q (q (q (q (q (q (w 0xe141c084e9026a 0x1dc101816d0972 0x7c3e3852d0452 0xcc0c640778966) (w 0x1db43c98ba30606 0x12e422884650ed6 0x1f1c29680cd0c5e 0x1f745af837306de)) (q (w 0x1dc259801f0ce6 0x22bc49e40338452 0x1f7401983a1074a 0x12cc00f867300ee) (w 0x1de24382028067 0x1f54259801f0066 0x384c64584168067 0xbcc1e58658826b))) (q (q (w 0xe470d416d8b66 0x322a0c6c4270852 0x384c6338cd10a92 0x1dc19c84bd08a2) (w 0xcc259801f0bd2 0x16c3da837c803f 0x340a887b315d6 0x13cc05e80bb0bae)) (q (w 0x152410987f910d6 0x17a42b2833919ae 0x8a400f81150066 0xce3428219003f) (w 0x27cc07a80bb10f9 0x2284412407780d6 0x704165894e8427 0xc5c188801903d2)))) (q (q (q (w 0x866118892904a6 0x86414f8f110c8d 0x17a411886bd0426 0x86625e84510e3e) (w 0x155c70981d71569 0x1fea087c10f00d6 0xfac2db888f09d2 0xdac1948345084e)) (q (w 0x156c035855706da 0x43c401422190ea 0xcc00f82190442 0x12f422884bf078a) (w 0x200c09c8690821f 0x69444784ed0f1a 0x109c06383eb0b6e 0xdac1948345085a))) (q (q (w 0x2144035855706da 0xf14228810f0ce6 0x18bc25f84bd1bba 0x1bca063c71f003e) (w 0x17a40668647053e 0x26ca087c6230462 0x8ec3d983d100ea 0x1f74089801f021e)) (q (w 0x1c7c0198213022a 0x43e11886bd018e 0x7c06688c113e5 0x31c101810f0226) (w 0x31c18187cc818f 0x6dc3e540c78066 0x1f7433984b104de 0x378a087c0c7003e))))) (q (q (q (q (w 0x109c44584ed07e6 0x207c1a2832909a2 0x155c142836b06da 0x377440e880500d6) (w 0x3ca09cc4bf078a 0x35452382331972 0x4e6402813900d6 0x1d841c78c2116a1)) (q (w 0x1b2c36786a10e0a 0x16f428289d0834b 0x324047809705ee 0x109c1698039034a) (w 0x18744858dd50852 0x4e45af825b07e6 0x377425e84bf058a 0x25e05e84e08073))) (q (q (w 0xb243e580c311fd 0xfcc48581690852 0xe4460825b0f92 0x18bc16284bd1bba) (w 0x31c019801f019a 0x3546894039821e 0xe4064c1130f96 0x3ca01cc01f018e)) (q (w 0xce466940c7924a 0x12fc1e2810f8a96 0x69601c8139803e 0x80c3d9822d10ed) (w 0x1f3408a83030fba 0xe409c801f0066 0x21ac1e9837c8073 0x1ecc19c810f07be)))) (q (q (q (w 0xe406481a4836f 0x44c03b4039803e 0x3260628e9280ef 0x2944228829f045d) (w 0x15943118cfd0ce6 0x8661658704834b 0x1422110c5d70ae1 0x9bc0de42298aae)) (q (w 0x11ac1fc844f0202 0x155c111850906fa 0x40631186731816 0x35407980a90775) (w 0x11fc08042238bfe 0x121c3ee801f0072 0x19cc11440398072 0x8a63a687008203))) (q (q (w 0xf441ee886b06f9 0xcc40e810f0672 0x8be01c8527003e 0x84a137c6771119) (w 0x25c2109c64f0ce6 0x1ac3d0836b02da 0x12f46ee83c503b2 0x121c16286bd097e)) (q (w 0x20141188213104a 0x7c11780330fe6 0xc5a019c0390a4a 0x8c438f86bd1d16) (w 0x33f45c18de7053e 0x149c27f84bd08a2 0x11ac1fc88e682db 0x188c08081d986fa)))))) (q (q (q (q (q (w 0x379c11886731816 0x17a40b6847f034a 0xe4292801f030a 0x43a080c4ff0066) (w 0x163c39f846b0e92 0x193c00f862f0202 0x302c01c852709fe 0x14240ec41018ce6)) (q (w 0x203c3fe82310c6e 0x188c01c8525003e 0x16b20b6c6731816 0x11fc18a820b1b1e) (w 0x160c64f8a5b0592 0xe4292867302da 0x40608086230066 0x13fc26f83031bcd))) (q (q (w 0x69624387dc82db 0xe4019816d0272 0xc0c42b41398202 0x18ec3ee416d901e) (w 0x76601c85250462 0xdf400683f90f29 0x384c199835706a2 0xf14228836d06d6)) (q (w 0x121c03584bf097a 0x17a40b681d9102a 0x40401c8525003e 0x1a8a0b6c0330272) (w 0x1fc440187fd05a2 0xcc01c852502da 0x310a019c1390202 0x3cc0e681d7028a)))) (q (q (q (w 0x7c05e806b02d2 0xce01980390a4a 0x228a07dc0bd01f5 0x4061158685064e) (w 0x4e640f85271039 0x44c00f81010f99 0x11461541018066 0x1ac1f389b306d6)) (q (w 0x7a0b4c5251b2e 0x44c08a8169036e 0x108c00f80390066 0xf9c60341698202) (w 0x1f743d985fb0b06 0xe429283030406 0xcc08087cb022a 0x884575403382d2))) (q (q (w 0x21ac1b483b306fa 0xce42f4806b021e 0x16bc2c885a68203 0x9bc0b78a830d7e) (w 0x1ac493822b0d0a 0x7c01c85250272 0x149400f81010066 0x21ac0fe410f8072)) (q (w 0x1740068b771c26 0x1ac07d86350d66 0xcc08781770756 0x5240e440fb803e) (w 0x7c08780fb0293 0x3ee01980390a4a 0x99c32385890475 0x188c3398223053e))))) (q (q (q (q (w 0x552087c2690bd2 0x346f08db7044a 0x114470980c7016a 0x43c26f8487097a) (w 0x1ac07d85250b1e 0x7c019803900ee 0x149400f806b012e 0x40203bc0390066)) (q (w 0x7c03b80390a4a 0x1acc0a082fc80ef 0xeac02e806b001a 0x7c019807702ee) (w 0x83c1d58aac80bb 0xcc03b805d0f02 0x7c03b8149003e 0x7e01980390a4a))) (q (q (w 0x1f4a019c1231195 0x280200fc46f003e 0x180c13e4039853e 0x23c377405d82ee) (w 0x25e08a87b280ef 0x3ee30f82d50cb9 0x10ba080c0dd1155 0x25f40de410f8936)) (q (w 0x18a431587850a32 0x160c53e8e250ba2 0x2da20a4c2ef0cfa 0x5a633d8a5b0ba2) (w 0x3a6a0b6cc231799 0x4544f141b780ca 0x73623f86608393 0x10ba0ebc5851509)))) (q (q (q (w 0x2fd400641d98b8a 0xf742c88dec83fb 0x542101c1b906ee 0x56473d420f8ad2) (w 0x125c23384c48427 0x88e0b28a6e8443 0x146c28c804b02fd 0x99e0ff8a44845f)) (q (w 0x9be24c834f085d 0x76213ec5fd1b55 0x17f408741d98b7e 0xa1624e8c70821f) (w 0xd6469042c58252 0x84460842d38b1a 0x17f424d8ac085f7 0x197c025857c85fb))) (q (q (w 0x18041a881d68607 0xc1e156877e83af 0xdd2043c08707e9 0x334403432788aa) (w 0x1c40c43419012 0xe062bb8d7286e7 0x6ac6db80630019 0x7f21d0c3ab02ee)) (q (w 0xd4c3008ce51962 0x1d1c373870483fb 0x65a1d2c34b157a 0xea6097873d038a) (w 0x1e6413b82370e09 0x1c1d28581166a 0x25142e2887a874b 0x19e445f43ab8aa6))))))))) (q (q (q (q (q (q (q (q (w 0xeee15488bc876b 0x9f21dfc5650edd 0x2a444d427d8936 0x188c3398a508797) (w 0x2ac0568ea487a7 0x2ac75643d98462 0x2ac1f8840c87bf 0x1e41de810a87e7)) (q (w 0x11b451640798862 0xfd64da840c8217 0x105e33f849b0995 0x107e2878c150a19) (w 0x131a232c45517d9 0x35c484446b88ce 0x11ce24c8ca888df 0x225a258c4931951))) (q (q (w 0x16cc21544e18252 0x2ee05d841c89d3 0x8fc53d80471491 0x13c605e8c5889db) (w 0x217227dc9391cc9 0x12e2284c0cd08b6 0x71418b44918922 0xa9410941c5839e)) (q (w 0x12f41d183cc8aff 0x14d413a43cd8982 0x6ee0dd8be28a6b 0x33ba2c0c6891889) (w 0xf5463a458d8926 0xcfe253833e8b1f 0x2ea2d6c3531e9d 0x19ec5a540bb8676)))) (q (q (q (w 0x116c4b184c08b5f 0x153e2b7854e8c3f 0x11e61bb837b08f1 0x100c22888c10835) (w 0x129c5f484348c57 0x3941fb8cbb1372 0x198425a8314886b 0x17cc52a85148c6b)) (q (w 0x18ee11b82128c6f 0x183a31fc3451325 0x183e2fa85150b86 0x109a323c68b1445) (w 0x30da33fcc03149e 0x2a0c38e469187ba 0x159c145421f843e 0x1ace3028c3a8d5f))) (q (q (w 0x16ec1f8821304ed 0x1afe06b8cee8d6f 0x1afa362c3531cb1 0x1a1410f46bf8bee) (w 0x102c37f840c843f 0x1b8e06b892a8d9f 0x1c2373c4511391 0x17f458c46f380ca)) (q (w 0x18140728cee8df3 0x162425586f88dff 0x75e29981d68957 0xa1c31c806d1805) (w 0x1b630b8861125e 0x32222c4c5fd177d 0x384140470186b6 0x10ca381c605048e))))) (q (q (q (q (w 0x274006470b8c02 0xb6238eccad16ae 0x7d452388d50556 0x1ccc30b865d1806) (w 0x19f45b242d98ea2 0x1cf63398c0a8e6f 0x19a469a82071295 0x1c741cb42078c46)) (q (w 0x329a1cbc3f7147a 0x35c178471d85a2 0xa540ea81fa85e3 0x170c2df8ba083ab) (w 0x180c1ab817c83f7 0x1006200844a86af 0xa5611f829504c1 0x28414a80a514e1))) (q (q (w 0x27453840a18bde 0x177414c829d11ee 0x8fc26a86030142 0x316c0de40a18bde) (w 0x2842f784d502f6 0x8fc04e8280814b 0x99204ec603014a 0x17bc0a684f503c6)) (q (w 0x284052809d0d76 0x27611f84d50c06 0x3428f804714c5 0x135430186fd0d56) (w 0x5f204ec09d047e 0x272050c60306b6 0x1fdc4d2409d8a66 0x250a052c5ef112a)))) (q (q (q (w 0x196c0f583ad087a 0x309c1c6830f0cba 0x5ee154892f0c2e 0x6b40bec24511f1) (w 0xe840358d0304f6 0x2d400641e38a8a 0x8860908220852b 0x78e3e3817703c5)) (q (w 0x19040f4838511a9 0x31bc59883170622 0x15614380548533 0x8a61a682290479) (w 0xa762b285491d51 0x8f613a823d04ed 0x300a1adc58d07ad 0x5fa1c2c86103ea))) (q (q (w 0xf0c30180430402 0x238a021c5190a3a 0x178c46d42018cfa 0xeb62fb89f68743) (w 0x1afa1e1c5f111b9 0xbac47f443d894e 0x14762f385708897 0x105a28fc5ed18cd)) (q (w 0xff425844178252 0x14ce2a486908963 0x1a5a052c2eb0149 0x1a141db42eb8cee) (w 0x151666886d0876f 0x5220f0c5f103c1 0xec11441498bfe 0x8a62a484748077)))))) (q (q (q (q (q (w 0x4d21d4c5290751 0x149c42741358bda 0x86c6b4447590aa 0x5dc02e82e5112a) (w 0x86e1f285ae80bb 0xca4204826b0715 0x2a422f426b8552 0xd141948905139e)) (q (w 0x1f6a172ce890232 0x4a4638445f819a 0x1d0426445718d1a 0x2422eec4b30d1a) (w 0x114433bc4c50966 0x122c24686cf0d23 0x185c741867f08fe 0x14941f6860308be))) (q (q (w 0x135426c83e5000e 0x63423f86768d2f 0x185c74184ff07ca 0xfb4205845708a2) (w 0x1afe2ad828a8d77 0x19fc0c685bf1cae 0x135427f80070a4a 0xa2a33fc3ed1d9a)) (q (w 0x83e2df8653041e 0x55c38781c30329 0x8bc28d828903ca 0xa262ad85931cc2) (w 0x2a341368e7f1009 0x5440df8ded0aee 0x273c107828909ee 0x224c29885bd1c36)))) (q (q (q (w 0x3c000801d002a 0x255422887870ea6 0x1c641ba87550ea2 0x19fc23f848b0d9e) (w 0x1c29286bb0652 0x135427f84d907ca 0x1a5c30b8e8305ca 0x1772000c3ed1d9a)) (q (w 0x11fc24586cf08a2 0x115c4e5400f87da 0x4007818d0cfe 0xfb430b8e831d9a) (w 0x1f6c27f84d907ca 0x4847174001819a 0x3e3d5800d0166 0x161425083510085))) (q (q (w 0xcd4357404387ca 0x135437e800e841f 0x600080070a4a 0x2e7c72b8c191779) (w 0x3e1f6837108ae 0x1c292804306f9 0x8ba021c2e509aa 0x8be2d4851b03f2)) (q (w 0x16fc11785830fb9 0x14940218567041e 0xb9426a83e5000e 0x160c72a40438002) (w 0x1cac1be85670fba 0x1c29280430c06 0x10e00084d507ca 0x9b633d86291189))))) (q (q (q (q (w 0x4a42b884491195 0x1f721b8c68d0513 0x6000804304da 0xca402483cb1209) (w 0x1ac744811906ba 0x3b3436740438846 0x125c33b40499d06 0x3a0c76686cf08a2)) (q (w 0x10ec1f283ed0c2e 0x1fb429588548797 0x33400380430796 0x1f741bd800109b2) (w 0xf2e29587d686f7 0xdec24a867b12a5 0x10ee2208c0286f7 0x11ea220c2f91521))) (q (q (w 0x10c09088d706ee 0x14ac3f6837b0806 0x334003800110aa 0x11062ff84408087) (w 0x102c1be84511565 0xd8c44e8329066a 0x109c21d83451d12 0x10c1bd800107da)) (q (w 0xf94348437b800e 0x245c44e449588fe 0xe7c3678dc30c2e 0xd8c510805b06ba) (w 0x125420583290232 0xfb4211800f06f6 0x426c83e50a4a 0x1a021c0070086)))) (q (q (q (w 0x10c17287eb0796 0x306c00740018002 0x3e00384571cae 0x1c00082e50fd1) (w 0x1b3c60989888087 0x11fc09084c508a2 0x185c7668e83031a 0xf941f68007001e)) (q (w 0x1fb208cc04309fe 0x130a1b1c84f0a5a 0xe641cd8345185e 0x160c33d89810b4a) (w 0xb941b181190e36 0x14941f680cd0806 0x10c00083e5000e 0x260c0fc851a8003))) (q (q (w 0x111a021c5fb0ba2 0x72c45e40f981f2 0xdf208cc2ad1cc2 0x16b40eb8a13066a) (w 0x210433a88428397 0x7e6066882a83af 0x208440b80011031 0xd8e594819685cb)) (q (w 0x283a1bdc0b904b9 0x140c1b343998a8e 0x33400f882c86cf 0x111e302880e873f) (w 0x3b2a22bc4990b1d 0x125c2354495874e 0x125e2a98a0e88d7 0x2882045c39d0115))))))) (q (q (q (q (q (q (w 0x584434439d9236 0x12bc362458f8a56 0x273c281803a8b27 0x1c0628dc11596) (w 0x140e23e88228077 0xfb43758d2f1c01 0x1a2c51945a58462 0x17762fa8a248b5b)) (q (w 0x18de33c85830c6d 0x194e31484a90cd1 0x392a33bc53d06b9 0x2cc355467f86a6) (w 0x2d9a348c23f0172 0x36c67a459b8b36 0x1abe11f89228d2f 0x1aee06883ff10f1))) (q (q (w 0xd0a362c5271699 0x1b4c6e943438a92 0xfbc1f883751a4e 0xf9448b43ef8b76) (w 0xb1634682c48da3 0x1bf62af8e431cc1 0x1cda1c2c4870709 0x19ec449471985ea)) (q (w 0x496092892c8e37 0xe622a0c54118c5 0x116c73443998bc2 0xdd42b08e568e7f) (w 0x71473047418f2e 0x262402a863c8ea7 0x1a3401940558c2e 0xa6614c84c08067)))) (q (q (q (w 0x144e0f381eb0a25 0x1d5622e8bc30971 0x16dc13b8be50a21 0x1a723aec5bb07d6) (w 0x18fc7264761859e 0x18fe16881610a56 0x6ea3b5c57712dd 0x8ac15f85eb043e)) (q (w 0xafc34285950377 0x47c13388a2843f 0x32f2133c7130fee 0x1ac2ab891f1766) (w 0x116c33e883f0456 0x87c3ed819f104e 0x87e133868d106a 0x99e3c189250505))) (q (q (w 0x20e21b1c15906c5 0xe9c2864595993e 0x1c4e15f87c88a1b 0x196a1c3c387132d) (w 0x1db6168816117b2 0x11ce258847306f9 0x12c62e285cd12c9 0x2c456582cf1d29)) (q (w 0x4ec37a86f10d8e 0x1af404346c78032 0x7e600f81f8810f 0x1af60fc8cb7109d) (w 0x1bd63e4809d1039 0x18ea163c2c70f91 0x8fc682463b8472 0x121c766818c8edf))))) (q (q (q (q (w 0x1de61948674831b 0x1df60668d750fb5 0x35d2127c24f0825 0x1dfe1f686eb07be) (w 0x1e4431c8e830ac1 0x185c24383070efe 0x39b22b0c45b0462 0x19746e080ad05aa)) (q (w 0x4cc0b085291b32 0x25646a68e668eff 0xc1c375874f0efe 0x116c1f682310b4a) (w 0x349a2d2c4870c2e 0x185c08c88610eaa 0x5943d381f68dd7 0x1dfe16b81ef0af6))) (q (q (w 0x15ec0b2897303ed 0x2c120b2c2d703de 0xe2460b41ef854a 0x19043c0c4e703ef) (w 0x2b42058d49088a 0x116c4f789db0b66 0x139c60b47858462 0x23344d68413003a)) (q (w 0x17f42528cee8f0f 0x1e4e23688c68f23 0xa323cac61f0799 0x126c220428d80d6) (w 0x15d61cd85748883 0x1323ccc2270a9d 0x240328a210cee 0x136162833706ee)))) (q (q (q (w 0x1a3409186b90995 0x441944cb87ca 0x13426546b9907e 0xa2423d88ca809b) (w 0xa2634688ef0246 0x132e3e880010f9d 0x1f223cec54918d5 0x1a3461447a19456)) (q (w 0x1eae11f8c508f47 0xf601f803d04f5 0x1e8e1be81230f45 0xa243d184670065) (w 0xa2624988928067 0x1e8e41c80011059 0x16423dacb230f91 0x112c3318799036a))) (q (q (w 0x1a3411585570496 0x161c0c041b586ee 0xc9413d800d044e 0x6d43468cf70dc2) (w 0xcc492812305da 0x12547144033809a 0x6d64c787c8809b 0x295c591810714f5)) (q (w 0x1b6182806c8497 0x1f3a0a5c14b06f5 0x116c361837788b6 0x16fc036811f08a2) (w 0x1b63e482ed0506 0x11fc243821f0e21 0x1b63e4898f00da 0x1ac0d781451249)))))) (q (q (q (q (q (w 0x16aa10fc22b0aae 0x354036444b979a 0x6dc3d5406d8fb6 0x1c540038829017a) (w 0x173467588288b0f 0x2943f38283000e 0x1a052c587013a 0x17414688290db6)) (q (w 0x1760528557033e 0x17602e898f1069 0xfe42ba8a690895 0x34f418d83190fee) (w 0x15143d788810112 0x1c41485f109e2 0x20d400687830e2a 0x37406c80cf043e))) (q (q (w 0xcc036823f00ba 0x29f4634405d8f92 0x1f72036c31f11be 0x1b452440898496) (w 0x1f2402e808880db 0xafc0dd8baa80bb 0x1763e4805d0d0a 0x96a044c0210019)) (q (w 0xe7c41c40a59bba 0x67e302843481b3 0x398a0ddc1f9106d 0x235c1be41f988ba) (w 0x10fc1c786d8843f 0x96e155870e8497 0x1274072835b0989 0x1f3c06687d0851b)))) (q (q (q (w 0x1d9422884fa857f 0xc7e1f2839c8633 0xc621adca430fa5 0xcdc2a0439d8552) (w 0x1cac1be8597001a 0x175c1fe85150142 0x288c1ad853b0bea 0x2863e58353142a)) (q (w 0x345fa85970c1d 0xd4c50a80a1176e 0x288c3e5835b0a76 0x183c1c088188143) (w 0x208c1ad853b0142 0x2634511868b0d02 0x178c3e785e50f92 0x1a043ed85dd06b6))) (q (q (w 0x288c33c87dd1446 0xe062a18a288143 0xe0a21ac5e50bb9 0xaa4494444b8bca) (w 0x151624086e48a83 0x1f722bac5e318c9 0x279c3e745879966 0x19522cbc5430bea)) (q (w 0x136c45e46558c2e 0x320a26dc2a90caa 0x136c29787890eb2 0x61427f860700fe) (w 0x1f7430b83ed0142 0x1794458407f9966 0x20d440d807f0f92 0x11f42cb85f50702))))) (q (q (q (q (w 0x1f6c2ef838280ff 0x24bc2c3407f80fe 0x112c3e488190552 0xe0c2ef87db08b6) (w 0x32cc6b987dc8703 0x15dc2ef87db0702 0x165c2a1860f0706 0xf6203fc07f08fa)) (q (w 0x25b412b8381806e 0xf6611882d10b3a 0x136e16881cd085d 0x8c413a838104e5) (w 0x170c4f587dc8703 0x25dc28d452f8706 0xe0c2e182310bea 0x1956050852f0a86))) (q (q (w 0x3406881cd1801 0x166426d85171c0a 0x14bc16886550aee 0x18442e185c51c16) (w 0x17d422587c90706 0x73603f85430142 0x3404f82090211 0x3d451d80f100ce)) (q (w 0x44c06b85771342 0x35c219847f17ba 0x32cc41187dd0c2e 0x17142cb85f50c8e) (w 0xe0c2e18e0b0bbe 0x7342a1807f0c1e 0x734521881a80cf 0x9e2033c64700ce)))) (q (q (q (w 0x3a8a03fc2750c76 0xab42bf409f8552 0x7362f0820e8213 0x2062104c4350f91) (w 0x208c3ee8bf30b4a 0x17742e185df13d6 0x361440b80a104d2 0x83e1ad80670fc6)) (q (w 0x82410781cd1039 0x205c2d28560839b 0x208c3ee87c91b0a 0x206449f8cb313ee) (w 0x1f8c1ad80a10bea 0x10ba107c53b00ce 0x10f41be438397be 0x175c1c18359086b))) (q (q (w 0xe0e10781cd0bea 0xe0c28a85850869 0xd6c29d81cd041e 0x83e06b8b02839b) (w 0x4220e6c47d0399 0x27a084c0ab015a 0x32dc2c3438385a2 0x10d61ad80a1039a)) (q (w 0x399421a8a41106d 0x28411880670fca 0x1f7221ac1cd0552 0x28416482d10c6e) (w 0x112e29d81cd06b6 0x309a104c4350411 0x385c3ee443592ae 0x112c104835b1966)))))))) (q (q (q (q (q (q (q (w 0x1f1a104c53b075a 0x112c10487c9013e 0x19e0508067039a 0x81a050c71d0f71) (w 0x19c3ed41cd8ce2 0x33440c4067927e 0xb2c3b04209902e 0x112e19d860a86b7)) (q (w 0xf061fe84a70781 0xd7226dc78f0f91 0x35c643435d884a 0x145653e88e8884b) (w 0x3a0c31c84e30d9d 0xd9c13b44e387da 0x273c00d84e30b6a 0x1c39f877d0076))) (q (q (w 0x2ae43e4403b88b6 0x83e1a7820e86cf 0xc8228bc53d19b5 0x104a15cc3250572) (w 0x349c16c452f89ce 0x1d4c73f42d990c2 0x4d619c81348a77 0x199a10dc53d0435)) (q (w 0x123a2a1c58b19aa 0xaa44ed448f895e 0x90e12187c88ac3 0x7a417b877b04a9) (w 0x12f217bc311062e 0x142c49e445588aa 0xc72179cd5105e6 0x71418b8c270382)))) (q (q (q (w 0x36c5bf41c5854e 0x4fe09f87c8863b 0x1f2212fc25f0f91 0xa0c3e4426384c6) (w 0x98613087c88507 0x1f2215bc2b70f91 0x2f43e442bd857a 0x99613287c8817b)) (q (w 0x30212ec25d0f91 0x2cc3e440c18492 0x2de05b87c88167 0x1f2205cc0b90f91) (w 0x17943e440bf817e 0x15fe2f587c88a17 0x1f222c2c5f10f91 0x5143e445878bde))) (q (q (w 0x8fe11f87c8828b 0x1f22120c2410f91 0x51c3e442bb8576 0x5360a687c8828f) (w 0x5420a7c14f0f91 0x9240aa41518492 0xb0e16187c882ab 0x1f222cbc99d0f91)) (q (w 0x29343e445a592ca 0x178654a87c88bbb 0x1f222f2c9bf0f91 0x25443e445eb92f2) (w 0x17c653b87c88bdf 0x1f222faca6b0f91 0x29643e4460b944e 0x18de52e87c88c1f))))) (q (q (q (q (w 0x1f2231dcbb90f91 0x22043e446479752 0x198e60287c88cab 0x1f22338ccd10f91) (w 0x34643e440a7814e 0x1b0e65787c88cf3 0x1f22352c6a50f91 0x34443e446cf97d6)) (q (w 0x1b8643f87c88db3 0x1f22372cd710f91 0x92400547119b96 0x1c563c187c88017) (w 0x1f223a9cec50f91 0x56c3e444bb8976 0x5ae0b587c882b7 0x1f2204dc09b0f91))) (q (q (w 0x1c9c3e440838106 0x13c627887c88e4f 0x1f22114c2290f91 0x2043e441e183c2) (w 0xeb61d687c88103 0x1f221e1c3c30f91 0x2743e444ed89da 0x1abe35787c8813b)) (q (w 0x1f221bdc37b0f91 0x99c3e446918d22 0x1d663b787c884cf 0x1f22258c4b10f91) (w 0x92409a414b8296 0xcb448a8da8826b 0x20bc033882c8493 0x232c1a1836a865b)))) (q (q (q (w 0xd0e09483e50d1a 0x1d8646681090331 0x1916056864504b1 0xcb619680cd1071) (w 0x396212dc2a304b5 0x22dc0064765895e 0xd545fd8c608edf 0x1dec70982948ef7)) (q (w 0xccc1fb88b30b7e 0x241a14ac79307b6 0x384c05a800d01b6 0xcec00640b5852a) (w 0x16fc23984190667 0xa541fb80b50836 0x33bc051844e87b7 0x9bc1ed837d0926))) (q (q (w 0x2d420d85bf0b82 0x10da051c3f7052a 0x11b4233837d01be 0x10404440b58146) (w 0x1dba020c41506ca 0x28c020841d0676 0x12640ec83e5016a 0x11b41be83f7069e)) (q (w 0x2fa2020c0a308ce 0x10b2044c46908e2 0x20ba051cd170c4e 0x142c24b40b593e2) (w 0x18a4252866481bf 0x1c4c1db41d98bfa 0x1acc06e84b084df 0x104c1c38786852b)))))) (q (q (q (q (q (w 0x1e1a1edc61708b6 0x1f6220ac9ad1592 0xe4c27044198996 0x13ca20bc49b082e) (w 0x107619a85670a92 0x1034209838907dd 0xae43838a3287df 0xd6c15942b98d0a)) (q (w 0xace0568381117a 0x169a21bc2d10701 0x34c2227c9cd03aa 0x116c2b082a904d6) (w 0x7c40fa895a84d7 0x11a61e9883683eb 0x202239c24304c1 0x1bcc3d840818246))) (q (q (w 0x152409a449399ae 0x12661c98748826b 0x4d609a83f90926 0xda41ca83b306f9) (w 0xce42f685511152 0x335c37983f90bae 0x19c209ac1350926 0xfe424981350932)) (q (w 0xe5629b8cc4826b 0xd72038c07106d9 0xd543e984c10226 0xe541b48449089a) (w 0xf14228805b06fa 0xf441f2851f0726 0x17b405d854900e2 0x3419c813519ae)))) (q (q (q (w 0x17b466b81350176 0x4d6497884880e3 0x13da19cc5cb1769 0x14ec188435d9352) (w 0xe5633d8c8486db 0x196a1d9c48308a9 0x17cc0e641f583ea 0xfe615084ee839b)) (q (w 0x1d020e0c1c11179 0x1d1c20f44498746 0x2e4432d87050b62 0x256c01b8420883f) (w 0x8c46a482b2806f 0x3522159c2a90ac2 0xca435f444d8b6a 0xae608f82b888ab))) (q (q (w 0x9921d6c54d0759 0x134c698426592c2 0x120e22d82a90716 0xea124c0ad0491) (w 0x1df46488863090a 0x11c447d403b88be 0x1bec167821888e3 0x14047823d0842)) (q (w 0x8fc36142198462 0x17f4247423d817a 0x7d616b81f4891f 0x26b204dc09b0f8d) (w 0xb440bd449388b6 0xb5c08c88fc8933 0x12c65f3880685af 0x20fa269c3770fb5))))) (q (q (q (q (w 0x2022270c833019a 0x147e40588070002 0xdb412d8b091749 0xf241d9875106ea) (w 0x1f1a12dc617022a 0x2f8c19241af835e 0x170c2ec8260864b 0xdb6095825e84c3)) (q (w 0x1f1a1bac22b0f8d 0x1c440064147828e 0x1f44032805b023e 0x2cc12182628a77) (w 0x52e15e814a8a9b 0x14ee29d82f10fa1 0x11ca1bdc14f06f5 0x3742fa44738166))) (q (q (w 0x2e403280f28aa3 0x17b600c81948acf 0x322f9c73f08bd 0x17d608f887d1982) (w 0x97409f822b1979 0x47c71785f48457 0x1fa400387ce8beb 0x16842cc859f045e)) (q (w 0x47c190853b0b46 0x32f407680d503c2 0xdec2ee802d05ce 0x1b8408f85f50296) (w 0x1f6412e822b04c2 0xc92016c11f0b5a 0xb415b82bd05ce 0x16141fd414b823e)))) (q (q (q (w 0x1f6c5d9845106ee 0xb40a5831b0e26 0x52c33e87dc805b 0xb604087d3005a) (w 0x1a040c11f1881 0x2a41a3414b8a56 0x41f6845f005a 0x1643e341e18a76)) (q (w 0x23040f087d880b3 0x1f1a016c47d005a 0x15543e341e1991a 0x8be17187c68457) (w 0x1f1a130c0711019 0x339400641ab8356 0xb8e2578718856f 0x2812173c67d0a29))) (q (q (w 0x10d218dc6670c62 0x3742f843218266 0x188c2fe897a864b 0xb34108870e868f) (w 0x10fc7238311062e 0x1de00c807686ef 0xfee210837b806e 0x1eec3e080010f71)) (q (w 0x10fe0898cf6886b 0x10fe21f86791105 0x3b402f80970fa5 0x35421f81130172) (w 0x10fe21f87d280bf 0x2a434b877d0fa1 0x44c059800d1182 0x1a404b405f80be))))))) (q (q (q (q (q (q (w 0x10fc02f811301da 0x1a0c238405f81aa 0x202400f8340887f 0x14562f3887088e3) (w 0xece5b783b31775 0xf0229dc5570f8d 0x36419643c18c5a 0x1ee03d845e865b)) (q (w 0x117a0e6c5df0399 0x3a0c22f455597ba 0x8a603882288aaf 0x88a220c67b0881) (w 0x161431542238af6 0x3e007845e8b33 0xa3211ec0710479 0x19cc227428d8c0a))) (q (q (w 0x167e09886d4889f 0x1f1a112c2250f8d 0x4fc3e341418282 0x152e2a587c6827f) (w 0x1f1a29cc5390f8d 0x8b43e3453f8a7e 0x87610e87c6845b 0x1f1a0d0c1a10f8d)) (q (w 0x18c3e3406b80d6 0x5160a287c680c7 0x1f1a0b7c16f0f8d 0x5cc3e3417182e2) (w 0x5e60bc87c682e7 0x1f1a0bbc1770f8d 0x68c3e341438286 0x5d60ba87c68347)))) (q (q (q (w 0x1f1a0d3c1a70f8d 0x6a43e341ad835a 0x5fe0c2817e8353 0x54a0c0c1850301) (w 0x6140a84153830a 0x616271845e82a3 0x542271c55b135d 0x77e27c84f303be)) (q (w 0xda2279c3750359 0x1c440b436980d6 0x17fc3ee44f9903a 0x168e0ba800c8b43) (w 0x3ac0d745ad900a 0x177614f88bc81d7 0x5fa049c0930ddd 0x8fc27845f183fe))) (q (q (w 0x189e01888c28beb 0x94c16085bb15b5 0x11944c486128583 0x18ae06a81b688cb) (w 0x3562316c06b0355 0x5fc29f46318c0a 0x160c2e885190a46 0x11f440f451994b6)) (q (w 0x101c34d465b80ce 0x10160998d9d080a 0x6f2203c225035d 0x4ea332c225043a) (w 0x1a7406586ed0006 0xe3c15082a70d42 0x9d40b3825504ae 0x4ee11882730702))))) (q (q (q (q (w 0x112a0b3c45b0715 0x14ec1b5444b8012 0x18c6e7467180d6 0x1a5e0678e308d0b) (w 0x1afe3b9803d0019 0xa0416485d90e49 0x5dc28080c304f6 0x16400645018c06)) (q (w 0x14b41ce46d58ee6 0x23b417f8180873b 0x3467282470e06 0x3cc032806b00b6) (w 0x2ffc0c042ff81ba 0x4042eb8b688ddb 0x1bbe2eb841c8203 0x15dc2dc893b160d))) (q (q (w 0xa460b0829115d2 0x416083810516f9 0x30fa083c1450eb1 0x19f40f046fb8456) (w 0x80e101815083c3 0x1992381caa301e5 0x18c631881ad048a 0xcd619a85491269)) (q (w 0x184231fce5b0c7d 0x1c1634086118456 0x1c1e05c814504b9 0x5521ffc3ff11c1) (w 0x12c0d4808503ba 0xf9c02b822d008a 0x16142d240098012 0x15e0ff8180808b)))) (q (q (q (w 0x3d4042c0591545 0x60c0d5415581e2 0x5f40d64181835e 0x6f20bec27b0502) (w 0xbe4122827b02de 0x2a8c07b41839542 0x77603580818102 0x58a116c1470db1)) (q (w 0x14b44b4416382ee 0x7400d88cc848b 0x24a4152859e8db3 0xa942774711919a) (w 0x10ac1d3842889df 0x10a611589e6874f 0x164389c17d0355 0x8ac4a2472582ea))) (q (q (w 0x206c17188428e7f 0x135428a42e39092 0xba62fe82e88a2b 0xbbc11f84ed00d9) (w 0x17bc1c9854280db 0x188c2b58d610c86 0xba43e643938afe 0x129437f42e987a6)) (q (w 0x150e1348b4489db 0x13ca1a3c583068d 0x190e02c853b02ea 0xfc0de813f035d) (w 0x2d1c38c403f82e2 0x11d6038847482e3 0x26aa37fc06b05e1 0x85c3cd471982c2)))))) (q (q (q (q (q (w 0xa5634882948e83 0x1a462a5814709ed 0x1d1e4af8cc90019 0xcdc23d84ed0301) (w 0xd544708a2116ee 0xf9429d867100d6 0x91c2d643378d76 0x10e4bf804288f7)) (q (w 0xdf2276c5830b5e 0x21b421c45ad8c52 0x9e41a285770186 0x126c0b08dbd0e32) (w 0xfe01f81a68b5f 0x146429180470871 0x17442c1886d0bf6 0x16aa023c49b14b6))) (q (q (w 0xd641be83e10ade 0x119c1be4047808e 0x337408584c707aa 0x12841be43d58252) (w 0xf54085843988d6 0x164031800c87ab 0x5f40a085a28943 0x5f609f85968283)) (q (w 0x131e06780b30b49 0x146611f860b0da9 0x16943a980b90b45 0x1aba305c5ff098e) (w 0x5f2073c17501ce 0x7420bec57f0586 0xdcc40b41d1895e 0x201c00388088587)))) (q (q (q (w 0x1b56164838086e7 0xace241845b0565 0x182c26380e90a31 0x3a62ff8587045a) (w 0x1562116cafb05b5 0x1922103c207093e 0x19ec255856d0ab2 0x6f414d890c85b7)) (q (w 0x10fc16d858b06fa 0xa6e17e827d0956 0x1f6a16dc65306f9 0x19ec103443f89b6) (w 0x1f52103c5fd0936 0x34b224fc7db05d2 0x15dc58344db853e 0x10be2e9842e8a33))) (q (q (w 0x182e241826b1019 0x3ac0a0824717c1 0xbfc0c1853b044a 0x17f43e580dd1c66) (w 0x352420a40eb80d6 0x8942a741418462 0x1d94247879117d2 0x1f6c339853b01ae)) (q (w 0x3ac3e684230566 0x1e441be40eb8fa6 0x150a159c20f01ae 0xcda17fc64f16c2) (w 0x19ec44986710112 0x3ae075849b07ca 0x156219bc3e513f1 0x3ac3e744158956))))) (w 0x150e00387d081d7 0x59c42f838912a9 0x117c1f6800f0be6 0x2a7c6450fa2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(3,66527433515093),(4,70126109906042825508036648),(5,116558232870965),(7,66526561099861),(11,1148544910854865062),(15,139102516093015),(19,66800826099900788803485832),(20,73753035317191151109456005),(22,1581108),(25,15101075639),(26,3689691127350883926025),(27,34088551882759),(28,103914653884478),(29,2454411749613514542705138114822148),(30,104465886683271),(31,70124560519167615516966952),(32,15101255893),(33,633902378396452642630600884401),(34,9076757451601110794292),(35,348491517697192112757312915559641983074477),(36,2576175541549510750351607013744722),(38,314474553005986137548154847276),(41,79792683055667943508590596),(42,38388006873149258003284014),(43,1035932928863944745),(44,9195020328),(46,106115153993780),(47,100609676443681),(48,959381083127947397),(49,9195003944),(51,2040039),(53,1122344),(54,9445881489759759949876),(56,1876181),(57,391858251249393671),(59,378322711207911430),(60,67103315809224227145515142),(61,572010484829167648),(62,15089828512194930057237),(63,2287643987311497232388),(64,117110941679752),(65,1310772),(66,117107988701224),(67,28412966872745219692077060),(68,1139534415615680711),(69,66800826302577616448790664),(72,1319008),(73,378347999841009668),(74,1318928),(75,79171347292193),(77,1031427681042202664),(78,127008962437172),(79,4611978786491718869033),(80,524930102672417253277450035241),(81,70126220505419381507285014),(82,307038449662306733038871625760),(83,118207835955252),(89,10000425012),(90,123709286187092),(91,117107988783156),(92,10000310324),(93,134154714497157),(94,14295408692),(95,117107988668468),(96,954845044417790005),(99,100615247167620),(100,1787976884513071108),(102,16979255381),(108,1139537163924217958),(111,136904298913844),(113,14429642884),(115,968374534258720808),(116,1148543811342204968),(117,77077507471096997283799080),(124,85233956170207278378991634),(125,69825297080375),(126,12819292332),(128,140203236450487),(129,119859586490514),(130,1148555359436415127),(131,959367334869762088),(132,309510701745762383706624155669),(133,1153045213960839328),(135,1148541614467727558),(140,572025875844210733),(141,127557309071505),(146,12953239697),(154,9371954864486903152700),(156,8486529200182671515712),(157,17115838899642535859787111778115502120),(159,95118829191208),(160,4612100396326041591828),(161,125905692565544),(162,90718635196456),(163,125905154768936),(164,1148545463832027319),(165,544992185599828009),(166,125905692565556),(167,125905155432500),(168,774709854475821097),(169,1026915284114505769),(170,117108727005224),(173,1148557008100360244),(177,127006546518056),(178,572013781216280623),(179,4612172460519162650677),(180,1148544913673797847),(181,73751559406502081165688884),(182,140202162659526),(183,100617059360808),(184,77078319199895483877146748),(185,127005338427432),(186,100616522227752),(187,127005875298344),(188,127004801294376),(189,4686036000755103023157),(190,1139511322648936488),(191,819750800901324841),(192,70126183859667699789512744),(193,1148518521837371432),(194,302089107283003952454703890501),(196,126459139006569),(198,314474552673922236670552981580),(200,1819489987813892140),(207,139102651064503),(208,97317853143080),(209,128104178720808),(210,139644487065687),(211,1044931881714614312),(212,8560081975006121230376),(213,1044926384022028328),(214,1044931881714384936),(215,1044931881580167208),(218,118210453495860),(219,14295416965),(221,1139536064412590180),(224,270246217769164845),(226,562985691106353184),(227,4575080795294830805029),(228,436884902009708561),(229,127008962781399),(230,1148557009912316124),(232,140754602877111),(234,12819341489),(235,69521647351997886754103337),(236,1153061708313092311),(238,117110941679656),(239,604184865318429929678664278057),(240,17114341416),(241,127005875159080),(247,68725651234869),(249,1436703261813415940),(250,572024226576769071),(251,490947339595644932),(252,314474553005990655443782287404),(253,140204176105638),(254,8560329699926749085863),(256,17114456257),(257,628943666140936430689460854825),(258,140202699505868),(259,1148557009576796375),(260,1139528367697559616),(263,1761487),(265,17531453724441157293981700),(266,4058752127205888040982),(268,252559415088166876883751968787),(269,140203236532400),(270,11879702568),(271,1013430877068820640),(272,123709756711120),(273,4685941425715099918383),(274,11879686184),(276,140204712960052),(277,16712015912),(278,38083524784860919811653676),(279,16711950376),(285,139103053717710),(286,1098995419348910132),(287,12282388532),(288,12550823988),(289,12013690932),(290,4464566958540355608614),(292,55531041890309),(293,14905541204447678767136),(295,110016271425549869557055508),(301,4686035998007196393489),(302,103365100077108),(303,1098981675118133300),(304,117110202990646),(305,1098976176620339252),(306,604171565252566992884712636468),(307,1108011415166705716),(309,70126146709437536547643445),(310,140203236532443),(311,139103590424628),(317,104465886920854),(318,1148557009174143191),(321,1107989974219931700),(322,140752589611168),(324,1153045214430716119),(325,1099008066954502340),(326,8302025743297101955217),(327,30829748429675369062522886),(328,5172633486054134205238603736866857),(329,454899300049502253),(330,9076798001593231794228),(332,309514329667076999896604573728),(333,1148557008301646012),(334,139103590695076),(344,110016861721360227189096492),(345,17114521804),(346,8032641370782863038724689525047302),(347,127008022511748),(348,2072769),(349,139100906020916),(350,106115557072948),(351,16980295892),(352,2109620688964945342835172097466404),(353,7896161332229927927872),(354,15101255873),(355,1148555906574876724),(361,9408884439714182652111),(363,14905541237433698803765),(364,314474552378742799696000426028),(365,9445881518898026217662),(366,1432213955031851062),(368,106115690905654),(369,8265109688217842221120),(370,9150598488138068787264),(371,17114652865),(372,1148557008570081344),(373,1148557009576845505),(376,14429986952),(377,38387195238944507204976679),(379,222852783929048800919285923860),(380,140200551833772),(381,562985690569449504),(382,1148557008301646014),(383,9408807857077154185280),(385,140203236565127),(387,562979093835259945),(393,869291495843684413),(396,64379912048927321551708201),(397,5192928283521803768453551821955104),(398,127008023158919),(399,9445777924561254482056),(400,37782916828106973918961705),(402,1148536114761793588),(403,15053106167432971141196),(406,1139537163924963430),(407,77380034168461628520775712),(409,117111210000518),(410,15369609352),(411,123709823836320),(412,1148548762098712766),(415,8449613206687674122437),(416,1139528367697477686),(417,123708347261064),(419,1153061709319823575),(420,1824013929413140486),(427,1044962122311065735),(429,1751935993403334700),(430,70126147029229946415054908),(432,563005484933062701),(433,3837170492802037260324),(435,1098981675117879348),(436,127556637982760),(438,1098981675117215781),(440,15101288641),(441,7896161326732369788982),(442,12953460776),(443,15090008645184774283296),(444,138553499295956),(445,25389729855899471699959829),(448,3173222820734921252885),(449,4686035980413466746921),(450,572025878663061551),(451,68727664648261),(453,563009333223759925),(455,1819489987679658030),(456,127557107761288),(457,9445881522749001277492),(458,140202833731774),(459,1121518367771648213),(460,136904567431383),(462,64379912125488515552550953),(463,1139537157682937943),(464,140754200207543),(466,772468305686171296656277982380905747113042722044642639876),(467,47834259382294),(468,463926289976598566),(469,17114800343),(470,136904567349300),(471,8412201743549473300500),(472,1153045212618424485),(473,21104030036372685446239567487525290016),(474,2089209),(475,139103590424764),(477,562985691240636452),(479,139103724937380),(480,120960977658043),(481,117110606028852),(484,563003284902903825),(485,126451958226985),(486,12396648917279309037584),(489,140204712960188),(490,1153045213960741024),(491,123709689569425),(492,38386567995586860485615652),(493,314474552489400733494193520660),(495,1787975784867209222),(497,140202833535100),(503,2576135918400793430707230954848276),(505,50583239565331),(506,563000536660934676),(508,35738087759892),(509,3099332257800228478997),(511,118211661586564),(512,74357940935342691024519315),(514,36573806527532013881565225),(515,1044930232312725544),(522,1148557008301695191),(523,1148541614467686593),(524,136354543091924),(526,134155788370125),(527,2576138397908276654113774499119148),(528,34088551882774),(530,14429986964),(532,136905708183592),(535,1130538761300140230),(536,122060220711062),(538,9150598488138068394000),(539,38386567995586860485615637),(540,9445746398265291145376),(541,38388006931717495716503634),(542,16711901399),(543,140202161963060),(544,1148541614467506348),(545,52232909922324),(546,563000534983155748),(547,1112515566226948150),(548,1010196854678509964920586076204),(549,8560325195777566638213),(550,563017579560869933),(551,77078356160950272977076413),(554,1099005318040232005),(555,1121520017039089871),(559,8322211925),(560,3542193746401240399948),(561,1076417492459233350),(562,309517654397570906560058212428),(564,9408979005957957517398),(565,1153045214363558048),(567,15101255878),(568,1139528365683712054),(569,134153036259380),(570,9298194958170220077161),(571,4021840609816753848364),(572,138553499295951),(573,475424290046519946943859703848),(574,2040001),(577,4612140935321771057205),(583,140754602877100),(584,866596112242166784197556568142),(585,563009333559468052),(586,69827377619015),(587,136905574064343),(588,4686036000755102965813),(591,1148536110801780800),(592,9799016488),(597,140204712845519),(600,9298113876332685008950),(603,4648867771589668995111),(605,864760401983094836),(611,1108019661033857076),(613,123709421158521),(614,1153045214430625888),(615,15369609380),(617,138552692973661),(621,1148541612991053885),(623,9371981942711529709673),(624,1144053407936053374),(625,130300517253171),(626,2515276312909971341079932716826660),(628,67625804152854),(629,16979329111),(630,77380661425344924375326928),(631,68723436593172),(632,117110606282804),(633,1044941227563221032),(635,1062977070777794724),(636,105559827841088),(637,4612140932571314167849),(638,1153061709118496958),(640,8523219990610918957096),(641,138555176222784),(644,9371513496330056687701),(645,16712114228),(646,4058752127208774164559),(649,468430990793383983),(650,139103724937412),(651,130857387614374),(652,9408965499558934593647),(654,1139538264443338957),(655,7896161326732369723446),(656,563007134804648013),(663,4021845122214286106644),(665,140752857964720),(666,38083524775852071021019158),(668,128108608659496),(669,1908776),(671,15638257704),(672,562985691240636436),(673,117655865196629),(674,53332421566486),(677,15638241320),(678,134151425646644),(679,4340735267804494173538577983963189),(680,1108003718115483700),(682,436900846740611104),(683,67076048461901),(684,139103322218702),(688,563000535318700052),(691,10067419188),(696,15101313217),(697,1008875592206434356),(698,1121517267924459716),(702,140203236565158),(703,16980549684),(704,16711983329),(706,16443416628),(707,16443547700),(708,1148539965200146604),(710,1108009218089869462),(711,4464575975085928947734),(713,17114652887),(714,9408979005958091751510),(715,1098981675453677620),(716,117112081981492),(717,8560329705974398591153),(718,571992890495377430),(719,215419098289421144135301373970),(720,16577388670),(721,824250550828695592),(722,9076897063189559279668),(726,140204578554060),(727,5192928275964873094176271323553833),(750,103907540246564),(752,17114259508),(754,1098976177224319028),(757,76171329511625752029855796),(758,1771072099552969424901),(759,139100905914420),(760,860287595594170409),(761,53332153114692),(762,117110606323764),(773,574459188965331827505492312117),(774,16980582615),(775,124807187562548),(776,17181909032),(777,4649007398023202455628),(783,563003285440143392),(784,15100813328),(787,387322213545615364),(789,14295687301),(790,127554490236968),(792,8560257624737571733544),(794,38387453493360987906490416),(795,124805576818740),(797,1148557008100057140),(799,4361032538128893993128264437407782),(801,106115154108456),(803,140204712501300),(804,1153060608667254972),(806,140202162692231),(810,117112082309172),(811,101553347880813606199631905),(813,16710942784),(815,140203236565190),(817,140202162446388),(818,12483698728),(821,1153061708313116862),(822,113260906021007),(823,631423777755100336306609701014),(824,13960265768),(826,463926291520200745),(827,1049456374747553926),(828,10000318516),(831,1044962121573073041),(834,1013427027099820072),(835,3136266277794537988117),(840,1062975419294580776),(841,1157563659410440256),(842,216055242866692),(843,117110270591123),(844,218254266122244),(845,414377898519330836),(846,213858904293420),(847,222652312633348),(848,3318039),(849,70126220505421030774784055),(850,959351393092788276),(852,77077581330118790929023142),(853,9076694401208206639236),(854,9408979015304477073461),(855,968374536339898420),(856,722987208486467894123423760388),(857,122060220809399),(858,2361457992901419450412),(859,210474894029341685010047090692),(860,9371959417022582866041),(861,140202833797267),(862,564539045773468648962899058743),(863,855784545252950148),(865,9003038026551904075828),(866,544994935452770372),(867,2028456387321843234921523932602389),(868,3350805),(870,486445391383273513),(871,118211795263540),(872,2089185),(873,3350807),(874,7047043592457938182165),(875,140202833797265),(876,37936842579973),(877,8486529217774857560160),(878,3318043),(879,1148557009107083447),(880,135802303709236),(881,14429618321),(882,1121523864859607092),(883,122610378350624),(884,3318049),(885,314474552489441285133971152949),(886,69521425950584441463431209),(887,134155788247245),(888,3252517),(889,1196169),(890,8523260553794293334068),(891,139103590686896),(892,1148557009174118615),(893,17114800168),(894,4686036001857030864941),(895,14429986856),(896,1040449725516660871),(897,117108055801990),(898,16980582440),(899,103363018915880),(900,217707194990636),(901,1040453574143393942),(902,222105241501740),(903,224854020571180),(904,309511305987302251089151295506),(905,74357498019799896817729576),(906,125906363392052),(907,1139538264443338916),(908,4058752127206357917737),(909,140202833854684),(910,4685909879623900274705),(911,51682885427219),(912,571987392802971689),(914,9076843019994030727208),(915,9335083931169112621096),(916,140754602811564),(917,135255434215631),(922,6715186856612164182057),(923,1148544913472233662),(925,3219781),(926,140204712829133),(927,140204444647464),(928,36573806365385931802943496),(930,4685936901221664596009),(931,125909182636178),(933,3285319),(934,3318087),(936,222657145061452),(938,563017030140936269),(939,391843407506776071),(940,117110270623796),(941,2072801),(942,609133602643964089856338354214),(943,68723436593188),(944,2535558717676554579405567271665672),(945,3318097),(946,17114521798),(947,314473646016437503046470606892),(948,17114325164),(949,77379812681405018284089436),(950,4685968447310448222249),(952,436900846203306001),(953,12282232968),(954,454896551404675113),(955,3318111),(956,887265758219247657),(958,53332153114644),(959,4685941425712012869679),(960,490930295487635460),(962,4612122914324514005045),(969,123709353992340),(970,101554380970547025157554192),(973,4464575966839121977352),(974,1153051262348697776),(975,15503990999),(976,1153027619761160244),(977,8486515701484524347494),(978,69218862368708617372147772),(979,468430989786751023),(980,3837377668281373466665),(982,138542827675701),(986,1148539963723669556),(1018,9445746397715198877729),(1059,126453904359440),(1072,69827377741886),(1073,51682885672982),(1074,563009333223923780),(1079,67624126308374),(1085,17114521810),(1086,1237124),(1089,15100993684),(1090,1067469668241670228),(1091,1134995625105686592),(1092,125352446599209),(1096,51682885673030),(1097,140752589668572),(1100,463901001746030614),(1103,4538191810746502094868),(1106,140200014921878),(1109,127008023134358),(1110,135256373731543),(1114,9445881522748867313852),(1118,32989040255012),(1121,387322213545590788),(1125,140752589652128),(1126,30240126828564),(1128,136905574121655),(1130,3320765255823988736044),(1133,140754200461495),(1136,118210855846020),(1138,1157564204669730870),(1141,1121523864993710215),(1145,31131979875570177766735876),(1146,77380661366798127675728055),(1157,69825498669118),(1159,7010483406423381401742),(1170,12282159236),(1172,32989040254996),(1173,10067542161),(1175,69827377725500),(1176,571992890495352870),(1177,572025878327337013),(1179,127557644689544),(1188,38387195238940657437827113),(1189,9445881522749001547998),(1194,3689754181594427990020),(1196,572010484829167686),(1197,34088551882790),(1199,15369773189),(1201,68725181653069),(1204,3837377660034230853670),(1206,571992890495377446),(1214,77380034150470326601253037),(1215,1153052362061512877),(1216,77380550686333686760734924),(1217,140204578291884),(1218,135254628819094),(1220,69827377856604),(1221,7821982504282990583861),(1222,4686035998007666155573),(1224,77380550686333686760472748),(1228,9076653868811292082326),(1239,68726725247027),(1242,68725651431484),(1243,563000536661000252),(1246,382843355278901268),(1251,1148553160883396798),(1257,30240126844950),(1259,572010485164728352),(1260,1121531010141839510),(1261,563000534983155732),(1264,1148553160883421371),(1267,136905708339413),(1270,1228945),(1271,563017030140862524),(1272,2040033),(1278,8302025743298712887456),(1283,16712122612),(1284,140754200477925),(1285,9445804950009323200717),(1294,38387490413869084560539692),(1296,127558449922184),(1303,9445872513900344090685),(1304,1121524412534521910),(1306,1153045214564835488),(1308,105011884302430),(1309,10738647173),(1311,136904567349431),(1325,1153061709118496990),(1328,127008962699430),(1340,544992186539229222),(1343,127008694124680),(1350,69827377872958),(1351,127008693616775),(1352,9445881518899099844780),(1353,9445881521099733975103),(1355,1153061707843354796),(1357,140202833862860),(1361,14295408774),(1373,4612172464368527310884),(1379,495452590638030889),(1383,53332421550148),(1384,572010485097603104),(1386,140204712845502),(1387,1153061709319692478),(1388,8560316187477793742984),(1390,1148540514956067020),(1392,4575080794195117850668),(1393,4575067281746565644332),(1394,140204712845505),(1401,1148524020469465248),(1403,14899929223),(1406,4648867771589467684908),(1407,4648867771589669011500),(1413,69825296998447),(1416,2361444477154332344336),(1421,1153061709319749815),(1423,1148557008100319422),(1426,3837386676580274069545),(1431,68725651152941),(1432,68725651284027),(1433,1004420927289540672),(1434,468430992672219143),(1436,77380661429843023692267622),(1439,3837386691975785865248),(1450,968378385771675814),(1455,69825297129531),(1456,141295700901952),(1460,140203236540631),(1465,1004420926618452022),(1467,108312969494662),(1469,468396903785209861),(1470,1148555359436914878),(1471,127008023158934),(1472,468412297619251205),(1475,122604070346814),(1479,572024229395554366),(1481,76171329655755785862004884),(1483,572025878461554743),(1485,1035953266741813289),(1487,68725584339004),(1489,1819489987478298665),(1495,4648863265240792809516),(1496,1148544913472413846),(1499,118211594346631),(1506,463926292258414633),(1507,140203236368577),(1509,127008023117960),(1510,1786065),(1513,633902378211985201893505482950),(1515,1824027674583752780),(1519,14967038156),(1527,127008492937366),(1528,8560316187477793636484),(1531,8560316187478465282246),(1532,3837386668332997222436),(1534,112713230590085),(1537,69827377872990),(1540,9408974512256620175567),(1550,68726255427661),(1551,463906499438460975),(1554,42374132388109497791028127430919815206),(1556,140752589545632),(1564,609136323133309965396133789758),(1572,10738630791),(1574,3689691126247949647876),(1579,468400752277233669),(1583,17114800357),(1590,563003285842878496),(1591,563000535318634528),(1592,140752589668512),(1600,17114521813),(1608,3209981195393813356548),(1613,571992890830938160),(1615,140204712976574),(1616,17114800372),(1618,1098995421161300116),(1619,436884902143926289),(1621,139104932921559),(1626,123709689569486),(1627,4686035998007800373303),(1630,106115489988780),(1637,1153061707440644256),(1649,562985691106394148),(1650,15503909011),(1651,1153061707910340784),(1652,2597141),(1659,12282232967),(1662,140204712960220),(1668,13221675141),(1669,136904768659639),(1670,16711983287),(1679,1040435979809603750),(1688,563003285440069692),(1691,12752183462),(1692,927845989125062799),(1693,563017029805056045),(1696,122060220711095),(1699,563000534983090213),(1700,563000534513369133),(1701,391858251249369095),(1703,82473305383048),(1707,1148541614467629239),(1711,140203236565207),(1714,544996034964398118),(1717,9261373532570748764310),(1718,1153045212618539184),(1721,572025879535558743),(1726,15503909074),(1728,122606351818844),(1731,563003285440184340),(1735,114905475432480),(1736,10738647061),(1740,454893802491289620),(1741,1837521980522930254),(1746,463926290647785513),(1751,33539064520742),(1758,633902377325937933076073472041),(1760,47832447107091),(1761,563017029335531597),(1764,14315123789751604518916),(1768,563017029805154349),(1769,10256777048639016419346),(1779,8486529194685113376822),(1787,1153060608801571021),(1790,122060220588179),(1792,454892702778335252),(1798,234199826416320516),(1801,14765695109),(1803,572025878663061566),(1806,463904850171043881),(1815,10738630803),(1819,572008833883758630),(1820,15100993672),(1822,454910295165779973),(1823,38387232159450402621153321),(1826,17114259622),(1828,240188478282967622498522669102),(1830,38387232159441056772317225),(1831,123709488275639),(1835,68726725238869),(1840,69827377856572),(1842,454896551270432809),(1847,572024229798355023),(1850,3837377684775725506565),(1855,1819524072808636460),(1856,982955826473883111824445194263),(1863,554003234286264358),(1868,468430992672546863),(1871,1148555359436857534),(1873,2398355985748178935849),(1877,105014568083509),(1879,98531291680769657035685929),(1927,572024230267854903),(1932,292763115857453076),(1955,382836208453361669),(1964,16980123831),(1972,4612172457768839995430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751536 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa422f84690fb5 0x149c2a78469853e 0x120c135884a8a9f 0x1f4c2a7832d10aa) (w 0x132c075853b0a86 0x3522075c7cd01d6 0xe2a0e2c1c5096a 0x3ac3e7432d8aba)) (q (w 0x1b1c0e2808681d7 0x15041dd80190462 0xe2e09f8406838b 0x1d9443d856707fd) (w 0x150c1ffc0eb01ae 0x17f414a8d56880f 0x176413242958936 0x161c27b84f50652))) (q (q (w 0xd1423142658ab6 0x116c4da8d8688c7 0x26dc194835c89eb 0x13de293883686bb) (w 0x17cc3be801b0075 0x13dc41c403b801e 0x153e36d8de70076 0x13da2aec21d035d)) (q (w 0x33606680d90452 0x90412f829f06b9 0x1f4c0d784d30cca 0x161c0a387db00d6) (w 0x622114c54f0a4a 0x3ac066822901d2 0xffc20c83ff080e 0x602066c7cf0c0e)))) (q (q (q (w 0x992025c1ab0096 0x78406640e9853e 0x4a418f8342819b 0xada075c53b00d6) (w 0xd4c29f8369067a 0x1aa20bcca6102f2 0x18b40d681d305f2 0x6260bb853f00d6)) (q (w 0x19cc36f844f1169 0xd1a0f0c5830bf6 0x8a6327882316c2 0x145c29f816d03f9) (w 0x2da42eb83530b06 0x7ec0f0416d819a 0x8120fdc53f02ee 0x7ec40486ad06a2))) (q (q (w 0x1f6c339894b1bee 0x14fc2c185fb08be 0x62430541fb819a 0xaa43e987850a7e) (w 0x7ee0b680cd03f6 0x3340fd81891009 0x14c419582b483fb 0x1f41ef874f0f16)) (q (w 0x7f4039840b0282 0x206441183ed08b6 0x7ec40d82c30412 0x1f606684ff02da) (w 0x174427682d31969 0x9b433d849b14b6 0x25fc3b4866683f7 0x160c2fd83e509da))))) (q (q (q (q (w 0x33429f807d0cf6 0x1f417380cc80fb 0xe4c0ec837c80fb 0x2f4a0fec4ab0ce6) (w 0x7f43ed42058bf6 0x5cc0d6425f8b06 0x5a0b9c53f043a 0x3343e5823f02ee)) (q (w 0xec3e8401780fa 0x1f4c0b6807d002e 0x14fc0fd84ca802f 0x1b0200bc017019a) (w 0x6405883fb06b6 0xee0e281370432 0x150200bc0170f9d 0x25f201dc3bb0076))) (q (q (w 0x278454b82050cca 0x14fc2c185fb0946 0x19a203ec67b04da 0xb2406183451ad6) (w 0x17f470e88991b7a 0x174c1a282908163 0x4de2fe84330862 0x186c4f7416d8186)) (q (w 0x1c2210cc2a5040b 0x9961f9869903de 0xa4626a85370a39 0x9e410a82c90a31) (w 0x38346c3421582c2 0xd142e9810e856b 0x30c24d858f042a 0x852087c49b026e)))) (q (q (q (w 0x10ba09bc52b02da 0x17f46de8137068a 0x14ac08741378a56 0x8e41f885bc821f) (w 0x85651d86be82db 0xcc2169c2711d01 0x8d42078e0108b2 0xc05583f107e6)) (q (w 0x2b45c089bc846b 0x16543ed42e78262 0x2e6c64f884e85f3 0x1f6a1a1c0170a5a) (w 0xb241a3c7d115aa 0xbfc40243ff88be 0x215217fc45f0fa2 0x14ac1a18d5f05d2))) (q (q (w 0x74440942e9802e 0x59c09681f683a3 0x26d420584450906 0xaa422d89db015a) (w 0x103e6af880c880f 0x10be6a481f702cd 0x1f4c1ff8407002d 0x103e207880e880f)) (q (w 0x404219c2671735 0x21ea080c0170bfa 0xace2c382b30dde 0x134474c8361175d) (w 0x193c40782b3101a 0x116c59880d71762 0x1e02159c64f16e6 0x66c5678e570026)))))) (q (q (q (q (q (w 0xe8c0f68613032e 0x31bc30f84bd175e 0x2cc4159805f0982 0x108c22d80170c9e) (w 0x103a159c3ff080e 0xacc295852d0202 0x40620380170592 0xd44159c41d06f9)) (q (w 0x197c26a8587138e 0x203c40685fb0b06 0x5c1b9852b0a5a 0x40416485e1089f) (w 0x193c2038573080e 0x4b474c822c8203 0x101e31e84450b62 0x65c2db82511b0d))) (q (q (w 0xab411688f31d32 0xfcc1738219080e 0x357c40e440788b6 0xb440244598292) (w 0x1466016881c89ef 0x36043d0426784ce 0xa0a28ec67d0f6a 0x12bc39b428381ba)) (q (w 0xb2420387d70f9a 0xffc00b864f0202 0x116622c87d6880f 0x101c292852b0a5a) (w 0x101e08080170f96 0x13dc298c51d0975 0x116c08084070c9e 0x1bd440f440787fe)))) (q (q (q (w 0x12dc0ca405d80ba 0x1904183805104a2 0x187c1c485b5022e 0x2b41ef83310aae) (w 0x14b422d877d0be6 0x1742274117800e 0x1cbc39d86e9022e 0x14b416e872d0e66)) (q (w 0x101c3e880070a56 0xffc16480170c9e 0x8d202ec7d30202 0x4b41ad88c30e72) (w 0x22640b08031032e 0x2152080cf470f36 0x327c3ed411795aa 0xb2400b8101022e))) (q (q (w 0x84a080c42300ba 0x357c08b42358156 0xb7600b852b0686 0x2c7c255839315b9) (w 0x1f6c1c9c5fd0ce6 0xb2416e810107ff 0xb761c484768203 0x120c0b38d31060e)) (q (w 0x3722203c2a90462 0xaac6a3454f86b6 0x5840cb80130a9e 0xac469840138f36) (w 0x112426042b188b6 0xac4184861f097a 0xb2c1ad870f0f1a 0x1f5a224c45b059e))))) (q (q (q (q (w 0x11246e886151d3e 0x101c22d82c90026 0x17416582cf0202 0x39d41d24013802e) (w 0x2f142688a790752 0x14a1d2c161158e 0x139c057819d000a 0xc5c698864118ae)) (q (w 0x1b04353845b07ea 0x2e040b680ae800b 0x2b3c30c844309ba 0x13041d188d508ca) (w 0x1b040028309097a 0x116c16782cb06b6 0x108c00983610a42 0xb3c080840708b6))) (q (q (w 0x1600b805d0596 0x55c3eb85830a2d 0x1b24057808f04ee 0x6c1c483310e86) (w 0x13d469886410b6a 0x14b422482ab1ba2 0x116c20380050a56 0xb3c16580170202)) (q (w 0x117c3e8400580ba 0x142a14013800a 0x20e42be883680a7 0x23c13b83a702ae) (w 0xcc43a186c9015e 0x16cc00d838912aa 0x34c45cf86410b6a 0x11241558dd109ea)))) (q (q (q (w 0x101c029852b0a5a 0xb3c002801308b6 0x1602e80170596 0x4e22f849f0fa1) (w 0x36644b482870469 0x1f4417480130eea 0x3d1c164800508be 0xb7a029c01700ba)) (q (w 0x2ac0af869f0e66 0x6c409688cd032e 0x5c7a380530366 0x1f44174864f00ba) (w 0xffc164800508be 0x14e164845f0fa2 0x2ae1f98f470c4d 0x6543c282510281))) (q (q (w 0xc1c10989d30156 0x3d1c118821907e6 0x315c0fb40ab88b6 0x116c1fa8d310c82) (w 0x116c12784928203 0x1bc439182ae8283 0x12dc0cb813d827a 0x104a080c101050e)) (q (w 0x2bf20cecb8118ae 0x16d430d84e706c6 0x116c31e8d310c82 0x116c2978492846b) (w 0x8e40478276849f 0xabc67480ae85d3 0x12dc0cb824f05d2 0x2ac0808235050e))))))) (q (q (q (q (q (q (w 0xb7a057c45b033a 0x34c4320838903e6 0x6cc22d819d0203 0x258c24841f38362) (w 0x1cec3bb833106de 0x219416f872d0e66 0x7cc11ac1cf1cae 0x6c40d9845b033a)) (q (w 0x4bc2af8aba83e7 0x2be22d80af03e6 0x34c4320801b03ed 0x4f2097c45b09ea) (w 0x7dc209413d8a5a 0x26ba0f9c45b0926 0x1adc13b840b03ee 0x6540f982e90c4e))) (q (q (w 0x2ac22d84b7027a 0x2bc296812f050e 0x7400a8194827b 0x104c00885ec802b) (w 0x4f435a8159002a 0x2ac22d812f050e 0x402008c0af0a5a 0x5c296845b0c9e)) (q (w 0x108c22d864f046a 0x6c40d980170a5a 0x13d400d8d30802b 0x124c00d8864803b) (w 0x4400a801d039e 0x5c3278423015e 0x14c22d800500ba 0x11fc5be87d68023)))) (q (q (q (w 0x1d5c62689630972 0x370431c89af0c2a 0x193c09784b703ee 0x14b4295845b0592) (w 0x1df42f9801b000e 0x16d43ab4015802e 0xe9c2158557069a 0x1cec3a580c90662)) (q (w 0xb7c39687310e5e 0x6c00a81b30362 0x1df42f9852b0a5a 0x443e8800707da) (w 0x5c327800500a6 0xce45b4400580ba 0x7642180118b06 0x1aca002c0050fa5))) (q (q (w 0x126c33488130ba6 0xb2433d85fd05fa 0xf8c4044053800a 0x14e002800100a6) (w 0x17618b87f50c79 0x2ebc0f6836d032d 0x17414f82a90546 0x170402980170c9e)) (q (w 0xdf41f086150baa 0x126c2fe86690c52 0x1416483950cf6 0x1400087d080a7) (w 0x2ae0e9815080bb 0x10a029c05300b9 0x160c27e821b0a7a 0x208a021c3e50cf6))))) (q (q (q (q (w 0x203202ec8130066 0x1acc2e885c1083a 0x19a4314837d0ba6 0x19ec2fe849b072a) (w 0x1400087d10592 0x40622884c2815f 0x1b440f413d87c2 0x7b41228d65101e)) (q (w 0x18f414f8287045a 0x5c32780af027a 0x18a41be86150aee 0x160c02e83950cd2) (w 0x19ec2fe849b0cd6 0x43e882c905fa 0x18e2029c00500a6 0xf841bf84770202))) (q (q (w 0x1b456387d680db 0x1854314837d0fb6 0x19ac33485770b06 0x19ec2fe82fd0936) (w 0x1f6a036c017072a 0x1b43e840af8a82 0x1b616482cb059e 0x105c35d87471039)) (q (w 0x17f4334862906fa 0x1f441ca867b0936 0x89c26d41018002 0x2b1c09e881f0c7a) (w 0x15dc30a8a91002e 0x18a41be866b0b06 0x1f4424d85fd0cd2 0x4041ca867b0002)))) (q (q (q (w 0x1f4417e87db0203 0x14000805300da 0x18a415940538592 0x19a45cd85c10ba2) (w 0x5c2fe849b03f6 0x1b629283950cf6 0x14ac03680430f45 0x126c5484043802e)) (q (w 0x6fc265867b0bfa 0xb24002804300a6 0x14e02f87ca800b 0xc3c1a3806d8552) (w 0x4f60038005062a 0x2b5c3278b6103a1 0x14420acc64f16c2 0x16cc2db8387006a))) (q (q (w 0x3094128840d0826 0x23cc12281970336 0x116c1f982e70432 0x5c32784bb032b) (w 0x4440f419b8bfa 0x4f40ac881b0336 0x5c0ca87d68023 0x147427b41958e6e)) (q (w 0x443e9845b032a 0x12bc09e81590bfa 0xe4c70e81168023 0x5c00287db193e) (w 0xc43ae82b4827b 0x116c0ce879b02c2 0x6545d887d6832b 0x67403f80c30337)))))) (q (q (q (q (q (w 0x4f415485fd08b6 0x440028017061e 0xd14061866e827b 0x1c6459282790aee) (w 0x740d8c5fd02c2 0x440028017027a 0x6c459c401d895e 0x2d84257813d963e)) (q (w 0x84a0d9c0170c9e 0x116c4ad821907e6 0x74e016881e83a3 0x1fc06181d11762) (w 0x6c4171845b033a 0x740d980170c9e 0xb8a008c0050022 0x767a38e1d03a2))) (q (q (w 0x2032008c4af0021 0x92447941b19636 0xfcc0d889690fae 0x15b452d864908a2) (w 0xa7c311867307a6 0x1400b830f0542 0x7b618088128367 0x1da40f681b30c8d)) (q (w 0x208a0d9c011095e 0xbfa0f6c81305de 0x6cc0f9c64f05c2 0x1b418741b38022) (w 0xc04402406d862a 0x1b4327821b85c2 0x1b600880050366 0x296c2bb87190fad)))) (q (q (q (w 0x19cc31180170df2 0xc0c2f841b3895e 0x17f40cd42278afa 0xc3c0d987db0552) (w 0x12bc0618005002e 0x1f6c22d819d00fe 0x1b400280170366 0x2b9440f419b8fa6)) (q (w 0x6ce00b8e1d10aa 0x160c4a581710451 0x193c5b085fd0366 0x1be42bb871882e3) (w 0x5c01687db103e 0x12bc2fe817104be 0x6ce17a881e82e3 0x5c42fe81951762))) (q (q (w 0x6560618017000a 0x1fc0ca82f51665 0x5c422d801d033a 0x5c00880050c9e) (w 0x1f443e9819b00da 0x19cc2474011800e 0xc3c15587db0fa2 0x440df8007000a)) (q (w 0x1b60f98158803b 0x111203fc0070fa2 0x4b403f845b055a 0xc9427b407f802e) (w 0x1c3e887d300fe 0x1fe00881bf003a 0x4b600381710fa1 0x18e20acc231060d))))) (q (q (q (q (w 0x74a0b8c63d039e 0x1da43e884af16fa 0x16d430a827302c2 0x4b422d815902e2) (w 0x7400881bf000a 0x1f4c03f8017000e 0x7602f83148023 0xc54089867b1995)) (q (w 0x1fe2a180050022 0x17624d8b1f00b9 0x126c33d84151125 0x5c40f6805c82e3) (w 0x1f3401987ca80bb 0x656008807f0067 0x1f4424d81010279 0x40633d8017000e))) (q (q (w 0x6cc09ec49b02d1 0x65400b85af0202 0x1c03f87d1000a 0xd1a008c0110cf6) (w 0x2e6c421843304d6 0x103c2fe84230a4a 0x5c008852b0a5a 0x4066af834280ff)) (q (w 0x78203fc59300fd 0x357c4278b690b86 0x5a600b852d0a4a 0x14ac207830100fd) (w 0x1fe00b80110a5a 0x203c22f826b0bc1 0x149441c8b9b1086 0x11a418741958a56)))) (q (q (q (w 0x5c008852d000a 0x2034113844e8337 0x1fc0ca819b003a 0x5c008852d000a) (w 0x149422c840e803b 0x1fe00b852d0a56 0x16b20cac3cb002d 0x2f1c32f84fd0772)) (q (w 0x2014406867d0e6e 0x2df430a81848337 0xd14213847f090a 0x207422d85f30cbe) (w 0x14940cd81491036 0x20320a4c3ed08be 0x5241808185844e 0x1f4400b852d001e))) (q (q (w 0x7403fc19500fe 0x370c23b401d8022 0x16d42dd8149935e 0x55c0bf827303ca) (w 0x5fe134857d0606 0x5fa0cdc889002d 0x1f6c6d7845b0556 0x66c2be83d302ae)) (q (w 0x14187829f032a 0x5c00887d30a5a 0xedc42a417f803a 0x22f4466829f0212) (w 0x14ac5cd895b0316 0x1440f802d0337 0x7400b80110a56 0xbac3ed419d82fe)))))))) (q (q (q (q (q (q (q (w 0x233440e85c30212 0x62c2be851b117a 0x1494002895b02ae 0x7400b80110a5a) (w 0x6742c185fb02fe 0x14b46af85188213 0x138c139418b802e 0x15f42c381570516)) (q (w 0xbd410082da83cb 0x79440e8bc70cfa 0x117c2f9845b0652 0x17ec084818b0fa2) (w 0x743e9817f033a 0x5c008852d000a 0x14ac180880e803b 0x740088043002e))) (q (q (w 0x6141f288f48213 0x14b429281090b06 0x44021867b002e 0x1aec3a34109803a) (w 0x44c18a81b282ff 0x14ac00287a31996 0x4402180170cf6 0x89c41b4005803a)) (q (w 0x9a400281fb030b 0x7400080430212 0x5c00885250a5a 0x59c16e8d30800b) (w 0x33f2008c2a90432 0xd1a00ecb1f0dce 0x443e94043800e 0x46108820d09b2)))) (q (q (q (w 0x44021c3010085 0x4600b80050f96 0xc043e5410987fe 0xc343ca41098212) (w 0x1a743b1878d0562 0x59e22d8b310e1a 0x4240b385e11015 0x85c10682110022)) (q (w 0x4626c8005002e 0x1f5c47980510331 0xac4056825107be 0x1a74588878d0282) (w 0x1459783f30e12 0x14622d801703de 0x116c31e8e8f0fad 0x94401a81988213))) (q (q (w 0x16dc6c38dc30816 0xfcc2878e8f0a26 0x1f5c0f581e708b6 0x1440f381eb0212) (w 0x13da01ac017000a 0x136401a85fd04ce 0x193c10d801100da 0x1392008c7d30022)) (q (w 0x1ea42dc82330656 0x1f2a028c1331cca 0x14c1e640438086 0x120c60e8ba30ec6) (w 0x85c22d81671662 0x962029c211041a 0x4cc27d81098812 0x198c42082a903ae))))) (q (q (q (q (w 0x5c02180531016 0x16f2008c011000a 0x9343eb84d1080a 0x2aec222869b0c66) (w 0x116c00b80350266 0x116c3278530806b 0x1b43e9803509ee 0x65400387d10022)) (q (w 0xc2c00e87da8023 0x5c0028e1d0592 0x162c2f7401d8fae 0xd62fe83d303fa) (w 0x2c200ec01d0fb6 0x1b546cc4043895e 0x1c021884b022e 0x36944274043802e))) (q (q (w 0x10c339805390aa 0x7421f8043802e 0x7600887d30a86 0x440098da5022d) (w 0xb241ff82c9002e 0x743e88011025a 0x101c57e4013800e 0x3d1c10c81d103d2)) (q (w 0x1f5a00ec45b165e 0x8340b38c1d074a 0x1422d8b2f042e 0x522036c64f002e) (w 0x45e2da85bb046e 0x9cc57e8aff0409 0x2cbc0b087a7022e 0x30741d2411788b6)))) (q (q (q (w 0x1b40e987a7022e 0x5c002864f003a 0x4e00880130fa6 0x20e41e985dd0069) (w 0x59a00ec45f10aa 0x116c5978217041a 0x1294549819a806b 0xdf431485fd03a6)) (q (w 0x207c33e8ce70a66 0x64c5cd801d006a 0x14105852b0a5a 0x3da2036c0170a4a) (w 0x17cc00a801b03ee 0x1b400ac7d10efa 0x7422d8b2f006a 0x63c0c98b9b0fa6))) (q (q (w 0x44009852b0a5a 0x782008c005002e 0xafc3ed40138bce 0x15ac186832e80db) (w 0xb2423f837d1d46 0x327c0fe86f903b2 0x17ec10586730956 0x164c3e841178b06)) (q (w 0x1ea2096c0070022 0xaa409984fb0212 0x14f41f3867e8213 0x13fc0b4840e8283) (w 0x20da0a4c0170a5a 0x52440487db0026 0x4e00b852d0a4a 0x45e6af8117109d)))))) (q (q (q (q (q (w 0x52627f818505f1 0x45c164895b0315 0x4c13481490202 0x63c296801108be) (w 0x40600b8005025a 0x14096852d0069 0x4b403f8101002e 0x256c0f48afe80ff)) (q (w 0x45c0c58014822f 0x1fc5978035025e 0x44327810108b6 0x14096818f0a5a) (w 0x5fc008c7d3002e 0x540d8884e802b 0x56008849b0cf6 0x1f4203fc63b0fb5))) (q (q (w 0x560088001002a 0x14414f829b0fb5 0x5c3e5807f041a 0x4424d8015000a) (w 0x541f18372802b 0x1743e840158022 0x33f2028c0110002 0x21543d1884b082a)) (q (w 0x54295852d0026 0x44000801700a2 0x33f4021857e8027 0x4c0088415040e) (w 0x1b5c3e140158fb6 0x85c00a858304fa 0x560088005002e 0x64c0fd801d1095)))) (q (q (q (w 0x54292852b0a5a 0x1400b80130022 0x5600880010fa2 0xb2415e88870645) (w 0x1410585af0162 0x208c2c4867b0966 0x543e8849b02e2 0x5c00880130002)) (q (w 0x160c1368046803b 0x72021c1b90cf6 0x162402188550a56 0x1f4424d81711046) (w 0x5c0098269002a 0x4400080050416 0x562b4879c8027 0x82c3e584410faa))) (q (q (w 0x76008867b000a 0x42414a86d70f6d 0x1400b82170026 0x1102009c01d0022) (w 0x7ec407884b002a 0x4c292852b0a5a 0x19ec002820b002e 0x4dc3df40138022)) (q (w 0x126c00b867b0dae 0x440098005042e 0x18842644015802e 0xdf41f085ab0736) (w 0x260c0ff852306b2 0x296c021866b0ba2 0x82c00a858304da 0x1400b82170cf6))))) (q (q (q (q (w 0x9a4008849b0bfa 0x22c54d40138026 0x49c4658c7100d2 0x10d41f4867b0416) (w 0x1400b82170c0e 0xcc002c0110026 0x48c40f40138022 0x19ec009810f1996)) (q (w 0x400287d1002e 0x4f43e840058022 0x1f3c00280110002 0x4609982c0800b) (w 0x15143a884850ee1 0xb3c0c8870905a6 0x72465383c90546 0x4e08a82fb042e))) (q (q (w 0x562a083fb0775 0x329200bcc810009 0x762c283f7017a 0xce29d806b126d) (w 0x10e34c808f0d61 0x1b2c20986d90d29 0x8c401b8dd30702 0x50c0d7404787e6)) (q (w 0x196444f866080a3 0x1fe08f831280bb 0xddc6cd408b86ea 0x95a047c489096a) (w 0x32aa058c255038e 0x12bc0e641018456 0x40608087d88213 0x134a087c0fd1331)))) (q (q (q (w 0x4043ec85f70852 0x45629483188203 0x1f5408bc4ad067d 0x15d419487d70cea) (w 0x1f643e78067072e 0x48e080845108b6 0x19c091860d10a9 0x1de42ba41278fb2)) (q (w 0x45c2ba412d9062 0x45e418884f072e 0x151c518874510a1 0x4243408cab11b6) (w 0x4b208bc1170bbe 0x40422881170c1a 0x45e09387d90246 0x1cd2091c74510b9))) (q (q (w 0x42434087dd11b6 0x45c20184d30bbe 0x114408087d9024e 0x42634482888203) (w 0x4241be83e10999 0x1f4c22884570d12 0x208a080c7d90202 0x205c084c81b08b6)) (q (w 0x11f408087cc822f 0x11f43e641018fb2 0xa941568708824f 0x4be4c2837c825b) (w 0x16a2028c54b00a1 0x43c2c8856f044a 0x14ec035863102de 0x4de302820f01ae))))))) (q (q (q (q (q (q (w 0xcd426780650405 0xd3c338413d8a92 0x11b41be414387a2 0x59e1c188548293) (w 0x1f720b4c9331025 0x18343e787db131a 0x5c609385f70852 0xdf409e8da51039)) (q (w 0x207c0b8820f087a 0xa020c2c47d00ce 0x23ac2e389d900ae 0x17dc03380dd11a2) (w 0x61440240578aa6 0x6160b8805708fa 0x2142091c12310a9 0x10f41be813d09f6))) (q (q (w 0x48c1548383041e 0x5c40c2860d00ce 0x48c0b488148247 0x18340b88057030a) (w 0x5a645684968247 0x5c623e85f71036 0x5c4154822f0269 0x4d630681230fb6)) (q (w 0x17dc1c181691091 0x48c0b8860d0fb6 0x5a44054171826a 0x48c09a805702e2) (w 0x4043ec83ab0bee 0x40634683d480af 0x94a040c11f0101 0x8c406280fb0b3e)))) (q (q (q (w 0x26dc241842e818b 0x116c2b080ad0552 0x2a8a09ac2310247 0x46a0b4c0f30e4a) (w 0xcec03084790cee 0x1dca030c3e71c26 0x2160908883010a 0x3aa067c0cf0941)) (q (w 0x1ac71c40eb8d1a 0x34e448782148237 0x5c606a82ed01e2 0x213a0c2c3a10f9d) (w 0x3434428418b80e2 0x64e038884a831f 0x1a4a052c0a50979 0x28d41be41958d02))) (q (q (w 0x66e085846b0872 0x1f320cec07110a1 0x1f6430887d90d16 0x15c0d287d08363) (w 0x1f6c38287d8834b 0x6c45cb87dc8367 0x1f2a0d2c1a50366 0x1f6411581a51a16)) (q (w 0x6963ec86fb0f9e 0x1b342e48a2f0ee9 0x13e40d8c5530c12 0x11f432d81950a06) (w 0x19c3eb41958fb2 0x25240ce41b38fb2 0x6c40d280570fa2 0x178c0ca81b30d02))))) (q (q (q (q (w 0x6563ed81a50fb2 0x65434081850f95 0x154c68541858fb2 0x6540c288130363) (w 0x369427c41858fb2 0x6563ec847d0cb6 0x1f64033816710ad 0x1d143ba819c82cf)) (q (w 0x18bc0ca82a902ce 0x11f40d8880482cf 0x19c0d8880e832b 0x4540d8826080cf) (w 0x59c0ca82a900ce 0x32840d287d9030a 0x19e3e787d90bc6 0x1f6434481210335))) (q (q (w 0x1f4c05a80670fa6 0x195c25c406780ce 0x120c22f40b5897a 0x49e09387d8822b) (w 0x1f64497818f1029 0x1f4422f845b0552 0x117c09a806700ae 0xed403380570fa2)) (q (w 0x4d63e987d9024e 0x4d43e98115024d 0x27c402b87d100ce 0xdc14740578fb2) (w 0x36606c885480cf 0x4563ed801f0fa1 0x2172093c601088d 0x4d621186b9003e)))) (q (q (q (w 0x59e1be83c10cc9 0x61642b80171071 0x65640480171029 0x66e156855f1cc1) (w 0x67641280171031 0x69641a80171091 0x326a0d8c4711025 0x9d20d9c2a70382)) (q (w 0x8c416a875f06f6 0xdc21b80768373 0xb442ce8541117a 0x15dc50541c18552) (w 0xb44033896c838f 0x214400b883680cf 0x7464728284839b 0x14320e9c00509c1))) (q (q (w 0x3c3c20f86610b62 0x3a3c32c41d785a2 0x1f420aec57b02ba 0x20ca0ecc7dd002e) (w 0x117419341e1800a 0x79e2268d3a83cb 0x128c1be84670e35 0x14ec03887dd1812)) (q (w 0x119c0a441e98f26 0x14ec038871b1812 0x13ec1c680108293 0xaa402b852d0642) (w 0x7ae0d981d68023 0x12845108a8f0665 0x47c08041ed8a76 0x7be1f6843a8203)))))) (q (q (q (q (q (w 0x7ee22f81f3800e 0x1ac389862b1249 0x20f20fec1770c06 0xdaa0ffc7d30eb6) (w 0xdf2100c351079e 0x20fc002826d0066 0x206408d88090932 0x15c03580eb0402)) (q (w 0x78a100c8390a7e 0x8040ff420381aa 0x1f4c3eb879f0fa6 0xb240bb8d3683ff) (w 0x20e424c817b1012 0xd44110837c82f7 0x1ac1f28a7f0066 0x80c28f42018fa6))) (q (q (w 0x15c0ff84230402 0x48471781ec8407 0x126427587da83db 0x3aac0d3420583fe) (w 0xdd434683b11ada 0x80429f820505ca 0x1f4c21186070406 0x1f72101c05703fe)) (q (w 0x44c18d41898312 0xdf41f0810b09da 0x19ec2fd85831812 0x14fc0c4881504da) (w 0x7b2085c05703c2 0x1f409a85410152 0x80c0f0801f0216 0x15c0ff87d30002)))) (q (q (q (w 0x2be05480ae8217 0x78403e81011049 0x80c08580570002 0x249203ec1ff0fa6) (w 0x15c28f81e312be 0x21f46c885408217 0xc7c34187db026b 0x14e4035895f14fe)) (q (w 0x108c03e810b0242 0x1f60ff87d30402 0x80403e80eb05c9 0x7fc3e984230c0e) (w 0x2a6c0a4407d80ae 0x2143d1410b8066 0x7fc211807d0fa6 0x48409a414980ae))) (q (q (w 0x203c211805701b2 0x1f43d1853b0896 0x7fc3e9842300ae 0x55209ac14900d6) (w 0x207c094868510fa 0x1f4c03e87a3026a 0x1f602b81ff0846 0x4d629f81fd1011)) (q (w 0xc741b4833b056d 0x4d609a853f06a6 0x44c10587ad062d 0x1f2c0bb8773035a) (w 0x1ac02b8135003e 0xec03e41358a7e 0x94c03b82548077 0x62608a80568293))))) (q (q (q (q (w 0x11fc0c483f70e15 0xa8403381f10cc2 0x6cc49880370292 0x100c27f84210186) (w 0x126409a82d10462 0x1a8a0c4c13509fe 0x76402b41e38a7e 0x7c01d87da83db)) (q (w 0x15c20184ff03da 0x21a09ac189026a 0x8c412a82530032 0x121c430808b0033) (w 0x22e08f81dc810f 0x202209ac1350f9a 0x5ec40c418982c6 0x20cc091882482f7))) (q (q (w 0x48e02b8231000a 0xfb400785570319 0x185c24c88171032 0x18d20c6c0570246) (w 0x6a4033820b03e2 0xe04023812b07f2 0x1a8c0ab882707b2 0x138416881b31262)) (q (w 0x14fc0c687db0412 0x1427f807d00d6 0x19e02b8231026a 0x2fdc5e683fd1af9) (w 0xd4c0bc806b0722 0x19e09a80670a7e 0x21c07d804d1121 0x46403e84871ae6)))) (q (q (q (w 0x1f6a026c61703ea 0x1fc4ad41798572 0x6b40958157117a 0x1ac29f8375035e) (w 0x2634403406780ce 0x4d40338501100a 0x1fe27f807d090e 0x5dc30180d50e25)) (q (w 0x19c0028815031b 0x14fc0358057026a 0x6a403f87da8353 0x6a427f87db02f6) (w 0x1fc0c6834080ff 0x4d4033806b0a7e 0x149403584f280ff 0x20fc40a800702ee))) (q (q (w 0x15c09a80051066 0x218a0bdc07f00ce 0x2564243877d0d0e 0x58c0d4c807031b) (w 0x19c09a84ff00fa 0x1fc0c4817b00fe 0x83c097407f80ce 0x4d61c8812f81ae)) (q (w 0x1ac29f816386a6 0x13fc033807f024e 0x1d440f2832c80cf 0x64424284810e1e) (w 0xaa400a80190596 0x8c460f81c50526 0x215401d881e802b 0x543e6403b80ce))))))))) (q (q (q (q (q (q (q (q (w 0x100c02b801f0076 0x1fe3688824802b 0x7c03f80af03d1 0x1f6c00a87d300ae) (w 0x1f4a00ac057003e 0x20400a407f81d6 0x55200ac7d100d6 0x1f4a067c773019e)) (q (w 0x6dc23d4085810a 0x201406a8e45114a 0x1f2a075c015104a 0x2a40634127802a) (w 0x114422e8e1305ee 0x252063c2a90532 0x31c24284bf078e 0x33c089806b18da))) (q (q (w 0x7c08587dc818f 0x15c07580c70fa6 0x24940b440eb824e 0x17fc29d806b0896) (w 0x19c07581b110ba 0x22c02b801f002a 0x118200ac05703b2 0x21841c6848d0916)) (q (w 0xb441548e61125e 0xb6436e80f88117 0x3ec16b8e6f03f2 0xec08c871f0032) (w 0x121c30b865d1ae6 0x66c0fc892e8077 0x201413082a916be 0x35cc3aa803b101e)))) (q (q (q (w 0x7c2018067090e 0x1f32075c0570c2e 0x5407584030116 0x484110821e81f3) (w 0x24bc01983e508a2 0x1f4c07c88050552 0x1ac040801501d6 0x15c00f87da8103)) (q (w 0x31c3e640818102 0x1c0a063c081010a 0x14ec321844b124a 0x19c06380eb80d6) (w 0x118c4c040c78102 0xf1429d80330ce2 0x12cc24384bf0d1e 0x36400a864f0c0e))) (q (q (w 0x62c038806708ea 0x7c06380cf0226 0x204042808100ae 0x1f44033808101d6) (w 0xa7c0288cbc802b 0x137c091878506ea 0x2054003845f0fa6 0x5406688330d72)) (q (w 0x146035805700ce 0x2064078499103d 0x2040fd803b100d 0x5403384870eaa) (w 0x14430b862f00ae 0x404582e48077 0x181c01d87d30a3e 0xee02b8051002a))))) (q (q (q (q (w 0x1b2040c2f31c6d 0x203a01dc0150076 0xec0288067009a 0x15c0f98086809b) (w 0x7bc1b94085890e 0x121c0268085100e 0x14401d801500ae 0xec0bc803b00fe)) (q (w 0x5406687dc8077 0x20b2026c05700ce 0x7bc1614051831a 0x262c2438057102e) (w 0x9a400a806700a2 0x1fe02686170076 0xec03f811b0fa5 0x21622f87ce80ff))) (q (q (w 0x1f203fc01500fe 0x9a400a806700a2 0x1f3a028c04d0076 0x15c24381f3002a) (w 0x35b200ac051009a 0xec346837505da 0x5600a87d300fe 0x1fc00a8f590fb5)) (q (w 0x76200ac7d10076 0x15c00a803b8846 0x1f340e087ca809b 0x14600a8423009a) (w 0x2940068009012d 0x15e432880bb0a76 0x136426885bd03d6 0xc04c84a10086)))) (q (q (q (w 0x1a843788dd3011a 0x1f5c0b2838f0e12 0x52415087db0bd2 0x6cc2ce80371216) (w 0xfdc201823105a2 0x108c02680670f9a 0xe3e58051002a 0xc00a80410fa5)) (q (w 0x11c72489288007 0x7ac2bc87cf0702 0xb44211823102ca 0x19c00187d7002a) (w 0x5421181d90f96 0x1b12004c7cd00ae 0x23541958411071a 0x1a7c1f8816d0c3a))) (q (q (w 0xfe409d838f1c7a 0x15e428387cf1252 0xc07881d70152 0x8c43bf896d0366) (w 0x30c168803703fe 0x15c00480910b3a 0x742001c0150846 0x204c00a880b0242)) (q (w 0xcda001c0090006 0x208c23781210112 0x5400480031036 0x54211805703b2) (w 0x114404883368007 0x704154880b125e 0x243e680150846 0x5421181d90006)))))) (q (q (q (q (q (w 0x1c43ea400380ae 0x1f3c0b2813a8013 0x8c402b85270012 0x1f5c00a842305a2) (w 0x1f343e5800300ce 0x15c00a842303b2 0xc37f80148007 0x4bc1ee81368007)) (q (w 0x181402b801700ce 0x1f5a001c0150006 0xc3e587cd0e8a 0x201c0508816802b) (w 0x108c00a81d8806f 0x363c1b2404180ae 0x44c07980c11a12 0xd4c6728b7f01ea))) (q (q (w 0x35c0208bef08fe 0x3467280148083 0x10e020806500b6 0x6540ce87410f89) (w 0x34672804310ae 0x13c034806500b6 0xc00b84230082 0xf7c6cc404180ae)) (q (w 0xa8442088290e12 0x210c7518a6116fe 0xb4406b815702be 0x6cc4b687210e8a) (w 0x10440581a51036 0x10602b80030846 0x7243de839d0f85 0x2a8c0cf86e30f5a)))) (q (q (q (w 0x15c0018071176e 0x10e3e6804107ee 0x12fc3a883c70f65 0x92c5eb87cf15a2) (w 0xc06e892b012e 0x11e302812f06fe 0x1e5c09e8563075d 0x26343eb815d0e1e)) (q (w 0x5c359847f0f9e 0xc78c83f906fe 0x17459f404d80ae 0x1d9c50e88d50b62) (w 0x1f5c047845302ba 0x1341f587cf081a 0x11c05483f91e32 0x104302812f06fe))) (q (q (w 0x363a026c0430006 0xac5fe8365012e 0x11fc09780470182 0x33941a98bef0de6) (w 0x10406e8605009a 0x1063e987cd0086 0xee020803b00ad 0x11bc4fe8cb50989)) (q (w 0x1e7c00a4041893a 0x24bc3ed40158076 0x18142c6804108a2 0x48406b87ad002a) (w 0x1bcc07740418076 0x127406b8dfd0242 0x2d541de866c8087 0x37f403c81030222))))) (q (q (q (q (w 0x9c03a8558808f 0x84023828d07ae 0x176c021800b0182 0x393c6fe86b30b1a) (w 0x11bc02080150c0a 0xec24e812101ae 0x1f3402b842303b2 0xfdc3808192802b)) (q (w 0xc02b852b0a5a 0x16c079800b01b6 0x19415b400b81b6 0x18040b140218fae) (w 0x15c29585250fae 0x15c29580210006 0x2e00a800b0006 0x4bc45585c50839))) (q (q (w 0x5626a860101ae 0x22ac23f85d71871 0x10840ab80c317de 0x861a9860112b6) (w 0x1f52013c0530005 0xc03887d71b4a 0x43407f800c8077 0x172c253802915ee)) (q (w 0xb24097837d0b7e 0x9c70e813d0a92 0x15c00b800310aa 0x83c005811f01ae) (w 0x10615c800a804f 0x10c40ef835f05e1 0x16fc2e584a70052 0x4f42a4812f06fa)))) (q (q (q (w 0x35c02b80170006 0xa6107800b023e 0xc1ed8e011055 0x109400540438462) (w 0x9c08c80430152 0x1f2c014803b0082 0x210c6d28840804f 0xc01480271016)) (q (w 0x369401481cc804f 0x108c0138857032a 0x5e02b80170006 0x1c840108d870161) (w 0x366442081cd1056 0xc1421180030462 0x2a402b83eb16fe 0x14dc005811f01de))) (q (q (w 0x35c45586f30722 0x1804097835319ca 0x2c16280170f96 0x5c0928170802f) (w 0x2c06b811f041e 0x45200bc7d10017 0x1f4a010c0570016 0x70440c40278202)) (q (w 0x32dc3e640298016 0xa601080290077 0x24c0c38eaf0855 0x1d34242889913a6) (w 0x64400c80770262 0x27c154854119c6 0xc118875702b2 0x100c01481ed0f9a))))))) (q (q (q (q (q (q (w 0x4413040198042 0x2c40484030006 0x660108019100a 0x3401287a50fa9) (w 0x2340488c4901ee 0xb2c45e812b0b3e 0xaa4057839d059e 0x18bc02b8003013e)) (q (w 0x6401080170f9a 0x6e427740198f96 0x10b424a86ea804b 0x1a645bd82710a8a) (w 0x9438f87090e22 0x5643908e17090e 0x9600182310eae 0x315c1058af30fb9))) (q (q (w 0xa7c09685350192 0x4cc3ba8d9906c6 0x564118811f0012 0xc1400b80250006) (w 0x8400c80270806 0x2c03640198f96 0x9441ed40278032 0x9944e980310ec2)) (q (w 0x1c8449783f30426 0x20fc22d82191e8e 0x9c0ac8005104e 0x2c00c83730fa6) (w 0x20ca014c0570006 0x9c0148007004a 0x641b980050fa6 0x300a012c0570016)))) (q (q (q (w 0x152423f837d038e 0x1ae41b885711852 0x1a340058057000a 0x642658024804f) (w 0xa00cc0570016 0x15c00b80070022 0x32004c0210012 0x1a5c3b98cf700ca)) (q (w 0x243e68019023e 0x15c00b80070f9e 0x4626580568013 0xc02b80711111) (w 0x6fc57040198012 0xb4419e8151018a 0x14541df80fb0146 0x1c8400b84870d46))) (q (q (w 0x2429580d90a4a 0x643ed81d30006 0x1bda010c0570016 0x1f4c4af83bf0156) (w 0x1f6c06c81b10042 0x15c004852b0016 0xf7c3e740218006 0x1c7c07d87110e12)) (q (w 0x1c8424382310eae 0x6400181a90232 0x143ee8021002e 0x9a012c0570032) (w 0x1ae41c182e50252 0x8401287d30a3e 0x14001800b0c0e 0x992010c0570032))))) (q (q (q (q (w 0x1cc3e9838508b6 0x47a387db0232 0x20dc428880d07da 0x14b4010882b0376) (w 0x6400280030012 0x192a010c00b00ae 0x76c12386250802 0xcf40a88b7706fa)) (q (w 0x221428a83bf0e56 0xa442f3852d08be 0xd5c30180190fb6 0x2c06c802109aa) (w 0x149402b80030a56 0x1f3a012c0170012 0x26243ee40278032 0x17cc0f380ad03ee))) (q (q (w 0x5c013845b0efa 0x1400180090a5a 0x5e01280570032 0x5c3e980190021) (w 0x6343e940118016 0x20ac41b88510002 0x1401082690022 0x2c004852d0032)) (q (w 0x18fa001c0570006 0x112004c2d102c2 0xc30280bd01ba 0x6ac0ea803c8017) (w 0x462a58175034e 0xd7400bc0e91311 0xfc059800c8033 0x17bc15d802b043a)))) (q (q (q (w 0x1c5c348860f0c6e 0xc2a581470aca 0x133c0b381ae8043 0x152c0a3814300d6) (w 0x18c0c040258006 0xde40124027801a 0x84259802580e2 0xc00c40218fa2)) (q (w 0x2fe200cc54903b2 0x2441640298a56 0x172c097402b9066 0x1d3a018c29d099e) (w 0x2cd41a580cb0da6 0x9e42bc85050472 0x5843b68e4d1262 0xa43eb403d85a2))) (q (q (w 0x116c01a80190256 0x5401584d90fb6 0xdaa00cc071000a 0x3cc1f380b311c2) (w 0x38c10b804f0f8a 0x58400480290332 0x211a014c0030a56 0xa40c2871d10fa)) (q (w 0x64018812b029e 0x1c400280150a92 0x843ec87cb0006 0x116c3b58a8c8033) (w 0xa625987db0d1e 0xb442a483e7057e 0x20fc404871d0f76 0x209c1828021000a)))))) (q (q (q (q (q (w 0x6600c883b00e2 0x94001826f0e4d 0x5c4f740218966 0x12cc0388817022e) (w 0x67200bc0030c2e 0x1f42012c003005a 0x1e9c35a40218042 0x73c09581971b5e)) (q (w 0x14ac0b08989002e 0x205c40f811713de 0x1524259802d002a 0x1f6c001861700e2) (w 0x3fc0534025804a 0xdf45ef8af7001a 0x53c0cc804f066a 0x58410780310256))) (q (q (w 0xb400a881f0a56 0x8427b80250006 0xb440c40158006 0x5600c80150006) (w 0x54010c02d1041 0x17ba00ac0030032 0x9c30780590aba 0x15342a583bf0e2e)) (q (w 0x6600181470b0e 0x1f74012ccb70f95 0x1c400280190fb6 0x1a8c1cf4019802a) (w 0xc61688e3f0057 0x1524018852b0055 0xae65b87db05a2 0xfb430b800f0091)))) (q (q (q (w 0x201c0d884710962 0x108c03884d90056 0xe9c1a48190801f 0x13a41558d4b10de) (w 0x18e432089af1922 0xa2c3be855b0036 0x102c295832910ae 0x14243ed83ed000e)) (q (w 0x3c0e98833102a 0x1421185870032 0x1f64001801500e2 0x8240a38016801f) (w 0x209421182c30a4a 0xb440b845f000a 0x207a00bc00300e2 0x14ac205898908aa))) (q (q (w 0x20941618587002e 0x42422f83ed000a 0xb410484b3102e 0x5400180710846) (w 0xc0078021001e 0x5603887ce801f 0x121c04181130aa9 0x1f443ee80178006)) (q (w 0x3c00a83ad076a 0xc131400f8006 0x6e001825c8033 0x2e2010c003016d) (w 0xc05f402b8006 0xd600182428063 0x15fa01fc0030a15 0xc2c240418006))))) (q (q (q (q (w 0x11600185868087 0x902023c003047d 0xc0a640498006 0x13e0018596809b) (w 0x1782028c0030b49 0xc2f240538006 0x16e00185ea80af 0x18da02ec0030bdd)) (q (w 0xc16340638006 0x19e001864680cb 0x1952034c00315c5 0xc1b340738006) (w 0x1de00186c280eb 0x1b3a03cc0030d49 0xc372407d8006 0x21e001871480ff))) (q (q (w 0x5aa044c00302b5 0xc370408b8006 0x20e0018082811b 0x1662047c00309e1) (w 0xc1e140918006 0x25e001809c8127 0x15204cc0030d5d 0xc3ac40558006)) (q (w 0x27e0018678813b 0x2f2050c0030369 0xc06f40a38006 0x29e0018146814b) (w 0x11ca016c0030059 0xc0a240ab8006 0x17e001805e815b 0x4fa057c0030479)))) (q (q (q (w 0xc2a840b18006 0x2de001854c8167 0x17d204dc0030135 0xc38340b98006) (w 0x2f600184c68177 0xe2a05fc00302f9 0xc07340c18006 0x31600181068187)) (q (w 0xa0a00ec0030039 0xf941b540038006 0x9c02c804b0fa6 0x13fc0078045016e) (w 0x1f4a025c54b014e 0x243ee400f801e 0x5fc3ec802d0f9a 0x160420c4009814a))) (q (q (w 0x12c007800900e2 0x3c0e587d68013 0x5400087d10012 0x72c429404b801e) (w 0x1c420c40598732 0x3c2c0800900b2 0x20ba004c7cb0096 0x1441f400f83c2)) (q (w 0x2dc006404b9076 0x240538045010e 0x2404d80a70022 0x13c026810e8023) (w 0x21c49280b300ba 0x1f6c0048605008a 0x21c3558d40809b 0x2e1c0048605008e)))))))) (q (q (q (q (q (q (w 0x11400180bd0592 0x108c0ec80090c0a 0x2451f87d9009a 0x215c0a5885a808b) (w 0x3c0088009012e 0x1143e8404d80e2 0x1f4c00087d8808b 0x6004805f00f6)) (q (w 0x5400080530099 0x1f4a000c0450012 0x17c504868900f6 0x5400480010bf2) (w 0x13640c74015808a 0x54000800918be 0x208429582c28003 0x1c4211802d103e))) (q (q (w 0x40088009012e 0x1f4405087cc8023 0x343400080090022 0x173c03b40018012) (w 0x28c00e80d7025e 0xda004c0010086 0x14b401e882d0282 0x4600088071056)) (q (w 0x3cc56c8355013d 0x56000806b0a76 0x4600480d70022 0x460088009105d) (w 0x1bc056833b005d 0x3cc060811d10fa 0x1ac29d80330106 0x443e8401d8146)))) (q (q (q (w 0x205c00488188023 0x2441a40118022 0x32004c0111052 0x46021809300ea) (w 0x329c3dc811d0105 0x181400182c9002a 0x62001c00b01ca 0x660218031015a)) (q (w 0x1eea001c0030011 0x8c10b80d51a9e 0xa7c00e8153062e 0x28c04e80b900ae) (w 0x4021805f008e 0x5d402e80108047 0x2fc07e827b02de 0x8c4134011808e))) (q (q (w 0x142001c0090006 0x64006802101c2 0x181402180470186 0x20a400588348043) (w 0x2062001c0090006 0x2400188170016 0x2ac4708bf08007 0x14ec000806b0176)) (q (w 0x2e00087d48013 0x10404180390011 0x8e16884030fb6 0x2c40d081a31321) (w 0x2a404a801b01da 0xfbc14f857704b6 0x24bc546868f171e 0x185c22d8dd10c72))))) (q (q (q (q (w 0xb4432780230c5e 0x1f2c000800301ae 0x1ecc0a087d68047 0x1f2c011803d0e3a) (w 0x1f5c0b9805c8047 0x2c293806b0012 0x68407640098082 0x2a400d85a70226)) (q (w 0xfbc14f85770982 0x2a341e28b8f0ab6 0x116c6e88639125e 0x1f6c34780290c2e) (w 0x2416880030c9e 0x100c01180d70a4a 0x5043de40098006 0x242968b9b0e3a))) (q (q (w 0x4d2004c0010046 0x14b4300835300d6 0x1494004880d1bce 0x263e980010046) (w 0x6bc031859b1795 0x38c01580ad004e 0x5429d80db01a2 0x27b43e0401580d6)) (q (w 0x211406b88110e3a 0x1a200dc403002a 0x6c00140238386 0x44c04140038012) (w 0xe00187cc8013 0x2d7c4308b0b0045 0x9fc16483150622 0x17c302804701ca)))) (q (q (q (w 0x1ac04f80f28037 0x262011c0c301ba 0x18140598bef0dda 0x8c072801b08fe) (w 0xb43e887cd0006 0x17dc01f8a068007 0x2072001c7d10006 0x6e000884d0d7a)) (q (w 0x108c10482d10101 0x1f6c00e8003090e 0xa665b8002804f 0xb5437e81f900a9) (w 0x4e44308c030446 0x13fc00184871042 0x9c014800109a2 0x23a00dc0030036))) (q (q (w 0x30402e81bd0092 0x214c035853f02e6 0x9e001801b003e 0x82441682d103c5) (w 0x6c01380030846 0x6e001845f0fb6 0x6e00d803b0005 0x1f6c211801f057d)) (q (w 0x3144928010804f 0x117c013882f1022 0x4600d80030fb6 0x39fc0fc87630169) (w 0xb342bc86fd0eaa 0x149c26888611806 0x43ea8617090e 0x5dc02d8d1e804f)))))) (q (q (q (w 0x28c3e587d7008e 0x20b2014c62f0086 0x17c28084870aaa 0x9c0148025090e) (w 0x31449280ae804b 0x108c29382c30086 0x207a013c001103a 0x9440280270a02)) (q (w 0x28e413d4025890e 0x168a013c48702de 0x22c14b827b00f2 0x15c4928027037a) (w 0x10c05180c50172 0x1ec4174027808e 0x2084408805f004e 0x6c0018011004a))) (w 0x4438287da8023 0x24400489d68037 0xc11589e70b9a 0x98022)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,15033426006),(2,17114497145),(3,66527433515093),(4,8265100717304148926504),(5,100),(7,136353669955668),(8,9150593972438108479528),(9,309516445471715248288376889361),(10,118211728556072),(11,69825498636373),(12,117109934825512),(13,8265006105977644916776),(14,1744936),(15,139102516093015),(16,118211795673128),(17,14429904936),(22,193),(26,1466515),(31,2040053),(33,2007253),(35,1499315),(37,1117010369560166486),(40,1108019661033881748),(41,2089143),(43,134152365383828),(47,12281454625),(48,76170591740954087863140485),(50,140204578439316),(51,17114833069),(53,1122344),(54,14363033724),(57,14295908485),(62,14430150789),(63,136904768659620),(65,160),(66,14228095063),(68,140204712902876),(70,16577429652),(81,1745045),(113,14429642884),(130,1148555359436415127),(169,1026915284114505769),(193,1148518521837371432),(236,8456708182),(277,16712015912),(285,139103053717710),(381,562985690569449504),(450,572025878663061551),(473,21104030036372685446239567487525290016),(474,2089209),(512,74357940935342691024519315),(623,9371981942711529709673),(713,17114652887),(720,16577388670),(806,140202162692231),(872,2089185),(916,140754602811564),(926,140204712829133),(927,140204444647464),(938,563017030140936269),(1086,1237124),(1128,136905574121655),(1170,12282159236),(1173,10067542161),(1267,136905708339413),(1361,14295408774),(1481,76171329655755785862004884),(1627,4686035998007800373303)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751536 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x32dc00bc017102d 0x9600d80090006 0x121c3e5805f0979 0x2012013c7cf08b6) (w 0x8ac01f802711a2 0x6c01280090006 0x7c3ec40098022 0x108c03687db0006)) (q (w 0xbec1d940118006 0x121c30b8755070a 0x6c02f87ca8037 0x243e68003196e) (w 0x2344f340118022 0x76c03981528037 0x279c03f801b0b9a 0x242a980010146))) (q (q (w 0x32dc01340098022 0x5c0018009010a 0x1f4c01680030012 0xc09080828007) (w 0x2607180f28007 0x2134428801d0009 0x222008c0030002 0x1ca411d837d0952)) (q (w 0x5e39e867300ce 0x2200dc00303b1 0x1ac00a80a300fa 0x1002004c01b1076) (w 0x3420d8b93006a 0x3a006c0431546 0x149c0038015803a 0x1f6400180090022)))) (q (q (q (w 0x20fc49281828013 0x84051801900ae 0x4600180470086 0xc00880230095) (w 0x3542d080508023 0x6600180430146 0x3c00284df000d 0x2427f80110032)) (q (w 0x216a008c0030002 0xc004801100a6 0x4600187dc8013 0x19407b810501e5) (w 0xc143eb80a300d6 0x1f6400880050012 0xfc39f80108013 0xb441240098012))) (q (q (w 0x5200cc0030012 0x143ec40158006 0x6400a8403000b 0xfc39f8824802b) (w 0xb40018009002a 0x4400b87da8013 0xc1da800e802b 0x1f426b800c801f)) (q (w 0x164c1fb85fd0c9a 0x3c317801b1076 0x182006c0010022 0x1ecc495887d01a6) (w 0x28c211862f0026 0x2429687cd0012 0x3c3e9800b0fb2 0x3c00a800d0022))))) (q (w 0xed43e5802d0022 0x1b4400880530022 0x36201800b8022 0x2144296800703b1) (w 0x400580090006 0x12000c00310b6 0x42000c001001a 0x1076a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h64 h76 h78 h79 h92 h100 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1167 85),(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨(R Z377 u136 136),(R Z1391 u92 92),Z2383,(R u120 Z3301 120)⟩,⟨(R u79 Z660 79),(R u79 Z1598 79),Z2600,Z3505⟩,⟨(R Z985 u81 81),(R u37 Z1906 37),(R (R Z2830 u53 53) u56 56),Z3769⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4076,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1218 120),(R Z2169 u108 108),(R Z3129 u53 53)⟩,⟨(R u65 Z441 65),Z1501,(R u79 Z2417 79),Z3326⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1655 u92 92),Z2645,Z3599⟩,⟨Z1027,(R u37 Z1959 37),(R u120 Z2903 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4133,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),(R u37 Z2284 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z510 u78 78),Z1541,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3412⟩,⟨Z921,Z1758,(R u100 Z2681 100),Z3639⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u121 Z2931 121),Z3915⟩⟩,⟨⟨(R u100 Z180 100),(R Z1337 u92 92),(R Z2351 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z554,(R Z1578 u15 15),Z2551,Z3469⟩,⟨Z945,(R u100 Z1851 100),(R (R Z2776 u53 53) u56 56),Z3692⟩,⟨(R u85 Z1110 85),(R u120 Z2051 120),(R u121 Z2974 121),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4055,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),Z2135,(R Z3099 u108 108)⟩,⟨Z404,(R u21 Z1452 21),Z2390,(R u120 Z3307 120)⟩,⟨(R u79 Z771 79),Z1609,Z2610,Z3521⟩,⟨Z992,(R u37 Z1911 37),(R u120 Z2840 120),Z3794⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1224 120),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z459,Z1513,(R u79 Z2424 79),Z3352⟩,⟨(R u76 Z822 76),Z1712,Z2651,Z3604⟩,⟨Z1038,(R u37 Z1970 37),(R u120 Z2908 120),Z3867⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,(R u101 Z2304 101),Z3208⟩,⟨(R (R Z533 u12 12) u15 15),Z1553,Z2485,Z3420⟩,⟨Z925,Z1785,(R u120 (R u100 Z2685 100) 120),Z3645⟩,⟨(R u21 Z1082 21),Z2026,(R u121 Z2935 121),(R (R Z3944 u14 14) u78 78)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1341,Z2358,Z3260⟩,⟨(R u76 Z592 76),Z1583,(R (R Z2562 u58 58) u178 178),Z3473⟩,⟨(R Z957 u17 17),(R (R u100 Z1868 100) u108 108),(R u120 Z2792 120),Z3745⟩,⟨(R u21 Z1131 21),(R u120 Z2057 120),(R u121 Z2978 121),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4062,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1193,(R (R Z2142 u58 58) u170 170),(R (R Z3103 u92 92) u108 108)⟩,⟨(R u1 Z414 1),(R u21 Z1462 21),(R Z2408 u15 15),Z3317⟩,⟨(R u79 Z775 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3545⟩,⟨Z1001,(R u101 Z1932 101),(R Z2858 u117 117),Z3813⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1239 57),(R Z2218 u108 108),Z3166⟩,⟨(R (R Z481 u12 12) u14 14),(R Z1524 u14 14),(R u79 Z2428 79),Z3372⟩,⟨Z897,(R (R Z1735 u33 33) u36 36),(R (R Z2670 u36 36) u56 56),Z3610⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),(R u57 Z2923 57),Z3872⟩⟩,⟨⟨⟨Z147,Z4147,Z147,Z147⟩,Z1305,Z2329,Z3225⟩,⟨(R u76 Z542 76),Z1560,(R u57 Z2490 57),Z3428⟩,⟨(R Z930 u81 81),(R u100 Z1797 100),(R u100 Z2689 100),Z3661⟩,⟨(R u21 Z1086 21),(R u120 (R u100 Z2043 100) 120),(R u121 Z2939 121),(R (R Z3951 u14 14) u78 78)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1358,Z2369,Z3291⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u79 Z1587 79),(R (R Z2567 u58 58) u178 178),Z3491⟩,⟨Z968,(R u37 Z1875 37),Z2796,Z3752⟩,⟨(R u21 Z1142 21),(R u57 Z2074 57),(R u121 Z2982 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1206 u56 56),(R Z2165 u108 108),(R u57 Z3111 57)⟩,⟨(R u1 Z421 1),(R u85 Z1482 85),Z2413,Z3321⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1646,Z2641,Z3557⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2894 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1251 57),Z2222,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z499 76),Z1530,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3382⟩,⟨Z903,(R u100 Z1752 100),Z2677,Z3632⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),(R u57 Z2927 57),Z3907⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4165,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z546 76),(R Z1574 u15 15),Z2541,Z3445⟩,⟨Z941,Z1808,(R u100 Z2693 100),Z3668⟩,⟨(R u85 Z1106 85),(R u120 Z2047 120),(R u121 Z2943 121),(R (R Z3958 u14 14) u78 78)⟩⟩,⟨⟨(R Z349 u69 69),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2379 u78 78),(R u120 Z3295 120)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1592,Z2591,Z3498⟩,⟨Z972,(R u101 Z1891 101),Z2823,Z3756⟩,⟨(R u85 Z1156 85),(R u121 Z2096 121),(R u121 Z3029 121),Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4049,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1168 85),Z2117,(R u121 Z3040 121)⟩,⟨Z401,(R Z1392 u92 92),Z2385,(R u120 Z3304 120)⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1599 79),Z2604,Z3506⟩,⟨(R Z988 u81 81),(R u37 Z1907 37),(R u120 Z2837 120),Z3773⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4077,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1219,Z2170,(R u121 Z3132 121)⟩,⟨(R u65 Z443 65),Z1504,(R u79 Z2418 79),Z3327⟩,⟨(R u79 Z813 79),Z1656,Z2646,Z3601⟩,⟨Z1031,(R u37 Z1960 37),(R u120 Z2905 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3205⟩,⟨Z512,Z1544,(R Z2482 u108 108),Z3415⟩,⟨Z922,(R Z1763 u97 97),Z2682,Z3641⟩,⟨(R u21 Z1078 21),Z2009,(R u121 Z2932 121),Z3916⟩⟩,⟨⟨(R u76 Z181 76),(R Z1338 u92 92),(R Z2353 u14 14),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 Z556 79),(R Z1579 u15 15),Z2553,Z3470⟩,⟨Z946,(R (R u100 Z1865 100) u108 108),(R (R Z2777 u53 53) u56 56),Z3694⟩,⟨(R u85 Z1111 85),Z2052,(R u121 Z2975 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3100 u92 92)⟩,⟨Z405,(R u21 Z1456 21),Z2394,(R u120 Z3308 120)⟩,⟨(R u79 Z772 79),Z1614,Z2613,Z3522⟩,⟨Z993,(R u37 Z1912 37),(R u120 Z2841 120),Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1226 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z469,Z1515,Z2425,Z3353⟩,⟨Z883,Z1729,Z2656,Z3606⟩,⟨(R Z1039 u92 92),(R u37 Z1971 37),(R u120 Z2909 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1293,(R u101 Z2310 101),Z3209⟩,⟨(R (R Z534 u12 12) u15 15),Z1554,(R Z2486 u108 108),Z3424⟩,⟨Z926,(R (R Z1787 u33 33) u36 36),(R u120 Z2686 120),Z3647⟩,⟨(R u21 Z1083 21),(R (R Z2032 u36 36) u56 56),(R u121 Z2936 121),(R (R Z3945 u14 14) u78 78)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1352,Z2361,Z3261⟩,⟨(R u76 Z602 76),Z1584,(R (R Z2563 u58 58) u178 178),Z3475⟩,⟨(R Z959 u17 17),(R (R u100 Z1869 100) u108 108),(R u120 Z2793 120),Z3746⟩,⟨(R u21 Z1133 21),Z2064,(R u121 Z2979 121),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4063,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1194,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3104 u92 92) u108 108)⟩,⟨(R u1 Z415 1),(R Z1470 u157 157),Z2409,Z3318⟩,⟨Z777,(R (R Z1630 u64 64) u160 160),(R (R Z2619 u59 59) u179 179),Z3547⟩,⟨Z1002,(R u101 Z1933 101),(R u120 Z2887 120),Z3814⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4123,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1242 57),(R Z2219 u108 108),Z3167⟩,⟨(R u76 Z488 76),(R Z1525 u14 14),Z2435,Z3375⟩,⟨Z898,(R u100 Z1749 100),(R u120 Z2674 120),Z3611⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u57 Z2924 57),(R (R Z3896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4151,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3226⟩,⟨(R u79 (R u76 Z543 76) 79),Z1562,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3430⟩,⟨(R Z932 u81 81),(R u100 Z1799 100),(R u120 (R u100 Z2690 100) 120),Z3663⟩,⟨(R u85 Z1103 85),(R u100 Z2044 100),(R u121 Z2940 121),(R (R Z3952 u14 14) u78 78)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2372,(R u120 Z3292 120)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1588,Z2588,Z3493⟩,⟨Z969,(R u37 Z1879 37),Z2797,Z3753⟩,⟨(R u21 Z1143 21),(R u57 Z2076 57),(R u121 Z3026 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1213,(R Z2166 u108 108),(R u57 Z3112 57)⟩,⟨(R Z429 u137 137),(R u85 Z1487 85),Z2414,Z3322⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1648,Z2642,Z3560⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1939 101),(R u120 Z2895 120),Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1254 57),Z2276,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z500 76),Z1533,(R (R Z2457 u44 44) u176 176),Z3384⟩,⟨(R Z906 u17 17),(R u100 Z1753 100),(R u120 Z2678 120),Z3633⟩,⟨(R u85 Z1062 85),(R u101 Z1996 101),(R u57 Z2928 57),Z3908⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4166,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1331,Z2341,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z547 76),Z1575,Z2545,Z3446⟩,⟨Z942,Z1811,Z2753,Z3670⟩,⟨(R u85 Z1107 85),(R u100 Z2048 100),(R u121 Z2944 121),(R (R Z3959 u14 14) u78 78)⟩⟩,⟨⟨Z370,(R Z1388 u92 92),(R Z2380 u78 78),(R u120 Z3298 120)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1595 79),Z2592,Z3500⟩,⟨Z980,(R u101 Z1895 101),Z2824,Z3757⟩,⟨(R u85 Z1157 85),(R u121 Z2100 121),(R u121 Z3036 121),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4050,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1169 85),Z2122,(R u121 Z3041 121)⟩,⟨Z402,Z1393,Z2387,(R u120 Z3305 120)⟩,⟨(R u79 Z756 79),Z1606,Z2606,Z3517⟩,⟨Z989,(R u37 Z1908 37),(R u120 Z2838 120),Z3774⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4078,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1221 120),Z2188,(R u121 Z3137 121)⟩,⟨(R u65 Z447 65),Z1507,Z2420,Z3328⟩,⟨(R u76 Z820 76),(R Z1657 u92 92),Z2647,Z3602⟩,⟨(R Z1036 u92 92),(R u37 Z1961 37),(R u120 Z2906 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4138,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1274 121),(R u37 Z2290 37),Z3206⟩,⟨Z528,(R Z1547 u78 78),(R Z2483 u108 108),Z3417⟩,⟨Z923,Z1765,(R u100 Z2683 100),Z3642⟩,⟨(R u21 Z1080 21),Z2011,(R u121 Z2933 121),Z3917⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1339,(R Z2354 u14 14),Z3258⟩,⟨(R u79 Z557 79),Z1580,Z2557,Z3471⟩,⟨Z954,(R (R u100 Z1866 100) u108 108),(R u120 Z2790 120),Z3696⟩,⟨Z1129,(R u120 (R u100 Z2054 100) 120),(R u121 Z2976 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4057,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1187,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3101 u92 92) u108 108)⟩,⟨Z406,(R u21 Z1458 21),Z2399,(R u120 Z3310 120)⟩,⟨(R u79 Z773 79),Z1620,(R (R Z2615 u59 59) u179 179),Z3524⟩,⟨Z995,(R u37 Z1913 37),Z2849,Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1227 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨Z479,Z1518,(R u79 Z2426 79),Z3357⟩,⟨Z894,Z1732,Z2662,Z3608⟩,⟨(R Z1040 u92 92),(R u37 Z1972 37),(R u120 Z2910 120),Z3870⟩⟩,⟨⟨⟨Z139,Z4145,Z139,Z139⟩,Z1294,(R u101 Z2311 101),Z3210⟩,⟨(R u79 (R u76 Z539 76) 79),Z1557,(R Z2487 u108 108),Z3425⟩,⟨Z927,(R (R Z1788 u33 33) u36 36),(R u100 Z2687 100),Z3649⟩,⟨(R u21 Z1084 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2937 121),(R (R Z3946 u14 14) u78 78)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1353,Z2366,Z3262⟩,⟨(R (R u76 Z612 76) u92 92),(R u79 Z1585 79),(R (R Z2565 u58 58) u178 178),Z3488⟩,⟨(R Z962 u17 17),(R (R u100 Z1870 100) u108 108),(R u120 Z2794 120),Z3747⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),(R u121 Z2980 121),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4064,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1196,Z2161,Z3105⟩,⟨(R u1 Z417 1),(R u85 Z1475 85),Z2411,Z3319⟩,⟨Z797,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2630,Z3548⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1934 101),(R u120 Z2889 120),Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4124,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1245 57),(R Z2220 u108 108),Z3168⟩,⟨(R u76 Z489 76),(R Z1526 u14 14),Z2439,Z3376⟩,⟨Z899,(R u100 Z1750 100),Z2675,Z3612⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),(R u57 Z2925 57),Z3901⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4152,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3227⟩,⟨(R u79 (R u76 Z544 76) 79),Z1566,(R u121 Z2516 121),Z3441⟩,⟨(R Z934 u81 81),(R u100 Z1800 100),(R u120 Z2691 120),Z3665⟩,⟨(R u85 Z1104 85),(R u120 Z2045 120),(R u121 Z2941 121),(R (R Z3953 u14 14) u78 78)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2377 u78 78),Z3293⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u79 Z1589 79),Z2589,Z3495⟩,⟨Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2804 u117 117),Z3754⟩,⟨(R u21 Z1144 21),(R u57 Z2080 57),(R u121 Z3027 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1215 120),(R Z2167 u108 108),(R u57 Z3117 57)⟩,⟨(R u65 Z434 65),(R u85 Z1488 85),(R u79 Z2415 79),Z3323⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1653 u92 92),Z2643,Z3561⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1940 101),(R u120 Z2899 120),Z3822⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1256 u17 17),(R u37 Z2278 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z501 76),Z1537,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3385⟩,⟨(R Z908 u17 17),(R u100 Z1754 100),(R u120 (R u100 Z2679 100) 120),Z3635⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1997 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z3910⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4167,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1335 u92 92),Z2343,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z548 76),(R Z1576 u15 15),Z2547,Z3447⟩,⟨Z943,(R Z1817 u97 97),Z2770,Z3689⟩,⟨(R u85 Z1108 85),(R u120 (R u100 Z2049 100) 120),(R u121 Z2945 121),(R (R Z3960 u14 14) u78 78)⟩⟩,⟨⟨(R Z375 u136 136),(R Z1389 u92 92),(R Z2381 u78 78),(R u120 Z3299 120)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1596 79),Z2593,Z3501⟩,⟨Z982,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2827 u53 53) u56 56),Z3765⟩,⟨(R u85 Z1159 85),(R u121 Z2102 121),(R u121 Z3037 121),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4054,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1170 85),Z2126,Z3052⟩,⟨Z403,(R u21 Z1449 21),Z2388,Z3306⟩,⟨(R u79 Z757 79),Z1608,Z2607,Z3519⟩,⟨Z990,(R u37 Z1910 37),(R u120 Z2839 120),Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1223 120),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z455,Z1511,(R u79 Z2421 79),Z3351⟩,⟨(R u76 Z821 76),(R Z1658 u92 92),Z2649,Z3603⟩,⟨(R Z1037 u92 92),(R u37 Z1969 37),(R u120 Z2907 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4139,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1277 121),(R Z2299 u173 173),Z3207⟩,⟨Z532,(R Z1550 u78 78),(R Z2484 u108 108),Z3418⟩,⟨Z924,Z1782,(R u120 Z2684 120),Z3644⟩,⟨(R u21 Z1081 21),Z2020,(R u121 Z2934 121),(R (R Z3943 u14 14) u78 78)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1340 u92 92),Z2356,Z3259⟩,⟨Z558,(R u79 Z1582 79),Z2560,Z3472⟩,⟨Z956,(R u100 Z1867 100),(R u120 Z2791 120),Z3742⟩,⟨(R u21 Z1130 21),(R u120 (R u100 Z2056 100) 120),(R u121 Z2977 121),Z4025⟩⟩⟩,⟨⟨⟨⟨Z35,Z4058,Z35,Z35⟩,Z1188,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3102 u92 92) u108 108)⟩,⟨(R u1 Z408 1),(R u21 Z1461 21),(R Z2406 u15 15),Z3313⟩,⟨(R u79 Z774 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3525⟩,⟨Z996,(R u37 Z1914 37),Z2850,Z3811⟩⟩,⟨⟨⟨Z87,Z4121,Z87,Z87⟩,Z1235,(R Z2217 u108 108),Z3158⟩,⟨(R (R Z480 u12 12) u14 14),(R Z1521 u14 14),(R u79 Z2427 79),Z3359⟩,⟨Z896,(R (R Z1734 u33 33) u36 36),(R Z2669 u56 56),Z3609⟩,⟨(R Z1041 u92 92),(R u37 Z1973 37),(R u120 Z2911 120),Z3871⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,Z1296,Z2325,Z3211⟩,⟨(R u76 Z541 76),Z1558,Z2488,Z3427⟩,⟨Z929,(R u100 Z1796 100),Z2688,Z3651⟩,⟨(R u21 Z1085 21),(R u100 Z2042 100),(R u121 Z2938 121),(R (R Z3950 u14 14) u78 78)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1355,Z2367,Z3263⟩,⟨(R (R u76 Z613 76) u108 108),Z1586,(R (R Z2566 u58 58) u178 178),Z3489⟩,⟨Z967,(R u37 Z1873 37),(R u120 Z2795 120),Z3749⟩,⟨(R u21 Z1141 21),(R u57 Z2070 57),(R u121 Z2981 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4068,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1199,(R Z2164 u108 108),(R u57 Z3106 57)⟩,⟨(R u1 Z420 1),(R u85 Z1481 85),(R u79 Z2412 79),Z3320⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2639,Z3553⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1936 101),(R u120 Z2893 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1248 57),(R Z2221 u108 108),Z3178⟩,⟨Z495,Z1527,Z2444,Z3380⟩,⟨Z901,(R u100 Z1751 100),(R u100 Z2676 100),Z3613⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1987 101),(R u57 Z2926 57),Z3902⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4153,(R u100 Z174 100),(R u100 Z174 100)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3231⟩,⟨(R u79 (R u76 Z545 76) 79),Z1571,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3443⟩,⟨Z936,(R u100 Z1801 100),(R u120 (R u100 Z2692 100) 120),Z3666⟩,⟨(R u85 Z1105 85),Z2046,(R u121 Z2942 121),(R (R Z3954 u14 14) u78 78)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2378 u78 78),Z3294⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u79 Z1591 79),Z2590,Z3496⟩,⟨Z971,(R u101 Z1889 101),Z2806,Z3755⟩,⟨(R Z1154 u151 151),(R u121 Z2093 121),(R u121 Z3028 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4072,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u120 Z1217 120),Z2168,(R u57 Z3118 57)⟩,⟨(R u65 Z437 65),Z1500,Z2416,Z3325⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z1654 u92 92),Z2644,Z3598⟩,⟨Z1018,Z1958,(R u120 Z2900 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1265 121),(R u37 Z2281 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z505,Z1539,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3390⟩,⟨Z920,Z1755,(R u120 Z2680 120),Z3637⟩,⟨Z1076,(R u101 Z1998 101),(R u121 Z2930 121),Z3911⟩⟩,⟨⟨(R u76 Z178 76),(R Z1336 u92 92),Z2346,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u79 Z551 79),(R Z1577 u15 15),Z2548,Z3449⟩,⟨Z944,(R u100 Z1848 100),Z2771,Z3691⟩,⟨(R u85 Z1109 85),(R u100 Z2050 100),(R u121 Z2973 121),Z4017⟩⟩,⟨⟨(R Z376 u136 136),(R Z1390 u92 92),Z2382,Z3300⟩,⟨(R u79 Z657 79),Z1597,Z2594,Z3503⟩,⟨(R Z983 u81 81),Z1905,(R (R Z2829 u53 53) u56 56),Z3767⟩,⟨(R u85 Z1166 85),(R u121 Z2106 121),(R u121 Z3038 121),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
