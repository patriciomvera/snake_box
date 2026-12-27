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
private def s2572454 : Store4 := (node (node (node (node (node (lf 155653) (lf 11879702673) (lf 139103322218715) (lf 3309867)) (node (lf 114908697059465) (lf 16980091067) (lf 60480119693382) (lf 17046986878)) (node (lf 120956615032972) (lf 15369609413) (lf 16040911023) (lf 15772418144)) (node (lf 468400752277356552) (lf 7449862223) (lf 16846119099) (lf 468400752277356552))) (node (node (lf 13221568645) (lf 1482805) (lf 1826911) (lf 3342667)) (node (lf 1220755) (lf 69823350956079) (lf 66527500754985) (lf 105565196386356)) (node (lf 1351843) (lf 14430036103) (lf 1071986469257216176) (lf 1351843)) (node (lf 1925293) (lf 15101206735) (lf 8523726910) (lf 1925293))) (node (node (lf 11208417415) (lf 4161200150) (lf 17114603743) (lf 92368640737296)) (node (lf 47832446984211) (lf 17114325179) (lf 136904835899561) (lf 123157516910646)) (node (lf 125906229469349) (lf 127557309087880) (lf 16712114405) (lf 125906229469349)) (node (lf 11611185293) (lf 1744981) (lf 141304358772929) (lf 11611185293))) (node (node (lf 1187977) (lf 16845889723) (lf 123709958095056) (lf 14228414548)) (node (lf 14429642887) (lf 141300197744817) (lf 13429720636300764741676) (lf 16913031292)) (node (lf 100617059377319) (lf 6241755205) (lf 16577781975) (lf 100617059377319)) (node (lf 16040452263) (lf 1794139) (lf 3293443) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 106114751766673) (lf 16980353243) (lf 3277117)) (node (lf 936845489248239752) (lf 12953559213) (lf 131407277777063) (lf 13087604776)) (node (lf 14966546575) (lf 15369543813) (lf 140203773452463) (lf 15772450916)) (node (lf 128104984289447) (lf 14027448463) (lf 8389361724) (lf 128104984289447))) (node (node (lf 13221666949) (lf 3557064724) (lf 69825498701911) (lf 3178845)) (node (lf 14295408787) (lf 11732696719620923932718) (lf 15638257893) (lf 123157382692916)) (node (lf 1351717) (lf 127008023044231) (lf 2023669) (lf 1351717)) (node (lf 1925307) (lf 14027432081) (lf 9445881521099734106302) (lf 1925307))) (node (node (lf 1122313) (lf 855784546461073558) (lf 140202699579599) (lf 15771762704)) (node (lf 12282159251) (lf 17114325167) (lf 1908905) (lf 117660629778496)) (node (lf 125906229436549) (lf 1679555) (lf 16980549845) (lf 125906229436549)) (node (lf 1433647) (lf 120960574849172) (lf 141304224555201) (lf 1433647))) (node (node (lf 95117487743109) (lf 68723839311931) (lf 15504023779) (lf 15301640227)) (node (lf 10067542152) (lf 140750441922748) (lf 15906676909) (lf 15772319828)) (node (lf 127005875364007) (lf 14832771277) (lf 2039929) (lf 127005875364007)) (node (lf 8781505959783715618958) (lf 16846135515) (lf 3178761) (lf 8781505959783715618958)))) (node (node (node (lf 1597587) (lf 11879653521) (lf 139103322218701) (lf 3293509)) (node (lf 10134659219) (lf 16980091061) (lf 9076870068535266394278) (lf 125355600674856)) (node (lf 122056126677134) (lf 8412670172895966150788) (lf 17248936113) (lf 17047576702)) (node (lf 792726454291169416) (lf 14966972559) (lf 9445872513900345131196) (lf 792726454291169416))) (node (node (lf 4764917767) (lf 1098981675319574692) (lf 123710025195735) (lf 3342701)) (node (lf 12147925125) (lf 106115691372719) (lf 15638257833) (lf 15772057652)) (node (lf 55528894308389) (lf 15638077639) (lf 2056439) (lf 55528894308389)) (node (lf 4094042157) (lf 1712273) (lf 9408965512754617893054) (lf 4094042157))) (node (node (lf 11342520455) (lf 1107989974220062870) (lf 9371954918371161194702) (lf 12080930868)) (node (lf 1761431) (lf 35738356260897) (lf 909419) (lf 14228676692)) (node (lf 30239724216359) (lf 1925327) (lf 16443416757) (lf 30239724216359)) (node (lf 4228243495) (lf 1761367) (lf 17248821441) (lf 4228243495))) (node (node (lf 13758472325) (lf 68723839311917) (lf 57181383196708) (lf 1925155)) (node (lf 1212552) (lf 1614019) (lf 139104127590605) (lf 123159664394326)) (node (lf 8486322024707295297670) (lf 13758931085) (lf 136905708437736) (lf 8486322024707295297670)) (node (lf 35737416605737) (lf 53332555817045) (lf 3293463) (lf 35737416605737)))) (node (node (node (lf 4630585349) (lf 12550840499) (lf 14832804045) (lf 3195211)) (node (lf 1220629) (lf 35738356244535) (lf 9076870067985174806694) (lf 136350717116456)) (node (lf 158333969637392) (lf 1468220762757849094) (lf 17248886961) (lf 158333969637392)) (node (lf 1044931881915957384) (lf 53331750395921) (lf 9445872510601273245884) (lf 1044931881915957384))) (node (node (lf 11208302727) (lf 1098981675319459988) (lf 140202833862871) (lf 3252619)) (node (lf 14295408773) (lf 140200686117039) (lf 16712016101) (lf 105565330604086)) (node (lf 88255274378863047984037892) (lf 127557309087940) (lf 2056371) (lf 88255274378863047984037892)) (node (lf 7315365933) (lf 696339) (lf 141304359002305) (lf 7315365933))) (node (node (lf 9731907717) (lf 12819341499) (lf 53332622934048) (lf 12886237248)) (node (lf 12282159251) (lf 35738289143840) (lf 2056427) (lf 15436636262)) (node (lf 56627600613383) (lf 1679437) (lf 16712130743) (lf 56627600613383)) (node (lf 12819243183) (lf 122060220711062) (lf 3195139) (lf 12819243183))) (node (node (lf 13892722831) (lf 106115557187765) (lf 9003056068993060733092) (lf 16644333688)) (node (lf 14698373275) (lf 55531042086981) (lf 69826438291503) (lf 15772336214)) (node (lf 216195324652584968) (lf 6376005711) (lf 16980599003) (lf 216195324652584968)) (node (lf 97318524493969) (lf 68725987057741) (lf 3326247) (lf 97318524493969))))) (node (node (node (node (lf 1161947396767268868) (lf 106114751766697) (lf 15101305051) (lf 3326251)) (node (lf 936828446616682632) (lf 106115557138605) (lf 60480119693350) (lf 98967321215016)) (node (lf 120958896783508) (lf 13758931077) (lf 17114718415) (lf 138553498501216)) (node (lf 97318121824421) (lf 14027448519) (lf 2072701) (lf 97318121824421))) (node (node (lf 11074117765) (lf 33538661720085) (lf 53332690034775) (lf 3178833)) (node (lf 12147925139) (lf 69823216705591) (lf 66527500738601) (lf 13087703092)) (node (lf 1368227) (lf 15503777927) (lf 1153052362329948336) (lf 1368227)) (node (lf 1433763) (lf 14027448465) (lf 8523595838) (lf 1433763))) (node (node (lf 13355901063) (lf 3691298838) (lf 140202699612375) (lf 98965710602256)) (node (lf 47832446984199) (lf 12819292335) (lf 15638241449) (lf 15772074038)) (node (lf 125905424130181) (lf 127557309071496) (lf 16712114389) (lf 125905424130181)) (node (lf 15906218149) (lf 6241820693) (lf 17249050873) (lf 15906218149))) (node (node (lf 11342585993) (lf 9224227824150620029082) (lf 140752589668572) (lf 14362001443)) (node (lf 14429905047) (lf 141300197728433) (lf 13429788191944845393964) (lf 17047249022)) (node (lf 100616656707719) (lf 7315497029) (lf 16577781943) (lf 100616656707719)) (node (lf 12819226767) (lf 6376104027) (lf 3318163) (lf 12819226767)))) (node (node (node (lf 1335431) (lf 12953460909) (lf 123709890928845) (lf 3277119)) (node (lf 1204243) (lf 139101174472877) (lf 128108608413863) (lf 116559507521576)) (node (lf 12819030159) (lf 117111747289221) (lf 9372022478413690945710) (lf 15772467302)) (node (lf 97318121808009) (lf 16040714439) (lf 68726725247036) (lf 97318121808009))) (node (node (lf 13221798021) (lf 32988905898004) (lf 69825498701903) (lf 3318163)) (node (lf 1220741) (lf 106115691405495) (lf 128108608659625) (lf 125356405981236)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 2056437) (lf 29140078370853)) (node (lf 1053944579064430754) (lf 15101206733) (lf 9445881521099733975230) (lf 1053944579064430754))) (node (node (lf 1188959098322862084) (lf 1107989974220161190) (lf 14967038159) (lf 11274616867)) (node (lf 14429642899) (lf 9371810785588751548590) (lf 16712016041) (lf 123158187999296)) (node (lf 6641602578041397330052) (lf 1925325) (lf 16980549813) (lf 6641602578041397330052)) (node (lf 3288719399) (lf 134155184283796) (lf 17249018081) (lf 3288719399))) (node (node (lf 112709673787525) (lf 68723570860085) (lf 1876069) (lf 15302156388)) (node (lf 1228948) (lf 1153027620231151792) (lf 16980484301) (lf 136353669906516)) (node (lf 127005875298439) (lf 15906513101) (lf 1153058410315284712) (lf 127005875298439)) (node (lf 1450033) (lf 14832853147) (lf 3178773) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 12953460881) (lf 15101305037) (lf 3211591)) (node (lf 10403094675) (lf 16980091053) (lf 8781695141208057757862) (lf 126455112319016)) (node (lf 122058542629014) (lf 1630279) (lf 16040730801) (lf 139654889193596)) (node (lf 1044931881915957412) (lf 16040714383) (lf 9445872513900345000124) (lf 1044931881915957412))) (node (node (lf 4765048839) (lf 1098981675319574676) (lf 140202833862875) (lf 3211631)) (node (lf 14295408773) (lf 12953575607) (lf 16712016103) (lf 136351522422836)) (node (lf 55528088969221) (lf 14027382921) (lf 2023651) (lf 55528088969221)) (node (lf 7315267629) (lf 15101206673) (lf 141304359002361) (lf 7315267629))) (node (node (lf 1122439) (lf 9076653868811560468630) (lf 1843297) (lf 12214255651)) (node (lf 12282159239) (lf 35738356162593) (lf 1941739) (lf 14362894422)) (node (lf 56628003282983) (lf 1794243) (lf 17114800375) (lf 56628003282983)) (node (lf 7449468967) (lf 51682885550102) (lf 9482770506747171569856) (lf 7449468967))) (node (node (lf 918828891648401540) (lf 68723570810925) (lf 9003074085041039229124) (lf 1335403)) (node (lf 1269907) (lf 1630403) (lf 139104127590573) (lf 125358687682646)) (node (lf 1384489) (lf 8707854109071898083468) (lf 140754200477928) (lf 1384489)) (node (lf 35737416605713) (lf 68725987057755) (lf 3326231) (lf 35737416605713)))) (node (node (node (lf 2483200005) (lf 12148170899) (lf 16980353237) (lf 3244363)) (node (lf 46732801122323) (lf 69823350956091) (lf 1908841) (lf 138549740404776)) (node (lf 1335331) (lf 14430101703) (lf 17248690353) (lf 1335331)) (node (lf 1044931881915941000) (lf 1513254010252525584) (lf 2089087) (lf 1044931881915941000))) (node (node (lf 13355786375) (lf 1499191) (lf 15101321431) (lf 3187075)) (node (lf 14295670933) (lf 17114341567) (lf 1908965) (lf 13087719478)) (node (lf 99517413531813) (lf 114362498449544) (lf 1859763) (lf 99517413531813)) (node (lf 11879686309) (lf 745559) (lf 17249067257) (lf 11879686309))) (node (node (lf 11342520453) (lf 12685107379) (lf 53332622835744) (lf 1597475)) (node (lf 14429642899) (lf 35738289045536) (lf 1941613) (lf 1597547)) (node (lf 56628540203047) (lf 5436448837) (lf 17114783975) (lf 56628540203047)) (node (lf 16040468655) (lf 135254830145686) (lf 3227907) (lf 16040468655))) (node (node (lf 13892968591) (lf 12953559227) (lf 9003074083391570215076) (lf 16912449571)) (node (lf 12684845205) (lf 55531042021381) (lf 13503516619794991923246) (lf 136353804124246)) (node (lf 468400752277372964) (lf 7449747535) (lf 16980598971) (lf 468400752277372964)) (node (lf 11879702697) (lf 68725718556749) (lf 3162411) (lf 11879702697))))) (node (node (node (node (lf 1106053) (lf 97318390276241) (lf 139103053766869) (lf 3211569)) (node (lf 936845489248256140) (lf 12953559221) (lf 57181517430822) (lf 100066832859176)) (node (lf 120958896783500) (lf 15369674949) (lf 17114718383) (lf 139653010145376)) (node (lf 92919941079177) (lf 14966989007) (lf 8389492828) (lf 92919941079177))) (node (node (lf 13221601413) (lf 4026966052) (lf 69825498701915) (lf 3162451)) (node (lf 14295408787) (lf 69823216672815) (lf 15638257893) (lf 116560312827956)) (node (lf 1466531) (lf 127008023109831) (lf 1153052362061512880) (lf 1466531)) (node (lf 1925295) (lf 15101206733) (lf 69826371108926) (lf 1925295))) (node (node (lf 13356032135) (lf 34088551759894) (lf 14967070935) (lf 13087408144)) (node (lf 1252047976952643590) (lf 140200551833775) (lf 2040041) (lf 13087801408)) (node (lf 99517413499013) (lf 1486246157188972620) (lf 16712114357) (lf 99517413499013)) (node (lf 12684992653) (lf 50583239688212) (lf 17249050849) (lf 12684992653))) (node (node (lf 1384585) (lf 1548349) (lf 140752589668560) (lf 14362632278)) (node (lf 118209782145159) (lf 106115624304816) (lf 16980484325) (lf 117661971955796)) (node (lf 127005875314855) (lf 7315628109) (lf 16577650871) (lf 127005875314855)) (node (lf 16040583343) (lf 761947) (lf 3326211) (lf 16040583343)))) (node (node (node (lf 1597575) (lf 11879686289) (lf 139103322218709) (lf 3309887)) (node (lf 1543675923) (lf 16980123837) (lf 131407143297191) (lf 117659019165736)) (node (lf 14966841487) (lf 125907840311429) (lf 16040960209) (lf 16644923512)) (node (lf 128104447385737) (lf 13893165199) (lf 141304224719069) (lf 128104447385737))) (node (node (lf 1543577607) (lf 99517816152213) (lf 69825364451415) (lf 3178861)) (node (lf 1482901) (lf 12953575611) (lf 16712016103) (lf 126455917625396)) (node (lf 55528357437477) (lf 14027382981) (lf 2007267) (lf 55528357437477)) (node (lf 1417261) (lf 14027432081) (lf 9445881521099197104318) (lf 1417261))) (node (node (lf 9731907719) (lf 1107989974220161174) (lf 17114587351) (lf 11275624488)) (node (lf 1237127) (lf 1581121) (lf 1925227) (lf 15772155968)) (node (lf 8412490009117514285188) (lf 1695939) (lf 16443547861) (lf 8412490009117514285188)) (node (lf 4228259887) (lf 134154714382484) (lf 17249018049) (lf 4228259887))) (node (node (lf 11611021453) (lf 35738221977645) (lf 59380608049220) (lf 15435874339)) (node (lf 10067542152) (lf 140750441922736) (lf 16980484269) (lf 138552693194836)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 1153058410315284712) (lf 6715398561535624495238)) (node (lf 35737416622121) (lf 1126021967399051418) (lf 3211543) (lf 35737416622121)))) (node (node (node (lf 1409359877) (lf 7084346957107568115856) (lf 16980386013) (lf 3342663)) (node (lf 10403111059) (lf 9298023808194401697964) (lf 9076843046387410583718) (lf 11275165736)) (node (lf 122058542596238) (lf 56630151012359) (lf 17248919761) (lf 122058542596238)) (node (lf 8560081976655523119240) (lf 1712209) (lf 9445872513899808129212) (lf 8560081976655523119240))) (node (node (lf 9597689991) (lf 1098977826827436180) (lf 15101321435) (lf 3285391)) (node (lf 14295670933) (lf 140200686117047) (lf 136904835915945) (lf 138550545711156)) (node (lf 55528894341157) (lf 15637995657) (lf 2023603) (lf 55528894341157)) (node (lf 4094009381) (lf 712789) (lf 17249067261) (lf 4094009381))) (node (node (lf 11342520455) (lf 1531963) (lf 53332690051105) (lf 12215148598)) (node (lf 14429642887) (lf 35738221944865) (lf 1958123) (lf 15033983072)) (node (lf 30239321546759) (lf 1925339) (lf 16712130791) (lf 30239321546759)) (node (lf 7449600047) (lf 122609976533143) (lf 3162371) (lf 7449600047))) (node (node (lf 9731956871) (lf 11658630518499585720364) (lf 9003074085041039229092) (lf 1925283)) (node (lf 1532059) (lf 1859779) (lf 1957999) (lf 126458199326806)) (node (lf 26940786663461) (lf 1695823) (lf 140754200461544) (lf 26940786663461)) (node (lf 35737416572945) (lf 53332555767885) (lf 3178785) (lf 35737416572945)))) (node (node (node (lf 10000343173) (lf 12550856883) (lf 16980353229) (lf 3260747)) (node (lf 46732801122309) (lf 35738356211759) (lf 66527500755045) (lf 139649252048936)) (node (lf 303139) (lf 15503843527) (lf 1153052362330144976) (lf 303139)) (node (lf 10994736881380318609442) (lf 15101206735) (lf 69826438225983) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 34638307581975) (lf 140202833862863) (lf 3219847)) (node (lf 117110136283269) (lf 12819325111) (lf 15638241449) (lf 116560447045686)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 1126035163149254834) (lf 125905692598437)) (node (lf 12685025453) (lf 712723) (lf 17249067233) (lf 12685025453))) (node (node (lf 1122437) (lf 16845873339) (lf 53332488618016) (lf 1597603)) (node (lf 118209782145171) (lf 35738154827808) (lf 68726792429645) (lf 1925315)) (node (lf 56628540137479) (lf 6241787981) (lf 17114783959) (lf 56628540137479)) (node (lf 12819226791) (lf 135254360244374) (lf 3252619) (lf 12819226791))) (node (node (lf 927837190414786694) (lf 139101174472891) (lf 9003074085041038983332) (lf 16912769148)) (node (lf 14832328853) (lf 1459212463857246212) (lf 17114718439) (lf 138552827412566)) (node (lf 468396903785332744) (lf 6375989319) (lf 17114816731) (lf 468396903785332744)) (node (lf 106114751783057) (lf 12839366271999406669900) (lf 3244331) (lf 106114751783057))))) (node (node (node (node (lf 1335429) (lf 11879686313) (lf 14832853205) (lf 3178813)) (node (lf 936845489248256136) (lf 139101174472885) (lf 495453140528185382) (lf 105564391079976)) (node (lf 120958896734348) (lf 14295801989) (lf 16040714415) (lf 126459138850916)) (node (lf 97318121824393) (lf 16040730831) (lf 8389492796) (lf 97318121824393))) (node (node (lf 11074183301) (lf 4026966036) (lf 53332690001999) (lf 3277139)) (node (lf 12147925139) (lf 11732417495893935570990) (lf 136904835916005) (lf 117659824472116)) (node (lf 1859747) (lf 118211393151111) (lf 1153051262549885104) (lf 1859747)) (node (lf 1532067) (lf 1712333) (lf 9445881521099734106334) (lf 1532067))) (node (node (lf 7305658333200028598407) (lf 105015642742935) (lf 17114587355) (lf 117657408552976)) (node (lf 1237139) (lf 17114325175) (lf 16712016041) (lf 116561118134336)) (node (lf 125906229502117) (lf 1695949) (lf 16980549861) (lf 125906229502117)) (node (lf 15906349229) (lf 134155184283844) (lf 17249050817) (lf 15906349229))) (node (node (lf 9731940485) (lf 35738222026805) (lf 140752589652176) (lf 15033720928)) (node (lf 10067542152) (lf 1153027620231151792) (lf 15906676941) (lf 123159530176596)) (node (lf 127004935774343) (lf 14027432133) (lf 9372063017957162926262) (lf 127004935774343)) (node (lf 16040452239) (lf 14967087323) (lf 3350935) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 12953460905) (lf 15101305045) (lf 3350935)) (node (lf 172051) (lf 12685058221) (lf 9076870068535266394310) (lf 123156577386536)) (node (lf 104463940632718) (lf 125908377182341) (lf 17248936145) (lf 16913358972)) (node (lf 128104984289417) (lf 16040845519) (lf 9445872513900345131228) (lf 128104984289417))) (node (node (lf 2617434119) (lf 846776247694688404) (lf 69825364418639) (lf 3309933)) (node (lf 1745045) (lf 140200686117051) (lf 1908967) (lf 12080472116)) (node (lf 29139809902597) (lf 13356277897) (lf 2007219) (lf 29139809902597)) (node (lf 3288703013) (lf 1843409) (lf 9445881518900173848766) (lf 3288703013))) (node (node (lf 9731907719) (lf 1107986125593821334) (lf 17114587343) (lf 12080021539)) (node (lf 1499287) (lf 35738356260913) (lf 893035) (lf 139650862661696)) (node (lf 1368103) (lf 1794255) (lf 16443547829) (lf 1368103)) (node (lf 7449485359) (lf 1098999269653250196) (lf 141303956119745) (lf 7449485359))) (node (node (lf 13758505101) (lf 68723839311925) (lf 59380608049188) (lf 15436374118)) (node (lf 1228936) (lf 140750441906352) (lf 15906480301) (lf 139652204838996)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 140754200477940) (lf 8486285992611741450374)) (node (lf 35737416622097) (lf 1810525) (lf 3277079) (lf 35737416622097)))) (node (node (node (lf 2483101701) (lf 12282405043) (lf 139103053717709) (lf 3162443)) (node (lf 801725406134829203) (lf 1564735) (lf 9076870068535266164902) (lf 15771959336)) (node (lf 53330676293649) (lf 56630687883271) (lf 17248919729) (lf 53330676293649)) (node (lf 1044928033423917192) (lf 53331750412305) (lf 9335178535360133824700) (lf 1044928033423917192))) (node (node (lf 10134560903) (lf 9002857884217955877012) (lf 123710025162959) (lf 3342703)) (node (lf 12147925125) (lf 12953575599) (lf 15638257833) (lf 139650057355316)) (node (lf 55528894275589) (lf 14027366537) (lf 2056419) (lf 55528894275589)) (node (lf 7315234853) (lf 745557) (lf 141304359002337) (lf 7315234853))) (node (node (lf 9731907717) (lf 4228358203) (lf 53332622934096) (lf 12885426211)) (node (lf 14429905047) (lf 35738289143856) (lf 1925347) (lf 15302418532)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 16712130775) (lf 56628540153895)) (node (lf 11879702695) (lf 135254830145734) (lf 3187075) (lf 11879702695))) (node (node (lf 11745239183) (lf 11658900734477227950124) (lf 8707908163813707907236) (lf 16643981347)) (node (lf 1794203) (lf 1613893) (lf 69826438291535) (lf 14362173526)) (node (lf 22542605918217) (lf 5436465223) (lf 17114833147) (lf 22542605918217)) (node (lf 11215841098488869093392) (lf 68725987057749) (lf 3227941) (lf 11215841098488869093392)))) (node (node (node (lf 11074084997) (lf 12282388627) (lf 9298167940976811344076) (lf 3293515)) (node (lf 1243039678052057092) (lf 69823350956087) (lf 57731273498665) (lf 100067638165556)) (node (lf 319523) (lf 15503909063) (lf 1153052362330144944) (lf 319523)) (node (lf 1532077) (lf 1712335) (lf 8523726942) (lf 1532077))) (node (node (lf 13355835527) (lf 4161200166) (lf 15101321423) (lf 10939924496)) (node (lf 1237015) (lf 140200551866551) (lf 16712016101) (lf 117659958689846)) (node (lf 99517145063557) (lf 127556637982856) (lf 16980582645) (lf 99517145063557)) (node (lf 12684992677) (lf 1522266157846528018) (lf 17249067201) (lf 12684992677))) (node (node (lf 11342585993) (lf 12819325083) (lf 1153045214564942032) (lf 14227767331)) (node (lf 12282159239) (lf 106115691421873) (lf 68726792429613) (lf 16644595832)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 17114783927) (lf 88858040197222780681601030)) (node (lf 11745419407) (lf 1108007568553853078) (lf 3260675) (lf 11745419407))) (node (node (lf 1187857) (lf 12685107381) (lf 1892455) (lf 17046683683)) (node (lf 103364428988556) (lf 14295867589) (lf 16040911055) (lf 139652339056726)) (node (lf 468400752277372936) (lf 7449731143) (lf 17114816699) (lf 468400752277372936)) (node (lf 12953460911) (lf 123709890978005) (lf 3260715) (lf 12953460911))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x926124853504a1 0x8be117852f0471 0x6aa11cc2170499 0x1ca128c2af0572) (w 0x14ac2ca42af86e2 0xa1411942b98b32 0x11dc296847c86e3 0x11f60f3807c88ef)) (q (w 0x165629a853b0921 0x166621f843506ad 0x34438ac55d07b5 0x31c06680128e2f) (w 0x10dc18d83d88e33 0x2f418383cc8e37 0x1ad427286aa8e3b 0x1c86298858e8e3f))) (q (q (w 0x1c8e15682b70355 0x1c962bb85b90b25 0x15ca393c0b50795 0x18622b9c5750a52) (w 0xebc22f45758c7a 0x1cae2a1856a8e53 0x15ca396c5b30ad5 0xb1c126472f8996)) (q (w 0x139423947318abe 0x15840b284948e67 0xc7c1ee4735863e 0x1ce617f83c68e6f) (w 0x6aa393c5510e4d 0x48409d81410e12 0x1cf619083d88e77 0x15ca39fc29f0b45)))) (q (q (q (w 0x17b40624741898a 0x1d0e17f83c88bdb 0x1bfa3a2c3af08cd 0x15c23a3c5530aae) (w 0x178c2f847498ab2 0x14fc2a486ea8bc7 0x1804315861e8be3 0x15ba375c19d068a)) (q (w 0x132c2b8474b8ab2 0x1d3e10782e68e9b 0x180a3a8c2bb05d9 0x932301c19d0bce) (w 0x87c12647538abe 0x1c5e22687168eab 0x1d5e05680af0d49 0xd023acc2170465))) (q (q (w 0x17ca3adc33f06ce 0x6ec0d545f38bce 0x19e436f80128ebb 0x107427582b88dbf) (w 0x1d8610f80128ebf 0x9223b1c2910465 0xafc0d5476582c2 0x4840918196857f)) (q (w 0x1da621d83d88ecf 0x1192300c6010339 0x59c0cc476b8882 0xe2c285476d896e) (w 0xc8c3b0824e8717 0x66a3b0c1650ac6 0xbb23b7c2030276 0x2b40784771841e))))) (q (q (q (q (w 0x199436987188ee7 0x1594127471981a2 0x1dd609181250caa 0x1d8e10b854b0ec5) (w 0x1dde264820f0331 0x3a23a1c4190e85 0x16ec377477980c2 0x1df614f823e8ef7)) (q (w 0x1dfe05580a10025 0x3c23c0c26f0b11 0xc1423c47838156 0x16062c0853c8f0b) (w 0x18ca3c3c5c30ad5 0x15aa2bac3450aea 0x15dc2d3456b8b76 0x1e2631c85da8c67))) (q (q (w 0x186a3c5c0030bfa 0x186e1a280030f12 0x11723c4c5390b61 0x10241f6478d822e) (w 0x13c4239478f81ee 0xa0414981aa8f23 0xa4e09884708503 0x454088825f0595)) (q (w 0x17962f385e48f27 0x50423a85170335 0x179e26d85848a2f 0x6aa3cac0590685) (w 0xfdc2c44797843a 0x1e6e0a7877c8f33 0xd5a3cec2ab05d1 0x149428f838309de)))) (q (q (q (w 0xb1c2d4479f85e6 0x1e8e2bf81aa8f43 0xbbc17682890e45 0x1e9e1ca845c8f4b) (w 0x1e023d4c5450ad9 0x176c00147ab87ee 0x150423945db8bba 0x1eb6159824c8bbb)) (q (w 0x44a3d7c2f70789 0xd8c2c247b181ea 0x5a43cb824c8f67 0x85c11847b58246) (w 0x1ee614b85a08f6f 0x67235cc5cd0d71 0x17f40ce478b8f16 0x9e613c81aa8bfb))) (q (q (w 0x9fe147827f0355 0xa3e2dd85c30e25 0x15f422380f707d9 0x6fe0df82328e27) (w 0xa279c4f308e9 0xba22eac5d70baa 0x2fc1e945d78b9a 0x108416385b08f77)) (q (w 0x1e8e26c87a28f7b 0x16a23dfc42108b1 0x10a41e947c18aee 0xc3e18784788f87) (w 0x2123e2c52f0499 0x10a434e47c780da 0x3cc04b47c98d1a 0x15542b847cb8152)))))) (q (q (q (q (q (w 0x33c07347cd8916 0x1f4602b80828f9f 0x15c23e9c0bf01cd 0xed437e47d58a86) (w 0x15c429f87d78dda 0x155424587d5063e 0x1f6e20d83ca8fb3 0x43a3eec0f70205)) (q (w 0x122c2b947df81e6 0x1f8e05f82428fc3 0x1f8c3bfc77f01d5 0x1141798123029e) (w 0xfdc3c086b88fc7 0x150c3ec87e30d7a 0x33c179877e8d73 0x1f3402281230d72))) (q (q (w 0x1dfe0fa82dc8d73 0x1f23e6c0670fa1 0x19407847d183be 0x1e263c487308fb3) (w 0x1a923f1c5450ae1 0x122c3ea87e5876a 0x1ae418f86a70aaa 0x9e614182788d73)) (q (w 0x122c2aa87e30d71 0x10ec23046b98fc2 0x1ae42e587048fcf 0x1741a147058fc2) (w 0x1f842dd87048fd3 0x1f86067824c8e0b 0xdae292836b0a3d 0x9e23f5c4c50ae1)))) (q (q (q (w 0x1fb617682e903fa 0x21a3f7c1ff05d9 0x1b408347f180ee 0x1fd628481aa8fe7) (w 0x1fde2b280dd07b9 0x9ee13d82890355 0x8c23fcc20b05dd 0x67e0cf8219029a)) (q (w 0x1fee0218045049d 0x1ff627b84f90dd5 0x15ca3ffc3af0685 0x12cc2b84801895a) (w 0x20160ee816e9007 0x2012403c03901dd 0xf74127824d0ff6 0x7c11a480581ae))) (q (q (w 0x15ca404c0b101e2 0xac413d480b8b96 0x1e72406c2ed05de 0x82c0ff81ab04f6) (w 0xa0c3fc479d901a 0x20361d284668ff3 0x1662407c4db0b21 0x1c8a2ccc6a30d62)) (q (w 0x204617482ef0416 0x1dd2409c3a108c9 0x2016402877581ae 0x48c0eb80d302dd) (w 0x1e0a40ac24b049a 0xa5c2d1478380ba 0x16a4244824a902f 0x122c1274489856a))))) (q (q (q (q (w 0x3aa245c0d707ba 0x15c240cc0ef003a 0x1554253881b8a82 0x20762e58800894f) (w 0xbb240fc0ad045d 0x9e4391882183ae 0x82439148238506 0x7a2104c2e905de)) (q (w 0x208c39181fd00ee 0x7f6104828304f2 0x92a131c0f504c5 0x8ba411c55f056a) (w 0x5b200ec01d003e 0x91e0ee82470082 0x1c3a412c4e50b21 0x7643ae48278b22))) (q (q (w 0x20a605a83cc8ebb 0x16a2415c2e30fe1 0x9443f7482d8a6e 0x20c62b08498905f) (w 0xa414c5511051 0x156c24845e58bca 0x12942b084949067 0x5ac127483588d2)) (q (w 0xafe16282be906f 0x20e62a781490469 0x85c11c81dd049d 0x20f62b182389077) (w 0x11ea0dfc1bf0469 0x157c11c483f89ca 0x1e8c2d44841856a 0xf34182814c9087)))) (q (q (q (w 0x8ec3ba4845846a 0x1fbe15887ee908f 0xa2e145827d0355 0xf32424c5390b51) (w 0x33c075484b8042 0x16ac28287a2909b 0x33c398484f8b5e 0x14c42d74851842e)) (q (w 0x7040a645ad8b5a 0xe4c23e40238046 0xabe01282ae8383 0x91a1c9c03d0fa1) (w 0x48401142478246 0x11f626a850a8047 0xc42195c2f30655 0x48c0b6431185e2))) (q (q (w 0x5c6091817082db 0x5320b7c12302dd 0x4840a5414d8242 0xe2e26a838a8297) (w 0x1d02285c1210eb9 0x2b41b845af8b96 0x138e26784e286e3 0x57a270c4cf09c1)) (q (w 0x134427d415f823e 0x4e608e813889f7 0x1e123aec0550ed9 0x151c279476d8a9a) (w 0x1e162ac87e089e7 0x1f12187c54d061d 0x158c3da47c58ab2 0x1e7e0d0879e8f6b))))))) (q (q (q (q (q (q (w 0x1d820cfc1a7033d 0x1584245476185e6 0x12262af84888917 0x145a3e8c4d10ff9) (w 0x8ec40245178a8a 0x17862f080028fc3 0xa2ecc5d90005 0x17ec0ce40038bbe)) (q (w 0x6762ff819c8bbf 0xd122fdc6170689 0x18741a245ff8c32 0x186630f83448c2f) (w 0xefa1a2c6210689 0x18941df461d8c4e 0x177e31d85de877f 0xefa2fdc63b0bf5))) (q (q (w 0x18f42ec43bf8c76 0x17fe31e85fe8bb3 0xa2fbc6390bed 0x18d40ce40038c6a) (w 0x185e31a8616833b 0x1782308c62b0c21 0x18ac30c45e18c56 0x17e630785f88c33)) (q (w 0x4a307c6dd0025 0xbc4009434d869a 0x187e32d801285e3 0x4a310c6db0025) (w 0xbd400942f385e6 0xd261a4801285eb 0x4a1a9c3530025 0x1b5c00946258d12)))) (q (q (q (w 0x18ae36880128c4f 0x4a31ac6c50025 0x1b8c00946398dc2 0x18f636980128c77) (w 0x4a32dc6bb0025 0x1b5400946898db2 0x1a8e35180128d77 0xd5a009c6450025)) (q (w 0x19741ab40118022 0x2600483568c8b 0x1912006c00d06ad 0x19d430743578cea) (w 0x187e08d861e8c1f 0xbd2310c6730c41 0x193431242f5824e 0x189e33586268c4b))) (q (q (w 0x18d2315c6610c55 0x19f431c46358cb2 0x18ee340863a8c73 0x196a31ec6650c79) (w 0x19bc34446458caa 0x196633386ba8cab 0x4a32dc6510d45 0x1ed412440138c7e)) (q (w 0x130626085168c7f 0x8a228bc5650fc1 0x15341e6465d8262 0x1a8e09882248d13) (w 0x8d40df801f0299 0x5942b184948d77 0x10cc21e800c8d8b 0xafe15f87528da3))))) (q (q (q (q (w 0x1b4e05280b30c49 0x8d236ac4c90681 0xe8422f46d7827e 0x34c064865a88bf) (w 0x1b6e0b284908db3 0x8c236ec26505b9 0x67e0cf8219004e 0x8e1178023020d)) (q (w 0x186e1dc83b70c35 0x1e2a370c12908e1 0x16aa0a9c15302b2 0x53c0bd41598aee) (w 0x67c11946e38252 0xa5c172419f8432 0x1ed621285a28ea7 0x98a3f0c1570905))) (q (q (w 0x11143c747fd8432 0x36c04b478f8af2 0x29e05380f30436 0x1eb2402c31f0931) (w 0x1eb62b2821701c6 0x214e1f8842508b1 0x182242ac55d02b1 0x53213bc277033a)) (q (w 0x55c24246098376 0x1ce620b873890af 0x18ea42cc1550485 0x216e3888009001a) (w 0xbaa0acc5b902b1 0xacc172485d8576 0x2186070873c90bf 0x182a431c60704e9)))) (q (q (q (w 0x67612b82a9033a 0xf62154c0990795 0x154438e460b8896 0x7340e785a48e3b) (w 0x21762df885c90cb 0x1594433c0e307b9 0x17ec31684e290d3 0x17ec311486b899e)) (q (w 0xc7c1eb439b8736 0x6cc27146238ac2 0x18ce2da863289c7 0x91242ac5b510a9) (w 0x11b2436c1cd0396 0x1622437c4dd05f2 0x12bc290487184d2 0x21d626e858490e7))) (q (q (w 0x186a018c0310909 0x120243bc3c505f2 0xc243cc37d0702 0x11342d54031805e) (w 0xf9404783be90f7 0x38c12943bf8786 0x138c30186308787 0x13442cf44e3899e)) (q (w 0x21fe14d85a290fb 0x220625783b10a41 0x12bc441c31f091d 0x133c237488589fa) (w 0x222601582f0910f 0x24008800d0c4d 0x157427e84969117 0x22260908888911b)))))) (q (q (q (q (q (w 0x212447c42b0b45 0xbca448c0790746 0xd7c2c248938022 0x213c10582ea912b) (w 0x138244bc5bf0576 0x13ea317c6190c5e 0x7c430048998c6e 0x5a4248489b83da)) (q (w 0x3431e489d8a02 0x227e37c80110012 0xf7a450c2b305cd 0x9942c448a3863e) (w 0x229e14e82da914b 0x22a6134829905b1 0x123c12385370b61 0x158427e888d1146))) (q (q (w 0x6fc4224247863e 0xc8407283dc908b 0x21fc375488d8aca 0x16fc128884e9147) (w 0x7fc12888429157 0x91a421c5bf0416 0xdfc2424247895e 0x22b60ab849f0fc2)) (q (w 0x22be25784fd06d5 0x22c6257831f0681 0x2222459c57b0b21 0x109430c48b5801a) (w 0x4442d48b78856 0x79413c485b8e22 0x7f610481fd0fda 0x6aa104c39908b9)))) (q (q (q (w 0x8c23f6c20b03fe 0x8d2118c1250242 0xc4c1ef48b98a72 0xa1411848bb817e) (w 0xc6c1908892917b 0x22fe18f83d89127 0x1d6e3ad8311067d 0xd02460c29f0481)) (q (w 0x5b202cc3b100b2 0x230e24a848f03c2 0x231602783b10681 0x231e1a080210671) (w 0x4a4464c15702f5 0x203e132880e9197 0x233619080e507b1 0x233e10080770109))) (q (q (w 0x16c22b5c5530ad5 0x4a40ca48d1889a 0x21e643c845a91a7 0x8fa18cc0330631) (w 0x90a0adc29d02b6 0xddc24048d582ba 0x21e643c88d786f6 0x121246cc1f305b9)) (q (w 0xf5a18ac31502ba 0x12bc24748db8886 0x157444248dd89fa 0x123c3828490910b) (w 0x161a382c5530b36 0x1c7442248df84de 0x13142e685728e3b 0x23860568232908b))))) (q (q (q (q (w 0x1f2409c43f1025 0x238e089811103c6 0x1892472c5430799 0x2c407848e780a6) (w 0x1892475c05d11d3 0x168a476c0c7019a 0x13942c748ef8842 0x23ce2bc88f18a8e)) (q (w 0x20da47ac0f30c49 0x13f442148378ac6 0x139c29348f78ab6 0x23ee17b882891f3) (w 0xf6a2b7c5c30add 0x16ec2b948fd81ae 0x15be29f856e91ff 0x206a480c42108ad))) (q (q (w 0x33407744bf897e 0x15ca481c04d1037 0x155c2b749058972 0x1fe412882e8920f) (w 0x24262e3868684a3 0x242e075803701e1 0x1d42486c0d101d5 0x16fc2d6490f8b7e)) (q (w 0x6fe0df814c9223 0x77e0ef856302dd 0x8ca489c06d0111 0x51c23a49158aa2) (w 0x2ac312491789d2 0x1ae424849198142 0xb0c3c2491b891e 0x247e2348474923b)))) (q (q (q (w 0x2486055805701cd 0x5a428488491045 0x2126020816e8a13 0x1c96146841b0e49) (w 0x5ba491c305078d 0x2dc41c492583ae 0x20e61d78464816f 0x90a493c11f047d)) (q (w 0x86c444492982ae 0x452444c22f0466 0xc1c1e441e783ce 0xebc230492b8172) (w 0x220e2b08882925b 0x1a22412c5471049 0xa3415c4689860a 0x16fc1078750925f))) (q (q (w 0x24c603280ec8ea3 0x1cda499c05d01e1 0x11042d647378ac2 0x140c22785ac926b) (w 0x152420d8596926f 0x24e614f82d68837 0x39a2b5c4c50ad5 0xa7c16c493b80be)) (q (w 0xf2c1b683cc927b 0x24fe108819886db 0x8ca4a0c1f505b5 0x173c2b949438a8a) (w 0x38419383d88b9f 0x1e1e29f8786864f 0x2516020855707b9 0x1c12070c0e107bd)))))))) (q (q (q (q (q (q (q (w 0x15b4296870589fa 0xc14239456d895a 0x25260ab877c928f 0x1ce24a5c4290e7d) (w 0x2bc3ed47398a92 0x1c8c17247db8a92 0xc441cf8342929b 0x254602980e8929f)) (q (w 0x1cf24a9c09901d5 0x3a239ec0d50876 0x14c40d4955819a 0x255e21c88389037) (w 0xd0a4acc3050791 0x1394459495b80ca 0x257621f84609167 0x238a392c5490e49))) (q (q (w 0x3a401a83890102 0xc7c24b40818222 0x12d42b843898ac2 0x230c4a2849492bf) (w 0x2516259831f0aae 0x9024b0c0ad01d5 0x13143f14963817e 0x1aee03286ba92cb)) (q (w 0x14924b3c06f0111 0xe1c28f4969873e 0xc1419c43878a4e 0x25ae18d839f0976) (w 0x3a24b6c0b50d11 0x5b4248496f81a2 0x25ce02980ee92e3 0xa5c16b497581a6)))) (q (q (q (w 0x25e62b2825292ef 0x15dc27285b50b1d 0x15241e3497b8a8e 0x594127440d881a) (w 0x2d42a8823492fb 0x8401480ec92ff 0x26062ac87d48043 0x9224c1c4c70fa9)) (q (w 0x7ac16b498592ee 0xcbc0764987852e 0x12fe2ac84be9313 0x262e10b854f0469) (w 0x153c0a080a30469 0x263e03280ee931b 0x169a35dc6bb01d9 0x5044c549918872))) (q (q (w 0x265613782d89327 0xce4463836f0621 0x24008862a932f 0x1ff24ccc6e9001a) (w 0x1e8c13f87fd8582 0x266e10682010356 0x267605180b10c55 0x267e05080ab0c55)) (q (w 0x90c14c808d0f15 0x1e1a4d0c23f02b6 0x156c24747878aaa 0xd941f183449347) (w 0xa8c15286ea934b 0x26a6015814a934f 0x179604d809d0bc9 0x9224d5c2590355))))) (q (q (q (q (w 0x26be1c989ad819e 0x236a4d8c54d1245 0x9cc2c448db8aba 0x26d606b83d89367) (w 0x17dc06188590271 0x216630085fd0bc2 0xf4a4dbc4290b45 0x15644b249b98626)) (q (w 0x197c47d847092cb 0x12ec47dc3b50cd2 0x126c08e85650cc6 0x154405a871c9377) (w 0x46c1da865f0992 0x219c331471d842e 0x47c24283130e3a 0x198a38ec49b1376))) (q (q (w 0x19b424584a511f6 0x126c10b811d0e3a 0x1c761f785888917 0x2f62a880bd0dad) (w 0x219e0b180df049d 0x187a47dc0e3049d 0x142a4ddc0d30192 0x9240cc8197057a)) (q (w 0x2c430f816300a2 0x142e24586710146 0x264c29482170d75 0x2c436b450b8a16) (w 0x85c294850b1376 0x66c0de89aa8a17 0x46c09f805b045e 0x1940cd46d78ce2)))) (q (q (q (w 0x46c13f822e9327 0x142c067883b0ce2 0x6ac12f8096937b 0x1b5c30f89bd0276) (w 0x20ec24586710236 0x33c12781630472 0x187a08dc50b042e 0x58c08d80a30162)) (q (w 0x85c28580cf049e 0x97e1d785208237 0x20d2285c4db08dd 0x38c1ef461f863e) (w 0x19fc27a859f0842 0x158c18f8885091e 0x19b4251866908d2 0xfbc2f346718942))) (q (q (w 0x197c182892308e6 0x12843368469076a 0x19a42a786710cc6 0x122c08d864b0946) (w 0x197a33fc9650cee 0x13942398305076a 0x19c4331867f0cf6 0x19a4234848b0a9e)) (q (w 0x192c250866d0946 0x122e4b286770236 0x12432fc0ad01cd 0x122c08e811f02fa) (w 0x46e067811b0c96 0x230a245c4691109 0x10a42cf46638ac2 0x90c05f89308cd3)))))) (q (q (q (q (q (w 0x19c606887368cdb 0x47c12180bf12c1 0x9e208dc11b0ca6 0x94612887f9105e) (w 0x25a233bc2b50ee1 0x12b43ea467b8a06 0x1943e7467f8aaa 0x1b5c33686528daf)) (q (w 0xb9432b466d823e 0x1240bc81eb059e 0x90c14b80bf01ce 0x99408e811f124e) (w 0x1744dd80ea823f 0x89408f86530f9e 0x193c08e866d0c96 0x474114411f8236))) (q (q (w 0x47c04c811b0c9e 0x4760fc87f08237 0x1c1208fc5bb0ad9 0x14bc28b4179895a) (w 0x192e02d80f08adb 0x1d7a327c4690e69 0x2d44ce4653851a 0x47e2ad811e8caf)) (q (w 0x1212329c5c70ca5 0x1274241466d893a 0x1c1624e80308daf 0x22ca39ac5551235) (w 0x12cc3c347cf8a8e 0x1e1e26789a48967 0x11ba255c4ab0c9d 0xfec43a464f893a)))) (q (q (q (w 0x9462df82508fe3 0x1f82284c5630a11 0x14cc24b47f9893e 0x86c4c644938926) (w 0xb161628508892f 0x2252284c35d10e9 0x128c38343fb87f6 0xfd41a247078942)) (q (w 0x4445a482f87e2 0x20ee24e8292906b 0x95c04680310f15 0x5ec1148225039a) (w 0x46c0ab823f0486 0x5ec0d882248f17 0x8a23c5c1570f16 0x560be878b002a))) (q (q (w 0x13440988157093e 0x27413a478b8ff2 0x1fe62e1874084eb 0x222a43ac257047d) (w 0x30412148858e12 0x15440df897e9117 0x22ce05a80e6837f 0x66245ac18b01e1)) (q (w 0x2d445a88c380ca 0x2d4142822e916b 0x2d40c280f09237 0x63407841859236) (w 0x2d448d8185116a 0x126426a87f4830b 0xfdc22b418d8ab6 0x22d620a85968feb))))) (q (q (q (q (w 0x40c0f181c51355 0x71608981110202 0x90411f802f0189 0xdc01d83d8818b) (w 0x10b421786ea83c7 0xd7422c491b8236 0x46c3e8435d88b6 0x54e08d81528fa3)) (q (w 0xa2eac11b0ba9 0x46c2ec40038236 0x186e08d861a8bb3 0x17822edc11b0bb5) (w 0x46c30045e18236 0x180e08d86028c03 0x177a2fec11b0bf9 0x46c43b45df8236))) (q (q (w 0x228e08d88a290ef 0x226a375c11b0dd5 0x46c13b489b8236 0x138e08d84e284ef) (w 0x26820cec11b0339 0x46c4d349238236 0x179608d85e4924f 0x66208dc11b10b1)) (q (w 0x1db242cc05102c6 0x178430049658976 0xe6c0f986ea92d3 0x263626589928737) (w 0x17a24c9c47d0a41 0x3432c45d58baa 0x17a638080110012 0xb6416e82991135)))) (q (q (q (w 0x159406e83da9137 0x66400f8192933b 0x269606b824c9343 0xff62fd862907f9) (w 0x12522fdc1350449 0x18a62b081670652 0x1e5a0e7c1cf09f5 0x924126879782c2)) (q (w 0x1e5c15f49a78ab2 0x158c4be42bf8492 0x15be2ac856e8f2f 0x12624bec2b30d85) (w 0x83c34b416582ca 0x26ee1da86f89357 0x135425b89bd9106 0x197434b44b789ae))) (q (q (w 0x128c4d544b7896e 0x25403980fe8cbb 0x3c4075860f00c2 0x68404c87831216) (w 0xebc28e40958696 0x26f207fc4d309aa 0x25425b87090952 0x25616f84d709aa)) (q (w 0x134c2a684a9128d 0x2bc07544b789ae 0x1b0c12080bf128f 0x25437482970566) (w 0x11cc10789a8812b 0x134c0d0854d08ea 0x1974384849b09ae 0x1b6e2b186da8cbb))))))) (q (q (q (q (q (q (w 0x12424dec0990451 0x222441449bf894a 0x22262a880b51216 0x13542488045091d) (w 0xb7c44449c189ae 0x27024e1c0950d62 0x136429e49c5895e 0x83c0b649c789ae)) (q (w 0x69426a84af0922 0x25f44e2823b09ae 0x271429488e0938b 0x271604a86b105be) (w 0xed444f832901c1 0xd441a585a30842 0x1c42070c29706aa 0x270c37480e10576))) (q (q (w 0x23a2070c9c50a6a 0x86c070860f003a 0xb7c04a86b1138a 0x13642a58590812b) (w 0x55c11f40e189a6 0x23a60ab817e85bf 0x26ac14b82df12f9 0x3c204ac0950e16)) (q (w 0x183a4bec0ef0122 0x1b0a4e1c0c901a6 0x12844d549c58482 0xc142a684729357) (w 0x24124e4c4d709a6 0xcdc3b949058b9a 0x11cc23a851d1352 0x135c26984d50342)))) (q (q (q (w 0x232436143378976 0xf1404c87591193 0x26a418286e907ee 0x11cc23a82f70252) (w 0x146417185e90e1e 0x7ac19b85d10b8e 0x1a5c26b84d30342 0x26ac1a5835506a2)) (q (w 0xf6a171c9050e1a 0x10a444f833781a2 0x17a41fb84570842 0x12ec28e80ff072a) (w 0xd541a8834b09aa 0x92c36140ff89a6 0x1c424e5c14f02ae 0x135426c85a901fe))) (q (q (w 0x88c3d7847681ff 0x16244e5817b0252 0x174428c85e907ee 0x1ac4374870f01fe) (w 0x14bc2a7854d0a8e 0x1c344d582e30a52 0xd441a581eb120a 0x1a5c04a84d306aa)) (q (w 0x135449a40ff8e12 0x1ebe056823485c7 0x5ec09481310d62 0x294307490583d6) (w 0x26ae10b87ae926b 0x85c11c88490495 0x23a402487729093 0x1b0c07f81eb093e))))) (q (q (q (q (w 0x20240a649cb8d2e 0x85c29481a11356 0x2540d289cb1092 0x53607f846b08fe) (w 0x7ac0bd814f1359 0x3fc098849f012a 0x23240a686b10d2e 0x7ac0a686b10262)) (q (w 0x3fe34b80ff093e 0x135c26c85650a79 0x3fa0a6c551042e 0x156c2d440ff841e) (w 0x226630188989013 0x17a220dc41b0e1d 0x163a2e7c5cf0e6a 0x232626984d90a7e))) (q (q (w 0x1244384852908e9 0x6040a781290262 0x135c26984d502fe 0x11d44d484729357) (w 0x135c26981a11353 0x8a404c80f09397 0x124107869702ee 0x14a44e58885120a)) (q (w 0x26ac11084910b2a 0xd2c1a8835509ae 0x1c2c107869709aa 0x9320bbc1eb01fe) (w 0x2704307816d0192 0x11dc294852f0612 0x4a4098870908ea 0x7ac0bb814f02f6)))) (q (q (q (w 0x1a5c04a84d3034a 0x135c07f870b041e 0x16561da86e882ef 0x220c37c81770cba) (w 0x1c2c2e7870d0442 0xd441aa84d701fe 0x1ba20bbc4d50696 0x12bc38545cf8136)) (q (w 0x270c3aa465d81fe 0x19740bb47558c1e 0x158c067823882ef 0x1ac407f870b012a) (w 0x2c4307409582ee 0xc8c3ec865d8146 0x10c01f8114910b 0x26ae06380ea920b))) (q (q (w 0xf408a49cd8146 0x273417949cf8082 0x3aa4e6c67511d6 0x5dc35849d1814a) (w 0xca44dd49d3939a 0x275607f870b13a6 0xec0bb88b30d61 0x275437489d30086)) (q (w 0x14a429a83709167 0x5dc05686b093a7 0x5b4020803901ce 0x274c24c848f0312) (w 0x13540bb80950d62 0x3fc38584d7034a 0x10440340959166 0x172c1d9851c81ff)))))) (q (q (q (q (q (w 0x134c26a87350e02 0x1544374417789ae 0x135c26c83b50a7a 0x1ba429782a88933) (w 0x2fc1da824d044e 0xfbc230842107a6 0x9bc16b8589052e 0xc7c37c89cd0d62)) (q (w 0x135c24889c102da 0x1b342e2870f03d6 0x135426983b30a3a 0x6940d08095042a) (w 0x103c2ca42a98626 0x1be439f842108c2 0xaa42b185610d86 0x14742de87110d9a))) (q (q (w 0x85426a84d30766 0xaa60d281a1012a 0x10401e84210f25 0x158c361816d0e7e) (w 0x1b3426b848f0926 0xecc28e85bd0e22 0x25410a84d509a6 0x1e4a403c1a50342)) (q (w 0x201a01fc043007e 0x13643de42a98552 0x85c24c47bd89aa 0x11444e748078d62) (w 0x158c2b082cb02da 0x135424784931346 0x135c1aa83510352 0x22ce04a81a50552)))) (q (q (q (w 0xbca01fc1a5007d 0x44c3bc80290126 0x1841a187c3017e 0xf44228803f0762) (w 0x1c041aa83510cea 0xc4c0d082150552 0x6a416587111166 0x25c2154c095034a)) (q (w 0xaa437c85610652 0x22cc26b81a509aa 0x25c606780ee8553 0x2540d0821500c2) (w 0x201a154c2a9034a 0x1c24251817b0262 0x1c341da86e9096e 0x156c248814f02ee))) (q (q (w 0xbca0bbc4d509ae 0x201e07480ab0142 0x5b40bb831f0df1 0xaa42ad84911382) (w 0x7ac26b84d51166 0x2540d082150d2e 0x12c40bbc4af034a 0x45c10886488553)) (q (w 0x1c2439d84749167 0x135c26981a9034a 0x135c26a86da8e77 0x1f0c05f88068db7) (w 0x1584189803f0df2 0x17c33a84910926 0xa7c16d81170c92 0xaa438886db0d86))))) (q (q (q (q (w 0x1c040f584d709aa 0xfe0bb80950d9a 0xfc3e1c14f047d 0x1b6c3618711053e) (w 0x25436682a902ee 0x124414b87c2807f 0x1b0c01f855b0b62 0x135426c82a90db6)) (q (w 0x8ba01fc17709ae 0xa5c16b82650cba 0x135426c855b0b62 0x59c04a86cd03d6) (w 0x1c420b3c1770306 0x53c0b381838efa 0x124a0b3c0950d9a 0x5dc26a8167110a))) (q (q (w 0x124429488b482cf 0x994137814f0e1e 0x135426c82d7047e 0x1b340f584d709a6) (w 0x156c2d847c3812a 0x136414b829f0e22 0x1f0c358488589aa 0x1b34442803f02ce)) (q (w 0xfe0bb84b1012a 0xfc36184b10db5 0x1cfc388403f82ee 0x158c0b241678ab6) (w 0x124a0b2c4d709aa 0x60a154c4d50552 0xaa40a781891346 0x135c26a81650d86)))) (q (q (q (w 0x5960bb80950d9a 0x3b40c4c0b31269 0x90c1da80bf0dd2 0xc8c0a781870df2) (w 0x12bc36d86c3063e 0x12420b2c17702ca 0x1b6c361816502ce 0x5dc01f8421095e)) (q (w 0x25436684d709aa 0x5960328970807f 0x25436688b30e01 0x1c3c13786b082cf) (w 0x59c0bbc8b511c2 0xa7c49c82db04ca 0x1b340f584d309b2 0x59e29a8529012a))) (q (q (w 0x14a426984d902ed 0x25436682650a6a 0x5dc4db870082ef 0x7ac16b85650df2) (w 0x59c36180950d9a 0x5dc14b89ac82ef 0x23820b3c1670d86 0x31c307417784ca)) (q (w 0x2f40c580e7019a 0x14d42ca897f016a 0x59c388855d0df2 0x1f0e032865e8553) (w 0x106a45ac17705ad 0x134c26c826504de 0x5741de85da8837 0x238626685fd0486))))))))) (q (q (q (q (q (q (q (q (w 0x2384061823d1245 0x89c14c8135026e 0x7ac26682d7044a 0x1b3401f870b02b6) (w 0x106c2ca4135812a 0x254366813511c3 0x4a447082249247 0x1ac4491870908ea)) (q (w 0x157c37c86c30552 0x14a40b387110aba 0x25436684d709a6 0xaa6094822482cf) (w 0xaa423a854d0b29 0x1b3426b84d311c2 0x8441574923812a 0x89c1f78099020e))) (q (q (w 0x151c38782950b12 0x684154847508ee 0x25426b84d30352 0x32c30742a98442) (w 0x264076893581aa 0x50c17b83ef078a 0x11d423985970316 0x106c38786e90a8e)) (q (w 0x1be4154826504de 0x135c26984d91246 0xd0a154c0950d9a 0x164417b80650a36) (w 0x994269826f0e1e 0x248e04a86cd09b2 0x248c23882230789 0x134c26c859707de)))) (q (q (q (w 0xfc3858709093a 0x1ba4137870f04ca 0x248e04a86cd0836 0xb4444787170e21) (w 0x1c2c04a86cd10f2 0xedc435488f807e 0x223c2e2870092e3 0xfbc1b282b912e2)) (q (w 0x11c42368223078a 0xfc385849d09a6 0x9bc387826d04ca 0x254366841b0dd2) (w 0x10542e282b88447 0x12024b8c4d3111f 0x45c42983130fa2 0x146c32487110672))) (q (q (w 0x134c15c82110b6a 0x1c2c24e80950d9a 0x146e17c82f7007e 0x147432483950f19) (w 0x1b3426984d50422 0x146c1f7858d012a 0x248c11189710e02 0x99c20d870f0dd2)) (q (w 0x1b34132826d04de 0x88e1548709012a 0x146e14f88d10e21 0x135426c89ad0d86) (w 0x26b4361458d852e 0x88c2c682d69247 0x254366816703d6 0x1b3414f89228447))))) (q (q (q (q (w 0x16a22c6c297012a 0x163438889718b7a 0x163626a84d9052e 0x994137888f0e1d) (w 0x7ac269858d05ae 0xb6a2c6c0950d9a 0x25436681eb1166 0x1b322c6c58d0e02)) (q (w 0x88c37c809511c2 0x223c09a8922911f 0x88c37c858d052e 0x4d60b382a90e12) (w 0x334063813f0c1d 0x2b402f893b032e 0x7ac16e81170c92 0x110438080950d9a))) (q (q (w 0x59c26a84d90b62 0x7ac4bb81350d62 0x1b32111c0950d9a 0x92a154c095130e) (w 0xaa449c86c3042e 0x1b340f582230e22 0x4d43588167012a 0x1c242a7873a8447)) (q (w 0x1ac429784988553 0x1cee10b89c68933 0x1c02447c129032d 0x16c4210844108b6) (w 0xa5c14f82d10e22 0x65a459c4d509b2 0x90405f80e7045a 0x126439d86c302ee)))) (q (q (q (w 0x4d435886f90446 0xeec30c419782ce 0x22cc30088d7045b 0xd8c0dc81970532) (w 0x1334447847108de 0x126439d86c302b6 0x1c2c154849d0446 0x59c09a86b1007e)) (q (w 0x65e37c80950d9a 0x65c00e80550c1d 0x126413281770436 0x1ac40b386f90446) (w 0xa5c28d401d826a 0x11ba02ac4d509b2 0x25ba0bbc1b50372 0x4d43588197815a))) (q (q (w 0x85c47d4223803a 0xb5c132881e8553 0x62c15486c300aa 0x4d4358801d0446) (w 0x25436681eb02ce 0xa7c2ae8710803b 0x2724384405580aa 0x15744c84135893a)) (q (w 0x1cb20b3c4d509b2 0xb5a111c5530a7e 0x16a4358829704de 0x7ac26a84d90f52) (w 0x1c3c04a86cd0aa6 0x7438685bb0446 0xaa616389ac8447 0x1c3a28dc5cb0e01)))))) (q (q (q (q (q (w 0x170c2b9472d9192 0x1ea600e870d0e77 0x93a40fc26f1271 0x1d24297888f819e) (w 0x207c35848c98ab2 0x7ac29f85450e1e 0x1c3a47dc0950d9a 0x1b340f587a9103e)) (q (w 0x88c46486c30e22 0x1ea604a801d0e1a 0x1ac43d7818b0ee5 0x23ec2b885350f52) (w 0x7438688c90d86 0xd0200ec2230e22 0x1df4366418b80c2 0xfc3858157012a))) (q (q (w 0x232436142238d2e 0x1b0a111c01d0446 0x168c39f82970492 0x1ac23b9c0950d9a) (w 0xfbc2c4826f12c2 0xecc3b9842108c2 0x68404a82150d9a 0x23141784773834a)) (q (w 0x16619c80590fee 0x1de23d4c43b1339 0x68410a802901c6 0x1a5c4a486c3034a) (w 0x254366803f0e16 0x183c3ca83210c1e 0x19d402c83210f52 0x8541d989490d86)))) (q (q (q (w 0x1a5c38081a50342 0x1b3401f870b003a 0x18419e4795812a 0xd44195818a867b) (w 0x9c437547a9807e 0x1ea406f8772903f 0x1c3c4a486c30f2a 0x1c041d9851d0b8a)) (q (w 0x68410a84d309aa 0x1c2c00e8697034a 0x1dce04a86cd007e 0x133433683bd02a5) (w 0x37c4a586c2877b 0x11e0278075008e 0x176c24184f90bf9 0xc5c307808b02a6))) (q (q (w 0x4cc1de8313008e 0xc1c3848471025a 0x68410a84cd1392 0x1284214887f034a) (w 0x7401f870b0d2e 0x1b343b982230e1a 0x11e2ca82f7012a 0x68410a83b10679)) (q (w 0x11c04a801d034a 0xa5c08a40478df2 0xcac02180750b46 0x1be42288429008e) (w 0x68410a835506a2 0xfc00e859b034a 0x10e3b98453012a 0x2ac02c83210c1d))))) (q (q (q (q (w 0x1b0c07187790142 0x1c2c34b86751292 0x8541d886cd007e 0x69404a81a1003a) (w 0x17642f640438086 0xecc2de851c808f 0x8fa02cc4d309aa 0x88e04a86cd00aa)) (q (w 0x30c025c5d50095 0xc5c242433d848a 0x1be4445804b062f 0xfc385807f0446) (w 0xaa4361407f802e 0x5ec0bf807f0447 0x1c2c34b84a103d6 0x8540218711007e))) (q (q (w 0x2540d281a1003a 0xaa40ab82228553 0x1c4434b803f0e16 0x1cb2111c01d0086) (w 0x169a154c3ef07ee 0x135426c85531202 0x154c39586e90552 0x134c2dd851d072a)) (q (w 0x1c04111870d09aa 0x854021871100b2 0x2540d281a1003a 0x23a403f817a803b) (w 0x157c021c6c302ae 0x6940d0821503d6 0x2540b9803f0e16 0x16a4163804280b3)))) (q (q (q (w 0x6840b9821500b2 0x7ac0d284d509b2 0x126c01f870b012a 0x132400e4043803a) (w 0x183a021c0430d2e 0x31c49d40598142 0x1464021407f8142 0x25d43074043803a)) (q (w 0x72111c0a30162 0x3441ec42a9898a 0x740c780ee877b 0x1b340218182831f) (w 0x63c34b8157012a 0x60e068803f0e16 0x22341ee8335100d 0x1b0c2b2867501c6))) (q (q (w 0x209a0c1c01d0306 0x134c26c826504de 0x89c04c8778831f 0x1b340f588b48b53) (w 0xa5c29485d5812a 0x17b60678249049e 0x223c294818f1309 0x1ac40f58519019e)) (q (w 0x254366801d0bda 0x1ac424c85d48bdb 0xaa42b386f90b1a 0x1b0c14f803f0306) (w 0x1b3402187110bda 0x12ec3844183812a 0x60c4a486968553 0xfc38585ed0d86))))))) (q (q (q (q (q (q (w 0x10c38880950d9a 0x89409882a88307 0x85c358818f0933 0x1a5c28c89490d86) (w 0x1b3401f870b003a 0x14bc0218711012a 0x7600e84c90306 0x59a021c0450655)) (q (w 0x61c0b741678b7a 0x3fc0b841838072 0x7401f81a50476 0x25f4055860e830f) (w 0x69401f818301e2 0x740c386c302c6 0x5bc4818214830f 0x740d281870342))) (q (q (w 0x147a00ec095007e 0xfe00e84d309aa 0xfa04ac5570ae1 0x170c01f41878b9a) (w 0x8562dd803e831f 0x260428cc73f0d85 0x1be421481870d9a 0x8543888545012a)) (q (w 0x159c3fa86e88acf 0x63c29083950e1e 0x10a426984d5003a 0x1c442a280950df2) (w 0x1d243614567842a 0x25437c84290e7e 0x85438881870d9a 0x150c3cc86e8812b)))) (q (q (q (w 0x63c387826f012a 0x159c35881870d9a 0x1ba201fc03f0a36 0x131401f40958e4e) (w 0x61e2148456807f 0x167a0c7c0af11c9 0x18b210ac42b09ee 0x3643e5451b8bbe)) (q (w 0xbec2384567843e 0x15241e541338266 0x16362ec860485f7 0x176a2eac4b70e11) (w 0x25c20aac5fd02aa 0x157c26a84d9058e 0x135426c87a08bb3 0x1ef22f6c7110abe))) (q (q (w 0x181621487110abe 0x18b64ba865d01d5 0x18b232ec3930229 0x18403e462d819e) (w 0x69405a80e9006a 0x258c0d2879306a2 0x10842cd83b50dd2 0x18b4361829f0e7e)) (q (w 0x14403e472b8d9a 0xd440d2893b01ce 0x1cb60d28793015a 0x1a5c4a488bf0e15) (w 0x10842cd80d10e5a 0x1b3431686c30e7e 0x148a316c72b0df2 0x13542e8872b875e))))) (q (q (q (q (w 0x18b6316801d09a6 0x3bc40c81e30c1d 0x4bc09581528e5b 0x54e266818102fe) (w 0x134c26a85c50e55 0x1cae380870f003a 0x94a039c073020d 0x53c38587738ac6)) (q (w 0xa5c14d817f02a6 0x1de4324415385ae 0x1240a981f50f27 0x22c10f80a101d2) (w 0x1ac4067826f0c1e 0x1ca045c6970c5a 0x89c04c80e9009a 0x22c1f7834b0342))) (q (q (w 0x9bc06785891032 0x6a42c182950d62 0x1b34395862d0342 0x14402c40738e02) (w 0x1cc077881901d6 0x17941fe4073819e 0xe041f18787005e 0x1cfc11382410b42)) (q (w 0x1cc361829f0efa 0x9bc2c3858906ca 0x1ac426686cd0e56 0x24ba039c7010c5a) (w 0x22e26985c9082a 0x206407580ff00b1 0x256437441538492 0xfbc0988709076a)))) (q (q (q (w 0x16c307434b8132 0x3ac48580f1018e 0x89404c834b0d2e 0x22c3878589044e) (w 0x2552045c62d0d62 0xabc307804d809a 0x40c08380f3004a 0x68420780af0792)) (q (w 0x9604582650b2a 0x34407580a10e59 0x1cc01286f90876 0x17e40af40258e02) (w 0x16dc1d7876a80e7 0x57e474870a8117 0xf2a157c4af0921 0xed43748551081e))) (q (q (w 0xb8a1a5c701015a 0x148a171c5c10576 0x7d432485bd0766 0xece00e84d309aa) (w 0xb5c024888502bd 0x1b3434b83b301e2 0x1ac436182270132 0xece264851e82bf)) (q (w 0x7426984d50b7a 0x1c3c137844102be 0x176435886cd0116 0x1c0401287110696) (w 0x94388870105c6 0x22c0b386f88117 0x9638080250e22 0x7426984d504bd)))))) (q (q (q (q (q (w 0x96012849b0e02 0x85c25d82230d75 0x45c324408b819e 0x941ca83b108b6) (w 0x57c045852082bf 0x10a400e84d309aa 0x114c2e9854b004a 0xb3401f80250e22)) (q (w 0x59e0af85228117 0x7426984d50116 0x146401287110852 0x22e01287110852) (w 0x742d182850ea5 0x1c44214808b0d9a 0x57c290408b804a 0x97e16882248447))) (q (q (w 0x9b4374885310d5 0x138a171c0250836 0x21e417182dd03e2 0xd8c43f82a104be) (w 0x1c2441d81310c9e 0x1484257870b0976 0x135400e842902be 0xfc386802509a6)) (q (w 0x160c01284290b46 0x1a5c04586b10e22 0x7c42e9816683e3 0x114c00e84d309aa) (w 0xfc01287110852 0x13241114167859a 0x7c600e84d309aa 0x1c440b380250852)))) (q (q (q (w 0x158c490875482cf 0x9244d7803d02de 0x69415980cf022a 0x12dc2e7422386a2) (w 0x4c409587090236 0x133411382250036 0x46c0ab888a84bf 0x6c098812b0e16)) (q (w 0x1334113822504be 0x97e15282a30237 0x1f41c989050925 0x135425785210762) (w 0x742698351034a 0x8a413a86e885c7 0x1c2409784bb1392 0xc5c3c5888b0bc2))) (q (q (w 0x1eec08a427582ae 0x1c2c27d82e306fe 0xd44229845104ea 0x19a421483d106aa) (w 0x180c31b8601004a 0x1c3c13985df0c0e 0x7413282eb0b8e 0x97c0b386cd052e)) (q (w 0xa94266808b0d62 0x1b0c2d187110546 0xd4422984510446 0x1c4421483d106aa) (w 0x1a5c0b386cd004a 0x24ac4e181528117 0x16241f783f70dd2 0xbb413285c70e1e))))) (q (q (q (q (w 0xacc012801d05ca 0xa5c05f865c82a7 0x148411f82430762 0x1943bb84c9029e) (w 0x74269835109aa 0x114c22881530d86 0x941e8835506a2 0x22e0b386cd0116)) (q (w 0x14820a9c5471395 0x134c26a815f0932 0x9bc0128605003a 0x17b434b85b50e1e) (w 0x22c42886b10b36 0x181436681f10d9a 0x166c2f685bf004a 0x232c38541678116))) (q (q (w 0x97e29a855b046e 0x22c2da829101c1 0x14a412f40e18d62 0x97e0b386c30116) (w 0x134c26a815f10e5 0x26e40c64275803a 0x19d40d0814f047a 0x11d20c6c4d70352)) (q (w 0x18040968709094a 0x30c09480170bc2 0x222c121817b02fe 0x135c26984cd031a) (w 0x1b0c14e82990116 0x5c025418d82ce 0xc5c474888b02f6 0x15440c6870b02ae)))) (q (q (q (w 0x45c16983b50dd2 0x12e01281670d86 0xf4c0c6c0610fa5 0xfcc324861906ee) (w 0x116422d835d03ea 0x133402582dd1136 0x9405681670d86 0x5c0db89688097)) (q (w 0x1154474817b0b16 0xa6401284cd05a6 0x22143858157053a 0xd7c2c541a18842) (w 0x226c30c83f908ba 0x55c18b888b0342 0x109c21188850e16 0x1b0c266804b0842))) (q (q (w 0x912025c02502ce 0x9d43858157031a 0xb5c0fa8649015a 0x1a5c0b386c30096) (w 0x1c3c22a8588831b 0x63401282d901c2 0x1a5c070870f0096 0x184043404b8d62)) (q (w 0x40c1cb81090c92 0xd741f783f30dd6 0x16c41ca842108b2 0xb3c168825f1166) (w 0x135426c8297053a 0x1b0c045801d099a 0x99401280ad02ce 0xcf20c6c27104d2)))))))) (q (q (q (q (q (q (q (w 0x23a4445817b002e 0xb5413a870b02ae 0x940b386c3022e 0x1c2a00bc697031a) (w 0xfcc375827510f2 0xb6c22c835d03da 0x9a401284cd002e 0x5e34b818d04e2)) (q (w 0x7426984d51101 0x68416f870a8343 0x59c36181170c92 0x1c3c34b818d004a) (w 0x142415485208353 0x1bac1fc845d072a 0x108c0d482db03da 0x9c40c68017084e))) (q (q (w 0x133426a804b04d2 0x94358801d09a6 0x5e34b80e10e1e 0x134c26a85b50765) (w 0x12c40b8404b803a 0x183c09f819b0322 0x17c49d807f019a 0x69408b864900ff)) (q (w 0x1fa070c025003a 0x82203fc01d034a 0xa64375417187f2 0xb7416c81cd03e6) (w 0x6360b386c3099a 0x9c430181ef114d 0x5c41a2818d04d2 0x19240f884270846)))) (q (q (q (w 0x1c3c05680e100fe 0x133436680170096 0x59c361808b004a 0x7448740178d62) (w 0x5e04580170097 0xb5c14c829d0235 0x1fe00b81670d86 0x222c12180c30bb5)) (q (w 0x8fc14c85fc81c3 0x4ac0f6817501c2 0x1334112807f025e 0x238400b81670d86) (w 0x1fe00b86970d9a 0x217428f82650931 0x7426984d50b7e 0x38604580170d2e))) (q (q (w 0x169c08dc5290b21 0x994137870f0b6a 0x1fe070807e8257 0x12c36640e183e2) (w 0x1622025c08b01c2 0x9426686eb07f2 0x26cc22a82dc81c3 0x16d438780e1035e)) (q (w 0xa5c14c829d0b5a 0x386012842109aa 0x30c060858d03ed 0x9040e581af022e) (w 0x38416b82d9047e 0x22c11382250036 0x5cc00b81670d86 0x12c211842700fe))))) (q (q (q (q (w 0x1b3409580250d9a 0x22c26984d509b2 0x5e0258421002e 0x1fe0e881d50905) (w 0x108400b82bb1221 0x5e26a808b0096 0xe402b80a70c1d 0x45c05680e70c92)) (q (w 0x1d8c3874039804a 0xa5c01c82d88097 0x35c10b8239049e 0x15e00b86f90aca) (w 0x174a045c0b301d9 0x134c26a851f02a6 0x94229803f003a 0x1ac409887090976))) (q (q (w 0x894366869700ae 0x234436680570d62 0x1be42b284d509b2 0x3b2060c297002e) (w 0x183c04c80c380b6 0x92410f8163044e 0x159406b80c1049a 0x15c35880170df2)) (q (w 0x16a2060c6cd052e 0x192400b86f901ae 0x30401282d9022e 0x15e36680570d62) (w 0x2b432480d10ef1 0x15401282d9022e 0x15c36180170df2 0x5d411240c18d9a)))) (q (q (q (w 0x1ac4070c2d7047e 0x5c37c80550182 0x30636680570d86 0x3b606280030bdd) (w 0x894017808d0036 0x1ac41138241047e 0x45c324805f032e 0x1be402a802505b2)) (q (w 0x1b0c0608697002e 0xb9200dc6cd00ae 0x183a017c01d050a 0x14c02e807d0fbe) (w 0xd440d2877901d2 0x89c0688099052e 0x6c14b802f0d62 0x258200dc0170df2))) (q (q (w 0xbe00b86f901a2 0xbc3588953044d 0x2fc06b89c4805f 0x6c00b86f9005e) (w 0xfdc056804a8037 0x1ba4127803908b2 0x35c2b2814d042e 0x1584402402f804a)) (q (w 0x13540a781570e16 0xfdc13b403989ae 0xb6c22c81b103da 0x12e34b8025099a) (w 0x15e01281170f25 0x116402583ef0129 0x9401c887500ae 0xbc36180550d2e)))))) (q (q (q (q (q (w 0x5c37c86b1015a 0x5c37c80d10036 0x4fc49a8930805f 0x5c37c80ad045e) (w 0x1ac4017801b04ca 0x1c2c02a82de805f 0x183c44687370d86 0x12e34b80ab0142)) (q (w 0x4c4327887910d5 0x151c39b87090e16 0xd741f783f10b2e 0x134c26c805708b2) (w 0x9b413280170df2 0x106c374826f0e1e 0x1c3401780250036 0x5c37c804b007e))) (q (q (w 0x5c37c80d10d2e 0x13240ca404b8d9a 0x8fc114814f0252 0x7444686c300aa) (w 0x28430780510d9a 0x5c37c80990156 0x12c366802f1262 0x1b0c02a8240805f)) (q (w 0x1b3401780bf01ae 0x1c42017c0170df2 0xb9414b82b50b46 0xbc00d8265003a) (w 0x99400e87528097 0xe411f802f0036 0x12c36180170df2 0x5609880148097)))) (q (q (q (w 0x12e4c7804b0d2d 0x99400e87530481 0x1b0c05f802f0036 0x5c37c804b01ae) (w 0x1be401c823e8037 0x1be402a802f802e 0x1744034039802e 0x267446683d90c1e)) (q (w 0x108400b86f90cea 0x2ac02c404b8036 0x16608b894080af 0x1b3402580390d85) (w 0xa5c01740398d2e 0x12e2108222805f 0x23601c801d05c9 0x99414687990e1d))) (q (q (w 0x9434b802f011a 0x6c01c804b0d86 0x14a44c483cc805f 0xbc37483d907b6) (w 0x6c00b86f90842 0x263c01786e9015e 0x5e00b86f901a2 0x108430288850d85)) (q (w 0x45c0fa82db02be 0x68444186490df2 0x1a5c250870b0a42 0x7426b84d309aa) (w 0xfc38680170936 0x284498401b804a 0x1940cd81430c1e 0x2164385849d0e12))))) (q (q (q (q (w 0x5c24d801d0db6 0xbe00d803f0e1a 0x15c114805111a5 0x5c24d801d0132) (w 0x15411f814f1262 0x1b0c4dd87c30d62 0x61a017c01b005e 0x16fc387871107ee)) (q (w 0x148428f83950b8e 0x126c00e84d309aa 0x1be4012c025002e 0x1c2a017c02f0d9a) (w 0x135c26a84a11106 0x5c24d803f0e1a 0xe44c786968073 0x94366402f805e))) (q (q (w 0x1274384401b8036 0x1b6c4e1870b0286 0x5c24d803f0e1a 0x9412186c2804b) (w 0x740cc819b029e 0xbc05f80170936 0x6e00d80650036 0xbc00d80d10df1)) (q (w 0x1c2c25185d48037 0x1c3400d86e9026a 0x9600b849b007e 0x743ae81890fb1) (w 0xfc38681350e16 0x9434b80170936 0x16b200bc01b0dd2 0x137c2c3401b8b7a)))) (q (q (q (w 0x9614f85a0803b 0xbe44b8289109d 0xce200ec2710039 0xfe2578039875e) (w 0x12e05682850045 0x15627284bb0a4d 0x125202bc2b50499 0x95c2d1408d82d6)) (q (w 0x13f423489a2812b 0x157c02b40c1894a 0x4ae2a3883e80af 0x254a097c4150e89) (w 0x48c1254135819e 0x1240bf414d824a 0x11a427e89be8093 0x55c24341538ab6))) (q (q (w 0x58e2e286a882bf 0x11ca01ec03d03bd 0x1c7c2a38469094a 0x6aa0b3c6ab0d5a) (w 0x5c3914175802e 0x62600b863e82ff 0xa020c6c0170f49 0x5c13f4197802e)) (q (w 0x69600b82788343 0x20420d4c01704f5 0x5c14541ab802e 0x2600b80088363) (w 0x42006c0170019 0x5c3684011802e 0x72e00b8842836f 0x7f20efc0171155))))))) (q (q (q (q (q (q (w 0x5c3f641ed802e 0x7ce00b825083e3 0x1e720fbc01711ed 0x5c44941fd802e) (w 0x88e00b899a8413 0x25320e2c0170389 0x5c41a423d802e 0x92e00b89a6848b)) (q (w 0x18e200bc017057d 0x153c1b84251818e 0x9d6004865a84bf 0x924126803d0229) (w 0xf610b80cf0566 0x191213cc29d0c01 0x177c431427b9046 0x24008864484ff))) (q (q (w 0x1aa40b1812e8503 0xa2e00886388513 0x24008800d0ca9 0x4400682748553) (w 0x2c091827a857f 0x9ee0078125000e 0x16aa00bc2c7002d 0x33c16387310a72)) (q (w 0x4431242cf8abe 0xb240ba42d18012 0x24006828a85a7 0x99c13686008517) (w 0x494090823485ab 0x284055865885c7 0x7ec1038174862f 0x1b407a8174867b)))) (q (q (q (w 0x40e0cb81070206 0xb0e16182bd02e9 0x98a1a5c4c9067d 0x28407543518a5e) (w 0xd7e27a848086ab 0x196a0e2c0f30389 0x1324292436381e6 0x9b42fd437f875e)) (q (w 0xb4600682d08727 0x5d2140c00d0501 0x12c436242ab8556 0x142a1d9c7970a76) (w 0x5840ba43d38252 0x71606381c482c3 0xba4177820302fd 0xaae15882aa8407))) (q (q (w 0x117a0e2c00f0389 0x17440fe43e38b8a 0xff6107818c83fb 0xbaa1d9c7610765) (w 0xc0c19d42eb83e2 0x6e413f43a5874a 0x13ca228c1d50837 0x14042484455827a)) (q (w 0x5d43d187fc88bf 0x126625e819a890f 0x191225bc5c511e1 0x131c40544cd818e) (w 0x13561a3894e89a7 0x257a26bc4cb0e75 0x4ec0ba44d98aaa 0x684119822f0432))))) (q (q (q (q (w 0x13ce063865a89c7 0x1a8227dc4df1235 0x25f432d4501851a 0x1cfc35b45098f06) (w 0x139c18084768a17 0x100420882be8a33 0x162e217873e8a47 0xcaa128c0cd04a1)) (q (w 0x163619f83430706 0x130c0a1830908ed 0x92e161824a8987 0x18ea266c0cd0999) (w 0xbca2c8c0cd018e 0x53c12145958ff6 0x16ae13287528b53 0x1ec228dc51b09c1))) (q (q (w 0xe9c29345b78582 0x48409181928b9f 0x8a413681388327 0x7e40ba45d3844e) (w 0x13b40ba41f9840a 0x9e614c8278840b 0x41222fc45f02e9 0x7ac02445d581e6)) (q (w 0x4c423745d981ce 0x178627f849288df 0x11e22f2c5af0d51 0x9122f6c3090292) (w 0x15e40f88301070e 0x1f3c29b847508e6 0x9162728547104a 0x1a0a1c3c0650ecd)))) (q (q (q (w 0x6222f7c6ab0946 0x19320c4c2ab0192 0x12ec12242ab870e 0x1561d78054848b) (w 0x17822fcc7cf03e1 0xc043c8431d863a 0x13f427f885a8bc3 0x181621a80088bf7)) (q (w 0x3e629580f907d9 0xafa237c49f08dd 0x6ec23a4607873e 0xa5c3c241bb9352) (w 0xb0616082d28c1f 0xb42169c4a5123d 0x1bc1b9462d888e 0x13c4180841d0752))) (q (q (w 0x60e0eb81828753 0x2da0ebc0af133d 0x33c26640b7842e 0x146625d8518899b) (w 0xa4a18ec4af0639 0x153c2f6449f893e 0x1562e280548bdb 0x59a31bc5631139)) (q (w 0x68424341678b06 0x18fe2df8676890f 0x622271c2e309c5 0xaec0174189801e) (w 0x71605081c4805f 0x812017c5bf005d 0x65c2c982b90af6 0xe7c28385248b27)))))) (q (q (q (q (q (w 0x192614b82de8a0f 0x33c4ba831701d5 0x79e0f281e6862f 0x94e298853904a5) (w 0x44a32ec4bb0e65 0x4413a467581ee 0x6de21e8433036e 0x1c1c348849d0d25)) (q (w 0x19de1ce895c84eb 0x1a5e355849d0d59 0xb740f587a70a4d 0x138e05684e28d63) (w 0x1b0e335849d0cdd 0x49c34084fd1065 0x33427946c58246 0x15e62bc858e89e7))) (q (q (w 0x163e202841705a1 0x1b360928123049d 0x1db2368c0790229 0x5d236dc4690952) (w 0x2a432d41d983b2 0x9f613e81f08dd3 0x10162028417057d 0x20a04fc5eb013d)) (q (w 0x5bc124408380ea 0x17ae0328776882f 0x1be6237880f0d45 0x52380c2bb126d) (w 0x4c4443801582ae 0x1c2610081748e0f 0xcea148c2910a01 0x1841a1450180c2)))) (q (q (q (w 0x8c611886508e17 0x17aa386c0af0791 0x2cc32d470f8246 0x1b5603286d48e23) (w 0x1c7e25e830512b5 0x20941f782650d61 0x13942bb897b0b6a 0x1ada391c6b70d63)) (q (w 0x9da395c69f1296 0xa8c2d1427782ee 0x1cc606b87368e5b 0x18dc247879f02e9) (w 0x202429b857d0afe 0xad42df84fd03ee 0x22e02e808a8afb 0xf6a2bfc4a10901))) (q (q (w 0x18de06b85650842 0x1692399c1170efd 0x5440aa473b8842 0x5562e5870282a3) (w 0xd423a9c4c711fd 0x1140b643518a56 0x98a022c491091e 0x2082131c5310a6a)) (q (w 0x1004394475583ba 0x1ca61da86a68803 0xed42f8475d8d4a 0xed431545f18df6) (w 0xf8a3b1c7db0ec3 0x211c33243e3886e 0x1bec25186f28ecf 0xed44cc476b8d1a))))) (q (q (q (q (w 0xeac15f4777913e 0x1c8629487208757 0xf5a200c4310801 0x10ec41c477f8a52) (w 0x1e1e29883dc8f0b 0x1c86275872107b9 0xbc23c8c4070e25 0x26923c9c0e501ba)) (q (w 0x190a161c5650586 0x23bc1ed479580c2 0x21c440f45318a62 0x21b416d47978b12) (w 0x93c0b581d68f3b 0x1564401479f8ab2 0x1e7e067879f0a5e 0x5d43d1825b0911))) (q (q (w 0xb1417682e9037a 0x1e7c426425b856a 0x122627a8668858b 0x1bba3cfc21d03e1) (w 0x1dec2108429059e 0x3fc0b7477b8852 0x14bc126824f03ba 0x15642e584d30e96)) (q (w 0x1f1440b86ee81ff 0x13143a485730b76 0x33c07f86e70ef6 0x15b43f540ff858a) (w 0x3fc37282c50ab2 0x9bc35140ff82ca 0x776210859e82cb 0xb161a383671325)))) (q (q (q (w 0xd9e09181270929 0x134e3328561063e 0x15b62248443057d 0x1f6c3ae4749848e) (w 0x64e10781928e97 0x186e30d80310485 0x1dee09381231061 0x48409285450f5d)) (q (w 0x1e8e2dd87408f43 0x1b323bac7750c89 0x59433e46cd899a 0x1d041c385c30c4a) (w 0x13140058007001e 0x19e43d0865b0c6a 0x59600780070016 0x136c27288df0cf9))) (q (w 0x19ac2a084b908ea 0x18d4093812102ca 0x2c33c87a10cb6 0x8da0b2c00f000e) (w 0x9bc32887570aa2 0x18ac090812504ca 0xe1e005800f000e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,657604719426961424),(10,32040371606481295364235305),(11,9408663730893022838934),(13,1148548761964495038),(14,68726255263789),(16,13221675141),(17,8412706192895818137748),(18,69826370871351),(23,1148553159809441954),(24,57181517045767),(28,127558449938628),(30,999905232430735528),(31,127008694124740),(33,1035945575865442471),(34,609138438975003871658447847592),(35,387322213545590788),(36,617050326775963686),(37,1026941674273022120),(38,9933299847),(42,139103590686896),(43,1148524020133937302),(44,436884902143926289),(57,15089679871965743341574),(63,57181517373487),(64,999914026577346708),(65,936828446482432135),(69,14295416965),(70,74357498236005667501957255),(74,69825297096763),(79,1747442836317552644),(83,14429888659),(91,125906363785349),(94,959366238378991749),(96,140203236565190),(97,92918800089221),(98,1252047979570192402),(112,2398355985748178935849),(118,3173119234092717621252),(124,1103503969262198971),(127,136903426236500),(129,9335043388883439091857),(141,9445872513900546457788),(142,936844941103079560),(143,17114800359),(149,1139536614974324900),(151,17181941985),(153,468429892288323589),(154,1499157),(156,10773348923201055662084),(165,810742502202318980),(166,135252682399907),(168,262460819782225059435908317188),(169,140203236565158),(170,1157563659410440288),(172,9408979023552426025150),(173,56629211357231),(175,4058752127206894788649),(176,6863013048721104756898),(177,1157564204535513140),(178,12886237304),(179,9334935305786890158132),(182,819750800968704134),(183,1035923583082487942),(184,563003284902903825),(186,102266259734690),(187,57181383139373),(188,140204444541154),(191,106115691282594),(193,126455716831369),(194,117110941851817),(195,572010485164728400),(196,1040437629076996243),(197,127557309087889),(198,140750441808034),(199,16711852228),(201,127556302217379),(203,139100905914530),(206,38085074315869460290191404),(207,9003038032051945513128),(208,103915996954786),(210,869298644079460514),(212,106115557081250),(213,140750441906338),(216,1139516821281816738),(219,9408852910117267865652),(221,604186074354943536044875063464),(223,68916630846258663591673988),(224,131401304367238),(226,14899970195),(229,9408947493955041632418),(231,1648378493358686257),(235,10000318548),(236,860289795288826018),(238,14966317166),(239,9408947485158948569250),(241,122060220211335),(243,131406539120790),(246,1153027619626958993),(248,106115355779234),(249,140200686035106),(251,1148544911525945506),(252,837766848812695697),(254,123708011634850),(257,1153027620096778402),(258,1139541010336301218),(260,8043748802220791185540),(266,69825901371471),(273,1148517422661386385),(278,1824016129040433228),(279,103366241058964),(280,134153036390452),(284,1107989974220185750),(286,869298093988085922),(290,9445872502352050094242),(291,1148544913472413864),(292,104465886920854),(293,9187302802008508219542),(296,138548599619708),(297,1130507972356915350),(301,77380661344279578776363170),(303,125907034874034),(305,135802438254779),(314,1035953269896061033),(315,307041170114371760281061064750),(316,14905446628856175190060),(317,140200685887542),(318,1139516821281841314),(319,32038895677780574549164076),(320,981897982156128310),(324,139100301295668),(325,1135026966690889852),(327,141303955308668),(328,139100905013300),(329,468429891147571241),(340,1035947774888738918),(341,15570591784),(343,1108016365720846502),(348,1153060608667254972),(351,981897982156111924),(352,140200551743650),(353,968374537145385122),(354,628944875140655633598753669294),(359,140754602934455),(360,981897982156013608),(361,1099008066954502308),(362,14905446628856040955950),(367,56629010030633),(369,134152566628500),(373,9445602264933595562146),(376,887298196832829572),(377,896305396087570564),(378,124804368744580),(381,139102986608788),(391,8560320698775009263749),(392,1026937276964839556),(394,468430991397412871),(395,15033884768),(396,1468220762757849127),(398,15503843494),(403,122060220784775),(405,1035945575865442438),(411,16510599383),(414,102266461036706),(418,1837526928123871308),(420,923326993851793540),(421,108864805871752),(422,932334193106534532),(424,134702926627003),(425,986377388634980484),(426,1228947),(427,119860593524899),(430,53332622811168),(431,131398619684934),(433,810733154071511092),(435,1108013067185733795),(437,1153052362061488304),(438,134154714456212),(440,134153372082354),(447,1153052361591488681),(451,734155464375803965),(452,1071984270166909094),(453,1144045712428294318),(457,55529699713069),(461,2150158271677774314968939657306158),(466,1013422629388877957),(468,139103590523025),(469,8302016732800855998516),(473,8523220013705227059332),(478,14899929286),(479,213861253431317),(481,9076766462650871070886),(489,130303201706085),(497,1139534415548571855),(509,68725181653069),(510,140750441750690),(512,1153060607929049303),(514,9335047913926496256052),(518,139103322153156),(523,69520245214843587771154566),(525,32947139582506186584784942),(552,274855635860936928313903366196),(554,9335097462319832473769),(559,609136625549358421578226122914),(567,486445391383273513),(571,1062977070777794724),(574,1144045712428351662),(579,1148517422460141730),(580,131400163139671),(581,140203236565207),(585,1071984270166769830),(587,125906229469331),(588,1031421083033829512),(591,463926291520200745),(595,16711999717),(597,1040457422433869993),(601,16980582631),(603,1139548160047980764),(607,16711983287),(608,77682671420237203461447816),(609,129757741392005),(614,10134519862),(617,127558852304982),(618,8560316187478397616260),(619,16980582569),(620,136905574113449),(624,1639370194458083372),(625,134152566718633),(633,98966181019700),(637,21104030004188964766253810777286197294),(640,114362498449553),(643,1153049061848645807),(644,98965174403124),(645,9371756689058787942452),(651,1035946124077580456),(652,15369609380),(653,32947139744644019507281964),(657,9335065932723052249140),(664,1130521714037350462),(691,14295687315),(693,17114800372),(694,9408843898519966613556),(695,16980582583),(697,17181909224),(698,1652879343401680972),(700,9445872510601273245915),(702,77078097843478995083387042),(703,544996034964144169),(704,9076897086833690108082),(709,572004986733994039),(710,8560325195776425787526),(711,9335047913926496157736),(712,139648111247486),(713,9445872510600199127202),(714,74356280534697629862477956),(716,1013432525396541492),(724,11207630870),(725,106114683756605),(726,1153061708313116862),(727,2040033),(731,140202632241302),(743,1153051262549860528),(745,88255274473445787185610756),(746,120958896726156),(747,136902151225532),(748,6530823023408126959654),(749,218254266122244),(750,9187541525778134745284),(751,1751958533056086060),(752,9335151507164830122189),(753,3318039),(754,136901278040116),(755,15905824860),(756,1008926177124515936),(757,12953395366),(758,1044961022799421573),(759,8412526037911579992116),(760,1139547061610004600),(761,3350807),(763,3252517),(764,77380587539267994372153506),(765,1076487319165960318),(766,1783483730447679532),(767,1769972933713313868),(768,1819512527466643500),(769,1842030525603495980),(770,1013432525530955909),(771,981899631423553588),(772,1026918033095172228),(773,118211393142934),(775,136901480038463),(776,3318085),(779,1806001730732277836),(780,1824016129241759820),(781,2150192940648224576927375594668036),(782,1801489334743498770),(783,127008962699430),(784,80273342496875),(785,15503966423),(786,756685010740740136),(787,1026900988382969956),(788,8560329705974398263431),(789,954843394345042004),(790,9408843893572164190248),(791,32947139744651717431099436),(793,1148557009711120606),(794,864771401797632064),(795,14429904991),(796,1134987379439861884),(797,1143994578694602878),(798,963850593599782998),(799,140200686051497),(802,819735405523927094),(804,105010273116201),(805,11342610565),(807,544994935452770340),(809,16980222145),(810,1035908187637710950),(811,99515802632276),(812,1008886589873487968),(813,810728206269186100),(814,1139544861513105604),(815,12147933320),(817,574474002033395896488501248134),(820,69826371133527),(822,544992186539229222),(824,1892567),(826,122060489080982),(827,15101296847),(829,1153061707910340784),(831,16711999701),(836,15369674900),(843,8486529193585601749044),(849,55529364168745),(856,77078356097894921062064160),(860,1121523314164293729),(861,9003038028203050582164),(865,1035953269560516713),(866,127558852305022),(870,1107986124586909750),(872,999912929481638033),(873,959359089606967336),(874,13960265897),(875,544996034964398118),(876,824257697989820468),(877,127008962683044),(878,103908211294240),(879,1116972980930379896),(880,90716689440836),(881,752191854459879465),(884,7859123705255805616180),(885,32039854985043497118449708),(892,633901773896676297839133237289),(896,140754602811585),(898,544992186538844167),(899,3837386693622234521641),(900,837766849014022289),(901,127557309071505),(902,14765695172),(903,12953395363),(904,7859123705256610938932),(905,17114562779),(906,140202632470678),(907,2089175),(908,10134519894),(909,123709488226454),(910,14832083004),(911,125908377272489),(912,77380587498747693494747286),(913,5132024103119745602017147184644128),(914,140204712829121),(915,14765695157),(916,117659824463924),(917,76773504971073047950270516),(918,69825297080375),(919,17181909161),(920,15503909047),(921,436884902009708561),(922,9187550532977523703905),(923,15503909014),(924,16980287693),(925,122604070223934),(926,15101255815),(927,69825297129527),(929,14295867540),(930,17181712604),(931,136905774579798),(932,77077544364580745852026932),(933,139102583685172),(934,136905708437673),(935,1153027620231151785),(936,17114341545),(937,17114800297),(938,140750441799847),(939,9999908916),(940,1098981675453816980),(941,8560316187477793636484),(942,117661972725812),(943,140754468577468),(944,954843394345042007),(945,1139490979067232343),(946,855784546259771542),(947,12282257494),(948,123709488152726),(949,9150611998933997396054),(950,1044961022799683748),(951,8560158544446727987336),(952,140750441922729),(953,8523251546600273920150),(954,7932834118707711082550),(955,981902380739707084),(956,10067542161),(957,1071983719337214115),(958,69823350890534),(959,134705074331846),(960,68725651284021),(961,133),(962,17181712599),(963,138003139313814),(964,77078097870495644843958422),(965,463926290647785513),(966,436899746759057425),(967,16980336855),(968,17114554581),(969,7932987261437885997188),(970,98965240840208),(971,309517049750171132812985901102),(972,68725986992188),(973,91817744277559),(974,2398355982998862823446),(975,869295345410384034),(977,2089209),(981,563003285440045109),(982,118210453495989),(984,122058542899350),(985,68725651382341),(986,69825498669118),(987,1098981675453816996),(988,12818833518),(991,122602056810528),(992,9445881522749001547966),(995,936845491127328910),(996,9371909852130196578344),(998,114358941237381),(1000,38387490413869084560539692),(1002,136905708339413),(1003,138552828133500),(1004,1384596),(1005,2072789),(1006,120960977436820),(1008,495453140528062505),(1009,136905708339381),(1010,116560312852532),(1011,123709823836368),(1012,127557309071493),(1015,140750441865391),(1016,68726255427661),(1017,990895283725566097),(1019,118210789040275),(1020,2072825),(1023,127558449922184),(1024,17181909223),(1025,136905708437735),(1027,896305396356022406),(1028,9445881521099197178046),(1029,16712007905),(1030,140752589652173),(1033,17181712591),(1034,74357424264358147099336872),(1036,1228933),(1037,135),(1038,16711999713),(1041,1148524020133937318),(1042,1153060609606852796),(1044,14295793845),(1045,77681158625073231324913800),(1046,9445881518900173889726),(1047,15053020599040051159118),(1051,1040432131183132807),(1054,1040435979809628310),(1056,1148524020133961878),(1058,2040001),(1059,14429905059),(1060,74357424264358147300638888),(1061,1098995416999993477),(1065,572010485097603104),(1066,1148557008100319422),(1067,468430990793433129),(1071,106115490046128),(1072,14899929223),(1074,69825296998447),(1075,1107986125593845895),(1076,14430027959),(1079,563007134804648013),(1083,262473817100029646078455365636),(1084,468430992605569056),(1085,9445881521099733917886),(1086,8523702366),(1087,69825297129531),(1092,14295728309),(1094,14429905031),(1095,135252212596902),(1096,113811265822860),(1098,68725651415117),(1100,33551602663459632861003820),(1104,1153027620096893104),(1105,2576128491365168170659189591752748),(1106,12684599388),(1108,562985691509088288),(1110,463926292258414633),(1111,1153061707843215536),(1112,127008023117960),(1115,14942434715138039472204),(1116,1130537659036631188),(1117,1108007568552812567),(1118,134153372082339),(1119,127008492937366),(1120,69823350890518),(1121,127555161366694),(1123,127557309087877),(1127,114360954527884),(1130,56628539998215),(1131,57181517520975),(1132,292766964148076561),(1133,140202431144134),(1134,1148553160413692102),(1135,68726725025845),(1137,8191282194922742087814),(1138,136903493451924),(1139,756685010942066728),(1141,1482885),(1142,92369111253032),(1145,1153060608197492955),(1146,756689958543065128),(1148,9445777926760882086064),(1150,135254830145719),(1155,16980582615),(1156,1157564203729944616),(1157,1212551),(1158,1761428),(1161,936845491127328904),(1162,959370086871089300),(1163,9003056068993060610221),(1164,92368977051688),(1166,136901480038575),(1168,10067517573),(1170,1035925232349929606),(1171,314468809833471633321831620652),(1172,56628540153878),(1173,14765695109),(1174,15101313244),(1176,11342626964),(1177,1212549),(1180,571992890830938160),(1182,571992890830938144),(1183,1044928033423761544),(1185,1121499673456427156),(1186,9187519004480523124904),(1187,1745046),(1188,572013781887410217),(1189,572010484829003831),(1192,10067542151),(1195,140754602959063),(1196,125908847075476),(1200,1482902),(1201,10133946423),(1202,125909249728676),(1203,936861434247258248),(1205,125908511531215),(1206,15369674933),(1209,1228935),(1210,1499271),(1212,7932955736241568268438),(1213,140204712960220),(1215,117110136520868),(1217,136905708183721),(1221,1031424932129833108),(1222,136901010202788),(1223,1384598),(1226,562985691710398496),(1227,8744801651410431770822),(1232,1044931881915957381),(1237,1212563),(1240,15369732309),(1241,68725651185709),(1242,122060220711095),(1243,69825498636350),(1246,9999654948),(1256,14295416979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572454,get4 s2572454 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572454 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c32284cd0ee5 0x1c5c31d4741852e 0x161c1b284fa8ee7 0x16242cf829b0542) (w 0x1b6c31386c50b42 0x134c1da862b070e 0x2c003800f095e 0x1d021b2c6730242)) (q (w 0x2c0038125001e 0xd9433744fb8246 0x3c1b286348d8b 0xd96337800b000e) (w 0x1d8c3a0c4af09a5 0x3c27a83650cfa 0xd96337800b000e 0x15d23bdc31f0ef5))) (q (q (w 0xb5c2c381cf09ba 0x10bc21686db0c4e 0xed42d1862b070e 0x13ec36286730242) (w 0x2c3b1867d0cde 0x19820e7c007001e 0x73c332442d876a 0xaba0e7c66f0ef6)) (q (w 0xd940e7863b0ab6 0x18d409381230cde 0x73e0058007001e 0x26405a82270cb5) (w 0xabe0058007001e 0x189409887270ca1 0x189c17b84710992 0x16241f789590792)))) (q (q (q (w 0x126c0058007001e 0x484092897e86cb 0xe1c1578364885f 0x1d8c33e83b50c56) (w 0x2c003800f0c6a 0xe1c38e83c8855f 0x1d8c33e86350782 0xd96003800f0016)) (q (w 0x194227dc1310555 0x11c427d857592fe 0x189c361836505ee 0x49c09081250eda) (w 0x1c00781cf08fe 0xaaa1b2c2af0016 0xd9421642ab8942 0x189c27d822a86cb))) (q (q (w 0xe1c32b876d0cb6 0xd9404c83b50c56 0x19f40938121055e 0x1c00786350ec6) (w 0x185a115c1650016 0x23c30e8003062a 0x13742c4867307ca 0xe1c11281370b0e)) (q (w 0x1c31e8775093a 0xe1c113800b001e 0xc3ed867c8007 0x1c3158635039e) (w 0x1db2001c00b001e 0xabe09381210936 0x48400189650cd5 0x1c007862b024e))))) (q (q (q (q (w 0x49431585750016 0x2c003800f0242 0xb8e17186508007 0xaaa18ac0ad0ca1) (w 0x24b433342ab8936 0x162421083ef07ee 0x1c00787730e7e 0x48411782650016)) (q (w 0x1c00786350cfa 0xc54171854b0016 0x1c007863d0c8a 0x194411580030016) (w 0x8ac31e884702ca 0xb8e005800f000e 0x48418084f108f5 0xd5a18ac547024e))) (q (q (w 0x4aa1b2c4430892 0x19aa095c1270242 0x1df4383863b12f6 0x55c005800f000e) (w 0x18d4137867d083a 0x2c00387670c8a 0xe1e0e784a1001e 0x113408a877900f9)) (q (w 0x2643be863b0e32 0x1c31e81a3044e 0x55c1a3800b001e 0x73c31283870c92) (w 0x1c3b386450c6a 0x3b21c3c00f0016 0xb2a076c09b013a 0x68c3b381a70e2e)))) (q (q (q (w 0x1c007822b0c7a 0x146436141a78016 0x168a165c47f0242 0x1a04333829f116e) (w 0x19cc3af85b50b8a 0x9bc33e82d506b2 0x19cc11383e584ca 0x2c003864502b6)) (q (w 0x19cc1f24471801e 0x574382824287cb 0x17f42fb85db0272 0x57407641398ce6) (w 0x11c414f877d08f7 0x19140018635039e 0x59411582e30ece 0x13c6007800b000e))) (q (q (w 0xa6423dc47b047d 0xe1c0b981af0272 0x26c04e83e5044a 0x18d40e7815b08e2) (w 0xb8c3b386450006 0x2c00381650456 0x17c0ca41af801e 0x19ac03e84bd0422)) (q (w 0x1c641c9844d022a 0x6bc16b82990272 0xf9411284f10c76 0x56c238809b013a) (w 0xd1c1c38173034e 0x73c0d181230242 0x191400186350c7a 0x1c0b2822b0ece)))))) (q (q (q (q (q (w 0x4e6171800f0016 0xa7c31d83650e29 0x69e0058007001e 0x69c001847b044d) (w 0x1d9c32281390e32 0x73c115863d05c6 0x1c007863502ca 0x171420041af8016)) (q (w 0xe1e20a83e306ae 0x9bc33e878f06ad 0x18f409c82e3035e 0x1c00786350456) (w 0x21dc2e943938016 0x57406280ed0002 0xb542f182df047e 0x180c41785fd0bee))) (q (q (w 0x56c1c983750ce6 0xe1c33381cf0c8a 0x9b43b3826f0cfa 0x4e417181af04ce) (w 0x59411580030c7a 0x2c003800f0c6a 0x438c81a68003 0x18f43b386450272)) (q (w 0x1c00786350456 0xe341ec40018016 0xe14b844b022a 0xc1ab84450ce9) (w 0x1fc3754003852e 0x95c0da8673076e 0x19aa076c2270452 0x24c431280150a32)))) (q (q (q (w 0xd6416580ed0132 0x18f433981210006 0x1c38c800b001e 0x5610982e48007) (w 0x26400a8265044d 0x1f2076c00101d6 0x2c08781130896 0x3ec2eb407d8346)) (q (w 0x19e407580ed00fa 0x18f400082970006 0x1c38c800b001e 0x238c1c681108007) (w 0x263c326407d87b2 0x1c07dc71901db 0x1b0a001c00305be 0x2592088c47f055e))) (q (q (w 0x18aa093c1270242 0x3c38c8003128e 0x75a001c00b000e 0x1f6432641398016) (w 0xf04121813902ae 0xc2168947017e 0x56e2e6872e8007 0x1c1c0aec70f0c99)) (q (w 0x1c00786890c4e 0x4e408880010016 0x2c003800f0c56 0x102c1ce83568223) (w 0x4e6231846507fe 0xd5c0b2c40b1019 0x170409c843d0866 0x2c36686448273))))) (q (q (q (q (w 0xf320d1c007001e 0x189424f82f703ae 0x2c00780070c56 0xed40d185290e1e) (w 0x1c32288470cca 0x68e000800b001e 0x18ac0d181270cd5 0x19144238665076a)) (q (w 0x68e005800f000e 0x191415984cd0491 0x2c003800f0006 0x1c62001c0010246) (w 0x4844bf8661076a 0x19444b08007024a 0x8c2001c003034f 0x6be32882870a96))) (q (q (w 0xa0dac8450cf1 0x1c5c31e41cf842a 0x19444bf8661076a 0x73c31d8121024a) (w 0x496003800b001e 0xdec1bb815f02b9 0x408883f708ae 0x3ea088c2ab0006)) (q (w 0xe04213837d02be 0x49415580030222 0x3c0e7863b04f6 0x3ee00080070016) (w 0x90416f80bf01d9 0x1c1c31340ed852e 0xd9438783150c4a 0x18f42ae80ed02b2)))) (q (q (q (w 0x49407d867d0ec6 0x73c31d827b0556 0x4003800b001e 0x199a076c001036a) (w 0x1f8207dc0ed0b5e 0x69c0d1815d09ee 0x1b7c15580010006 0x2c007800701f6)) (q (w 0xed44ab863c8007 0x18ec2e081390cc2 0x407686670006 0xe005800f000e) (w 0x3b624183190901 0x12a436d842d09a5 0x103c1e440fb8242 0x4961ff84628223))) (q (q (w 0xf7a09cc0d10ed1 0x1c641ef4159889a 0x1baa0aec3d105e6 0x68e1fc83f3084e) (w 0x69e297852910cd 0x85c42080411045 0x28c058863c836b 0x324069863c839f)) (q (w 0x8c605a89148457 0x146028805b0c79 0x68a027c04f0105 0x117422d81cd0532) (w 0x3c202dc2dd05b2 0x6cc16e401f803e 0x9ac0a841a38372 0x9e013864a82a3))))))) (q (q (q (q (q (q (w 0x7c20d9c0af0ddd 0x7c2c841cd833e 0xfa00fc1b301d6 0x2bc08841b3863e) (w 0x8fe20784608223 0x99e1fb83fb08b9 0x196a136c4ef0b9d 0x32c1ee427b80a6)) (q (w 0x82418d80088533 0xe141b482be8413 0x183c34f42ab87ce 0x1792157c73f0b46) (w 0x32c32d42cb88a6 0x1ad216fc0d505ab 0xe8c15f42e38ff2 0x1bc1d688ce862b))) (q (q (w 0xafc20e87208633 0xd963c783d90896 0x1cd21bbc3a10755 0x9fa1bec553105a) (w 0x1aca13fc2a3054a 0x14b42b842a3908a 0x2002152c5550e6a 0xeb415f43818b9a)) (q (w 0x6ac0ff81a8870f 0x22bc3a4418d831a 0x15fa1c6c65103ee 0x13d427389970626) (w 0xa8c1e0836b0a4e 0xed4353838d0d5a 0x186a1b5c3a702e6 0x12ec3558133115a)))) (q (q (q (w 0x55c357835906d6 0xe3435684a10d3e 0x5cc1da86a70d6e 0xc4c1eb436b8546) (w 0xe4e0ab855d0cda 0x13d446d831302bd 0x13a433d851f057e 0x1a7c1c986ab0976)) (q (w 0x5cc1c686ad0942 0x15742b681df0546 0x57e32883b50d4e 0x15b40af820b03bd) (w 0xed4353855d0ca2 0x1b5c28c86aa82bf 0x72c0bd84f50252 0x12840af836b03d6))) (q (q (w 0x19441c686ad02ae 0x1a9c35b855d02e6 0x57e151869f076a 0x35c126853910f5) (w 0x1adc2ae815f056a 0x23e20afc3b50d4e 0x6c42fc417b874e 0xe5c22b41cb83fe)) (q (w 0xc7c155833886d7 0x101c15f438d8c46 0x1c7c4d8896b074e 0xe3435684a10d06) (w 0xe3624d83051362 0xb7a1c9c0651161 0x111415f439d9256 0xe4c1d383850743))))) (q (q (q (q (w 0x1a5c1c9c5ef0c46 0x15b438a438d871a 0xf2608b86a08757 0x1d2c15583830779) (w 0xda420482be8707 0x50c34b43838706 0xf6c1eb82df063e 0xf8e2b288fc8287)) (q (w 0x1f21f2c0e30225 0x1a9c06888610762 0xaac1f78395030e 0xda420f83eb0d52) (w 0x14342d343e78706 0x128434184c30a2a 0xb7c18f86ad0d2e 0xaac2ae83db11b6))) (q (q (w 0xe0c1b4841f07d2 0x1a9439483e70d6e 0xffc1bb43e7875e 0x181c20383e687d3) (w 0xaac31143e786d2 0xbc1e4864287d7 0x156c20382bf0746 0x117422b84290d6e)) (q (w 0xfac35383b50d4a 0xaac1f783950ca2 0xf261d786a906d2 0x1a821f5c3e90d51) (w 0x1f4434182690bd6 0x120426e814f02ae 0x6e423986ab0cda 0x14cc2c4858509b6)))) (q (q (q (w 0xeac1ed86b70a52 0x3441f1869f07c2 0xc4c104832d0662 0xda415583ef0ca2) (w 0x1ab41f383830d6a 0xcb615583bd0792 0xc5213fc29f04fd 0x117408b86430f22)) (q (w 0x1a941b483ef072a 0xc5619686a7076a 0x16fc2d6851305d9 0x1aa418a86a10576) (w 0xed435282ab07d2 0xfaa155c32d0d4e 0x1a9415586b7030e 0xe5419686a7076a))) (q (q (w 0x179435942ab87de 0x1e3432143158556 0xc541f783950762 0xaae15582a30d42) (w 0x1caa18ac557066d 0xef2196c5530ab2 0xbfc1d043318842 0xf741c28529078e)) (q (w 0xcde155839d07b2 0x115c352840d0d51 0x1ad41b0835b05f2 0xc446a42f985ee) (w 0xd6e3c7874a8063 0x9121b4c2df0e6d 0xda20d8c5c70362 0x139416981670056)))))) (q (q (q (q (q (w 0x1d2c23f846b0a8e 0x1a5c1c9874a8057 0x9162c182e30d66 0xaac169c8f3057d) (w 0x6c40bd85270a0e 0x126c32885c70396 0xb4a1b4c24509ca 0x5ec29382ab073e)) (q (w 0xb4e12284e50936 0xe9c1cf835b057d 0x1284461868286b7 0xac23e81e10d5a) (w 0x13941ad8521069e 0x91416985b50936 0xae2c182e30d66 0x921c1c9b50e95))) (q (q (w 0x13941ad852109ea 0x16d435b869f0936 0xda4350824505a6 0x82415f838f0706) (w 0xd6c29086510056 0x126c3a5824509ca 0x169421081428057 0x1a0c1e1869f053e)) (q (w 0x11f425081e103ca 0x14cc29d846902ce 0xd1c2f085190602 0xd6c29084f50056) (w 0x126c16985b50d6e 0x914272854708d6 0x160c17186b30e96 0xafa015c3690d42)))) (q (q (q (w 0x59a0a1c4450896 0x130c18486830942 0x1acc12284e508d6 0x1ab20b3c58305c6) (w 0x1a0c0dd84a108d2 0x45c16d42d38936 0x1aa40b184008613 0xa7c391435b8e96)) (q (w 0xc2608b869f0612 0xe3c38d81e305a9 0x194410482bf0682 0x12dc28e8411075e) (w 0x1aa40b1835b075e 0xcf42bd81670936 0x9142a384e505a6 0xb8c359874b0ca2))) (q (q (w 0xb0a0b1c02b0b06 0x58c1848167843a 0x81c108833d0c86 0x1a8401581eb05a6) (w 0x9142a384e506d2 0x1acc3a586510936 0x59a015c58305c6 0x58e328833d040e)) (q (w 0x1d2c25b871b0a45 0x59c18486a882cf 0x190c2bd86a102c6 0x84419e820f05be) (w 0x13943a586510986 0x201a0b1c1eb0976 0x25e414b80590f2a 0x12140a781570d3e))))) (q (q (q (q (w 0x59c18983210d52 0x1d2c015865107ba 0x59e3a5868301a2 0x10120e5c5c70395) (w 0x78e3a589b112d6 0x14ec23481670d59 0x58c0dd85330a6e 0x1a8425d84e50a8e)) (q (w 0x165a0b1c6510396 0x59e27285470dba 0x3b401980730c29 0xde42ce84810906) (w 0xf441f7845d08b2 0x58c02a86a90056 0x1d2c25586ad02e6 0x11540b040338d3e))) (q (q (w 0x165c29b857b04a6 0x13942a386510066 0xce34f82970976 0x14dc12986e308e9) (w 0xfbc31b845880e7 0xcc341807302ce 0xa7c150869f01c6 0xb6c13286b7052e)) (q (w 0x151c3a582dd0d62 0x1aa401584bb09ca 0x822019c16300aa 0xec40c583a90f1e) (w 0x1d2c32881170c86 0x58c02a86a90976 0xe2c06881e680e7 0x11641ca84210a42)))) (q (q (q (w 0x1fa20b0c74b08ba 0x82432d83a70602 0x1944210878f038a 0x59e3a583210976) (w 0x116c43288d70735 0xfbc1fa816710fe 0x1abc18f86ad02c2 0x1ac435b88530e96)) (q (w 0x1aa403980330056 0x78c352816300aa 0x1e520b0c4e50976 0xe541cd8341072e) (w 0x21fc1ae845b10ca 0x1d2c35781610662 0x1ac435b88530066 0x15435480730976))) (q (q (w 0xce0f186a502c6 0x141c15f82ab0af1 0x171c0d8817b0a4e 0x12ec0b180330d42) (w 0xce2a3865109ca 0x156068814307b1 0xdca039c079057d 0xb72038c30300e2)) (q (w 0x21fc451839b02ee 0x116422d86b707e2 0x74c4718421089a 0x45c2408879090a) (w 0xac35787e70d52 0xc7c356831b0626 0xd6432180330d56 0x194c35087390d4a)))))))) (q (q (q (q (q (q (q (w 0x1c432d80f301b6 0x8241d384eb083a 0x1d2c19086510f1e 0x58e2ae863282c3) (w 0x1a0c0ab83e30d3d 0x171c10985250992 0x13d424281610762 0x1ab401583130902)) (q (w 0x1d2a0b3c74b063e 0x8741e1417787c6 0x8041068175057a 0x1a7a0bdc5650ca2) (w 0x1a84341894902ee 0x13d40b186b702ce 0x1ab401583130902 0x6520b3c74b063e))) (q (q (w 0x844031852107a6 0x13d40a781670992 0xc4c0158481090a 0x1aac3a5831f0d5a) (w 0x59e0b083b10066 0x84426486e10329 0x53c242417780c6 0x18c1a182f702ee)) (q (w 0xcc355802b0992 0xec418f86ad0626 0x1a7a031c74b02c2 0x5bc242815702f6) (w 0xc84189802b0402 0x5843a5831f0d5a 0x14920bbc0630d06 0x1ab4189802b06be)))) (q (q (q (w 0x5841d8874b063e 0xf843e8418b82ee 0x11b4104812d05f2 0x148426d84eb0c9e) (w 0x1adc2bf887f09ea 0x62c2e385b50d42 0xc4c015865102ee 0x1acc3a5831f0d5a)) (q (w 0xcc355858305c6 0x59c21081610762 0x59a031c0630d06 0xec44b3874b0286) (w 0x5dc031833502c2 0xae407c820480c7 0x1d7c15f84090b26 0x58c0f28651032e))) (q (q (w 0x1adc2da874b10aa 0x3e63a586b7089a 0x16414d82a104ed 0x13c1b18104825b) (w 0x994096864300de 0x65c2ea412d8d5e 0x1bc02788cf0cb6 0x1c409687330c86)) (q (w 0xe9c3558651083a 0xcc015828909d6 0x1b5407c86830b06 0x1d2a015c063074e) (w 0xac019c06300aa 0xd94068874a8057 0x1a842e380630e96 0xd1c019402b8056))))) (q (q (q (q (w 0x11240b1402b8056 0x11442cf40338a06 0x168c2c482570b0a 0x1194155846280c7) (w 0x149c2df847c80e3 0xbfc0a140f98a42 0x35419b83d90676 0x212a096c32100a6)) (q (w 0x14a41b641618166 0x1214189829900aa 0x196c35680a502ae 0x19402e87370d06) (w 0x1a7c1c680d1025a 0x15410f851680ab 0x19402e87370cb6 0xcbc4724055825a))) (q (q (w 0xf7401d865b014a 0x1acc2a1855702c2 0x1c4201dc0d100aa 0xec07480a5025a) (w 0xac35a403b81a2 0x2963ab80e680ab 0x1682096c0b90dd1 0x9c4153407f80fe)) (q (w 0x167c0ea80950dd6 0x58e30c860d0b46 0xafa0b3c5d102c9 0x1620bbc431086e) (w 0x6f40ec4059853e 0x17c49f418b84b2 0x6600c82fc832b 0x1ae185806b06e5)))) (q (q (q (w 0x6c62b183230119 0x9843ac80911079 0x11a42b1853d04ba 0x5d20ddc54f042e) (w 0x153c2348169122e 0x93a0e9c1bb001e 0x158c0e982170122 0x11d40e382368123)) (q (w 0x117c0ecc54f028e 0x3c0dd81d30122 0x3e10b84690ac6 0x18ac048c3b50c79) (w 0x1e003800b0377 0x6ec24a8041106d 0x11a42b185ed0b2a 0x1e0078007042e))) (q (q (w 0x11e401481b105e1 0x85c234814703b2 0x1992005c00f0a9e 0xc3c1784029885a) (w 0x5ac179814908f2 0x153c2348491091e 0x158c0038127001e 0x11cc28683388083)) (q (w 0x6c42f6830505e6 0x11a400381270082 0x232003c00f0a9e 0x22020c5630652) (w 0x26178830d09fe 0x17ec2cf842102b9 0x2423c81490692 0x13d400581750b02)))))) (q (q (q (q (q (w 0x1254247836702d2 0x3c2a782170ac6 0xc7c23480070082 0x1a32003c4a5000e) (w 0x2e3458009876a 0x3e1ff840b05a1 0x106a020c0cf128d 0x7542cf408d84ae)) (q (w 0x14fc2f841278b46 0x5a62df870082bb 0x8aa0d8c5570fc5 0x111418a41bb81ae) (w 0x4b605d812c83a7 0x6520ecc2b10ec9 0x157c2be4195898e 0x79615983e483c7))) (q (q (w 0x2262046c4cf0119 0xdbc16241e789a2 0x81614e879c8403 0x1b220b1c87d02c5) (w 0x82637f86bf1272 0x84e17988690c89 0x167a10ec0b1045d 0x1a2a115c37b06f2)) (q (w 0xf8a11bc69b0fb6 0x111c33a4245889a 0x49621a8124849f 0x10d421f84130515) (w 0x5541d7846708ca 0x100c1f6415588a6 0x28c31c425381ee 0x155440140b18162)))) (q (q (q (w 0x5d6036817484af 0x9662dd84fd06f9 0xcaa12ec5cd07f9 0x5841284261895e) (w 0x154405a80eb01e2 0x9de0f5849884a3 0x25ca144c52b1171 0xed437e828b81aa)) (q (w 0x1bf214cc2510dda 0xa6405883b5121a 0x11b2058c2510dda 0x17cc0624251893a) (w 0xedc1dc8345124e 0x1a94020869e818b 0x14c4e8865a8533 0xa6e35280a50116))) (q (q (w 0xa6c27980b31265 0x17443c240b38d4a 0x10a41f980628537 0x49e214812680c7) (w 0xa763ca828b0a11 0x16f40b281b700e1 0x6de106870882cb 0x1efa106c43b0d4d)) (q (w 0xb8c01d86a507ee 0x142a150c2cb0d52 0x15a415186a1089a 0x21a434f42a78842) (w 0x18440342a7854e 0xa8408b86430642 0x15a415186a10ca2 0xa9c1ea82cb0d52))))) (q (q (q (q (w 0x14bc15742a1862a 0x10a42b482a30d42 0xa8435382cb0d52 0xa9c1968570854f) (w 0x1aa42b482a30d42 0x1e8c35b84c50596 0x1d12150c2a10d4e 0x10ec45f42a38ba2)) (q (w 0x1aa4020875d01ae 0xa9e398875c81af 0x87c0b5808b0cb5 0x168c14b824d0492) (w 0x35c35384290ac6 0x33c35b82a70076 0x5ae020875c81af 0x35c2b184fd0f11))) (q (q (w 0x57a071c16b01c6 0x38a0afc59b0b7e 0xb1c0b580d7089a 0xf8c3ae40d781ae) (w 0xfdc02a40e38782 0x5ea02ac11708b2 0x5ae06b8211124a 0x224086805f082d)) (q (w 0x233c027816b010a 0x15432183ad00de 0x108421d81430d52 0xf0406b875d01c6) (w 0x108411f40e3819e 0x206413d410d8b46 0x38c3528567014a 0x225422b40a5819e)))) (q (q (q (w 0x1b644a340e387f2 0xfbc1fb86a51256 0xbaa0b5c74b0d6a 0xfdc35a82910b8e) (w 0xec0f286a501ea 0x29435082b30ca2 0xfdc32986b482f7 0xec0bd86a50286)) (q (w 0x50e05286a102d6 0x1adc0b5c5bf059d 0x108405286a10852 0x2940b586a082f7) (w 0x1624031816282d7 0x8ec357822b01c6 0x115c01586b5014a 0x1a0c0af829880c7))) (q (q (w 0x5ec03186b70c7e 0x294350823b0286 0x50e226816a80c7 0x16142c484f90119) (w 0x50c35b859f0b46 0x1a941fb80d70d5a 0x29403186a70076 0x1a9c31b802b0d6a)) (q (w 0x60c124406380c6 0xacc06780ef05da 0x1a8406b808d8ba2 0x18e03186a9014a) (w 0x29617087b103e1 0xcc4356831310ad 0x294290849b095e 0x168c27a84210356))))))) (q (q (q (q (q (q (w 0x1944155827f0b42 0x16140dc84db0d5e 0x3441fb858904ca 0x57c35b869f0d6a) (w 0x29635480630d4a 0x108443081c50cb5 0x1abc40c827f0b46 0x6e406880630d3e)) (q (w 0x1a941fb85890b0a 0x1aa40af86b7014a 0x1a0c01586b50d4a 0x122c35640a58eba) (w 0xa8435984a10bde 0x22ec24240d78d06 0x1ab40ab81438486 0x1a7c226855d048e))) (q (q (w 0x1adc06b80630d06 0x16414e40d78eba 0x18c341869f01ae 0x1aa405286a10eba) (w 0x35e1e080b2814b 0x9c27940a5814a 0x29403280ef0336 0x1a7c4a586a1041e)) (q (w 0x1aa401d86a700c6 0x9e3f280a50992 0x1a9c05280d1131d 0xe8c1c34027804e) (w 0x5ae2df877082bf 0x29401387510d6d 0x21c037807282f7 0x57c108805f0112)))) (q (q (q (w 0x2ce1da80b280e7 0x1ca0afc7510d41 0x15432180a50f1e 0x1a9c354803b0d4a) (w 0x4740ba41838166 0xfdc22b83950112 0x16dc0fc81830d6a 0x1adc328844d01a2)) (q (w 0x190c052805f004e 0x1a9c01d86a500aa 0x2940af86a90166 0x1e5a02ac0270d6e) (w 0xf6c05f83b7040a 0x9c35b855d0d5e 0x11741bc82670842 0x1a9401586b507ee))) (q (q (w 0x1a9c01d80630d3e 0x1aa40bd86a10166 0xaac489402b80aa 0x34412787130582) (w 0x190c02f821100e6 0xac0bd86a1022e 0x9c35b80b30d4e 0x9e32886a9014a)) (q (w 0x10e4038402b82ca 0xac35283b50d4e 0x196a015c0270b7a 0x1f407980fd0186) (w 0xafc19380d100e6 0x9c20981770806 0x34429882528077 0x9c21d846106ee))))) (q (q (q (q (w 0x1adc031869f053e 0x166201dc03b0056 0x1a941d7823f0e86 0xec35383b50eae) (w 0x230201dc6a1004e 0x156031869f017e 0xf6418f89490d59 0x18c34f843b00aa)) (q (w 0x1a941da86a7004e 0x156341802b0d6e 0xa7c01383af0219 0xec02a80630d3e) (w 0xae350802b0d6e 0xee0f381c90089 0x35c35283b50419 0x9c01585d100e2))) (q (q (w 0x1de4051863c804f 0x224085807500d2 0x7b4170817f010e 0x20ac0d2402b8cca) (w 0x19940f6802b002a 0x73200ac3b100c2 0x83c143854b0396 0xa1c2e382ef0057)) (q (w 0x199410140558cca 0x6943aa85ea80c3 0x8f2030c66500c2 0x13243b78063914a) (w 0xfdc107866500ca 0x15405881850dca 0x18603085d10de2 0x112034c1f3004d)))) (q (q (q (w 0x156c27e8469094a 0xbb43cf8814808b 0x1ce1b087b280e3 0x1f7203ec1f105c9) (w 0x15440b04087880e 0x4641cc84e08113 0x180c2ef86310bea 0x44c1c8810e8147)) (q (w 0x12bc18f88c6814b 0x30e105826c8167 0x1743ff82610749 0xa6c1818347000a) (w 0x1194409860480bb 0x17602e83af0ba2 0x23206bc02903f9 0x4417882f3007e))) (q (q (w 0x204a006c357001a 0x85c0df40118ba2 0x36008800c807f 0x35c00683ff0545) (w 0xbcc19c400d80ba 0x4607280dd0f26 0xd22006c29b0019 0x59c01480df01b2)) (q (w 0x30c00b847c811b 0x13241d981d906fe 0x5e1a385d1041e 0xd24105818902dd) (w 0x25d43f782ed0492 0xa415980170ba2 0x3414d8167011a 0x96c0f1400d80ba)))))) (q (q (q (q (q (w 0xa6142885e802f 0x7fc0f882631091 0x22f415982850052 0xa601380070a9e) (w 0x8a02ec1450439 0x1d5c12f82851262 0x8e01383ef07ee 0x2362d185ab0b11)) (q (w 0x83c0f88029033d 0x14a42c4808d04ca 0xacc12481230472 0x9c10b8023004e) (w 0x10a4030803c8047 0x9c3d680230842 0x8e01380b1019e 0x1b9c05a808b007d))) (q (q (w 0x25b43734029876a 0x1b9a014c029076a 0xa60148185076a 0xa601487ad0de1) (w 0x34c06488eb0cb1 0x9c00680230052 0x1d3c0fb8924801b 0x15443db402385ce)) (q (w 0x1bfa00fc6ef003e 0xa1400f83b50f5a 0x208c0a68022803f 0x157c15a85bf036a) (w 0x85c0068285003e 0xac450400d804e 0x340d785c7050e 0x554381400d804e)))) (q (q (q (w 0x8e1388602803f 0x2022014c3170d81 0xae0bc84fd0a6e 0xa201ec0db0c89) (w 0xe9c1404029903a 0xdc01e403f873e 0xfc45880b307ba 0x1afc18f8555088a)) (q (w 0xf43bf8570807b 0x12b42aa86bf063e 0xed43ea86bc807b 0xf6256803d0aaa) (w 0x124a01fc395030d 0xa92045c4ff064a 0x223431a88c70a1e 0xa4256831f0fee))) (q (q (w 0x23640085cd007a 0x23415284890d91 0x20042e68029095a 0x460088736811b) (w 0x151401387ab0119 0x95c014854301fe 0xf400887d7007a 0x1cd428785430b86)) (q (w 0x12b401482570a5a 0x4640085cd0002 0x4446386b9111d 0x143c297803d0aaa) (w 0xa412b852d0e6a 0x89a008c801095a 0x1f8c013826f026a 0xa3c256803d0aaa))))) (q (q (q (q (w 0x17342dd80110d9e 0x12d440540119002 0xf62a282568053 0x1362046c3b50dfd) (w 0x19c404640b18a8a 0x23433f86ee811b 0x18a40eb890c811b 0x1f5437284d90a5a)) (q (w 0x1b9a059c4b50aaa 0x4405985cb1296 0x15cc25a85550faa 0x47c04640b3896a) (w 0x972059c0b3016b 0x1f5405986c70cc2 0x1bc2059c4b50aaa 0xa60598029076a))) (q (q (w 0x2c401387810d91 0x136429f87d707ee 0x19a404640b18782 0xa9427a80b1023e) (w 0xa442280b3096a 0xa7c39d83d68053 0x14b40bc808c8163 0x1e6c24840b389b2)) (q (w 0x12d426c852d0aaa 0x22fa061c0110166 0x268417980cb0e76 0x13d428880b1091a) (w 0x18a4059829f0186 0x155426c85730a5a 0x401484b50022 0x70408740b1859a)))) (q (q (q (w 0x3ac02f86350126 0x13d43dc80ef1032 0xe0408f808d01a2 0xa9426c852d0c52) (w 0xa605884b50052 0x2c402fc81d0d95 0x17a014c3810052 0x17e008808d053e)) (q (w 0xe0402f82970055 0xae1c0805f0b76 0x15543f180e1004d 0x44014868f0056) (w 0xae25683810d96 0x9423f84f50075 0x1bc44a1858b0a76 0x9a401381b1015a))) (q (q (w 0xac132826f04e2 0x1b2c11d8555095a 0x23400880290702 0x12cc00f4025823e) (w 0x9bc070401f804a 0x7e40e801e804b 0x894015c27302a1 0xf601e80268077)) (q (w 0x14b44a283b50d91 0x1b1c008823b04ae 0x182a02fc0290cfe 0x17340c6409381a2) (w 0x17e422805e8163 0xae04d809d0055 0x2d2059c29f0049 0x7c008805f1296))))))))) (q (q (q (q (q (q (q (q (w 0x2d425386f2816b 0x9bc014868d0d46 0x96404640b580be 0x7c0088297053e) (w 0xf2061c4ad00be 0x26dc046403d816a 0x30c01e801f023e 0x2d625681b1007b)) (q (w 0x424050871d0201 0x22fc02780850692 0xb4449083ad00de 0x190404581d301a2) (w 0x43be8025029e 0x45c256803d059a 0x7c16b81eb05b2 0x30c05a802704de))) (q (q (w 0x234008802900be 0x19c43eb4011823e 0x46259867f0022 0x90a00fc4450bd1) (w 0x10c3ad40258076 0x26340cc813f09aa 0xa603284cb0022 0xb4201dc285004d)) (q (w 0x204c168403d8886 0x9a021c12502ce 0xcc168404f9112 0x1c94005841d0812) (w 0x13ac01e81de80bf 0x17c15c803309da 0x157414685b90c9a 0xba005c7250016)))) (q (q (q (w 0x1d0a017c55d0c9a 0x11340174033815e 0xbfc386402f8d3a 0xfbc3c8816905a2) (w 0x189407980a4807b 0x1d0c40c805305a2 0x1a2a02fc0af01d2 0x2fc127805f076a)) (q (w 0x6740e882428117 0xf42c485850372 0x1a5412083b50d16 0x1a74005869b059a) (w 0xaec045802f0d1a 0x2e34e802f0d1a 0x18b2017c2450d09 0x87c473403d889e))) (q (q (w 0x33c02b80e71032 0xbe017800880af 0x1a2c34280af00ad 0x113c368402f805e) (w 0x1a74005802e80af 0xed4021868a8017 0xbe14d85d10d1a 0x1a34021c31b0125)) (q (w 0xeec375408b876a 0x49c2c280e309be 0x2540518589012a 0x6e40c38459024e) (w 0x17a046c5890b0a 0x2341f7892b11da 0x1f2411b85a3052e 0x22c34580430d1a))))) (q (q (q (q (w 0x1a3c2cd82cd0d2a 0xdd41a7800b005e 0x23625783888117 0x2a049c78f05a1) (w 0x9f417440a38b46 0x194c04940a585da 0x193448480a48127 0xedc37540a5859a)) (q (w 0x1e6407180950372 0x29434d83f70b0a 0x1a3c34a80a3052e 0x2c27c84f7005e) (w 0x1f4412a807c8147 0x6e413284250c9a 0x2c1fb85850f32 0x44c4b1868480fb))) (q (q (w 0xd6416880f703ca 0x2c2ce842100fa 0x26404080f880fb 0x1a441e280f70976) (w 0xd643f8807305a2 0xfdc2c284db0116 0x31405f802f0d1e 0xadc34281f10482)) (q (w 0x1a5403e82b3055a 0x11fc1e8808b0c9a 0x6e42ce842109ee 0x28c3cc83f70b0a) (w 0x1f6005802f0d1e 0x22c03e80930d35 0x90c05f873680fb 0x1f4349808d029e)))) (q (q (q (w 0x1cc4342408189ea 0x1f603e86930102 0x206443088f50225 0x1684210829701a2) (w 0x24005807d0b3e 0x38c04a86ea80fb 0x1a5434687c9024e 0x16142c481b90b36)) (q (w 0x249c0b140818016 0xdb4168408d8b46 0x9c09680870aa2 0x9d407687d104d6) (w 0x108431188610d26 0x17fc2358613011a 0x211434c86950c5e 0x6e4132808b0016))) (q (q (w 0x21e03e868b07a2 0x1a4443086d30d11 0x21c07184dd0842 0x162403e868b0102) (w 0x206017868f0b0a 0x22c1f0803305a1 0x115a019c07d0d16 0xcc040822b0856)) (q (w 0xbe005802f0d1e 0x14c07b80970c49 0xf2c07482d10a5e 0x1c3405788ed05fe) (w 0xbc1f780339256 0x8dc03e868b0116 0x3c019402f80fa 0x1f605d8026801f)))))) (q (q (q (q (q (w 0x9a040c89105a1 0x112c1684087815a 0x23610d80268117 0x1f1c03580750c49) (w 0x6a414a81bd038e 0x41c08180f301ea 0x1ae037864d0202 0x3d4082818b021d)) (q (w 0x20c0428037036e 0x2e4054862500ea 0x1bc32688cf00d6 0x1ae0d188de806f) (w 0x9a037c13b004d 0x8d4013407586e2 0x21611980268107 0x9a049c283004d))) (q (q (w 0x15440134095845e 0x28e2a78026812f 0x9a052c217004d 0x50401340a98432) (w 0x2d60a38026815b 0x52a05cc149004d 0x130401340bb8442 0x3260d080268187)) (q (w 0x9a069c7e3004d 0x29c01340d79052 0x3660cf8026814f 0x9a06dc8eb004d) (w 0x1aec01340bd817a 0x37e4c5802681bb 0x9a070c497004d 0x61401340e58446)))) (q (q (q (w 0x2de05b802681db 0x9a025c04b004d 0x8c401340f3890e 0x3de217802681eb) (w 0x9a07cc65f004d 0x1c01340fd8362 0x3fe1448026800f 0x9a080c21d004d)) (q (w 0x73c013405580aa 0x18603080268207 0x9a00ac015004d 0x174013410589c6) (w 0x226044802680bb 0xda013c029004d 0x23c04f40298442 0x14c0814037877e))) (q (q (w 0x1bd2047c0eb01de 0x17240974045808a 0x19942e8818c813f 0x41e1f782a281df) (w 0x162413286650355 0x27c3eb85d1020e 0x8a4015817c813f 0x41e2ec82ec8057)) (q (w 0x32606487f301e5 0x84a011c2690045 0x14d404141098002 0xc4023410b8a52) (w 0x3a2018c3b90486 0xd2206ac05301aa 0x1c62050c0ab0142 0xec43bc870b060e))))) (q (q (q (q (w 0x24f408b8647015e 0x150c2b586ff098a 0x10435f40ab8dca 0x1e64372868d0166) (w 0x3bc378404184de 0x16bc37d40b387ee 0x38402880c281df 0x45c0ca86468187)) (q (w 0x1bc43be8995029e 0x30c37d829f01de 0x14cc2b840c38df6 0x1bec26385410186) (w 0x1b943d580d28187 0x131c07786f10faa 0x7ec08240d38df6 0x4341e08026821b))) (q (q (w 0x1b2406180d30a52 0x1c6406e40278df6 0x9c372807d017a 0x30c06985350a52) (w 0x1eac05540278d92 0x3bc378802704de 0x1bec39786c90df6 0x9c3a986fe804f)) (q (w 0x135c37d40278df6 0xc42013c0270dfa 0x92c01082070402 0x16343a980cf123a) (w 0x260c032852f034e 0x199425f84cb0e9a 0x9c35f85590022 0x56c37d40218df6)))) (q (q (q (w 0x2dc0dd40218042 0x2ae2b786fa804f 0x2de3e0818b0a3d 0x139405b8505032d) (w 0x15dc33288250972 0x1be437940b78b66 0x1d1c2bb85b3016e 0x1bec00886f50dfe)) (q (w 0x1df40ae80210d1a 0x1bd405586bf02ae 0x8434686fb0022 0x1bfc3d186fa8023) (w 0x1bc400886fd0082 0x1afa008c02101de 0x8634680a51252 0x4404780db0e31))) (q (q (w 0x1b2433280b08023 0x1daa008c6fb0022 0x1a342b484a1008a 0x1163a886fe8083) (w 0x26412180bf020d 0x10437a822702ae 0xba40ff81f704ca 0x8ec33285bf05da)) (q (w 0x1bfc008868d0576 0x1bfc3328069008a 0x1c644a8863c8083 0x21405c808d008b) (w 0x9940518087012a 0x23e05c871880d3 0x2b4070805104ed 0x7e42d481908133))))))) (q (q (q (q (q (q (w 0x11040ed85b0814b 0x53c3788191020a 0x8241218117052e 0x1afc16682dd05ae) (w 0x199405f80a50c8e 0x3fc070805100d2 0x2a406f86bf0216 0x2b405180870106)) (q (w 0x14404380e70132 0x1438c405181c2 0x53c0a986fe800b 0x90412186f5053e) (w 0x40c04180bf0042 0x28c02886bf000a 0x132002c027011e 0x143bc4021810e))) (q (q (w 0x9c0108102804f 0xd40e0801a8043 0xa5c22080f9022a 0x1ccc16b82090de2) (w 0xb34010864703ea 0x14028868d00d2 0x12407c401b8476 0xb5c14b8249029e)) (q (w 0x84323402783ea 0x1c37a84a1004e 0x1a34002801b0d7e 0x16008806900a2) (w 0x23404a80b90089 0x28c04380750076 0x102002c0050d92 0x5c03840078b36)))) (q (q (q (w 0x5ac00386bf0abe 0x1b242df86650576 0x5e0578688800f 0xd0c19c805305e5) (w 0x861da82368037 0x3e007840f0ced 0x1a14067807d01d5 0xd60178686804f)) (q (w 0x32403684190101 0x1934079879101ca 0x11641f783ca8083 0xd403e8097022e) (w 0xb42022c00f0d1e 0x90c05f80570632 0x141403b81e9029e 0x193407280410592))) (q (q (w 0x1f402286410f22 0x9c01a894b0d3a 0xdb2022c00f0d1e 0x2242024c07d012e) (w 0x2362026c0e500ce 0x22a41a286030046 0x134320811702e2 0xb4403d811511da)) (q (w 0x1a540e482c90092 0x109c21087910c9a 0x7bc01140498846 0xd1413c82d905b6) (w 0x190408b81710c32 0x1240798041035a 0x1a7402284270846 0x1f401380351296))))) (q (q (q (q (w 0x1a3c010864d0d2a 0xe5c1164023801e 0xb640b8805b04f2 0x17a013c26f022e) (w 0xa5c0138685019e 0x1a5408b806b05b2 0x9bc3c8800f0d1e 0x8c2cd800b0d0e)) (q (w 0xeb4014400b8042 0x6dc3e340278832 0x23b402b85b70582 0xf403c83a30f9a) (w 0x2c320802705a2 0x2e3c880230c9a 0x228c00e89590d21 0xfcc1f780e30d2a))) (q (q (w 0x49c011826f0b12 0x76010800f0d1e 0xfbc00e83750065 0x1f2401a826f0b12) (w 0x841e8800b0d3a 0x2bc011800f0d1e 0x3e222808a8017 0xf041128137006d)) (q (w 0xfbc1e5854d0d22 0x76113800b015e 0x74010c26f0069 0x740108588803b) (w 0x1a3403e890c803b 0x163a00ec01d0016 0x1a3400e869b0086 0x218436940218016)))) (q (q (q (w 0x1ce401082fb001e 0x2c346801d0d36 0x29c06a86248017 0x3e0688819010e) (w 0xc9c06587830c49 0x100c168871b086e 0xccc3f3401d8826 0x246406880e90272)) (q (w 0x28200ec73d003a 0x1e3c16880eb0516 0x34402187ab0d36 0x19340178687001e) (w 0x2c345801d0d1e 0x26005868b0012 0x1c62003c0070dfd 0x1f407580f10112))) (q (q (w 0x15a4030876a8017 0xdaa007c0050022 0x1afc32380c50856 0x161400681b9002a) (w 0x21bc05986f70b12 0x3600286f3001e 0x1b942c48265009d 0x3e1668007001a)) (q (w 0x3b400283ef0095 0xb34003800d0dca 0x15437e4005801e 0x2c04f4005800a) (w 0x7c2002c0050de2 0x83c00440078152 0x3605680088017 0x2432007c0030cdd)))))) (q (q (q (q (q (w 0x172002c005010e 0x2e408040118126 0x764858760802b 0x44002808d009e) (w 0x3d404a8121047a 0x2540028609003a 0x1bc107823c800b 0x8f200ec0950242)) (q (w 0x28c05a8085000e 0x7404a8121000a 0xd440f840059356 0x1c06c81f0800f) (w 0x4400a817f047a 0x254090801d000a 0x84a002c0870076 0xd2a003c645108e))) (q (q (w 0x7a008c2f105e6 0x1cc12840158896 0x194008401d89ba 0x7e25786628023) (w 0xf743c382650235 0x90c26d80bf044a 0x7c154815708de 0x18f417a82130476)) (q (w 0xd4c1a682f30ec6 0x2431381310692 0x8e17981388043 0xc2013c3b10a01) (w 0x8406b862b0266 0x24250815707a2 0x189c48386df05e2 0xbcc11d801f0552)))) (q (q (q (w 0xd241a9834d05ea 0x18ec02c8658803f 0x171c2da85c50c6a 0x9c0098009003e) (w 0x197200fc2f305e2 0x1d0400740218a8e 0xbe3b082f10053 0x3c00084b10325)) (q (w 0x1b7c25182928063 0xc407b88450012 0x189c17882f70002 0xc4004402f805e) (w 0xbc07d800e8067 0x26f41e6402f85e2 0x4ac31380f70262 0x19840048549005e))) (q (q (w 0xa2018c6390062 0x18e2014c031076a 0x7c10940318fb6 0xd4c01887770022) (w 0x84014834d0692 0x4617a802f0c72 0x56200fc4c90011 0x52010c55d01a2)) (q (w 0x133c28d40158876 0xc603280088053 0x5b2004c13d0011 0x5cc05d403582e6) (w 0xee09c8658806f 0x78401a81dd1369 0x1254247863b09ea 0xbd401ac0c10ac2))))) (q (q (q (q (w 0xf7201ec4bb05e6 0xf4417985650376 0x16140dc80288083 0x1cb41fb879903aa) (w 0x542cf85a301c6 0x14a40a140158842 0xfdc2c284db08e6 0x1043228157002a)) (q (w 0x1954235801105ea 0x12ec01c85e9007a 0xd341a9802f05e6 0x5600b862b0692) (w 0x26d405f89290c89 0x18ec2ae844d07be 0xbcc01e8655002a 0x28c0068478802b))) (q (q (w 0x442f38472801b 0x18a014c2f5005e 0x2600580110012 0x18d400485e708ed) (w 0xbc00683f70f56 0xf3a004c01105ea 0x4a401483ef137a 0xbc006854d08f2)) (q (w 0x12ec17a80090c56 0xbcc00a803b0013 0x24179803a8017 0x128401a86548013) (w 0xbcc17a800b0012 0xdc07e400b8976 0x177423c81c30012 0xbd400586df0a82)))) (q (q (q (w 0xcfa004c4bb005e 0xbc005c01f0062 0x13e403f400d85e6 0x7e2ad88dc802b) (w 0xbcc1da80210c79 0xad42df82e88043 0x99413786450c6a 0x35c00586a30f16)) (q (w 0x8431580170c4e 0xbd4017801f0caa 0xc00fc2f30022 0x86017870c8007) (w 0xb940f580190301 0x18043da8611052e 0x4c424f80150dd6 0x128410a8621003a))) (q (q (w 0x5c31340158022 0x9bc1358635002a 0xfbc2c489b304ca 0xc31d83c10042) (w 0xbcc00540038022 0x1952005c02f0066 0x5c313878b0ce2 0x5631e80070016)) (q (w 0x196200bc02f0221 0xe00580170006 0x66091831d06ad 0x7c00d803f0c75) (w 0xfbc20384af0032 0x2bc017870d0e86 0x5c32c80030caa 0xe01780d7002a)))))))) (q (q (q (w 0x3600280010019 0x18f400280010045 0x4a00ac0030ec2 0x18ec084802700b2) (w 0x18f400a8659003e 0xbcc001802f0ec2 0x1431a800d0002 0x48c30f800e8003)) (q (w 0x189c1da863d0012 0x3a002c0030c56 0x1d8431e802f0366 0x1d8431e80230006) (w 0xb402340098006 0x1624003802b004a 0xfdc114809d0136 0x1d8431e80090cb2))) (q (q (w 0x188400284a30262 0x4001862b0022 0x1e0431a40018016 0x63c31583f7108a) (w 0x15cc2e58659005e 0xe00880010dbe 0x18ac00180fd0121 0x436f802f031e)) (q (w 0x600086df098a 0x2001c0cd018e 0x206c3c1800306aa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h41 h44 h58 h59 h64 h76 h78 h79 h92 h100 h108 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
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
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2572454 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z1218 120),Z2358,Z3524⟩,⟨Z386,(R u78 Z1536 78),(R (R (R Z2615 u49 49) u59 59) u179 179),Z4016⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1750 100),(R u120 Z2839 120),Z4136⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1972 37),(R u121 Z3150 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),Z1288,Z2382,Z3670⟩,⟨(R u78 (R u76 Z486 76) 78),Z1562,Z2656,Z4035⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1800 100),(R u120 Z2908 120),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1064 85),(R u120 Z2045 120),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3900⟩,⟨Z528,(R u79 Z1595 79),Z2688,Z4056⟩,⟨Z924,(R (R u100 Z1869 100) u108 108),(R u121 Z2974 121),Z924⟩,⟨(R u85 Z1108 85),Z2117,Z3300,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u85 Z1488 85),(R (R Z2483 u80 80) u108 108),Z3996⟩,⟨(R u79 Z556 79),Z1641,(R Z2776 u56 56),Z4100⟩,⟨Z967,(R u37 Z1910 37),(R u121 Z3039 121),Z967⟩,⟨(R u85 Z1168 85),Z2276,Z3325,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1222,(R u78 Z2365 78),Z3602⟩,⟨(R Z405 u80 80),(R u78 Z1540 78),Z2627,Z4021⟩,⟨(R u79 Z765 79),(R u100 Z1754 100),Z2850,Z4143⟩,⟨Z1022,(R u101 Z1988 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z1022⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1312 u25 25) u28 28) u58 58) u154 154),Z2388,Z3742⟩,⟨(R u78 Z492 78),(R Z1577 u15 15),(R u100 Z2676 100),Z4041⟩,⟨Z883,Z1811,(R u121 Z2930 121),Z883⟩,⟨(R u85 Z1073 85),(R u100 Z2050 100),Z3259,(R u85 Z1073 85)⟩⟩,⟨⟨Z141,(R Z1388 u92 92),Z2425,Z3913⟩,⟨(R u76 Z541 76),(R u79 Z1599 79),(R u120 (R u100 Z2692 100) 120),Z4069⟩,⟨Z929,(R u101 Z1890 101),(R u121 Z2978 121),Z929⟩,⟨Z1129,(R (R Z2165 u105 105) u108 108),Z3306,Z1129⟩⟩,⟨⟨Z285,Z1504,(R u121 Z2516 121),Z4001⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R (R Z1655 u80 80) u92 92),(R u120 Z2792 120),Z4119⟩,⟨Z980,(R u101 Z1933 101),Z3052,Z980⟩,⟨Z1180,(R u101 Z2310 101),Z3351,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1227 120),Z2369,Z3639⟩,⟨(R u65 Z434 65),(R u78 Z1545 78),Z2642,Z4026⟩,⟨(R (R u79 Z772 79) u80 80),Z1763,(R u120 Z2894 120),Z4161⟩,⟨(R Z1036 u92 92),(R u101 Z1999 101),Z3206,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1336 u92 92),Z2409,Z3817⟩,⟨(R u76 Z499 76),Z1584,(R u120 Z2680 120),Z4045⟩,⟨Z898,(R u100 Z1850 100),(R u121 Z2935 121),Z898⟩,⟨(R u21 Z1078 21),(R u120 (R u100 Z2056 100) 120),Z3263,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1392 u92 92),Z2429,Z3984⟩,⟨(R u79 (R u76 Z545 76) 79),Z1609,(R u37 (R u21 Z2716 21) 37),Z4082⟩,⟨Z941,(R u101 Z1896 101),(R u121 Z2982 121),Z941⟩,⟨(R u21 Z1140 21),Z2170,(R u120 Z3310 120),(R u21 Z1140 21)⟩⟩,⟨⟨(R u78 Z291 78),Z1515,(R (R (R Z2565 u49 49) u58 58) u178 178),Z4006⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u101 (R u65 Z1692 65) 101),Z2796,Z4124⟩,⟨Z988,(R u101 Z1938 101),(R (R Z3102 u92 92) u108 108),Z988⟩,⟨Z1193,Z2330,Z3428,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1268 121),(R u78 Z2373 78),Z3663⟩,⟨Z459,Z1554,Z2646,Z4031⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R (R Z1787 u33 33) u36 36),(R u120 Z2903 120),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R Z1040 u92 92),Z2026,Z3210,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1340 u92 92),Z2414,Z3854⟩,⟨(R u78 Z503 78),Z1588,(R u120 Z2684 120),Z4050⟩,⟨Z906,(R (R u100 Z1865 100) u108 108),(R u121 Z2941 121),Z906⟩,⟨(R u21 Z1085 21),(R u57 (R u41 Z2074 41) 57),Z3294,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3988⟩,⟨(R u79 Z550 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4090⟩,⟨Z946,Z1905,(R u121 Z3029 121),Z946⟩,⟨(R u85 Z1157 85),(R (R Z2218 u105 105) u108 108),Z3319,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1527,Z2591,Z4012⟩,⟨(R u78 Z654 78),Z1729,Z2824,Z4128⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1960 37),(R u121 Z3137 121),(R (R Z1010 u28 28) u148 148)⟩,⟨Z1214,Z2343,Z3506,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1219,(R u78 Z2359 78),Z3525⟩,⟨(R Z401 u80 80),Z1537,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4017⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1751 100),(R u120 Z2840 120),Z4139⟩,⟨Z1016,(R u101 Z1985 101),Z3158,Z1016⟩⟩,⟨⟨(R u65 Z67 65),Z1305,Z2383,Z3689⟩,⟨(R u76 Z488 76),Z1566,Z2662,Z4037⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),(R u120 Z2909 120),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1065 85),(R u120 Z2047 120),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u85 Z1065 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2420,Z3901⟩,⟨Z532,(R u79 Z1596 79),(R u100 Z2689 100),Z4060⟩,⟨Z925,(R (R u100 Z1870 100) u108 108),(R u121 Z2975 121),Z925⟩,⟨(R u85 Z1109 85),(R u41 Z2124 41),(R u120 Z3301 120),(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1496,(R (R Z2484 u80 80) u108 108),Z3997⟩,⟨(R u79 Z557 79),Z1647,(R Z2777 u56 56),Z4102⟩,⟨Z970,(R u37 Z1911 37),(R u121 Z3040 121),Z970⟩,⟨(R u85 Z1169 85),(R u37 Z2278 37),Z3326,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1223 120),Z2366,Z3610⟩,⟨Z406,Z1541,Z2630,Z4023⟩,⟨(R u79 Z767 79),Z1756,Z2858,Z4149⟩,⟨Z1027,(R u101 Z1996 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1027⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2390,Z3756⟩,⟨(R u78 (R u76 Z496 76) 78),Z1580,Z2677,Z4042⟩,⟨Z894,Z1817,(R u121 Z2931 121),Z894⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u120 Z2051 120),Z3260,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1389 u92 92),(R u79 Z2426 79),Z3981⟩,⟨(R u76 Z542 76),Z1601,(R u100 Z2693 100),Z4070⟩,⟨Z930,(R u101 Z1892 101),(R u121 Z2979 121),Z930⟩,⟨(R u21 Z1130 21),(R (R Z2166 u105 105) u108 108),(R u120 Z3307 120),(R u21 Z1130 21)⟩⟩,⟨⟨Z286,Z1507,Z2541,Z4002⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R Z1656 u80 80),(R u120 Z2793 120),Z4121⟩,⟨Z982,(R u101 Z1934 101),(R Z3099 u108 108),Z982⟩,⟨Z1182,(R u101 Z2311 101),Z3412,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1228 120),(R u78 Z2370 78),Z3644⟩,⟨(R u65 Z437 65),(R u78 Z1546 78),Z2643,Z4027⟩,⟨(R (R u79 Z773 79) u80 80),Z1765,(R u120 Z2895 120),Z4167⟩,⟨(R Z1037 u92 92),(R u101 Z2000 101),Z3207,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1337 u92 92),Z2411,Z3820⟩,⟨(R u76 Z500 76),(R u79 Z1585 79),(R u100 Z2681 100),Z4047⟩,⟨Z899,(R u100 Z1851 100),(R u121 Z2936 121),Z899⟩,⟨(R u21 Z1080 21),(R u120 Z2057 120),Z3291,(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1393,Z2435,Z3985⟩,⟨(R u76 Z546 76),Z1614,(R u101 (R u85 Z2736 85) 101),Z4084⟩,⟨Z943,(R u101 Z1898 101),(R u121 Z3026 121),Z943⟩,⟨(R u21 Z1142 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3313,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1518,Z2588,Z4007⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1698 65) 101),Z2797,Z4125⟩,⟨Z989,Z1957,(R (R Z3103 u92 92) u108 108),Z989⟩,⟨Z1196,Z2332,Z3430,Z1196⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1271 121),(R u78 Z2374 78),Z3665⟩,⟨Z469,Z1557,Z2647,Z4032⟩,⟨Z830,(R u100 Z1796 100),(R u120 Z2905 120),Z830⟩,⟨(R Z1041 u92 92),(R (R Z2034 u36 36) u56 56),Z3211,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z118 65),Z1341,(R u79 Z2415 79),Z3866⟩,⟨(R u78 Z504 78),(R u79 Z1589 79),(R u120 (R u100 Z2685 100) 120),Z4052⟩,⟨Z920,(R (R u100 Z1866 100) u108 108),(R u121 Z2943 121),Z920⟩,⟨(R u85 Z1103 85),(R u57 (R u41 Z2076 41) 57),(R u120 Z3295 120),(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1478 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3990⟩,⟨(R u79 Z551 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4093⟩,⟨Z954,(R u37 Z1906 37),(R u121 Z3036 121),Z954⟩,⟨(R u85 Z1159 85),(R (R Z2219 u105 105) u108 108),Z3321,(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u78 Z1529 78),Z2592,Z4013⟩,⟨(R u78 Z703 78),Z1732,(R Z2829 u56 56),Z4130⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1961 37),(R u121 Z3138 121),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1215 120),Z2346,Z3517,(R u120 Z1215 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1220,Z2361,Z3546⟩,⟨(R Z403 u80 80),(R u78 Z1538 78),(R (R (R Z2618 u49 49) u59 59) u179 179),Z4018⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1752 100),(R u120 Z2841 120),Z4140⟩,⟨Z1018,(R u101 Z1986 101),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z1018⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),Z2385,Z3697⟩,⟨(R u76 Z489 76),Z1571,(R u120 Z2674 120),Z4039⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u120 Z2910 120),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1068 85),(R u100 Z2048 100),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3905⟩,⟨(R (R Z534 u12 12) u15 15),Z1597,(R u120 (R u100 Z2690 100) 120),Z4066⟩,⟨Z926,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2976 121),Z926⟩,⟨(R u85 Z1110 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3304 120),(R u85 Z1110 85)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1500,(R (R Z2486 u80 80) u108 108),Z3998⟩,⟨Z558,(R (R Z1653 u80 80) u92 92),(R u120 Z2790 120),Z4114⟩,⟨Z971,(R u37 Z1913 37),(R u121 Z3041 121),Z971⟩,⟨(R u85 Z1170 85),(R u41 (R u37 Z2281 37) 41),Z3327,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1224 120),Z2367,Z3611⟩,⟨(R u1 Z408 1),(R u78 Z1542 78),Z2639,Z4024⟩,⟨(R u79 Z770 79),Z1757,(R u120 Z2888 120),Z4157⟩,⟨Z1031,(R u101 Z1997 101),Z3196,Z1031⟩⟩,⟨⟨(R u1 Z90 1),Z1322,Z2394,Z3810⟩,⟨(R u78 (R u76 Z497 76) 78),(R u79 Z1582 79),(R u120 Z2678 120),Z4043⟩,⟨Z896,(R u100 Z1845 100),(R u121 Z2932 121),Z896⟩,⟨Z1076,(R u120 Z2053 120),Z3261,Z1076⟩⟩,⟨⟨(R u76 Z172 76),(R Z1390 u92 92),(R u79 Z2427 79),Z3982⟩,⟨(R u79 (R u76 Z543 76) 79),Z1606,Z2700,Z4074⟩,⟨Z932,(R u101 Z1894 101),(R u121 Z2980 121),Z932⟩,⟨(R u21 Z1131 21),(R (R Z2167 u105 105) u108 108),(R u120 Z3308 120),(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1511,(R (R (R Z2562 u49 49) u58 58) u178 178),Z4003⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z1657 u80 80) u92 92),(R u120 Z2794 120),Z4122⟩,⟨Z983,(R u101 Z1936 101),(R Z3100 u92 92),Z983⟩,⟨Z1187,(R Z2325 u105 105),Z3424,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1229,(R u78 Z2371 78),Z3651⟩,⟨(R u65 Z443 65),Z1548,Z2644,Z4028⟩,⟨(R (R u79 Z775 79) u80 80),Z1784,(R u120 Z2899 120),(R (R u79 Z775 79) u80 80)⟩,⟨Z1038,Z2011,Z3208,Z1038⟩⟩,⟨⟨(R u65 Z115 65),(R Z1338 u92 92),(R u79 Z2412 79),Z3823⟩,⟨(R u76 Z501 76),Z1586,Z2682,Z4048⟩,⟨Z901,(R u100 Z1854 100),(R u121 Z2938 121),Z901⟩,⟨(R u21 Z1081 21),(R u57 (R u41 Z2067 41) 57),(R u120 Z3292 120),(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1447,Z2439,Z3986⟩,⟨(R u76 Z547 76),Z1620,(R u101 (R u85 Z2742 85) 101),Z4086⟩,⟨Z944,(R u101 Z1901 101),(R u121 Z3027 121),Z944⟩,⟨(R u21 Z1144 21),Z2214,Z3317,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1521 u14 14),Z2589,Z4008⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 (R u65 Z1704 65) 101),Z2806,Z4126⟩,⟨Z990,Z1958,(R (R Z3104 u92 92) u108 108),Z990⟩,⟨Z1199,Z2340,Z3469,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1274 121),(R u78 Z2375 78),Z3666⟩,⟨Z479,Z1558,Z2649,Z4033⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),(R u120 Z2906 120),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2042 100),Z3231,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1358,Z2416,Z3868⟩,⟨Z505,(R u79 Z1591 79),(R u120 Z2686 120),Z4054⟩,⟨Z922,(R u100 Z1867 100),(R u121 (R Z2945 u105 105) 121),Z922⟩,⟨(R u85 Z1104 85),(R u57 (R u41 Z2080 41) 57),(R u120 Z3298 120),(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u85 Z1482 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3992⟩,⟨Z554,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2770,Z4094⟩,⟨Z956,(R u37 Z1907 37),(R u121 Z3037 121),Z956⟩,⟨(R u85 Z1166 85),(R (R Z2220 u105 105) u108 108),Z3322,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1530,Z2593,Z4014⟩,⟨(R u78 Z704 78),(R (R Z1734 u33 33) u36 36),(R u120 Z2837 120),Z4131⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1969 37),(R u121 Z3143 121),(R (R Z1013 u28 28) u148 148)⟩,⟨Z1216,(R Z2351 u14 14),Z3521,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1221 120),(R u78 Z2362 78),Z3598⟩,⟨(R Z404 u80 80),Z1539,(R (R Z2619 u59 59) u179 179),Z4019⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1753 100),(R u120 Z2842 120),Z4141⟩,⟨Z1021,(R u101 Z1987 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z1021⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R (R Z1311 u25 25) u28 28) u58 58) u154 154),Z2387,Z3703⟩,⟨(R u78 Z491 78),(R Z1574 u15 15),Z2675,Z4040⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,(R u120 Z2911 120),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1069 85),(R u120 (R u100 Z2049 100) 120),Z3258,(R u85 Z1069 85)⟩⟩,⟨⟨Z139,Z1384,(R u79 Z2424 79),Z3908⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1598 79),(R u120 Z2691 120),Z4068⟩,⟨Z927,(R u101 Z1889 101),(R u121 Z2977 121),Z927⟩,⟨(R u85 Z1111 85),(R (R Z2164 u105 105) u108 108),(R u120 Z3305 120),(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1501,(R (R Z2487 u80 80) u108 108),Z4000⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R Z1654 u92 92),(R u120 Z2791 120),Z4115⟩,⟨Z972,(R u101 Z1932 101),Z3050,Z972⟩,⟨(R u85 Z1171 85),(R u101 Z2304 101),Z3328,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1226 120),(R u78 Z2368 78),Z3613⟩,⟨(R u41 (R u1 Z415 1) 41),(R u78 Z1543 78),Z2641,Z4025⟩,⟨(R (R u79 Z771 79) u80 80),Z1758,(R u120 Z2893 120),Z4159⟩,⟨Z1034,(R u101 Z1998 101),Z3205,Z1034⟩⟩,⟨⟨(R u1 Z102 1),(R Z1335 u92 92),Z2399,Z3816⟩,⟨(R u78 (R u76 Z498 76) 78),Z1583,(R u120 (R u100 Z2679 100) 120),Z4044⟩,⟨Z897,(R u100 Z1848 100),(R u121 Z2934 121),Z897⟩,⟨(R u21 Z1077 21),(R u120 (R u100 Z2054 100) 120),Z3262,(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z174 100),(R Z1391 u92 92),(R u79 Z2428 79),Z3983⟩,⟨(R u79 (R u76 Z544 76) 79),Z1608,(R u37 (R u21 Z2710 21) 37),Z4078⟩,⟨Z936,(R u101 Z1895 101),(R u121 Z2981 121),Z936⟩,⟨(R u21 Z1133 21),(R Z2168 u105 105),Z3309,(R u21 Z1133 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1513,(R (R (R Z2563 u49 49) u58 58) u178 178),Z4004⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R Z1658 u80 80) u92 92),(R u120 Z2795 120),Z4123⟩,⟨Z985,(R u101 Z1937 101),(R (R Z3101 u92 92) u108 108),Z985⟩,⟨Z1190,Z2329,Z3427,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1265 121),Z2372,Z3661⟩,⟨(R Z455 u105 105),Z1553,Z2645,Z4029⟩,⟨Z797,Z1785,(R u120 Z2900 120),Z797⟩,⟨(R Z1039 u92 92),Z2020,Z3209,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1339,Z2413,Z3825⟩,⟨(R u78 Z502 78),(R u79 Z1587 79),(R u100 Z2683 100),Z4049⟩,⟨Z903,(R u100 Z1857 100),(R u121 Z2939 121),Z903⟩,⟨(R u21 Z1083 21),(R u57 (R u41 Z2070 41) 57),Z3293,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1449 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3987⟩,⟨(R u76 Z548 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z4088⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),(R u121 Z3028 121),Z945⟩,⟨(R u85 Z1156 85),(R (R Z2217 u105 105) u108 108),Z3318,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1525 u14 14),Z2590,Z4011⟩,⟨(R u79 (R u78 Z648 78) 79),Z1712,Z2823,Z4127⟩,⟨Z992,(R u37 Z1959 37),(R u121 Z3132 121),Z992⟩,⟨(R Z1205 u56 56),Z2341,Z3491,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1277 121),Z2376,Z3668⟩,⟨(R (R Z481 u12 12) u14 14),Z1560,Z2651,Z4034⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1799 100),(R u120 Z2907 120),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1062 85),(R u120 (R u100 Z2043 100) 120),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3899⟩,⟨Z512,Z1592,(R u100 Z2687 100),Z4055⟩,⟨Z923,(R (R u100 Z1868 100) u108 108),(R u121 Z2973 121),Z923⟩,⟨(R u85 Z1107 85),(R u41 (R Z2086 u33 33) 41),(R u120 Z3299 120),(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1487 85),(R Z2482 u108 108),Z3995⟩,⟨(R u79 Z555 79),Z1634,Z2771,Z4098⟩,⟨Z957,(R u37 Z1908 37),(R u121 Z3038 121),Z957⟩,⟨(R u85 Z1167 85),(R Z2222 u105 105),Z3323,(R u85 Z1167 85)⟩⟩,⟨⟨Z353,(R u78 Z1532 78),Z2594,Z4015⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1749 100),(R u120 Z2838 120),Z4132⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1970 37),(R u121 Z3144 121),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1217 120),Z2356,Z3522,(R u120 Z1217 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
