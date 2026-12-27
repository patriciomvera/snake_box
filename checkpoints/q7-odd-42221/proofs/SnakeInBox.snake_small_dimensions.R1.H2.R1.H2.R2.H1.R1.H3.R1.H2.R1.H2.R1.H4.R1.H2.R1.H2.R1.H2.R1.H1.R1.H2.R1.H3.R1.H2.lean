import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s66986 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 107598678058756990325784612) (lf 141839281831940) (lf 141839281831940)) (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (node (lf 93091568025196665124454420) (lf 1736788) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 96718788228421268019740704)) (node (node (lf 1140957193) (lf 66527500738601) (lf 1140957193) (lf 1140957193)) (node (lf 55528357437477) (lf 3408169) (lf 55528357437477) (lf 55528357437477)) (lf 35737953542185) (lf 1941713)) (node (node (lf 117108525670547) (lf 974931) (lf 117108525670547) (lf 117108525670547)) (node (lf 89464347826477860678565896) (lf 3522881) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 101716973658265) (lf 14497259716)) (node (node (lf 84628054252200188107194376) (lf 113643749955258445950943288) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228243495) (lf 3375481) (lf 4228243495) (lf 4228243495)) (lf 12953559221) (lf 119311307448473))) (node (node (node (lf 22541666164741) (lf 15839568068) (lf 22541666164741) (lf 22541666164741)) (node (lf 35736342732825) (lf 3514795) (lf 35736342732825) (lf 35736342732825)) (node (lf 12349513876) (lf 2031736) (lf 12349513876) (lf 12349513876)) (lf 869298094524989600)) (node (node (lf 10134659219) (lf 59930565189677) (lf 10134659219) (lf 10134659219)) (node (lf 1368103) (lf 3375413) (lf 1368103) (lf 1368103)) (lf 66524816023593) (lf 184723389874192)) (node (node (lf 117110136316053) (lf 13651122103079349665842) (lf 117110136316053) (lf 117110136316053)) (node (lf 96768366002312) (lf 3244363) (lf 96768366002312) (lf 96768366002312)) (lf 7084382990303170461848) (lf 1777753)) (node (node (lf 119309428007061) (lf 113643749955257345633878072) (lf 119309428007061) (lf 119309428007061)) (node (lf 1450033) (lf 3473785) (lf 1450033) (lf 1450033)) (lf 12685058205) (lf 16711884953))) (node (node (node (lf 92919001391241) (lf 66527500755045) (lf 92919001391241) (lf 92919001391241)) (node (lf 10805813401) (lf 3162383) (lf 10805813401) (lf 10805813401)) (lf 93696104730989123407855638) (lf 15369576645)) (node (node (lf 29139004497941) (lf 1957999) (lf 29139004497941) (lf 29139004497941)) (node (lf 10847144912193109418018) (lf 3522869) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 101717107974313) (lf 5704933395)) (node (node (lf 7822122132367603810436) (lf 7852564565) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3154485291) (lf 3473749) (lf 3154485291) (lf 3154485291)) (lf 1414163271698956314) (lf 66526426865689)) (node (node (lf 10604470418) (lf 1941693) (lf 10604470418) (lf 10604470418)) (node (lf 4362477609) (lf 1245208) (lf 4362477609) (lf 4362477609)) (lf 4228309039) (lf 14899871904))) (node (node (node (lf 148437157003280) (lf 8121032805) (lf 148437157003280) (lf 148437157003280)) (node (lf 1335331) (lf 3424537) (lf 1335331) (lf 1335331)) (lf 101167352037526) (lf 127008023060679)) (node (node (lf 46732801187861) (lf 13577380158383141290032) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617059377319) (lf 3391803) (lf 100617059377319) (lf 100617059377319)) (lf 101717107875993) (lf 102762089264516544363790356)) (node (node (lf 100615985504407) (lf 8121147479) (lf 100615985504407) (lf 100615985504407)) (node (lf 90673421238059478307651620) (lf 3441009) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4362575901) (lf 14564384921)) (node (node (lf 846763051944411276) (lf 3187075) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 450611) (lf 1474612) (lf 450611) (lf 450611)) (lf 105565935485086) (lf 6778806307)))) (node (node (node (node (lf 10872832132) (lf 107598678076773038304034852) (lf 10872832132) (lf 10872832132)) (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (node (lf 103916265447573) (lf 1753174) (lf 103916265447573) (lf 103916265447573)) (lf 96718788228420168508112928)) (node (node (lf 5436088337) (lf 8121032777) (lf 5436088337) (lf 5436088337)) (node (lf 55528894308389) (lf 3424553) (lf 55528894308389) (lf 55528894308389)) (lf 66524816023605) (lf 1941701)) (node (node (lf 99516339658901) (lf 811091) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716705222823) (lf 3408201) (lf 101716705222823) (lf 101716705222823)) (lf 136901614280873) (lf 14497259668)) (node (node (lf 101715094462613) (lf 113643749955258445950812216) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702699) (lf 3408249) (lf 11879702699) (lf 11879702699)) (lf 12953559213) (lf 136903762026649))) (node (node (node (lf 22541666230281) (lf 15973802182) (lf 22541666230281) (lf 22541666230281)) (node (lf 10625473221738958618640) (lf 3547567) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12617949332) (lf 1613893)) (node (node (lf 1220629) (lf 7315693613) (lf 1220629) (lf 1220629)) (node (lf 30239321546787) (lf 3391797) (lf 30239321546787) (lf 30239321546787)) (lf 66524816023577) (lf 1712329)) (node (node (lf 99516339626117) (lf 8121131109) (lf 99516339626117) (lf 99516339626117)) (node (lf 101166412513416) (lf 3178833) (lf 101166412513416) (lf 101166412513416)) (lf 9150418326558640242840) (lf 66526426882133)) (node (node (lf 7969822190145161576584) (lf 2040024) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737416605737) (lf 3539321) (lf 35737416605737) (lf 35737416605737)) (lf 12684992669) (lf 51133398294557))) (node (node (node (lf 110512261243017) (lf 8121032807) (lf 110512261243017) (lf 110512261243017)) (node (lf 106113677861009) (lf 3211535) (lf 106113677861009) (lf 106113677861009)) (lf 855785096552431766) (lf 15369674949)) (node (node (lf 46731190542357) (lf 1958062) (lf 46731190542357) (lf 46731190542357)) (node (lf 96218610196643) (lf 3359031) (lf 96218610196643) (lf 96218610196643)) (lf 101717107974297) (lf 1744981)) (node (node (lf 30238247673875) (lf 7852564533) (lf 30238247673875) (lf 30238247673875)) (node (lf 7181017131) (lf 3490133) (lf 7181017131) (lf 7181017131)) (lf 1548349) (lf 66526426767385)) (node (node (lf 103914654638229) (lf 1933500) (lf 103914654638229) (lf 103914654638229)) (node (lf 106114751766697) (lf 1277980) (lf 106114751766697) (lf 106114751766697)) (lf 4228309023) (lf 14497218720))) (node (node (node (lf 1302673) (lf 7047258185) (lf 1302673) (lf 1302673)) (node (lf 11409866915) (lf 3522841) (lf 11409866915) (lf 11409866915)) (lf 1515577) (lf 99135754527527676485877828)) (node (node (lf 99516071190675) (lf 974965) (lf 99516071190675) (lf 99516071190675)) (node (lf 127005875314855) (lf 3375425) (lf 127005875314855) (lf 127005875314855)) (lf 106115288703145) (lf 102762974708232082422267924)) (node (node (lf 118209782161559) (lf 8121147447) (lf 118209782161559) (lf 118209782161559)) (node (lf 90673421238059478307602444) (lf 3482023) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 4094074925) (lf 14564368585)) (node (node (lf 846764701413179532) (lf 3195139) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 93091568025198314593337380) (lf 1490998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 96716463925156082222497824) (lf 57731139264581)))) (node (node (node (node (lf 4630618117) (lf 15839568068) (lf 4630618117) (lf 4630618117)) (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (node (lf 12617973941) (lf 1867876) (lf 12617973941) (lf 12617973941)) (lf 869299194305118368)) (node (node (lf 11879456905) (lf 66527500509225) (lf 11879456905) (lf 11879456905)) (node (lf 55528894341157) (lf 3457321) (lf 55528894341157) (lf 55528894341157)) (lf 66524279119913) (lf 1613965)) (node (node (lf 99516071190661) (lf 811059) (lf 99516071190661) (lf 99516071190661)) (node (lf 828759099802173576) (lf 3162443) (lf 828759099802173576) (lf 828759099802173576)) (lf 136901614280857) (lf 14295793812)) (node (node (lf 88520954929289) (lf 113643491687329514818043960) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819243183) (lf 3424633) (lf 12819243183) (lf 12819243183)) (lf 12953559197) (lf 16711885001))) (node (node (node (lf 40134926082057) (lf 15973802150) (lf 40134926082057) (lf 40134926082057)) (node (lf 10805829785) (lf 3383707) (lf 10805829785) (lf 10805829785)) (lf 1499191) (lf 55531042054213)) (node (node (lf 46730922074131) (lf 1941733) (lf 46730922074131) (lf 46730922074131)) (node (lf 30239724216359) (lf 3473717) (lf 30239724216359) (lf 30239724216359)) (lf 66524279021593) (lf 5839167571)) (node (node (lf 117110136348821) (lf 8121131093) (lf 117110136348821) (lf 117110136348821)) (node (lf 101166882300040) (lf 3375445) (lf 101166882300040) (lf 101166882300040)) (lf 9150449853405299277976) (lf 66526426865737)) (node (node (lf 1269787) (lf 2039992) (lf 1269787) (lf 1269787)) (node (lf 3288703017) (lf 3416479) (lf 3288703017) (lf 3288703017)) (lf 1564735) (lf 14967029918))) (node (node (node (lf 1206980094371930116) (lf 66527500755017) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 10805780625) (lf 3358995) (lf 10805780625) (lf 10805780625)) (lf 104465954168998) (lf 14295801989)) (node (node (lf 46732801155093) (lf 8657936465) (lf 46732801155093) (lf 46732801155093)) (node (lf 100616656707747) (lf 3522871) (lf 100616656707747) (lf 100616656707747)) (lf 136901614297269) (lf 51132995625029)) (node (node (lf 30238650343447) (lf 7852433461) (lf 30238650343447) (lf 30238650343447)) (node (lf 11678351531) (lf 3391845) (lf 11678351531) (lf 11678351531)) (lf 4362575925) (lf 14564384981)) (node (node (lf 720662262378037388) (lf 8658034753) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 797232803100295312) (lf 1376296) (lf 797232803100295312) (lf 797232803100295312)) (lf 106115691372719) (lf 6913040483))) (node (node (node (lf 1433759) (lf 7047258153) (lf 1433759) (lf 1433759)) (node (lf 55528357404707) (lf 3178785) (lf 55528357404707) (lf 55528357404707)) (lf 66524279136309) (lf 22146793562)) (node (node (lf 117108257235091) (lf 958547) (lf 117108257235091) (lf 117108257235091)) (node (lf 1384489) (lf 3408193) (lf 1384489) (lf 1384489)) (lf 106115288703129) (lf 102762974726248130400518164)) (node (node (lf 118209782210711) (lf 7986798647) (lf 118209782210711) (lf 118209782210711)) (node (lf 1062952877763674252) (lf 3359091) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 4094074909) (lf 16711885013)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (node (lf 93091568025198314593337364) (lf 1572928) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 96718788228421268288241712) (lf 107598678076773038304280644)))) (node (node (node (node (lf 1122313) (lf 1933541) (lf 1122313) (lf 1122313)) (node (lf 35736342749209) (lf 3482023) (lf 35736342749209) (lf 35736342749209)) (node (lf 103366442524820) (lf 1884262) (lf 103366442524820) (lf 103366442524820)) (lf 869299194305052832)) (node (node (lf 82814444134824463330082835) (lf 1941613) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 55528357404677) (lf 3391789) (lf 55528357404677) (lf 55528357404677)) (lf 66524279119897) (lf 1941645)) (node (node (lf 117108257235077) (lf 679987) (lf 117108257235077) (lf 117108257235077)) (node (lf 101166882300070) (lf 3195211) (lf 101166882300070) (lf 101166882300070)) (lf 136901614182553) (lf 118761685827734)) (node (node (lf 101715631349909) (lf 113643749955258445145505848) (lf 101715631349909) (lf 101715631349909)) (node (lf 16040452263) (lf 3449251) (lf 16040452263) (lf 16040452263)) (lf 12685058221) (lf 14564270233))) (node (node (node (lf 110512261111941) (lf 15503769766) (lf 110512261111941) (lf 110512261111941)) (node (lf 106113677893785) (lf 3178765) (lf 106113677893785) (lf 106113677893785)) (lf 93696104730989123407855654) (lf 14295834821)) (node (node (lf 46731190509587) (lf 1941677) (lf 46731190509587) (lf 46731190509587)) (node (lf 56628540153895) (lf 3506485) (lf 56628540153895) (lf 56628540153895)) (lf 106115288719541) (lf 6107603027)) (node (node (lf 6641530511650192507012) (lf 8121131061) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1400875) (lf 3391829) (lf 1400875) (lf 1400875)) (lf 1414164371881738282) (lf 48933972287513)) (node (node (lf 6107127827) (lf 16711876792) (lf 6107127827) (lf 6107127827)) (node (lf 4362477613) (lf 3383707) (lf 4362477613) (lf 4362477613)) (lf 4362592311) (lf 14899937488))) (node (node (node (lf 11611119757) (lf 66527500754985) (lf 11611119757) (lf 11611119757)) (node (lf 12953329817) (lf 3375385) (lf 12953329817) (lf 12953329817)) (lf 104465954168982) (lf 1630279)) (node (node (lf 46731190509573) (lf 13577380159482921549872) (lf 46731190509573) (lf 46731190509573)) (node (lf 127004935774371) (lf 3359035) (lf 127004935774371) (lf 127004935774371)) (lf 136902151184567) (lf 102762974726248130400632900)) (node (node (lf 100615582834835) (lf 8121147495) (lf 100615582834835) (lf 100615582834835)) (node (lf 26941055131685) (lf 3457381) (lf 26941055131685) (lf 26941055131685)) (lf 4362575917) (lf 16711885015)) (node (node (lf 846764701413228684) (lf 3162371) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 434227) (lf 1409068) (lf 434227) (lf 434227)) (lf 106115691372703) (lf 7181475939))) (node (node (node (lf 11678236816) (lf 66527500738633) (lf 11678236816) (lf 11678236816)) (node (lf 29140078370853) (lf 3162407) (lf 29140078370853) (lf 29140078370853)) (lf 66524816023607) (lf 1712325)) (node (node (lf 99516339626131) (lf 974947) (lf 99516339626131) (lf 99516339626131)) (node (lf 89464347826477860678582308) (lf 3440961) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 136902151184565) (lf 119311307415701)) (node (node (lf 1253401) (lf 113643749955258445950943320) (lf 1253401) (lf 1253401)) (node (lf 1062952877965025420) (lf 3252619) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 4094009373) (lf 14564368537)) (node (node (lf 10671579287) (lf 3227907) (lf 10671579287) (lf 10671579287)) (node (lf 93091568007182266614972436) (lf 1638472) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 96718788228421268288241696) (lf 107598678076773038304280612)))))
set_option maxRecDepth 65536 in
private def p66986 : Prog := (q (q (q (q (q (q (q (q (w 0x6e60dc823d0379 0xaaa0dec1410209 0xb2211ec2e305da 0x40ce827f05be) (w 0xab416d82d685bf 0xb9e17382be85b7 0xbbc159430b85ca 0x50e0a1826c85df)) (q (w 0x9ba177c2ef05c1 0xa2c175430d83c6 0xac61588265061f 0x3ea188c0a501f5) (w 0x25400f409f813e 0xad614582b4812b 0x98a189c1dd0385 0xc5613a824d0396))) (q (q (w 0x9920c8c1910411 0x98218bc28305c6 0x602160c2c1061e 0x86413a82610616) (w 0xc3e0d681ba8303 0xbb416a43198396 0x2e40ba811285db 0x44e16d82008173)) (q (w 0x71a0bac30b0305 0x5bc0bd430b8332 0xc760b381048637 0x98a18fc1ab03e5) (w 0x5a4082432182ea 0xc6e08f831a8647 0x3ea192c22504d1 0x7d40ff42db85b6)))) (q (q (q (w 0x55407d43278496 0xcae127832981ee 0x7f2196c05b0615 0x7020dac249036a) (w 0x2ec106432f831e 0x66405d820e841b 0xcce0c981c08663 0xb2c045800d0351)) (q (w 0x641488279053a 0x8c05f80c101c2 0x22e11e80fa8047 0x43a070c23d01f9) (w 0x9a2057c25d015e 0x4620d4c2670476 0xbec178823b80b6 0x236046809484cf))) (q (q (w 0x46c08f812b04cd 0x394012801e812b 0xa62012c0cb018e 0xbea063c17b05ce) (w 0x2240b782f10266 0xa1415f818302fa 0x1c20bdc1a905ca 0x81c182407f80fe)) (q (w 0x43a148c22104cf 0xa4c00c80ad02e2 0x96c000827b04fa 0x15607c805300aa) (w 0x8220b8c01701bd 0x384134429d8326 0xcb417d42cb849e 0xb9e12b825b060e))))) (q (q (q (q (w 0xc14196c22d040d 0xcde1048304866b 0xbdc19cc22f04e5 0xcf60a9815b0677) (w 0xc640fd818b066d 0xb8c169824904ca 0xa34141828905ba 0x3f415482ab055e)) (q (w 0x6b40e5825904aa 0x79e0f3831e83f7 0x79a154c0570005 0x63417f8319812e) (w 0xc7e17e812705e2 0x3dc19e81fb0246 0x62403280c4867f 0x2ec0b180f30232))) (q (q (w 0x7d4052830705ee 0xb7415782490202 0xb34169828d0512 0x96412a833f0376) (w 0xbd408d81ad0396 0xbc408e82fb024a 0x7ec09182fd024e 0x81c18280f7067a)) (q (w 0x80c13a831e80cb 0xb8c16b825f04ca 0xaac1568283050e 0xbdc10c80a50202) (w 0x89c116822f060a 0x96412a80f700ca 0x1ea032c33d0396 0x5940478273034e)))) (q (q (q (w 0x3bc04283208203 0x8bc03d82f704ea 0x1fa0b1c271034e 0x69408b807500ae) (w 0xc1417d82090272 0xbd4052816d02de 0xafc04f80fb02fa 0xb9414182850556)) (q (w 0x9d418a80ef05c6 0x9cc0b582f70122 0x40417e812302c6 0xe401a82f305e2) (w 0x3dc19e80650056 0x15e0e5825904aa 0x37403680cf02a1 0x98a032c01700f2))) (q (q (w 0xb9c17f406d81c2 0x7240e881cd05e2 0x1e610c830480eb 0x1e403fc22d0409) (w 0xa2416981bb0316 0x3dc07e82cb055e 0x90401c815d04aa 0x1e602b830300ea)) (q (w 0xbd417880bb0475 0x1e408d8125024e 0x95c12d830705f6 0x1aa03cc0570606) (w 0x7c049801103b2 0x16c05c811702ee 0xbd417d82f105fa 0x49408e81270246)))))) (q (q (q (q (q (w 0x85c17a40118236 0x45c1858139060e 0x5b40b782fb00b6 0x98417e808502fe) (w 0xbc417f831903ce 0x1b40e481d1039a 0xa0c17182bd00f2 0xc0c00880fd0556)) (q (w 0xe412a80f700ae 0x9d417e401f82ba 0x854132405b8632 0x7a035c257039a) (w 0xb8c03582ff00b6 0x3dc07e82ab0506 0x44179815d0072 0xbe412a80570606))) (q (q (w 0x7441098264803f 0xb8c12b801f05e2 0x4407e82ab0506 0x95407b80570606) (w 0xbe4179815d0072 0x82c0738232803f 0x15c1818199041e 0x63403f830480b7)) (q (w 0x99412081bb0316 0x16c17f81cd0446 0xb8c169801f060e 0xaac15782830512) (w 0xbcc0ae803901fa 0xc0c008825501ee 0x7f200fc2f900ae 0xbdc0c680a505b6)))) (q (q (q (w 0x8b4117833d060a 0xe612a80f7044e 0x440b2822304e6 0x8fc17f80570606) (w 0x1b6089832a80b7 0x1e617b816b04e5 0xc140c6806d014a 0x4412a8039040e)) (q (w 0xcd201cc0570606 0x16c17e8039043e 0x19201cc2ff047e 0x294133405b82d6) (w 0x58c02d82f700cb 0xaac19480fd0056 0xb8c1468283056e 0x1fe0aa80f705c2))) (q (q (w 0x1fc049c27504c5 0x63419b409f8022 0x59413940b98316 0x95404f82fd01bb) (w 0x7c01c80570606 0x27e17f81cd05f2 0xcf4182831105ed 0x27c070c22d045e)) (q (w 0x99417182830556 0x95407b80390446 0xbe402b83030022 0xe617f81cd003e) (w 0x954194806500f1 0x19602b83030022 0x96c183833105f5 0x24e049807984ae))))) (q (q (q (q (w 0xbd4148827504d1 0xaac14182e30126 0xc0c008825500ca 0xe400f82f900ae) (w 0x9a411e832a80cb 0xbdc13a8219014a 0x194116822f060a 0x15c181801104aa)) (q (w 0x2440f9406585f2 0x7240e882f10356 0x19601c801f00ca 0x9940e8831905e1) (w 0xa1c16b81ff047e 0x86405280fb055a 0x8b4117830505ee 0x3dc19e8273044e))) (q (q (w 0x15c181801104aa 0x24e07b80e08123 0xbd400b80f301bd 0x27e05280a305ee) (w 0xbc400b808f00f5 0x56c015803505ee 0x95407b80fb01fe 0x27c0c88304802f)) (q (w 0xa0c1558093002e 0xbf40b2809105c6 0x4400f803900ca 0xbe412a80570606) (w 0x5e0f2826a8023 0x75c0dd81ad0605 0xbfc13580b90392 0xabc14482d3002e)))) (q (q (q (w 0x7a4135401f84aa 0xc3a01ac03505e2 0x75c17f8303031a 0x7c07e403983ca) (w 0xc2419e825501ee 0xe200fc2f90022 0x90c0dd40398392 0xd400f40578402)) (q (w 0x7e17c80110612 0xd617b805b05e5 0x16e0c6821b0405 0x16c00bc01705fd) (w 0xab4052828705ae 0x8bc049830505ee 0x95400f8227045a 0x7e008830905f2))) (q (q (w 0x7c02dc11b04d9 0xe2008c0110612 0x80c16b828705a2 0x7e0c68251044e) (w 0x30410182ed0541 0x8bc17b80ef0142 0x31c0304039844e 0xbcc17b808901d6)) (q (w 0x9cc0a9816902ce 0x15a032c00d039e 0x15e12882cf05aa 0x284132823f0401) (w 0x59c17e82f70252 0x9040dd407b82c2 0x4a4143826505a2 0x58403d82fd05ae))))))) (q (q (q (q (q (q (w 0x1ee128801104e6 0x97a047c22905bd 0x58417e825104ea 0xb240ce40918022) (w 0x6dc13f81eb0502 0x90c0fb81f90002 0x15c1008037005e 0xbe16a82cf04a2)) (q (w 0xc1c18180b70129 0xec12b82590006 0x6f40848091008a 0x46c008812b05e2) (w 0xbf40b08104806f 0x46c0e680370123 0x23c0da40378022 0x90c12381af0362))) (q (q (w 0x6e4053809d0482 0xac17b808f8376 0xb540178109063a 0xa3414182dd059e) (w 0xbcc01b82e105c6 0x944008811b0646 0xba01bc1cd031a 0xb7416782d5011e)) (q (w 0xb84171828d0506 0x174012402f84a2 0xc0c05d8119022a 0x96c12c830705f6) (w 0xbdc017826500d6 0x42418e82f30056 0x63412880110646 0x9ca012c037039a)))) (q (q (q (w 0x6e412181b5044e 0x4401581030376 0x17616a82cf04a2 0xbcc17b8033005d) (w 0x174085816902ce 0xb8c146828305ba 0x3e412d826505c2 0x4c40a082fb05e2)) (q (w 0x6341288011004a 0xce2012c037039a 0x8ac101403782ce 0xb5401b82f70142) (w 0x96c13282e30506 0x7340c682510022 0xbca02ec02505ea 0x4cc0b482f10066))) (q (q (w 0x4401581090216 0x1ec01782f680d7 0x5a4138816705e6 0xe4139402f8022) (w 0x4cc17e82f1001a 0x1ac0178105025e 0x7340c682510022 0x17417d802505ea)) (q (w 0x46c0948090805f 0x4401282f5005e 0x9402d8308804b 0x9ac00f8272805f) (w 0x30200fc0250612 0xbd407582f1001a 0x9b40a182f7028a 0x7c0b0816705fa))))) (q (q (q (q (w 0x4402b82830542 0xbc0128309031a 0xbf40b78064803f 0x51409f82fb05e2) (w 0xbdc117831d026a 0x9418480110142 0xbd200fc01f005e 0xc24008801f0286)) (q (w 0x5a4139401f804a 0x34019803905e6 0x51409f82f105fa 0x50c17a826d0236) (w 0xc240c682510022 0x724135402f804a 0x94184802f003e 0x41200fc3350436))) (q (q (w 0x8b40c840258276 0xe600f82ff005f 0x67202bc1a104e5 0x9c037824903ee) (w 0xb1c000802d0362 0x64149827d04f6 0xb7402a811102e6 0xb8414682950566)) (q (w 0x2c00481d104ca 0x3e412d80ad0156 0x4bc09e82fb05e2 0x4fc136400984a2) (w 0xbda005c2210612 0x584139822f01da 0x2405f40198022 0xba414382a50182)))) (q (q (q (w 0x4bc17d825b04ca 0x4f417881d104a2 0xcea004c13f0612 0x41400c80090142) (w 0xe4182800b02c2 0x46c08240098022 0x2600881610012 0x584004802505e9)) (q (w 0x83417d40098022 0x5f411b816f0462 0xbda005c15701de 0xc1c0058019806e) (w 0xbf413a8011064e 0x59c139400b8012 0x2c113822b05ee 0xa1416a82bf05b2))) (q (q (w 0x6a417182e50506 0x2417e801104ea 0xb60ba81a88017 0x21404481e705e1) (w 0x96403c8302806f 0x2e10c800a80ab 0x16602c80e502f1 0x2d408c8115018a)) (q (w 0x42401d80450006 0x4ac17d82f10026 0xbfc008811b023e 0x16e00482fd003e) (w 0x2d408c80590229 0x17607180d480b3 0x84414682e104c9 0x2dc08783070566)))))) (q (q (q (q (q (w 0x96c02e809b0152 0x16417d80f902de 0xbbc132405985fa 0x19607c816f021e) (w 0x11400180590199 0x5040b381090076 0xbfc0088013037a 0x16c1268009003e)) (q (w 0x974108806480b3 0x2dc05a830705f6 0x86413240658152 0x43c159828d05c2) (w 0x1ae07c816f04b6 0x22413a80ef0059 0xbcc0a982f70422 0xc8c082831d060e))) (q (q (w 0x1ac17d81310176 0x2417e80110152 0x164178805b049a 0xa4007805080d7) (w 0x4641918109018a 0xbfc00881b30262 0x35c00c400f803e 0xadc15f814f0636)) (q (w 0xa5c14c828d050a 0x5640b780f90022 0x6600482fd0112 0x6403080070191) (w 0xbec17880890066 0x2c02c806b001e 0x1e00482fd00b6 0x55c17b822f02e1)))) (q (q (q (w 0xb8414682b7029e 0x26c067821904ca 0x42c01f804b0006 0x96c00382f302d2) (w 0x3c17d80f902de 0x2417e801100d6 0x1e02c805b049a 0x26c139822f00b9)) (q (w 0x30c01f804b0006 0x440b483230216 0x2240c0400b800e 0x5bc12d800b05e6) (w 0x16c126800905fa 0x1c074805905e2 0x15413a83208017 0x41417981530112))) (q (q (w 0x2c17d81310646 0x164178800701d2 0xbf400f82ff0022 0x1e02d824d0012) (w 0x11400180b30195 0x79c04681090076 0x74417880130282 0xbfc1968305000e)) (q (w 0xc22003c011003e 0x1e00880070286 0x5ea005c2750059 0x4a40ac827501e2) (w 0xe41828221001f 0xbd400482fd0022 0x45417d4013800e 0x88401783048033))))) (q (q (q (q (w 0x1c17a801f05fe 0xb9c1728260805f 0xafc1788303050a 0x60c0e481d10396) (w 0x4a40178275005a 0xbfc1368309049a 0xbdc0758159003e 0x1c17a800905fa)) (q (w 0x60c03a82c08067 0x9a01cc24d005a 0x2c40ce805300de 0x9dc14f82c50002) (w 0x7d400a828f04f2 0x840028243048a 0x30405f80d101a6 0x36406d81ff0406))) (q (q (w 0xa5415382d50546 0xafc1468283050a 0x8ac10e82bb057a 0x5b40b780188003) (w 0xbc0e88268800b 0xbac15a80ae802b 0xc1c13080f902de 0x18c185807505f6)) (q (w 0x72c17883030266 0x4a412681c903a2 0x5f401182388033 0x416c82a5010e) (w 0x55c1428287005a 0x3c417282e90142 0x26400a830505ee 0x89c116822f0032)))) (q (q (q (w 0x9cc13a800305e2 0xbcc01f80430096 0x4a4126801f05fe 0x1c17a800905fa) (w 0x42c0158105005e 0x9d400c40018022 0x41408580010026 0xbf400f82ff0022)) (q (w 0xbc00382f50012 0x72c01c83028003 0xbdc075800f04ea 0xbf40a982f50252) (w 0x59c17980370066 0x44017800102d2 0x2417e801f05fe 0x7c00b4001800e))) (q (q (w 0x61a000c0010612 0x74041800781ea 0x7540f881ed0036 0x26042808905fa) (w 0x6c00e8081000d 0x10403b814900e2 0x71400482f3009a 0x69c11781a30382)) (q (w 0x4180827300ae 0x522003c05f010a 0x702004c16901ba 0x774007c1f3033e) (w 0xbf40b0814b0023 0x9c400482f30112 0x4180805f000e 0x77c0074007810a)))))))) (q (q (q (q (q (q (w 0x70403481c48013 0x5600482f08027 0x4180810d000e 0x9ca003c0bd010a) (w 0x1340b481c50346 0xbcc00781dd029a 0xbc405e82fd0112 0x418080850012)) (q (w 0x6612c8264802f 0xa0c0ea82e30606 0x3fc155800f0037 0x74c17980a30062) (w 0xbfc06e8305044a 0xc040c781a30326 0x93c07b80850002 0xc0c1128018803b))) (q (q (w 0x7240ed81d505fe 0xaac14182e30033 0x7040e2802b01fa 0x3dc19e824f003a) (w 0x4bc09b82f90612 0xbec00482f1002e 0x2140008301000e 0x22417e40078236)) (q (w 0x5e026813b05e6 0x93c00ec2b101f9 0x5c17c80f7067a 0xbfc18182590446) (w 0xac17881db03aa 0x7040e280130392 0xbd408d80010602 0x6fc0f94013800e)))) (q (q (q (w 0x2200bc19f010a 0x7e0008301010a 0x3ec01880a50069 0x3dc15582b901fa) (w 0x7c178801b0043 0x46c00b81c30392 0x87c0d1827302a6 0xc14125818f05fe)) (q (w 0x418080130326 0xbcc04482f0802f 0x5840b4814105fa 0x68c139801705f2) (w 0x1e00382f50026 0xc0400380110611 0x7b2003c0850002 0x6840c281f10106))) (q (q (w 0x3c0ea800704e2 0x460008301010a 0xa0c171822304c9 0x93c09380fd0556) (w 0xbcc17c803101ee 0x9cc06e815302c2 0x76c17f81c90022 0xc240ea830304b2)) (q (w 0xc04042800f03ba 0x1fc13240118002 0xc0c12c81c9049e 0x224179812b03aa) (w 0xc24111801105fa 0x3c0ed82ff03ba 0x4e0008301010a 0xbe40b4804d020d))))) (q (q (q (q (w 0xbf404482f30026 0x1c00083010022 0x93c0458264800f 0xc040f0832e8023) (w 0x1c00a40138002 0x1e0008301010a 0xc0402481df0385 0x19415440158002)) (q (w 0xbec09c8115022e 0xafc0bf816d02de 0x6540d482e5050a 0x5e0e181c50392) (w 0x2340bf80b30009 0xa0c00482bd00ce 0xf407e80030556 0x3dc00b802b008e))) (q (q (w 0xb2a001c123049e 0xccc0e281c90056 0x9d400183050326 0x418082230246) (w 0x3dc00982ff000e 0xe00a82f9067a 0xc22002c1470619 0x418080050006)) (q (w 0x7040c5806c8007 0xc9413081c9047e 0xca4155828305c6 0x9d412781210146) (w 0xc17a80010602 0xbe400982ff0446 0x8b414e4003802a 0xc240f1826a800b)))) (q (q (q (w 0xc0419683050006 0x25c00440038002 0x4180800305fa 0xc4c081826e8007) (w 0xcbc17f400983ba 0x9d401681c903a6 0x2418482190256 0x59c17e82f701de)) (q (w 0x1c000830102c2 0x2a004c00305e2 0xa6a005c0ef0256 0x3417580610516) (w 0x9417a812d0032 0x92c10c800b05fa 0x76c015830905fe 0x7040e281c903ba))) (q (q (w 0x9cc11781a305ee 0x1c00083010012 0xbca003c00305e2 0xbdc0e2815f009a) (w 0x54c139822f0346 0x1e0008301000e 0x86409382590021 0x7740ea83090606)) (q (w 0xbdc0e080a50392 0x4180822f0346 0xcf407b800305e2 0x72004c00705f2) (w 0xc0c093822304b2 0x76c0ea830905fe 0x418081c903ba 0xcf407b800305e2)))))) (q (q (q (w 0x2e00382f904a6 0x99411f823503f9 0xb0c17182d70336 0xaac1568283050e) (w 0x74c11180fd0596 0xcf407b82f1024e 0x62c17f82f904a6 0x1f40f681c7032e)) (q (w 0x13c014819f03de 0x1cc00381c1032a 0xc0048273001e 0xc04015800b065e) (w 0x9ac184400d8002 0x2e015800b001a 0x88c12c83170041 0xc2417f8303024e))) (q (w 0xc4c0e481db03aa 0x94c004800b0386 0xc0400382f9067a 0xe00182f10002) (w 0xc0400180050609 0x2 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok66986 : (runProg 5 (evenMask 217) (s66986,get4 s66986 0) p66986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h48 h63 h82 h89 h116 h120 h122 h123 h125 h126 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3937 u63 63) u127 127)
  have u67 := (R (R Z3938 u63 63) u127 127)
  have u29 := (R (R (R Z4064 u63 63) u93 93) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u39 := (R (R Z4130 u63 63) u127 127)
  have u103 := (R (R Z4131 u63 63) u127 127)
  have u112 := (R (R (R Z4152 u48 48) u63 63) u127 127)
  have u56 := (R (R (R Z4164 u63 63) u120 120) u127 127)
  have u102 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109) u117 117)
  have u38 := (R u102 Z1905 102)
  have u110 := (R u126 (R u112 (R u102 Z2369 102) 112) 126)
  have good : Claims4 f s66986 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z2565,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u71 Z745 71),Z3322,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1313,(R (R Z4139 u63 63) u127 127),Z1313,Z1313⟩,Z1631⟩,⟨⟨(R u7 Z335 7),Z2662,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z877,Z3509,Z877,Z877⟩,Z1405,(R u102 (R u101 Z1934 101) 102)⟩,⟨⟨Z473,(R u57 Z2921 57),Z473,Z473⟩,⟨Z996,Z3619,Z996,Z996⟩,Z1434,(R (R (R Z2164 u105 105) u110 110) u122 122)⟩,⟨⟨Z572,Z3074,Z572,Z572⟩,⟨(R u7 Z1146 7),Z3858,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z1539 126),Z2264⟩⟩,⟨⟨⟨Z155,(R (R (R Z2592 u82 82) u113 113) u122 122),Z155,Z155⟩,⟨Z770,Z3337,Z770,Z770⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R Z4166 u63 63) u127 127),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,(R Z1658 u128 128)⟩,⟨⟨(R u65 Z415 65),Z2760,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z917,Z3563,Z917,Z917⟩,Z1412,(R (R (R Z2033 u38 38) u39 39) u48 48)⟩,⟨⟨Z482,(R (R u57 Z2929 57) u61 61),Z482,Z482⟩,⟨(R (R Z1019 u82 82) u116 116),Z3665,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,Z1441,Z2223⟩,⟨⟨Z588,Z3078,Z588,Z588⟩,⟨Z1182,Z3862,Z1182,Z1182⟩,(R u126 Z1545 126),(R u112 Z2268 112)⟩⟩,⟨⟨⟨Z184,Z2649,Z184,Z184⟩,⟨(R u112 Z797 112),Z3382,(R u112 Z797 112),(R u112 Z797 112)⟩,Z1364,(R u102 Z1750 102)⟩,⟨⟨Z452,Z2806,Z452,Z452⟩,⟨(R Z943 u3 3),Z3570,(R Z943 u3 3),(R Z943 u3 3)⟩,Z1422,(R u57 Z2074 57)⟩,⟨⟨Z488,(R u57 Z2954 57),Z488,Z488⟩,⟨(R u29 Z1025 29),Z3712,(R u29 Z1025 29),(R u29 Z1025 29)⟩,(R (R u29 Z1472 29) u61 61),Z2239⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u126 (R u125 Z3193 125) 126),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u56 Z1200 56),(R (R Z3959 u63 63) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u29 Z1564 29),(R (R u112 (R Z2485 u110 110) 112) u128 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u56 Z2658 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z811,Z3434,Z811,Z811⟩,(R (R Z1391 u89 89) u123 123),Z1799⟩,⟨⟨Z459,(R u56 Z2885 56),Z459,Z459⟩,⟨Z948,Z3591,Z948,Z948⟩,Z1428,Z2139⟩,⟨⟨Z525,(R u57 Z3002 57),Z525,Z525⟩,⟨Z1098,Z3828,Z1098,Z1098⟩,(R u29 Z1503 29),(R u112 Z2256 112)⟩,⟨⟨(R Z703 u110 110),Z3318,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z4033 u63 63) u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R (R Z1603 u93 93) u127 127),(R u57 Z2497 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z2567,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u71 Z751 71),Z3331,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1326,(R (R Z4146 u63 63) u127 127),Z1326,Z1326⟩,Z1632⟩,⟨⟨(R u7 Z343 7),(R u56 Z2664 56),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z879,Z3510,Z879,Z879⟩,Z1407,(R u102 (R u101 Z1937 101) 102)⟩,⟨⟨Z478,(R u57 Z2926 57),Z478,Z478⟩,⟨Z1001,Z3653,Z1001,Z1001⟩,Z1435,(R (R (R Z2166 u105 105) u110 110) u122 122)⟩,⟨⟨Z575,Z3075,Z575,Z575⟩,⟨(R u71 Z1158 71),Z3859,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u126 Z1541 126),Z2265⟩⟩,⟨⟨⟨Z158,(R (R (R Z2641 u113 113) u116 116) u123 123),Z158,Z158⟩,⟨(R Z780 u48 48),Z3339,(R Z780 u48 48),(R Z780 u48 48)⟩,(R (R (R Z1339 u82 82) u89 89) u122 122),Z1712⟩,⟨⟨Z440,(R u56 Z2766 56),Z440,Z440⟩,⟨Z919,Z3564,Z919,Z919⟩,Z1413,(R u112 (R u102 Z2048 102) 112)⟩,⟨⟨Z483,(R u57 Z2948 57),Z483,Z483⟩,⟨(R (R Z1020 u82 82) u116 116),Z3689,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,Z1444,Z2226⟩,⟨⟨Z597,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z597,Z597⟩,⟨Z1193,Z3864,Z1193,Z1193⟩,(R u126 Z1546 126),Z2336⟩⟩,⟨⟨⟨Z187,(R u56 Z2652 56),Z187,Z187⟩,⟨Z801,Z3384,Z801,Z801⟩,(R Z1388 u89 89),(R u102 Z1755 102)⟩,⟨⟨Z453,(R (R (R (R Z2856 u103 103) u117 117) u120 120) u127 127),Z453,Z453⟩,⟨Z944,Z3572,Z944,Z944⟩,Z1423,Z2117⟩,⟨⟨Z496,(R u57 Z2955 57),Z496,Z496⟩,⟨(R u29 Z1032 29),Z3713,(R u29 Z1032 29),(R u29 Z1032 29)⟩,Z1500,Z2243⟩,⟨⟨Z690,(R (R u126 (R (R Z3210 u110 110) u122 122) 126) u128 128),Z690,Z690⟩,⟨Z1219,(R (R Z3979 u63 63) u127 127),Z1219,Z1219⟩,(R u29 Z1565 29),(R (R u112 (R Z2487 u110 110) 112) u128 128)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u56 Z2659 56),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z3439,(R (R (R Z859 u82 82) u89 89) u113 113),(R (R (R Z859 u82 82) u89 89) u113 113)⟩,Z1394,Z1839⟩,⟨⟨Z469,(R u57 Z2914 57),Z469,Z469⟩,⟨Z952,Z3614,Z952,Z952⟩,Z1431,Z2141⟩,⟨⟨Z529,(R u57 Z3003 57),Z529,Z529⟩,⟨Z1102,Z3830,Z1102,Z1102⟩,(R u29 Z1505 29),(R u112 Z2260 112)⟩,⟨⟨(R Z704 u110 110),Z3319,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1310,(R (R Z4049 u63 63) u127 127),Z1310,Z1310⟩,Z1627,Z2544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z2588 u113 113) u116 116) u122 122),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z758,Z3333,Z758,Z758⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R Z4157 u63 63) u127 127),(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,(R Z1655 u128 128)⟩,⟨⟨(R u71 Z366 71),Z2667,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z882,Z3512,Z882,Z882⟩,Z1409,(R u102 (R u101 Z1938 101) 102)⟩,⟨⟨Z480,(R u57 Z2927 57),Z480,Z480⟩,⟨(R Z1017 u82 82),Z3661,(R Z1017 u82 82),(R Z1017 u82 82)⟩,Z1436,(R (R (R Z2168 u105 105) u110 110) u122 122)⟩,⟨⟨Z577,Z3076,Z577,Z577⟩,⟨(R u71 Z1163 71),Z3860,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u126 Z1542 126),(R u112 Z2266 112)⟩⟩,⟨⟨⟨Z161,(R (R (R Z2642 u113 113) u116 116) u123 123),Z161,Z161⟩,⟨(R u112 Z791 112),Z3341,(R u112 Z791 112),(R u112 Z791 112)⟩,Z1341,Z1726⟩,⟨⟨Z444,(R u126 (R u102 Z2796 102) 126),Z444,Z444⟩,⟨Z922,Z3568,Z922,Z922⟩,Z1414,(R u57 Z2067 57)⟩,⟨⟨Z485,(R u57 Z2949 57),Z485,Z485⟩,⟨(R (R Z1022 u82 82) u116 116),Z3707,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,Z1446,Z2237⟩,⟨⟨Z599,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z599,Z599⟩,⟨(R u56 Z1195 56),Z3875,(R u56 Z1195 56),(R u56 Z1195 56)⟩,Z1553,(R (R (R Z2434 u103 103) u109 109) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z2655,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u112 Z802 112),Z3401,(R u112 Z802 112),(R u112 Z802 112)⟩,(R (R Z1389 u89 89) u123 123),(R u102 Z1756 102)⟩,⟨⟨Z456,(R u56 Z2873 56),Z456,Z456⟩,⟨Z945,Z3579,Z945,Z945⟩,Z1424,Z2122⟩,⟨⟨Z499,(R u57 Z2956 57),Z499,Z499⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z3776,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R u29 Z1501 29),(R u112 Z2250 112)⟩,⟨⟨(R Z700 u110 110),(R u56 Z3282 56),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1231 u120 120),(R (R Z3998 u63 63) u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,Z1584,(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R u56 Z2660 56),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z871,Z3469,Z871,Z871⟩,Z1398,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,⟨⟨Z470,(R u57 Z2917 57),Z470,Z470⟩,⟨Z970,Z3615,Z970,Z970⟩,Z1432,Z2143⟩,⟨⟨Z538,(R u57 Z3014 57),Z538,Z538⟩,⟨(R Z1127 u82 82),Z3833,(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u29 Z1506 29),(R u112 Z2261 112)⟩,⟨⟨(R u71 Z740 71),Z3320,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1311,(R (R Z4078 u63 63) u127 127),Z1311,Z1311⟩,Z1628,Z2562⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z141,Z141⟩,⟨Z764,Z3335,Z764,Z764⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z4161 u63 63) u127 127),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R Z1656 u128 128)⟩,⟨⟨Z410,Z2753,Z410,Z410⟩,⟨Z883,Z3528,Z883,Z883⟩,Z1410,(R u102 (R u101 Z1941 101) 102)⟩,⟨⟨Z481,(R u57 Z2928 57),Z481,Z481⟩,⟨(R (R Z1018 u82 82) u116 116),Z3663,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,Z1440,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z584,Z3077,Z584,Z584⟩,⟨(R u71 Z1174 71),Z3861,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z1544 126),(R u112 Z2267 112)⟩⟩,⟨⟨⟨Z183,(R (R (R Z2644 u113 113) u116 116) u123 123),Z183,Z183⟩,⟨Z796,Z3372,Z796,Z796⟩,Z1363,(R u102 Z1749 102)⟩,⟨⟨Z447,(R u126 (R u102 Z2799 102) 126),Z447,Z447⟩,⟨Z926,Z3569,Z926,Z926⟩,Z1421,(R u57 Z2070 57)⟩,⟨⟨Z487,(R u57 Z2950 57),Z487,Z487⟩,⟨Z1023,Z3708,Z1023,Z1023⟩,(R (R u29 Z1469 29) u61 61),Z2238⟩,⟨⟨(R u29 Z618 29),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R u56 Z1197 56),Z3881,(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u29 Z1554 29),(R (R u112 (R Z2482 u110 110) 112) u128 128)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z2656,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u112 Z803 112),Z3432,(R u112 Z803 112),(R u112 Z803 112)⟩,(R (R Z1390 u89 89) u123 123),Z1765⟩,⟨⟨Z458,(R u56 Z2881 56),Z458,Z458⟩,⟨Z947,Z3589,Z947,Z947⟩,Z1427,Z2138⟩,⟨⟨Z522,(R u57 Z3001 57),Z522,Z522⟩,⟨Z1077,Z3780,Z1077,Z1077⟩,(R u29 Z1502 29),(R u112 Z2255 112)⟩,⟨⟨(R Z702 u110 110),Z3317,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z4016 u63 63) u127 127),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,Z1585,(R u57 Z2493 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2661,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z875,Z3498,Z875,Z875⟩,Z1401,(R u102 (R u101 Z1932 101) 102)⟩,⟨⟨Z472,(R u57 Z2920 57),Z472,Z472⟩,⟨Z992,Z3616,Z992,Z992⟩,Z1433,Z2158⟩,⟨⟨Z546,Z3073,Z546,Z546⟩,⟨(R Z1128 u82 82),Z3854,(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u29 Z1508 29),(R u112 Z2262 112)⟩,⟨⟨(R u71 Z742 71),Z3321,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1312,(R (R Z4113 u63 63) u127 127),Z1312,Z1312⟩,Z1629,Z2563⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p66986 ok66986)
