import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2455115 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 33539064504365) (lf 109412288176133265261609002) (lf 12080144436)) (node (lf 10134659219) (lf 98530627489893313900199942) (lf 140203773386943) (lf 14227767375)) (node (lf 1318945) (lf 102762974726248130400632900) (lf 3375461) (lf 1318945)) (node (lf 16040452267) (lf 123710025212121) (lf 98966247473176) (lf 16040452267))) (node (node (lf 882786900221427845) (lf 7084401006900703232156) (lf 15906480301) (lf 12214460470)) (node (lf 86321931657349) (lf 745551) (lf 3178765) (lf 17047388244)) (node (lf 11476983971) (lf 103367511432038939215052822) (lf 3457393) (lf 11476983971)) (node (lf 864788446912544912) (lf 7181492323) (lf 92369446043676) (lf 864788446912544912))) (node (node (lf 110511187435657) (lf 140200551833759) (lf 958563) (lf 12885450816)) (node (lf 118209782145171) (lf 15906480325) (lf 3359035) (lf 2080888)) (node (lf 127005875314855) (lf 123709622509781) (lf 10200743943) (lf 127005875314855)) (node (lf 12752183446) (lf 15839568098) (lf 17046929436) (lf 12752183446))) (node (node (lf 1302673) (lf 1613893) (lf 7852564533) (lf 14362894422)) (node (lf 32437539397651) (lf 123709085556881) (lf 3375445) (lf 32437539397651)) (node (lf 58827831877675) (lf 14832853205) (lf 1695879) (lf 58827831877675)) (node (lf 3557105689) (lf 57731273498697) (lf 11275206696) (lf 3557105689)))) (node (node (node (lf 1335431) (lf 35738221977629) (lf 16040943787) (lf 13893009460)) (node (lf 1220629) (lf 8486466157489704943750) (lf 140203706269886) (lf 917583)) (node (lf 106113677910173) (lf 102762974726248130400518164) (lf 3506533) (lf 106113677910173)) (node (lf 1450033) (lf 123710025113761) (lf 10201096216) (lf 1450033))) (node (node (lf 1122439) (lf 106115691405487) (lf 62129856897071) (lf 125356540198966)) (node (lf 117110136316053) (lf 1794253) (lf 3293455) (lf 14362280022)) (node (lf 29140078370853) (lf 972895731106496662) (lf 3506547) (lf 29140078370853)) (node (lf 3959873587) (lf 15369789603) (lf 102265050841116) (lf 3959873587))) (node (node (lf 24740957921293) (lf 106115691421873) (lf 974931) (lf 13893107776)) (node (lf 1253401) (lf 663631) (lf 3547567) (lf 1253401)) (node (lf 8486285992611741450374) (lf 123709622493385) (lf 11274616839) (lf 8486285992611741450374)) (node (lf 3691421737) (lf 1892455) (lf 102265856147496) (lf 3691421737))) (node (node (lf 1187857) (lf 97926090784102505085681668) (lf 8121147447) (lf 15436636262)) (node (lf 51129237020685) (lf 5839167571) (lf 3490133) (lf 51129237020685)) (node (lf 1417261) (lf 123709890928797) (lf 1835143) (lf 1417261)) (node (lf 8120705065) (lf 66527500755017) (lf 100067101294636) (lf 8120705065)))) (node (node (node (lf 873787397950718084) (lf 12685107381) (lf 59930565189677) (lf 125356405981236)) (node (lf 46731190542357) (lf 99135754527527676485877768) (lf 3195139) (lf 2080847)) (node (lf 88521223381137) (lf 990910679573217428) (lf 3457383) (lf 88521223381137)) (node (lf 106114751783085) (lf 1013431976714764448) (lf 116558433779736) (lf 106114751783085))) (node (node (lf 79790579942186610048679940) (lf 106115691372703) (lf 1076488969238724782) (lf 17047142454)) (node (lf 1237015) (lf 1053962173398220994) (lf 3277089) (lf 2080992)) (node (lf 1368103) (lf 48934106603593) (lf 3424633) (lf 1368103)) (node (lf 12617949332) (lf 8634112179769926238370) (lf 109961632350236) (lf 12617949332))) (node (node (lf 86321394720901) (lf 106115489988768) (lf 811059) (lf 125357211287616)) (node (lf 119307280507029) (lf 1712335) (lf 3408201) (lf 119307280507029)) (node (lf 96768366002312) (lf 8255152219) (lf 12080701492) (lf 96768366002312)) (node (lf 4362526745) (lf 108203214782563847118569510) (lf 109962437656616) (lf 4362526745))) (node (node (lf 10805715081) (lf 125907571875973) (lf 113643749955258445950943320) (lf 2080835)) (node (lf 1302559) (lf 14430150867) (lf 3424599) (lf 1302559)) (node (lf 90673421238059478307602444) (lf 1826911) (lf 1106032) (lf 90673421238059478307602444)) (node (lf 94905178124558541550665754) (lf 66527500738633) (lf 11543371820) (lf 94905178124558541550665754)))) (node (node (node (lf 13221568645) (lf 12953559197) (lf 130307900350637) (lf 17047126068)) (node (lf 86321931657363) (lf 972888033719779464) (lf 3350935) (lf 125358553464916)) (node (lf 123705863905425) (lf 1761367) (lf 3309935) (lf 123705863905425)) (node (lf 106114751766673) (lf 1859683) (lf 126454038577176) (lf 106114751766673))) (node (node (lf 92919001325701) (lf 140200551866551) (lf 111225344864161882050265136) (lf 116560715481146)) (node (lf 118207768879251) (lf 14027432133) (lf 3473717) (lf 15436021862)) (node (lf 100616656707747) (lf 66526426882073) (lf 3539321) (lf 100616656707747)) (node (lf 93696104730988573316399126) (lf 107598382910851810972958756) (lf 117658213859356) (lf 93696104730988573316399126))) (node (node (lf 647185) (lf 1614019) (lf 8121131109) (lf 17047224384)) (node (lf 972861642219094152) (lf 1712209) (lf 3195211) (lf 972861642219094152)) (node (lf 11812544648) (lf 1810525) (lf 12886007872) (lf 11812544648)) (node (lf 8120623129) (lf 127008761233574) (lf 117659019165736) (lf 8120623129))) (node (node (lf 14027071633) (lf 8412634141899923931268) (lf 1933532) (lf 125357748158536)) (node (lf 12819112095) (lf 14430134419) (lf 3473755) (lf 12819112095)) (node (lf 11879702699) (lf 140202833862871) (lf 2080903) (lf 11879702699)) (node (lf 1548349) (lf 62129453998121) (lf 17047060524) (lf 1548349))))) (node (node (node (node (lf 1204357) (lf 33539064504349) (lf 16040960235) (lf 13087703092)) (node (lf 14161191059) (lf 127008023060679) (lf 17114710238) (lf 14228774996)) (node (lf 18144022470681) (lf 102762089264516544363790356) (lf 3391845) (lf 18144022470681)) (node (lf 12819226791) (lf 123710025212113) (lf 100065759117336) (lf 12819226791))) (node (node (lf 73735) (lf 1564735) (lf 1067481769849749676) (lf 116560447045686)) (node (lf 99516339658901) (lf 876623) (lf 3211535) (lf 15034138710)) (node (lf 15235080355) (lf 122609976631495) (lf 3482023) (lf 15235080355)) (node (lf 864788446778294416) (lf 6913024035) (lf 94568469331996) (lf 864788446778294416))) (node (node (lf 110512261177481) (lf 7084410014100092207262) (lf 958547) (lf 13087801408)) (node (lf 118209782210711) (lf 13758931085) (lf 3440955) (lf 118209782210711)) (node (lf 100617059360931) (lf 123709622509769) (lf 10201653272) (lf 100617059360931)) (node (lf 12282282134) (lf 15369781444) (lf 94569274638376) (lf 12282282134))) (node (node (lf 1433745) (lf 55531042054213) (lf 7852433461) (lf 1835203)) (node (lf 50031738724379) (lf 123709085524113) (lf 3391829) (lf 50031738724379)) (node (lf 129204361715875) (lf 14832853149) (lf 14228185172) (lf 129204361715875)) (node (lf 8120606761) (lf 66528037642343) (lf 11275272232) (lf 8120606761)))) (node (node (node (lf 1335443) (lf 35738221912093) (lf 1071986469458690218) (lf 116560312827956)) (node (lf 46731190509587) (lf 44535120453701) (lf 140203706269886) (lf 1695856)) (node (lf 106113677910169) (lf 121510330785989) (lf 3539301) (lf 106113677910169)) (node (lf 35737416605737) (lf 123709890961617) (lf 13087473688) (lf 35737416605737))) (node (node (lf 1237127) (lf 106115691405471) (lf 13503521126143666798638) (lf 126456051843126)) (node (lf 117110136283269) (lf 1925325) (lf 3326223) (lf 17047404630)) (node (lf 55528357437477) (lf 999917878962077846) (lf 3252619) (lf 55528357437477)) (node (lf 1482805) (lf 15772475619) (lf 105563585773596) (lf 1482805))) (node (node (lf 24740957888517) (lf 106115624304816) (lf 974899) (lf 116561118134336)) (node (lf 13745439023113) (lf 647239) (lf 3227973) (lf 13745439023113)) (node (lf 8486322024707295297670) (lf 123709622493337) (lf 11275395112) (lf 8486322024707295297670)) (node (lf 3691421721) (lf 108203214782563847118798918) (lf 105564391079976) (lf 3691421721))) (node (node (lf 5435957257) (lf 112713432342661) (lf 7986798679) (lf 1597552)) (node (lf 85837127663781805736280084) (lf 6107603027) (lf 3539285) (lf 85837127663781805736280084)) (node (lf 59926403915789) (lf 15101305037) (lf 15301640199) (lf 59926403915789)) (node (lf 8120705049) (lf 66528037642341) (lf 102266124582956) (lf 8120705049)))) (node (node (node (lf 1089541) (lf 12685107357) (lf 62129722662957) (lf 126455917625396)) (node (lf 46731190509573) (lf 972891882211819716) (lf 3227907) (lf 2080975)) (node (lf 123705863938201) (lf 972894631594852500) (lf 3506535) (lf 123705863938201)) (node (lf 106114751783081) (lf 1013431976714698912) (lf 117657945423896) (lf 106114751783081))) (node (node (lf 84122371432581) (lf 140200686117047) (lf 62129856946257) (lf 105565599039546)) (node (lf 47832446984211) (lf 1679437) (lf 3522861) (lf 15301738596)) (node (lf 56628003266595) (lf 66526426882133) (lf 3449251) (lf 56628003266595)) (node (lf 1482900) (lf 1876069) (lf 10469629980) (lf 1482900))) (node (node (lf 112709673787525) (lf 565315) (lf 111830139851395718072385586) (lf 126456722931776)) (node (lf 88520954929289) (lf 1695943) (lf 3457353) (lf 88520954929289)) (node (lf 11812544678) (lf 104576584825608357357961242) (lf 12214919222) (lf 11812544678)) (node (lf 8120705079) (lf 131407143526567) (lf 11274936360) (lf 8120705079))) (node (node (lf 11879456905) (lf 125908377247941) (lf 8255266875) (lf 2080963)) (node (lf 6375596055) (lf 14698586323) (lf 3473751) (lf 6375596055)) (node (lf 1062946280693907596) (lf 1576312102422429726) (lf 983047) (lf 1062946280693907596)) (node (lf 105016045559979) (lf 66527500738601) (lf 116559775957036) (lf 105016045559979)))) (node (node (node (lf 10000375941) (lf 12685058221) (lf 15906726061) (lf 102266795671606)) (node (lf 99516071190675) (lf 972891882211819656) (lf 3514795) (lf 126458065109076)) (node (lf 123708011454617) (lf 103367511432038939215151174) (lf 3375473) (lf 123708011454617)) (node (lf 106114751733905) (lf 6913040483) (lf 10201464856) (lf 106114751733905))) (node (node (lf 110511187370117) (lf 140200551866543) (lf 111225898279995991730552880) (lf 117660227125306)) (node (lf 100615985504407) (lf 14832771277) (lf 3506485) (lf 17047535718)) (node (lf 127004935774371) (lf 66526426865737) (lf 3219847) (lf 127004935774371)) (node (lf 105015642742935) (lf 107598678058756990325784612) (lf 125354795368476) (lf 105015642742935))) (node (node (lf 647199) (lf 1630403) (lf 8121131093) (lf 13423370312)) (node (lf 972865490711134344) (lf 62127843418185) (lf 3244363) (lf 972865490711134344)) (node (lf 1400875) (lf 51133398294557) (lf 1597575) (lf 1400875)) (node (lf 4362510377) (lf 1071983720075411622) (lf 15033761832) (lf 4362510377))) (node (node (lf 14027202705) (lf 8412670172895966150788) (lf 1933500) (lf 13422690376)) (node (lf 12819095703) (lf 14698569875) (lf 3318163) (lf 12819095703)) (node (lf 12819243183) (lf 123710025162911) (lf 85772107743256) (lf 12819243183)) (node (lf 35738222026805) (lf 1925227) (lf 100067638165556) (lf 35738222026805))))) (node (node (node (node (lf 1335429) (lf 33539064438813) (lf 15906726115) (lf 109963242962996)) (node (lf 14161207443) (lf 7896134315035445444742) (lf 17114710206) (lf 14362001487)) (node (lf 35736342732825) (lf 102762974726248130400632852) (lf 3424613) (lf 35736342732825)) (node (lf 16040452263) (lf 123710025212065) (lf 102264782405656) (lf 16040452263))) (node (node (lf 188423) (lf 35738356244535) (lf 1957999) (lf 117659958689846)) (node (lf 99516071190661) (lf 12175328519692063703106) (lf 3244303) (lf 126458199326806)) (node (lf 124256223805603) (lf 118211661586583) (lf 3359091) (lf 124256223805603)) (node (lf 3959857203) (lf 15504023779) (lf 98966515908636) (lf 3959857203))) (node (node (lf 110512261243017) (lf 1581121) (lf 1007735) (lf 109964048269376)) (node (lf 7895918115861830975622) (lf 15906611405) (lf 3350935) (lf 7895918115861830975622)) (node (lf 127005875298467) (lf 123709622509721) (lf 10469212167) (lf 127005875298467)) (node (lf 104465886920854) (lf 129757741859012) (lf 98967321215016) (lf 104465886920854))) (node (node (lf 1433759) (lf 55531042086981) (lf 8121147495) (lf 15301640259)) (node (lf 981886983952629915) (lf 941365585509941392) (lf 3424597) (lf 981886983952629915)) (node (lf 837765199746654370) (lf 123709890928845) (lf 14362001415) (lf 837765199746654370)) (node (lf 8120606745) (lf 62129454243913) (lf 17047027752) (lf 8120606745)))) (node (node (node (lf 1597587) (lf 33538661785629) (lf 1941613) (lf 117659824472116)) (node (lf 46732801122323) (lf 99135754527527676485877828) (lf 70926621089857) (lf 983119)) (node (lf 123705863954585) (lf 121510330671253) (lf 3359079) (lf 123705863954585)) (node (lf 62126769446957) (lf 123709890896033) (lf 109961363914776) (lf 62126769446957))) (node (node (lf 1368199) (lf 140200686117051) (lf 140203773485287) (lf 12214730806)) (node (lf 7822122132367603810436) (lf 1794243) (lf 3522835) (lf 15436873830)) (node (lf 55528894341157) (lf 999917328870719638) (lf 3375481) (lf 55528894341157)) (node (lf 93091568025196665124454420) (lf 15504007331) (lf 10469531676) (lf 93091568025196665124454420))) (node (node (lf 42334217805837) (lf 106115624304800) (lf 1007715) (lf 117660629778496)) (node (lf 1677910025) (lf 778319) (lf 3342663) (lf 1677910025)) (node (lf 1384489) (lf 119311307448473) (lf 11543830572) (lf 1384489)) (node (lf 8120623157) (lf 108203214782563847118798886) (lf 11274838056) (lf 8120623157))) (node (node (lf 10805715085) (lf 125908377215173) (lf 7986798647) (lf 983107)) (node (lf 85837127663780156267462668) (lf 5704933395) (lf 3359063) (lf 85837127663780156267462668)) (node (lf 90673421238059478307651620) (lf 15101304989) (lf 15301927012) (lf 90673421238059478307651620)) (node (lf 8120508441) (lf 62129454227529) (lf 105564659515436) (lf 8120508441)))) (node (node (node (lf 2483200005) (lf 12953559221) (lf 59930162339885) (lf 12080513076)) (node (lf 46732801187861) (lf 7969930299079227113608) (lf 3252619) (lf 117661971955796)) (node (lf 106113677893777) (lf 990909030104334484) (lf 3441003) (lf 106113677893777)) (node (lf 106114751766697) (lf 1013431976446263456) (lf 15033630744) (lf 106114751766697))) (node (node (lf 92918464454789) (lf 140200686117039) (lf 70926084202577) (lf 109963645616186)) (node (lf 87421443301523) (lf 5436448837) (lf 3457327) (lf 15301804132)) (node (lf 56628540203047) (lf 48934106603545) (lf 3473785) (lf 56628540203047)) (node (lf 1499191) (lf 107598678076773038304280644) (lf 13892812828) (lf 1499191))) (node (node (lf 918828892453732493) (lf 581699) (lf 1859795) (lf 12885819456)) (node (lf 720660063086346376) (lf 1827023) (lf 3490121) (lf 720660063086346376)) (node (lf 11342758024) (lf 14967087323) (lf 12483354682) (lf 11342758024)) (node (lf 3691323417) (lf 127008828350631) (lf 13892911144) (lf 3691323417))) (node (node (lf 14026940553) (lf 125908377182341) (lf 8255135803) (lf 13422420040)) (node (lf 10805829787) (lf 14295916691) (lf 3490135) (lf 10805829787)) (node (lf 7449468967) (lf 123710025195735) (lf 1106040) (lf 7449468967)) (node (lf 104466222637226) (lf 66528037642313) (lf 126455380754476) (lf 104466222637226)))) (node (node (node (lf 13221601413) (lf 12685058205) (lf 15906676941) (lf 105565330604086)) (node (lf 117108257235091) (lf 972891882211803272) (lf 3547567) (lf 14227996756)) (node (lf 123708011454609) (lf 103367511432038939215151126) (lf 3408241) (lf 123708011454609)) (node (lf 864788446912544936) (lf 7181475939) (lf 10201530392) (lf 864788446912544936))) (node (node (lf 110512261111941) (lf 140200551866527) (lf 111225898279994892218925104) (lf 15033909306)) (node (lf 118208171548823) (lf 15906513101) (lf 3522869) (lf 983152)) (node (lf 100617059377319) (lf 48933972287513) (lf 3416479) (lf 100617059377319)) (node (lf 104465886920854) (lf 107598678076773038304034852) (lf 10469900316) (lf 104465886920854))) (node (node (lf 647215) (lf 1728707) (lf 8121131061) (lf 1597519)) (node (lf 972865490711117960) (lf 12396576851988690042896) (lf 3342667) (lf 972865490711117960)) (node (lf 32438747504683) (lf 51132995575837) (lf 13422878792) (lf 32438747504683)) (node (lf 4362510361) (lf 62129454243941) (lf 125355600674856) (lf 4362510361))) (node (node (lf 7674638256168252833928) (lf 1630279) (lf 1802428) (lf 13422755912)) (node (lf 14966579351) (lf 8043744303020015894674) (lf 3342687) (lf 14966579351)) (node (lf 16040468655) (lf 140202833862815) (lf 92369177608216) (lf 16040468655)) (node (lf 35738222026797) (lf 7449976939) (lf 102266661453876) (lf 35738222026797))))) (node (node (node (node (lf 1597573) (lf 35738221977645) (lf 16040943843) (lf 12080242740)) (node (lf 945840594210685075) (lf 8486430125394151096454) (lf 17114579134) (lf 15301640271)) (node (lf 10625612834976808763408) (lf 102762974708232082422267924) (lf 3457381) (lf 10625612834976808763408)) (node (lf 16040583343) (lf 123710025179345) (lf 105563317338136) (lf 16040583343))) (node (node (lf 581639) (lf 106115691405495) (lf 62129856929895) (lf 15033876534)) (node (lf 117108257235077) (lf 1679555) (lf 3260687) (lf 14362214486)) (node (lf 55528357404707) (lf 999917878962176150) (lf 3391859) (lf 55528357404707)) (node (lf 3557187619) (lf 15772459235) (lf 100066027552796) (lf 3557187619))) (node (node (lf 7379382255801213173892) (lf 96718788228421268288176160) (lf 974947) (lf 12885549120)) (node (lf 7896026205551422750854) (lf 14832738445) (lf 3522881) (lf 7896026205551422750854)) (node (lf 127005875364007) (lf 119311441666201) (lf 10470088732) (lf 127005875364007)) (node (lf 4362526773) (lf 15839568068) (lf 100066832859176) (lf 4362526773))) (node (node (lf 927837191354318982) (lf 55531042021381) (lf 8121147479) (lf 15302418532)) (node (lf 1286173) (lf 1728595) (lf 3473749) (lf 1286173)) (node (lf 1053944579064430763) (lf 15101305045) (lf 14362402902) (lf 1053944579064430763)) (node (lf 4362412057) (lf 62129454243881) (lf 98967589650476) (lf 4362412057)))) (node (node (node (lf 1597603) (lf 12953559227) (lf 62129722712109) (lf 15033860148)) (node (lf 29139004497941) (lf 99135754527523827993837576) (lf 3187075) (lf 1695864)) (node (lf 123708011454623) (lf 990910679573217476) (lf 3408231) (lf 123708011454623)) (node (lf 97318524526761) (lf 1013431976714764496) (lf 10201194520) (lf 97318524526761))) (node (node (lf 1630343) (lf 106115691372719) (lf 140203773452463) (lf 12214796342)) (node (lf 7822230220957683957892) (lf 1925339) (lf 3522845) (lf 1835128)) (node (lf 55528357404677) (lf 1777753) (lf 3408249) (lf 55528357404677)) (node (lf 1540277) (lf 15772442787) (lf 13087506460) (lf 1540277))) (node (node (lf 9887797112474236461060) (lf 106115624206496) (lf 811091) (lf 15033958464)) (node (lf 84122774184073) (lf 909391) (lf 3375433) (lf 84122774184073)) (node (lf 97318121824393) (lf 123709622395033) (lf 12080021511) (lf 97318121824393)) (node (lf 4362526761) (lf 108203214755541699262988326) (lf 13087604776) (lf 4362526761))) (node (node (lf 14026940557) (lf 117111478853765) (lf 7986667575) (lf 1597560)) (node (lf 85837127663781805736230924) (lf 5839151123) (lf 3408215) (lf 85837127663781805736230924)) (node (lf 90673421238057828838834188) (lf 14832804045) (lf 15436144742) (lf 90673421238057828838834188)) (node (lf 94905178124558541550665770) (lf 62129454227497) (lf 13087637548) (lf 94905178124558541550665770)))) (node (node (node (lf 10000343173) (lf 12953559213) (lf 15906726117) (lf 12080578612)) (node (lf 46732801122309) (lf 936859236700815496) (lf 3326211) (lf 15034122324)) (node (lf 106113677861009) (lf 990910679573102740) (lf 3285391) (lf 106113677861009)) (node (lf 97318390276241) (lf 1013430876934635680) (lf 125354526933016) (lf 97318390276241))) (node (node (lf 110510650499205) (lf 140200686117023) (lf 111225898279995991999184944) (lf 13893058618)) (node (lf 100615582834835) (lf 6241755149) (lf 3375413) (lf 17047519332)) (node (lf 96218610196643) (lf 66526426882121) (lf 3506553) (lf 96218610196643)) (node (lf 3691307031) (lf 107598678076773038304280612) (lf 116558702215196) (lf 3691307031))) (node (node (lf 918828892453707908) (lf 811075) (lf 1851602) (lf 12885884992)) (node (lf 972865490711134356) (lf 1958095) (lf 3162443) (lf 972865490711134356)) (node (lf 96768366002312) (lf 14967070931) (lf 12885426183) (lf 96768366002312)) (node (lf 8120623145) (lf 130857387704486) (lf 116559507521576) (lf 8120623145))) (node (node (lf 11879587985) (lf 7822338331541218279556) (lf 15906611389) (lf 116561655005256)) (node (lf 10805829783) (lf 14698602707) (lf 3539287) (lf 10805829783)) (node (lf 91277957943850287122169894) (lf 140202833862875) (lf 2080775) (lf 91277957943850287122169894)) (node (lf 104466222637210) (lf 66528037642281) (lf 11543707692) (lf 104466222637210)))) (node (node (node (lf 13221666949) (lf 12684992669) (lf 15906676909) (lf 109963377180726)) (node (lf 117110136283283) (lf 647245) (lf 3211529) (lf 14228062292)) (node (lf 1335331) (lf 103367511405016791359471638) (lf 3441009) (lf 1335331)) (node (lf 797232803100295312) (lf 6778806307) (lf 17046896664) (lf 797232803100295312))) (node (node (lf 92919001391241) (lf 140200551833775) (lf 974965) (lf 12483231802)) (node (lf 118209782161559) (lf 14832738501) (lf 3473719) (lf 2080880)) (node (lf 127005338443943) (lf 66526426865689) (lf 3383707) (lf 127005338443943)) (node (lf 12752183462) (lf 129757741859012) (lf 10469965852) (lf 12752183462))) (node (node (lf 9961593105864873607174) (lf 1859779) (lf 7852564565) (lf 14228676692)) (node (lf 32437673631771) (lf 123709085556937) (lf 3244369) (lf 32437673631771)) (node (lf 32438613270563) (lf 15101305051) (lf 1105999) (lf 32438613270563)) (node (lf 8120705077) (lf 66527500755045) (lf 126455112319016) (lf 8120705077))) (node (node (lf 82814444134824463330082835) (lf 56630687899719) (lf 15839494332) (lf 17047289928)) (node (lf 14966841503) (lf 1744981) (lf 3514795) (lf 14966841503)) (node (lf 12819226795) (lf 140202699612319) (lf 94568200896536) (lf 12819226795)) (node (lf 35738222026781) (lf 7449960547) (lf 105565196386356) (lf 35738222026781))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0e0e381d30c2d 0xf32136c26d061d 0xc2209ac1350852 0x14ba181c3030886) (w 0x85423d43098a7a 0x1b1e1b384788d8b 0xa94249852b09b5 0x18c12146c98002)) (q (w 0xdac15846cb80c2 0x14f427146cd86be 0x8cc11c82208d9f 0x131e24e84c68da3) (w 0x12e4369c5230a0d 0x424a84928dab 0x125629f850c8927 0xbec22b450d8a02))) (q (q (w 0x126e24d84e88daf 0x19a274c261060d 0x12aa36cc10f023a 0x114a24cc05f0932) (w 0x46403344ab8a4a 0x12f624e84bc8a4b 0xf5a278c53309e1 0x14cc29846db874a)) (q (w 0x70c07d80c48a63 0x14ec26c46dd837e 0x128e02f82a50946 0x141236fc3af08ad) (w 0xd3c35745058a66 0x197e32f80108dc3 0x11ea371c6cf0a5d 0x26c0d846e5883e)))) (q (q (q (w 0x1ba610a81b08dcf 0xc1a375c28307b1 0x1bbe19986ed85d2 0xa6c14c82b904f5) (w 0x1bc629e85028573 0x140a379c19300cd 0x8540d743098612 0x138c29e851c8a07)) (q (w 0x127624e84ae89c7 0x19a257c22f0379 0x5ee0bd86f581f2 0x139a257c13d095d) (w 0x19a283c5070a46 0x96c14c422b8456 0x1be600886f784b2 0xeea37dc2330909))) (q (q (w 0x70a37ec39b07be 0x14341e746ff8272 0xca614183288e03 0x1c0e23084630d31) (w 0x552382c21b035d 0xafc23c47078282 0x9040e047098582 0x10341ac84788e17)) (q (w 0xefe1d283be8e1b 0x1c0c305845f0c21 0x185c231869e8e07 0x1c4609e80668e1f) (w 0x1c4e11a823700cd 0x88c1234715849a 0x1c6611c81c08e2f 0x121a114c2290455))))) (q (q (q (q (w 0x8f4033422b86f2 0x8740d7423b8476 0x136626c82a4847b 0x139238dc3a90781) (w 0x1ac14644e58a66 0xba418e406b851e 0xff41ff83b48a67 0x11641cd83b687fb)) (q (w 0x123c26b82a487ff 0x1dc0be8066891f 0x1c76119848689af 0xa6238fc2350909) (w 0xc4a137c03b04de 0x9d41e14721814e 0x1c9617884568e47 0xf0a393c21508f9))) (q (q (w 0xbcc18a4729874a 0x1cb603b80668e57 0x45c397c19b049d 0x7de11381f68e63) (w 0x1caa276c53f09d9 0xe94375472b86c2 0x1cce05f81c28dd7 0x9da292c10d0a49)) (q (w 0xf041e182c10032 0xf0239ac72302aa 0x9c41e14737874a 0xe9c36684788e73) (w 0x1cee09c81be8d9b 0x54223fc42108fd 0xfac35f40d381a6 0x1cfe24686be8e7b)))) (q (q (q (w 0x2fc0e047418cb2 0x1d1623286ba8e87 0xeda3a3c2630dd9 0xef23a4c39b0826) (w 0xed23a5c26307da 0x136c152474d8736 0x1d3e234863089b7 0x59a3a8c141037d)) (q (w 0x131c123475382f2 0x1d5636a81ac848f 0x19a3abc39b0795 0xf3a3acc1990322) (w 0x4e436e475b84fe 0x1d36131874c8ebb 0xa623afc1310385 0x141c1da4299808a))) (q (q (w 0xba41988263060e 0x7040c186f48ec3 0x137415246f58386 0x13761d68456854b) (w 0x11c23b1c0b1063d 0x18723b2c46707d6 0x14ac2654767839a 0x14ae0a086ea8997)) (q (w 0xf5a3b4c03d02a9 0xc7a3b5c13f085e 0x14ac2c6476d85d2 0xfc03e452b8b32) (w 0x1dc6276852c8edf 0xe523b9c0bf01b5 0x904033477585c6 0x66c3794777847e)))))) (q (q (q (q (q (w 0xe141be824f0de7 0x7340f185c68ef3 0x8c411780668ef7 0x1dfe09e81be8efb) (w 0x1c423c0c0b701a9 0x1c460e081bf0176 0xc9a3c1c2e90609 0x96413d40b98172)) (q (w 0x7340f2858284f7 0x119c23486248f0b 0x129e28b84a68f0f 0x121228bc2830655) (w 0x100c2424789885a 0x11941f184708f17 0x1e3e20184828f1b 0x6f23c8c04501b9))) (q (q (w 0xcaa3c9c02b005a 0x78c2be4795817e 0x7c057479783ca 0x1e6e1aa84868f33) (w 0x164a3cec0c30381 0x12aa3cfc333067e 0x11441db44ab8a7e 0x1e8e1d481248f43)) (q (w 0x13020bdc07702f5 0xfdc35944c18a7e 0xd40a8453f87e6 0x124624880008f4b) (w 0xa62253c4a700bd 0xde41c842998506 0x1ea6119824e8f4f 0xa1a3d5c39b0799)))) (q (q (q (w 0x96c142428784b6 0x96e12d8288850b 0x9e2144c25f0761 0x97417e427984b2) (w 0x52e016814a85fb 0x5221d8c2d70861 0xac0634149805a 0x31601580c4818f)) (q (w 0x11a168c2d105c9 0x96413b40478052 0xb9616b84d684ef 0xa0216ec2c905b9) (w 0x8c0184281804e 0xc612982688047 0x10aa129c2cd06e5 0x116437e4269859e))) (q (q (w 0x10ae022815486e7 0xffa218c45b0ddd 0xd3413743ff87be 0x4d6236813484df) (w 0x1d9226bc25f0d99 0x117c3a546cd88b2 0xae637b82b88ddf 0x1cd237bc45f0ec1)) (q (w 0xb543bc46fd800e 0x624b80008e6b 0x17a24bc4a500bd 0x12b403f405f8952) (w 0x5de25a817680ff 0x10021a9c4f906a5 0x149c22944018a2a 0x114e2948452894b))))) (q (q (q (q (w 0x1442254c52309a5 0x148c29044ad8a46 0x5de2918176896b 0x13d2269c4ff09a9) (w 0x14f425244d589fe 0x12ce26484b2894b 0x124203fc4c900fd 0x14ec26c44918a76)) (q (w 0x17e27d805e8993 0x42000c4c50001 0x964008425f84be 0xa9e153801084b3) (w 0x4212ec25d0021 0x197400842ad855a 0x136632d8010898b 0x4227ac5ef0021))) (q (q (w 0x19cc00844f98b9e 0x13fe333801089f7 0x42288c5af0021 0x198400845158cd2) (w 0x148e30180108a43 0x42293c6430021 0x162c00845298cde 0x14f633180108a77)) (q (w 0xac2008c66b0021 0x1c158400d801a 0x3e00782b0800f 0xa02158c55b0561) (w 0xa1a12ac2cb04aa 0xb4c142428185a6 0x96e169825a850b 0xac2143c55f0989)))) (q (q (q (w 0x157426c42b18ac2 0x13162a684f485a7 0x13ea26cc54b09f1 0x15b427f44f58af2) (w 0x13ee2a3851089f3 0x148227fc56f0a29 0x158c32f45118ace 0x14862a885228a2b)) (q (w 0x14a2291c5590a4d 0x150c29d45278aea 0x14ee2b4853c8a53 0x1452008c5710021) (w 0xb0418a453d801a 0xe9c22b4543858a 0x15360cb81508a8f 0x102e21683ab0815))) (q (q (w 0x9da0cfc061033d 0x15461e183c10582 0x1566095845f0e91 0x156e007800d0a4d) (w 0x13ea29ec00f0a79 0x9722aec00f001a 0xbc17b82f9001e 0x1bba2afc32b064e)) (q (w 0x1c29145618826 0x14822b1c00f001a 0x159e007800d000e 0xf3a2adc0070ab5) (w 0x1405645698736 0x60c0a440ad8016 0x15b604284568293 0x3ec2b8c0810189))))))) (q (q (q (q (q (q (w 0xec22bcc1bf0386 0x4ac1db458b8806 0x159e30485668b5f 0x15722e7c6f109a1) (w 0x19242b1455d800e 0x93411887588ac7 0x123c25045ef84a2 0x5c40b6804f02c2)) (q (w 0x5b6003853c809f 0x1362247c2170bdd 0x1754003800f001a 0x97412f84568943) (w 0x86c10e85a28a7b 0x85410e85aa8bab 0x180e23485fa8bdf 0x42304c4670a65))) (q (q (w 0x1a2c0078007001a 0x5b6341816c8023 0xf2a321c233037d 0x15ac2514649884e) (w 0x13a22b5c6870cca 0x5141eb465b8112 0x16b4251465d875a 0xe7c24945458a8a)) (q (w 0x113c1e744db89b6 0x197e1ce83b48b5b 0x3aa330c2ed060d 0x1e0a06fc0df0206) (w 0xcd43764103866a 0x30417c83288cc7 0xc4400f82788653 0x12fe25684be8ccb)))) (q (q (q (w 0x12a41e584330519 0x198c27084e7092a 0xcf4235827f0dee 0x198e131845f0736) (w 0x6160c181850909 0x199e22e81b30bf9 0x115a334c3a507b1 0x199c31f466b874a)) (q (w 0x19be26a85128ccf 0x161428181eb0c65 0x117431c85fd0152 0x199e333863f08b6) (w 0xc02339c3a908ad 0x13ba341c3b50a0e 0x1bb6182868b8d9e 0xba4182868b0635))) (q (q (w 0x1d260cd82508d17 0x104c21b474b822a 0xd861b083108eb3 0x6c23b0c3ab08ad) (w 0xbc418747658146 0x1e0e174831a8ef3 0x31a20fc41f0e6d 0x1ebe06e87ad8102)) (q (w 0x154215fc2bf04f5 0x40438b47b18752 0x1ece13083b48e2f 0x7023dac0a90365) (w 0x2c40e147b781ee 0x1eee25684e68f73 0xa323dec6cf0601 0xf3a2e7c3b50b9e))))) (q (q (q (q (w 0x4c40aa47bf88a2 0x1f0e05d870a8f83 0x93412587b705c9 0x42403347b78466) (w 0x98c2184109822a 0x11441dd4115812a 0x1f1e0ef863e8f8b 0x3de06e80f701b1)) (q (w 0x1c7a3e4c0bb01b5 0xc241db471f885e 0x18fc0f185c88613 0x1f240a781bc8f97) (w 0x64c3be80670176 0x53e31b85550336 0xfc06d81bb02a1 0x1b4c3e281ac8f93))) (q (q (w 0x45427584e7097a 0x18d431c8263012a 0xd141a7834b0c76 0x18fc0f285850cce) (w 0x1df231cc12d041a 0x15540a7824f0f92 0x18d20a7c11b0c6e 0x53c1a7863907e2)) (q (w 0x18dc2aa848f0bd6 0x46c0e6861b0f96 0x18cc31f81e50b0a 0x2ec0e2414f8f8e) (w 0x136e1ce84da838b 0xed20a7c14f0c79 0x120a2aac307089e 0x14f216ac2d705aa)))) (q (q (q (w 0x3c00680070562 0x186e10281f085af 0x156a07ac0f50e59 0x18d63478417083a) (w 0x16422aec5b50ab9 0x552047c095011e 0x9ea2dac15300e6 0x1e840d640198032)) (q (w 0x18e60a281c28c6f 0xf3231dc377090d 0xeda1e6c39b07ba 0x92a1eec39b07ba) (w 0x27c12c463d844e 0x17ca333c311061e 0x11f2396c64b031a 0xf40ac47a186b2))) (q (q (w 0x1f1e0a081c28f8b 0xf601e8271052d 0x56214bc5ad063d 0x16b60cb831f806a) (w 0x6fa3e4c40708ad 0x6823e5c13d047e 0x70a3e6c1530b6a 0xcb23e7c02b005a)) (q (w 0xf2a196c48b0376 0x14042e78495086a 0x98c22f839b0e9a 0x173e22f874c886b) (w 0x104c096875507b9 0x1d5626a85088e9b 0x100621381610801 0x1f460e180fb037d)))))) (q (q (q (q (q (w 0x1d6e1f0839b0eb5 0x15a23aec00b0eb9 0x8440d7456987c2 0x9340c981088fa7) (w 0x7642fd41098496 0x79431747d58c2e 0xc7a0e5c7d50396 0x104c1ee431f8336)) (q (w 0x179a1eec461025a 0x11c0aa47d5842e 0x1e7403340478b6a 0xbc14247d78efa) (w 0x1b763e786dc850b 0xe6422784e90785 0x1f6620b847a89d3 0x1f6e2f181e50b89))) (q (q (w 0x1f760f681e10c2d 0x426084874b0ef9 0x1eca3a5c4130fa9 0x98c18347b3881a) (w 0x19a60a086688fab 0x1f7e1cd83e1076d 0x36a129c4fd04a5 0x18401f84fd818e)) (q (w 0x1f8e20d847a8fc3 0x134207bc0f7018d 0x2940d944d18f7a 0xf3c3dd83068f7b) (w 0xba413f833104c6 0x19223ddc39b08be 0x426682a504aa 0xa0212ac2eb05da)))) (q (q (q (w 0xbc12d4281805e 0x1336347855a84b7 0x18222adc7dd0fb5 0xf842e746098666) (w 0x19260cb87a48b9f 0x1bf2347c0090eb9 0x1f3c37a46fd8ed2 0x15162d985448deb)) (q (w 0x1ec22d9c3e50cc5 0x117c2aa4663800a 0x13a622084e88aab 0x68a21ac3e50869) (w 0x3520cec19d00c6 0xd141c841a3807e 0xbe405c475d86f2 0x1da60f685c68173))) (q (q (w 0x155202fc05f0a31 0x11f228cc2630676 0x17fa3d2c47b058a 0x3723edc1e903c6) (w 0x72431747dd865e 0x5140df47e58ef6 0x178429f86bc8fcf 0x171c0e985e28a7f)) (q (w 0x1c042e747e98b96 0x6c2380c39b04fe 0x2dc0e147eb8422 0xb5616a86928fdb) (w 0xc02349c27f0635 0x8743b247ef865e 0x1fc6108847c8ecb 0x16ba3f9c20f08f5))))) (q (q (q (q (w 0x111c21f841307de 0x1d403d8156888f 0xe9437e804680eb 0xc3c00f8310808f) (w 0x19e16a80668b5f 0x1c52114c2d50451 0xb5436c46fd85aa 0x149616a85248db3)) (q (w 0x1bd226bc2d509ad 0xb5438846f585aa 0x1c4e16a87128e23 0x1dda11dc2d50475) (w 0xb540bd471585aa 0x1dde16a877c82f7 0x157a007c2d5001d 0xb54006455f85aa))) (q (q (w 0x1e16a8006801b 0x422247c2d5091d 0xb543eb410985aa 0xb5e16a82d68efb) (w 0x1bca07ac2d501e9 0x105c1e342d585aa 0x115418583c48de7 0x1ede3db86fa8617)) (q (w 0x1332351c4670d45 0x16fa3ebc36b06be 0x18d42fb8363041a 0x7e423e847b0dca) (w 0x1fd621686fa86c7 0xdbc3fbc41d08f1 0x3c00384fe86df 0x3c12c47f9801a)))) (q (q (q (w 0x9d413982b1001a 0x1fde1b587f684e7 0x19e23fdc13d00cd 0x19ea33cc3f507d6) (w 0x19e633c86b307e2 0x1ae2359c1410c85 0x1a923fec6a908d6 0x1a963fe846508ce)) (q (w 0x16aa084c2190211 0x16a23fec6330406 0x7ee3fe820903f6 0x16a621683ab07b5) (w 0x156a3fec42d0999 0x6ac0e582330ea2 0x79436081dd0cae 0x20060f286ae8fff))) (q (q (w 0x1f2c3be86d90e5d 0x8cc3ff86a51002 0x156c36085750cae 0x6ac0f281dd0396) (w 0x1cbe08880dc8db3 0x1cba3bec04100cd 0x2ec033472f8082 0x1c540df81c1028e)) (q (w 0x14401047ff8f9e 0x200609c815480a3 0x200e3e787150e21 0x1e7603387150f39) (w 0x178a402c14507b1 0x1ff4242480783b6 0x102c266463b8c76 0xfe433e47fd8c6a)))))))) (q (q (q (q (q (q (q (w 0xb6417184250872 0x11e41c98483081a 0x56c3fe835f06ee 0x12e426084b503de) (w 0x88c222844b096e 0x195a0adc7f70c76 0x14943ba41ef900e 0x11162da880287f3)) (q (w 0x1b642ce86a50282 0x36c08c86ae8c77 0x18ec05f8803007e 0x149a3bac6d90b3a) (w 0x3543fbc0a10132 0xd1435748078222 0x1dd436c859d0c76 0xb5a0f7c6c103de))) (q (q (w 0x120c1af836b085a 0xfc033463b86f2 0x1dd606b80dd017a 0x1d72404c00d0a51) (w 0x10b421785250fae 0x1abc1bc85750906 0x1b642ce86c10faf 0x11bc354846d0d72)) (q (w 0x16520f7c1ef0c5e 0x42c033480b8db2 0x1f9c293410b822e 0x203611987428fcf) (w 0x29c06e80330ffd 0x8cc0e080b70fce 0x204600f83c2901f 0x1f9c033803301ba)))) (q (q (q (w 0x1c7c0e080b70176 0x16742ba8233074a 0x204e0f786c10db2 0xdbc13a872b0ff9) (w 0x6b40ad86ae86df 0x4a41b7869f012a 0x1f9c03382d50bc6 0x70405b80d10176)) (q (w 0x1d4c31f85bf1026 0x83c10c85f70312 0x1edc247824f0d7a 0x112c21f82330fea) (w 0x1c7c36c859d0aea 0x56e0f786c106c6 0x18bc23787d70d51 0x1b642ce86c106c7))) (q (q (w 0x1b54223415b82b6 0xb5404a85e3035a 0x70440780bb0d3e 0x8cc127844b087e) (w 0x8642df81f90d7a 0x123c2fb812d0f6e 0x1c7c085815b0d6a 0x15d436c859d0d82)) (q (w 0xd2c357436f83de 0x1b8433e44478d3e 0x12e436985610dab 0xdbc2238095035a) (w 0x8642fb85bf025a 0x1edc24786bd03f2 0x56c35a844b087e 0x1674360871f0216))))) (q (q (q (q (w 0xd8c0f785750db2 0x56e36c859d0d82 0x11b4360880d0c5d 0x16740ad86a50d72) (w 0x77c0adc6d903de 0xd8e13a872083df 0x56a1b7c7c70bc9 0x2fc1b7844783c6)) (q (w 0x1b643a7859f0d56 0x56a1b7c15b08ce 0x1c2af444b8d46 0xbc292875d06d6) (w 0xde4193832b05ee 0x10bc11f848a85ef 0x120c21682f688db 0x202217bc46d06f2))) (q (q (w 0x1b92236c007001e 0x111c2ed448b842e 0x202c22580bf0f8e 0x112e0ad84690c4e) (w 0x8e147806b0045 0x2fc1bc834505ed 0x119c36c857d0bb2 0x112c223836f02b6)) (q (w 0x119c0ef864c85ef 0x1cc4401444782b6 0x164c223855f8466 0xdbc0ad84670db2) (w 0x7bc2c3444785ee 0xdbc17b86b30db2 0xbdc0a084470e66 0x7bc0ef861c83df)))) (q (q (q (w 0x1e9a17bc15b08d2 0xd1417b811b0c76 0x112c0f787870b06 0x56c23486d906de) (w 0x61c1fc871483df 0xcac01784830456 0xa041bc80bf068a 0x1ab41bc83450656)) (q (w 0x1d142cc862b017e 0x119423481ef0d4a 0x14f2017c6d902b6 0x20120adc09f0156) (w 0x26c28a41ef875a 0x26c052852685ef 0x77c0f485c486df 0x9c3b6856487f3))) (q (q (w 0x2842904025804a 0x2860588608804f 0x111e04d80a50a45 0x112e22c83f308e1) (w 0x17f2104c2090b45 0xa43be41fb83f6 0x168e13f85b08acb 0x70a31dc45f0d69)) (q (w 0x1fec0de41498292 0x44406a46a38f26 0x65c0334111807e 0x1bd2359c151031e) (w 0x1b6606c80d700e2 0x7fc0fd46e1817e 0x116c22e860a83f7 0x1c7e05385268dcb)))))) (q (q (q (q (q (w 0x1c86190827f0ced 0x1c82395c0a70a45 0x2dc06c47218a66 0x117c3a347458136) (w 0x18ee31d869e8e8f 0x18ba1b9c26306e5 0x195a3aec1cf03d2 0x1d763ae861d03ae)) (q (w 0x1344146477d8fd2 0xf1a268c3ed04c6 0x11041de43c784e2 0x27439543b98772) (w 0x1cae11e85a6877b 0x236231808d0cc1 0x1de21efc3df0ead 0xbcc1b046618cca))) (q (q (w 0x199604d81b286c3 0x1d5e04d80a509e9 0xf02372c6e50e1d 0x10842b1470f874e) (w 0xbe406083268843 0x79c0f4859c8183 0xba4199830485f3 0x76c0f48616864f)) (q (w 0x1e1c1fc85e28f0f 0x1e9e1f087ba8f27 0x1a4a3b8c7710ed9 0x11c23ddc2e90662) (w 0x99418047d78676 0x1ef429e47e986ba 0x91c29c47fb875a 0x9e04c8026848f)))) (q (q (q (w 0x26624a875f0ad1 0x178a3acc18d0eb1 0x74c2e3475f8eba 0x171e122875d0ebe) (w 0x9ea3afc0e90601 0xdac23f47fd8e12 0x2016198874688ff 0x9fc27687630131)) (q (w 0x266174874709c2 0x1db23a3c4050511 0x30c03347638162 0xfc0a8402b8056) (w 0x16741fb857c8187 0x1f960a687e487ef 0x68a013c0a3004d 0x39c0fd41a3822e))) (q (q (w 0x1d6e235875a83f7 0xc9a3ddc46b0f75 0x11ac3d3432788b6 0xa661a382988f4f) (w 0x1aca01ac03500a1 0x116c3eb40098012 0x1006239840080a3 0x136a239c3e10e01)) (q (w 0x11ac390425784ae 0x134622f84d089b7 0x7ea12ac44904a9 0x103c20041fb848a) (w 0x103e23584728803 0x185a12ac2e904a9 0x185a239c5bf0eca 0x1f4c2fd46b3835e))))) (q (q (q (q (w 0x7ec38285ea8e03 0x14a20ffc1ff0416 0xc5a2f5c0ab013e 0x1c7a390c275014e) (w 0x16bc333471f813a 0x199e1d083ca8b5f 0x1f5e055809f0a4d 0x149a404c5790365)) (q (w 0x1c142fb480b8272 0x11c2407c18d101b 0x204e22c83f1066e 0x18ba1ddc2570775) (w 0x10da40ac1eb03a2 0xbac182443789c6 0x205e11586ae89c7 0x48c22b835705f9))) (q (q (w 0x147c21c48198016 0x10240c083b09037 0x11ec20182d68303 0x12d43ac44098f4a) (w 0x15c40d9481d8a6a 0x205c357848706fa 0x88c0e080c90ae3 0x7ac30b881503d6)) (q (w 0x10741df481783ba 0x7ac36043bf8e12 0x3aa40bc817103f 0x1aba410c1050122) (w 0x8e40df4823867e 0x15661f38558904b 0x90a1bfc37f090d 0x61c12140f981f2)))) (q (q (q (w 0x1bbe09686ee904f 0x20a630b823d0b7d 0x55a415c1eb03ba 0x5da038c17b00e2) (w 0x702099c15d0266 0x120a0aec6170ae2 0xb9c1bc8457080e 0xd6408183050d52)) (q (w 0x40e1af836b099a 0x128c36484290265 0x384071804b009a 0x127441080ef01be) (w 0x41440b84eb09ce 0x135c1e2404b8122 0xc0c08182610c76 0xd7c26683fb0096))) (q (q (w 0xbfc23c835906d6 0x19b434685730122 0x17dc35e880f0d72 0x1a411c863f0e0a) (w 0x20ac30b815d0e2a 0x7ac2ba80c903ba 0x20c0d9404b902a 0x1d1c026c45705fa)) (q (w 0xde41bb868f0c6a 0x324025858b0906 0x77430b87cb05fe 0x7ac0f385e3102a) (w 0x37e3e587cc8097 0x12c2f181410e0a 0x77430b81e7048a 0x7ac357881503d6))))))) (q (q (q (q (q (q (w 0xe5403b81588097 0xde43ce82e30086 0xcd4411867d0d52 0x1f2c025832f067a) (w 0x7ac40a85e30aea 0x77430b404b83ce 0x13a41e7407783d6 0x12e025881e81df)) (q (w 0x40e10582070b49 0x40e08182090bcd 0x12c0fc81af00ed 0x5b41af86968097) (w 0x1e9423e841b00ef 0xb3c02f8268820b 0x9fc1f483ce80bf 0x464358413388ce))) (q (q (w 0x5de0f4857c82bb 0x7b42c341e783d6 0x193a0f3c1e70b96 0x362103c62703a6) (w 0x31c0d140f781ee 0x2200dc0030036 0x141c40240098272 0xaa415784228413)) (q (w 0x7cc0bf816484d3 0x7ce213866682cb 0x492154c0e10925 0x132c26f433582ce) (w 0x108620d8420878b 0x3412c825d061d 0x976158800f000e 0xac632c81df0d81)))) (q (q (q (w 0x109e2bf81eb0bed 0x1832249c4210bd9 0x1842251c02f08ce 0x18ba265c45d08b2) (w 0xa5226bc617038e 0x1f2424244df8086 0x1d6c28687de89d3 0x92c08b82288a1b)) (q (w 0xb0c13d457184a2 0xfb432a401d803a 0x4e4061880284f7 0x2dc0a481c08187) (w 0x1ed42cc41498016 0xb0e35c865303d6 0x1ae432981e90bbd 0x13fc09c85b48c77))) (q (q (w 0x1aec31d87bd1006 0xb0c34d804b0b32 0x26c3c044ff8ca6 0x149401f84ff0ccf) (w 0x15bc31d87cb1006 0x12c2cc86bb0d5a 0xb0e32982c30d36 0x29427fc7fd0529)) (q (w 0xb0e28182c28a4b 0x944126823105a9 0x18403984fc8463 0x826104856089fb) (w 0x18aa31dc35f0ff1 0x140c32982c303a6 0xd1c3b942c38d72 0x1a6e01f88028d2f))))) (q (q (q (q (w 0x1ae23b9c2170fc5 0x1664161861303ca 0x11fc31d847c8b33 0x11fe35682170ee6) (w 0x11e41be858b0911 0xb540c982490d76 0x17d231dc6ad0ade 0x77c35c447f88fe)) (q (w 0x8a22fac2c30c26 0x83c2b8824d0336 0x1ea439a863a8453 0x15bc118871d0da2) (w 0x194c356811b0586 0x177a2ccc5990bea 0x177e161861303c6 0x18ac08485990d75))) (q (q (w 0x15bc35c85df039a 0x17d432982c30c26 0x17d4329847f02d2 0x11fe3e785528587) (w 0x152c016802902a9 0xa02014c47f03ae 0xf2412d402d8792 0xa061d282c284b7)) (q (w 0xa221d2c3ab0585 0xf4c16142898792 0xf4e1ea82c28757 0xb0a1eac3d90585) (w 0xf6c16143d787ae 0x52e1e4814a87b3 0xb0a1d8c3c90761 0xeb416141418282)))) (q (q (q (w 0xf6e21682c2875b 0xb0a216c42f0585 0x51416142838506 0x4ee09d82c2828b) (w 0xb0a09fc13f0585 0x1bac1614147828e 0x11fe39b82c2885f 0xb0a26ec4dd0585)) (q (w 0x102c161454b8ed6 0x154e32e82c28817 0xb0a194c3290585 0x11c161456f8e0e) (w 0x145e28b82c2808f 0xb0a14cc2990585 0x1ca416141ef83de 0x177e33582c28b33))) (q (q (w 0xb0a2d4c5a90585 0x1fd416145f58fce 0x18ae3c482c28c27 0xb0a31dc7510585) (w 0xf2435246538db6 0x19ae3ff82c28cbb 0xb0a352c7610585 0x107c16146398c72)) (q (w 0x19a633482c2883f 0xb0a356c7c70585 0xf243a346b98ff6 0xb0e1df82c28d77) (w 0x6021dfc3c90b15 0xf240a441818792 0xa601485748293 0x1e6c00843c98a7a)))))) (q (q (q (q (q (w 0x8b43c5847d0f4a 0xa4033453d8caa 0x15d601486fc80cf 0x1c42172c02905c9) (w 0xa4389458b8052 0x8ee014823a8da3 0x5ea36dc0290e29 0xa43bb417b8052)) (q (w 0xa9e01482a68dd7 0xab237cc0290df1 0xa412f42ad8052 0x966014825884bf) (w 0x3d2247c029091d 0xa416a40f58052 0x56e014815a85ab 0x1dd237ec0290f6d))) (q (q (w 0xa408547078052 0x1ae601486b88217 0x1c22d7c0290b5d 0xa42b840718052) (w 0x8a601482288ae3 0x8c2084c0290211 0x66c3b740298052 0x13b424a82968337)) (q (w 0x1db43aa85ce8463 0x6b214bc27f08d6 0x2ec03342038406 0x1c4e0a0842a8e23) (w 0x93a38ac1e30d5d 0x83c2b847298dd6 0x12bc09e80d28ae3 0x8cc35840d38216)))) (q (q (q (w 0x189a257c0d3049e 0x12be35784af039a 0x1ac239ac1cd0d5d 0x1cd431380bb0e16) (w 0x1c542ed84af05aa 0x5e407a44af8b2a 0x7d40fb80290c7a 0x1c2a07ac20f044e)) (q (w 0x12ba07ec71d01fa 0x193a0bcc6af03ca 0x5e6357817903be 0x42c08b822f0b15) (w 0xfc375858a83eb 0x1b441bf806683ef 0x5e4281860e844f 0x193c0f5859486ff))) (q (q (w 0xdfc10344af86fe 0x165609c8444840f 0x1ef429d86b1040e 0x5e430784af0cca) (w 0x634123847082f3 0x7a42ed4207891a 0xdfc327417982f2 0x4ac2b0417982f2)) (q (w 0x5e60bc86ae848f 0xad401883c505b9 0xad605b87188063 0x63e0cb818f00cd) (w 0xb760f281df0b0d 0xf2a1bfc72d0d39 0x1a4a1e2c2cb059e 0x157c32344af866e))))) (q (q (q (q (w 0x77c2e9858f0c42 0x1a440f181e5039a 0xf14337831a8a77 0x158622783c48abf) (w 0xf12115c22b02f1 0x1a321f0c39b07c2 0x1b1c0bc453b8a76 0x3400382868bb7)) (q (w 0xd7c0bc400f801e 0xd9e1b3817886bf 0x5e21a4c34902f1 0xe040bc434b8696) (w 0xdb61b681788703 0x5e2089c11302f1 0xb7c0bc436986d2 0xdae1b5817885bf))) (q (q (w 0x5e21b2c36502f1 0xddc0bc437986f2 0xdf61be817886ef 0x5e21bdc37b02f1) (w 0xe140bc43838706 0xb8e1718178870b 0x5e21c4c38902f1 0xe2c0bc42e185c2)) (q (w 0xe361c681788717 0x5e21c3c38702f1 0xd0c0bc434f869e 0xd161a281788687) (w 0x5e21a0c34102f1 0xdd40bc411b8236 0x43e087817886eb 0x5e2086c10d02f1)))) (q (q (q (w 0x4640bc411d823a 0xe5e1cb81788233 0x5e21c7c38f02f1 0xe4c0bc43918722) (w 0x5e61ca81788727 0x1bba08bc1170335 0x11ac349419b8826 0x2662358098872b)) (q (w 0x183e1a7811b072d 0x3a313c36708f9 0x3e23e87a506be 0x163c37384fd04a1) (w 0x1a14199868b0122 0xe041bc838508d2 0x151424186d10c42 0xdb4201862b0c26))) (q (q (w 0x11ec393800f06b2 0x16416682cb0d22 0xa8414f805d00b6 0x1a0422d82150546) (w 0x14ec30382150c4e 0x7ac34645458d1a 0x1ed42c785450c8e 0x152c09c87cc8c7b)) (q (w 0x74c38285d30c42 0x29414383ad03d2 0x163c34686910136 0x191c31e86810096) (w 0x1e52143c1b30a8a 0x14ec303454586f2 0x1ed42c74287850e 0x18f620b800e8c43))))))))) (q (q (q (q (q (q (q (q (w 0xe52189c34b0625 0xb3427684950ac2 0x2a4189456188d6 0xe543c182e70d02) (w 0x14ec30382cd0596 0xc4e143868508d6 0xc8418980cd0b1d 0x984148846b059a)) (q (w 0xb2c2b084cf051a 0xa1c1f48685066e 0x18f436240cd8592 0x12343238291842a) (w 0x11042b5868908e2 0x13cc25683c507c2 0xcdc2b0852d019a 0x17402d805907d2))) (q (q (w 0x181c15182a1053e 0xa1c342846b0a76 0x14ec1488606819b 0x174c215858e8523) (w 0xa4432381e903d6 0xf441cd81310ad6 0x16416782cb078a 0xa8414f805d00b6)) (q (w 0x1a2202cc2870546 0x1a1a02dc28707c6 0x9b423c830f0f66 0xb9c227834906ce) (w 0x13543c1831b0d02 0x16428785130de2 0xa1c23582cd0596 0xce4310868080b3)))) (q (q (q (w 0x17629d86070666 0x16422084430abd 0x33433a805b00ba 0x1a1423582cd0596) (w 0x1e3202cc68d050e 0x1e3c007405b891a 0x16434886c506f2 0x3e29d8607042a)) (q (w 0x7a433a842b0ba5 0x14c41e880510262 0x10ec28d851f092a 0x17c4025818d0b1e) (w 0x11ec1b3821b0d02 0x120c0c383bf08f2 0xf8c3488379090e 0xb3c16582c9091a))) (q (q (w 0x191c02c853b0c0e 0x1a241438465001e 0x1e41c7400f8d1a 0xbc433040598722) (w 0x1e6171829a80bb 0xd1c1bd80670aca 0xb8c08e8178819b 0xa1e087806684db)) (q (w 0xa462bf804b0bd9 0xa5214fc35708ad 0x9841a782a185c6 0x1940cf42a38862) (w 0xb2605b85f4833f 0x129a165c00f092d 0x3c24c42cd801e 0xa9600782a4859f))))) (q (q (q (q (w 0x13a189c00f0991 0x3c12a404f801e 0x95e007825684ab 0x1b2218dc00f0775) (w 0xcc4182400f801e 0x1cac2fd432185d2 0xcac0a380cc8673 0xd3c05f842f0506)) (q (w 0xcae3e882d4819b 0x10ac33b84671025 0x7ac2c887330d2a 0xd5e0a0832b0c96) (w 0x1de23e87a500ed 0xdee087811d00cd 0x11641db839908ad 0x11ec10d8104876f))) (q (q (w 0x86c23d41058436 0x9041be84868777 0x93408782d4878b 0x38c00743e18496) (w 0x47401440e181c2 0x474128443b8dd6 0x110611b86d105aa 0xf5c1ab84251039)) (q (w 0x50405b86b902a2 0x188c24683eb0d5a 0x4c42da435783a6 0x4bc018828b0ad2) (w 0x12d41ff83b5087a 0x14bc29a84950de2 0xfac22c84130a5a 0xc61cd846500d2)))) (q (q (q (w 0xcbc06d81bb0f99 0xfc1ab80310f1a 0x188c36d823f0232 0x1a840f5859103a6) (w 0x854325837f091a 0x1a6422c81050be6 0xa2e2eb81af0d3a 0x14543c680a50fb9)) (q (w 0x46401f8031016e 0x1a8440181c10e76 0x7ac31185910c76 0x123434c845903a6) (w 0x17cc325837f0d3a 0x85414585d7020a 0x7a4325428b835e 0xa2e0d7828b042a))) (q (q (w 0x1a7a1abc1d30c45 0xdac23c428b8516 0xe4415d817886ff 0x110e08980dc8577) (w 0x10ac332813b0a29 0x192a24bc2810e72 0x209a24cc1e90a06 0x121c2418211021a)) (q (w 0xddc03b87270722 0x1a7a253c2af06be 0x7ac32544c98932 0x125c2c8869f0a06) (w 0x125e14584c90bae 0x1ccc370814505ed 0x10741bf42f78f7a 0x129c24183db02da)))))) (q (q (q (q (q (w 0xa2c1a286a106f2 0x1da17bc34505ee 0x4840b244a7882e 0x102c31585a908f6) (w 0x19a42eb44c9882e 0x192c0e986230932 0x4142648077042a 0xa14350869f0516)) (q (w 0x1b1203bc49705ee 0x192c17bc215094e 0xa2c03b859103d6 0xbdc14540778d3e) (w 0x120c11f83be85ef 0x10740b6829f090e 0x14541d4871b082e 0x188c35081490f7a))) (q (q (w 0x192c03b85d7039e 0x1a8a03bc28b05ee 0x18c032817f019e 0x5fe3a9816702a2) (w 0x5fc15582770de5 0x145409c842b0f46 0x6bc10881b30f7a 0xa2c03b83570cca)) (q (w 0x1a7c17b864b020a 0x1dc0f5859080ef 0x1de34f82f70c96 0x4160338147037d) (w 0x85432c81d30d81 0x20020bfc631035e 0x1ef427a8663008a 0x5fe33287b502fe)))) (q (q (q (w 0xed4049808b04ad 0x95e093800e839f 0x1d3c0a087330d55 0xa2e360846508ce) (w 0x1ed4350873f00a1 0x1b040bf86b707e2 0x140c32c429f8516 0xa9214fc29f0557)) (q (w 0xc04000835b06ba 0x113c1cf80150116 0x1464000c3b90cbe 0xfc4131845f076a) (w 0x104c35f40158676 0x8742fc85c1002a 0x1b3c37881af0436 0x19c42bb829f0a5e))) (q (q (w 0x1ed4350817f0d6e 0x104412b429f8d82 0x1ba432c4257882a 0x36405f863103a6) (w 0xba404486ab068e 0x117c38683010606 0x5fc35b87b50d42 0x1d02152c0450d82)) (q (w 0x11c417bc6c10a06 0x117c378852f068f 0x5fc35b87b50d42 0x15521abc28b0d82) (w 0x15dc1ab83b50002 0x1ed4350845f0ce2 0x19fc152817f0d6e 0x8f42e04001853e))))) (q (q (q (q (w 0x1cf436040018002 0x4152c17f0d6e 0xd5e0ae86f48003 0xe7e14f834f0cfd) (w 0xd5e34b80bf06ad 0xc1408f82ed001d 0x15dc044875709c6 0x88c2c542ed8ce2)) (q (w 0x17e40e982070c62 0x1fac0d781ff0436 0x4040ae811b0cb2 0xa9402286bf01ba) (w 0x117c14f867f073e 0x5fc35b87b50d42 0xa620aec28b0d82 0x47c1ce86ab04aa))) (q (q (w 0x1d5c1768327060a 0x14b424a815d0112 0x117c338857708e2 0x99c132828b0d82) (w 0x1ed4350817f0d6e 0x413086bf054a 0x110a0aec29f0cfe 0xb6414e41ff8146)) (q (w 0x86c2fc818d087a 0x1c3428181af0cb2 0x12d40ff85c102ba 0x1afc17b84710a6a) (w 0x4130839f054a 0x1adc3da86a108be 0x11414586c102fe 0xd1a000c29f0cfe)))) (q (q (q (w 0x1ed4350845f054a 0xa2c360817f0d6e 0x600086cf0a5e 0x19641ab81d30c61) (w 0x1b0419986ab0a06 0x11400087b50d42 0x17a000c29f0cfe 0x3cc0ba83fd0866)) (q (w 0xf2c2e7806b051a 0x134c3dd876d0eb6 0x14dc27684950de2 0x98c22f852d0a5e) (w 0x167a02fc27f0736 0x61558001103e 0x16bc18a834904f1 0x1ae001800b013e))) (q (q (w 0x4ac20983090895 0x11941f384590736 0xba413f84d082bb 0x43c16a824a82eb) (w 0xa9a0bfc0290876 0x15ea04fc09f0156 0x85431941ff8f6a 0x64c08542558422)) (q (w 0xbbc059831c84f3 0xa661a787908517 0xf5a14fc2e3072d 0xb8c0bc42a58282) (w 0xd7c00842a78232 0x61c07c401186d6 0x121c11dc6db0476 0xb8c03342ed8906))))))) (q (q (q (q (q (q (w 0xbde0b4822085df 0x120c02c823b0721 0x19a02cc3450456 0x1ca211dc119021a) (w 0x34e0a880d3007e 0x1d32184c0950411 0x1c7c34f42018402 0x6ec3988066862b)) (q (w 0x9240e243478176 0x7d401480d305aa 0x34c09e834681a7 0x1141a780da81a7) (w 0xb3c0718252838b 0x3cc226842903e2 0x8c41ca813307a2 0x11ac26084ed092a))) (q (q (w 0x9240ac413384fe 0x34c0fb80290382 0x694101402983ea 0x7d60d2820081a7) (w 0x19ea0fbc13d00cd 0x1812100c3e307d2 0x77c322420383be 0x94e3de86050052)) (q (w 0x1a6c129880105a5 0x199410142538cfe 0x362101c0290c8a 0x80c12942cf8696) (w 0x94e1a285448407 0x1934169c1df0d51 0xd1e3de860d0052 0xf63e2807b0079)))) (q (q (q (w 0x144433282d30c19 0x1654014864d068e 0x65c0ac42d38d56 0x1694013811082b3) (w 0x4463a182d2804f 0xfc0cbc11901b5 0x3fc0168794868f 0xd1c37a8067038a)) (q (w 0xd14399813d0282 0x3fe08882d3017e 0x446228844d03e1 0x1420f8c2750041) (w 0x19a41f4827f0ee2 0x119c18c82850c0a 0xf40fb815484eb 0x15bc400825b0a42))) (q (q (w 0x3fc18c8275008a 0x7de05d80b70162 0xa6c290813900e9 0x9be01f834d04de) (w 0x4ca13ac4450c31 0x16c29684950f7e 0xba430a827f08ce 0x1814100860b0dca)) (q (w 0x714197834b03f6 0x4641a380270446 0x200c0e085fd00d2 0x50429080b7056a) (w 0x185c13a81310272 0x9e2a780ff0c32 0x184099c8030c31 0x125436780ee83f7))))) (q (q (q (q (w 0x9fc02d852d0a5e 0x185c30586e507ca 0xcbc1a586050112 0x4641a3803d01aa) (w 0x4c409e81fb00ce 0x11ac18c825b02aa 0x3fc01380390ade 0xccc0fb403d8c2a)) (q (w 0x185407f8617091a 0x106402a403d807a 0xd941b48119000e 0x3740f882f30616) (w 0xd2c05383630e42 0x9c01c803d0c16 0x37408c8132804f 0x1f2c30c403d8696))) (q (q (w 0x2ec08680d680ab 0xf401f805500ce 0xfc099403d8696 0xd1c37a80da80ab) (w 0x1812077c0550696 0x147c29888130856 0x119c1f5848d0eb2 0xf5c30b8615084a)) (q (w 0x9c30880ff075a 0x2ec00485e70272 0x29c04e852101de 0x16a0f8c055007a) (w 0x185419b848d0062 0x55c13781890c0a 0x179c09c82ff0c22 0x148407780bb0012)))) (q (q (q (w 0x15401e80a7013a 0xc640f8825b0266 0x185c01384cb01fe 0xd3c171829c8063) (w 0xfc13082630c0a 0xe6c21282a4807b 0x12d41da87590732 0x1b3429785350de2)) (q (w 0xfac2098333091a 0x4cc01e87030c2e 0x9c30880310c16 0xf630a85e701fe) (w 0x2405b85ad0a41 0x185202ac03f00c2 0x1b3c2978813091a 0x15406a80890faa))) (q (q (w 0xd3c30b860508ce 0xba43818611065e 0x9c01880ff0c16 0x4cc01e8119007e) (w 0x9c02a8346804f 0x77c013c133007a 0xc440186c08063 0x7a42f2403182b2)) (q (w 0xf63e186c10f86 0x60c0338565032d 0x9f43b140558376 0x159408c82a101b6) (w 0x33c0d9409d80ce 0x7a436040bb8386 0xd7c1c940ef8bca 0x105c006413386ee)))))) (q (q (q (q (q (w 0x1534401400d883a 0x16b440141578272 0x55a0acc5270d82 0xc20abc6c10d36) (w 0x200c01f80d50136 0x195c3608159016e 0x200a018c1570052 0x178c01886c10232)) (q (w 0xa8400f80dc8063 0x96c1a788030232 0x1b0407f83190e26 0xddc31a41578072) (w 0x1ad41ac839108f2 0x13bc36787d50642 0x19741a380b10eda 0xba408c827f0632))) (q (q (w 0xaa416541598662 0x3cc1d181110852 0x125411883cf07a2 0xc1434584e10982) (w 0x88c09887a105d2 0x7040e1863f0442 0xcc40ac80d10e32 0xc5437285bf0206)) (q (w 0x22405287f7014e 0x195c36085730cda 0x1a400980050052 0x3fc13f83190cba) (w 0x4cc26640a787ca 0x84379806f00a6 0xba404a830704c2 0x69c1d184528043)))) (q (q (q (w 0x127c189849106a2 0x234146802305b6 0x16fc01a82610602 0x19b41ee86b50042) (w 0x197400985e30ae6 0xba41f2827f0632 0x7cc3de80270dca 0x1b3c37884a9095a)) (q (w 0x1db427784f309aa 0xcbc1a580b10d3e 0x32405380dd01aa 0x17dc01486570d82) (w 0x9fc18c865d0072 0x55c33e83e501fe 0x15bc08c85e30062 0x103a009c5e30072))) (q (q (w 0x19f435a84130f82 0x1b0400988028043 0x2dc16740138bc6 0xfc09c8527062a) (w 0x8e34f86c11006 0xd61d685a90669 0x552029c46103e9 0x1b04401803f0046)) (q (w 0xadc3f7872e8047 0x11d402785bf04ca 0x12ac0448097012a 0x1a433681a500a6) (w 0x126c280845f0736 0x142c25981710a12 0x13e209812d07ba 0x1b0415a880b1049))))) (q (q (q (q (w 0x1be332852680d3 0x1ec0d980d109fd 0x185c03786ff0186 0x6341d98021009e) (w 0xbfc3608803007e 0x18fc0fe802305d2 0x17dc014865700d2 0x3fc18c825b0cba)) (q (w 0x8e2ca86c08043 0x11f423d835f0c69 0x2dc4038221009f 0x1ad4011852700de) (w 0x1b04401803f0042 0x149a010c02900d2 0x10ac3f68285006a 0x1f2c03480210282))) (q (q (w 0x1b0407f83190026 0x206a009c0310bc6 0x4c35e402185b2 0x126c36985548027) (w 0x1b02011c4bb0972 0x16d437540318466 0xcaa01ac1410c76 0x37c2f140698282)) (q (w 0x178c3e8818f0d82 0x4e43eb81b280df 0x1a7c30b806f011b 0x178c32b804b03ba) (w 0x1b02037c0130b3a 0x178c03782d501fa 0x12c046869e80df 0x167432b81dd0c2e)))) (q (q (q (w 0x178c0a985e30026 0x474127401380de 0x4c01881be811b 0x234143824e8063) (w 0x4f43608233012f 0x178c03780130062 0xc8c1b382fc8027 0x2c26e81210b52)) (q (w 0xf6c205848302ca 0x2e23b82af0c56 0x7942e180290afd 0x1312018c5f703c6) (w 0x1ef401f86651002 0x1be14885f91006 0x1bc2e181e90bed 0x152037c5e70bda))) (q (q (w 0x1ed42f340a7869e 0x17b403785f3084e 0x2a4347815a80df 0x1ba064c2f10366) (w 0x1be2f685f703be 0x50206fc3410ef1 0x1ba079c1310f56 0x140c03740318062)) (q (w 0x372018c0310bce 0x18c020809d0cb6 0xa72037c2e9069e 0x74c2fb401d803a) (w 0xc42081c0310bd2 0xbba088c2f10682 0xdec1c8839706fa 0x40c28185ec8243)))))))) (q (q (q (q (q (q (q (w 0xd3c08d80dc8207 0x8ac13686d082af 0x179a0acc34306f2 0x17a42fb8103039a) (w 0x9e411440318062 0x56e09683b88207 0x56a0b2c0130c5d 0x16720adc27b0826)) (q (w 0x63e0d5855b0f2e 0x65e25e86f10c6d 0x10540b580e101d9 0xdcc2e7812f024e) (w 0x13ac273849d0da6 0x5ae131833b0606 0x69e175835b0601 0x6ee01481e50af5))) (q (q (w 0x6ec0f8c5030b49 0x7ce0e681f08377 0x934128823705a9 0x7de0f985a683eb) (w 0xa42d341bb8376 0x7ee0f281cd0af6 0x16fa0fec2170061 0x64c12541bb8376)) (q (w 0x64e0fa810b046a 0xb520fac6db037d 0x1b6c243420186fa 0x8a616c83928443) (w 0xc2118c141008d 0xfc4302426f891e 0x80424342758c22 0xe842004201812e)))) (q (q (q (w 0x4cc171822684f3 0x89e1bd83db0ace 0x72c136834f0b01 0x93c11986d10902) (w 0x72c07e82d484db 0xdf40bc40fd8ab6 0x3f42c0834f013a 0x9b40c4843905b2)) (q (w 0xdec21284ef0a3a 0x18640ac84a30c1a 0x2043cc40fd8c2e 0x159406d82a102ae) (w 0x55e1a7811b00ce 0x1b3c308841301f9 0x2bc19383c7003e 0x71414c80b50112))) (q (q (w 0x15d410b8031033e 0x100c30a815700c2 0x182c113856704b6 0xd9c1b5836d06be) (w 0x9b40be812106b2 0xd3c0ac860d0236 0x46c13640b58c2e 0x18541f180b481fb)) (q (w 0xdac30582270666 0x3f40be812106ce 0xd3c30b81590c1a 0xdac1b6855c816b) (w 0x4861d6825e81fb 0x1af20abc04b0b2d 0x13320acc6b507de 0x41a113c35f06d6))))) (q (q (q (q (w 0x17ea083c2cd0962 0x74c1fc8027804e 0xde402c425f8c2e 0x7ac12f858080b3) (w 0x11941ef425f8c2e 0x9ee382803084db 0xfdc1fa852b0b2d 0x164c232859b07d6)) (q (w 0x16d40fa428788ce 0x7a42c3428d8282 0x167c146857d0c86 0x7bc294428d88ca) (w 0x119c2c982830652 0x119c2c9834308ca 0x119c1bc85928523 0xdc03c42a58b3e))) (q (q (w 0xa0c1a185170056 0x119c2c982a5028e 0xae2328291051a 0x11541e983ab0659) (w 0x161c2da8176806f 0x1b6c15280370c86 0x119423385930b3e 0x119c2c9859f0456)) (q (w 0x1e6243859e806f 0x104c3ea8425086d 0x165c1ec818d0112 0x11c19280310366) (w 0x16340a086ad0e0a 0x115c2c8833b02ee 0x8cc2c3848d0e4a 0x1194224843f00f2)))) (q (q (q (w 0x119c2c9859f050e 0xac2c6802f0b02 0x164c2cf8379006e 0x11b2015c59b08ce) (w 0x54201bc35f06d6 0x5042da404781e6 0xc428d875880f3 0x1b41368173092a)) (q (w 0x10941df818102f6 0x12341f1848302f2 0x1b6c03c82e3047e 0x8cc2c3857d0b36) (w 0x200413886f880db 0x3040368597053a 0xb8c03c825b06f2 0x1b6c2be804304fa))) (q (q (w 0x306080813280db 0x4063c2817f0f2d 0x5ce23e87d9006d 0x86c23e841b006d) (w 0xb742ce41778776 0x6061bc871c82ff 0x9b62ce87850b3e 0x6b4096870f0b2d)) (q (w 0x164c19384eb097a 0x1fcc2c281a504da 0x16441ac859d08ba 0xc41068367011e) (w 0x15ec0bf80370ee6 0x11dc08041a586da 0x6960bf859d034a 0x1634098850d0281)))))) (q (q (q (q (q (w 0x164c17a83490dba 0x23c0888543062e 0x10342ce845d0112 0xdf40468104811f) (w 0x1a42cf871d0466 0x1e1407a858500a6 0x85c018859b0f2e 0x1a60bf859d0202)) (q (w 0x4242bd8709011d 0x69423c87970f0a 0x40410b8031025a 0x167a046c17f0b3a) (w 0x23421184030df6 0x40410b878500d2 0xecc0d2847902fe 0xddc38e40698b3a))) (q (q (w 0x105c236859f011b 0x11e40348597083a 0x16740bf81a50f0a 0x23e0bb80698b02) (w 0x3d637d81d70b05 0x3d42be844107c1 0xc9c04481b081eb 0x1e7c366852f0d9e)) (q (w 0x123424183790b26 0x100c07a85870b3a 0x165c1ac80370b22 0x5cc23d847d0c4e) (w 0x167c034859d0b36 0x6cc33985ea81eb 0x16442cb81018192 0x17aa082c45b08b2)))) (q (q (q (w 0x1c242a180df0d1e 0x115c20281010846 0x23c1b385db0192 0x1b426f40df80d2) (w 0x120c2c683830702 0xfec203835902d6 0x1ab435d828908f2 0x16243fe85290102)) (q (w 0x7e404780310a82 0xbe410885850af6 0x165c2c8859f0db6 0x160c06f80ad0112) (w 0x16740f3858703a6 0x1a407a821d042a 0x1b603682a08203 0x5ac241858d0702))) (q (q (w 0xdc00583fb080e 0xc42a0858906b2 0x8742bd81f9011e 0x1b6c17c82110b0a) (w 0x160c06f85910b3e 0x16740f3858703a6 0x2e03480f5042a 0x2c23c86bb00f1)) (q (w 0x2b4080801f002e 0x167c36d821d0112 0x161c0e9858301be 0x3d410a859d03ce) (w 0x115c0d9859700d2 0x1b436d400b80d2 0x81c06082fc80db 0xb8c036832f0686))))) (q (q (q (q (w 0x41401582f903f2 0x14a400b801f07d6 0x6cc10e80ad0106 0x1b6c06f85970016) (w 0x166c04780310b3e 0x88c0e9858303ce 0x3d410a85870b3a 0x1b8c3ea401780d2)) (q (w 0x5c2c6833b00a2 0x2c17381b30112 0x166c246859707d6 0x37c2c881050056) (w 0x79c2c381d30b06 0x1a407a82150b3a 0x20c40885288017 0x37c0d980ad08aa))) (q (q (w 0x79c2c381d30b06 0x3d410e82150b3a 0xddc236401780d2 0xec423c8483083a) (w 0x5c2a385df006e 0x74c2c1823f0016 0x8542c3859f0b3a 0x161a005c06901ea)) (q (w 0x1a407a821503a6 0x21427440178b3a 0x1f2c31d80c50762 0x5c2c181e70382) (w 0x1214115848706fa 0x167c07a82150016 0x1ff2005c59d00d2 0x168c2dc401784d6)))) (q (q (q (w 0xde03b860a8057 0xeec23e835f0841 0x67c04b40518436 0x372032c065046e) (w 0x15d2034c0db0102 0x1860308065042e 0x172a032c3610925 0x15c2036c61d01fe)) (q (w 0x58c09240818206 0x1af2041c3af026e 0x1852047c65503d6 0x1af432a81df0f6a) (w 0x25c047859a812f 0x3ec0e282d0811f 0x61c176806702f2 0x16424186cb06d6))) (q (q (w 0x3fc1a283790456 0x74c31640598d4e 0x1b7a04bc6bd0caa 0xe5c099801105fa) (w 0x30c37f80d100f6 0x200c3de83c90366 0xfc33387cb0476 0x25c3e588030476)) (q (w 0x166c35f80590632 0x1854047869d0096 0x4635e865503be 0x1af40ef81af0c29) (w 0x8cc3e5820080b3 0x23e31680110d7e 0x64c10a81cd0c29 0x4600886bd011e))))))) (q (q (q (q (q (q (w 0x1af400881d90b35 0x61c1d84011811e 0x4600886be811f 0x11ea04bc3450721) (w 0x4432a820f0a7a 0x84402c40ad8d7e 0x1af405681df0c2a 0xb440bc40118022)) (q (w 0x2b611c863a80b3 0x178428181e90ca9 0x66401840c18022 0x37e0b48166818b) (w 0xc207ac1690341 0x87c0184101832a 0x4160b484228207 0xc202bc16900ad))) (q (q (w 0x5a43a941098322 0x4ce0b4819c8223 0xc209bc6490061 0x240184163883e) (w 0x59e0b482688013 0xc2028c0510061 0xb1418740318916 0x55c32841698582)) (q (w 0xe3414a41578d32 0x19141a780450532 0x41a0b9c26104c6 0x3b407881350092) (w 0x19c24a849d01d6 0xa8427084eb01c2 0x114193811f0106 0x19140448447069e)))) (q (q (q (w 0x98c133826502e6 0x9541fd868304c2 0x6bc2b1841303f2 0x172c1af836b00a2) (w 0x155c0e6875d0bfe 0xe6c0da84590c82 0xc6412d833305d2 0xfac1ac81d90b0e)) (q (w 0x124110861c8093 0x4432c836d0b56 0x111c04185628093 0xb7c0e685ff06be) (w 0x2f4033814d00da 0xe0c0b980490c9a 0xa541c681c50cae 0x1914022834f0542))) (q (q (w 0xafa024c26104c6 0x178200fc30d003e 0x7403e40838022 0x2f607f8624803b) (w 0x16fa075c1870475 0x42412540ed83da 0x7f4137810b045e 0x8540f180b481e3)) (q (w 0x15ec2e086fb0dfa 0xaa05ac5bf01da 0x57421a85c10302 0x16c419d84650826) (w 0x7840f8402b8b7e 0x2d401580f10af6 0xd7c2ae402b8b76 0xac0eb85a6816b))))) (q (q (q (q (w 0x6ec2d0402b8b7e 0x2d2015c5bd0056 0x17bc23e87d90f4a 0x1682015c02b048a) (w 0x3b62df81e303f6 0x1cca015c02b0b4a 0x3fc01e8743014e 0x13b40378066814f)) (q (w 0x3c629786cf0a5a 0x121c0de83710141 0x1bc07886db030a 0x1b3c29684ed08b6) (w 0x1be19983c50a5e 0xac050c1df0b55 0x13b426d40f18b7e 0x5e4296806f06e2))) (q (q (w 0x1ec05880d100b6 0x30c37f81b30b7a 0x8ec01f86670792 0x3fc3e588030666) (w 0x119422d82ff0f7a 0x16ac025857b0b7e 0x1682037c5a70056 0x3c42d2806f03d2)) (q (w 0xac2d585c10b7e 0xac2d585bf03a6 0x152c0a082428057 0xe940f485a107ae) (w 0x3f41be84030c56 0x170412285bf06aa 0xf6c05a406f8056 0x11f43d2806f0906)))) (q (q (q (w 0x1be23d802b0b82 0xd7c07e861303ed 0x170423e802b0b7e 0x16fa037c06f0b56) (w 0x442050c0ed0142 0xf5c061812507b6 0x1fb43de86b909f6 0x74c2d085a70282)) (q (w 0x12c2bd85c103d2 0x2842d285ef0baa 0x1be01585bf00de 0x1bc01580ad0b81) (w 0x78c3e985a48057 0x1bc2df802b0b42 0x74c0f985aa8057 0xae2df802b0b4e))) (q (q (w 0x77c0f581ff0b49 0x16fc2d5802b0b6e 0xac07681f08057 0xaac00080ee8057) (w 0x1be11e802a8003 0x1b0400081e30c31 0x35c01f87108143 0x4a056c23b01ba)) (q (w 0x430c859f03ca 0xac205ac0a10c62 0x430c80b50052 0x28605085e50c62) (w 0x28400081cd0c31 0x7f412840018d82 0x1a43f040a18202 0x44c01540b5807e)))))) (q (q (q (q (q (w 0xd7c249847a8187 0x1a427e40d788fa 0x13b4130809c81db 0x174425b8023069e) (w 0x17642e4820901a6 0x604127820f02fa 0x1bf403082330df6 0xfac3bd80010236)) (q (w 0x4b4230802f0106 0x172a011c797012a 0x8e0d580230f26 0x1362030c48d0105) (w 0x26c067809d8c72 0xa140f784d881df 0x3bc36c86e1016e 0x1e4c12281e70066))) (q (q (w 0x19ac00040338b8e 0x171c12281e70066 0x51414283d48067 0x29409084d9017e) (w 0x1e4c06e866701b6 0x46433540ef8b8e 0xcc077800101e3 0xce2e3824503ce)) (q (w 0xcc01d80f101b9 0x171c12281e7014a 0x1e4a077c0010f26 0x120415340f18366) (w 0x6fc000866b07ae 0x1d1409084d9028a 0x171c3c9824503ce 0x154a07ec0ef0066)))) (q (q (q (w 0x1fb40df84d9030e 0x3bc07e8565028e 0x9140f3803d0066 0x2ec0f340338b8e) (w 0x2ee2e38793048a 0xec2b2814309b1 0x1e9c2a885dc8077 0x3c404480a90bae)) (q (w 0x174409884d90246 0x1e4c01e80bb0076 0xcc12281e70b8e 0x79c3c987bd0bb2) (w 0x94c00040ef848a 0x2ec01d80ef005a 0x171c12281e7007a 0xccc04c403b8066))) (q (q (w 0x19c0a181f48133 0x26415c85d08177 0x294044803b0766 0x2a42eb85c70292) (w 0x1e4c12281e701e2 0x3be019831904b6 0x1b3c041852f00b5 0x96c199845b0546)) (q (w 0x17741d485510632 0x2ec044803b01de 0x136405485d70002 0xcc0a480f1014a) (w 0x1e4c12281e7007a 0x8ec06d405b8b8e 0x18c02d85d9017e 0x29426c80010176))))) (q (q (q (q (w 0xcc0a4803b01e2 0x1e4c12281e7007a 0xfd404140338b8e 0x34404e403b8ba2) (w 0x16e3de81b30136 0xd7418d825704f5 0xc040d380930116 0x17341318805002a)) (q (w 0x136200ac2e90a92 0x1ef402d81490f62 0x1b3c37880150bba 0x174401d84710a5e) (w 0x1e4c12281e7069e 0xbfc2338033065e 0x5603085c70bb2 0x5401dc34b0bad))) (q (q (w 0xd14019824503ce 0x56019824503ce 0x79c00a845b0075 0xaa00ac033048a) (w 0x1e4c0f380150eca 0xce2f18015848a 0xa4c14d80170031 0x6610e802a802f)) (q (w 0xee1c982bd0209 0x194202dc02f0c05 0x19042ab825502d6 0x158a030c1f90cae) (w 0x1c1a04ec35f06d6 0x492054c23b068a 0x58400740bb8276 0x22c074816f02be)))) (w 0x10c43f483010126 0x142c28484b30936 0x1164131833b0772 0x9385d2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,254),(3,128657491853445),(4,6752269528935523483692),(5,1245208),(6,130307497607315),(7,262470491963644302907209203716),(8,1384560),(9,12281905192),(10,92367097438248),(11,8412688191693260398790),(12,12685058076),(13,4340913555048982131126227610738821),(14,4624924243810295331369032011096200),(15,125359158239381),(16,126944922307526112217727024),(17,27916242350470852292698446729450946589),(18,12618536781614682906631),(19,6641589058989466239028),(20,106115154387097),(21,1277980),(22,13423403111),(23,974901),(24,15369510956),(25,11274821672),(26,106115154387046),(27,14227767348),(29,71637488915336050267914285),(30,824251101457096769),(35,7261555777360648136048754446631013),(36,36723939776079881866343968087678165056),(37,5704785945),(38,1017933376916193461),(39,15369470072),(40,105565263495212),(41,34155954888288459867660308),(42,65289410710595752024064153),(43,918820095353978925),(44,8191327258410162061456),(45,100067638714487),(46,68916889258322026468835528),(47,62642262883220053145554774862628200454),(48,20828539460787970850048669838696838827956911710228),(50,71636824764978904806457388),(51,11678236816),(52,972865490711109768),(53,68916889244808478203486355),(54,7084238822330750910504),(55,1482780),(56,860280448701702289),(58,114910307860625),(59,14228562004),(60,100616656527462),(63,130869245464505973024653331),(64,106115422822553),(65,917544),(70,140202430963895),(71,131407344558183),(73,741808666474515009852708887067441803436170799817081200646),(75,999920077985022105),(76,453122628184976713726607040532),(78,128657693081664),(79,959379432719794325),(80,106114214789164),(83,7933005275835790966849),(84,968369588738924692),(86,7969817694243189366932),(90,65289890285401574774874257),(92,999917878961709203),(93,1017906985616826470),(94,963863239258193974),(96,12147695728),(97,10805780508),(98,106114751537196),(99,963870386419851410),(100,959382731389051049),(102,8449577170192060063846),(105,93091568020693064557502484),(107,105565733257260),(111,1053944579064422445),(112,2150123604822501335320604474130436),(117,131404458631321),(118,534854781218045729352788877448),(121,886420382720331309042683936869),(122,864788446912315437),(123,65289890285392777876488328),(124,7084410014100092207265),(127,100616656592982),(129,12684861484),(130,1067481769849749549),(134,10805829785),(135,12953329823),(138,841835800446736092254993555485),(139,7674714822310257369228),(140,10805780625),(141,12953329817),(142,12953329809),(153,105564995911725),(155,761199606222594092),(159,96218610196582),(160,100616656707686),(162,100616522457190),(165,819750800901554279),(167,837725059920863261),(171,1026937276159164516),(172,125352379490345),(173,7221013222030961232167106725191725),(177,15368765484),(178,8053506088),(179,130307430506541),(180,1067471873238515917),(182,1053962173800874068),(186,2292167331389503088786219503059017),(188,122060287901856),(189,12819243169),(192,140202162528439),(199,11275534389),(203,71952923323898028316200825788630859796),(205,107598567364772951415496749),(209,7121204404911619604625),(211,102762974721744530773147677),(226,905316444572688534),(229,12215287833),(231,3969690554303389798426640819151690690132615174),(243,105564391800953),(254,12953559084),(257,7379521881134630641736),(260,279804977465557526442846486548),(275,15705284728),(276,122060555944017),(280,8449509606301105324134),(285,11678261401),(291,107598567364772951415431209),(298,103915996053562),(300,108312768168068),(301,14362927207),(302,8634067138275356352716),(303,12080128052),(313,1053968221517553861),(314,8412616116501197168692),(315,954875284611965060),(316,15495773987504701005869),(317,1482796),(320,15369789542),(322,14362935495),(325,103367511432038939214929939),(331,267426182052135883570458206230),(332,905316444572688532),(335,990910678767501457),(336,7969898772232433442952),(339,999917878022185105),(342,120407396073604),(349,122060287877280),(353,15369609318),(356,57430728629159628469370982),(360,114912656949392),(362,106114751733918),(363,15705260236),(366,105563317805109),(367,14027432137),(368,14027432081),(369,14027399313),(370,131403519107230),(379,7084401006900703100973),(380,10201079849),(382,981902380739747986),(388,2292162375397847256624197068423197),(399,106114214666373),(400,102762974726247580644745236),(403,12544330956260780974100),(412,100059182432284),(416,14564384981),(417,14564384969),(418,14564384921),(419,972870438513459345),(421,14564368537),(423,14564270233),(425,128150638308093626264731674),(431,1810651),(435,1810645),(437,1810637),(438,1810589),(439,815240603264786552),(442,14967070935),(443,17114587355),(444,17114587351),(445,12953436321),(446,17114587295),(447,1933517),(448,14967087321),(449,14967087313),(450,14967087265),(451,14967054545),(452,14966988961),(453,14832836817),(455,122060556402896),(456,122060556402848),(457,122060556337312),(459,120960776274080),(466,15772442726),(475,107602146123207890080407588),(478,7859177755599434850368),(479,131407545745511),(486,108203214796077944535818278),(491,130857051668582),(492,1071980969417031782),(493,140203773485158),(511,13134626775416653520932),(516,16040804540),(519,32644797613785568709779494),(534,140203772993638),(535,1031442525658071142),(538,21436195036172093023793642868339974214),(547,7084364964907732607040),(569,84120693014556),(575,15839567974),(585,1067472971339661356),(586,3383655),(589,3514709),(592,1053962173263708200),(593,117659824758903),(594,126035018231867610875183154),(599,846787561231138974403494821961),(601,3547437),(602,3481969),(607,2941239),(611,3547457),(614,128657491853432),(617,3514697),(619,100067638706241),(626,3449173),(630,3383639),(632,3449175),(636,1026909785281298532),(641,1581237),(642,3449189),(643,2924885),(652,7221379654700699738004498948890644),(657,864780198695960640),(658,37887379405293939354674200972111290504),(665,103367511432038939215175702),(671,125355600773225),(673,1067470223769706644),(684,107598567373788947568500777),(685,12080971801),(689,1053962173263904832),(690,905319193217540233),(691,1053962173263806516),(694,15167840403),(700,963870936712544405),(709,855784545856987280),(716,15369535590),(729,279805582444985181619504750612),(743,13134568225872584286281),(749,1933525),(751,15369650278),(772,12618117933655130808342),(775,990906280721260697),(781,777463219196379063835288641562),(787,1745084),(794,130307497607288),(797,104465886945382),(809,130857252995174),(817,125908310098083),(818,12147957907),(819,6752323570481449033864),(820,1031433178601300070),(825,15369650339),(828,125357748330601),(833,19275996696640531701791573239889805380),(837,2393611563733162676467502080901140),(839,963870936913961112),(849,7010586999660775391376),(850,15772303462),(854,100616656568422),(857,12617449524),(860,1022416631484268646),(861,1067478471247413351),(865,12080128055),(866,15839273141),(869,864796144299327633),(870,113643749955255696165109847),(871,3416405),(873,3481957),(874,119307280253000),(875,15168397459),(876,972878135094853780),(878,963870936712544402),(880,972895729294188692),(886,103669669090959102281662484),(888,3416421),(891,267426484283635823224025587732),(895,100616656674966),(896,102816551452724),(905,905324141758062694),(907,96721112950556404138606640),(913,125909249728645),(915,14765531317),(921,118209782268057),(924,125909249630341),(925,104465886945443),(929,118210252169369),(930,7969817698090406273160),(932,869298093518225553),(933,58337644476375782539436084),(940,911162558709727164258098618413),(942,12886392873),(943,6896306493930186499712769287430157),(947,864791192133959733),(948,819747499278778393),(957,100066833408053),(958,12886393000),(959,104465886994601),(961,103367511432038939215175750),(963,12080128041),(969,12080971841),(970,8191327264457341984921),(971,92369178271797),(978,1679548),(982,963870386419851413),(983,534854781217969167059612000392),(986,14295670937),(988,12282282007),(989,12618036868861838139465),(990,12147957893),(1000,12282282143),(1001,1532085),(1005,105565196853289),(1010,12214247465),(1012,841834289289466077568756719645),(1014,100616455266451),(1016,14765482165),(1022,125358554259588),(1024,100616656674952),(1026,12544240881519320178708),(1028,963870937719292056),(1030,12147687468),(1034,12214345753),(1036,1004420378876240035),(1044,8053489692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455115,get4 s2455115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x2fe30885190c09 0x5b204bc375012d 0x3461c782df04ba 0x13e2074c3790001) (w 0x46406e40b7816e 0x2020c34f0082 0x77c01b40dd8472 0x77c12f40ef8d3e)) (q (w 0xd6431a847881e3 0x1af410483210d6a 0x40c0808d0d52 0x18fc06984bb0936) (w 0x254009812908c6 0x66c02786b4811b 0x1b4c04682f70d7a 0x6ac31f80d30972))) (q (q (w 0x39c009812908c6 0x12c005404f812a 0xddc000408d81de 0x19a418c828481fb) (w 0x30430a410181fe 0xd6402486828183 0x15b406340498736 0x41e0f285fe818f)) (q (w 0x1b204fc09f0a85 0x4262ff87db039a 0x42e30e81d90cad 0x52077c0ef0c95) (w 0x2054085401583d2 0x446008853e8217 0x185a055c0ab0365 0xd7c393411384ea)))) (q (q (q (w 0x47e1a782a68233 0x1ce2090c46f0515 0x3c408441238502 0x4a619882968213) (w 0x1aa09ac467095d 0xc64053406b85ea 0x4ee22f87e8814f 0x5d200dc0290035)) (q (w 0x40411841438662 0x52622f8682828f 0x185a02fc46b00bd 0x8cc00040bf817e) (w 0x57e116800082bb 0x20b0c42d0001 0x8fc000416b8482 0x5be11a800082db))) (q (q (w 0x20b9c2370001 0xdf4000417587b6 0x5fe244800082ef 0x20c0c4850001) (w 0x120c0004185890e 0x28e051802a8003 0xaa0c8c2190055 0xdb401541938426)) (q (w 0xae081802a832b 0x15a072c0e701c9 0x39c057405781ce 0x39e07382f6815f) (w 0x4a2081c16d00cd 0x1eec32641998826 0xa3a0cec37101d2 0x9fc2d981990196))))) (q (q (q (q (w 0x134c13183e5067a 0x32e20985cf0a12 0x23e000808f0309 0xa120ccc2e300f9) (w 0x5d400083d901d2 0x5a402e419f874a 0x3f4047405d85e2 0x5a60f18656811f)) (q (w 0x4e437f80cf02a9 0x85435940cf877a 0xa431441558c2e 0x178c3f286168343) (w 0x17140eb85fa834b 0x7642be41ad8ef6 0x5740c241b183ae 0x6ee1a386a2836b))) (q (q (w 0x6f62cb81eb0ca1 0x139408980bf006d 0x74c2ce40bf8a0a 0x42e08585870b06) (w 0x1d9a089c03902a1 0x5bc03341d781e2 0x3a400041d982e6 0x7b60b6818083c3)) (q (w 0x11f20b4c1690b95 0x1bb430441938326 0xe5c044837106b2 0x116c1a78041023e) (w 0x69c049404185d2 0x116c209812b04c6 0x7c60ae824e83df 0x44435a83ed0cf9)))) (q (q (q (w 0x3a40c241f38cf2 0x7de0bb82d483eb 0x3c07084750c35 0x7fe0ae818083f7) (w 0x6fa084c10905b9 0x1ed40de41bf82da 0x1cec05b41bd848a 0x200427c40b78382)) (q (w 0x19c01f823b0cce 0x55c3de816b02da 0x1ef405b81bd048a 0x9140de8157002a) (w 0x540e98628802b 0x4743a440158d6a 0x542818650816f 0x55e07e81b4802b))) (q (q (w 0x78c0e681a10bb9 0x165a0d0c0150c22 0x5430881a103ca 0x46c04b41a18d6a) (w 0x3c435a409786be 0x560d08651002a 0x8ea0c9c1950325 0x1dfc1bd41a182c2)) (q (w 0x6423e41bd82ba 0xae01580d68033 0x35e32b81db1051 0x1be06b806f0fb5) (w 0x1bc019c0330b95 0xe44075818480df 0x195a06bc0e903c2 0x15401640eb8fb6)))))) (q (q (q (q (q (w 0x1e54223816b028a 0xb639986e10e86 0xb202ac25b0529 0x111a016c0e9068a) (w 0x2c40e186d91032 0xedc28084ed0a66 0x119c1b880fd05fa 0x3bc016864d0666)) (q (w 0x50c0ba41458cae 0xd6404e82d90c8a 0x19c1c88179023e 0x6140c3816b0476) (w 0xb432681450002 0x30413d841301de 0x7ba0a1c6570356 0x191410282470a0e))) (q (q (w 0x50c3e9834f0c66 0x9ec06086650256 0x19042ab80ef0666 0xb432681ab07e6) (w 0x3ac3ae865703ce 0x79c3da801500de 0x19a016c0eb0cae 0x19a060c16d0542)) (q (w 0x61408f816102d6 0x1e1c01640eb8002 0x824198875e8287 0x516131845f05d2) (w 0x10e411d82d902f1 0x7840c28425030e 0x51435480e9068a 0x12cc24d851f02e2)))) (q (q (q (w 0x91c28585090a0a 0x720a2c4130256 0x8ec2b2806705c6 0xa7a00ec34f03da) (w 0x5d411d8067044e 0x5a0b8c34f02c2 0x156412d85050042 0xf400e842502e2)) (q (w 0x5435e84130316 0x19f4053834f101a 0x541f78133028a 0x82c0c5875d01de) (w 0x1bc0a181e904f6 0xb40f486bd005a 0xb4077804b0016 0x76c3da825e802f))) (q (q (w 0xb417c8017005a 0x28c14c40178066 0x11a4036401d8186 0x6fa010c65708ce) (w 0x1ee418e402d827a 0x1442ff802f06e2 0xce32b833305d2 0xfc09b80090a45)) (q (w 0x6140b0816b00ce 0x13b43f680330002 0x45404c84e10282 0x17fc01580950cae) (w 0x7c14a400980a2 0xe0c345829904fa 0x1141a78359070a 0x3f4249847906e2))))) (q (q (q (q (w 0x254199802f08b2 0x42400486450056 0xb7400a801703ae 0x7e02885ff0cae) (w 0x61408f816b0205 0x540048645003e 0x75c16e8109002e 0x2602885ff0cae)) (q (w 0x176c067834b00c9 0x75c16e800901de 0x195c00b80510bfe 0x7e07d81c48013) (w 0x6140c380f90486 0x1492015c0e903c2 0x2c40e280d90712 0xdc43c1831d04fa))) (q (q (w 0xbe1748045069e 0x103a019c4030001 0x162028c129036e 0xdac0c380f90d96) (w 0xd1406b81e1030a 0x199435c405981d2 0xf5c0c1824280cb 0x2ec223406d8302)) (q (w 0x19c06f803f01aa 0x1b40b081750476 0xec23c406f818e 0x5dc0008175013a) (w 0x144032806f021a 0x6bc10880590c9a 0x3bc30e81cd0bfe 0x5c00880090826)))) (q (q (q (w 0xee3228657002a 0x1bfc06a80390a45 0xc740a080b10fda 0x5340108371033a) (w 0x3fc17486570676 0x3cc03a80668073 0xe4c212816b02da 0x125401c8001030a)) (q (w 0x824280808909da 0x642ff812d02b6 0x53401081950186 0x1914131801107d6) (w 0xe607f865701de 0x11c203ac12d0611 0x116413f805f086a 0x148a02fc33b07d6))) (q (q (w 0x5b43f680df024a 0x18ec0a0819f00ca 0x6bc3de821100be 0x3fc01c80750bfe) (w 0x842ab86450076 0x2420980ef029a 0x195c00a80170022 0x5dc032806e8073)) (q (w 0x6bc108802b0012 0xe430e81cd0bfe 0xe4201dc657002e 0x5840ba823b013a) (w 0xe41a7803b0002 0x22c059807e8077 0x99c093800f01c2 0x4ec1da83ff08ea))))))) (q (q (q (q (q (q (w 0x1b3c37884a504f2 0x116427b84ef09e2 0xba40d483eb0826 0x158a007c39b0666) (w 0xbc1c782df0066 0x12423c8167001e 0xba4199803b04b6 0x84412a802b0c9a)) (q (w 0x7342ff801d035e 0x116432085570c3a 0x104c077814d0042 0x5c00883eb0012) (w 0xe41a78657002a 0x14c3528562801f 0x22407e82df05fa 0xe441cb80690c66))) (q (q (w 0x65406181930532 0xd3c0088009002a 0x3fc18c8039008a 0x13ba019c017001e) (w 0x8ea01dc4f7032e 0x2c40e281bb02da 0xd3c1b88177063a 0x3740a7404981fe)) (q (w 0x124075818500a6 0xcc10680950076 0x5340108459025a 0x441f580090826) (w 0xccc1748039002a 0x3bc00b800f01fe 0x1f4406040218cae 0x1c4c09c873b04b6)))) (q (q (q (w 0x1d143de85230ffa 0x3fc18c80210bfe 0xe41a78045001e 0x7342ff400f802e) (w 0x187400786570f6a 0xce1f581108043 0x2b4031816d0b15 0x3c1a58021019e)) (q (w 0x86085800f802e 0x17fa01cc40301a1 0x65400c803b85ba 0xa8200cc00f0cae) (w 0x52432282610086 0x9f4356839b0196 0x18243c180670162 0xcfc1b881770702))) (q (q (w 0x195c23383eb0826 0x1261ac802d05d2 0x115c0e180850db9 0x4212840701e6) (w 0x138427684950092 0xfac1ac809d064e 0x193423385870022 0x50440440498cae)) (q (w 0x1aec02640638196 0x1a3c0bb806700f2 0x1c41c9404d805a 0x19c0a082e300cb) (w 0x614000816b077e 0x59c0318645009a 0x1934016804908f2 0x442c38091020e))))) (q (q (q (q (w 0x3c010801901de 0x195c00a80170012 0x5ec24a8046805b 0xb8c182817909c2) (w 0x191417383430086 0x1024232806108ae 0xd7c1fd8175080e 0xcfc22c8359013a)) (q (w 0x5ac03384250122 0x7942ff81e1030e 0x161c01680e9030a 0x64077801107d6) (w 0x195c00a8009001e 0x54200cc021002e 0xaf4032404782f6 0x100c1df81050282))) (q (q (w 0x5ac033801908f2 0x3a40f08185030e 0x840048017005a 0x27c03585228033) (w 0x41c05580c90d1e 0xb632b83670b0e 0xd040f0803900b9 0x176c0b3802d01d2)) (q (w 0x5c00c82ff06ce 0x26010800f0012 0x712007c14d0025 0x66022834f0f5e) (w 0x3e406800f09ad 0x1c04010c02b00b1 0x9ec078402b83a6 0x3e00b8009001e)))) (q (q (q (w 0x6140c0817702e1 0xdbc40c8124805b 0x37c033803f01aa 0x1b40b08175018e) (w 0xe60a6801302ee 0x20140d3813b039d 0xba422f86cf0de2 0x1ae2024c33104c6)) (q (w 0x1b2026c455010e 0x53400980390342 0x26c026403982ee 0x39405880390d72) (w 0xdc40bb80fd0a66 0x18bc354846f01de 0x8a201cc14d0026 0x5d421c823b044e))) (q (q (w 0xe4000842502c2 0x14402484ef0a3a 0x104c33e81f30662 0x20a42b9818d002a) (w 0x71c35986170422 0x18bc008800f0d52 0x12c005814d0026 0xe600b800901de)) (q (w 0x40b8810d003d 0x4fc023401f805a 0x11e11d8045005a 0xe00180a501ed) (w 0x641c48055008d 0xd3c0a6801302ee 0x61c0c24047808a 0x12fc1e6404d8002)))))) (q (q (q (q (q (w 0x5fc09884250372 0x71405880fb02a6 0x5411d806701ea 0x47c00780170022) (w 0x24077804b0016 0x1ff4023801f009a 0xe41a780450006 0x84431f81a9044a)) (q (w 0x11bc0e386170d66 0x534009862f0d52 0x24077804b0016 0x8440104003802e) (w 0xc0e386170d66 0x2c0a680130c5e 0x5c00480ef0096 0xce4024861e8007))) (q (q (w 0x1ab409a82028043 0x41b886090162 0x1c5a010c2e90042 0xd3c0bc817f0416) (w 0x9c010802f003a 0x10f43ac82d9084a 0x13b426384b5004a 0x14b429c852f0a6a)) (q (w 0x2f419984670d9a 0x3bc025800b03a6 0x77c246818d0826 0xc1f5800f0012) (w 0x3e00b8011002a 0x3c18c80ff0055 0x12c005800303be 0xe004801701de)))) (q (q (q (w 0x1ed400481c70c2d 0x744005400f8006 0x5340b28009001e 0x1ed4013400f802e) (w 0x2a00ec1df03a6 0xc007801d03d6 0x3b2001c0170012 0xb8c307400980e6)) (q (w 0x5e0ba8180801f 0xb9200ec2d5049d 0x86126824b021e 0x164c05e81cd0c19) (w 0x9e0a785fc804b 0xe4c00d82c700ad 0x52015c11d022e 0x5dc0c2402f8066))) (q (q (w 0x1e9420181048067 0x13c33e403988f6 0x5d2022c6170d3e 0x89c30b804780a6) (w 0xce01982d4809b 0xc0ae81ad0349 0x860108180809f 0x2c00481450da9)) (q (w 0x18bc102815903aa 0x5431f85e30d7a 0x189c03b815d02be 0x7840c48727032a) (w 0x47412880c50072 0xc010804f03b2 0x241c0800080a3 0x6c43b4400983c2))))) (q (q (q (q (w 0xe402880090016 0x4743938251018a 0x840ae81d9009e 0x8540d240098006) (w 0xc0ae80398012 0x2410a815d035a 0xe4001404f8006 0xc0048215035a)) (q (w 0x254026860e8073 0x7fc013869f008a 0xe5a026c6bd0c2e 0x134028c34b06ce) (w 0x7c40be806700f6 0x6d40bb81ff0236 0x6440fe8617031e 0x54004820f042a))) (q (q (w 0x8a026c0030072 0x175c2ec84130666 0x7f400a81e30106 0x13c0fa80090322) (w 0x1812011c04d0006 0x5c058805f0082 0xdac1c0856701b6 0xccc30a854f0946)) (q (w 0xd4a020c1f50c1a 0x1b4c1ad847501c6 0x3c30282470126 0xdc09582e90082) (w 0x153c30a874b0c1a 0x7e401185c50c02 0x8540c8802703fa 0x7d400a8009041e)))) (q (q (q (w 0xbc1b88157009e 0x19c039807b009a 0x6d40bb81ff02fa 0xe4001811b03e2) (w 0x5f4033807b00a2 0x5dc0ff811b03e2 0x3e0018039036a 0x854007855b0015)) (q (w 0x82004c0030012 0x1eb2007c0b703b2 0x71414c817701d2 0x1b4c0cd867d003e) (w 0x25406980530972 0x7e09684610022 0x3a400e80b503b1 0xd2c1b3839102ee))) (q (q (w 0xa40aa801f0d3e 0x644013811b0142 0x2c040800f042a 0x188c03a861e803b) (w 0xa400c8025039a 0x11c16b401f8236 0x2a40f082bb0112 0x7c04b80e9068a)) (q (w 0x9c08d80a10022 0x20400782150322 0x5bc0b9801d0016 0xe2c1c0802a803f) (w 0x86014811b016a 0x49c097839d03f5 0x2fc10486f70986 0x68c02b80890566)))))))) (q (q (q (q (q (q (w 0x182403e80b10036 0xfc1b883870242 0xcbc2fd81a90c02 0x13bc014811b016a) (w 0x104c2a786050092 0x11e200dc015006e 0x41708175020a 0x17c010801b0056)) (q (w 0x104c00c80250c0a 0x9c008811b0142 0xa402d80810322 0x7640b982230016) (w 0x3c10a854f0492 0x74017801f006e 0x4600180150012 0x14089814b02e9))) (q (q (w 0x78415d80af0ace 0x3a41a280b90152 0x92400f8011012e 0x3c0c8821502de) (w 0x24005811b0052 0x93a002c0150006 0x2c08d80050066 0xb42002c0030012)) (q (w 0x5dc0748019016a 0xd9c1cb82bd0722 0x46c002834b0bb6 0x24001800b0052) (w 0x3c10a81ca800b 0x6d40fb81f08017 0x4400580048023 0x72a005c0030012)))) (q (q (q (w 0x854002800b037a 0xe0018009001e 0x16033856500f9 0xa004c2d10725) (w 0xf04001400b874e 0x4620e8002801f 0xa00ac4170005 0x198c00140198e46)) (q (w 0x7631a80028037 0xa00fc2730005 0x166400140218786 0x9621780028047) (w 0xa013c47f0005 0xa0400140298586 0xbe32980028057 0xa019c7390005))) (q (q (w 0x177c0014037819a 0xfe33980028073 0xa006c00d0005 0x51c00140418246) (w 0xc60188002808f 0xa024c1630005 0xfc12c40038202 0x16740ee8656807f)) (q (w 0xbcc36b803e809b 0x9c0118015003e 0x9a00cc02b0032 0x5416b401f803a) (w 0x4fc017403f8022 0x64423e402f82c2 0x3f416b404f832a 0x662028c185002e))))) (q (q (q (q (w 0xce01980570086 0xc7c15682fb0071 0x6c007801505ae 0x5cc0ec82d50066) (w 0xbc014837b00a2 0x13c01880190056 0xa6008837e8037 0x17fa018c01b0359)) (q (w 0xc601881d704be 0xce3f8835f007d 0x32021c02b0175 0x3e4004400d8dae) (w 0xd7c07e81850d96 0x3412c8041000e 0xbc01980df0086 0x9c0118011002a))) (q (q (w 0xc4281802b0092 0xe440d08000800f 0x1df2004c35f01fa 0x1e0188503000e) (w 0x3608c801d0d89 0x1c1a78009003d 0x6c0e485e28023 0x5600386170c5e)) (q (w 0x18bc00a86c30cad 0x8ec1c94015800e 0x4365816105a2 0xa41af80fd030a) (w 0x12c2ce8011003e 0x5400687d30cae 0x600c80070d3e 0x1e2ad87970b01)))) (q (q (q (w 0x15e2001c7130005 0x50402381b3004a 0x401a8006801b 0x1e00c808d0076) (w 0x7fc0ba81570acd 0x78c25040118052 0x440ff817502ae 0x400380030052)) (q (w 0x5607885fe8023 0xc00a80f102d1 0x1e0088001000e 0xbf2001c0030019) (w 0xdc0d9809b0012 0x140c00c81e7069e 0x400380030072 0xc28181e6801b))) (q (q (w 0x82001c001000e 0x1ef4014801184ee 0xac003800d0006 0x2400e40038032) (w 0x654026834f08f2 0x1e0018617009e 0x11ec23e835f0039 0x9c0ab801c8013)) (q (w 0x39a006c0010006 0x134016800901ba 0x185c0008007001a 0x195a003c0490006) (w 0x260a6804f0f26 0x5c0c280fd0999 0x24022802901ba 0x4c00c8049000e)))))) (q (q (q (w 0x702003c0010006 0x12c2ce87bd0592 0x6434f85030cae 0x2600080070006) (w 0x8ec03382e30009 0x4cc01480570022 0x11cc01e800902da 0x12c2ce880d0f7a)) (q (w 0x1c0d585030cae 0xc34f8013029a 0x600c802b0002 0x23a001c00b05ad) (w 0x3a000c001055e 0xa4000803f0006 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h63 h82 h89 h116 h120 h122 h123 h125 h126 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455115 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1505,Z2722,Z4020⟩,⟨(R u65 Z415 65),Z1787,Z3257,Z4114⟩,⟨Z758,Z2138,Z3775,Z758⟩,⟨(R u71 Z1171 71),Z2462,Z3942,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z87 u82 82),Z1547,(R u126 Z2799 126),Z4039⟩,⟨Z477,(R u37 Z1879 37),Z3372,(R Z4139 u63 63)⟩,⟨(R u65 Z849 65),Z2195,Z3829,(R u65 Z849 65)⟩,⟨(R Z1232 u120 120),(R u57 Z2499 57),Z3960,(R Z1232 u120 120)⟩⟩,⟨⟨Z185,Z1598,(R u57 Z2916 57),Z4065⟩,⟨Z535,(R u101 Z1937 101),Z3589,(R (R Z4166 u63 63) u124 124)⟩,⟨Z952,Z2250,Z3895,Z952⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z2589 u82 82) u116 116) u122 122),(R Z3979 u63 63),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z1712,(R u57 Z2955 57),Z4088⟩,⟨Z605,Z2052,Z3707,Z605⟩,⟨Z1032,(R u126 Z2361 126),Z3920,Z1032⟩,⟨(R u28 Z1408 28),Z2650,(R Z3995 u120 120),(R u28 Z1408 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1512,(R u101 Z2742 101),Z4024⟩,⟨Z440,Z1817,(R (R Z3262 u123 123) u128 128),(R Z4124 u120 120)⟩,⟨Z787,Z2143,Z3782,Z787⟩,⟨Z1182,Z2470,Z3946,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1581,Z2813,Z4044⟩,⟨Z482,(R u101 Z1891 101),Z3388,(R Z4144 u124 124)⟩,⟨Z875,(R Z2220 u123 123),Z3840,Z875⟩,⟨(R u57 Z1248 57),(R u121 Z2523 121),Z3964,(R u57 Z1248 57)⟩⟩,⟨⟨Z261,Z1634,(R u57 Z2921 57),Z4069⟩,⟨Z546,(R u37 (R u7 Z1962 7) 37),Z3620,Z546⟩,⟨Z966,Z2260,Z3899,Z966⟩,⟨(R u28 Z1396 28),Z2594,Z3983,(R u28 Z1396 28)⟩⟩,⟨⟨Z334,Z1734,(R u57 Z3003 57),Z4094⟩,⟨Z670,(R u57 Z2067 57),Z3713,Z670⟩,⟨Z1076,Z2368,(R Z3926 u48 48),Z1076⟩,⟨(R u28 Z1412 28),Z2655,Z4000,(R u28 Z1412 28)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u126 Z1533 126),Z2760,Z4028⟩,⟨Z453,Z1843,Z3319,(R Z4130 u63 63)⟩,⟨Z795,(R Z2166 u122 122),Z3789,Z795⟩,⟨Z1210,(R Z2484 u128 128),Z3951,Z1210⟩⟩,⟨⟨Z162,Z1585,(R Z2855 u120 120),(R Z4049 u63 63)⟩,⟨Z493,(R u101 (R Z1904 u69 69) 101),Z3472,(R (R Z4152 u48 48) u63 63)⟩,⟨Z917,Z2225,Z3860,Z917⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2537,Z3968,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z284,(R (R Z1658 u92 92) u128 128),(R u57 Z2927 57),Z4073⟩,⟨Z576,(R u101 (R u71 Z1988 71) 101),Z3653,Z576⟩,⟨(R (R Z1017 u82 82) u92 92),(R u37 Z2284 37),Z3904,(R (R Z1017 u82 82) u92 92)⟩,⟨(R u28 Z1400 28),Z2619,Z3987,(R u28 Z1400 28)⟩⟩,⟨⟨(R u71 Z365 71),Z1754,Z3073,(R Z4101 u63 63)⟩,⟨Z705,(R u121 Z2093 121),Z3719,Z705⟩,⟨Z1102,Z2382,(R Z3932 u120 120),Z1102⟩,⟨Z1470,Z2661,Z4006,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u126 Z1542 126),Z2786,(R Z4033 u63 63)⟩,⟨Z467,(R Z1868 u116 116),Z3328,Z4134⟩,⟨Z802,Z2170,Z3824,Z802⟩,⟨Z1222,Z2488,Z3955,Z1222⟩⟩,⟨⟨Z181,Z1592,Z2882,Z4056⟩,⟨Z523,(R u101 Z1932 101),Z3568,(R Z4159 u124 124)⟩,⟨Z945,Z2233,Z3864,Z945⟩,⟨Z1367,Z2564,Z3972,Z1367⟩⟩,⟨⟨(R u7 Z306 7),(R u101 (R u65 Z1692 65) 101),(R u57 Z2948 57),(R Z4078 u63 63)⟩,⟨(R Z596 u92 92),Z2011,Z3663,(R Z596 u92 92)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z2329,Z3910,(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R u28 Z1404 28),(R (R Z2644 u116 116) u123 123),Z3991,(R u28 Z1404 28)⟩⟩,⟨⟨(R u71 Z369 71),Z1761,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),Z4108⟩,⟨(R u71 Z739 71),(R u121 Z2106 121),Z3738,(R u71 Z739 71)⟩,⟨(R u71 Z1158 71),Z2414,(R Z3938 u63 63),(R u71 Z1158 71)⟩,⟨Z1500,Z2666,(R Z4016 u63 63),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1506,(R u101 Z2729 101),Z4021⟩,⟨(R u65 Z422 65),Z1799,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4115⟩,⟨Z759,Z2139,Z3776,Z759⟩,⟨(R u71 Z1172 71),Z2463,Z3943,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1553,(R Z2802 u120 120),Z4041⟩,⟨Z478,(R u37 Z1880 37),Z3384,(R Z4140 u48 48)⟩,⟨(R u65 Z853 65),Z2207,Z3830,(R u65 Z853 65)⟩,⟨(R Z1234 u120 120),(R u57 Z2503 57),Z3961,(R Z1234 u120 120)⟩⟩,⟨⟨Z186,Z1600,(R u57 Z2917 57),Z4066⟩,⟨Z538,(R u101 Z1938 101),Z3593,Z538⟩,⟨Z954,Z2254,Z3896,Z954⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z2591 u82 82) u116 116) u122 122),Z3980,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),Z1726,(R u57 Z2956 57),(R Z4090 u48 48)⟩,⟨Z609,Z2055,Z3708,Z609⟩,⟨Z1062,(R u126 Z2365 126),Z3922,Z1062⟩,⟨(R u28 Z1409 28),Z2652,(R Z3996 u124 124),(R u28 Z1409 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1514,(R Z2748 u125 125),Z4025⟩,⟨Z447,Z1819,(R (R Z3263 u123 123) u125 125),(R Z4125 u120 120)⟩,⟨Z790,Z2148,Z3783,Z790⟩,⟨Z1193,Z2472,Z3947,Z1193⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1582,(R Z2830 u63 63),Z4045⟩,⟨Z486,(R u101 Z1892 101),Z3390,(R Z4146 u63 63)⟩,⟨Z877,(R Z2221 u123 123),Z3854,Z877⟩,⟨Z1288,(R u121 Z2525 121),Z3965,Z1288⟩⟩,⟨⟨Z264,(R (R Z1654 u92 92) u128 128),(R u57 Z2922 57),Z4070⟩,⟨Z548,(R u37 (R u7 Z1971 7) 37),Z3635,Z548⟩,⟨Z969,Z2262,Z3900,Z969⟩,⟨(R u28 Z1397 28),Z2615,Z3984,(R u28 Z1397 28)⟩⟩,⟨⟨(R u7 Z341 7),Z1751,(R u57 Z3013 57),(R Z4096 u120 120)⟩,⟨Z675,(R u57 Z2070 57),Z3715,Z675⟩,⟨Z1095,(R u126 Z2369 126),Z3927,Z1095⟩,⟨(R u28 Z1413 28),Z2658,Z4001,(R u28 Z1413 28)⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z1536 126),Z2766,Z4029⟩,⟨Z458,(R Z1865 u116 116),Z3321,(R Z4131 u63 63)⟩,⟨Z797,(R Z2167 u122 122),Z3791,Z797⟩,⟨Z1213,(R Z2485 u128 128),Z3952,Z1213⟩⟩,⟨⟨Z178,Z1586,Z2862,Z4050⟩,⟨Z509,Z1905,Z3534,(R Z4154 u120 120)⟩,⟨Z930,Z2226,Z3861,Z930⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),Z2541,Z3969,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z286,(R u37 (R u1 Z1666 1) 37),(R u57 Z2929 57),Z4074⟩,⟨Z577,(R u101 (R u71 Z1997 71) 101),Z3656,Z577⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),Z2299,Z3906,(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨(R u28 Z1401 28),Z2633,Z3988,(R u28 Z1401 28)⟩⟩,⟨⟨(R u71 Z366 71),Z1755,(R u57 Z3123 57),(R Z4102 u63 63)⟩,⟨(R u7 Z723 7),(R u121 Z2096 121),Z3721,(R u7 Z723 7)⟩,⟨(R Z1125 u82 82),(R (R Z2406 u48 48) u63 63),(R Z3933 u124 124),(R Z1125 u82 82)⟩,⟨Z1475,Z2662,Z4008,Z1475⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u126 Z1544 126),(R u126 Z2788 126),Z4034⟩,⟨Z469,(R Z1869 u116 116),Z3337,Z4135⟩,⟨Z803,Z2191,Z3826,Z803⟩,⟨Z1225,(R u57 Z2490 57),(R Z3956 u120 120),Z1225⟩⟩,⟨⟨Z182,Z1594,Z2884,Z4057⟩,⟨Z525,(R u101 Z1933 101),Z3569,(R Z4161 u63 63)⟩,⟨Z947,Z2237,Z3868,Z947⟩,⟨Z1384,Z2565,Z3974,Z1384⟩⟩,⟨⟨(R u7 Z315 7),(R u101 (R u65 Z1698 65) 101),(R u57 Z2949 57),Z4080⟩,⟨(R Z597 u92 92),Z2023,Z3665,(R Z597 u92 92)⟩,⟨Z1023,Z2336,Z3914,Z1023⟩,⟨(R u28 Z1405 28),(R Z2646 u123 123),(R Z3992 u48 48),(R u28 Z1405 28)⟩⟩,⟨⟨(R u71 Z370 71),Z1763,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R Z4110 u120 120)⟩,⟨(R u71 Z748 71),(R u121 Z2109 121),Z3756,(R u71 Z748 71)⟩,⟨(R u71 Z1163 71),Z2415,Z3939,(R u71 Z1163 71)⟩,⟨Z1501,Z2700,Z4017,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1508,(R u101 Z2732 101),Z4022⟩,⟨(R u65 Z428 65),Z1813,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4116⟩,⟨Z770,Z2140,Z3778,Z770⟩,⟨(R u71 Z1174 71),Z2465,Z3944,(R u71 Z1174 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1554,Z2806,Z4042⟩,⟨Z480,(R u37 (R Z1888 u5 5) 37),Z3385,Z4142⟩,⟨(R (R Z859 u82 82) u89 89),Z2211,Z3833,(R (R Z859 u82 82) u89 89)⟩,⟨(R u57 Z1242 57),(R u121 Z2516 121),Z3962,(R u57 Z1242 57)⟩⟩,⟨⟨Z187,Z1606,(R u57 Z2919 57),Z4067⟩,⟨Z541,(R u101 Z1939 101),Z3613,Z541⟩,⟨Z958,Z2256,Z3897,Z958⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z2592 u82 82) u122 122),Z3981,(R (R Z1392 u92 92) u123 123)⟩⟩,⟨⟨(R u71 Z330 71),Z1729,(R u57 Z3001 57),Z4091⟩,⟨(R Z649 u69 69),(R Z2060 u120 120),Z3710,(R Z649 u69 69)⟩,⟨(R Z1070 u69 69),Z2366,Z3923,(R Z1070 u69 69)⟩,⟨(R u28 Z1410 28),Z2653,(R Z3998 u63 63),(R u28 Z1410 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1517,Z2753,Z4026⟩,⟨Z450,Z1839,Z3282,(R Z4126 u124 124)⟩,⟨Z791,Z2161,Z3784,Z791⟩,⟨Z1197,Z2476,Z3948,Z1197⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1583,Z2843,(R Z4046 u120 120)⟩,⟨Z488,(R u101 Z1898 101),Z3410,(R Z4148 u48 48)⟩,⟨Z882,(R Z2222 u123 123),Z3858,Z882⟩,⟨Z1313,(R u121 Z2529 121),Z3966,Z1313⟩⟩,⟨⟨Z267,(R (R Z1655 u92 92) u128 128),(R u57 Z2923 57),Z4071⟩,⟨(R u28 Z554 28),(R u37 (R u7 Z1973 7) 37),Z3651,(R u28 Z554 28)⟩,⟨Z970,Z2264,Z3902,Z970⟩,⟨(R u28 Z1398 28),Z2616,Z3985,(R u28 Z1398 28)⟩⟩,⟨⟨(R u71 Z362 71),Z1752,(R u57 Z3014 57),(R Z4097 u124 124)⟩,⟨Z677,(R u57 Z2074 57),Z3716,Z677⟩,⟨Z1098,(R u126 Z2371 126),Z3928,Z1098⟩,⟨(R u28 Z1414 28),Z2659,Z4002,(R u28 Z1414 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u126 Z1539 126),Z2772,(R Z4030 u120 120)⟩,⟨Z459,Z1866,Z3322,Z4132⟩,⟨Z798,(R Z2168 u122 122),Z3805,Z798⟩,⟨Z1219,(R Z2486 u128 128),(R Z3953 u48 48),Z1219⟩⟩,⟨⟨Z179,Z1588,Z2867,Z4053⟩,⟨Z520,(R u37 Z1906 37),Z3540,(R Z4155 u124 124)⟩,⟨Z935,Z2227,Z3862,Z935⟩,⟨Z1341,Z2562,Z3970,Z1341⟩⟩,⟨⟨(R Z297 u69 69),(R u37 (R u1 Z1672 1) 37),(R u121 Z2942 121),(R Z4075 u120 120)⟩,⟨(R Z593 u92 92),(R u101 (R u71 Z1999 71) 101),Z3658,(R Z593 u92 92)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R u101 Z2304 101),Z3908,(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R u28 Z1402 28),Z2636,Z3989,(R u28 Z1402 28)⟩⟩,⟨⟨(R u71 Z367 71),Z1758,(R u57 Z3124 57),Z4103⟩,⟨(R u71 Z733 71),(R u121 Z2100 121),Z3722,(R u71 Z733 71)⟩,⟨(R u7 Z1148 7),Z2409,(R Z3934 u124 124),(R u7 Z1148 7)⟩,⟨(R (R Z1495 u89 89) u125 125),Z2664,Z4012,(R (R Z1495 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u126 Z1545 126),(R u126 Z2796 126),Z4035⟩,⟨Z470,(R Z1870 u116 116),Z3339,(R Z4136 u120 120)⟩,⟨Z804,Z2193,Z3827,Z804⟩,⟨(R Z1230 u120 120),(R u57 Z2493 57),(R Z3957 u124 124),(R Z1230 u120 120)⟩⟩,⟨⟨Z183,Z1595,Z2885,(R Z4058 u48 48)⟩,⟨Z526,(R u101 Z1934 101),Z3570,(R (R Z4162 u120 120) u124 124)⟩,⟨Z948,Z2238,Z3875,Z948⟩,⟨(R (R Z1388 u89 89) u92 92),Z2567,(R Z3976 u120 120),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 (R u65 Z1703 65) 101),(R u57 Z2950 57),Z4083⟩,⟨(R Z598 u92 92),(R Z2033 u48 48),Z3670,(R Z598 u92 92)⟩,⟨Z1025,Z2347,Z3916,Z1025⟩,⟨(R u28 Z1406 28),Z2648,Z3993,(R u28 Z1406 28)⟩⟩,⟨⟨Z386,Z1765,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),(R Z4111 u124 124)⟩,⟨(R u71 Z749 71),Z2112,Z3757,(R u71 Z749 71)⟩,⟨(R u71 Z1165 71),Z2418,Z3940,(R u71 Z1165 71)⟩,⟨Z1502,(R u37 Z2703 37),Z4018,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1511,(R u101 Z2738 101),Z4023⟩,⟨(R Z436 u89 89),Z1814,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4120⟩,⟨(R Z783 u48 48),Z2141,Z3780,(R Z783 u48 48)⟩,⟨(R u71 Z1175 71),Z2466,Z3945,(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1580,Z2807,(R Z4043 u48 48)⟩,⟨Z481,(R u101 Z1890 101),Z3386,(R Z4143 u120 120)⟩,⟨Z871,(R Z2219 u123 123),Z3835,Z871⟩,⟨(R u57 Z1244 57),(R u121 Z2519 121),Z3963,(R u57 Z1244 57)⟩⟩,⟨⟨Z189,Z1630,(R u57 Z2920 57),Z4068⟩,⟨Z545,(R u101 Z1940 101),Z3619,Z545⟩,⟨Z961,Z2258,Z3898,Z961⟩,⟨(R u28 Z1395 28),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3982,(R u28 Z1395 28)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1732,(R u57 Z3002 57),Z4092⟩,⟨Z652,Z2064,Z3712,Z652⟩,⟨(R Z1073 u69 69),(R u126 Z2367 126),Z3924,(R Z1073 u69 69)⟩,⟨(R u28 Z1411 28),Z2654,Z3999,(R u28 Z1411 28)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z1530 126),Z2757,(R Z4027 u48 48)⟩,⟨Z452,Z1842,Z3318,(R Z4127 u124 124)⟩,⟨Z794,(R Z2164 u122 122),Z3786,Z794⟩,⟨Z1209,(R Z2482 u128 128),Z3949,Z1209⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1584,Z2850,(R Z4047 u124 124)⟩,⟨Z491,(R u101 Z1901 101),Z3458,(R (R Z4150 u48 48) u124 124)⟩,⟨Z883,Z2223,Z3859,Z883⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R u121 Z2532 121),Z3967,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1657 u92 92) u128 128),(R u57 Z2926 57),(R Z4072 u48 48)⟩,⟨Z574,(R u37 (R u7 Z1974 7) 37),Z3652,Z574⟩,⟨Z1002,Z2267,Z3903,Z1002⟩,⟨(R u28 Z1399 28),Z2618,Z3986,(R u28 Z1399 28)⟩⟩,⟨⟨(R u71 Z364 71),Z1753,(R u57 Z3015 57),(R Z4098 u124 124)⟩,⟨Z678,(R u57 Z2080 57),Z3718,Z678⟩,⟨Z1101,(R u126 Z2372 126),Z3930,Z1101⟩,⟨Z1469,Z2660,Z4004,Z1469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u126 Z1541 126),(R u126 Z2784 126),(R Z4031 u124 124)⟩,⟨Z460,(R Z1867 u116 116),Z3327,(R Z4133 u48 48)⟩,⟨Z801,(R Z2169 u122 122),Z3823,Z801⟩,⟨Z1220,(R Z2487 u128 128),Z3954,Z1220⟩⟩,⟨⟨Z180,Z1589,Z2881,Z4055⟩,⟨Z522,(R u37 Z1914 37),Z3563,(R Z4157 u63 63)⟩,⟨Z944,Z2231,Z3863,Z944⟩,⟨(R u28 Z1349 28),Z2563,Z3971,(R u28 Z1349 28)⟩⟩,⟨⟨(R Z298 u69 69),(R u37 (R u1 Z1678 1) 37),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R Z4076 u124 124)⟩,⟨(R Z595 u92 92),(R u101 (R u71 Z2000 71) 101),Z3661,(R Z595 u92 92)⟩,⟨(R (R Z1021 u92 92) u116 116),(R u101 Z2313 101),Z3909,(R (R Z1021 u92 92) u116 116)⟩,⟨(R u28 Z1403 28),(R (R Z2642 u116 116) u123 123),Z3990,(R u28 Z1403 28)⟩⟩,⟨⟨(R u71 Z368 71),Z1760,(R u126 Z3204 126),Z4105⟩,⟨(R u71 Z736 71),(R u121 Z2102 121),Z3724,(R u71 Z736 71)⟩,⟨Z1151,Z2411,(R Z3937 u63 63),Z1151⟩,⟨(R (R Z1496 u89 89) u125 125),Z2665,(R Z4014 u124 124),(R (R Z1496 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z1546 126),(R u126 Z2797 126),Z4038⟩,⟨Z476,(R u37 Z1873 37),Z3352,(R Z4137 u124 124)⟩,⟨Z811,Z2194,Z3828,Z811⟩,⟨(R Z1231 u120 120),(R u57 Z2497 57),(R Z3959 u63 63),(R Z1231 u120 120)⟩⟩,⟨⟨Z184,Z1597,(R u57 Z2914 57),(R Z4062 u124 124)⟩,⟨Z529,(R u101 Z1936 101),Z3577,(R (R Z4164 u63 63) u120 120)⟩,⟨Z950,Z2239,Z3881,Z950⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2588 u116 116) u122 122),(R Z3977 u124 124),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1704 65) 101),(R u57 Z2954 57),Z4086⟩,⟨Z602,Z2048,Z3691,Z602⟩,⟨Z1028,(R u126 Z2358 126),Z3919,Z1028⟩,⟨(R u28 Z1407 28),Z2649,Z3994,(R u28 Z1407 28)⟩⟩,⟨⟨Z410,Z1773,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z4113 u63 63)⟩,⟨(R u71 Z751 71),Z2117,Z3763,(R u71 Z751 71)⟩,⟨(R u71 Z1169 71),Z2424,Z3941,(R u71 Z1169 71)⟩,⟨Z1503,(R u37 Z2712 37),Z4019,Z1503⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
