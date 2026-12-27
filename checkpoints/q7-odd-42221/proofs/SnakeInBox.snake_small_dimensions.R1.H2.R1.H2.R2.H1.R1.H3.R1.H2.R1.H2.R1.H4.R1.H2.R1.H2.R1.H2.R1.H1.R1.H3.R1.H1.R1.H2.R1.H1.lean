import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2481618 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106115557073053) (lf 66528037642313) (lf 94568469331996)) (node (lf 29139004465157) (lf 12175328519692063703106) (lf 8389566565) (lf 12885606464)) (node (lf 88521223381137) (lf 66526426882121) (lf 3416479) (lf 138553901154406)) (node (lf 1450033) (lf 9298154428528259072156) (lf 3490135) (lf 1450033))) (node (node (lf 1122313) (lf 12953551008) (lf 1941613) (lf 11543085096)) (node (lf 954862087519248516) (lf 15906611405) (lf 2040024) (lf 123158724870216)) (node (lf 55528088969251) (lf 136903762026697) (lf 3490073) (lf 55528088969251)) (node (lf 93091568025198314593337364) (lf 123709890961569) (lf 3506535) (lf 93091568025198314593337364))) (node (node (lf 112710479126669) (lf 117111747322053) (lf 139104127393965) (lf 105564659515436)) (node (lf 14698127515) (lf 123709085556881) (lf 17114710238) (lf 16912449615)) (node (lf 1892527) (lf 14967070875) (lf 3473717) (lf 1892527)) (node (lf 66524816023593) (lf 107598678076771388835266596) (lf 3391869) (lf 66524816023593))) (node (node (lf 11879456905) (lf 1646665) (lf 62129722499121) (lf 12080242740)) (node (lf 4228128799) (lf 121510599237829) (lf 8389599297) (lf 16643981398)) (node (lf 90673421238059478307602444) (lf 139103053766869) (lf 3424585) (lf 90673421238059478307602444)) (node (lf 68723570810909) (lf 62129454243941) (lf 10200875032) (lf 68723570810909)))) (node (node (node (lf 1409392645) (lf 139100905971885) (lf 136904835916005) (lf 109961632350236)) (node (lf 117108525703317) (lf 1794255) (lf 7852564533) (lf 12885819456)) (node (lf 123705863938193) (lf 66526963769429) (lf 3547567) (lf 17046683760)) (node (lf 62126769446957) (lf 69825498701911) (lf 3440993) (lf 62126769446957))) (node (node (lf 40134926016521) (lf 581699) (lf 68727060930661) (lf 647208)) (node (lf 10330573015638421438472) (lf 647239) (lf 2072701) (lf 136352864600136)) (node (lf 55528894308389) (lf 123709622395033) (lf 3408169) (lf 55528894308389)) (node (lf 103366241058964) (lf 1013431976446263456) (lf 3441009) (lf 103366241058964))) (node (node (lf 647185) (lf 117111478853765) (lf 1135037413527748780) (lf 116559775957036)) (node (lf 51129237020685) (lf 1786068) (lf 8523849849) (lf 14227783764)) (node (lf 10920940896786378424328) (lf 68725718605909) (lf 3277119) (lf 10920940896786378424328)) (node (lf 1540266) (lf 129757943210148) (lf 3383707) (lf 1540266))) (node (node (lf 7674638256168252833928) (lf 99135754527523827993837576) (lf 958563) (lf 123157382692916)) (node (lf 14966579355) (lf 1540295950055702615) (lf 8121098337) (lf 126458870415456)) (node (lf 103915460059301) (lf 139103322218709) (lf 3244363) (lf 103915460059301)) (node (lf 12953559213) (lf 66528037642343) (lf 109961363914776) (lf 12953559213)))) (node (node (node (lf 10000343173) (lf 69823350956063) (lf 136355080093924) (lf 10469687324)) (node (lf 99516339626117) (lf 6241755205) (lf 8121147479) (lf 704579)) (node (lf 123708011454617) (lf 66526426865689) (lf 3244301) (lf 123708011454617)) (node (lf 97318457409680) (lf 1008928926708908190) (lf 3391845) (lf 97318457409680))) (node (node (lf 110511187370117) (lf 55530505183301) (lf 62129722466349) (lf 15033172008)) (node (lf 84628054252200188107194376) (lf 1695943) (lf 16980476124) (lf 14228774996)) (node (lf 125905692565667) (lf 1008925627771322520) (lf 3309867) (lf 125905692565667)) (node (lf 103366241058964) (lf 6778806307) (lf 3252619) (lf 103366241058964))) (node (node (lf 1302673) (lf 954875284611965060) (lf 62129856897071) (lf 126455380754476)) (node (lf 121506840682651) (lf 12544308438262711230484) (lf 8523817073) (lf 14227996756)) (node (lf 1342130966160039970) (lf 53332555767837) (lf 3547567) (lf 1342130966160039970)) (node (lf 1392794) (lf 108203214782563847118798918) (lf 12885426183) (lf 1392794))) (node (node (lf 46730922074131) (lf 7969930299079227113608) (lf 974899) (lf 136351522422836)) (node (lf 53328528777241) (lf 1777753) (lf 3162371) (lf 139653010145376)) (node (lf 8707709976289488437388) (lf 139103322218653) (lf 3391829) (lf 8707709976289488437388)) (node (lf 12685058205) (lf 66527500754985) (lf 123155503644696) (lf 12685058205)))) (node (node (node (lf 13221798021) (lf 4362592289) (lf 16040960235) (lf 10469900316)) (node (lf 810733705035423876) (lf 14832771277) (lf 2039929) (lf 17046683715)) (node (lf 11476967587) (lf 66526426767385) (lf 3375385) (lf 11476967587)) (node (lf 33538930286613) (lf 106389051217826615441096736) (lf 3539301) (lf 33538930286613))) (node (node (lf 42334217805837) (lf 55531042086981) (lf 139104127639725) (lf 16643981352)) (node (lf 88520954912905) (lf 62128917192777) (lf 139104060407996) (lf 917583)) (node (lf 125906229436549) (lf 14967087323) (lf 3522861) (lf 125906229436549)) (node (lf 31339638497305) (lf 107598678076773038304280644) (lf 3473785) (lf 31339638497305))) (node (node (lf 1187857) (lf 98530627489893313900199942) (lf 140203773452463) (lf 139649520484396)) (node (lf 8117288054694580748428) (lf 14564368581) (lf 8523751489) (lf 15033172054)) (node (lf 11745452195) (lf 68725718491165) (lf 3211591) (lf 11745452195)) (node (lf 68723839311925) (lf 131407277777095) (lf 917511) (lf 68723839311925))) (node (node (lf 29139004497941) (lf 8560262142083443753096) (lf 8389599349) (lf 109964048269376)) (node (lf 123705863954589) (lf 48934106603545) (lf 3252619) (lf 138553766936676)) (node (lf 16040468655) (lf 139103053652125) (lf 3539285) (lf 16040468655)) (node (lf 16980091037) (lf 62129454227497) (lf 136349643374616) (lf 16980091037))))) (node (node (node (node (lf 1335429) (lf 139101174472877) (lf 66528037642281) (lf 98966515908636)) (node (lf 46732801187861) (lf 1695949) (lf 8389566549) (lf 123158187999296)) (node (lf 106113677893785) (lf 48934106505241) (lf 3449251) (lf 139653412798566)) (node (lf 35737416605737) (lf 9298167940976408625308) (lf 3277149) (lf 35737416605737))) (node (node (lf 22541666164741) (lf 106115489988768) (lf 62129722712165) (lf 12080021544)) (node (lf 1302681) (lf 14832738445) (lf 16712007896) (lf 125357748158536)) (node (lf 29140078370853) (lf 119311307448473) (lf 3522841) (lf 29140078370853)) (node (lf 93091568007182266614972436) (lf 1013431976714764496) (lf 3211631) (lf 93091568007182266614972436))) (node (node (lf 95118293049477) (lf 125907840344261) (lf 1135037413930598572) (lf 11543273516)) (node (lf 119857371906203) (lf 123709085524113) (lf 2089198) (lf 16913129596)) (node (lf 15436464290) (lf 1794203) (lf 3506485) (lf 15436464290)) (node (lf 66524816023577) (lf 107598678076773038304034852) (lf 3416479) (lf 66524816023577))) (node (node (lf 11879587985) (lf 40136939708425) (lf 111225344864161882050265136) (lf 13893009460)) (node (lf 1319071) (lf 121510599237781) (lf 8389533793) (lf 16912449622)) (node (lf 97318390292645) (lf 121510733455517) (lf 3457353) (lf 97318390292645)) (node (lf 68723570745373) (lf 66527500755045) (lf 94568200896536) (lf 68723570745373)))) (node (node (node (lf 4630618117) (lf 139100905971869) (lf 128108608659657) (lf 10469629980)) (node (lf 99516071190661) (lf 1925339) (lf 7852433461) (lf 136352327729216)) (node (lf 123708011454621) (lf 53332287332377) (lf 3383707) (lf 138555109113976)) (node (lf 62126769446953) (lf 53332690001951) (lf 3514795) (lf 62126769446953))) (node (node (lf 40134926082057) (lf 811075) (lf 62129722662989) (lf 1695784)) (node (lf 10330573028833030774804) (lf 778319) (lf 8389369917) (lf 138551887888456)) (node (lf 55528088969221) (lf 136904298930329) (lf 3457321) (lf 55528088969221)) (node (lf 12617949348) (lf 1013430876934635680) (lf 3457393) (lf 12617949348))) (node (node (lf 647199) (lf 125907571875973) (lf 1957999) (lf 11543429164)) (node (lf 85837127663781805736280084) (lf 1744981) (lf 8523849841) (lf 123159530176596)) (node (lf 10920940896786848227336) (lf 51133398294557) (lf 3350935) (lf 10920940896786848227336)) (node (lf 1540250) (lf 127558718357668) (lf 10469212167) (lf 1540250))) (node (node (lf 1220629) (lf 99135754527527676485877768) (lf 958515) (lf 125356405981236)) (node (lf 1826975) (lf 1540295949653041222) (lf 8121098305) (lf 15033303136)) (node (lf 130303739125925) (lf 123709890928797) (lf 3260747) (lf 130303739125925)) (node (lf 12953559197) (lf 62129454243913) (lf 10201194520) (lf 12953559197)))) (node (node (node (lf 11074084997) (lf 1432213954964602910) (lf 128108541542600) (lf 123155772080156)) (node (lf 117108525670533) (lf 7315497029) (lf 8523800679) (lf 15301640259)) (node (lf 123708011454609) (lf 66526963769417) (lf 3211535) (lf 123708011454609)) (node (lf 3557187619) (lf 1144036915530023070) (lf 3424613) (lf 3557187619))) (node (node (lf 110511187435657) (lf 55531042054213) (lf 68726792429613) (lf 15301640232)) (node (lf 10805780629) (lf 1827023) (lf 16980476092) (lf 704591)) (node (lf 125906229436579) (lf 1117012018828214424) (lf 3391789) (lf 125906229436579)) (node (lf 35737953542185) (lf 7181492323) (lf 3375481) (lf 35737953542185))) (node (node (lf 1433745) (lf 1026937276964839556) (lf 110621361574202983892762670) (lf 11543642156)) (node (lf 121506572230805) (lf 12544308436063486509076) (lf 8523817057) (lf 136353669906516)) (node (lf 11745468587) (lf 68725987057693) (lf 3178821) (lf 11745468587)) (node (lf 1548349) (lf 13208400242012188368994) (lf 14227767303) (lf 1548349))) (node (node (lf 29139004465171) (lf 8560226109437932765320) (lf 1007715) (lf 138550545711156)) (node (lf 53330676293657) (lf 53332287348821) (lf 3187075) (lf 126459138850916)) (node (lf 1433647) (lf 139103053717709) (lf 3424597) (lf 1433647)) (node (lf 16980091061) (lf 57731273269289) (lf 125354526933016) (lf 16980091061)))) (node (node (node (lf 7231862348606289805445) (lf 96716463925156082222497824) (lf 15906726059) (lf 136349911810076)) (node (lf 954848893111279748) (lf 15906513101) (lf 113643491687329514818043960) (lf 13422420040)) (node (lf 1400995) (lf 123709622493385) (lf 3408153) (lf 1400995)) (node (lf 33538661720085) (lf 123710025212121) (lf 3359079) (lf 33538661720085))) (node (node (lf 9887797112474236461060) (lf 55531042021381) (lf 139104127590605) (lf 16912449576)) (node (lf 972865490711117960) (lf 53331750363153) (lf 2089087) (lf 1695856)) (node (lf 1026915284114751620) (lf 1810651) (lf 3375413) (lf 1026915284114751620)) (node (lf 66524279119913) (lf 107598678076773038304280612) (lf 3539321) (lf 66524279119913))) (node (node (lf 5435957257) (lf 98531217785703672605851654) (lf 1076488969238724782) (lf 105565196386356)) (node (lf 8117414157133615939732) (lf 14564368533) (lf 8523620417) (lf 15301640278)) (node (lf 1053937981860438178) (lf 105181121531399715726917660) (lf 3227975) (lf 1053937981860438178)) (node (lf 35738221912093) (lf 16040927463) (lf 16912449543) (lf 35738221912093))) (node (node (lf 46731190542357) (lf 647245) (lf 8121131109) (lf 12885549120)) (node (lf 106113677910169) (lf 53332287348809) (lf 3285391) (lf 139653278580836)) (node (lf 1433771) (lf 9298167940976811344076) (lf 3359063) (lf 1433771)) (node (lf 106115557138605) (lf 66527500738633) (lf 138548666662936) (lf 106115557138605))))) (node (node (node (node (lf 1327236) (lf 139101174472861) (lf 62129453998121) (lf 105563585773596)) (node (lf 86321931657349) (lf 1794253) (lf 8389566517) (lf 125357211287616)) (node (lf 123705863938201) (lf 66526426882073) (lf 3482023) (lf 16643981424)) (node (lf 26941055115281) (lf 1826911) (lf 3318163) (lf 26941055115281))) (node (node (lf 40134925950981) (lf 12953452704) (lf 62129722712109) (lf 12885426216)) (node (lf 1294488) (lf 8707854109071898083468) (lf 16712007896) (lf 126457259802696)) (node (lf 55528357437477) (lf 136903762026649) (lf 3490077) (lf 55528357437477)) (node (lf 93091568025196665124454420) (lf 1013431976714764448) (lf 3285391) (lf 93091568025196665124454420))) (node (node (lf 112711552966797) (lf 112713432342661) (lf 1067481769849749676) (lf 109962706092076)) (node (lf 1286173) (lf 941365585509941392) (lf 2089182) (lf 17046683727)) (node (lf 10920940896786848227364) (lf 1810525) (lf 3522869) (lf 10920940896786848227364)) (node (lf 66524279021593) (lf 130307766132901) (lf 3441021) (lf 66524279021593))) (node (node (lf 14027071633) (lf 57729259986953) (lf 974965) (lf 116560312827956)) (node (lf 14966595743) (lf 990910679573102740) (lf 8389533761) (lf 17046683734)) (node (lf 97318390292621) (lf 139103053766813) (lf 3162443) (lf 97318390292621)) (node (lf 11658900736126696652828) (lf 57731273498697) (lf 98966247473176) (lf 11658900736126696652828)))) (node (node (node (lf 4630683653) (lf 139100905906333) (lf 136904835915977) (lf 13892812828)) (node (lf 117108257235077) (lf 128657491869900) (lf 8523817079) (lf 138551351017536)) (node (lf 106113677861009) (lf 66526426865737) (lf 3211529) (lf 139654620758136)) (node (lf 106114751783085) (lf 140202833862875) (lf 3539297) (lf 106114751783085))) (node (node (lf 79791760533807327459983364) (lf 1613893) (lf 62129722662957) (lf 14227767336)) (node (lf 10330573028832560971784) (lf 909391) (lf 114852565098911132447113276) (lf 139651399532616)) (node (lf 55528894341157) (lf 136903761928345) (lf 3506473) (lf 55528894341157)) (node (lf 12617949332) (lf 6913040483) (lf 3482023) (lf 12617949332))) (node (node (lf 647215) (lf 125908377247941) (lf 62129856929895) (lf 123156845821996)) (node (lf 88521223397525) (lf 12544308438262711230532) (lf 8523849825) (lf 125358553464916)) (node (lf 89464347826477860678565896) (lf 68725718605853) (lf 3408193) (lf 89464347826477860678565896)) (node (lf 12617859226) (lf 129757741613220) (lf 11543085063) (lf 12617859226))) (node (node (lf 15944596496403) (lf 99135754527527676485861384) (lf 1007735) (lf 126455917625396)) (node (lf 1318945) (lf 12618104422856315822150) (lf 8120967233) (lf 136354475212896)) (node (lf 6936768500368374268044) (lf 139103322218701) (lf 3244369) (lf 6936768500368374268044)) (node (lf 16980123837) (lf 62129454243881) (lf 116558433779736) (lf 16980123837)))) (node (node (node (lf 13221568645) (lf 1581121) (lf 136355080093896) (lf 125354795368476)) (node (lf 117110136348821) (lf 7315628109) (lf 8523800663) (lf 917571)) (node (lf 1335331) (lf 53332287234073) (lf 3244303) (lf 1335331)) (node (lf 3557187603) (lf 1843297) (lf 3457381) (lf 3557187603))) (node (node (lf 24740957921293) (lf 46734143692805) (lf 139104127639781) (lf 15435874344)) (node (lf 14563877013) (lf 1958095) (lf 16980345020) (lf 15034081376)) (node (lf 99517413499013) (lf 1794139) (lf 3440941) (lf 99517413499013)) (node (lf 35737953542169) (lf 6913024035) (lf 3408249) (lf 35737953542169))) (node (node (lf 1433759) (lf 1630279) (lf 140203773485287) (lf 136350985551916)) (node (lf 121506572230797) (lf 12544308438262509764628) (lf 8523817025) (lf 138552693194836)) (node (lf 11611234467) (lf 68725718556749) (lf 3227973) (lf 11611234467)) (node (lf 35738221977645) (lf 13208400238713586335814) (lf 704519) (lf 35738221977645))) (node (node (lf 46731190509587) (lf 8560262138234951729288) (lf 1007667) (lf 139650057355316)) (node (lf 88521357631641) (lf 48934106603593) (lf 3195139) (lf 15301738596)) (node (lf 4228243499) (lf 121510330736797) (lf 3473749) (lf 4228243499)) (node (lf 12684992669) (lf 66528037642341) (lf 126454038577176) (lf 12684992669)))) (node (node (node (lf 73735) (lf 106115489988768) (lf 16040943787) (lf 138548935098396)) (node (lf 954862087519273109) (lf 14832738501) (lf 16712007896) (lf 116561655005256)) (node (lf 1351717) (lf 136904298930389) (lf 3424537) (lf 1351717)) (node (lf 93089501971846011145191444) (lf 123710025212113) (lf 3408231) (lf 93089501971846011145191444))) (node (node (lf 95117487743109) (lf 97926090784102505085681668) (lf 139104127590573) (lf 17046683688)) (node (lf 1269787) (lf 101553310987325458780586000) (lf 8523800639) (lf 16643981391)) (node (lf 1433763) (lf 14832853147) (lf 3391797) (lf 1433763)) (node (lf 66524279119897) (lf 107598382910851810972958756) (lf 3187075) (lf 66524279119897))) (node (node (lf 9731940489) (lf 13826064583) (lf 1144045712696787118) (lf 12080144436)) (node (lf 8117414157133615939724) (lf 14832804037) (lf 8389599345) (lf 15435874390)) (node (lf 1417261) (lf 139103322218715) (lf 3375433) (lf 1417261)) (node (lf 33538661785629) (lf 130857454854342) (lf 17046683655) (lf 33538661785629))) (node (node (lf 46730922074117) (lf 745551) (lf 8121131093) (lf 13893107776)) (node (lf 123705863954585) (lf 66526963769431) (lf 3293443) (lf 15435956326)) (node (lf 16040452267) (lf 8265136760400524181660) (lf 3408215) (lf 16040452267)) (node (lf 106115557138589) (lf 66527500738601) (lf 139648178307096) (lf 106115557138589))))) (node (node (node (node (lf 4630585349) (lf 103915996946589) (lf 66527500509225) (lf 10469531676)) (node (lf 99516339658901) (lf 1925325) (lf 7852564565) (lf 126456722931776)) (node (lf 106113677893777) (lf 53332287332425) (lf 3514795) (lf 16912449648)) (node (lf 62125695672361) (lf 53332690034775) (lf 3408225) (lf 62125695672361))) (node (node (lf 22541666230281) (lf 565315) (lf 59930565189677) (lf 13422362664)) (node (lf 1253401) (lf 663631) (lf 16712007896) (lf 13422690376)) (node (lf 29139809902597) (lf 136904298930377) (lf 3522845) (lf 29139809902597)) (node (lf 93091568025198314593222676) (lf 1013431976714698912) (lf 3375473) (lf 93091568025198314593222676))) (node (node (lf 385041) (lf 125908377215173) (lf 1135037413930401964) (lf 11543371820)) (node (lf 51131384602653) (lf 1794261) (lf 17114710238) (lf 17047347326)) (node (lf 10920940892388331913224) (lf 53332555817045) (lf 3244349) (lf 10920940892388331913224)) (node (lf 12684976283) (lf 129757943210180) (lf 3473789) (lf 12684976283))) (node (node (lf 14027202705) (lf 99135754527527676485877828) (lf 1007733) (lf 12080300084)) (node (lf 1302683) (lf 12618104422856315822150) (lf 8389402689) (lf 125359358771296)) (node (lf 130304007577771) (lf 123709890928845) (lf 3195211) (lf 130304007577771)) (node (lf 12953559221) (lf 57731273498665) (lf 105563317338136) (lf 12953559221)))) (node (node (node (lf 4630814725) (lf 69823350956079) (lf 136904835899593) (lf 116558702215196)) (node (lf 117110136316053) (lf 1679437) (lf 8121147495) (lf 139650862661696)) (node (lf 123705863905425) (lf 48933972287513) (lf 3178765) (lf 139654889193596)) (node (lf 106114751766673) (lf 140202833862815) (lf 3375461) (lf 106114751766673))) (node (node (lf 84122371432581) (lf 46734412161093) (lf 68727060930605) (lf 704552)) (node (lf 10330573028833030774792) (lf 1712335) (lf 139104127525053) (lf 14227767375)) (node (lf 99517413499043) (lf 1117015867454554312) (lf 3522857) (lf 99517413499043)) (node (lf 12148048020) (lf 7181475939) (lf 3539313) (lf 12148048020))) (node (node (lf 9961593105864873607174) (lf 125908377182341) (lf 69826572574823) (lf 125355869110316)) (node (lf 88521223397517) (lf 12544200349672429617172) (lf 8523849793) (lf 126458065109076)) (node (lf 1400875) (lf 68725987057749) (lf 3440961) (lf 1400875)) (node (lf 12617859226) (lf 1892455) (lf 12080021511) (lf 12617859226))) (node (node (lf 29138736029715) (lf 8560262142083443769540) (lf 974947) (lf 12080513076)) (node (lf 35736342732825) (lf 1540295950055694406) (lf 7584096321) (lf 138553498501216)) (node (lf 8707709976289488486540) (lf 123709890863261) (lf 3375445) (lf 8707709976289488486540)) (node (lf 12685058221) (lf 66527500755017) (lf 10201251864) (lf 12685058221)))) (node (node (node (lf 11074183301) (lf 4362592305) (lf 1925227) (lf 126454307012636)) (node (lf 117110136283269) (lf 14027432133) (lf 7986798679) (lf 16912449603)) (node (lf 1351843) (lf 66526963769369) (lf 3260687) (lf 1351843)) (node (lf 1482805) (lf 6510338141) (lf 3506533) (lf 1482805))) (node (node (lf 24740957888517) (lf 55530236715013) (lf 130307900350637) (lf 917544)) (node (lf 14563942553) (lf 1712209) (lf 139104060407996) (lf 15301640271)) (node (lf 125905692565637) (lf 6376104027) (lf 3457325) (lf 125905692565637)) (node (lf 66524816023605) (lf 1876069) (lf 3449251) (lf 66524816023605))) (node (node (lf 113261375897744) (lf 56630687899719) (lf 140203773485231) (lf 138550008840236)) (node (lf 121508719730837) (lf 14832836821) (lf 8523751521) (lf 139652204838996)) (node (lf 15772000427) (lf 68725718556701) (lf 3342661) (lf 15772000427)) (node (lf 35738221977629) (lf 13208400242012188368966) (lf 15301640199) (lf 35738221977629))) (node (node (lf 15944596496389) (lf 8560262142083443769480) (lf 811059) (lf 12885450816)) (node (lf 106113677910173) (lf 66526426882133) (lf 3227907) (lf 136354743648356)) (node (lf 1450159) (lf 139103053717661) (lf 3490133) (lf 1450159)) (node (lf 16980091053) (lf 62129454227529) (lf 10201464856) (lf 16980091053)))) (node (node (node (lf 581639) (lf 12953551024) (lf 130857723322538) (lf 139648446742556)) (node (lf 954862087250813060) (lf 15906480325) (lf 2040040) (lf 13422477384)) (node (lf 29139809902627) (lf 123709622493337) (lf 3473689) (lf 29139809902627)) (node (lf 93091568025198314593337380) (lf 123710025179297) (lf 3457383) (lf 93091568025198314593337380))) (node (node (lf 95118293082253) (lf 97926681079912863791333380) (lf 130307497500845) (lf 98967589650476)) (node (lf 10671595675) (lf 123709085556937) (lf 8523735103) (lf 16644694136)) (node (lf 1892515) (lf 1827035) (lf 3424565) (lf 1892515)) (node (lf 35737953443865) (lf 107598678058756990325784612) (lf 3219847) (lf 35737953443865))) (node (node (lf 14026940557) (lf 15436726471) (lf 62129856946257) (lf 109963242962996)) (node (lf 8117414157133615890572) (lf 14295802005) (lf 8389599329) (lf 917590)) (node (lf 90673421238059478307651620) (lf 123709890977949) (lf 3408201) (lf 90673421238059478307651620)) (node (lf 68723570810925) (lf 1908841) (lf 85772107743256) (lf 68723570810925))) (node (node (lf 46732801155093) (lf 876623) (lf 8121131061) (lf 116561118134336)) (node (lf 123708011454623) (lf 53332287348761) (lf 3326211) (lf 136354877866086)) (node (lf 1958063) (lf 9298167940976811344028) (lf 3473751) (lf 1958063)) (node (lf 139101174472885) (lf 57731139051561) (lf 10469310492) (lf 139101174472885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c461fa83e30df9 0x1c4437983e90de9 0xbf418b85ee8e23 0x1c562e1853c8e27) (w 0x170c2da47178b6a 0x1c6e281853e8e33 0x12ca38ec28b0701 0xda4258471f83fe)) (q (w 0x13dc2d885688e43 0x15c2391c0010502 0xfc431347258b86 0xdcc14647278d4a) (w 0x16b42ca472986c2 0xeec396c5410e57 0x427c84f68e5f 0x13e62db854e89ef))) (q (q (w 0x163c2a7c5c90b35 0x1cc619284a08b37 0x15da2e0c5c30b81 0x14242dd47338a0e) (w 0x15a39ac5450936 0x67a39bc0ff0226 0x1cee0ef8739825a 0x150a39ec123033d)) (q (w 0x170c28d473f8e66 0x14242a2453d8a7a 0x1a7a3a0c1a10a8b 0xd7c1464743860a) (w 0x10ec146474586de 0x4cc09c80048e8f 0x142c2bd82e88e93 0x1d2e2a785b28a17)))) (q (q (q (w 0x72a3a6c0170009 0x29c05281f301ce 0x1d460f981ac8e9f 0x1d240d74753811e) (w 0x6b23abc08f0eab 0x7cc0d5475983fe 0xb7e16f83cc8eb7 0x127a3aec3250945)) (q (w 0xddc25a475f8812 0x12d421c87288ec3 0x16fc2b347298966 0x144e02782810a26) (w 0x6b43b1c1170e99 0x3a406147658356 0x1da6204849c8ecf 0x1b823a3c4350e8d))) (q (q (w 0x16dc2c9476b865a 0x5841de85350b27 0x1db61d6842d07c2 0x15323b7c7250b69) (w 0x103c251454d8e2a 0x1dce21e84b28ee3 0x1dd629f85b70a69 0xb4a299c5c30a65)) (q (w 0xa5c129477785ee 0x6aa14bc27704ea 0x170c2c8477983fe 0x1df612383ca8ef7) (w 0x14da2c8c7190b21 0x142429345378b5a 0x1c6619684a68a4f 0x15d23bfc5050a81))))) (q (q (q (q (w 0xefa3c0c5950b5a 0x68a3c1c3ad07c6 0x16b42e347858a8a 0x1e1e28285b88b8f) (w 0x1e26244848b0d99 0x12c23c5c2090355 0x12c214fc29f053a 0x1e3e210878d868a)) (q (w 0x18ba3c8c12f0f15 0x4bc0d847938922 0x1994243866a8f2b 0x122c36947978f12) (w 0x1cfc0d247998ce2 0x7540ec86568f37 0x1e7e39f82d28f3b 0x13b43d0c4eb0dd5))) (q (q (w 0x187439486008f47 0x1e9610284b48e53 0xafc1d547a786ee 0x1eae0fc84b48f53) (w 0x14923d6c57105a5 0x159c14045258a0e 0x1ebe12383c68acf 0x72a3d8c1530391)) (q (w 0x1ece3d88057017e 0x141e283857705a9 0x17142bbc5b70ae5 0x19c409486f68f6b) (w 0xefc396819e8f6f 0x1eee1d683ba8f73 0x159414047bd88f6 0x5e402b44f389e6)))) (q (q (q (w 0x7b425a456580c6 0x1f0627586188f7f 0x1f0e30e84dd0c31 0x1df23e2c0a300ad) (w 0x7fc25a477d8816 0x145c2d285488f8f 0x6aa109c04f0426 0xcf4061451783ce)) (q (w 0xa8420d828c8a93 0x12140ef819e8b4b 0x15ee2e4857a8f93 0x1726245807f034d) (w 0x9aa3e5c717033d 0xeea3e6c4050572 0x16543e7c4ad08e6 0x150428185050b8a))) (q (q (w 0x13e428e45038a7e 0x147612583ca89f3 0x15aa290c58b0a41 0x1ea227dc28109f6) (w 0xfbc24d453f8652 0x1f4603f82d28ad7 0x12823e9c203096d 0xac05847d58656)) (q (w 0x1f5a3ecc30f0faf 0x8cc16747db81e2 0x1f7e11982d28fbb 0xeea3eec3070fb9) (w 0x1f723f0c3ad085a 0x5323f1c08306a2 0xfdc1e147e58042 0xeb41dc47e78466)))))) (q (q (q (q (q (w 0x14ac2d6851e8fd3 0x121c3d647eb8162 0x1fb627587088f5b 0xb4a140c5690501) (w 0x126c23783bf0f02 0x121c3d685010b6a 0x15a603582d08a03 0x126c3b7c76f05a1)) (q (w 0x14aa3f7c4910f5b 0xcb425045058a0a 0x1e1e3c3852a8fe3 0x6b23f9c40d0939) (w 0x1f2c24d47f5812a 0x6ec24d47cb88fe 0x1fe604781ac8fef 0x148a3fdc53d0161))) (q (q (w 0xc543ed45098a12 0x1f6e0fd81aa8a47 0x15a2cac5c70b29 0xb422e3c18f031a) (w 0x1ed624184ad0f6a 0x1724295c77f0a55 0x1ff62b882d08eff 0x69a3f4c2330fd1)) (q (w 0xd3c16847ff836a 0xed439148018906 0x1e041dc43b58766 0xbd411982d31007) (w 0x12b42ca83ba900b 0x1656240847508ee 0x1f4215dc2bb04d5 0x14f40d047d18916)))) (q (q (q (w 0xfe40a648078162 0x1e440348098252 0x203639f82d09017 0x15ec2ae480f8342) (w 0x204e133881185ce 0xb3240ac3eb04ae 0x16c42aa45718ae2 0x16f427880008aab)) (q (w 0xfc08080de89e3 0x205e20e815a8b7b 0x48c3da842f0c6d 0x12140d081a708ea) (w 0x121440681df068a 0x6f403f8311068a 0x2066238880e901b 0xdfa40dc1230c61))) (q (q (w 0x8821bfc383050a 0x2076081838383d6 0x17c425482cb06fe 0x1bd240fc80d0d06) (w 0x15c2410c433085e 0x7ac0e545718b86 0x16dc2b982cc9047 0x137c40f45738b8a)) (q (w 0x1c76143871c903f 0xea4159838f00ad 0x209e26e85f6904b 0xc0ad480d901a) (w 0x1c742a480a103a2 0x209403080bb01ae 0xe741cd838f02f2 0x88411284c50986))))) (q (q (q (q (w 0xb2c25481970222 0x137434440d782ba 0x207c40680d7073b 0x101c1f7863481af) (w 0x48c31945498e4e 0x140c0cf471d825a 0x100431347278b2a 0x207e17b86de901b)) (q (w 0x209626e84c90e11 0x6ec39e40d781ae 0x20ae24886e49053 0xbdc340482d891a) (w 0x20c62958144905f 0x1a4151803f0701 0xa0c144837a9067 0xcf619e81ca906b))) (q (q (w 0x17c241bc1290c9d 0x73241cc3090622 0xa241c0483b82a6 0xabc1d442838506) (w 0x115426142898566 0xea61fd849a8703 0x20ca41ec4190985 0x6ec31248338026)) (q (w 0x20ce4198170907f 0x20cc0b180610035 0xdec002829d0532 0x169406880d301aa) (w 0x72c3d9833d02aa 0xb2c0fa88350392 0x4a437a40618952 0x3562e187fc81a7)))) (q (q (q (w 0x7d41bdc1570391 0x18433e87450b4b 0x1d161bd87448b87 0x1d123fec4dd0d75) (w 0x1f9405d47458402 0x1d120cdc06b0336 0x6ec2f047458ffa 0x1d142e147e5837a)) (q (w 0x7a410f406180c2 0xa84151816e8b87 0x1d1619c84c48547 0x17ba06ac07f01a9) (w 0x8823fec2f70622 0x3fc02b483383d2 0x6340c782831066 0x170c25482cb06fe))) (q (q (w 0x194a030c061073a 0x35c030828389ba 0x10fc21b828c80c3 0x5560aa81c881af) (w 0x10c002437f800a 0x20ce203849a8b87 0x27a41ac38d0989 0x11dc1dd409f802e)) (q (w 0x210e2e284ac9083 0xf0a3d9c1f50f65 0xf4a422c5b90e56 0x100c37a48478896) (w 0x8cc134484987fa 0x13d627a800084d3 0x205a425c2c300ad 0xacc1c8481782fa))))))) (q (q (q (q (q (q (w 0xe4e15983928723 0x116a22ec2b508b9 0xabc162445b856a 0xb1615a8564855f) (w 0x96215ec2a70579 0x7c12d4259803e 0xb600e802c803f 0x114a11ec2270479)) (q (w 0x89c11f425b855a 0x114e23d8782847f 0x1ef22b2c47d0eed 0x120439d477787c6) (w 0x1e0e24387e68e77 0x1fba281c4810a05 0x121c40247bd85ee 0xed611583b48fcf))) (q (q (w 0x1dba3f7c4651031 0x121c169476f8916 0x205624b8814900b 0x20ccc1990335) (w 0x13f4000419b89fe 0x13e28a804e8003 0x167a27ec5ad0ac5 0x16b42d544ff8b5a)) (q (w 0x158e2c585808a2b 0x14e22b0c5b70ac1 0x154429745398aa2 0x13d62df84f48a5f) (w 0x156a2a8c5bf0acd 0x1614000455b8b62 0x66e2a5819a8003 0x7a12cc22904b1)))) (q (q (q (w 0xaa412c401f8452 0x7e154801e8453 0x97a12cc2b104b9 0x11f43de425d8562) (w 0xac6306872884bf 0x152e2ff81290c29 0x159e02b80bf0399 0x160631984290c6d)) (q (w 0x7a40c6818f0acd 0x64c0ca84f68acf 0x162e06088228b0b 0x167e18083190bdd) (w 0x167e2cf87430bd1 0x7a410e80a30b8d 0x16b6092814c8b57 0x1f822d8c0510321))) (q (q (w 0x13122dbc125090e 0xc543e645bf870a 0xffc13447298056 0x1d0e27e851e84d3) (w 0x1e0a3dec12f0355 0x1fc0d047cd885a 0x24400247e18916 0x208e10184b49033)) (q (w 0xd60c2803502c1 0x532426c0230291 0x2012427c02b080a 0x5fc22e48518466) (w 0x10241e4445d87ba 0x1ec1a882d090a7 0x15ec28c48558616 0x3cc077861290af))))) (q (q (q (q (w 0x216609283ba81e7 0x10d4331c6630519 0x1e041dd485b8876 0x217e3bd855e90bb) (w 0x21861d683e70775 0x1fae0dc87eb1011 0x13e1078211009d 0x68c1e884ff0a81)) (q (w 0x83e2ad85850452 0x2b2108c123109d 0x1ccc3e8401d803a 0x156e09188368453) (w 0x1442404c67d0519 0x165a288c23f0aaa 0x12d2114c3bf0452 0x112c26148378416))) (q (q (w 0x219624a86e090c7 0x219e121840b078d 0xeea1a3c34705a1 0x1dc2434c423075e) (w 0x7ec32b486b864e 0x21b608e81250356 0x882437c3270fe5 0x10ac14048718406)) (q (w 0x21d621084b090e7 0x1542315c62b0519 0x8e643483c30472 0xb4a43bc43d0971) (w 0x181243cc2d10522 0x52243dc1ff0416 0x4841dd487d8056 0x61c0c586408243)))) (q (q (q (w 0x220624882e890ff 0x10ec441c6bb0519 0x221e2208882910b 0xa320c2c1850299) (w 0x1b0c14646b18d62 0x8e421585509113 0x4ac0a6423990d2 0x15ec17545518046)) (q (w 0x1a4c2eb85129117 0x102c1e445d78d6e 0x4861d88120911b 0x1802447c1330009) (w 0x2012448c1fd03f6 0x144a402c7250476 0x13da2e5c5cb0c0e 0x8fa303c2810762))) (q (q (w 0xebc42c423f8aae 0x225618588009127 0x4be09a812f0009 0x225e32f840d0cd9) (w 0x15d244cc2f905a1 0xbe4169489b89fa 0x180c100863e913b 0x1ec07787d8913f)) (q (w 0x7f40d648a1837e 0x229621988589147 0x130a453c44b07a1 0x109c449445788ae) (w 0x1f160a087c49127 0x8e01180770161 0xe941d5838f1095 0x121c44c86e280ef)))))) (q (q (q (q (q (w 0x135c262870e9097 0x22a63838399070a 0x212c355840f0df1 0x161c28487250fb2) (w 0x142405545878b1a 0x103c37c884b0af2 0x1f6645482b90d56 0x22a42c685090151)) (q (w 0x1c1c185802b0572 0x22a422f83d28b1b 0x153c39585890776 0x125c2b785750aee) (w 0xeb4243884b10da 0x103c38086f90dc6 0x1a342c686ab081a 0xf7c0dc81bf0ce6))) (q (q (w 0xd44078830b00f6 0x161c3ec445f8e0e 0xc2c03d863b08be 0x1bbc383835101e2) (w 0x121c094822888bf 0x161e19384a08453 0xedc22f83cf0826 0x11dc3cf81a28b1b)) (q (w 0x121c0dc81290452 0x1ccc44e86e28453 0x1ec169479f80f6 0x1f66119830f090e) (w 0x212e015830f0159 0x21b43c18461028d 0x13f4450826d0d1a 0x1f642bc85750a12)))) (q (q (q (w 0x19cc3cf852d0b2e 0xc3c01582330452 0x1634380840d0d56 0x1c1c03d83df090e) (w 0x14b607580a488c3 0x29c44c8345074e 0xbac2be872500f6 0x11a41ea458d892e)) (q (w 0x13f413582b70b1a 0x2a417580ed0afe 0xc3c22f807b07be 0x1b8c12b84970056) (w 0x103c35584090e02 0x2a62d084610df2 0x2a422fc88b0a31 0x1c04371849704ae))) (q (q (w 0x103c355830f0812 0xbaa054c4610df2 0x158c371849704ae 0x1c04355830f0152) (w 0x118437c8409081e 0x46c0ad40a98c76 0x1e041e1446182f6 0x121c11983ff0fba)) (q (w 0x1e7e0bf84c28b1b 0x7440e481eb0185 0x21b645384c08fb3 0x22760df818b109d) (w 0x1682453c3690969 0x3c405548a98ac6 0xba442b80aa9157 0x22be18e84a0915b))))) (q (q (q (q (w 0x213a114c07f0451 0x1e0416648b18a56 0x213a45ac3b91167 0x1c942be48b7830e) (w 0xd4445cc2d105ce 0x16842b182e69177 0x22fe19087f2917b 0x1dc2460c3610969)) (q (w 0x6412848c3865a 0x2186094886084a3 0xf42291c0790a45 0x21c0d648c58a9e) (w 0x108e2118872918f 0xf1a287c50f0075 0x21ce429825184a2 0x232607b85c7043d))) (q (q (w 0x1c543ff48cb8442 0xfac12b826a919b 0x23463bf889c919f 0x128a44dc89b04d9) (w 0x4a40a248d38642 0x8a246ac18b07f2 0x4a43dd42298466 0x21040cf47bb8852)) (q (w 0x3bc3fd87fe9083 0x21b246bc1b500f2 0x13fc2ba486d870a 0xe2c1c3851291b3) (w 0xe2e01080ba870f 0x99a409c2331025 0x6aa42fc3b910be 0x15ec17648db83a6)))) (q (q (q (w 0xbb612b82ec91bb 0xf5a3a1c743119d 0x164424d474b8e96 0xb123bbc77711bf) (w 0x2386110821f01c6 0x41e08380f700ad 0xefa471c1290785 0x682472c19f08ee)) (q (w 0x1164261407380e6 0x16462c883ba91cf 0x13c627885530479 0x5142a9c7870935) (w 0x181e1d7860691d3 0x11c423b85910935 0x65403781a28b23 0x20c12f48eb8252))) (q (q (w 0x203e245880e91db 0x1d1a477c1330355 0x6400247478d7e 0x106442983c711e3) (w 0x102422e83dd027e 0x1836306828c90a7 0x1ab436b87e30ce9 0x75c34648f38df6)) (q (w 0x1e42f648f583c2 0x13bc38348f78106 0x132c37548f989ce 0x8a247dc6f10dde) (w 0x2262114c30f07fe 0x5412948fd86ae 0x6cc0dc85e6802b 0x18940da85e091ff)))))))) (q (q (q (q (q (q (q (w 0xc8c17248ff91fe 0x39c05249018112 0xeb41f083d29207 0x16842b182e887a7) (w 0x24161c4844f07a6 0x130615a82b30981 0x241e1d683e10775 0x2412484c38505d1)) (q (w 0x7c40d64905892a 0x243648181d09217 0x6923f4c4870fd1 0x12b2487c1df025a) (w 0x2a436a45738ae6 0x244e2b185969223 0x8cc15c889b0fb9 0xe662c483988fbb))) (q (q (w 0x1ed22c4c2090965 0x1a0a44dc35700f6 0xf4248ac4e309ca 0x8dc391459b8b36) (w 0x10b448342318462 0x197a11bc489025a 0x12da48bc6270372 0x240c0e5491986f2)) (q (w 0x29c48ec1ed1237 0x106416c83c6923f 0xcc412c83dd08ba 0xa1c20c887285b3) (w 0x12ca1eec3dd08ba 0x7b4110445d886a 0x18e40de862290e7 0x7140dc86709243)))) (q (q (q (w 0x249604980049247 0x222a490c9231241 0x11ac0d3492384ae 0x39c3ec419d833a) (w 0x34406140e783a2 0x5ac0e58069054a 0x64009816902c6 0x1b1c1464013807a)) (q (w 0x3460f984b4807b 0x5a615c83eb04cd 0x157a0b5c4390965 0x14bc0a241a78ae2) (w 0xf5446c82d28ae3 0x121c12b82f50466 0x14ac0cf43d5875a 0x249e0c5814491b3))) (q (q (w 0x37a08dc11b0285 0x1afc14649298b86 0x221621a88849257 0x227a443c439110d) (w 0x221c32948919122 0x220617b8880910f 0x22923f4c3e50fd1 0x1214487489f8902)) (q (w 0x23ae0dc88ea914b 0xdfa2e5c60b0b95 0x804465437f83ea 0x235e0eb88d69197) (w 0x1eea278c22709e1 0x11ac2c847bb87da 0x1de144807688d7 0x23221c3c2ab070d))))) (q (q (q (q (w 0x6d446845918402 0x234624182d09193 0xb423eec3f70fb9 0x89c118490f8916) (w 0x8e624382388463 0x11222b9c4830ae5 0x23aa221c443050e 0x122443044498912)) (q (w 0x1eee24287ba90c3 0x24123eec3070fb9 0x106c0e848eb85e6 0x20c179880e920b) (w 0x7d40e5492d86a2 0x16b61ff85ac925f 0x12498c1350009 0x237c42c4933822e))) (q (q (w 0x13da46fc47b075a 0x242a27bc127023e 0x4fc002490b810e 0x24de20d81c8926b) (w 0x243a49cc0c10395 0x1c94468493b8e4a 0x10cc119857291a3 0x24f619584a48ae7)) (q (w 0x12d23c2c7850b75 0x14bc0a4493f86e2 0x250e03e88049283 0x68a4a2c07f05a1) (w 0x16124a3c47f08d6 0x135c31e40818102 0xa415d49498c6e 0x12cc15084b48577)))) (q (q (q (w 0x253621483c29297 0x253e37a83ff0d4d 0x253c1fc84050d45 0x254626688fa929f) (w 0x18cc31b83e10c69 0xf9c1fc86fc92a7 0x1bcc1f686f492ab 0x18c24a9c95312aa)) (q (w 0x135c34749499292 0x18ca4aac6830d12 0x1baa4abc94f07ee 0x5524acc6310316) (w 0x10a4385495b83ea 0x19ba4aec6f70e0a 0x196a4afc63701a6 0x17e24b0c1c10376))) (q (q (w 0x83c027496380fe 0x6cc0a68551004e 0x1a3a027c493075a 0x199a107c4e50996) (w 0x138c47d4551892a 0x14f405549658952 0x25444b287088a7b 0x259e030867e92a3)) (q (w 0x25a637981290cd9 0x25ae366807f0be5 0x83c38484cf0d11 0x18dc4248704841f) (w 0x25be18e849c92db 0x57a4b8c0970009 0x1b1a4b9c1830246 0x13043634975898e)))))) (q (q (q (q (q (w 0xa2608882888983 0xc3411988450935 0x25de09188e8908b 0x6741a281d3096d) (w 0x48c0c1814492f3 0x25f609781b092f7 0x202a4bfc1230339 0xcac144480b81e2)) (q (w 0x2606206849e8513 0xad44ba84d90d75 0xa2448e49758566 0x132c36184d70d6a) (w 0x25d433e84c10d76 0x130609787da8513 0x19f60d580911265 0x5c09dc1170275))) (q (q (w 0x6ba361c1ad0d6b 0x2040ce47db80d6 0x25d606280c28103 0x251a4c1c0a71235) (w 0x134436349478252 0x1afc15a82b3098e 0x512144c6bb0512 0x4ea159c1870246)) (q (w 0x6ac00b812f0e92 0xad612b81688277 0x12ca35dc1f70971 0x8cc3e846bf83da) (w 0x1c2c3b0861a8d8f 0x26160e981d903ae 0xddc1b083730c19 0xdd41b18888930f)))) (q (q (q (w 0x1c2a1b1c6d50c3a 0x2626369861b06ee 0x262e36d843d0c95 0x1b624c6c24705c9) (w 0x264626d898f892a 0x11c423288d90299 0x264e11486d091b3 0x1b824cac18b0dea)) (q (w 0x19524cbc495091a 0x26660e981d510ee 0x266e24a84d90dbd 0x267624a84930db9) (w 0x1eca3a0c0790e81 0x440b8829b00d2 0xdbc06f8005002e 0x24ac022895b0216))) (q (q (w 0x267e14485a50b16 0x21622e3c2890b8d 0xeea4d0c42d07f2 0x11944d049a387f2) (w 0x264c35349a188de 0x1cfc0d149938dea 0x1b2411486da934b 0x125434049a78d3e)) (q (w 0x269a4d5c99b1353 0x1cbc0d149ad892a 0x119409483f90852 0x26b24d7c46f08e2) (w 0xf724d6c9971302 0x265c20484bb04b2 0xf764cb8981135a 0x10a41dd89410b31))))) (q (q (q (q (w 0x2506094846f08ca 0x26060e98181043d 0x125424983dd0db9 0x1da446982d887bb) (w 0x29c45786dd0812 0xf7424a84930976 0x236216cc48d10ca 0x22fc34f4997830e)) (q (w 0x125448e86e2935b 0x26b24d5c0a71356 0x1b6c1fc89410056 0xb644d584930dba) (w 0x1b7c24a81b907ba 0x267c30d42d9892a 0x1b821eec1d303c2 0xb6624a848d05b2))) (q (q (w 0x18ba249c40d0c4d 0x200a16cc2d9092a 0x255c2c086c70466 0x189c31d8633061e) (w 0x160623784650c5a 0x2694232830f1289 0x200e238846500fe 0x18024abc1f90ec1)) (q (w 0x261e1bb898702ae 0xd7430684390c01 0x12d44a584b3127e 0xa2419e828c933f) (w 0x18740ec8604934b 0x77c32049ab91ea 0x37a3cec79d0d1a 0x1140b682a3002e)))) (q (q (q (w 0x4a421483ba82db 0x26b60ef870e8547 0x10e401e49b18cb2 0x76434349b386ca) (w 0x1cbc0cf49b58e02 0x1bec384812907f2 0x119425987730842 0x15a397c46f08e2)) (q (w 0xa243d940578512 0x1cde14487368f67 0xa322d5c2890b55 0xa242b3428d8512) (w 0x1f1614487c48acf 0x232a083c289020d 0xa242c848cb8512 0x35e14480d68b23))) (q (q (w 0xf32144c2030e5d 0x156c31042dd85ba 0x8343b0472f8e3a 0x26e624b8700936f) (w 0x26ee32584970ca1 0x18aa4dcc9b90dc5 0x125c37949bd858e 0x125c36c49bf8db6)) (q (w 0x18ba4e1c6e91383 0x1b7a4e2c635092e 0xf1a4e3c6fd092e 0xc0c36e42e185c2) (w 0x125c34f49c98d4a 0x125c30b49cb8d4a 0x80c25949cd8c22 0xeec32289cf8842))))))) (q (q (q (q (q (q (w 0x1aac33c86a31342 0x67c396846f08ca 0x11c423286a30252 0x1584078839893a3) (w 0xe6615c83150e52 0x274e34084970d0d 0xeea4eac3731011 0x203c395834510ea)) (q (w 0x1f8417c81290a82 0x1a7435186ab00fe 0x1a8e237847108ca 0xd1430a820d0969) (w 0x1b34403880f01de 0x4a439786f912d6 0x201e053847108ca 0xc0c403899511b1))) (q (q (w 0x203a403c6a30056 0x1fc21e878d8f1a 0x11c436787011392 0xc3c4c5878c90eb) (w 0x125c36486e300fe 0xedc23889bb10ea 0x21d610687728f1b 0x25ae4e58229137d)) (q (w 0x270a363c30f0d8d 0x48c464498b864e 0x1b3c24b86c8932b 0x48c0c188d8937f) (w 0x275e27286ea9393 0x276638184970dc9 0x246a4edc4970d01 0x13bc38449dd83a6)))) (q (q (q (w 0x130a4f0c2d913bf 0x127c4f089e387b6 0x27964c9863693c3 0x19124f3c4ef138d) (w 0x279a4f4c6ab0ee6 0xd9435849e193c2 0x252c25a843913d7 0x183c324820d0966)) (q (w 0x67c3668079025a 0x11c423287e10342 0xac43b086ee93db 0xdc430f42b1915e) (w 0x278c24f47618de2 0x262c4f4841293df 0x12d43b084a113de 0x74c0ea89e103ae))) (q (q (w 0x27a624f82d903b2 0x27c636583710c1d 0x152c21c83650519 0x1dcc4dd454b8e5e) (w 0x27c4401854b0ebe 0x252c25a834513d2 0x75c15881b50966 0x27840e981d903aa)) (q (w 0x1c3c4f189b88563 0x127c16c81d90562 0x22bc35189a68563 0x1d7c20684930d42) (w 0x27840da849f07be 0x262c4e5454b8562 0x2784250854b0d47 0xac09488d88a97))))) (q (q (q (q (w 0x6d431889590dce 0x18b440386c89007 0x201c36d4959836a 0x1ccc4ac86c70c66) (w 0x200c45789ed0a86 0x6d424f83df0ebe 0x152c13082b113c2 0x22bc4e149598952)) (q (w 0x271401589c89317 0x6d424f83df0f1a 0x12a42a582610562 0x1e364f089591316) (w 0x1e344df896b1389 0x262c254854b04c2 0x1a9a2a5c9e112b2 0x1e3620686ab09ca))) (q (q (w 0x6d437188070c75 0x201c2728992900f 0x10343c68803115e 0x2784158854b0ebe) (w 0x18da403c49f07be 0x200c45788070b02 0xf7c3af840d0f1a 0x152c15889e1093e)) (q (w 0x26e427289c68563 0x2502158c54b0562 0x18f438486fb0056 0x127c1ef82d90e1e) (w 0x2384261454b8ebe 0x1e3605389dc8b03 0x18f437d82290dad 0x1a9c27189d09007)))) (q (q (q (w 0xf7c0cb89170926 0x127c206875f0562 0x265c32c48078f1a 0x1bec144802b0252) (w 0xb64347863d0e12 0x18f2144c3df13c6 0xb6414481b913c6 0xa244f1854a8513)) (q (w 0xac43af878d100e 0x138c31b454b893e 0x152c0dc863b11c3 0x1d7c24f82b10512) (w 0x2692144c8070f1a 0x24744e9454b886a 0x201e14482b1014e 0x8824a0c1b91389))) (q (q (w 0x26c40f0861f0b22 0x16460e9868f0e1e 0x256622d828b0721 0x87c110817901ee) (w 0x7844e684c50986 0x16440e989d31372 0xe5415882d9100e 0xc844e541798512)) (q (w 0x11c4232880a8b23 0x25ae3cf81429017 0x26e403f834f0fdd 0x16461788591137e) (w 0x236409188cb1375 0x271a4cbc21f0302 0x26ec09188d9030e 0x202c4e689970402)))))) (q (q (q (q (q (w 0xbc424f83df0056 0x274c25081790b22 0x271414488070562 0x5e614489410512) (w 0x1bc435688af1005 0xb640bc840d13c6 0x1312144c49f0ebe 0x1b522c8c221073e)) (q (w 0x2b2403c6f90452 0x14844e2880b8056 0xbc423887e10a86 0x262c4df807f0d46) (w 0xac44e9859103a6 0x5e414489d91386 0xa244a084a105b2 0xa2640186ac82f3))) (q (q (w 0x1c32158c9510e1d 0x164616c81791056 0x1bb4351c4ef0e09 0x1b623f0c1790d16) (w 0x1f84248868109da 0x200e3c986388fc3 0x250620384030d4d 0x254637f84970dc1)) (q (w 0x24aa4c5c24905c9 0x19541bc836506f6 0x75c0ea89990c36 0x20d43a3499783a6) (w 0x12c24d2c7211333 0x1fc3f783451332 0x5e44cb89a50da6 0x266617c86e0932f)))) (q (q (q (w 0x1a2c4d286d3132e 0x265e3f0859102f2 0x1cac1dd83f90e09 0x1c840cf84210a82) (w 0x11bc2388465130a 0x26c60e984b4930b 0x23562a0850511a9 0x2614369807f0346)) (q (w 0x1edc23884650dee 0x1a2c3f08197132e 0x5e438281790c72 0x150c29080ac8fc3) (w 0x26e62728704932f 0x1a2c3f089bf8e16 0xffc0a447e182f2 0x1f824e2c02b0293))) (q (q (w 0x124436f49c789d6 0x271e4e387e11393 0x1a024e5c4eb1391 0x1f863f08491138e) (w 0x12d44a583611255 0x1e4078853c938f 0x81432a861b0e7a 0x11544e381d30406)) (q (w 0xbfc23884650986 0x1c343f084970dfe 0x1c2a29ec2d902f2 0x1c140bc89cd89c6) (w 0x1bb4370853d0dda 0x273c32a453d82f2 0x11941fc89a10776 0x14f436949cf88de))))) (q (q (q (q (w 0x77430d453d82f2 0x1dcc3a3865506ca 0x27460e984b50966 0xd4425a82050c35) (w 0x27764e887ef068a 0x1c2c4f0c4e30e09 0x1fc0bc89dd13d3 0xd143d249dd8616)) (q (w 0x2514385861b13db 0x150c399889510aa 0x11944ee87b70346 0x5e43f0819708e2) (w 0x1bb429e830b00fe 0x1194151453d82f2 0xb6437242a388de 0x13a436f48958922))) (q (q (w 0x12c24a2c4910db2 0x27ce1b989dd8876 0xa3229ec9450a79 0x1374375424d849a) (w 0x27d62748706928b 0x1f4a4fbc4e90df9 0x78440749f98842 0xd143df49fb86ae)) (q (w 0x5e44e887ef13fb 0x2694369899900fe 0x5e416c870d0e16 0x27723f7c89505b3) (w 0x1154146489586da 0x123c36e84c3106a 0x269644a89998922 0xb643f784910dc6)))) (q (q (q (w 0x74c3a0859885b3 0x1e9c4e389cf0c36 0x130c22a847108ca 0x5e424b86ff0e0a) (w 0x268441186548e83 0x1fc0d185410e56 0x24ac1b687410da6 0x130c41a84550e0a)) (q (w 0x11c423284970dfe 0x1bdc3db86e102f2 0xb640bc81970e16 0xeec39681a08e83) (w 0x184421081d300f2 0x11943d38721096a 0x192a3f7c46f08e2 0x1cac4d083bb13f2))) (q (q (w 0x1b2403f81a30a82 0x4a41fe836d0fde 0x119436d89991392 0x1b8c248846f08e2) (w 0xb642c887410922 0x27ea16cc53d0fc2 0xc6c3d4474188e2 0xb0402b47ef86ce)) (q (w 0x37a4ccc3670756 0xb6c02b804103d6 0x271e1b3810b1332 0x266435482f11015) (w 0x148439b86d30fde 0x1e40f081a10a86 0xe3c49589c70c36 0x130c47384c508aa))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc369847108ca 0x1b840bc8835092e 0x144401d480b82f2 0x14dc3e881610016) (w 0x61c2a185410e66 0x19540ef81230f92 0x90c1528421087e 0xa3c1d5833304c2)) (q (w 0xdbc02c80410582 0x1cdc02b87051256 0x1d0447384550c36 0xe3c24b82f90dfe) (w 0x20d426284c30dc2 0xb2c1db80a708e2 0xb640bc880b00fe 0x2e3f0853d0b22))) (q (q (w 0x2c01dc4dd1391 0x26bc382400b85b2 0x19540c083dc8083 0x14bc39d819f029a) (w 0x16623884650a8a 0x1642cc82a30e09 0x1660bc802b07fe 0x1fc35487ef0da5)) (q (w 0x42c1c0892b00b2 0x1bfc02080790c36 0x1b8441a8179092e 0x5e40cb86f70f6e) (w 0x16443f0800b05b2 0x200c16c803b0a7a 0xd8401e400b82f2 0x1061b284b48077)))) (q (q (q (w 0xa3202cc1f90395 0x60616384350876 0x1b72147c3730519 0xa8e4a8848f0922) (w 0xb661b283791255 0x2a199c4551255 0x2e0cb81791242 0xa340bcc4411231)) (q (w 0xf7602c837b0182 0x14462fe84950bdd 0x26744ec45378016 0x16462de87b28a7b) (w 0x151429781990345 0x1a7c11983bf0b32 0x11c423284a3081a 0x1a040c581b308de))) (q (q (w 0x66636f83f90252 0xb3403583450b79 0x165c2a287330346 0x1a7c11983bf0b32) (w 0x4040cc82f1065a 0xfe4308864b0f66 0x6cc0eb81d50252 0x18bc34086df0db6)) (q (w 0x11bc23884650d92 0x10e4146419983a6 0x1d0611987b88947 0x12cc30f89b30cb1) (w 0x75c0ea84b51296 0x74c0cc84950d1e 0x14dc29e875f0e62 0x6cc09487408333))))) (q (q (q (q (w 0x18f437d86d70d5a 0x11bc23884651322 0x1d7c196873107be 0x127c25085370a7a) (w 0x26a434741998332 0x1b8a0ccc1990e83 0x1c3a3e4c495099e 0x1d043e486f109ce)) (q (w 0x125437141998332 0x6643ea85368e83 0x14de432870c8333 0xc1c16641998332) (w 0x15a3e4c4650466 0xbc05d47d18066 0x11c423287b88fc3 0x278c0cc47b988de))) (q (q (w 0x125c2fa47ef893e 0x279c4e148038bde 0x200a405c7ef13a6 0x202c00587ef0faa) (w 0x202e04280048fdf 0xdec3d982d90b7a 0x74c0ea865512b6 0x16460fa859085b3)) (q (w 0xcce41a83330985 0x1a8c37682a3112a 0xb6430d45bd937e 0xafc19942d983ae) (w 0xf661ec84c28667 0xca4199827104f2 0x8b411980210d52 0x62c1fc87b911b2)))) (q (q (q (w 0x17e416c89850da6 0x1bb438281b30016 0x1edc37b82a30d46 0x26fc0cb86390b7a) (w 0x6663f7868b0332 0x12ca16cc4a30c99 0x10dc495433383ee 0x1d0438745bd887e)) (q (w 0x1ee64c786f08e83 0x23cc3e489ed0c3d 0x4a41df85970e66 0x1ab436b863d0466) (w 0x65c23784650df6 0x125426b86de8f93 0x103419587b90f92 0x1d7c24f84a107be))) (q (q (w 0x1ee600585110e62 0xac23a0c9650e81 0xcac3a086df092a 0x2c28887b90942) (w 0x2c40182b193de 0x28c0bf8958892b 0x125429e84c3098a 0x12543ea81990562)) (q (w 0x3ec02b42b18332 0xac429b4495821a 0x93c09b83cc8a23 0x14f601787c48a6f) (w 0x14443a0c1ed0b01 0xe40b045118332 0x1cb44d040398862 0x1ee615888648863)))))) (q (q (q (q (q (w 0x186c38d83571085 0x23404281a50da6 0x2ec091842f00d6 0x14f432a86390e0a) (w 0x119405189350b8e 0x2c2fc846d08e2 0x74c11285110e16 0x14f60cc82b10442)) (q (w 0x1b4c18f89e10dd9 0x2c2fc85110e16 0x186a3e4c53d0562 0x200e1ab87ef83d6) (w 0x200c3da80830fdd 0x28c2e38655085e 0x11b429e82f10f92 0x8840e985110e16))) (q (q (w 0x2c2fc82250e0a 0x1252236c2b10332 0x1ee4386846d11ce 0x2c15885f90332) (w 0x19620ccc2b10546 0x662158c61f10ea 0x272c0cc446d905a 0x138427587068a23)) (q (w 0x124428886808a7b 0xcfc1c845118332 0x80c112819100a2 0x17bc2628581092a) (w 0x239c0cc84910016 0x1dca3dcc46d0a22 0x80430e47738406 0x137c37147c98cae)))) (q (q (q (w 0x66424887b90db2 0x67c218864a8f73 0x1604094887103a6 0x1b7c2f786db0222) (w 0x1244005847108ca 0x66423689a50376 0x1b7a005c5110f72 0x124400586e309ba)) (q (w 0x1e4c0cc400b8332 0x66424c82a30016 0x2c2a886748017 0x1a040df862e8333) (w 0x60c09786588547 0x672218c11d029a 0x1cfc0ce446583ae 0x11c6097878a88db))) (q (q (w 0x1baa288c4db13bd 0x1444378855189b2 0x22c002451192aa 0x6dc0e086228e7f) (w 0x256c40589288f17 0x206040819e8f27 0x2023dcc1f710ed 0x20c487408189ee)) (q (w 0x142c2d944f786a2 0x7cc39f81ac8a17 0x200e05a87548fdf 0x1822416c1d512e5) (w 0xde401e484384ae 0x21d60fa879290cb 0x46a44ac4df0d19 0x23660e4811b82f6))))) (q (q (q (q (w 0x19ca479c4ed0e19 0x19ba23cc47908fe 0x20c45d491989ae 0x8dc32c48bb8916) (w 0xa4c27849518e12 0xeb41f3889e8527 0x2040ca807289e3 0x2060f885fe80e7)) (q (w 0x227e23e847f0cc9 0x73c1a1c3430591 0x1fbc0f981ab0232 0x1fbe1b089d4839f) (w 0x194a4aac2c70519 0x135c30c495989ae 0x73e3a981ce92cb 0x25ce12b82fb05cd))) (q (q (w 0x6724c2c25505d5 0xaec1c3498f825a 0x2666250870c9323 0x267632782330c89) (w 0x12ca4d0c43d0665 0x22cc47149a5878a 0x12cc25a8421068a 0xd8414749a98916)) (q (w 0xa5c00c8274851f 0x82c106863e8033 0x26be2068718852f 0x69e11981a704cd) (w 0x11e4385426787ee 0x18324d9c197090a 0x261c0ab84b90882 0x261e0fb82c70392)))) (q (q (q (w 0xf0a471c48911c5 0x6c21dec3bd08d2 0x7dc25a43c39262 0xbac2ac801e9263) (w 0x271e09c81a89387 0x20e618b88390bd9 0xa4614882950779 0x16d23ccc89f0f31)) (q (w 0x110425c40d581aa 0xf761ee86529393 0xd1416849cb8c32 0x154626d8550939f) (w 0x48c10d854d0ffd 0x3522a6c1b50306 0x151c0f240d58916 0x151e21d84b883cb))) (q (q (w 0x19024e8c07f121d 0x110440449d39342 0x7cc09d875093ab 0x276608b81aa8277) (w 0x7224eec1c10bc1 0x1a4a4f3c93708c2 0x1a4e11582270782 0x2aa233c46705a1)) (q (w 0x53c0e449ed80f6 0x27e6062809a93df 0x215e17588570159 0x6b22a3c3790a8d) (w 0x17e24fdc1f10cfa 0x19524ffc1bf0382 0x4ec2fd4a01825e 0x28164fd809a9407))))))) (q (q (q (q (q (q (w 0x281e1d683e710b1 0x95c17588a907ad 0x7cc31d48a985ea 0x1cfc08c81c89413) (w 0xf561f283d49417 0xf9622783eb1151 0x4fc3ad874d0ea1 0x283617a82ec8e9b)) (q (w 0x17da507c72b0f99 0x284626c85510faa 0x1c12064c0c90599 0x284e26c84d51422) (w 0x28560df84cf0c75 0x285e26784d90e0d 0x18d250aca151425 0xa8c3a6862707ca))) (q (q (w 0x85450a84a1064e 0x18dc50981bf0aa2 0x6d43118a13037e 0x94a151ca13037e) (w 0xa8c31c4253853e 0xa8e50981bf0386 0x22221f2c11d11b5 0x256c49448db9272)) (q (w 0x4940a2492983ea 0x265e4cb85c89427 0x269250ac3710f55 0x267a50cc75b03e6) (w 0x267e0e981d703aa 0x286e1e78413093d 0x1d3624f874d0825 0x1d3450ec4d90cdd)))) (q (q (q (w 0x287e1b689c88e9b 0x127a3a6c74d142d 0x285c3a68a1d1432 0xb2c26c89928e9b) (w 0x48c26c86529327 0xac187848b11ae 0x18644ca86009443 0x264c50a89a11442)) (q (w 0x285c3a68a11133e 0x1364353474d8aa2 0x7cc50e474d8e9a 0x128c49b84449327) (w 0x12d4259894b06ba 0x1f542f944a39326 0x1504282897a9327 0x48c4cf8083033a))) (q (q (w 0x265626c861892f7 0x23540ce497b92f6 0x218246ac1290106 0x194c37e83330842) (w 0x6742a0872b11aa 0x25ec4ca81290106 0x2854251899f1326 0xc9c3f982a312a6)) (q (w 0x21ac50b85510e9a 0x154246ac5510e9a 0x13a251ca170946 0x22640c1854d097e) (w 0x12c419983450ca6 0x141439588610842 0x3bc2a185410e66 0x1bf44af86190b92))))) (q (q (q (q (w 0x176435c86950dea 0x9841518a1509b2 0x1d3419387f312a6 0x235403f848b032e) (w 0x154450b84a3133e 0x13e2a8874d10d6 0x10e425a835d0c55 0xa8e0fb8333143e)) (q (w 0x13e02784d90c6d 0x27b2251c2f510a1 0x282c0d544bf81de 0x2f40e54695835a) (w 0x6860ca81a08e9b 0x20e216ac34505a9 0x125c5064839872a 0x5e6106817890a3))) (q (q (w 0xf5246ac4811299 0x2c3e543d5892e 0x248e24b89228f97 0x181a45dc2f31175) (w 0x7e41ee422b8456 0x181e24b88a887bb 0x2112454c3e711bd 0x125c4b9484588f6)) (q (w 0x99e243826691bf 0x4a2a6c1d50a99 0xbcc27b401380a2 0x22ee00588ba89ef) (w 0x2112454c48f1151 0xa14009484587f6 0x7e40fb86008027 0x25ce0ae8460929b)))) (q (q (q (w 0x6d4311497b926e 0x28040d54993837e 0x1c124cac65503de 0x266e4cd84d9009e) (w 0x267e0458139035d 0x280a4f6c1f10fe9 0x1f542884a01899e 0x12ec505c2151407)) (q (w 0x1c2a508ca01141b 0x280450886d30ea6 0x17c2267c99b099e 0x13c2f6831d09b6) (w 0x38c05247538016 0x12843a985e49337 0x1f82267ca0d099e 0x13643824753811a))) (q (q (w 0xb92500c4cf0fc3 0x262a506c24f011a 0xc0c36c408d811a 0x23c4172498b862a) (w 0x287627386309423 0x2062ff80810fe9 0x24ca3fac8af1439 0x25e0d681ab012e)) (q (w 0x189a499c09301bd 0x1a9250fc3eb07da 0x288650f8635080a 0xf4228cc8dd0a31) (w 0xbfc34f43b38766 0xbfe4c586a11316 0x16246ec13b1325 0x7dc453498b9206)))))) (q (q (q (q (q (w 0x18024c9c64b0db2 0xa8c3104987930e 0x235c30742a38c62 0x14440158303142a) (w 0x85431687970d92 0x23342944a238976 0x184424485ad00f2 0x6722d6c02b0db6)) (q (w 0x1e430c46db8ff6 0xac2d683030db6 0x1c7451189570c6e 0x13c10b821911ba) (w 0x136425e813b0cde 0x4a451142178f1a 0x34c36d45ad8d9a 0x264c4c3830300f2))) (q (q (w 0xa8c1ee802b0b5a 0x136c46e866f042e 0x12f4027821909b2 0x1364353878d0276) (w 0x13c26c86d081a7 0x1c84163885a842f 0xa8c48c86688547 0xf760c087208547)) (q (w 0x95c03c85190161 0x1864375802b0712 0x136435386df0dfa 0x96425d88531292) (w 0x262c1ee80f305fe 0x85c15188dd014e 0x85e09d84bb0332 0x34e5008a1701a6)))) (q (q (q (w 0x18b433285ad0d39 0x12ec09d8199009e 0x9640f9809684b3 0x3bc03c854c8547) (w 0x1bd430c86530912 0x285426c86370cde 0xa8c2a888a703ee 0xd84331425984b2)) (q (w 0xf7603c86da8547 0x34c50b82591401 0x34e50b8a01042e 0x7cc3a882e30969) (w 0x34e06987e0842f 0x1802068c36901a1 0x34a12cc1f103de 0xc8425040d38b0e))) (q (q (w 0x1366207849e897b 0x74226dc3210ee1 0x34c2a8451988c2 0x15360c4863681a7) (w 0x1ffa2a8c0550149 0x34c3f045ad8252 0xf0623b83c081a7 0x25b23f0c8c50b65)) (q (w 0x135406947fb8932 0x1196041846490a7 0xf22453c3490599 0x9643b2425184a2) (w 0x233648484c4918b 0x144a230c41d08c1 0x25f2289c6910baa 0x7c433e45d59032))))) (q (q (q (q (w 0x6c408c88168d23 0x7c40e486910986 0x1a440ae88c48d23 0xd043b34691818a) (w 0x72c462c4c50ecf 0x46404d81ae91bb 0x1d9c0e888170006 0x23740f784c50986)) (q (w 0x26e16580a70d22 0x83a348c3430395 0x1aca04dc2150136 0x1952484c2a905ce) (w 0x269c31745bd8b7a 0x144e35985129233 0x19ba4a4c8350591 0x2aa04dc09b09ca))) (q (q (w 0xaac48440e181c2 0x1b7c17c88ac92fb 0x6d400584c5070a 0x864272809b00fe) (w 0x20b43ba85c88137 0x84a10cc1b50246 0xd041c840e181c2 0x22b60e8821381d2)) (q (w 0x7d449cc9390079 0x262e42986e4930f 0x26c4c9c215041d 0x18741b786ee8137) (w 0x28061fc8a12934f 0x24fa296c52d0989 0xcfc164493f8416 0x28562d484629427)))) (q (q (q (w 0x5f620e817d08b5 0xa3250bc1790519 0x1d144a584b30832 0x19ba511c4c3096a) (w 0x13ac3374a2589de 0x1ec1a8825e944f 0x28ae0f98a229453 0x4b4516c46b0f95)) (q (w 0x28c6053852c945f 0x38249bc9370079 0x5d42a180270a42 0x48c10c85c911ae) (w 0x214c51886c50bba 0x262a070c48b00fe 0x1ec06541759462 0x1d3c387421981de))) (q (q (w 0x1d3e51888530136 0x12fe49d851b097d 0x28c438781f90965 0x24da46bc8530136) (w 0x7e425a894b06ca 0x187c46b809b0e1e 0x18f246bca3110a6 0x7cc3874937837e)) (q (w 0x262e4298a310136 0xd144c584bf0ce9 0x28c438784b30962 0x214c0ba82f90136) (w 0x86225fc8d700f6 0x27442bc85270e9a 0x26c38784b5068a 0x19d446b817505f2)))))))) (q (q (q (q (q (q (q (w 0x86651888530e9e 0x18f40ba82f901c1 0x26c38781f70cb2 0x1d3c33a84bf0842) (w 0x8644298a3111ae 0x1e344298a31126e 0x38627389d68137 0xef20bac5510285)) (q (w 0xfb42db42198b32 0x149e27089b8897f 0x2b22dbc88b0a75 0x273c258474d8a36) (w 0x222e44286f48e9f 0x1a84373812d0f05 0x253425a48d78c9a 0x26e60fc8a229317))) (q (q (w 0x228216cc36505b1 0x15a10dc21b09f2 0x62c10d44f991ce 0x233204dc0ef0136) (w 0x120c47e421b8afa 0xbc425048a180f6 0x23f62728636919b 0x264a1c9c33f0725)) (q (w 0x48c15849939462 0x1ab414488c90136 0x214c518863d0596 0x26c2c386ac8513) (w 0x264c387893f0c3e 0x214c384870d0c7a 0x1e3c430409b9462 0x1504399872b13a2)))) (q (q (q (w 0x1bec38185ad0a86 0xa24193877110de 0x122c31e89930e1e 0xbe404d867500fe) (w 0x214c384870d0dca 0x13bc378409b9462 0x28c442987090136 0x24dc4298a310fda)) (q (w 0x26e3c688531462 0x198a06bc0d70799 0x22bc316428986ca 0x18e431d8a1d0136) (w 0x27cc21a89bc8563 0x161e258809b0c5a 0x111a158c9b90561 0x9941de45ad8542))) (q (q (w 0xc0c36d82e704c6 0x1cac29d857b0016 0x18b2131c19d0a82 0x1fd431c42658136) (w 0xb6c0d746db84ca 0x278c4b542db822e 0xb6e24f84a105b6 0x10741c880e903a1)) (q (w 0xd8431584c3098a 0x10762c389f306d2 0x124c262838504c5 0x241c318863512de) (w 0x1cac31b84ef085a 0x1cbc244819d0a82 0x188c03c841d0c66 0x76c36d863b05b6))))) (q (q (q (q (w 0x17fc310862f01de 0x3be31c82650562 0x18aa131c8fd0c75 0x12cc25a843906c2) (w 0x98c31681f71296 0xaf2131c09b01de 0x4a40a642b18ada 0x43c24a8510857b)) (q (w 0x10762a783d685b7 0x179a0e1c1c313b9 0x70e0e18625038a 0x362249c1830a99) (w 0x49431240d99206 0x2802288c6850c82 0x1e04251454d830e 0xa1414584448adb))) (q (q (w 0x164c23b89a28b0f 0xc143404633834a 0xea618c83a88db7 0x126a3c6c3170935) (w 0x26c2fe47f58db6 0x1f32464c0d30dae 0x144424382331166 0x19043af86890d0a)) (q (w 0x127c50c84129167 0x230c33c875f04c2 0x190443f82109207 0x7d441d81068423) (w 0xece22683b29077 0x2552226c95b0b85 0x3941c945c38872 0xf3c46c43938746)))) (q (q (q (w 0x1f5448a8688920f 0x22cc1ea8686926f 0x1a343c883070d02 0x1f543418351126e) (w 0x21c0458605000a 0x1a321eac68500d6 0x19e41ea8751126e 0x240c34643d58fe2)) (q (w 0x19fa1eac3d5126e 0x18121eac3d50e62 0x166c43041f183e2 0x166e00583ad07ce) (w 0xefa3a8c3fd0935 0x10e44ea48b38526 0x1ce624487389207 0x24de21f84371011))) (q (q (w 0x181249fc45107ad 0x74c0ce807903f2 0x13ac3e3868e92d7 0x264e1fa8a2e92df) (w 0x7424dec9030c81 0x2cc20d83a50ece 0x9e41ec825c8167 0x1ea415f80b904e2)) (q (w 0x224059828d053e 0xda418d87210a5a 0x1ea415f83928167 0x1ffa05cc3690636) (w 0x1c0c2fe82370e5a 0x13ac386886f0faa 0x196437d8489025a 0x2e41468439086a)))))) (q (q (q (q (q (w 0xda439084b503a6 0x1a3c33a870900d6 0x2ce16380d10166 0x2ca05cc1d5131d) (w 0x2662059c3690f7e 0x11441e94279836e 0x24000853102a2 0x57c39c80b9032a)) (q (w 0x16642a785450a72 0x62411b876d0b1e 0x1c0a000c12d03aa 0x66413c8001027e) (w 0x1bec34c85dd0cea 0x1c32000c659022a 0x1a3c000896f115e 0x1421084390f7e))) (q (q (w 0x255420b87090492 0xb9411682470482 0x1c8418d80b306d2 0x11fc23d866a8003) (w 0x441e87208013 0x2cc172824112aa 0x1da000c31b06d2 0x108435f40b38e6e)) (q (w 0x6943ba8160822b 0x1e720a8c123030e 0x1bc0d0418990ea 0x66626e868c80df) (w 0x6861ba82411201 0x9063bd85c10f9d 0xee2124c52f0a99 0x9e6240842907ee)))) (q (q (q (w 0xdd60fa883b01b9 0x256c00280431265 0x194430b810b06d6 0x74c0ef81e1136a) (w 0x10841de43938e02 0x284c26243b98962 0x7cc273870087b3 0x79c34344178d0e)) (q (w 0x105e0f384168837 0xcac2fa809b0835 0x106e25084170dd2 0x106c228c8af0d9d) (w 0x105e3b284170dd2 0x1a1c20b84ed0dfd 0x1c0c42986868837 0x106c06886e88a63))) (q (q (w 0x344270870081a3 0x34634384170dfe 0x106c37489490a61 0x79c46c40d181a2) (w 0xcb420940d181a2 0x1f3220bc4a1093e 0x10d4146441b8ada 0x11ec1fe878c8a63)) (q (w 0xe461ca83908a9b 0xf7618a802b07b9 0x20ec0a980cf02dd 0x138c38040cf820e) (w 0x5be0dd8634820f 0x34433681b90c69 0x13bc37e456d8bea 0x86e10d87028b83))))) (q (q (q (q (w 0x88a066c0cd1075 0x27406680bf0b8e 0x1ce63d58700813b 0x185a3b3c9b10e01) (w 0x19b40ee81df0e72 0x2741ba473981a2 0x19440f488d8813b 0x5ae101816a8edb)) (q (w 0x1bf426b8a310e05 0x1f3e03480568eeb 0x21be2d587b10929 0x2dc11048758406) (w 0x12842e0868703da 0x1dd42fa89f70dfe 0xf7c38c8a20816f 0x1bf405b81068b83))) (q (q (w 0x41e29884b0816f 0x14c6343809b08a1 0x17d405b86e9123a 0x2dc45786e88eeb) (w 0x19b403f86cf11b3 0x17d2480c5f501a2 0x14c605b86e90a62 0x25a421485030b91)) (q (w 0x34433686f312a6 0x24ce37e856d0bea 0x252605b886b0dd1 0xc3c015893b0e99) (w 0x19b449989490d4a 0x1c042b685f501a2 0x25261a289010eea 0x11424b4c4cb0e05)))) (q (q (q (w 0x252605b86e91292 0x2c49d84cb0435 0x1dd438080d10cda 0x42c1c1421b8dba) (w 0xd5c30b80b70dd2 0x24043ba87010436 0x17d429886fd061e 0x2dc37484510d4a)) (q (w 0xa3408587a88437 0xd5c41a84570c2e 0x1c0443580b31266 0xc9c4a485310eea) (w 0x25a405b86e90436 0x1ba445786cf0dfa 0x86e3ba8701016e 0x88a04ec09d01bd))) (q (q (w 0xd7c14681570ace 0x42c226809d06de 0x77c4da86170ca2 0x86c0e9839303c2) (w 0x2dc37480d10cda 0x27631a87750e02 0x19b403f89fd0edd 0x27437f831101a2)) (q (w 0x55e2fa809b0d0e 0x86e04e84dd0dfd 0xda43df84eb0d0d 0x2dc374821b0e02) (w 0x86e37e809d0dfe 0x1b3a1c9c3571275 0xdd20abc21b02ae 0xdd622685c7017e))))))) (q (q (q (q (q (q (w 0x1c04226c4dd0df9 0x27437f815708a3 0x126c20186fc82af 0x1b3c18881570a63) (w 0x17d400586350436 0x27437f847f0ada 0x1bfa04ec0d10cda 0x13ac37e41578faa)) (q (w 0x27405b86e902ae 0x2dc3ea86e88437 0x165439e4567813a 0x15b621984850a06) (w 0x86c34381110f25 0x185c05b86e9013a 0x1840ef81e10ca2 0x74c10d80d10cda))) (q (q (w 0x159c20a40618ece 0x1840ce456784c2 0x97c2dd83450a8a 0x15240dd81231066) (w 0x19b4245800b0c6a 0x1bfc17a826101a2 0x2dc3748567127a 0x16d42984061813a)) (q (w 0xbdc245800b0e2a 0x14c6068866d0376 0x1ce438083710c2d 0x14c40ce81df03ba) (w 0x48c05b86e90376 0x14c6068866d0c6a 0x14c437f840f1279 0x2dc37480610d4a)))) (q (q (q (w 0x113437f4061813a 0xe34381444d91b2 0x10d437e828d09a2 0xda439083a50876) (w 0xc7c10d86870222 0x1bfc04e80b70dd2 0x1134380453191b2 0x1b7403086cf0a62)) (q (w 0xabc033822480c3 0x134400084b10536 0x11441b483ab0dfa 0x86c3438111063e) (w 0x19e05b86e9013a 0x2cc41a84570519 0x86c34381110a7e 0xca437e84d10e06))) (q (q (w 0x2ce05b86e9013a 0x2cc1a2816f04bd 0x1bf4388841b0d4a 0x34433686f3025a) (w 0x1b7403080670d9e 0x27405b86e902ae 0x236403386fe80c3 0x1a1c088838280cf)) (q (w 0x2dc374809d0436 0x19c36780830c2e 0x1db4068866d00c2 0x19c2030c21b0d0e) (w 0xb42033c48508f2 0x1d7c030409d8692 0x2de1e784148167 0x972068c3cf0821))))) (q (q (q (q (w 0xf3c22d4157879e 0x50e1e7814282df 0x18210dc40b00c1 0x1024030425d881a) (w 0xe0e1e78412855f 0x182204c45500c1 0xf6c030440b88b2 0x4fe09f806087b7)) (q (w 0x1820a0c14100c1 0x1df4030440d8ed2 0x104e44680608823 0x18220ac86700c1) (w 0x22fc030444d8f8a 0x1156473806088a3 0x46a22bc3cf12a5 0x24d4030411b879e))) (q (q (w 0xe061c0806088b3 0x18222dc3cf1375 0x13e403045318fe6 0x5d61e7817489f3) (w 0x5f2030c9af00c1 0xf3c20b417d879e 0xf3e1e785c0882f 0x12b223ac4750f69)) (q (w 0x1c6c39985c508ce 0x78423a81a50a86 0x119e1ab84830106 0x25fa29fc0791155) (w 0xc4424d454983ba 0x59c10f456788fa 0x59e34481c913ce 0x14640e3c1c701cd)))) (q (q (q (w 0x7b40f48447050a 0xa2c0e38904850b 0x59e3448167050a 0x220a0e3c3010ad5) (w 0x1b7a142c2a1067a 0x574221433d860a 0x38c03180568887 0x38e10f822102ee)) (q (w 0x2ba223c7530009 0x244c3f440af88be 0x117e12b849705d6 0x172428cc1b90c61) (w 0x97424f45c18be2 0x10a41db88d70beb 0x1b9a30bc23702ba 0xc842288771046e))) (q (q (w 0x1414395889d0d42 0x1e409185490a82 0x10e41474635836a 0x19460fb8333096a) (w 0x23fc375863501dd 0x1cc42f884990d06 0x194432689570c26 0x7b446e40ef8de2)) (q (w 0x1bc44ab80ef0c6b 0x61c37540ef8dde 0xfcc2a08505029a 0x6e409185490056) (w 0x522328c0790c62 0x4b40ce85410a0a 0x103415782e08293 0xac0a486e7086a)))))) (q (q (q (q (q (w 0x1e432885190c62 0x184c0ee87310be2 0x1a0c0b5864d0f4e 0xb86350849901a6) (w 0x1e40dc802b0291 0x1b9c31887310be2 0x1a8417084b1086a 0x193430981dd097a)) (q (w 0x34c341816b0f4e 0xa3c3df41498932 0x126406986830292 0x1a0a077c6ef01de) (w 0x252c2a541498f7e 0x1a0c0a486bf03da 0x15d450786ea8293 0x1a8411982f5059a))) (q (q (w 0x1b64245812d0fe2 0xa3c43a864c851f 0x24743df86e7068a 0x3bc36581490d06) (w 0x1d1414641498dde 0x95c2db428f886a 0x11944dc861285c3 0x1b6435082e1081b)) (q (w 0x127c250840f05e2 0x1bc431881230366 0x1b2c059800b009e 0x1a843e686ea85c3) (w 0x150439584a1065a 0x1034096809b0be2 0x2c02786f10366 0xb843738631025a)))) (q (q (q (w 0x3bc36581490dde 0x12d416c84b2809f 0x836326820d02f2 0xefc11987f10d41) (w 0x17c424583ad07ce 0xb5425842d98252 0x8cc1ff83bd0842 0x1cac16c80610d42)) (q (w 0x11942a185410e66 0x26c2f8848b0252 0x1b9a16ac1b30106 0x184c31882d51342) (w 0x524027864d041a 0x13e07786cb0dde 0x3be02784d10dd9 0x1bc20a4c4350961))) (q (q (w 0x1bac37780ef0e82 0x8360ee898e81df 0x15142da89791275 0x1e8434142d58b76) (w 0x13e077804f0dda 0x3be027873f0cd1 0xb6624882f711d1 0x271a170c0ef0785)) (q (w 0x7fc477800501de 0x3be377804f0cd2 0x7fc26885810de1 0x1a0c377804f0cd2) (w 0x1e4417043c38f46 0x1f1c33442e18c9a 0x1baa206c6ef009e 0xddc16443c38786))))) (q (q (q (q (w 0x1bbc41b86ef06ca 0x1d6228cc04f0cd2 0x152e0ff81ab0d6a 0x1bbc0ff82e30359) (w 0x16de206804f0cd2 0x127c37646518662 0x1932343c3c30cdb 0x97437584bf08e2)) (q (w 0x22642ba872b0d0e 0x1ec1a286e7090e 0x18c436c86130d96 0x14642f885b70ca2) (w 0x19a41e186ed081a 0x194426c86ef009e 0x1bb425083c30dda 0x3bc20b44718786))) (q (q (w 0x14661e186ed08e2 0xb842dbc1250f99 0x121c16685750e56 0x1a8417886cb0466) (w 0x18425087310dd6 0x3bc31886e70a32 0x7fc206834508e2 0x1bb4377804f0cd2)) (q (w 0x28ac37840ef8786 0x13c33483c301a6 0x13e07786830dde 0x6fc4f680f3015d) (w 0x79c34140af8d06 0x6b4070c04f01c2 0x25a077c13f12e2 0xbc401580af03ce)))) (q (q (q (w 0xc8435082571382 0x18c425086d901de 0x4640b18816812f 0x6ac0e4821f0986) (w 0x1a0c37880af83ce 0x25e04b86cb0136 0x12ec02784a911f5 0x45c0d74097812e)) (q (w 0x22c0d640ef811e 0x22e04b85f101c2 0xffc1de85070b2d 0x182079c4830466) (w 0x10cc07986a1120e 0x1ac373864d06ae 0x6b447787bd0c26 0x4740458005118e))) (q (q (w 0x1fe43658631009e 0x6ac04b85f101c2 0x140c0d2408b81c2 0x3864a2804e812f) (w 0x1cb42e040f38cda 0x77c19086cb0c2e 0x130a08cc12d009e 0x53c486416387b6)) (q (w 0x213c294853302be 0x77c31881b9030e 0x13c375842f0be2 0x46437342e19036) (w 0x3cc17086a1081e 0x193407086eb0dda 0x3cc25086ec81e7 0x1e7c0b740e181c2)))))))))) (q (q (q (q (w 0x119c40e861281e7 0x206c25086cb05e2 0x10bc07089150e62 0x386375804f0c9a) (w 0x130c26284611159 0x1bc4264804e8233 0x38408cc6ed0232 0xb86086844c81c3)) (q (w 0x384334808b0231 0x25e2ca80968117 0x72a070c303119d 0x12a447d84c50426) (w 0x245404581e9009e 0x21ba027c6eb009e 0x6dc2f3408b83d2 0x10e401d4119837a))) (q (q (w 0xf4201dc94b096a 0x1aca109c2a9055a 0xc642b543c391da 0x1abc00086c0881b) (w 0x1374268869b009e 0x6f4206878d0ace 0x10361f4847f0016 0x191c0c3811508c5)) (q (w 0x18a426e86c10ee6 0x153c2d382ad054e 0x2c35c83e90426 0x140e275867a88e3) (w 0x1602238c6b908e2 0x1b04362867b0406 0x191c26e84d109d6 0x84c2ce877b046e)))) (q (q (q (w 0x2c23886b707c6 0xbbc35944718d72 0x191c414853b0af6 0x74c31480a30b8e) (w 0xaa400582250442 0x11c423b847f0556 0x1d2c20642ef8222 0xaa400582ef0bd6)) (q (w 0xbbe28183e9055a 0x1ae2206c09b0d5d 0x13a435c42ef85de 0xbbe177804f08e3) (w 0x1af2281c57b12f9 0x9aa283c2ef0942 0xa9c01583f31022 0x18a428cc2ab0552))) (w 0x165634d86b30ad7 0x141c19283210bd6 0xc9617786bd0016 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1139534415078695038),(4,125356406153333),(5,974901),(9,62871706564247692854304901),(10,1026937276964839561),(12,574473094970082794893888233608),(14,10330573028832560971783),(15,179227241021511),(17,693273020434064477219677478917),(22,9740205143287027277828),(26,742796666782169733297973993489),(28,742798178566701107933872422941),(29,76776124665500471920009342),(30,1144042962843959422),(32,139102919295133),(39,1835104),(43,11678236816),(44,16979828890),(48,136902687793254),(51,1135043457619828853),(55,93091568025198314593132563),(57,65969186560206413511435385841876443142),(59,77077323026176457953362080),(64,117110135390236),(69,12953428121),(70,8117540287063193231493),(75,20771540461079818391499949978736164884),(77,5704785945),(78,102763306875729497698246676),(79,954862088123252885),(84,76171514163677233965932569),(87,17114341557),(89,16711983206),(91,136355079848039),(92,93091014645394101443600404),(100,841834288809837211504020201485),(102,869289846644121749),(103,71333744647249071774638237),(104,136355080077415),(105,8523808833),(106,13909259411126936313881),(107,1031444174590025892),(108,8117288054694446530700),(112,812122821726034709945124069384),(113,1581244),(115,14631313578),(119,117110136397977),(121,140203773476967),(131,1139536614571851980),(138,16980123757),(140,864774699459485749),(141,1400935),(144,107598678076773038303813667),(151,12148121765),(157,2072757),(159,1335398),(160,1433702),(161,11678269543),(164,139103993372892),(168,19276098118579677124379543765635989516),(170,12617883811),(171,1630311),(177,17114669158),(179,15905718336),(180,812122821726079750339444654148),(181,139103993077933),(182,507612242114560930430376452229),(183,131407344418919),(186,10872881255),(188,139101979648157),(190,16040419431),(192,139104127590613),(194,732891937394493123879929782280),(196,623988277804180849720545484853),(204,1135012667334729792),(205,15089733908562725355524),(206,11363464596172608667668),(208,959379434061930649),(211,2353017036080536670817511207936070),(225,105563317805113),(227,930967483902603384839593336888),(231,16980025497),(242,14610379787920224911388),(248,864795044451188764),(262,93091014604860054992822292),(263,17047224445),(264,49185330492571316780250082869732778009),(265,13208400238713586335823),(267,139102785282229),(268,15938473325626191806500),(269,128108474212454),(276,3726625148993387438105),(277,250093812170447533423001124868),(280,2150185509078721673959301611405318),(283,13134590743870720876589),(284,65305546110558776927524043133746167844),(286,11953868503918762827780),(287,15052993565896005427204),(288,8458074324795401645828788655194148),(292,15975389330119460233257),(294,1053968221517553861),(296,8707908163812768448712),(297,1139536064278995076),(300,103915995889692),(301,13503584176538450182190),(302,136904835670118),(303,36573843380488864300204052),(305,9408379945285042110489),(306,116552594948121),(307,279804977650038484578242994246),(308,812119194395164532798566768648),(316,107599010140682713744089156),(320,14610298737421724516418),(321,94566389588012),(322,1067481769379856496),(324,76473192162259471286116404),(326,15705260236),(327,9408979018605093691596),(328,13134550210374026240036),(329,269896318663066720822047588356),(331,1139514620110077996),(335,16980222149),(337,76473192162264420699242548),(343,136904835899494),(344,14610253696477514235920),(345,89464680084048368416170025),(346,812122821726079750340384202820),(349,812120101421584147896101838865),(350,732891939054749636707565772808),(354,131403519107230),(362,7647094889566428519304065089568788),(364,2454458795566247755807335880400932),(365,1144009973669503121),(366,1062975420973621412),(367,1062975420436349077),(368,106113677860966),(374,103367511472574634463518793),(375,66527366340661),(383,123158724812825),(402,959323351384973365),(409,16980476077),(414,66527970402329),(417,1736859),(419,102762974748767778006278164),(433,9298212976966775767068),(442,990898032773275805),(445,15772123309),(447,11611119748),(448,17114685542),(449,128108407095399),(451,2150175607069896720337866078683142),(453,972865490711117833),(456,122610177523809),(457,126035128777207018860814356),(460,2292152473993411412333976445231129),(462,105561505865792),(468,930967483902603383739142045721),(473,108203214796076295335501894),(474,255045572327589054522597621764),(476,107603732989052392986673188),(478,13134568226422339960868),(480,107598678076771386821861412),(481,299612924972955765849482240029),(487,1121480427438940263),(489,13208400243661858463845),(490,1121501872479477824),(492,2089172),(493,16040927334),(494,16118370213362903162159385742875533337),(498,12147204133),(516,140203773485158),(517,140203772993638),(518,116553534677017),(520,1031441426146426982),(521,1062975419631042662),(522,1062975419899781222),(523,136904499732583),(525,279804977465557526442846486548),(526,15237542090120239046726),(529,119687825596956837415600194),(536,49186588024265381882143223473078870024),(545,138554371768365),(547,7969952795634336735377),(548,11363649242107258019859),(550,10268835942),(552,136903493492838),(553,13134626772667739963428),(554,17114194022),(555,15301681255),(556,1081446),(557,94565986787372),(558,139103993372860),(559,32644797613786118599909449),(560,16040427691),(562,93090424349583742737874973),(563,37782916756040582982565917),(565,299614134341569300789526421540),(566,12580949705037439074324),(568,8120967247),(570,309517654213071936775535353876),(572,138550545686645),(585,4362477613),(586,106114550341785),(593,12544240881519320178708),(606,16711852233),(607,107598567373788947568500777),(608,12953493677),(615,1121466134257213464),(620,16711983305),(621,136904567333065),(632,13134644787066249257001),(633,14352044320389790793794),(634,14499438098204019703812),(635,12544222867120810532893),(636,140198336921702),(637,14794766178158820032578),(638,3481929),(639,3481959),(640,2454429084098647435464511446089748),(641,227057070702671),(642,3481897),(643,118754168660021),(644,3547417),(645,1697921937013669975),(647,14315015690164528848900),(648,1026926279699988517),(649,32039855021072293331976208),(650,3481969),(651,12953493668),(652,292184982358223635153512898585),(654,1044961021121560709),(656,3514649),(657,693275741144415474181533311001),(658,3514653),(659,16644022337),(661,2531625),(662,2089112),(663,3547433),(664,136903694819430),(665,3416365),(667,1062975420436422789),(668,3547437),(670,16912425025),(671,84628386437721898973634585),(674,3547445),(675,1139536613564973213),(676,93089354384378223936118804),(677,1139536063003795628),(678,930967483902535827544567259161),(679,3383655),(680,1433752),(681,89767206749940588617596984),(682,3252549),(685,1026915276597567525),(688,3449161),(689,3514711),(690,12544330953511867547668),(691,113643491687322916472946713),(692,12544457070244822450261),(693,35667112104275346088075289),(694,20771297054829785731205547396012777508),(696,15975348772983265370148),(697,2535603288354815978322932368113709),(699,3449173),(701,3383639),(704,17114341564),(706,14647012061241271173124),(707,130307430506668),(708,139104060088493),(709,14698422429),(710,2190750330402161762012256058769428),(712,990887036314656916),(713,3449189),(714,7379229110870605422617),(717,33249445000048515221987369),(719,109961364316249),(722,15772000413),(725,106114483224729),(726,1135037413930541228),(728,97318457409695),(731,107598567364772951415431209),(734,9150652539580336504876),(735,2089055),(737,1139541012148486317),(739,106114751766686),(740,93090424327065744601022489),(741,386269332112014665571836854288),(746,846776247359127709),(747,564532698138107373520033136656),(762,16711753830),(771,4058752127208035885129),(774,1053962173263609884),(789,128657491853352),(793,573086683525737412850625542749921311227924),(794,140204712665244),(817,1053962173263806516),(830,103366241001621),(840,1736892),(841,13135108664975163940900),(842,12617949337),(849,136347495702593),(856,1053962173800874068),(861,139104060407981),(863,16980476097),(865,1026924081281597605),(867,12544240880419003080729),(877,864757654881828889),(905,83571004678233),(906,3416373),(907,3088693),(908,136904768561305),(909,3449141),(910,125347882704933),(911,139104060186805),(913,2150158270771006118228631549427716),(914,3416405),(915,20771540461079818391499949978937630756),(916,99136086609449551411879961),(917,3481957),(919,125355868725285),(920,16711852185),(921,3514709),(922,93393984208784476141715512),(923,123708011561121),(925,93091900251239226087456813),(927,99516675203221),(929,695756458033213471552994615304),(930,17114570971),(931,9335169524312118607992),(932,15369412773),(934,15348087416881559011336),(935,102768029782658066523267092),(936,930967483902603383740148678697),(938,15369412756),(939,125908377051289),(940,139101174407316),(941,16980025508),(942,136904768659609),(944,9372085521654668328988),(945,1351829),(946,1540277),(949,977391630326628438),(951,13909259411126936313876),(952,136904567357641),(953,139103590424749),(955,20106967047814817423504619951154987044),(956,139101174407332),(957,3416421),(959,89765878323125514370580505),(960,2924885),(961,107598567396306945705582628),(962,113945538395534619878653972),(963,3088681),(964,125358553604149),(965,98964167204921),(966,930967483902603385390020100121),(967,16979435613),(968,139100369035427),(970,846776247359135892),(971,125358554120309),(972,136353670398069),(973,103065206037017355815780372),(974,1135012670756855861),(978,139102986444957),(981,16980344989),(982,2454463750953809577013621186560020),(983,1062977070777934025),(984,12617900205),(985,11611119760),(987,9150611980239077974053),(988,139103590645933),(989,107599010140683813456879657),(991,16980345025),(992,85770027671580),(993,138548935073820),(995,139102986444981),(996,9298028311789867204636),(997,299612924825269210624536494116),(999,62870636657588969543925896),(1000,905319193217540233),(1001,1139540462862344365),(1003,693273021061321334668216442900),(1004,119859720831134),(1005,12148047893),(1006,279804977834523939713377796104),(1007,102762974766780527046893588),(1008,113945612425733335698653254),(1009,102762421346442267177951261),(1010,83571004350517),(1011,267426484283635823224025587732),(1013,18777394181725372475888011872353550344),(1014,139646433435713),(1015,9335106465120168443968),(1016,16711753881),(1018,7626661416522473662848391411335193),(1019,930967483902603385389416095785),(1020,117110606307481),(1021,125352446656617),(1022,83571004612693),(1023,762606125446910048283285200916),(1024,12544348973408136634388),(1025,125908645486745),(1026,15385039469420346507269),(1027,623990696393527666154492207129),(1028,1053962173263904832),(1029,89070979195029),(1030,900786453511741480),(1031,227807566732758231721431154708),(1032,12138489076939867480134),(1033,19608222558518589838481820843573321798),(1034,279805582186735269287180181572),(1036,99516675235989),(1038,12953297049),(1039,66527970402389),(1040,125352715067437),(1041,139102986444973),(1042,17046675577),(1043,83571273310232),(1044,762607638485752462089067536425),(1045,139646433435767),(1046,90673421260580225223573545),(1047,864757654882000960),(1048,11400556242703296569380),(1049,930967483902603376592316465193),(1052,954846692007223385),(1053,869289846644121754),(1054,17114702059),(1055,864757653204049973),(1056,59156893081821415007425472583243833380),(1057,7379400247656378327068),(1058,299617156803692288304013049892),(1059,13208945181965146710114),(1060,125352446599209),(1061,84627943648310134728499220),(1062,89464347826474012052234245),(1063,732894658104826098746225098777),(1064,12618036868861838139465),(1065,1040449),(1066,12544308441011288514585),(1067,292180448849430018305418231816),(1068,881448370804924729788666847273),(1069,9335119980317432512564),(1070,103065206253218178899132452),(1071,19275996696640531701773554442528407620),(1072,13134568225872584024105),(1073,2089071),(1074,76776124651994073097543806),(1076,107598678099292685909925924),(1078,886442141503232741825787453510),(1080,139101174341792),(1081,16980123808),(1082,139101174341785),(1083,1139536614571606189),(1084,12544308436063486582804),(1085,1139514621720789020),(1086,89464347903043452390375449),(1087,864785694038827049),(1088,1540297599323136085),(1089,128657491853424),(1090,1139541013222342768),(1091,1139541012483276844),(1092,1135035763589218428),(1093,1139541012483276900),(1095,125906229436548),(1096,869298635421351964),(1097,107598678072269438676475945),(1098,1135012667334598720),(1099,9187527986383426224180),(1100,102762974726247580644352020),(1101,309521886043736398336352296985),(1103,116560313131125),(1104,12544348967910376710169),(1105,106115020071060),(1106,93091900251237576618647572),(1107,102763306875729497698246724),(1108,299614134304675812642107269161),(1111,16711950549),(1112,765081099126245985893602328601),(1113,32519705022214498696414602182593541679005374136324),(1114,2353026940507877405003854155259972),(1115,732894658104826097096957657113),(1116,2393611563733162676467502080901140),(1117,29319919505400516405796893),(1118,13245293721362440577094),(1120,139102919499964),(1121,136904567234713),(1122,17114038427),(1124,1144030863786180673),(1125,12953428125),(1126,2039897),(1127,812122821726039217393512292360),(1128,15385147558010628513812),(1129,136904768659657),(1130,107599010140684363212816420),(1133,9298212967625222496380),(1134,17114300572),(1135,12618036870511575359561),(1136,8389402664),(1137,107598382910851808959569961),(1138,59156893081820205970776774724108591140),(1140,2454463750953809558981628007882788),(1141,38387564200851428122222677),(1143,125906699329699),(1144,13221798050),(1145,1144050653250461761),(1146,1135012663307706397),(1147,954846687443263509),(1148,16912228417),(1150,8389140520),(1151,105563317280821),(1153,9335119974268373672000),(1155,1540199),(1156,1540295950055702607),(1157,12147990681),(1158,1392792),(1159,12544200349672429494292),(1160,76171514163725615094800409),(1163,900818886352904217),(1164,8412670170689492656153),(1165,1540248),(1166,16980123800),(1167,16980123673),(1168,136351521906713),(1169,1860043276859138121),(1170,117108861280405),(1171,89464680084053316419788836),(1172,990887036516016276),(1173,1117021365079736440),(1174,240186664894157130813128720413),(1175,11611119770),(1176,16980345005),(1179,8744788135112649056320),(1180,9371999943920060702846),(1181,15384998937023700443156),(1183,108203214796074646000681007),(1184,109959283810345),(1185,15385039469420346548229),(1187,51177732276707787242508639621372780564),(1189,16980222140),(1190,139100904849436),(1191,125357748199465),(1192,107603769666379853054386229),(1194,15705219276),(1195,16980287645),(1196,94566523609132),(1197,11611168925),(1198,1135043460841013357),(1199,125356406079525),(1200,864790092622274601),(1201,9150269673679700271125),(1202,85770430586908),(1203,66800973817955370804969525),(1205,6247608613620005392018080983711769),(1206,136354743582825),(1208,117110136389781),(1209,15704875053),(1210,119857371897885),(1211,20106967047813607907177499389824704553),(1213,130304745758765),(1216,12952510513),(1217,1540121),(1218,1540340481887240279),(1219,9371999943919054069886),(1220,9150580424255361155100),(1221,139102985224220),(1222,8449599696438547783828),(1224,245448422574920625371612360378276047588127240658165766),(1225,2454451369135454385487377970143277),(1226,136351589531692),(1227,1785062513063979080220357192482824),(1229,1319064),(1230,8412616112100734443564),(1231,125906229338245),(1232,16980418733),(1233,881448370989410184924271812644),(1234,1139538814198841509),(1235,9298154421375527026716),(1236,5131915126614441868888765534478377),(1237,1135012669683114037),(1238,9372080965823876210733),(1241,138555109056565),(1243,139102516519069),(1244,17114833053),(1246,9335119974268372779052),(1247,138555109081153),(1249,118487348426660913483538504),(1250,89464237222579010133065753),(1252,1139531665762648237),(1253,1139514067334299676),(1254,1135043453593198689),(1256,12544200349672429494297),(1257,1139536612691542060),(1260,12617949347),(1261,105561103065152),(1263,139646433239105),(1264,136347831435361),(1266,8412670170691237486617),(1268,138555109081185),(1269,76473192162263870943240276),(1271,1540139),(1272,9335047913369357680668),(1273,139103590588621),(1274,138546787590241),(1276,954846693886558237),(1277,1482909),(1278,16980123741),(1279,1116976274834137129),(1281,139654688407705),(1282,954862637006626948),(1283,107598678076772488548032553),(1284,103915996545064),(1285,139654688088129),(1286,8449599696438547390597),(1288,8117540287060777386132),(1290,126941380519152061321445424),(1291,1139539363216335005),(1293,136904500117607),(1295,109958746939495),(1298,98962556592180),(1299,98964167204916),(1300,299612925157432217084367183897),(1301,17114833077),(1302,2454438988526135712069999804194852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x170604d87f10bd5 0x1fc42f589fd13a1 0xbbc35e85c10cf6 0xaac484857d0e4a) (w 0xfcc1eb45c18016 0x15fc27f85c10d36 0xab4154800b1212 0xc9435786290556)) (q (w 0xccc32343258d82 0x1adc2cd8421085a 0xaa420786290d72 0x129c17786bd055a) (w 0xbc417786bd0d82 0x1cc435e44a7864a 0xbd435945c185de 0x1a6c19285c10d5e))) (q (q (w 0xc0c35945c1894e 0x129c34d85c10bd6 0x15ac34d4325864a 0xbc41938594894f) (w 0x141c17786bd0016 0x22e435945078bd6 0x2c185834f00fe 0xd3e24282ab0552)) (q (w 0x1ae435b84290b35 0x1af415682a9081e 0xd3c357456b85de 0xbbc35e856b11a6) (w 0x17ac2838629009e 0x10742ae434f864a 0xc541f9802b04d6 0x2c314834f0d36)))) (q (q (q (w 0x17ac15682a9054e 0x1af2135c507009e 0x138c35c434f893e 0x1284195804f083b) (w 0x1af413583250a0f 0x204c359426b85de 0x1adc39882f10d5e 0x97415784a10d36)) (q (w 0xa9c005849f07be 0xbbe13582ab0552 0x1acc17f88110e51 0x8a435788af009e) (w 0x2c12e86b90d36 0xbbc2f582ab0552 0x18a413580b30d6e 0xbfe193804e85df))) (q (q (w 0x1aca177c2ef093d 0xc9617786bd0602 0xc9e24d85030b65 0x2c0dd8407064a) (w 0x18a417786bd08fe 0x105621d8414864b 0x4281c4d10d71 0x1af43578471009e)) (q (w 0x6192869b05de 0x1de03b82f1064d 0xd141b883c30c15 0x1b1422a873700ee) (w 0x2c35c840309a2 0x431481bb08fe 0xc9434d8471009e 0x613582ef0d7a))))) (q (q (q (q (w 0x19ea03bc4eb0d71 0xbbc35e80770002 0xbbe18d804e8003 0x13a085c10b009d) (w 0xcac027431b863a 0xc9e1b4804e863b 0x13a18fc31f009d 0xdc4027432b8736)) (q (w 0x426084804e86d3 0x13a082c105009d 0xafc027436b86d6 0xdb61b6804e857f) (w 0x13a1b7c36f009d 0xe34027436786ce 0xe361c7804e86e3 0x13a161c2c3009d))) (q (q (w 0xca402742c18582 0xe3e1cf804e8653 0x13a088c111009d 0xd74027439b8742) (w 0xd7e1af804e86bb 0x13a07fc0ff009d 0x3e402740fd81fa 0x44e089804e81f3)) (q (w 0x13a087c10f009d 0xe8c027439f8756 0xe8e1d2804e8743 0xcc2027c3a7009d) (w 0xe541be4331872a 0xcbe1ca832e86fb 0x27c2033c4a900cd 0xc8c0464395864e)))) (q (q (q (w 0xb6e02982da811b 0x71a191c3ed127d 0x6e429141c7892e 0xbb624b82ec874b) (w 0x9021d3c42d1325 0x122447242418902 0x8460dc82108757 0x15b21e1c1b907b9)) (q (w 0xc9c25a43dd8246 0x15ae1ae828c8a47 0xe042b6c4b51296 0x11c428181ff0d8a) (w 0x1af2000c0010cc2 0x1032000c0010bea 0x1c6424e85eb0642 0x433d86bd04ba))) (q (q (w 0x12760f98522881b 0x433d80770819 0x103619387c68003 0x15b2281c471064d) (w 0x12cc21a86b909d2 0x1adc1fd81a68b2b 0x1abc186847d0b2a 0xa9c25a83450a06)) (q (w 0x69e000869b0552 0x17ac2e583990d71 0xaa43fc832706ee 0x13402580490556) (w 0x198413f827d04f6 0x99a1ccc345064a 0x175a1fdc2a9054e 0x1ae446683fb0166)))))) (q (q (q (q (q (w 0xd1431483990d5e 0x1340258049096a 0x1a6c13f827d04f6 0x69c35e43998002) (w 0xc9433081f30732 0x204a000c0010d36 0x69e15582a9054e 0x15b2176c57b05d9)) (q (w 0x19840ff871f086a 0xf5a192c00104d6 0xab600082ad0552 0xe6600083f10c51) (w 0xaac15488bd0559 0x19ea156c001092e 0x1abc19387c700ee 0x4135866105ee))) (q (q (w 0x1acc03bc399055a 0x1f1c04d867a855b 0xc6c19585eb0d5e 0x41358661063a) (w 0xab615686bd0942 0x1dc06984c50d89 0xbc417f84a680ef 0xe6600084970942)) (q (w 0x17ac1fdc31d0941 0x8821ccc6b30732 0x140e0ff84a78222 0x9ac33080770cf6) (w 0xc942eb456d8002 0x1241f48213075a 0x9f413d804d0096 0x13fc35c800104fe)))) (q (q (q (w 0x17ac18282e70afe 0x19ec1cc86bd0ada 0xaac15482ad00ee 0x1de00086b3092e) (w 0xf7c24f42ad88e2 0xb9a192c2ad0d7a 0xaae15582a905e6 0xa3a1a7c2ad069d)) (q (w 0x7fc38f87c71296 0x135c36284ef0cf6 0x1dc000826b0cc2 0x12f435e426b8d72) (w 0x158c15586af055a 0x1adc1d682130b42 0x125c03b832504d6 0xd3c1c186b30002))) (q (q (w 0x12da000c00104d6 0x1941d0407786da 0x86c3d740658746 0x9ae26e86bc8427) (w 0x9ac147c31b0941 0x9ae00086c10d72 0x1b02155c1c50fad 0xab635c800109ba)) (q (w 0x4360841d04d5 0x146428385ea84d7 0xc9646680010d82 0x2cc1ef81a70d6d) (w 0x9ac35788cd093e 0xd3c1928628869f 0xabc34d86b3092e 0x1ae2192c49f081e))))) (q (q (q (q (w 0x8cc237885f0852 0x120c15482a7034e 0x4360826b0d5e 0x1b0420e82fe834f) (w 0x144a000c4a10002 0x1adc000869b034e 0x127c17883df064a 0x13402580490942)) (q (w 0x613f827d04f6 0x600082ad0d79 0x1262f1809b0c81 0x1522025c2c304e1) (w 0x6e40c381231162 0x61c458819c809b 0x2660628098834f 0x126a135c0550b61))) (q (q (w 0x45c0a1427b861a 0x50e4b186d2822f 0x9f603f87850acd 0xa0213fc0010769) (w 0x427d42818002 0xaa600084f2854f 0x8c211cc0010471 0x411542318002)) (q (w 0xab600087228457 0xb3a000c0010845 0xf24116811d08da 0x15244e942cf878e) (w 0xbd416843258c0a 0x27cc1938106869f 0xe6617f8770820f 0xa0611e85550501)))) (q (q (q (w 0x6ba1dac99f111d 0x200c25040b5816a 0x13603c804c883b 0x1b92211c33b0079) (w 0x50402b446d860a 0xce019844c88df 0xa32238c2f70dc9 0x2312279c35d06da)) (q (w 0x5540f781cb0baa 0x44c02b44fb83de 0xcec25a411381fe 0x13ec42986d68677) (w 0x13ec260867e89f7 0x1114145837c89f7 0x7cc26e86d48a0f 0x13ac33f45138da2))) (q (q (w 0x5dc0c845198da2 0x146410f822100c6 0xe42031c4fb0a26 0x31446e40e981d2) (w 0x144c4fd860e8a27 0x1b52289c0d30dae 0x144c0f9851989ca 0x1b0a289c0630da2)) (q (w 0x144c33f851703ce 0xbfc25244fb89f6 0x15561b684b08a27 0x2ea0a2c5290289) (w 0x1d14358456d820a 0x107620e84fa8b2b 0x6bc0ba80031409 0x127c157841d0e92))))))) (q (q (q (q (q (q (w 0x5d220ec6d309f6 0x1b4227dc2af11de 0x18c20e459b89a2 0x16c60f3822080c7) (w 0xfbc0e382570fc1 0x1706272867e87df 0x12c22e5c8470985 0x340ce45d5864e)) (q (w 0x21c2b6400f801e 0x175e3b785668adb 0x1e400583570622 0x16ec284853e8bd7) (w 0x182e1b288648be3 0x184e3478a031191 0x12ca095c12b1099 0x252c211403b8076))) (q (q (w 0x185e38784b502d6 0x274403581ad0ce9 0x281c2cb87331132 0xbc437286fb090e) (w 0x127c250840f04ba 0x185c32c84bd0dae 0x12cc25a8421068a 0x1c3c0f6870f0c7a)) (q (w 0x1c24271836e8c2f 0x18a6305870f130e 0x1c24318c4e30e1d 0x33c060803d0882) (w 0x7a4494883b0216 0x1f3a067c62906ea 0x440b881530536 0x2fc002801702da)))) (q (q (q (w 0x24e44ad804501ba 0x18a41ba80cf019a 0x3360f4837b03d2 0x9ca067c6170d59) (w 0x12d202ec05f00ba 0x96c231405f8ec2 0x5b612b826682a7 0x7c212dc4550929)) (q (w 0xdc426241f183ce 0x9ce1d686f484cf 0x1c221bac30d0da1 0xdc426a8455898a) (w 0x18a626a870909da 0x1f2a323c2c70da1 0x1eb2326c123080e 0x11fc00582cf07be))) (q (q (w 0x1b4430c8083103e 0xd14193836903a6 0x18a444284b10966 0xb3e29e84ed036e) (w 0x71c11682750d4d 0x1b7c0ab80d108a6 0x8437a84990702 0x124c24d82bd05e2)) (q (w 0x2c24c863712da 0x4b426a870908fe 0x16d42a0872b0a0a 0x6dc32980b90e2a) (w 0xe7a0e3c2cf0dea 0x7dc0e342bd8586 0xd7444141c78a7a 0x43c1cf445386da))))) (q (q (q (q (w 0x220c18282c10bee 0xbc403283710dbe 0x30c0ac81d080cb 0x1a9c04681a1000a) (w 0xc1418086d10bee 0x15c36f888305ee 0x114c032838d06e2 0x17541ba86a680cb)) (q (w 0x191a061c29b057e 0xe840618883103e 0x135438482f100ca 0x196276853d08a6) (w 0x30e05c81f70ca5 0x1c542da87fb0935 0x11fc29e86f50186 0x71c032800b036e))) (q (q (w 0x7e429e4065859e 0x1b4418f85f68187 0x30c30c808300f2 0x220a061c06509da) (w 0x1754172829f107a 0x20c3688327058e 0x1c2429e84ed0c32 0x30c032806b09aa)) (q (w 0x12d2032c53d03f2 0x19429e84ed06d2 0x1fec40f849a8187 0x1c542da847f0016) (w 0xb3c37a81b70172 0x2e606186190106 0xd1425b8629110d 0x11fc005849b0ede)))) (q (q (q (w 0x1fec032853d036e 0x20c05c86df05ee 0x1b440618619059e 0x13b429e80650a46) (w 0x236046845880cb 0x2e608780fd00ad 0x170a061c0b7027d 0x134c38440fd9392)) (q (w 0x135c386410f8e0a 0x1c3a087c10f09d2 0x6862688159904a 0x1c340dbc4cb0e15) (w 0x20c20d41a18342 0xb061ab88d0838f 0x1a7a167c3390721 0x259430f43758ed6))) (q (q (w 0x170e4a886748743 0xc7213fc07504fd 0xcba314c4a113be 0xd6a197c2610596) (w 0xab42c1807509c2 0x10c419b8025054e 0xa541d883af1102 0x1c943bd82cd077e)) (q (w 0x16ec2da857b0a5e 0x20cc42286e50b66 0x1a642ee832f1056 0x704186850108fa) (w 0x1c34119811d07fa 0x15b40b98386854f 0x1d416d861f00ae 0xec41d782ad0176)))))) (q (q (q (q (q (w 0x840128029052a 0x10c416683bf066e 0x14bc392877b1102 0x16cc2dd85b50af6) (w 0x1b942488833108a 0x8cc280806b054e 0x70434c85dd061a 0x47438683fd08fa)) (q (w 0x156411c8708804b 0x23ca00fc699003e 0xedc06840298c52 0xa9e16d846e852b) (w 0xd2c15385690175 0x6430f8295003e 0x10c412a80210ada 0x14bc392877b05d6))) (q (q (w 0x16cc2dd85b50af6 0x20ac37282f70936 0x11f416581c10052 0x47438683fd076e) (w 0x18f431480250d5a 0x13b419440198146 0x28c01286ad0032 0x66314870d0c7a)) (q (w 0x7e39287db0ac9 0x8cc41985b50dca 0x8623e81c1061a 0x15c3e889850095) (w 0xc40688274804b 0x9540a0813d000a 0x1c3417b882b05d6 0x15ec00f822d004a)))) (q (q (q (w 0xbdc24d85b30b6a 0x20ac01086ad0dca 0xff41db847d0382 0x18a400c80b50e1a) (w 0x1c3427680a30c7a 0x1d6c38740198c52 0x7041f8825f06ae 0x4fc37281af00d6)) (q (w 0x6bc00280870c3e 0x6437d899f076a 0x6631e86290e1a 0x13b418f83271421) (w 0x6bc07788250e1e 0x1c3400c86d7011e 0xadc50a40198c52 0x13dc041879a803f))) (q (q (w 0xbe4219889a8043 0xa60898224804b 0x178a025c2ff0a61 0x67432480790e62) (w 0x1efc32081b308ca 0x2534043c55b0caa 0x74c43085990a8a 0x2d632784af0842)) (q (w 0x192422889c50c89 0x3be32785e30092 0x238c4ce87310c91 0x3bc030864507fe) (w 0x193c21086410366 0x1cac0f686550ab6 0x253404385410a0a 0x21e25781d3016a))))) (q (q (q (q (w 0x195205ac78f10bd 0x1952077c5e30e62 0x138c32b413d8942 0x195214ac65304eb) (w 0xa541fd42a7893e 0x178a14ac5e30caa 0x180215bc65507f6 0x7fc102863f1176)) (q (w 0x13bc32042db8b02 0xecc117838705b6 0x13fc0b482bb0646 0x190c2e6857f09fa) (w 0x95c32982eb04ae 0xbc422d89590cb2 0xcb4322849f07be 0xa5a0b4c64b0942))) (q (q (w 0x12d42588601010e 0xadc310834506a2 0x21e14a80ef0c92 0x13bc32081ff0b01) (w 0x18041028640852f 0x11dc0cf80210366 0x1cbc4d483bf03a6 0x151439582970c7e)) (q (w 0x21c16685790aea 0x192c1ef82f10cb2 0xcb44ce849f0ca6 0x2cc32784870942) (w 0x188414a82b702d2 0x3bc32485e30caa 0x8615b865309ae 0x1efc35f82a10a0d)))) (q (q (q (w 0x1241478648810f 0x12601080a70caa 0x18fc30088191145 0x1e0c1f284ac81df) (w 0x1f9c39585c508e6 0xd5c03d85750aee 0xe0c09f80ef1142 0x84114863f093e)) (q (w 0x1924241864b0092 0xbfc32283f70636 0x194c32784290caa 0x1fc42b40ef8c42) (w 0x13ea0b4c4970372 0xa9c0b4863f03ce 0x2cc12b86210056 0x192c322864901de))) (q (q (w 0x29c17882ff0636 0x4f432a80490042 0x3bc48e865681df 0x12601080a70092) (w 0x3be0ff89a50ef1 0x1f72010c91f0041 0x194a09ec35100f6 0x84320804909de)) (q (w 0x86329804904ea 0x1962024c3310941 0x1904165885307b2 0x13141b8888682d3) (w 0x654007829284eb 0x67c1d588410326 0x13ac13a85d4801f 0x192426a84ed0fda)))))))) (q (q (q (q (q (q (q (w 0x1904270865702d2 0x7b429141698042 0x67e0e98906832b 0x5a213ac7490a2d) (w 0xa0c32b429381c6 0xa4c0b4802103da 0x45e2a881168043 0x5a620381c510f9)) (q (w 0xb92141c1e701c5 0x1c0584293811e 0x3a2006c23d001a 0x44405d40b18682) (w 0xd1c15640e98652 0xa5609683bc847b 0x65c49087e50bf1 0x135c26186d6852f))) (q (q (w 0x252c1b484450832 0x1b4410287bf0d7e 0x151c22e89ea8543 0x19fc10282a1096a) (w 0x9242dd42a192ae 0x93c06180048493 0x1d241e483cd048e 0x93e2e186fa8187)) (q (w 0x5b2153c0790419 0xf841d68233016a 0x80c01040b584ae 0x108421684b302db) (w 0x12d43a28662855b 0xccc01042b79296 0x8216dc421085a 0x1e9430141e983d2)))) (q (q (q (w 0x82186c07b05d7 0x188c2db832f9046 0xc343ef85750e56 0xc742f282f10ce6) (w 0xc6c33283b70f2e 0x494311430d8942 0x5ac39583bd0042 0xb343318575055a)) (q (w 0xc341a2835d06da 0xc6c33287970466 0xedc33984a105e2 0xa3c33242ad87ee) (w 0xfec2f2809b061b 0x1792156c2ad0cb6 0xc6a198c6650136 0x199419bc4a109de))) (q (q (w 0xd06337865b0136 0xd0408a886308c5 0xd6e33784050572 0xd6c1d8c4e30ce5) (w 0x95c333435b8cde 0xd6c2d485610e52 0x19ba1dac0b30cde 0x4940a343c989c6)) (q (w 0xac25a82030042 0x130c204866287b3 0x19cc1ec836106e6 0x9b411986650792) (w 0x16bc2d4852f0ac2 0x10141a082b905e2 0xed4335802b0cde 0x1584467866684db))))) (q (q (q (q (w 0xac1ad85a904da 0x188c33782b905e2 0xedc1308a1a84db 0x5e414484b486b7) (w 0x4f433986031122 0xa8a09ec02109c6 0x19cc10184b51296 0x102409e866509c6)) (q (w 0xac0c380210986 0xd04337835b0c46 0x1dcc1d8413d84da 0x9b431181870042) (w 0x19bc09e866b0682 0xe4414580f2827b 0x3ae26184c501d6 0x127a079c205056d))) (q (q (w 0x4f609e80eb112e 0x1f403883550455 0x128c16688a704f2 0x1c611987250ef6) (w 0x171c029815b1219 0xe3c1c6822509f2 0x9a412b813f0702 0x1c42af86230056)) (q (w 0x19943358797055a 0x173c33782f10636 0x4f417f865f0cce 0x1c62628341014e) (w 0x1f645081eb0c05 0x1f4339885b0961 0x2144110857d0e4a 0xe141c7832b06e2)))) (q (q (q (w 0x199c03880b3098a 0xc6c17f86650cbe 0x1c62508341027a 0x1f61a2835105d5) (w 0x16dc09ec8710041 0x1f416685750e56 0x19cc05a825b0c46 0x199c27182330572)) (q (w 0xfec178832d0cbe 0x19bc33584a10f2e 0x1c42f287310cca 0xae42df8814816b) (w 0x153c436885082b7 0x5e624b82570af6 0x11740a4820506f9 0x2142115c2870516))) (q (q (w 0x10942d083870ac6 0x5bc23183d102e6 0x125c12b82b90896 0x15742d382bb0986) (w 0x95c32e85cf02f2 0x9fa0b9c66f030e 0xe141c888b9066a 0x15407984c50c06)) (q (w 0x5cc23484c302de 0x56c11782350456 0x173c3b9807d0042 0xf3c31187310cca) (w 0x128418e82f10cde 0x125c461865f04ae 0x179405a80b30cce 0x128418e83b100e2)))))) (q (q (q (q (q (w 0x1f603885e50cde 0xc7403e8a250cb5 0x1c625080710bca 0x1f625084ef0639) (w 0x127c44b88eb0cdd 0xc84332866705fe 0x1c433a84a10cbe 0x2d426c866a816b)) (q (w 0x135c33a40b58cbe 0x7ac07140f380e2 0xfac227860682b7 0x1c433a8667016a) (w 0xab20b9c0f3061a 0x19d4079866b0996 0x5cc05980b500e2 0xbbc19840718cde))) (q (q (w 0xda430640b58652 0xdb44d340f39112 0xf542f340f381e6 0x8ae04d85f282e7) (w 0x24aa098c1310041 0x1a2211ac35d06da 0x3ca12dc70901a6 0x1cfc0d440f386be)) (q (w 0x9b617883a284d3 0x19c213cc4190965 0x19c213fc0710f16 0x12e2143c071144e) (w 0x7dc0104289864e 0xc9c07e828883ef 0xa2643b802081fb 0x82151c7910041)))) (q (q (q (w 0x1ee401040fd81fa 0x4e410d851c855b 0x12d422e84f2856f 0x1cac2db85e08577) (w 0xb340b585750042 0xbc42fb834509e6 0xbfc2f48233090e 0xb36250831b0bda)) (q (w 0x4b42ef88f70835 0x1f1c25a85e5040a 0xbfc2f485f70bda 0xb34250831b0bde) (w 0xaea166c2cd065e 0xaee16685f303da 0x179c429852d0bf9 0x179a15dc2bb059b))) (q (q (w 0xaec2fc85f709d6 0x9ee200827a85d7 0xe9a186c6bf05d5 0x10d42f987e50ffa) (w 0x5ac01081dd061a 0xc9c27985df0bda 0xaec2fc85f706d2 0xbac0f684b505d6)) (q (w 0x13442fb42eb8bca 0x13ca15dc2bb0bf2 0x17f425984b5107a 0xaee17581f30576) (w 0x179a175c1ed120d 0x2474166430d90a6 0x1f1c4a5837c859b 0x80c29186c8865b))))) (q (q (q (q (w 0x227a101c6810622 0xcc62b3849b00c6 0x82122c24504a5 0x18c33240d781ae) (w 0xd060f681ca84a7 0x240a1aac45d08a5 0x8242c484b506ba 0x15413580288413)) (q (w 0x15607883c28053 0x108421986bf0e0d 0x22621adc4bb04b6 0x122c03c86df13fa) (w 0xd8617f84a086bf 0x15221c0c4f70dbd 0x15e42a286370372 0x1e43b9802106be))) (q (q (w 0x257c0dc819c86bf 0x151403c81970c6e 0x26c344835f0af2 0xccc0b58284870f) (w 0x74c0ee84b50042 0xa1604d8689070e 0x17dc36f84f707f5 0xe1e382809b0667)) (q (w 0xd3c18e87710d4d 0x20c24586df09ee 0x228436f434f86ae 0xd3e382834f0bee) (w 0xd3c383835f0665 0xcce38283870d12 0x119a1a7c3fb0e09 0x21c17987071042)))) (q (q (q (w 0x31404586df0042 0x4a41db834f0596 0x1152043c6890c6e 0x1b7c42883850712) (w 0x15bc353857b0166 0x21c37a83331186 0x1a22043c34f0e0a 0x159a1afc66f00ca)) (q (w 0x59c25943878e2e 0x1a221c4c68903da 0xe3e368809b0506 0x1d621d8c4c10041) (w 0x6121dac7790ec6 0xb6436f4027804e 0x221c4248493024a 0x114c1ae84351116))) (q (q (w 0x70423e84b3096a 0x7cc31b85030d12 0x6161c785f70da2 0x73e1c781cf0bed) (w 0x16c20f9c4df0e0d 0x7cc29e86890222 0x73e1c781cf0bee 0x29216cc28304b5)) (q (w 0x1a243b281fb0052 0x1b441fd85f70136 0x1a220fdc1cf0e0a 0x7bc010438f91f2) (w 0x2bc1c781fa83df 0x82057c1cf05b2 0x7d40104207840e 0x806100802083eb))))))) (q (q (q (q (q (q (w 0x820c7c18f0041 0x4d40104137826e 0xb6621e8020826b 0x820b8c1710041) (w 0x10fc010438f8882 0x1160228020879f 0x820c8c15d0321 0x57422240438086)) (q (w 0xf6621b802087a3 0x821f0c4390041 0x594010418d831a 0xfe01f802082cb) (w 0x821f2c7b30041 0x1f4c01043eb8f62 0x10062d2802087ff 0x821bdc37b0041))) (q (q (w 0x171c01044258b56 0x10de0ae887e8863 0x821bfc37f0041 0x55401040138026) (w 0x10e64ad802082ab 0x1e7221ec5910041 0x26dc010443f82ba 0x111635d80208883)) (q (w 0x82097c12f0041 0x57423044539342 0x116e50b802088ab 0x82230c15d0a21) (w 0x57410844698f2a 0x11be49b80208423 0x16b2249c92f0041 0x21d401044a382ba)))) (q (q (q (w 0x12be4988020895b 0x152a0b5c16b0041 0x22c01044b982ba 0x12ee46580208117) (w 0x82135c15d04d5 0x14dc010403b8076 0x13564e480208983 0x93a066c0cd0041)) (q (w 0x574150424f82ba 0x13e60ae85868543 0x82101c2030041 0x57401442098412) (w 0x863b980208053 0x23220aec1ef0ec9 0x126414784a1063a 0x4d609a800483df))) (q (q (w 0x6c2115c22b0d09 0x120d8c469026a 0x2540d8446982aa 0xf843f74095840e) (w 0x81e11586cc8363 0xea203ac07505a1 0x2c23d85e70232 0x13ac20186248457)) (q (w 0x11741ae88088753 0x189227dc4b51296 0x126c2dd8545064a 0x2c26e868d05ee) (w 0x20c41f84eb08fe 0x1a041d482c70cfe 0x202427d81f90c0a 0x1a340a484b10876))))) (q (q (q (q (w 0x52627584e909ba 0xc9616582a10881 0x9ce29884db04e5 0x3ac0b1c163093d) (w 0x138c1d4c4cd0e12 0x17a404d869c8883 0x17ec04d86d489fb 0x1406219846689ff)) (q (w 0xf0e07881dd0785 0xf0a281c91d0d55 0x222c25943c38246 0x92020c2050082) (w 0xf04452402583c6 0x15e42ba85450e56 0x1fc363812d0866 0x3321e0c2330906))) (q (q (w 0x35a283c19d0246 0x1b405640d78262 0x10cc0f1824080db 0x4342234241824a) (w 0x1092086c44d027e 0xfdc31342e185c2 0x111e1dd89a307ef 0x144630c84cb0c3d)) (q (w 0x184403f884310ad 0x2c178831b0c1e 0x17fc304802b0372 0x127c20784a10a3b) (w 0x14b62ef80b30742 0x128420780eb0a39 0x177c059852d093e 0x14c622083fa8a5b)))) (q (q (q (w 0x153c2e5452d8a5a 0x2c3dd83ad0b1e 0x1854288816307f2 0x14462ff86190a5a) (w 0x181401483fb0149 0x57430c84e509c6 0x1812014c51100e2 0x187424c80d30972)) (q (w 0x14460ae80b30052 0x18742888a2b0c3d 0x135c30f45118052 0x1864147816382c6) (w 0x177c0b1831c8a5b 0x182428880710452 0x1854296825d0c1e 0x1864059849f0942))) (q (q (w 0x3ae07581638bfe 0x1814077851d00e1 0x183c1c185df0136 0x3ac14782ff063a) (w 0xa430e849f0942 0x247430240eb82c6 0x1264075861f01a6 0xe841fd80290c3a)) (q (w 0x1f0430d402981d6 0x1f2a075c6050052 0x109208fc11f0326 0x7b40e441638222) (w 0x134431a861e863b 0x186407580290c36 0xa6014861b0f86 0x9a2075c4e30e11)))))) (q (q (q (q (q (w 0xcb427c88ef078a 0x7fc24f87f90966 0x3140ae80eb0e1e 0xcb6485802884d3) (w 0xa2134c3fb04d2 0x163435643a19146 0x12a425a8617068a 0x19f41d043c580d6)) (q (w 0x10720fec02903fa 0x7fc25a83c505c6 0x10b425080eb0e1e 0x1c240ae863d024a) (w 0x3bc24f42e38e1a 0xb8c37d87090c62 0x26940d440ef8e1a 0x3ac38781ff093e))) (q (q (w 0x3ac25c870e8353 0x1c340ae80ef0352 0x3ac4ef868e81d7 0x3be14788c881d7) (w 0x3ac07782830d1d 0xf52075c70d014e 0x3ac2fe82691416 0x25401440eb8e1a)) (q (w 0x3be3f680ea812b 0x3aa0d4c36d09a9 0x42c014426982b2 0x1d6c151813485c7) (w 0x12e40ac413584d2 0x3bc09a868f01d6 0x252c22e842281df 0x4d607781ff0f8e)))) (q (q (q (w 0x1b5c27681810ba9 0x3bc09a868f0136 0x1a3a075c0eb0bfa 0x9a407581350032) (w 0x61c09180388033 0x57c0f689ee8073 0xc24041834681d7 0x3c400640ef88fe)) (q (w 0x1dc07783a5062e 0x10ac2ab8335007a 0xefc0cd84210002 0x11dc0c985850776) (w 0x177409484490346 0x100c0dd847f0d32 0x600c867500f2 0x12b4372841b0d59))) (q (q (w 0x33a006c7090fe2 0x12a400685fd0452 0x184c00c86750252 0xad2006c6d70e1a) (w 0x20c04b403d85f6 0x1de0f0848506ae 0x19d430b804d0d59 0xa204bc7090032)) (q (w 0x13bc0f740cf86fe 0x8543f6870d04b6 0x100c236849a81df 0x12a404b870d08fe) (w 0x1c542da87090016 0x19d40dc80790a92 0x93c12e40978032 0x4d617f8771094a))))) (q (q (q (q (w 0x25c38781a10882 0x1342a086ad0e56 0x6e403c87090a92 0x3bc34780190cea) (w 0x1c3c29881a0812f 0x93e0ca86d682b3 0x20c23887350a91 0x19d423f81bb0016)) (q (w 0x1c34201824f0032 0xbac059424f87f6 0x1b94041841b0df6 0x1cc43f886d70d5a) (w 0x48c0ac824f021e 0x25c2fe80190cea 0x25e38480ef0d1e 0x56638483fb0341))) (q (q (w 0x564014820500bd 0x17e04b80ef0d1e 0x1c24192828f0341 0x213c09a86ac82b3) (w 0x141c2a085050e56 0x6e409189ad0342 0x1c240c380190cea 0x4d41028220826b)) (q (w 0x1b5c03f868f0216 0x3bc04b802902b2 0x6433a805f0bfa 0x182c21a86fa80bf) (w 0x12cc03f84b5001a 0x1c3c10282a1064a 0x19d438484e309d2 0xa4077868f0032)))) (q (q (q (w 0x26a2085c05f012e 0x182c21a86fb0466 0x12d41ef82f10d5a 0x127c25084b30fe2) (w 0x110436b870f040a 0xa400c86750e62 0x3bc347805f012e 0x17c087810b0bfa)) (q (w 0x23dc00686fa80bf 0x12b401080290076 0x13bc34784bb02da 0x126422087090e1e) (w 0x17c00c8675021e 0x4f41cd84b4801b 0x1a3a01dc16d0942 0x3402f803b03de))) (q (q (w 0x25e0f480e28077 0x17c01d870f041e 0x1dec40280008077 0x16d42a285090e4a) (w 0x126c37d86d70b76 0x68420180210a46 0x17f41bd80790e12 0x3340b181e90052)) (q (w 0x11fc006805f0016 0x1c343f6868f0376 0x600c86750076 0xc1410181a10e11) (w 0x1a3c0b180010bfa 0x3401d870d0fda 0xdac014400180be 0x6000863c801b))))))))) (q (q (q (q (q (q (q (q (w 0x77400cc2a10051 0x804014402183aa 0x17e04480288077 0x22601481030849) (w 0x5ac0d4856b0969 0x110438340cd82da 0x3be0ad802881c7 0x722082c1050051)) (q (w 0x53c085c02903d6 0xd744de84b2821f 0x20740144135896a 0x2c0dd8750827b) (w 0x1ccc3ef41598912 0x56e24481a50a86 0x18da0d0c12d0a01 0x91400a41a589d6))) (q (q (w 0x35a00ac26f04ee 0x189206bc247058e 0x6a650481e711fa 0x6ac00b800513b2) (w 0x1a2a0d4c1a9035a 0x138c31d41ad81a6 0x806271868883df 0x2254345420f83b2)) (q (w 0x60c21b8688848b 0x3ce06280f2849f 0x96e32d89670d19 0x203a12ec0710ce1) (w 0x9a603f82f908ea 0x1dda137c4fd0cf1 0x9de1f1848f08f6 0xa8609482330755)))) (q (q (q (w 0x175a132c2650c49 0x82151c07b037a 0x6f4516846b04fa 0xad60968491060a) (w 0xc442b3807f05a9 0xebc21383ba85f7 0xcd60dd864c864b 0x3620fcc1f90051)) (q (w 0xe1c2e440d99336 0x1ec03c8664868f 0xdb62c5802886d7 0x2133c2670001) (w 0x13fc346437f8986 0xe6e053859e870f 0x7cc20184ed0711 0x3cc01443898806))) (q (q (w 0xe860e7835e81e7 0x1b521b2c3650051 0xd543df43ab8992 0x222c383435583da) (w 0xfcc50f86a6875f 0xf161ec84c08777 0xf7e34484050cf1 0xfce38283f90ded)) (q (w 0x10401482850665 0x7ac0144041876e 0x9d613a83f283d7 0x9d4142c5270d15) (w 0xfce051839084eb 0xdd206fc0df0051 0x15221bac4f70fc6 0x1fc00c440580f2))))) (q (q (q (q (w 0xc4c19a401980f2 0x75c1b587fe8627 0x13ac1d04335832e 0x9e44a5859486d7) (w 0x426181f7095e 0x170436a427990a6 0x9e610a86d104f2 0x1b4220ec21506d5)) (q (w 0x13bc36844238a32 0x1b4c215c3fb084f 0xe543d54437883a 0x98c02683958052) (w 0x1a7421b85ed11fe 0x108c12984270096 0x1b4410a88530002 0x109e13c841d0da6))) (q (q (w 0xfec2f683350729 0x151409687890846 0x109c36682370b32 0x9e420e86d30da2) (w 0x94e12986d109de 0x9e6261817d1219 0x2cc42980010856 0xd0c249425384a6)) (q (w 0x7d60fa8028866b 0xe56129841d0da5 0x36220ec4c50001 0x13fc49280050086) (w 0x75c01481d50872 0xfac02b40d983b2 0x3641bd83628847 0x75c27f81d30596)))) (q (q (q (w 0x100206cc1d903aa 0xd8e0eb802903aa 0xa64009829d0035 0x10f40e4802f11b6) (w 0x202c002804307ca 0x3641b180290872 0x75c0ec81d503a6 0x75c01480590027)) (q (w 0x6c060845a8037 0x75c014801303aa 0x75c01481d50802 0xaec27685f88027) (w 0x135200dc3950136 0xdec146402f86e6 0x16616381f7005e 0x1bd2060c09b072a))) (q (q (w 0xdc400040d989d6 0x196275806483ab 0x1c1c04d83370729 0xe520ebc0650e16) (w 0x1c140ecc09b051e 0x139c0eb806509ca 0xf9c42341d783ae 0x1144261832104e6)) (q (w 0x400586f50e0a 0x1a9c202853b0a9e 0x304131809b072a 0x194069800103ae) (w 0x136c3824273836a 0xf0c27786a704e6 0x30404d83950052 0x34c000826303ae)))))) (q (q (q (q (q (w 0x75c4ab8065036a 0x1c12139c09b072a 0xe541398299851e 0x76214ec0650136) (w 0x20c420241d984e6 0x75c06081830246 0x98c0ec86f707f2 0x1940da80d30002)) (q (w 0x255c0144065853a 0x26c1ca80650183 0x9cc2ea818103ae 0x19604d839503ae) (w 0x20c0c731059a 0x19424c84cf1372 0x24b423b8178836b 0xccc35386df0ade))) (q (q (w 0x4c0da802909de 0x60405983bb04a6 0x126426780011186 0x18da0bcc3fb00ca) (w 0x5e60bc807d80fa 0xb340bc81b300f9 0x9e4000407d80ca 0x2cc0328499099e)) (q (w 0xcd4014417987f6 0x1f447c81788303 0x12cc1f084f280fb 0x6143374179896a) (w 0x6d618f8292830b 0x2432d82b50d01 0xe5433f4009876e 0x6960e081a483af)))) (q (q (q (w 0xeba0ecc16d0f91 0x120c04e4253876e 0x98e0dc8404813b 0xe4a139c32f03ad) (w 0x7142a642798106 0xa7623f88288527 0xaaa15ac2f508bd 0x6f42f542ab8632)) (q (w 0xcbe216835a8633 0xa0208fc1bb023d 0x77401c4227844e 0x6260c489aa8073) (w 0xf72108c0650421 0x125c1f7428183be 0x10624c80408667 0x251a19ac06512d5))) (q (q (w 0x11f413e43378376 0xd6e244884084fb 0x22d2101c3050405 0xc441514363890e) (w 0xbee00582fa8547 0x2007c489001d 0x102400043718816 0xe361c680008727)) (q (w 0xa2000c4c70001 0xde401440bf817e 0x116022802886f3 0xa2102c2050051) (w 0xddc014420b8416 0x40e081802886ef 0xa2080c1010051 0x24c01440918122))))) (q (q (q (q (w 0x21604280288127 0xa2021c0430051 0x3dc014403f807e 0x3d607a802881ef) (w 0xa21b7c36f0051 0x424014436986d2 0x3e607c80288213 0xa206dc0db0051)) (q (w 0x314050402981ba 0x316062837c8143 0x1206ec40306bd 0x10b415a437d810a) (w 0x1a2426b837e856b 0x16642978146875f 0x1dfa0a3c02b0b6e 0x84447f843f0246))) (q (q (w 0x27e40f843bb814e 0x6ac0d781750006 0x19e41dd825d0166 0x29c34484990732) (w 0x27e21ccc2cb0952 0x1d240d781750006 0x1a1415a86808007 0xad633c815d0d12)) (q (w 0x11741eec3651011 0xf9643d84b51296 0x1a340ba81330731 0xad40b9815d07aa) (w 0x5d400183e482eb 0xe15a83d50596 0x12616583d50091 0xe02480030c49)))) (q (q (q (w 0x45c0d5404986c2 0xe1420e411787aa 0x281c3c0885482eb 0x103c342842d090e) (w 0x1a341058625093e 0x5cc0ae868909c6 0xe08b80490006 0x1d92024c0910009)) (q (w 0xc2fa409183e2 0x19e420d8680822f 0x1184048807b022e 0x5cc0ae86890d0a) (w 0x45c00180b2822f 0x218411c89c28007 0x15ec399872b013a 0x2c29d85430a82))) (q (q (w 0x8a403f812907f2 0x12ac44c409d85f2 0x11dc4d185970e66 0x19dc04e81a3033a) (w 0x6e403f81290916 0x189434480030cb6 0x15241b4409d8d02 0xd14487830b026a)) (q (w 0x15143998335096a 0x6e403f85990b2e 0xba41cb8898822f 0x14ec2a1857b0e66) (w 0x11dc18586810346 0x45c43089a30096 0x122c005809d0d1a 0x6e403f81290d12))))))) (q (q (q (q (q (q (w 0x196c31282290cf2 0xb6c346409d8006 0x276344809d0852 0x45e04e83fb0bcd) (w 0x116401880850175 0xc1c4d4868c8063 0xfe433c820f0466 0x1894001865b0d12)) (q (w 0x1a3209ac1d3022e 0x1842f341738882 0x4d60cf8135013a 0x2742f383b7082d) (w 0x80610081168357 0x12cc0ad80831299 0x1e0c1df842108ee 0x4a41fc848b0b6e))) (q (q (w 0x7e44d4415b8466 0x56c2cb87330fc6 0x18433c8233060e 0x4d40d582010d1a) (w 0xfe404e85e7022e 0x1894001865b0d12 0x2740598684813b 0x27426c8684822f)) (q (w 0xecc1918990826b 0x95c1f6859d0abe 0xb2c13c818082b7 0x179c18780030cb6) (w 0x1d3409a867907f6 0x1fc01583bb061e 0x5cc1fd85e711fe 0x1a2431280030cb6)))) (q (q (q (w 0x5ce34681350cf2 0x241a0c0c44b06fd 0x6ae39284f703f2 0x214401e822f02b5) (w 0x1a040d5857d0abe 0x196c00586770ba2 0x45c00181730c4a 0x4d433c83070d12)) (q (w 0x8442958334807b 0x179c47f84530246 0x5cc01e84fb07f6 0x196c34481350cf2) (w 0x27434286250006 0xf61bc83dc8007 0x75a04ec2c71379 0x6c42594117858e))) (q (q (w 0x12f40eb4135896a 0xe14000415b8006 0x153c1eb88df0896 0x276c070855d0af6) (w 0x179c01580b304ae 0x38634086890572 0x3841c183db075d 0x19e41ef849f051e)) (q (w 0x75c312873102b6 0x135c14740e18006 0x38400181d70d12 0x3860fa81548007) (w 0x17e02f800d05c9 0x11a20aac2c708dd 0x113c1bf40938126 0xe4c1bf415b8896))))) (q (q (q (q (w 0x19e4193808c82e7 0x1a3417b830103ae 0x16d426e849b09d2 0x11fc005819d0e2a) (w 0xc34584030376 0x97c1a28148811b 0x1a2c0dd84030d0a 0xb6416e41ab8006)) (q (w 0x6ac0eb8199055a 0x48c001868b0d0a 0x1a04046811d0252 0x47620c837e811b) (w 0x13442ea829f1012 0x1a2c163832705ca 0xc7c046806b0006 0x6ae001868b0332))) (q (q (w 0x6c600184e90d15 0x48c342894d0511 0x13a40d542018252 0x120d5c0030d16) (w 0x846070820f8086 0x26f451681d504d9 0x1a2c4a684b70842 0x1a2a117c3690006)) (q (w 0x8ba12fc003105e 0x97c0a48685074e 0x1a341b4820109a2 0x20c0d8810509ba) (w 0x100c04681ab03ae 0x1a24001868b0376 0xa40b281cc811b 0x13a43444149817e)))) (q (q (q (w 0x25da0b2c0030d16 0x1b6c51641ab849e 0x1a2c0dd83fd0252 0x6c604685e70006) (w 0x179c00186db0d15 0xb4c43c823e8403 0x1fc2e481270336 0x344c6406f80de)) (q (w 0x1044237876304c6 0x1bc0eb82ef058e 0x179c33b85d104c2 0x16ec2a2811f02ca) (w 0x80424d85b50e4a 0x23421081b10d0a 0xc34581bb08fe 0x48c0b441278016))) (q (q (w 0x2342f380030d16 0x14bc0aa819b8cf2 0x1a14100849b0b76 0x11fc04684210362) (w 0x2c001868b0376 0x1fc0564155824e 0x19e4015815503ae 0x126c2dd8509024e)) (q (w 0x1a2c0dd847f0016 0x23410080030bce 0x49c2018688824f 0x1a2a093c0030d16) (w 0x1ba06ec00301ba 0x151428487251096 0x47c24d85bb0b6a 0x17440eb807f01ba)))))) (q (q (q (q (q (w 0x6ec23f800b0cee 0xc0cb85e70d16 0x1be0468201076e 0x13040568079019d) (w 0x16ec284852f0336 0x84c33c802b1066 0x11fc005820100de 0x2342f3868b0376)) (q (w 0x5a2037c1270006 0x179c11585bb0a5e 0x4a4001868b011a 0x3a067c06f0d0a) (w 0x16ec2da85450ef6 0x174416587f5001f 0xc345847f0016 0x3741a381d681bb))) (q (q (w 0x1a141fe8129019e 0x6ec04685e700de 0x1be001868b0016 0x126024803f01bd) (w 0xc4423e82490935 0x33e10284b6811b 0x107206ec5490c71 0x4b4393411f8672)) (q (w 0x55604d8394824f 0xd6a037c06f0c49 0x3f20b4c71b0b26 0x7e425a40fd83ee) (w 0x6c610880de8337 0x10e0ec804308d1 0x1fda0ecc4030c75 0xa0c34642018016)))) (q (q (q (w 0x6ec4bb421189d6 0x61c10886730016 0x84631d847d03b2 0xdfc11283710321) (w 0x7d405f81ca8323 0x83e10780de8457 0x81a117c97b0391 0x13bc103c3fb051e)) (q (w 0x85406c86f70dea 0x47608e828c847f 0x312124c3690969 0xa0c34240c589f2) (w 0x634089423f847e 0x87a0c6c21f0442 0x3de11080f70862 0xd0212fc1030441))) (q (q (w 0x33a136c41d0162 0xcec146428986d2 0x5b435f816b071e 0x12540bb821e855b) (w 0x60423141778442 0x24740f681768303 0xad6005834682ef 0xa32169c8c10519)) (q (w 0xfec2f942db83aa 0xb7611f866b00ca 0x81e37b8177040d 0x5dc34284ef0de9) (w 0x5dc34280d9040e 0x5de1b4819a81b3 0x1074111838d0861 0x24e04980de8337))))) (q (q (q (q (w 0x1bda0a4c1490861 0x36437c84df0882 0x3de01d80f6840f 0x3d402b81f507d5) (w 0x7ac11040f58202 0x138437b410185c6 0x1a1406c86f905ba 0xb7610381010447)) (q (w 0x88c0c6c1e90319 0x208446684668447 0x36437c82230e3a 0x8fc335828f0d9a) (w 0x137437a422385ba 0x36437c82230dee 0x88e1b880b881b3 0x3620bac1751171))) (q (q (w 0xfdc31b40d9840e 0xa12103c0d9129e 0xb761ce823f87f6 0x9641f5822b00ad) (w 0x8fc27082dc85d3 0xc1e001868a85bb 0x1c1c191c3691315 0xce60c58830866b)) (q (w 0xce415083fb0d51 0x4a400985710b32 0x3ca150c18b07f2 0x15c01f80df06f6) (w 0x67403583eb0456 0xce40fa81290026 0xc1c082812907f2 0x3640ae825d066a)))) (q (q (q (w 0xc8c31d433585ba 0xee219ac2dd066a 0x1c1c35383690466 0x4942b882a10b32) (w 0x82c25a42a18306 0xfec38583690673 0x1ac1c5433b84ba 0x1514297819d029a)) (q (w 0xd060c181250026 0x166411b8393083d 0x14d4416814f0682 0x110c383842d02d2) (w 0x4c082836901e6 0x4e06c81250676 0x15c1c9817b083d 0xe340ea82371112))) (q (q (w 0xe8c2cc82bf0586 0x1c1c2218341073e 0x4c19d810501b2 0xcec15081770652) (w 0x12c382401381b2 0x36422b894f07f2 0xd04216821882f7 0x8b406081250e0e)) (q (w 0x4c0eb831f00be 0x36419a810502f6 0x4e18382dd0676 0x4c060c3fb0c71) (w 0x866275835e8027 0x4c16e853d0d19 0x13942fb401382ee 0xb2c04d8387045b)))))))) (q (q (q (q (q (q (q (w 0x19411642a1860e 0xa8404a81d685bb 0x19416e85fa812b 0x256183809504ba) (w 0xaec19c806504b9 0xc1c04a82a186d2 0x12417440958026 0x108a024c25901c2)) (q (w 0x12602480f90212 0x3e6346839d0129 0x2c094846b04f9 0x148c32d842103ae) (w 0x25341018339096e 0x4c2f380f906d2 0x3e606c809507fa 0x26c15d84e1070d))) (q (q (w 0x42404942038596 0xfac1158057007e 0x80c0eb800d03ea 0x36009809501f2) (w 0x7ea049c2bb0bf5 0x149a04ac2cb09ca 0x97404a81d7051e 0x256009830705ba)) (q (w 0x25427f828f0e15 0x25600983070542 0x10b400440f9873a 0x1a341b483390d12) (w 0x3400985e701f2 0x2606c809507fa 0xa1a006c20b0a45 0x3429e40f980ca)))) (q (q (q (w 0x24c04d81d701f2 0x24009809509c2 0x124418288e88013 0x204132400d8dc6) (w 0x4c2f080650c46 0x8b2004c0090c4a 0xc1c00481bf047e 0x4c19d80928027)) (q (w 0x2418381b3037e 0x258419681c28027 0x23fa009c0090026 0x18e40d4825d07f6) (w 0x240098625034a 0x4e1ce83068013 0xb542a28421066d 0x4a41fe81590b76))) (q (q (w 0xc1c041882f0103 0xd41588462812b 0x1cc180824f0072 0x151434089bd02b6) (w 0x14d44308599058e 0x5a40378a2d0b52 0x1754291842103a6 0x19dc2e8809503ae)) (q (w 0xc1c4b083fd08f6 0x1a34344865b0252 0xc4404040358026 0x11c02d815280e7) (w 0xb628685a3005a 0x8e427a834b00e9 0xef40908007005a 0x1dec28a814d1126))))) (q (q (q (q (w 0x16d42dc852f0e4a 0x126c42288a90b76 0xff423d849105ee 0x29c340842d024a) (w 0x93c18386770ba2 0x232003c6890412 0xaec34083fd0922 0x1a241048307000e)) (q (w 0x1c24e81d6800f 0x2401a80130d1a 0x11cc1b1400781b2 0x4e21982330ae6) (w 0x1074016c1d50591 0xdfc22a81d0808f 0x28c4ba812f00b7 0x20604782c7035e))) (q (q (w 0xd418381c3008e 0x1e00380d90012 0x14141fd89270e09 0x4a4232817b0a82) (w 0x1c004825d01b2 0x11e0948464806b 0x1c0eb836b0069 0x2360d9827e806b)) (q (w 0x51201ac007006a 0x57409283570482 0x5740c1827501b2 0x1c00484e107f6) (w 0x322047c03503ae 0x8cc243841b05ea 0x14e439981610dc2 0x4942db85990b2e)))) (q (q (q (w 0xb40004095885a 0x15c11a82bc805b 0xca41b883930172 0x164c00f80148173) (w 0x2e425f80d102ae 0x60c051802d0896 0x3641fd8705085a 0x254354832902ba)) (q (w 0x60c0ed8705002b 0x5ec1fd80d902ba 0x75c00380090e16 0xdac047803507f6) (w 0x54385401f800e 0x75c06c83f909ca 0x7044ca81db0306 0x2401a83fb003e))) (q (q (w 0x7c0e08705000e 0x24a00ac00707f6 0x542fb809b09ca 0x5600381d70136) (w 0x1c27287310e09 0x7e00384e1002a 0x472016c7310e15 0xc7c1728035853e)) (q (w 0x832047c5d5064e 0x13e4047806b1062 0x4a401685d501fa 0x5400f800904ba) (w 0x1c0c580d907f2 0x175401a81b4805b 0xfec38582c7064e 0x5400f802d006b)))))) (q (q (q (q (q (w 0xd413f402d869e 0x54003802d0366 0x864003401f803e 0x540048081003e) (w 0x138416e825c8013 0x7c07c8092803f 0x24003815d005b 0x542728298806b)) (q (w 0xa3c4ff406b800e 0x1c270806a8103 0xa3c24e870a80d7 0x240358015005a) (w 0x34049408f800e 0x36409283fd08f6 0xd40408183093a 0x24016806b011e))) (q (q (w 0x18aa003c007002a 0xd74315400987c2 0x560fb8178801b 0x13ac13280c10bc1) (w 0xb600386370c4a 0xb4275828f0c71 0x1e00386250c6e 0x4e1ab81e30025)) (q (w 0x1a72016c12d038d 0x54201ac2f90606 0x189c15480270a1e 0x1fc1e083490476) (w 0xa4419282950a0a 0x1cac21981df024e 0x9e096873b0a82 0x9c31688b70d39)))) (q (q (q (w 0x1a4c282820713ca 0x4b439d85410e56 0x57a013c0d90866 0x404003406b821e) (w 0x23e1fd80928103 0x111a04ac3fb0bd9 0x4b44f2802708ee 0x13c402580d90866)) (q (w 0x77c2e485410e56 0x9e0dc80d9025a 0x4a41fc842900ed 0x2e404385f68173) (w 0xac03682308183 0x12c2e9869d006a 0x21a4090834d0d92 0x2e43dd88d50e4e))) (q (q (w 0x4a40f083f90852 0x63400340358372 0x81c03085e080db 0x25403b80c108ae) (w 0x10cc0968007042a 0x20412e806d01b2 0xd5c13486de80ef 0x148439580350da2)) (q (w 0x98c0dc85430a82 0x18ba01ac43303ba 0xd431681a105f2 0x97404080d900ee) (w 0x1aaa01ac06d0f2e 0x24c05488070a26 0xd431d86d507f6 0x217201ac08104ba))))) (q (q (q (q (w 0x1a7c01288a108e6 0x4e24380130bd2 0xbfc00980a90125 0x127c21683f905e2) (w 0xfec05781250942 0xd40ae80630352 0x1c12009c08101b2 0x18e406c825d0172)) (q (w 0x4c38586d30506 0xa3c009c081000e 0xd60518430804b 0x9400381630bf1) (w 0x21f4095822680db 0x141439588e310d2 0x6741a683590a82 0x24840f080790e4e))) (q (q (w 0xfe4240825d0f6e 0x1de382863901b2 0x1b44ae80070762 0x1c2c00982cb0102) (w 0x99c4ba406d804a 0x444112826b00b6 0x20400385f900b7 0x72204ac06d004a)) (q (w 0xb2c03b40a983ce 0x1b404a80d90866 0x9404080130e16 0x198a009c0070506) (w 0x58c003402583aa 0x24a036c013104e 0x1b6003806d02c6 0x1c036805b0101)))) (q (q (q (w 0x20602d810080ef 0x1de0098077104d 0x1b403b80810125 0x137431b406d800e) (w 0x206285849a80ef 0x11ec36f83050922 0x13741c281c507fa 0x1074009806d01b2)) (q (w 0x20203bc01300ee 0x12441fe81c5060a 0x18ec1c286e308f6 0x1dc06c801300da) (w 0x3fc1624013883a 0x25b2036c221043e 0x1de24c80d907ea 0x12cc4a5841907a1))) (q (q (w 0x97402686a88103 0xdfa04ac6390e0a 0xdfa036c00700da 0x7b403640af86e2) (w 0xc1a003c013000e 0x1a009c007112a 0x1a2009c01311f2 0x6c2034c0570fa2)) (q (w 0xdec1be803d01ea 0x80201ec94d01c2 0xc2404183510ede 0x2e60b2800680db) (w 0x1a064c94d1395 0x4c06480d189de 0x128437040c98172 0x13dc27785f706ea))))))) (q (q (q (q (w 0x32402385430e66 0x36404684ed04ba 0x11e0ae80b9000e 0x4c023805903ad) (w 0x166040837e808f 0x252c25980c50969 0x28c167841c811b 0x2e60038013059a)) (q (w 0x12c427c83f30839 0x11c00982cd0172 0x3441834047800e 0x97410b84a08173) (w 0x75c05c870500ca 0x11c00983070136 0x11e00384e90027 0x1c02384ed0d11))) (q (q (w 0x1fc03940138026 0x1ce2778636808f 0x1a004c38f0011 0x4e009862500e6) (w 0xf8c13b842105f5 0x1fc43824073837a 0x31610282208173 0x40c00380b903e6)) (q (w 0x3144e640c98026 0x32427481030fe2 0xf4a062c013000e 0x163c2a7837f0896) (w 0x97400580b9046e 0x34617e86de8193 0x9842ec800f02b2 0x77403681bb07c6)))) (q (q (w 0x49406483e308f6 0x1c06286370cde 0x36406484e901b2 0xed40f9400f800e) (w 0x3c00980070172 0x4c25c800e8173 0x2e43f88007139a 0x3e00380b909d2)) (q (w 0x2e60078a1b0c71 0xae42c985a90301 0x1aa42168237030e 0x3c0038a1b0e0a) (w 0x36405c83e704ba 0x173 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15973728382),(1,16711680064),(3,15301853280),(4,1139541012482719784),(5,974901),(6,9335106465119563677736),(7,8412620605257753092141),(9,15302393982),(10,16979329068),(12,9334340760813263069205),(13,1139547059394904129),(14,10330573028832560971783),(15,98966248071233),(16,1139456889307177005),(17,693273020434064477219677478917),(18,70730388614145969666916404),(19,2776753149962771953731709083404762213370789913),(20,8117414157133414498332),(22,279804977465557526443383431197),(23,1139527817471950892),(24,7969898751338826481692),(25,110511187370086),(26,106114751602732),(28,90673605782064157847527453),(29,106115556016156),(30,9334917276542423105564),(31,79724055724060),(32,626472923960151471830495305753),(33,869272251974123548),(34,112709404557340),(35,626434233611070901279030321177),(36,8117414168674393489436),(37,136902687375456),(38,34154847867463557793947673),(39,999920077515260000),(42,240182432731419742480669843481),(43,11678236816),(44,1139536062667800621),(45,7121132332470549979165),(46,8560194582591139094669),(47,7969952814325564178460),(48,136902687793254),(49,14228562004),(50,4362510361),(51,136351522463861),(52,515043811359191457726523973772),(53,742822358226791533087358746652),(54,299616552193190513999897501725),(55,864747207843610677),(56,16711581748),(57,5131749242346946173028270751383577),(58,102762974726248130400198675),(59,15301812329),(62,136904566120501),(64,1139542112666615853),(66,84122639835164),(67,46245840323287148029976605),(68,106113140097052),(69,12953264172),(70,76472970760789388461187101),(71,136897519943704),(72,12147228700),(73,83571205996568),(74,74960780324450399296921625),(75,1581100),(76,810731505810702365),(77,5704785945),(78,9335119971519593709612),(79,954862088123252885),(80,954862087049347101),(84,12953493674),(87,11745083494),(88,14966546529),(89,16711983206),(90,8006792250477536354356),(91,136355079848039),(92,68915413235020418670977069),(95,10671579164),(96,2535598336594400474280815447220248),(97,1117022465329635509),(102,139101173710892),(103,1139540462862344220),(104,66527970467929),(105,8523808833),(106,13909259411126936313881),(107,1031441426146418732),(108,1867876),(109,8117414157133414563868),(110,762646022028081164756195713044),(111,8117414157133011845148),(112,10939105308),(113,138555176124513),(115,14631313578),(116,7416460396481895006304),(117,742840495250248424434988064804),(119,1581084),(121,1053963817161850908),(123,12952371228),(128,12952797212),(129,106113677860892),(130,88520954478620),(131,1139536614437593184),(133,12953403420),(134,972894630453649510),(136,106113677860960),(137,106114550341728),(138,16980123757),(139,14698414164),(140,864774699459485749),(141,1400935),(142,130306759295102),(143,14832853118),(144,107598678076773038303813667),(152,125905155678252),(154,9335011873583396290604),(155,125905155432492),(157,2072757),(158,12953264156),(159,1335398),(160,1433702),(161,9150539907251877355541),(163,18777455061150296781244823925650915353),(164,66498041368791103958253596),(170,14227611673),(171,1630311),(174,1482796),(178,12885696576),(179,15905718336),(180,1042378157912797450335838183460),(181,139103993077804),(182,139101174472748),(183,131407344418919),(184,8707709976288884260908),(185,15771615334),(186,2555875798971625189260640148570132),(187,16979329052),(190,16040419431),(194,9335007330946006122548),(196,76170444067893169862713397),(198,12952797228),(199,106114751537196),(200,7121163867565559955501),(202,139102516682848),(204,1135012667334729792),(205,7121289977151219302444),(206,11363464596172608667668),(207,843837),(211,18776826204932734907985017010993176596),(212,1482792),(213,31903926362588934759250351075071729705),(214,136352327786616),(219,1135043454063018097),(225,105563317805113),(231,116560380239984),(234,122610244370528),(235,14228652116),(236,1134975283939385449),(242,14610379787920224911388),(244,12953559084),(245,12953559068),(247,138546049196072),(248,103915996053532),(249,138546586189921),(250,12683935772),(252,16980090908),(253,116560380166240),(254,12953493532),(256,113643491678315717419507753),(258,139101174472732),(263,66497856784247429896962076),(264,76166901973249601200365613),(265,1062975420436652134),(269,128108474212454),(273,8818268830894268399712),(276,3726625148993387438105),(279,15906340909),(283,13134590743870720876589),(286,31058203380799044036959830280361827967490133639172),(290,1135043458424905792),(292,139100838166556),(294,1053968221517553861),(296,8707908163812768448712),(297,1067479020398936176),(301,76170481051470903827701824),(302,12080578612),(303,106115489800220),(305,11363433064927097757721),(307,14697873504),(308,2535568623313448412577038535663641),(309,11879571501),(310,139101173956705),(311,954873085051469896),(313,1139531666231558188),(316,15385147555811403669533),(317,930967483902603390337017258040),(318,2454463747326330979746102311682073),(320,309516445619311713928253644841),(321,1581237),(322,136352327770232),(324,1139540461049610268),(326,15705260236),(327,16711852128),(329,113643491687321268010688537),(331,136349642858549),(332,117106042339424),(334,93091752492637402220044329),(337,299617156656077803316347904025),(339,93091014604860054992822297),(341,84629271813875194875027476),(342,16980123692),(343,136904835899494),(345,89464680084048368416170025),(346,299612924714588746182279069721),(347,1031434827734229094),(349,139098422247448),(351,114912724066400),(352,15385147555811403472916),(353,114912455172192),(354,131403519107230),(358,16979787800),(359,122610378850401),(361,1139539362881044668),(364,139104127590444),(365,1053964922042433632),(367,1062975420436349077),(368,106113140572204),(369,106113677393948),(373,16980123751),(374,15237474527328661594185),(375,119311307448416),(387,12885884992),(390,105563317854232),(393,299610808651682561162725400617),(396,37783396443444093468778521),(397,136903762026592),(398,16980123818),(399,119311307055200),(401,139094663725084),(403,139103053717600),(404,119310501748832),(405,122610379333728),(406,12147957788),(407,572023130689413165),(408,930994987075689089844652736537),(409,299616552414578471631283888184),(411,6247281772059056059876542721105940),(414,66527970402329),(417,1736859),(426,1139536612759044192),(430,139103053766752),(431,105565196853360),(432,16711753824),(434,139103053766684),(435,121510330736736),(436,139103052759068),(438,14698422300),(439,121509792972828),(443,139103053717532),(444,139103053651996),(445,15772123180),(446,89070710726684),(447,1949822),(448,12544290426612779229213),(449,128108407095399),(451,1135023667216056444),(452,66527500705833),(454,122606217838688),(455,139104127393836),(456,122610177523809),(461,109959283679257),(463,990910679237263456),(464,116561118437488),(465,999920078052130912),(466,84628386370166254490329113),(468,136897587183713),(469,1135023662853726292),(472,12953493548),(474,16980123829),(481,29319144589005041095122969),(482,1058471820808724524),(484,98964435902516),(487,130307497500716),(492,130307900350508),(493,16040927334),(496,139104127639596),(509,16711360608),(511,1139540462862344236),(518,1139527816666587232),(520,1031441426146426982),(521,1062975419631042662),(522,1139536613565079654),(523,136904499732583),(526,1818750),(530,106113610752044),(536,106114751643692),(543,1135012663307706413),(544,16711131233),(546,139104060407852),(548,11363649242107258019859),(550,10268835942),(552,136903493492838),(554,16040419373),(556,1081446),(558,139103993372860),(563,37782916756040582982565917),(572,138550545686645),(586,106114550341785),(593,1135037413930541101),(595,106115489800288),(598,139101174177836),(599,16980344876),(604,1139536063003795501),(608,1062975420436095020),(637,9335083931177434480704),(641,900826038547742792),(642,3481897),(644,3547417),(651,12953493668),(658,3514653),(663,3547433),(665,3416365),(670,16912425025),(671,84628386437721898973634585),(674,3547445),(679,3383655),(681,89767206749940588617596984),(682,139104060285024),(691,113643491687322916472946713),(693,1139539363417915488),(701,3383639),(706,14647012061241271173124),(710,2190750330402161762012256058769428),(717,116556756361300),(719,109961364316249),(734,9150652539580336504876),(740,93090424327065744601022489),(746,139104060350560),(760,113944837563376656460259353),(789,128657491853352),(793,573086683525737412850625542749921311227924),(817,1053962173263806516),(840,1736892),(842,12617949337),(849,136347495702593),(856,1053962173800874068),(863,16980476097),(905,83571004678233),(906,3416373),(909,3449141),(911,139104060186805),(914,3416405),(917,3481957),(920,16711852185),(921,3514709),(929,695756458033213471552994615304),(931,9335169524312118607992),(932,15369412773),(934,15348087416881559011336),(935,102768029782658066523267092),(938,15369412756),(939,125908377051289),(942,136904768659609),(957,3416421),(963,3088681),(966,930967483902603385390020100121),(971,125358554120309),(972,136353670398069),(991,16980345025),(1004,119859720831134),(1010,83571004350517),(1013,18777394181725372475888011872353550344),(1024,12544348973408136634388),(1027,623990696393527666154492207129),(1028,1053962173263904832),(1030,900786453511741480),(1043,83571273310232),(1049,930967483902603376592316465193),(1052,954846692007223385),(1059,13208945181965146710114),(1065,1040449),(1068,881448370804924729788666847273),(1069,9335119980317432512564),(1081,16980123808),(1090,1139541013222342768),(1092,1135035763589218428),(1097,107598678072269438676475945),(1104,12544348967910376710169),(1113,32519705022214498696414602182593541679005374136324),(1115,732894658104826097096957657113),(1120,139102919499964),(1136,8389402664),(1144,13221798050),(1146,1135012663307706397),(1147,954846687443263509),(1160,76171514163725615094800409),(1163,900818886352904217),(1164,8412670170689492656153),(1165,1540248),(1166,16980123800),(1168,136351521906713),(1169,1860043276859138121),(1173,1117021365079736440),(1181,15384998937023700443156),(1184,109959283810345),(1185,15385039469420346548229),(1189,16980222140),(1190,139100904849436),(1194,15705219276),(1208,117110136389781),(1209,15704875053),(1216,12952510513),(1217,1540121),(1220,9150580424255361155100),(1222,8449599696438547783828),(1227,1785062513063979080220357192482824),(1231,125906229338245),(1241,138555109056565),(1247,138555109081153),(1256,12544200349672429494297),(1264,136347831435361),(1266,8412670170691237486617),(1268,138555109081185),(1274,138546787590241),(1283,107598678076772488548032553),(1286,8449599696438547390597),(1299,98964167204916),(1300,299612925157432217084367183897),(1302,2454438988526135712069999804194852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1a9c062c3330dbd 0xeb40dd837f0896 0x19bc06c847b001e 0x1c27480b90c6e) (w 0x3e00983b50172 0x27a405cc4e903e5 0x3e003800f082e 0x88410f80e50589)) (q (w 0x3260f5837f083a 0x4c1bf81ed0101 0x1c31b81ef0103 0xdfc0be810a81eb) (w 0x211c1bf40f98026 0x45442c40fd8a9e 0x17dc13185410e56 0x9741f38489075a))) (q (q (w 0x151413182cc81ff 0x3e407f82370b32 0x974007801301b2 0xd4c14040f981ea) (w 0x17ea07fc70b052e 0x16642a2826309c6 0x32407f80e3046e 0x97407a83e701f2)) (q (w 0x3c009800701b2 0x151400c819c81f3 0x1cc07fc5bb0042 0x178418b81bd0f1a) (w 0xf8c23d8215025a 0x3c07c8623091e 0x1ce06c80070026 0x123c02380ff0525)))) (q (q (q (w 0x36416681bb024a 0x4c0078215000e 0x1ec03a823c81ff 0x3f42d9407586a2) (w 0x1cc07f85e50526 0xf8c00783ad000e 0x2e407c848f01b2 0xe0a007c00701f2)) (q (w 0x1ce24f84a10642 0x4c054c11b0151 0x262425a400f801e 0x4c102805881f3) (w 0x3fe1ed837e81fb 0x3240094109893e 0x3e625480f88193 0x42e1c884550001))) (q (q (w 0x57c0a7831d0025 0x21ca087c1690a6a 0x3c00980af092a 0x2bc14b810e815f) (w 0x1c14216818707f2 0x77407a80d9025a 0x1a057c25d0192 0x2be057870b13c2)) (q (w 0x232043c0870da1 0x324003873103da 0x1b42046c0af0026 0x150c22887330702) (w 0x17dc1e182a70d4e 0x61c1fc810e824f 0x3c0038127085a 0x77407a80d9025a))))) (q (q (q (q (w 0x234057825d0192 0x43c0dc82cc821f 0x23607a825d011a 0x1aaa087c4410da9) (w 0x3041a880830b1a 0x184043842d021e 0x85400380a70e62 0x364096800f0026)) (q (w 0x224c185807480c3 0x1ccc39586d50242 0x1aac2a1854108a2 0x5841e182a7006e) (w 0x176c34b85fb0072 0x12240b484e30a6a 0x61c21681dd025a 0x11042fd403787f2))) (q (q (w 0x18407180370372 0x3d406480af011a 0x3c00380d904ba 0xe60de82cc806f) (w 0x1c030c4e90c6d 0x6ec0688a2c80eb 0x1c03a84e9022a 0x4c03b80d9025a)) (q (w 0x23607e81dd006e 0x23401b80b9000d 0x29e274866e811b 0xde0468037000e) (w 0x4c38381ff00b1 0x11043824037806e 0xda02cc007006e 0xde02c800709be)))) (q (q (q (w 0x3c04081090e15 0x2c416780da801f 0x16610e800104d6 0xdc00384e3001d) (w 0x3e003803709d2 0x1ac201bc013095a 0x16140f2408186ca 0x4c0078088811b)) (q (w 0x2408f84b48113 0x14fa004c16d0966 0xc2c057c93b0a36 0xd4416680c18372) (w 0x1ac2068c8f7000e 0xe3c1f08273023e 0x97400480d10966 0x3c009816d0192))) (q (q (w 0x28a43334009806e 0x1c16681c5008e 0x32401b807507fa 0x22ca023c00901b2) (w 0x8c1d284770326 0x1dec22483370346 0x16ec2da85450a12 0x80409480f10047)) (q (w 0x17b42e988f70072 0x1d41fe80470cca 0x36401b80091072 0x260648797000e) (w 0x20c31d81b9015d 0x1c2fd830b06a2 0x24339808b0daa 0x2600780130192)))))) (q (q (q (q (q (w 0x5b40b5802f05a5 0x1faa017c00f0026 0xc5401580551302 0x1e403984510d56) (w 0x18ec09480c901e2 0x1c2c38387310bf6 0xbc3398013000e 0x18ea01bc0d90012)) (q (w 0x17ea01cc009005e 0x8c14940478116 0x11c18b80f100f2 0xe41fe81bb0252) (w 0x2c24480370192 0xb2c01786730bb6 0x4c00380d90012 0x26007815d001e))) (q (q (w 0x8543828731010d 0x8e12e80890026 0x8c00484e3000d 0x8c22085f88047) (w 0x1c26f8009000e 0xec4c140238012 0xbe011800f0026 0x32c05e81e90395)) (q (w 0x6e40ce85430a4a 0x4c00788e10252 0x1c1a980f101b2 0xbc03c800903c2) (w 0x2400383c90046 0x2472003c00f02ba 0x1a24383820504be 0x1a004c00701a6)))) (q (q (q (w 0x4f42fb400f899a 0xb2c06c8489004e 0x97431b8009001e 0x1c06986890e0a) (w 0x1b441d4828e801f 0x26004800f0e0a 0x1cac50381270095 0x98c0dc89e50a82)) (q (w 0x18dc043832f0bee 0x1c06982cb0e0a 0x2406c825d0912 0x281c093828e801f) (w 0x98c0dc85410e56 0x1b4419787310bee 0x1c00787050c6e 0x2406c825d0912))) (q (q (w 0x3e26980068013 0x81425340138012 0x1c1c0b382888047 0x24429800f0d12) (w 0x1c00484c9000e 0xbe2648006804f 0x1a2438381ed094d 0x1324009800710a6)) (q (w 0x126a01bc009000e 0x1c542da8077067a 0x11ec04981bd054e 0x4c0038009091a) (w 0x132401b802701b2 0x263378009000e 0x2438381670e3d 0x4e00380d30d12))))) (q (q (q (q (w 0x3e0078007099a 0x4c0e7840d0e0d 0x2400388530d12 0xa640fd4013801e) (w 0x4a004c009001e 0x135c004c009005e 0x8bc144400f800e 0x1c0698307040a)) (q (w 0x9e007870b0027 0x9a01bc2050491 0x24265800f06c2 0x1c6c3194027800e) (w 0x14d407540398912 0x10b436980830072 0x1c2c00380d3060e 0x18e40c380d9024a))) (q (q (w 0x9c12e81dd0012 0xe60078194804f 0x1c0698307004e 0xc1c38584b90e16) (w 0x1c265800701a6 0x3c1b040278012 0x8c1834027804e 0x2400384d701a6)) (q (w 0x8c01686e08047 0x135c38582290126 0x3643698639000e 0x8e01386a90012) (w 0x1c2c01183b504b9 0x132c00380d3060e 0x3e2011c009000e 0xe4385404b840a)))) (q (q (q (w 0x1c06983070046 0x2426580068047 0xb448c40238046 0xfec31382bb0c5a) (w 0x9c00480d90026 0x974007863b0046 0xb4007828e805b 0x1c00484cb0046)) (q (w 0x134047402d8352 0xb401180090026 0xfec48e4013801e 0x8c00780270d56) (w 0x9e00380d3060e 0x9c0098807011d 0xa3c011800f005a 0x9a009c023001e))) (q (q (w 0x24c18d8063028e 0x4c12e83fb0942 0x61c0928023001e 0x2406c802d07f2) (w 0x3e00480070996 0x892009c1bd04f9 0x1344007402384d6 0x202004c0070012)) (q (w 0x135c31b400f86f2 0x34c1834027800e 0x4440048424805b 0x15626880068073) (w 0x1112031c0090319 0x1a341938009013a 0x1324031800710a6 0x1c031802d000e))))))) (q (q (q (q (q (q (w 0x1d6268868880e7 0xe601c800710a6 0x18da03bc1850ce5 0x31c055408180aa) (w 0x15403b8129056a 0x142403d831100e6 0x3641fe85670b76 0x1c2468081038a)) (q (w 0xb4203bc0390126 0x1ec188807708f6 0xff42b385b50e4a 0x1c2468081038a) (w 0xbc06c80390126 0x1de0b5828c8073 0xe40398055039d 0x1cc2cd80068073))) (q (q (w 0xdf410740398072 0xa202ac94d01c2 0x8740218431017e 0xb8c01d837b01e6) (w 0x232014c0390012 0x1fc00982b5003a 0x123400483111286 0x36409483fd000e)) (q (w 0x760e7866e8027 0xa600384c90051 0x4c1b480490cb5 0x16d442986770d1a) (w 0x70c19885bb0a12 0xc341888073091a 0x2041fe80070052 0xe400481f501b2)))) (q (q (q (w 0x2402a4013805e 0x1c429868d06d2 0xe400981050052 0x922009c0070992) (w 0x1c00483ab0076 0xe4039801303ae 0x4c03183068027 0x522009c00710a6)) (q (w 0x132c38240298076 0x1c2668012805f 0x1c26b87048073 0x3dc18340438026) (w 0x126004800710a6 0x1c4298047060d 0xb32023c0090072 0xc1c0048047095a))) (q (q (w 0x20c060800710a6 0x574038804906a2 0x4c01380090086 0x9e009800709a6) (w 0x10e00384d30025 0x1c1c00384d70025 0xdcc1ff40398072 0x10c0168009071e)) (q (w 0x230403b4047800e 0x1c1a023c16d008e 0x11c01c404989ae 0x10c0048007005a) (w 0x4c26b86d08013 0x1e0138009000e 0x974004c4dd0cdd 0x138432d40138ce6))))) (q (q (q (q (w 0xe63a48006804f 0x1a021c40f000d 0x90c0034047848e 0x18e1e6800680ab) (w 0x1a039c3c7000d 0xf3c00340778876 0x20e12580068103 0x1a043c133000d)) (q (w 0xf2c00340898272 0x23621a80068117 0x1a047c3d9000d 0x216c003409d910a) (w 0x2be3a380068157 0x1a05ec24d000d 0x94400340bf941a 0x31e15780068183))) (q (q (w 0x1a064c98d000d 0x86c00340cb8822 0x366209800681a3 0x1a06dc757000d) (w 0x105400340b38166 0x38e4cf800681c3 0x1a061c0c3000d 0x84c00340eb88ba)) (q (w 0x3d615b800681e3 0x1a07cc131000d 0x16f400340fd8982 0x43e16c80068213) (w 0x1a08ac137000d 0x1d5400340d781ae 0x49627d80068243 0x1a020c041000d)))) (q (q (q (w 0x94c003407d80fa 0x4a616f8006824f 0x1a095c355000d 0x41c003412d878a) (w 0x4fc4b88120800f 0x250440640138026 0x48609188b6820f 0x41e4a081070c6d)) (q (w 0x4be2fc80650d15 0xc03ec07d00e1 0x18dc1e1866e8263 0x23414641338d4e) (w 0x3c416380ae826f 0x4f607e84588273 0x4f4040808f12a9 0x51e2688706828b))) (q (q (w 0xb1c08441498992 0x524017870a829b 0x43c07e8004829f 0x2344aa40fd827e) (w 0x54e2ea815180ee 0x33a0acc14f09a6 0x48c0d340cf86ee 0x1c1415680190042)) (q (w 0xed4354825d1242 0x18e406981ad0272 0xb2c0a782cd02b2 0x34e03b81368033) (w 0x1ca09bc2c70186 0x99c0b980bd01fe 0xb8c1cf40ff8032 0x32414d80170132)))))) (q (q (q (q (q (w 0x32c177828d0946 0x3fc26e81668197 0x1e1c09040ff80ca 0x3c435587071066) (w 0x56631d81bd0016 0x41c35585530241 0xc140ac80cb024e 0x5cc07f863b0dc6)) (q (w 0x65c00c80b904ce 0x4c0de89b30016 0x10fc03740b9828a 0x4c03281450172) (w 0x2e441385fa8173 0x3fe0a6813c8173 0x1ae294853300d5 0x1c14090842f030e))) (q (q (w 0x65c07886a9012a 0x18e409181df0372 0x2540358120827b 0x1c1406581870d52) (w 0x99c0b9813d0842 0x3fc0ef812313c2 0x18e42fc812f0372 0x4c0cb80b90e16)) (q (w 0x30c05340b98032 0x30a065c0b902a2 0x32c12e82c7015e 0x4ca061c0b902a6) (w 0x3c406780cb89d2 0x640b98954819f 0x65c15680cf00ee 0x33e05c82cd0186)))) (q (q (q (w 0x1bc0e980210269 0x1dc14640218596 0x3c60b985d504ce 0x33c09c80950095) (w 0x19401082ad01e2 0x2e416680c3032e 0x12200cc2cb0032 0x2cc00c40218882)) (q (w 0x66a025c2e10033 0x23c444409583d2 0x42c07340818102 0x12c00c82c70146) (w 0xd400c404b829e 0x89405e805f00b6 0xc7c133811102e6 0xd60a780190096))) (q (q (w 0x10fc025c53d00dd 0x4c21f806f137e 0x3f4009c035028a 0xb1c06984b0806b) (w 0xb5c086405f8026 0xd7a02fc01900be 0x642047c05f09d2 0x10741c880e500a2)) (q (w 0x4a01ac2c7006a 0x2fc22c40a3826e 0x28c0478327063e 0x6b2047c0130032) (w 0x1a2a02fc08f00be 0x17c01a80a389de 0xb1c003808f0e0a 0x31c3ae40138026))))) (q (q (q (q (w 0x198a009c0190026 0x81407584b506ca 0x62200cc2051296 0x25201ac06f04b6) (w 0x2342b5405f8226 0x2e6268812a811f 0x1afc25a894b011d 0x1dc2aa408f83da)) (q (w 0x10740b982da80ef 0x10740b98024817b 0xe8c1118000804b 0x1792000c35d03aa) (w 0x5c205fc9210fca 0x11401480df013e 0xe34052402986de 0x52426f8045883a))) (q (q (w 0xa941598080813f 0xb9c02b825500ba 0x13c3718385071a 0x34402a82bf0282) (w 0x3da027c7070016 0x14bc02786ab0242 0x8042d985bb0af6 0x18ec0ec80f31112)) (q (w 0x99c171870702e6 0x52405f879913ea 0x1b542fd83110ce6 0x17a027c013013e) (w 0x16ec2a2826300da 0x1c1c31d81d90402 0x4c36a83110282 0x27c33985fb009e)))) (q (q (q (w 0x13e0a480130f32 0xe8202ac4ed0489 0x4c027838709ba 0x15e0c7844c809f) (w 0x872018c3290061 0x15e081803b00ae 0x7ac0e4845500b1 0x1c1c184821080b3)) (q (w 0x4c02b84df0daa 0x19ca02bc101009e 0x137c02d40098012 0x1b402d405d85c2) (w 0x18ec38381d905c2 0x524004805d0daa 0x13c009879900ae 0x9e01386728013))) (q (q (w 0x41429e80130069 0x13c004802700aa 0x9c47a804a806b 0x1162004c009006a) (w 0x137c1c3402781ea 0xd600481fd0026 0x13ac00981f10d21 0x4c004803503f6)) (q (w 0x7ea01ac009065a 0x2400984df09ba 0x52c0c387068097 0xac056851f0a0a) (w 0x71401386ab080e 0x18ec1d8831100f6 0x12c36a83870bf6 0x9e01a80090026)))))))) (q (q (q (q (q (q (q (w 0x1a5201ac0e308b1 0xd4013404b83ce 0x3e447840098012 0x344087807301b2) (w 0x2344b981c8804f 0x344002808300e6 0x4fc0048205004e 0x3c06a849a809f)) (q (w 0x3ac25a800b068a 0x20e402781070032 0x4c3cc8037040a 0x3e00480bf059a) (w 0x6600484d30171 0x13e009833f0d61 0x29c00583890545 0xb34027835100c2))) (q (q (w 0x10740b9800f01c2 0xa32027c0090032 0x640b9804f04ce 0x2200cc00901c2) (w 0x32c047404f855a 0xb340078019009e 0x7e4348400f8012 0x1ba00cc0130012)) (q (w 0x64013804f83ba 0x2400d800f0cb6 0x13c25740558026 0x16d439289d1068a) (w 0x15413783a104f6 0xc4400581190032 0xb3400781d70cb6 0x4c3cc80090036)))) (q (q (q (w 0x6e0098690801f 0x13e00981ed0d21 0x13b401e40558012 0x2402a800f0646) (w 0x196c2768014807b 0x13b4036862480af 0x41c00a801303ae 0x2401e802700ae)) (q (w 0x5600980550f32 0x2d400081730cc5 0x38432d84ed10a6 0xca400082c8804f) (w 0x77403784ed10a6 0x240098019004e 0x600a8055001e 0x3e32d84ed02ed))) (q (q (w 0xc2431281bb0355 0x540eb879909da 0x41c00980550016 0x13ac03740018002) (w 0x41b484b503a6 0x4c004800f0742 0x1dc012400f80aa 0x6632d84ed10a6)) (q (w 0x1bc42980770179 0x3c00c81dd0002 0x60048055002a 0x6000813b0011) (w 0x6c0f580dd03d1 0x4bc40085790a8a 0xa5c36985f90616 0x412e80130286))))) (q (q (q (q (w 0x20c08a808a8013 0x560008704801f 0x2400a84cb0089 0x1a2a004c0010e16) (w 0x4170801589ce 0x6600480010e16 0xb0c050803f00d1 0x2ec0298051031e)) (q (w 0x4c019844d0222 0x1c2c00782850652 0x4004801901a2 0x6600086e0801f) (w 0x10bc233808500b1 0x50422c84950e0a 0x48c00c82f3099a 0x4369825d0c72))) (q (q (w 0x5600080150026 0x22a00cc1110061 0x640508083002e 0xcc07480d10026) (w 0x4385800f002a 0x438582850012 0x3e00089e88013 0xdec08480291255)) (q (w 0x3c171803b06da 0x1d3200ac0010026 0x50c385801504f2 0x1b4c187825d052e) (w 0x1aa42fc802b0026 0xb8400086390012 0x56000870b050a 0xa5c187802b132d)))) (q (q (q (w 0x4c36985f90286 0x431c81230d52 0x3c080401983be 0x6c017805a8037) (w 0x97400a80090032 0xa1400780010e16 0x13c004c0010e16 0x3c351868a801f)) (q (w 0xd7405740158002 0x24aa00cc4b3096a 0x1dc0b9841d03aa 0x2400a800f035a) (w 0x22422c40098002 0x17e2007c0090a2e 0x3c345809b006a 0x2400980010da6))) (q (q (w 0x5f40e640018166 0x4b400240098162 0x3e0f5891a800b 0x4e38a85b50401) (w 0x80200ac4df13c1 0x6f431d83f10be2 0x17ec339871308f2 0x407780150e16)) (q (w 0x25a00dc0010152 0x16ec29787070566 0x18ec1f881bb0402 0x11e433986e305fa) (w 0x5600080150e16 0x127a00dc01b0096 0xba00dc01b0086 0xafc08e40258992)))))) (q (q (q (q (q (w 0x4400b827100c6 0x11c07780c90132 0x4600d82ef058e 0x1f62002c0d70009) (w 0x10741bf838d02fa 0x6c0128001058e 0x18dc1f88318802f 0x3bc368801d0bee)) (q (w 0x7626e8001002e 0x9e134842f0319 0xa6369825d0dc2 0x1c1401481b90c71) (w 0x97436981e106ae 0x6c077801d0bf2 0x109200bc283002e 0x3bc00ec11100b6))) (q (q (w 0x72017c01b0053 0x3bc00b80250036 0x5c0a3870a802f 0x15141318004803b) (w 0x126c444863b0b76 0x1b8c008830506ce 0x6c07782c702ae 0x19cc0de8479091e)) (q (w 0x1c1c1f4801d0bf6 0x1600080170e16 0x151431d82630319 0x1436a85670b76) (w 0x19cc0de870707d2 0x1c2c247801b01de 0xa0c00080170bf6 0x6c1b0801d005e)))) (q (q (q (w 0x460f68018800b 0x12d425983650139 0xbac0024017840a 0x3ec01140058002) (w 0x6e17680008033 0x7626b84d30e09 0x312011c1f30e09 0x7740dd831308ee)) (q (w 0x18dc353844b08fe 0xab4002837f0cde 0x4011801d002e 0x2ba011c4e90e0a) (w 0x7b435f84b5023e 0x5600e8023002a 0x1c1a00ec0cd0e0d 0x98a011c015006e))) (q (q (w 0x8c337847f0026 0x24c1cd83f1003a 0x4e0008005002a 0x7633981210d55) (w 0x1324268812b0e0d 0xe1400d4023802a 0x199c002865f083a 0x2fc1f8849b0b66)) (q (w 0x142cf848f0c6e 0x6e000802300ce 0xdfc22583330bdd 0x98c14e85e908ee) (w 0xfc424d85bb0a8a 0x96000859f091e 0x1e415580ed0129 0x9435385f7005f))))) (q (q (q (q (w 0x142400d800f03c2 0xfc405f849b0b76 0x8c2cf848f0c6e 0x40338005002a) (w 0x2dc060400f89ba 0x19cc03b80ab0baa 0x400a8267000a 0x3c00986368037)) (q (w 0x1aac017863a8027 0x9600282ad01ee 0x94047801d0c75 0x126c2dd85090a5e) (w 0x11fc0de801307d2 0x167c00780930036 0x8c2478015000a 0x5401180290002))) (q (q (w 0x6da009c705001f 0x3c00a80130022 0x77c217806a8023 0x1c2c09081870246) (w 0x14354803701ee 0x63200dc6390372 0x18e400d801d809a 0x1aa412e85f90026)) (q (w 0xa400a8005001e 0x84007c0150022 0x3c15680208023 0x4409980168027) (w 0x135c00980050bee 0x4e147800e8023 0x1435384cb0a05 0x5e008818c802b)))) (q (q (q (w 0x10438381df132d 0x4c368830f00fe 0x6e401580170246 0x3c03886370bee) (w 0x132c009c0150022 0x1b540cf85c88037 0x48c2948715051e 0x1c431d81b90242)) (q (w 0x32010c001001e 0x1dc0f687bf01d6 0x6c0108037009a 0x4c007801100e2) (w 0x24a006c017002a 0x44009800d0996 0x13341758048801b 0x4007800d07f6))) (q (q (w 0xdfc004841c801b 0x260f48001001a 0x1c1a008c441001d 0x1c42fb86d10082) (w 0x9b431d4013801e 0x140a00ac00d0022 0xe9200bc0050022 0x1b8c15c802b0e86)) (q (w 0x6e00087070bf6 0x6c15683c30599 0x440778071002e 0x5400784a105e2) (w 0xa2c0bf816e8023 0x6420e837f0722 0x400680110012 0x461ab81748013))))))) (q (q (q (q (q (w 0xbc407788f70016 0x18bc12b83fb0942 0x18b424580050c4e 0x1c40068009051e) (w 0x12c200ac001001e 0x18ac00bc32b011a 0x5431d8077083a 0x34250800904ce)) (q (w 0xd5c0134015801e 0x17a434f89170d3a 0xfec14780050d4e 0x1c407781e10012) (w 0x742f74019801e 0x5400483fb0dbe 0x64007807101de 0x2284491856e8037))) (q (q (w 0x7436840218002 0xbc4004828f0042 0x1c407780150942 0x7600d8019001e) (w 0x95c00e80110bd9 0x2c24280190036 0x241fd828f11ee 0x128417880ef00e2)) (q (w 0x2e000800f001a 0x1dc20e80170519 0x2413380050d56 0x2c007800d0942) (w 0x1341568910800b 0x2c0498013000a 0xfec147849f002a 0x3c03880ef0012)))) (q (q (q (w 0x1d401640058506 0x1a22004c853000a 0x140b2400b800a 0x1a2c1918198801b) (w 0x14006800b0006 0xad408b828c801f 0xda425881d3011a 0x1374346812500ee)) (q (w 0x179c32d800f0246 0xc345800b07d2 0x40028625001a 0x54c0cc400f8122) (w 0x34001868b0016 0x2343a74011800a 0x1a3403b82671012 0x1ec2da87250582))) (q (q (w 0x75c188847d0ace 0x24006800f0022 0x2c1f4848f0bce 0x400280030d16) (w 0x14001868b0386 0x1f4097825c8007 0xa006c0050006 0xa007c00d09da)) (q (w 0x1945134011803e 0x3c00680030126 0x139c001400d8022 0xe40d7800c801f) (w 0x49c0944011801a 0x25c42778087058e 0xc006800f0022 0x340aa82cc801b))))) (q (q (q (w 0x3c1c340038006 0x114002800d0006 0x36c09840038012 0x2a004c0050006) (w 0x1c14005c4e909da 0x2c051400d8012 0x2e002800d0012 0x1374006c00506bd)) (q (w 0xb1c00380050d1a 0x13ac00640078016 0xe00180db000e 0x139400180090e09) (w 0xc004870b0d16 0x2c0a94003800a 0x46c00040038006 0x74400183428003))) (w 0x2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h64 h84 h89 h91 h92 h93 h95 h105 h107 h120 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1540,Z2664,Z3961⟩,⟨Z457,(R u37 (R Z1888 u5 5) 37),(R u57 Z2951 57),(R Z4071 u107 107)⟩,⟨Z795,Z2231,Z3331,Z4160⟩,⟨Z1182,Z2380,Z3722,Z1182⟩⟩,⟨⟨Z141,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2753,(R Z3980 u84 84)⟩,⟨(R Z491 u73 73),(R u101 Z1939 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4107⟩,⟨Z868,Z2263,Z3437,Z868⟩,⟨Z1311,Z2474,Z3791,Z1311⟩⟩,⟨⟨Z288,Z1749,Z2799,Z4002⟩,⟨(R u93 Z635 93),Z2052,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4128⟩,⟨(R u91 (R u83 Z961 83) 91),(R u101 Z2317 101),Z3568,(R u91 (R u83 Z961 83) 91)⟩,⟨Z1412,Z2566,Z3874,Z1412⟩⟩,⟨⟨(R u71 Z366 71),Z1818,Z2875,Z4023⟩,⟨(R u7 Z713 7),Z2154,(R u64 Z3277 64),(R Z4144 u107 107)⟩,⟨Z1102,Z2361,Z3654,Z1102⟩,⟨Z1519,Z2648,(R Z3940 u84 84),Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1544,Z2675,Z3968⟩,⟨Z479,(R u101 Z1895 101),(R u57 Z2955 57),(R Z4075 u120 120)⟩,⟨Z799,Z2235,Z3339,(R Z4164 u120 120)⟩,⟨Z1197,Z2388,Z3760,Z1197⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1672 1) 37),Z2764,(R Z3988 u84 84)⟩,⟨(R Z568 u11 11),(R u37 (R u7 Z1971 7) 37),Z3158,Z4111⟩,⟨Z879,Z2267,Z3509,Z879⟩,⟨(R (R Z1335 u89 89) u92 92),(R Z2486 u128 128),Z3828,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u7 Z306 7),Z1753,(R Z2805 u120 120),Z4008⟩,⟨Z670,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R u64 Z3265 64),(R Z4132 u107 107)⟩,⟨(R Z994 u19 19),Z2335,Z3610,(R Z994 u19 19)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R (R Z2589 u113 113) u122 122),Z3881,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨Z386,Z1842,(R u57 Z2916 57),Z4027⟩,⟨(R u71 Z746 71),(R (R Z2193 u11 11) u41 41),(R u64 Z3281 64),Z4148⟩,⟨Z1107,Z2367,Z3665,Z1107⟩,⟨(R u93 Z1528 93),Z2652,Z3948,(R u93 Z1528 93)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1563,(R (R Z2695 u84 84) u120 120),(R Z3972 u107 107)⟩,⟨Z483,(R u37 Z1910 37),(R u57 Z3002 57),(R Z4087 u107 107)⟩,⟨Z803,Z2239,Z3375,Z803⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z2430 u107 107),Z3776,(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨Z182,Z1724,Z2769,(R Z3992 u84 84)⟩,⟨Z572,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4115⟩,⟨Z897,(R Z2271 u107 107),Z3524,Z897⟩,⟨(R (R Z1339 u89 89) u122 122),(R u57 Z2497 57),Z3854,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1760 u97 97),Z2813,Z4012⟩,⟨Z682,(R Z2140 u41 41),(R u64 Z3269 64),(R Z4136 u120 120)⟩,⟨(R (R Z1049 u5 5) u29 29),Z2342,Z3620,(R (R Z1049 u5 5) u29 29)⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z2615,Z3909,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨Z444,Z1866,(R u57 Z2922 57),Z4031⟩,⟨Z771,Z2223,Z3317,Z4152⟩,⟨Z1128,Z2371,Z3708,Z1128⟩,⟨(R u93 Z1532 93),Z2656,Z3953,(R u93 Z1532 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 Z1616 64),(R u101 Z2729 101),(R Z3976 u120 120)⟩,⟨(R Z487 u73 73),(R u101 Z1933 101),Z3052,Z4101⟩,⟨(R u65 Z843 65),Z2243,Z3432,(R u65 Z843 65)⟩,⟨Z1300,Z2457,Z3783,Z1300⟩⟩,⟨⟨Z267,Z1729,Z2788,(R Z3996 u84 84)⟩,⟨Z583,Z2028,(R (R Z3209 u122 122) u125 125),(R Z4124 u120 120)⟩,⟨Z910,(R u101 Z2304 101),Z3534,Z910⟩,⟨Z1408,Z2562,Z3862,Z1408⟩⟩,⟨⟨Z334,Z1787,Z2850,Z4016⟩,⟨Z700,(R u105 Z2145 105),(R u64 Z3273 64),(R Z4140 u107 107)⟩,⟨(R u93 Z1060 93),Z2349,Z3644,(R u93 Z1060 93)⟩,⟨Z1513,Z2626,(R Z3931 u120 120),Z1513⟩⟩,⟨⟨Z452,Z1870,(R u57 Z2947 57),Z4067⟩,⟨Z788,Z2227,Z3322,Z4156⟩,⟨(R u71 Z1165 71),Z2375,Z3715,(R u71 Z1165 71)⟩,⟨(R u93 Z1536 93),Z2660,Z3957,(R u93 Z1536 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1541,Z2665,Z3962⟩,⟨Z459,(R u101 Z1889 101),(R u57 Z2952 57),Z4072⟩,⟨Z796,Z2232,Z3333,Z4161⟩,⟨Z1193,Z2381,Z3746,Z1193⟩⟩,⟨⟨Z155,(R (R Z1656 u95 95) u128 128),Z2754,(R Z3981 u84 84)⟩,⟨(R u91 (R u75 Z525 75) 91),(R u101 Z1940 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4108⟩,⟨Z875,Z2264,Z3439,Z875⟩,⟨Z1312,(R Z2482 u128 128),Z3820,Z1312⟩⟩,⟨⟨Z290,Z1750,(R Z2801 u120 120),Z4003⟩,⟨(R (R Z647 u69 69) u73 73),Z2055,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z4129⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R u105 (R u101 Z2320 101) 105),Z3569,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨Z1413,Z2567,Z3875,Z1413⟩⟩,⟨⟨(R u71 Z368 71),Z1822,Z2882,Z4024⟩,⟨(R u75 (R u71 Z736 71) 75),Z2156,(R u64 Z3278 64),(R Z4145 u107 107)⟩,⟨Z1103,Z2362,Z3656,Z1103⟩,⟨Z1520,Z2649,Z3941,Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1545,Z2676,Z3969⟩,⟨Z480,(R u101 Z1901 101),(R u57 Z2956 57),Z4076⟩,⟨Z800,Z2236,Z3341,Z4165⟩,⟨Z1200,Z2389,Z3763,Z1200⟩⟩,⟨⟨Z161,(R u37 (R u1 Z1678 1) 37),Z2765,(R Z3989 u84 84)⟩,⟨(R Z569 u11 11),(R u37 (R u7 Z1973 7) 37),(R u64 Z3174 64),Z4112⟩,⟨Z880,Z2268,Z3512,Z880⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2487 u128 128),Z3829,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z1754,Z2806,(R Z4009 u107 107)⟩,⟨Z675,Z2117,(R u64 Z3266 64),Z4133⟩,⟨(R Z995 u19 19),Z2336,Z3613,(R Z995 u19 19)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R (R Z2591 u113 113) u122 122),Z3897,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨Z440,Z1843,(R u57 Z2918 57),Z4028⟩,⟨(R u75 (R u71 Z749 71) 75),(R (R Z2194 u11 11) u41 41),(R u64 Z3282 64),(R Z4149 u120 120)⟩,⟨Z1109,Z2368,Z3666,Z1109⟩,⟨(R u93 Z1529 93),Z2653,Z3949,(R u93 Z1529 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1579 u27 27) u29 29),(R (R Z2696 u84 84) u120 120),Z3973⟩,⟨Z484,(R u37 Z1911 37),(R u57 Z3010 57),Z4091⟩,⟨Z804,Z2240,Z3384,Z804⟩,⟨(R u57 Z1244 57),(R Z2434 u107 107),Z3778,(R u57 Z1244 57)⟩⟩,⟨⟨Z185,Z1726,Z2771,(R Z3993 u84 84)⟩,⟨(R u75 Z573 75),(R u101 (R u71 Z1999 71) 101),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4116 u107 107)⟩,⟨Z899,(R Z2273 u107 107),Z3528,Z899⟩,⟨Z1405,(R u57 Z2499 57),Z3858,Z1405⟩⟩,⟨⟨(R u71 Z321 71),(R Z1763 u97 97),Z2832,(R Z4013 u120 120)⟩,⟨Z685,(R Z2141 u41 41),(R u64 Z3270 64),Z4137⟩,⟨(R u93 Z1051 93),Z2345,Z3632,(R u93 Z1051 93)⟩,⟨Z1500,(R Z2616 u19 19),Z3921,Z1500⟩⟩,⟨⟨Z446,Z1867,(R u57 Z2923 57),Z4032⟩,⟨Z777,Z2224,Z3318,Z4153⟩,⟨Z1129,Z2372,Z3710,Z1129⟩,⟨(R u93 Z1533 93),Z2657,Z3954,(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨Z87,Z1627,(R u101 Z2736 101),Z3977⟩,⟨(R Z488 u73 73),(R u101 Z1934 101),Z3076,Z4103⟩,⟨(R u83 (R u65 Z849 65) 83),Z2260,Z3433,(R u83 (R u65 Z849 65) 83)⟩,⟨Z1305,Z2462,Z3784,Z1305⟩⟩,⟨⟨(R Z269 u5 5),Z1732,Z2796,(R Z3997 u84 84)⟩,⟨(R Z598 u92 92),Z2029,Z3211,(R Z4125 u120 120)⟩,⟨(R Z913 u84 84),(R u105 (R u101 Z2307 101) 105),Z3563,(R Z913 u84 84)⟩,⟨Z1409,Z2563,Z3864,Z1409⟩⟩,⟨⟨(R u7 Z341 7),Z1788,(R Z2855 u120 120),Z4019⟩,⟨Z701,(R u105 Z2147 105),(R u64 Z3274 64),(R Z4141 u107 107)⟩,⟨(R Z1072 u69 69),Z2353,Z3645,(R Z1072 u69 69)⟩,⟨Z1514,(R u83 Z2627 83),Z3935,Z1514⟩⟩,⟨⟨Z453,(R u37 Z1873 37),(R u57 Z2948 57),Z4068⟩,⟨Z790,Z2228,Z3324,Z4157⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2376,Z3716,(R u83 (R u71 Z1167 71) 83)⟩,⟨Z1537,Z2661,Z3958,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1542,Z2666,Z3965⟩,⟨Z477,(R u101 Z1891 101),(R u57 Z2953 57),Z4073⟩,⟨Z797,Z2233,Z3335,(R Z4162 u120 120)⟩,⟨Z1194,Z2382,Z3756,Z1194⟩⟩,⟨⟨Z157,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2757,(R Z3984 u84 84)⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z1957,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4109⟩,⟨Z877,Z2265,Z3456,Z877⟩,⟨Z1313,(R Z2484 u128 128),Z3823,Z1313⟩⟩,⟨⟨Z293,Z1751,(R Z2802 u120 120),Z4005⟩,⟨Z652,(R Z2060 u120 120),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z4130⟩,⟨(R Z992 u19 19),Z2329,Z3570,(R Z992 u19 19)⟩,⟨Z1414,Z2580,Z3876,Z1414⟩⟩,⟨⟨(R u71 Z369 71),Z1828,(R u57 Z2914 57),Z4025⟩,⟨(R u71 Z740 71),(R Z2169 u122 122),(R u64 Z3279 64),(R Z4146 u107 107)⟩,⟨Z1105,Z2365,Z3661,Z1105⟩,⟨(R Z1524 u29 29),Z2650,Z3942,(R Z1524 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1546,Z2681,Z3970⟩,⟨Z481,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z3000 57),Z4077⟩,⟨Z801,Z2237,Z3352,Z4166⟩,⟨Z1210,Z2411,Z3764,Z1210⟩⟩,⟨⟨Z163,Z1712,Z2766,(R Z3990 u84 84)⟩,⟨(R Z570 u11 11),(R u37 (R u7 Z1974 7) 37),Z3183,Z4113⟩,⟨Z882,Z2269,Z3514,Z882⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R u57 Z2490 57),Z3830,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z1755,Z2807,Z4010⟩,⟨Z679,(R Z2138 u41 41),(R u64 Z3267 64),Z4134⟩,⟨Z996,Z2339,Z3615,Z996⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R Z2592 u113 113) u122 122),Z3901,(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩,⟨⟨Z441,Z1844,(R u57 Z2919 57),Z4029⟩,⟨Z758,(R Z2195 u11 11),(R u64 Z3283 64),Z4150⟩,⟨Z1123,Z2369,Z3691,Z1123⟩,⟨(R u93 Z1530 93),Z2654,Z3951,(R u93 Z1530 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1606,(R (R Z2698 u84 84) u120 120),Z3974⟩,⟨Z485,(R u37 Z1913 37),(R u57 Z3011 57),(R Z4095 u120 120)⟩,⟨Z811,Z2241,Z3385,Z811⟩,⟨(R u57 Z1245 57),Z2435,Z3780,(R u57 Z1245 57)⟩⟩,⟨⟨Z261,Z1727,Z2784,(R Z3994 u84 84)⟩,⟨(R u75 Z576 75),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4119⟩,⟨Z907,Z2276,Z3530,Z907⟩,⟨Z1406,(R u57 Z2503 57),Z3859,Z1406⟩⟩,⟨⟨(R u71 Z330 71),Z1765,Z2843,Z4014⟩,⟨Z687,(R Z2142 u41 41),(R u64 Z3271 64),Z4138⟩,⟨(R u93 Z1054 93),Z2346,Z3635,(R u93 Z1054 93)⟩,⟨Z1511,(R Z2618 u19 19),(R Z3923 u107 107),Z1511⟩⟩,⟨⟨Z447,Z1868,(R u57 Z2925 57),Z4033⟩,⟨Z785,Z2225,Z3319,(R Z4154 u120 120)⟩,⟨(R u7 Z1143 7),Z2373,Z3712,(R u7 Z1143 7)⟩,⟨(R u93 Z1534 93),Z2658,Z3955,(R u93 Z1534 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1653 u92 92) u95 95),(R u101 Z2742 101),Z3978⟩,⟨(R Z489 u73 73),(R u101 Z1936 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4105⟩,⟨Z864,Z2261,Z3434,Z864⟩,⟨Z1309,Z2463,Z3786,Z1309⟩⟩,⟨⟨Z285,Z1734,Z2797,(R Z3998 u84 84)⟩,⟨Z599,Z2033,(R u64 Z3218 64),Z4126⟩,⟨(R u91 (R u83 Z954 83) 91),(R u101 Z2311 101),Z3564,(R u91 (R u83 Z954 83) 91)⟩,⟨Z1410,Z2564,Z3866,Z1410⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z1813 u67 67) u97 97) u107 107),(R Z2856 u120 120),Z4020⟩,⟨Z702,(R u105 Z2148 105),(R u64 Z3275 64),(R Z4142 u107 107)⟩,⟨Z1076,Z2358,Z3652,Z1076⟩,⟨Z1517,(R (R Z2641 u113 113) u123 123),Z3937,Z1517⟩⟩,⟨⟨Z455,(R u37 Z1879 37),(R u57 Z2949 57),Z4069⟩,⟨Z791,Z2229,Z3325,(R Z4158 u120 120)⟩,⟨(R u71 Z1171 71),Z2377,Z3718,(R u71 Z1171 71)⟩,⟨Z1538,Z2662,Z3959,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1543,Z2667,Z3966⟩,⟨Z478,(R u101 Z1892 101),(R u57 Z2954 57),Z4074⟩,⟨Z798,Z2234,Z3337,(R Z4163 u120 120)⟩,⟨Z1195,Z2383,Z3759,Z1195⟩⟩,⟨⟨Z158,(R u37 (R u1 Z1666 1) 37),Z2760,(R Z3987 u84 84)⟩,⟨Z546,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4110 u120 120)⟩,⟨Z878,Z2266,Z3458,Z878⟩,⟨Z1314,(R Z2485 u128 128),Z3826,Z1314⟩⟩,⟨⟨(R u7 Z305 7),Z1752,(R Z2803 u120 120),Z4006⟩,⟨Z668,(R u121 (R u105 Z2096 105) 121),(R (R (R Z3262 u95 95) u123 123) u128 128),Z4131⟩,⟨(R Z993 u19 19),Z2330,Z3601,(R Z993 u19 19)⟩,⟨(R u93 Z1481 93),(R (R Z2588 u113 113) u122 122),Z3877,(R u93 Z1481 93)⟩⟩,⟨⟨(R u71 Z370 71),Z1839,(R u57 Z2915 57),(R Z4026 u107 107)⟩,⟨(R u75 (R u71 Z742 71) 75),(R Z2191 u41 41),(R u64 Z3280 64),Z4147⟩,⟨Z1106,Z2366,Z3663,Z1106⟩,⟨(R u93 Z1527 93),Z2651,Z3945,(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1562,Z2687,Z3971⟩,⟨Z482,Z1905,(R u57 Z3001 57),Z4078⟩,⟨Z802,Z2238,Z3372,Z4167⟩,⟨Z1222,Z2418,Z3775,Z1222⟩⟩,⟨⟨Z178,Z1723,Z2768,(R (R Z3991 u84 84) u107 107)⟩,⟨(R Z571 u11 11),(R u101 (R u71 Z1988 71) 101),Z3204,Z4114⟩,⟨Z895,(R Z2270 u107 107),Z3515,Z895⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z2493 57),Z3832,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1758,Z2811,Z4011⟩,⟨Z680,(R Z2139 u41 41),(R u64 Z3268 64),Z4135⟩,⟨Z1023,Z2341,Z3616,Z1023⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2594,Z3903,(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩,⟨⟨Z443,Z1865,(R u57 Z2920 57),(R Z4030 u120 120)⟩,⟨Z770,(R (R Z2196 u11 11) u41 41),(R u64 Z3284 64),Z4151⟩,⟨Z1126,Z2370,Z3707,Z1126⟩,⟨(R u93 Z1531 93),Z2655,(R Z3952 u107 107),(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z1615 64),Z2700,Z3975⟩,⟨Z486,(R u101 Z1932 101),(R u57 Z3013 57),Z4099⟩,⟨(R u83 (R u65 Z840 65) 83),Z2242,Z3386,(R u83 (R u65 Z840 65) 83)⟩,⟨Z1288,(R u64 Z2438 64),Z3782,Z1288⟩⟩,⟨⟨Z264,Z1728,Z2786,(R (R Z3995 u84 84) u120 120)⟩,⟨(R u75 Z579 75),Z2011,(R (R Z3208 u125 125) u128 128),Z4120⟩,⟨Z909,(R u37 Z2278 37),Z3531,Z909⟩,⟨Z1407,Z2541,Z3861,Z1407⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1773,Z2847,Z4015⟩,⟨Z697,(R u105 Z2144 105),(R u64 Z3272 64),Z4139⟩,⟨(R u93 Z1058 93),Z2348,Z3641,(R u93 Z1058 93)⟩,⟨Z1512,(R Z2619 u19 19),Z3927,Z1512⟩⟩,⟨⟨Z451,Z1869,(R u57 Z2927 57),Z4065⟩,⟨Z787,Z2226,Z3321,Z4155⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2374,Z3713,(R u83 (R u71 Z1161 71) 83)⟩,⟨(R u93 Z1535 93),Z2659,(R Z3956 u120 120),(R u93 Z1535 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2748 u113 113) u125 125),Z3979⟩,⟨(R Z490 u73 73),(R u101 Z1937 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4106 u107 107)⟩,⟨Z866,Z2262,Z3436,Z866⟩,⟨Z1310,Z2468,Z3789,Z1310⟩⟩,⟨⟨Z287,Z1735,Z2798,Z3999⟩,⟨(R u93 Z628 93),Z2048,(R u64 Z3220 64),Z4127⟩,⟨(R u91 (R u83 Z958 83) 91),(R u105 (R u101 Z2313 101) 105),Z3566,(R u91 (R u83 Z958 83) 91)⟩,⟨Z1411,Z2565,Z3868,Z1411⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z1817 u67 67) u97 97) u107 107),Z2862,Z4022⟩,⟨Z704,(R u105 Z2152 105),(R u64 Z3276 64),(R (R Z4143 u107 107) u120 120)⟩,⟨Z1098,Z2359,Z3653,Z1098⟩,⟨Z1518,Z2647,Z3939,Z1518⟩⟩,⟨⟨Z456,(R u37 Z1880 37),(R u57 Z2950 57),Z4070⟩,⟨Z794,Z2230,Z3327,Z4159⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2378,Z3721,(R u83 (R u71 Z1174 71) 83)⟩,⟨Z1539,Z2663,(R Z3960 u84 84),Z1539⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
