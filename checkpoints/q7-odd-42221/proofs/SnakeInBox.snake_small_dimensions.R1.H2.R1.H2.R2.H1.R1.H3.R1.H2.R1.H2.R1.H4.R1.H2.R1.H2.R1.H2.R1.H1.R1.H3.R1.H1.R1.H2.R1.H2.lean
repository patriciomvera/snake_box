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
private def s2481618 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35738221977629) (lf 107598678076773038304280612) (lf 15301640199)) (node (lf 46731190509587) (lf 1026937276964839556) (lf 139104127590605) (lf 109963242962996)) (node (lf 18143888220177) (lf 8265082710607389065360) (lf 16980345020) (lf 16643981398)) (node (lf 90673421238059478307602444) (lf 1810525) (lf 3547567) (lf 90673421238059478307602444))) (node (node (lf 1122313) (lf 12684992669) (lf 16040927463) (lf 125354526933016)) (node (lf 99516339626117) (lf 119311039013063) (lf 16040927441) (lf 12885606464)) (node (lf 123705863938193) (lf 121510330671253) (lf 8523817025) (lf 139654620758136)) (node (lf 1433771) (lf 139103053766813) (lf 3424597) (lf 1433771))) (node (node (lf 95117487743109) (lf 1581121) (lf 136904835916005) (lf 126454307012636)) (node (lf 10268876937) (lf 1925339) (lf 1007667) (lf 13422477384)) (node (lf 55528894308389) (lf 66526426882073) (lf 3227913) (lf 55528894308389)) (node (lf 864788446912544912) (lf 1826911) (lf 3539301) (lf 864788446912544912))) (node (node (lf 1695919) (lf 55531042054213) (lf 59930565189677) (lf 16912449576)) (node (lf 121508719730843) (lf 778319) (lf 8523800663) (lf 16643981391)) (node (lf 1892527) (lf 136904298930377) (lf 3408169) (lf 1892527)) (node (lf 35737953542185) (lf 123710025212121) (lf 3219847) (lf 35737953542185)))) (node (node (node (lf 4630814725) (lf 33538661785629) (lf 130307766132933) (lf 85772107743256)) (node (lf 46731190542357) (lf 98531217821735768159698950) (lf 9298226494919463764140) (lf 12080300084)) (node (lf 35736342700049) (lf 51132995510293) (lf 8523735135) (lf 126458870415456)) (node (lf 103915460059301) (lf 68725987057749) (lf 3375433) (lf 103915460059301))) (node (node (lf 40134926016521) (lf 106115557138589) (lf 1908841) (lf 139648178307096)) (node (lf 810733705035423876) (lf 8560262138234951729288) (lf 130857723298000) (lf 136352327729216)) (node (lf 123708011454617) (lf 1540295949653041222) (lf 8389402689) (lf 123708011454617)) (node (lf 26941189365801) (lf 139103322218701) (lf 3359063) (lf 26941189365801))) (node (node (lf 112711552966797) (lf 106115557105825) (lf 136904835915977) (lf 11543085096)) (node (lf 1269787) (lf 7315628109) (lf 8121131093) (lf 136352864600136)) (node (lf 99517413499043) (lf 66526426865737) (lf 3244303) (lf 99517413499043)) (node (lf 31339638464533) (lf 53332690001951) (lf 3506535) (lf 31339638464533))) (node (node (lf 11879456909) (lf 97926090784102505085681668) (lf 15906726117) (lf 109962706092076)) (node (lf 8117414157133615939724) (lf 1827023) (lf 16712007896) (lf 17046683727)) (node (lf 10920940896786848227364) (lf 1117015867454554312) (lf 3457325) (lf 10920940896786848227364)) (node (lf 66524279119913) (lf 123710025179297) (lf 3473789) (lf 66524279119913)))) (node (node (node (lf 10000375941) (lf 11658900736126696652828) (lf 127558718357668) (lf 105563317338136)) (node (lf 46732801187861) (lf 1646665) (lf 17114718439) (lf 136351522422836)) (node (lf 123705863954589) (lf 12544308436063486509076) (lf 2089198) (lf 126459138850916)) (node (lf 130304812916909) (lf 68725718556701) (lf 3539273) (lf 130304812916909))) (node (node (lf 84122371432581) (lf 139101174472861) (lf 66527500755017) (lf 105563585773596)) (node (lf 1302681) (lf 745551) (lf 129757943038128) (lf 704579)) (node (lf 11476967587) (lf 48934106603593) (lf 3252619) (lf 11476967587)) (node (lf 35737416572945) (lf 121510330736797) (lf 3277149) (lf 35737416572945))) (node (node (lf 647199) (lf 106115489988768) (lf 16712016073) (lf 647208)) (node (lf 1286173) (lf 14832738501) (lf 8389566517) (lf 14228774996)) (node (lf 125906229502117) (lf 53332287234073) (lf 3473689) (lf 125906229502117)) (node (lf 93091568007182266614972436) (lf 140202833862815) (lf 3252619) (lf 93091568007182266614972436))) (node (node (lf 14027071633) (lf 125908377215173) (lf 130307900350637) (lf 11543429164)) (node (lf 10805829787) (lf 123709085556937) (lf 16712007896) (lf 125358553464916)) (node (lf 1400875) (lf 1794139) (lf 3473717) (lf 1400875)) (node (lf 66524816023577) (lf 1013431976714698912) (lf 10200743943) (lf 66524816023577)))) (node (node (node (lf 13221798021) (lf 16980123837) (lf 108203214782563847118798918) (lf 13892780056)) (node (lf 117108525703317) (lf 99135754527523827993837576) (lf 140203773485231) (lf 109964048269376)) (node (lf 88521223381137) (lf 14832804037) (lf 8523849849) (lf 136354877866086)) (node (lf 8707709976289488437388) (lf 139103322218715) (lf 3244369) (lf 8707709976289488437388))) (node (node (lf 109960827576452) (lf 139100905906333) (lf 66527500738601) (lf 116558702215196)) (node (lf 10330573028832560971784) (lf 1794253) (lf 958515) (lf 17046683715)) (node (lf 55528088969251) (lf 66526963769431) (lf 3482023) (lf 55528088969251)) (node (lf 106114751766673) (lf 8265136760400524181660) (lf 3391845) (lf 106114751766673))) (node (node (lf 1433745) (lf 581699) (lf 16040943787) (lf 15033172008)) (node (lf 88521223397517) (lf 14832738445) (lf 8523817079) (lf 15034081376)) (node (lf 1026915284114751620) (lf 136904298930389) (lf 3490077) (lf 1026915284114751620)) (node (lf 12617949348) (lf 1843297) (lf 3473785) (lf 12617949348))) (node (node (lf 15944596496403) (lf 117111747289221) (lf 15906676909) (lf 136350985551916)) (node (lf 14966579355) (lf 15101206729) (lf 68726792364093) (lf 139652204838996)) (node (lf 15772000427) (lf 14832853147) (lf 3277119) (lf 15772000427)) (node (lf 12617859226) (lf 7181475939) (lf 1695751) (lf 12617859226))))) (node (node (node (node (lf 1335429) (lf 68723839311925) (lf 107598382910851810972958756) (lf 16643981319)) (node (lf 46732801122323) (lf 1630279) (lf 139104127590573) (lf 12080242740)) (node (lf 35736342732825) (lf 1794261) (lf 139104060407996) (lf 16912449622)) (node (lf 97318390292645) (lf 53332555817045) (lf 3178821) (lf 97318390292645))) (node (node (lf 22541666164741) (lf 16980091053) (lf 15638257863) (lf 126454038577176)) (node (lf 117108525670533) (lf 8560262142083443769540) (lf 16040927409) (lf 123158187999296)) (node (lf 123708011454621) (lf 990910679573102740) (lf 8523620417) (lf 139654889193596)) (node (lf 16040452267) (lf 123709890928845) (lf 3473749) (lf 16040452267))) (node (node (lf 95118293082253) (lf 4362592305) (lf 128108608659657) (lf 136349911810076)) (node (lf 14563877013) (lf 128657491869900) (lf 811059) (lf 123158724870216)) (node (lf 55528894341157) (lf 53332287332425) (lf 3326217) (lf 55528894341157)) (node (lf 3557187619) (lf 53332690034775) (lf 3359079) (lf 3557187619))) (node (node (lf 113261375897744) (lf 55530236715013) (lf 68726792429645) (lf 17046683688)) (node (lf 121508719730837) (lf 909391) (lf 7986798679) (lf 16644694136)) (node (lf 15436464290) (lf 123709622395033) (lf 3457321) (lf 15436464290)) (node (lf 35737953542169) (lf 123710025212113) (lf 3391869) (lf 35737953542169)))) (node (node (node (lf 10000343173) (lf 68723570810925) (lf 130307766132901) (lf 10200875032)) (node (lf 46730922074117) (lf 13826064583) (lf 1957999) (lf 123157382692916)) (node (lf 53330676293657) (lf 12544308438262711230532) (lf 8523604031) (lf 136354475212896)) (node (lf 130303739125925) (lf 53332555767837) (lf 3408201) (lf 130303739125925))) (node (node (lf 40134926082057) (lf 139101174472885) (lf 66527500755045) (lf 10469310492)) (node (lf 954848893111279748) (lf 8560262142083443769480) (lf 130857723297968) (lf 138551351017536)) (node (lf 123708011454609) (lf 12618104422856315822150) (lf 8120967233) (lf 123708011454609)) (node (lf 35737416622121) (lf 123709890863261) (lf 3408215) (lf 35737416622121))) (node (node (lf 918820095555379332) (lf 106115489988768) (lf 16712016101) (lf 12080021544)) (node (lf 10671595675) (lf 14027432133) (lf 8121131061) (lf 138551887888456)) (node (lf 125905692565667) (lf 48933972287513) (lf 3260687) (lf 125905692565667)) (node (lf 93089501971846011145191444) (lf 69825498701855) (lf 3539303) (lf 93089501971846011145191444))) (node (node (lf 10805715081) (lf 117111747322053) (lf 16980484331) (lf 11543371820)) (node (lf 8117414157133615890572) (lf 1958095) (lf 2040040) (lf 17047347326)) (node (lf 10920940896786378424328) (lf 1008925627771322520) (lf 3375413) (lf 10920940896786378424328)) (node (lf 66524279119897) (lf 123710025113761) (lf 3383707) (lf 66524279119897)))) (node (node (node (lf 13221601413) (lf 12953559221) (lf 129757741613220) (lf 10201096216)) (node (lf 46732801122309) (lf 40136939708425) (lf 16040911023) (lf 138550545711156)) (node (lf 106113677910169) (lf 12544308438262509764628) (lf 2089182) (lf 136354743648356)) (node (lf 6936768500368374268044) (lf 68725718491165) (lf 3195211) (lf 6936768500368374268044))) (node (node (lf 110511187370117) (lf 103915996946589) (lf 66527500754985) (lf 109961632350236)) (node (lf 1294488) (lf 876623) (lf 974965) (lf 15033172035)) (node (lf 1400995) (lf 66526426882133) (lf 3285391) (lf 1400995)) (node (lf 106114751783085) (lf 139103053717661) (lf 3490145) (lf 106114751783085))) (node (node (lf 647215) (lf 12953452704) (lf 1117020816129425608) (lf 1695784)) (node (lf 51131384602653) (lf 15906480325) (lf 7852564565) (lf 704591)) (node (lf 125905692565637) (lf 66526963769369) (lf 3490073) (lf 125905692565637)) (node (lf 93091568025196665124454420) (lf 140202699612319) (lf 3375481) (lf 93091568025196665124454420))) (node (node (lf 14027202705) (lf 117111478853765) (lf 139104127639725) (lf 123156845821996)) (node (lf 1319071) (lf 14027432137) (lf 16712007896) (lf 126458065109076)) (node (lf 11745468587) (lf 6376104027) (lf 3506485) (lf 11745468587)) (node (lf 66524279021593) (lf 1013431976446263456) (lf 12080021511) (lf 66524279021593)))) (node (node (node (lf 7231862348606289805445) (lf 12685058221) (lf 13208400242012188368994) (lf 116558433779736)) (node (lf 99516071190661) (lf 99135754527527676485877768) (lf 140203773452463) (lf 12885549120)) (node (lf 106113677893785) (lf 14832803989) (lf 8523849825) (lf 138553901154406)) (node (lf 1433647) (lf 123709890977949) (lf 3342673) (lf 1433647))) (node (node (lf 1155085) (lf 69823350956079) (lf 57731139051561) (lf 10469687324)) (node (lf 10330573028833030774792) (lf 1925325) (lf 974947) (lf 13422420040)) (node (lf 29140078370853) (lf 53332287348761) (lf 3514795) (lf 29140078370853)) (node (lf 12953460909) (lf 9298167940976811344028) (lf 3424613) (lf 12953460909))) (node (node (lf 1695889) (lf 811075) (lf 130857723322538) (lf 15301640232)) (node (lf 121506840682651) (lf 8707854109071898083468) (lf 8121147495) (lf 15301640271)) (node (lf 1026919682161262724) (lf 123709622493337) (lf 3522845) (lf 1026919682161262724)) (node (lf 12617949332) (lf 53332690051153) (lf 3506553) (lf 12617949332))) (node (node (lf 29138736029715) (lf 125908377182341) (lf 16980484301) (lf 138550008840236)) (node (lf 1826975) (lf 123709085524113) (lf 114852565098911132447113276) (lf 15033172054)) (node (lf 1053937981860438178) (lf 1827035) (lf 3350935) (lf 1053937981860438178)) (node (lf 1392794) (lf 6778806307) (lf 14227767303) (lf 1392794))))) (node (node (node (node (lf 1327236) (lf 35738221912093) (lf 107598678058756990325784612) (lf 16912449543)) (node (lf 15944596496389) (lf 56630687899719) (lf 130307497500845) (lf 13893009460)) (node (lf 53328528777241) (lf 1786068) (lf 139104060407996) (lf 17046683734)) (node (lf 97318390292621) (lf 68725718605853) (lf 3227973) (lf 97318390292621))) (node (node (lf 40134925950981) (lf 16980091037) (lf 16040911047) (lf 136349643374616)) (node (lf 117110136348821) (lf 7969930299079227113608) (lf 15906709713) (lf 125357211287616)) (node (lf 106113677861009) (lf 12618104422856315822150) (lf 8389599329) (lf 106113677861009)) (node (lf 1958063) (lf 139103322218709) (lf 3490133) (lf 1958063))) (node (node (lf 112710479126669) (lf 4362592289) (lf 16712016103) (lf 138548935098396)) (node (lf 14563942553) (lf 1679437) (lf 8389599349) (lf 125357748158536)) (node (lf 55528357404677) (lf 66526963769429) (lf 3162383) (lf 55528357404677)) (node (lf 3557187603) (lf 69825498701915) (lf 3408231) (lf 3557187603))) (node (node (lf 5435957257) (lf 55531042086981) (lf 68726792429613) (lf 98967589650476)) (node (lf 8117288054694580748428) (lf 1712335) (lf 2039929) (lf 16912449615)) (node (lf 57728185999397) (lf 136904298930329) (lf 3522857) (lf 57728185999397)) (node (lf 66524816023605) (lf 123710025212065) (lf 3416479) (lf 66524816023605)))) (node (node (node (lf 11074084997) (lf 68723570810909) (lf 129757943210180) (lf 94568200896536)) (node (lf 46732801155093) (lf 126457663258823) (lf 16040943847) (lf 125356405981236)) (node (lf 87046201075363972919820304) (lf 12544200349672429617172) (lf 115457101795695841518534718) (lf 138553498501216)) (node (lf 130304812884139) (lf 68725987057693) (lf 3457353) (lf 130304812884139))) (node (node (lf 79790579942186610048679940) (lf 106115557073053) (lf 57731273498697) (lf 94568469331996)) (node (lf 954862087250813060) (lf 8560262142083443753096) (lf 130857723101360) (lf 139650862661696)) (node (lf 7084274890716363292816) (lf 1777753) (lf 3162371) (lf 7084274890716363292816)) (node (lf 35737416605737) (lf 139103322218653) (lf 3473751) (lf 35737416605737))) (node (node (lf 918828892453707908) (lf 12953551024) (lf 15638241481) (lf 12885426216)) (node (lf 14698127515) (lf 14832771277) (lf 8389566565) (lf 139651399532616)) (node (lf 125906229436579) (lf 66526426865689) (lf 3375385) (lf 125906229436579)) (node (lf 93091568025198314593337380) (lf 52232909938719) (lf 3285391) (lf 93091568025198314593337380))) (node (node (lf 11879456905) (lf 125907840344261) (lf 15906726061) (lf 13892943916)) (node (lf 4228128799) (lf 1712209) (lf 2040024) (lf 14227783764)) (node (lf 10920940896786848227336) (lf 1117015867454554264) (lf 3391797) (lf 10920940896786848227336)) (node (lf 35737953443865) (lf 1013431976714764496) (lf 3408255) (lf 35737953443865)))) (node (node (node (lf 11074183301) (lf 12953559213) (lf 1062977070777794724) (lf 109961363914776)) (node (lf 86321931657349) (lf 48933166948361) (lf 17114718383) (lf 139650057355316)) (node (lf 123705863954585) (lf 14832836821) (lf 17114710238) (lf 138553766936676)) (node (lf 8707709976289488486564) (lf 105181121531399715726917660) (lf 3244363) (lf 8707709976289488486564))) (node (node (lf 110511187435657) (lf 139100905971885) (lf 57731273269289) (lf 10469629980)) (node (lf 1253401) (lf 12175328519692063703106) (lf 1007733) (lf 15301640259)) (node (lf 1351717) (lf 48934106603545) (lf 3416479) (lf 1351717)) (node (lf 11879702701) (lf 139103053652125) (lf 3514795) (lf 11879702701))) (node (node (lf 9961593105864873607174) (lf 106115489988768) (lf 16040960235) (lf 14227767336)) (node (lf 85837127663781805736280084) (lf 13758931085) (lf 7852564533) (lf 1695830)) (node (lf 125906229436549) (lf 66526426767385) (lf 3522841) (lf 125906229436549)) (node (lf 93091568025198314593222676) (lf 1008928926708908190) (lf 3408249) (lf 93091568025198314593222676))) (node (node (lf 7674638256168252833928) (lf 125907571875973) (lf 16980484325) (lf 125355869110316)) (node (lf 14966595743) (lf 15101206733) (lf 8523849851) (lf 136353669906516)) (node (lf 11611234467) (lf 14967087323) (lf 3522869) (lf 11611234467)) (node (lf 1540266) (lf 1013430876934635680) (lf 12885426183) (lf 1540266)))) (node (node (node (lf 73735) (lf 12685058205) (lf 13208400238713586335814) (lf 10201251864)) (node (lf 117108257235077) (lf 99135754527527676485861384) (lf 9372022478413690945710) (lf 13893107776)) (node (lf 123705863938201) (lf 14295802005) (lf 8523849793) (lf 139653412798566)) (node (lf 4228243499) (lf 139103053766869) (lf 3375445) (lf 4228243499))) (node (node (lf 24740957921293) (lf 69823350956063) (lf 66527500509225) (lf 123155772080156)) (node (lf 84628054252200188107194376) (lf 1794255) (lf 974899) (lf 13893173320)) (node (lf 55528357437477) (lf 66526426882121) (lf 3547567) (lf 55528357437477)) (node (lf 11879686289) (lf 9298154428528259072156) (lf 3457381) (lf 11879686289))) (node (node (lf 1433759) (lf 1613893) (lf 1941613) (lf 15435874344)) (node (lf 121506572230805) (lf 663631) (lf 8121147479) (lf 15302516836)) (node (lf 1433763) (lf 136903762026697) (lf 3178785) (lf 1433763)) (node (lf 12148048020) (lf 6510321697) (lf 3539321) (lf 12148048020))) (node (node (lf 46730922074131) (lf 954875284611965060) (lf 16980484269) (lf 139649520484396)) (node (lf 1318945) (lf 14027399313) (lf 16980476124) (lf 15301640278)) (node (lf 1417261) (lf 14967070875) (lf 3408193) (lf 1417261)) (node (lf 1548349) (lf 1876069) (lf 704519) (lf 1548349))))) (node (node (node (node (lf 4630683653) (lf 68723839311917) (lf 107598678076773038304034852) (lf 17046683655)) (node (lf 29139004497941) (lf 98531217785703672605851654) (lf 139104127393965) (lf 116560312827956)) (node (lf 53330676293661) (lf 1744981) (lf 2089087) (lf 125359358771296)) (node (lf 130304007577771) (lf 53332555767885) (lf 3227975) (lf 130304007577771))) (node (node (lf 22541666230281) (lf 106115557138605) (lf 130857454854342) (lf 138548666662936)) (node (lf 117110136283269) (lf 8560226109437932765320) (lf 15906709681) (lf 126456722931776)) (node (lf 123705863905425) (lf 1540295950055702615) (lf 8389599297) (lf 123705863905425)) (node (lf 1450033) (lf 123709890928797) (lf 3539285) (lf 1450033))) (node (node (lf 95118293049477) (lf 96716463925156082222497824) (lf 15638257865) (lf 139648446742556)) (node (lf 972865490711117960) (lf 7315497029) (lf 8121131109) (lf 126457259802696)) (node (lf 55528894275589) (lf 53332287332377) (lf 3211535) (lf 55528894275589)) (node (lf 1482805) (lf 69825498701911) (lf 3457383) (lf 1482805))) (node (node (lf 10805715085) (lf 55531042021381) (lf 59930162339885) (lf 105564659515436)) (node (lf 8117414157133615939732) (lf 1695943) (lf 113643491687329514818043960) (lf 16913129596)) (node (lf 10920724719606218129416) (lf 136903761928345) (lf 3440941) (lf 10920724719606218129416)) (node (lf 31339638497305) (lf 123710025179345) (lf 3441021) (lf 31339638497305)))) (node (node (node (lf 13221568645) (lf 68723570745373) (lf 129757943210148) (lf 98966247473176)) (node (lf 29139004465157) (lf 15436726471) (lf 17114718443) (lf 126455917625396)) (node (lf 106113677910173) (lf 12544308438262711230484) (lf 17114710238) (lf 139653010145376)) (node (lf 103915728511141) (lf 68725718556749) (lf 3490121) (lf 103915728511141))) (node (node (lf 79791760533807327459983364) (lf 139101174472877) (lf 57731273498665) (lf 98966515908636)) (node (lf 954862087519248516) (lf 647245) (lf 130857454665904) (lf 1695811)) (node (lf 1351843) (lf 53332287348821) (lf 3227907) (lf 1351843)) (node (lf 26941055115281) (lf 139103053717709) (lf 3490135) (lf 26941055115281))) (node (node (lf 647185) (lf 12953551008) (lf 136904835899593) (lf 13422362664)) (node (lf 119857371906203) (lf 15906513101) (lf 8389566549) (lf 14227767375)) (node (lf 99517413499013) (lf 66526963769417) (lf 3408153) (lf 99517413499013)) (node (lf 93091568025198314593337364) (lf 140202833862875) (lf 3482023) (lf 93091568025198314593337364))) (node (node (lf 11879587985) (lf 112713432342661) (lf 139104127639781) (lf 116559775957036)) (node (lf 6375612447) (lf 12396644407632502292496) (lf 16712007896) (lf 123159530176596)) (node (lf 89464347826477860678565896) (lf 1117012018828214424) (lf 3424565) (lf 89464347826477860678565896)) (node (lf 66524816023593) (lf 1013431976714764448) (lf 3539327) (lf 66524816023593)))) (node (node (node (lf 13221666949) (lf 12953559197) (lf 1892455) (lf 10201194520)) (node (lf 99516339658901) (lf 99135754527527676485877828) (lf 140203773485287) (lf 12885450816)) (node (lf 123708011454623) (lf 14564368533) (lf 17114710238) (lf 139653278580836)) (node (lf 8707709976289488486540) (lf 123709890978005) (lf 3260747) (lf 8707709976289488486540))) (node (node (lf 83572548509828) (lf 139100905971869) (lf 66527500738633) (lf 13892812828)) (node (lf 10330573028833030774804) (lf 1695949) (lf 958563) (lf 16643981379)) (node (lf 29139809902627) (lf 53332287348809) (lf 3449251) (lf 29139809902627)) (node (lf 12953460911) (lf 9298167940976811344076) (lf 3375461) (lf 12953460911))) (node (node (lf 1302673) (lf 565315) (lf 15906726059) (lf 704552)) (node (lf 88521223397525) (lf 15906611405) (lf 7852433461) (lf 15033172047)) (node (lf 810742502000967812) (lf 123709622493385) (lf 3391773) (lf 810742502000967812)) (node (lf 103366241058964) (lf 1144036915530023070) (lf 3449251) (lf 103366241058964))) (node (node (lf 1220629) (lf 125908377247941) (lf 15906676941) (lf 126455380754476)) (node (lf 1302683) (lf 14027432081) (lf 2072701) (lf 138552693194836)) (node (lf 129204227498147) (lf 1810651) (lf 3244349) (lf 129204227498147)) (node (lf 1540250) (lf 6913040483) (lf 13422362631) (lf 1540250)))) (node (node (node (lf 581639) (lf 16980091061) (lf 13208400242012188368966) (lf 123155503644696)) (node (lf 117110136316053) (lf 114912455614661) (lf 16040960233) (lf 116561118134336)) (node (lf 106113677893777) (lf 121510599237781) (lf 8523817057) (lf 138555109113976)) (node (lf 16040468655) (lf 121510733455517) (lf 3391829) (lf 16040468655))) (node (node (lf 24740957888517) (lf 1432213954964602910) (lf 15638257893) (lf 125354795368476)) (node (lf 10805780629) (lf 1925327) (lf 1007715) (lf 116561655005256)) (node (lf 29139809902597) (lf 48934106505241) (lf 3383707) (lf 29139809902597)) (node (lf 12953460881) (lf 9298167940976408625308) (lf 3506533) (lf 12953460881))) (node (node (lf 1695903) (lf 55530505183301) (lf 68726792478821) (lf 16643981352)) (node (lf 121506572230797) (lf 647239) (lf 8523800679) (lf 15436734566)) (node (lf 1892515) (lf 136903762026649) (lf 3375401) (lf 1892515)) (node (lf 103366241058964) (lf 106389051217826615441096736) (lf 3187075) (lf 103366241058964))) (node (node (lf 29139004465171) (lf 1026932878649892996) (lf 15906480301) (lf 105565196386356)) (node (lf 18144022470681) (lf 15101206673) (lf 16980476092) (lf 15435874390)) (node (lf 90673421238059478307651620) (lf 1794203) (lf 3440961) (lf 90673421238059478307651620)) (node (lf 35738221977645) (lf 107598678076773038304280644) (lf 15033171975) (lf 35738221977645))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9637683390ddd 0x1c9e19c83530c39 0x1ca637d833d0d85 0x1ca419c834f0d81) (w 0x1cae09880048e53 0x1754396c5e50ad9 0x1cc62f285d48e5f 0xef2399c5370add)) (q (w 0x8ac27f47358582 0x1ce61d284fc8e6f 0xad429785d10b29 0xea4161473b8002) (w 0x17942cf473d8732 0x1b1c219864e8e7f 0x1d0e2e785bc8e83 0x14c429747458ae2))) (q (q (w 0x17ac2e1452f8002 0xfc22e1c5b70a63 0xd7c276474785fe 0x178e2f285e28e93) (w 0x1d2e1cb83a30585 0x179a3a6c53b0b49 0x544207474f8e66 0x974188415188f2)) (q (w 0x1d4e09580628ea3 0x50c0e64755822e 0x1d6609d81cc8eaf 0x103a3adc0430331) (w 0x49c031475d826a 0x1d863a685728ebf 0x15b43b1c5e50a9d 0x15d629e85748adb)))) (q (q (q (w 0xb0a3b2c3410d81 0x123b3c3ab0736 0xc9a3b4c14d02aa 0x1229fc53f0b52) (w 0x3dc0fb476b802a 0x1db605a80b3043e 0x27c3b7c21f03b5 0x1dce3b481d88ee3)) (q (w 0x27c3bac76903b9 0x1de611581da8eef 0x104a3bdc21f03b1 0x16d42d9477d863a) (w 0x1dfe22084ea8b67 0x13a23c0c3b30a01 0x17842c947838896 0x151e02a82b50a8e))) (q (q (w 0x76c2c9c12f0ed5 0x3e406745e183b2 0x1e1e1b387008f0b 0x159c2ddc5d70b75) (w 0x1e2e39f85d48f13 0x13ba2bec72d0af9 0x120c27f478d889e 0x15bc2eb85668f1f)) (q (w 0x8341c884fa8acf 0x6ec17c84b08f23 0xccc188479388f2 0xaa416582808f2b) (w 0x11f427f47978556 0x6043c484068f33 0x17942dc478988ca 0x1e7613884108f37))))) (q (q (q (q (w 0x15a22dcc7310b71 0x14f42ad45698b9e 0x1cc61b384f28ab7 0x1e7e17282e70555) (w 0x168a3d0c5390ae1 0x10123d1c5bd0b9e 0x7423d2c3f70856 0x173c2f447a78aea)) (q (w 0x1ea629c85d88bd3 0x1eae26a84d70de1 0x7623d6c4910a21 0xb4427e47af846a) (w 0xe0427e47b185a6 0x155a3dac45d0f67 0x5240ef45578bca 0x1a1c269868c8f6f))) (q (q (w 0x135c37a47ab8f56 0x80c33d47b98d22 0x1d8418847bb83fe 0xbe41b183f48f7b) (w 0x1f061d6811d0f7f 0x1f0e1d982310a01 0x13a23e2c2f107e9 0x89428047c788a2)) (q (w 0x1f2e23a86a48f93 0x15623e6c59f0621 0xf4428945598a76 0x1f46138840c8f9f) (w 0x7da3e9c17303e9 0x1f563e980630196 0xc4a3ebc12904a9 0x14ee2b9853b0b4a)))) (q (q (q (w 0x16962f385d70b41 0x1f6634881410e25 0x10143edc7450399 0x1f7e25f84c10fbb) (w 0x1f86046834b0621 0x19614c8065052d 0x1f8e26383f70801 0x18a3f2c4dd0c75)) (q (w 0xb0a3f3c06f033e 0x1fae23587e988f6 0xa923f6c3a509fa 0x111c026828f0026) (w 0x6fc01a84af00ea 0x6dc129404d8c6e 0x18dc236804d00c6 0x6fc0db8062809b))) (q (q (w 0x123c02684ac8fdf 0xfd41d1874b0fde 0x191429386310252 0xf3c31b82f90fda) (w 0x864280404d87a2 0x1824196804c8e97 0x18e419e86330682 0x18ec19c863d0666)) (q (w 0xbe41f6404d89ce 0xbe409483f28fdb 0xe9432285270c62 0x18cc31c804d0fda) (w 0xcf4199863d0c12 0xcb431d83390682 0xcf431d404d89ce 0x18e4199863a8fdb)))))) (q (q (q (q (q (w 0xcb409483f5074a 0x1fb63f6863305f2 0x1fb430483410c75 0x1464318863d0c8a) (w 0x13432385210a3e 0x18aa026c7e509ce 0x12443f2c6410866 0x147c32347ed8a22)) (q (w 0x18aa3f6c04d0fda 0x10323f8c633087a 0xc0c16147f388d2 0x1fde09483f48feb) (w 0x18a3fcc3cf0a1d 0x10e431547fb8162 0x1ffe23584a88ffb 0x134214848d084d))) (q (q (w 0x1d4a400c04d0fca 0x1cf41f683f501ea 0x146429086450c62 0x18dc24984910c8e) (w 0x1cf43fb80368ea7 0x146429086450c62 0x191a3fbc06d0c6e 0xb4c16187f70ff2)) (q (w 0x3c3a984a9095e 0x18dc17c82a30556 0x1343f6863d0852 0xb4e02687e51002) (w 0x12c422a8753051d 0x1d4e2148637095e 0x1fde235848d0951 0x191c28c86450e7a)))) (q (q (q (w 0xfcc1fa864107a2 0x1fbc31581170866 0x1ffa401c4290c6e 0x11ec2544805891e) (w 0xf441e787e70586 0x201439e83ed07ea 0x149c29086450c8e 0xbe43a988030c62)) (q (w 0x1fb431e84290c6e 0x13f2169c2d3009a 0x1ff431f875388ea 0x1fb431e86370e7a) (w 0x1fdc147473d809a 0x18dc39e88010542 0xa8602682d30852 0x191c169c48f0a21))) (q (q (w 0x145239ec6450a32 0x124425787ef07a2 0x18c417c87e50fef 0x191428c85270c8e) (w 0x13421486370542 0x1343f887ed0c7a 0xa86221879c809b 0x1fd23cec22b0a01)) (q (w 0x191431b846f0902 0x18e4263863f098a 0x18fc209804d0992 0x19123f2c04d098e) (w 0x1fb602684c509fa 0x77c115852b0c61 0x19141d283210c7a 0x1f94265862f098a))))) (q (q (q (q (w 0x1fc602684c90c72 0x1fc43f6846f0fe9 0x191431b87e504ee 0x18e4263863f098a) (w 0x18fc3b4804d0992 0x13426584c70c5e 0x54c0a58004809b 0x152c2e685788fcb)) (q (w 0x76211fc055047e 0xde4067454b8426 0xb5c22b82c28af3 0x16a62f585a88b9b) (w 0x17ae26b808d03a9 0x1fba3f6c72f0399 0x4a4289825307a2 0x149431886470c7a))) (q (q (w 0x1fc631b85270a32 0x1d7a3fac44b09d5 0x12fc200475f822a 0x179c2de87fd89f6) (w 0x15bc2b885370a72 0x15be13a84108a6f 0x176c2a9c5b50aa5 0x14cc2cb48018172)) (q (w 0x9dc2094533856a 0x1f161b187c48b2f 0xd24401c43109cd 0x234188480589b6) (w 0x202626d871c900f 0x13b2405c22f0a05 0xac05e480d86ca 0xc32408c34b101f)))) (q (q (q (w 0x414407481384ba 0xd0c130830c902b 0x24440cc38b102f 0xd1c08580b69037) (w 0x207e1fb83fe903b 0x167a410c79b0ac1 0x173c2a847638ec6 0x134c3e648238ac6)) (q (w 0xad62ca82b48f9b 0x12ec20287a30621 0x1f3429a85d509ce 0x10fc207453589a6) (w 0x1f363c5830e8b2b 0x209e26e882589ce 0x13b229cc5390ac5 0x1ea42b1482986ce))) (q (q (w 0x20ae05281da8f53 0x1fb626587ed09cd 0x76a416c1e909cd 0x15b405e482f813e) (w 0x20ce0f186ac9063 0x103a29ec53d0aa9 0xd4440a45558896 0x20d611381d8902b)) (q (w 0x18a2dec5e90b79 0x10722f4c1b90366 0x16941874837850a 0x158a2d2c4cf09f6) (w 0x16a42af45638f42 0x20e62cf830e8f43 0x75240fc261103d 0xd84278483b83c6))))))) (q (q (q (q (q (q (w 0xe24187483d88a2 0x1e8c1ff483f899e 0x210619882610622 0x130c27d85bd0801) (w 0x201a421c4cd0982 0x15b40e7480789ae 0xd1c0468845817a 0x21160438844908f)) (q (w 0x12a424c2030d59 0x1d84187404b85b2 0x157a426c1cf1097 0x135c423484f8a62) (w 0x214623d84fc908f 0x214e19285a90b11 0x12442134855852e 0x1e2e3c5830a90af))) (q (q (w 0xc2a2a0c5d10a81 0x17442c248598b3e 0x177c29680008b0b 0x10c08c80ea8003) (w 0x14b622c817a8233 0x212a42dc25d0559 0xe041a6808d09a2 0x75409d864c90bb)) (q (w 0x2340f584d110ba 0x1f3c031485d8416 0x6fc0db82eb0cc6 0x198a3e7c4b10952) (w 0x10a43e783e30a26 0x17942ea84e70a32 0x1694187845d0b3e 0x75425e84c10276)))) (q (q (q (w 0x82c1c084d1039e 0xd341c084d11096 0x21322cfc1eb011a 0xe0442547cf897a) (w 0x75409d865890bf 0x1344105852510be 0x2340f5885d0b3e 0x137437d459f869a)) (q (w 0x217e19986fa90bb 0xeee1df82b90775 0x93a1dfc44d0819 0x218e08d8861842e) (w 0x187c27b83070776 0xeda432c59f0d46 0x179442c48678582 0x21a610b81f690b3))) (q (q (w 0x179c2eb85a10615 0x175e29288648b43 0x219617582e5095d 0x18a39ac2bb0e69) (w 0x21ae1f982e907a2 0x1822436c5a90ba5 0x10cc1d588270122 0x124424786230586)) (q (w 0xdd430e83330a22 0x7a430c838109a2 0x175c2cf860b0a26 0x7ec001817a90df) (w 0x38c39a8579015e 0x67c435806d018e 0x14441f183e107a2 0x4a412782530a26))))) (q (q (q (q (w 0xc1c27b81c701c7 0x244413457982fa 0x1a9c1d584330c62 0xe0424784910586) (w 0x1a8419981e90d3a 0x1cd6289851106ea 0x21bc2bc864d09a2 0x10c432e45798bae)) (q (w 0x14522ebc741087a 0x1d0624887f707c6 0x1fde0a1813b0cb5 0x21ae42185370399) (w 0xb34151486f88ca 0x1364404487185a2 0xb5c22a82c29013 0x1d62439c4af0962))) (q (q (w 0x1374382487583d2 0x1fba43cc4d910ef 0x21ba43dc6eb01f6 0x198c38b87f703d2) (w 0x82c2688429089a 0x21bc43d887290df 0xd8c17c83f306ea 0x1c3c37586290252)) (q (w 0x21be1c085250a32 0x191a43dc51910ed 0x20e41278091042e 0x21ec27385d50bca) (w 0x4a426881e9087a 0xd2428c85250e1e 0x146431486cd0cc6 0x1a822f2c86f0702)))) (q (q (q (w 0x146435648398666 0x15e62bc859f0bca 0x12ba2cfc0d10779 0x9422f2c4470922) (w 0x10c1de486f842a 0x12b243dc07505b2 0xaf41db487d88fe 0xde40fb487f856e)) (q (w 0x217e1a2885e9103 0x187a441c1410ce9 0x7e2442c345069a 0xaf41de488782e6) (w 0xb941f943bd856e 0x177c2ae488985d2 0xd1436145458a8a 0x151402a455d8692))) (q (q (w 0x177e24884aa8a8b 0x21ea445c43709cd 0x11e420a487b801a 0x21ec0cc441584ba) (w 0x60c036801a90f7 0x1416882cd10f6 0x36c06e80df076e 0x1f5444081750b9a)) (q (w 0x88443f81f503ee 0x1206ec4f7060e 0x50431040df82ea 0x5e40fa43b78c16) (w 0x1d9c43dc2210b9b 0x92a43fc0dd0d3a 0x22360dd822d0246 0x223e0f581e90c15)))))) (q (q (q (q (q (w 0x37606e888d10fd 0x13dc18387350775 0x1ab432684d101ba 0x85412647358a32) (w 0xb5c16c819690ff 0x22461ba8512911b 0x224e199834d0c39 0x18a44ac215049d)) (q (w 0x6e41de8895022e 0x13dc18383bb0366 0x37606e873510fe 0x1d9a071c0e30cf9) (w 0x1464339867d05a6 0x38a39ac66d0a4a 0xc1c1dd81c70a32 0x374333873509ee))) (q (q (w 0x10cc33b40e38af2 0x19f421487410c92 0x1f3c28c87cd09ce 0xe04268834d03d6) (w 0x13dc18383bb0cda 0x1cd43168091041a 0xeee2bc80dd0cce 0x3741dd80e30c19)) (q (w 0x11c416140dd8af2 0x97418540e3890a 0x65402380de8777 0x5d40fa40df8332) (w 0x6f40da806282eb 0x1cd602380048af3 0x144a3a0c43d09cd 0x540564767879e)))) (q (q (q (w 0x225e2618400815b 0x101a3eac2210fa9 0x106a44cc5d90e86 0x98414c489b8916) (w 0x227e1fb841a913b 0x12720d1c1a30a59 0xba41ea449d85d6 0xf5e17483d687ab)) (q (w 0xc02296c85f0e49 0xbac3f3430185ca 0xbbe16e82ee8e4b 0xa22143c01f050d) (w 0x74016401f803e 0xbe00e802e805b 0x1e92134c25704d1 0x11343c94289898e))) (q (q (w 0x1e5626487948f27 0x1f8a3d2c4c91009 0x4a43df47e38856 0x14ee267853a8fcf) (w 0x14da3efc4b50fbd 0xccc4134537899a 0x209e2698840900b 0x1f323e7c4b30f9d)) (q (w 0x13343c447cd89ae 0x1f8626b87e08f13 0x21ca420c4d30621 0x152402a485f90ca) (w 0x15262e7858c80ab 0x163a2c6c5cf0b8d 0x16d42d7458f8b6a 0x15962c085648b5f))))) (q (q (q (q (w 0x150a2c0c5d10b0d 0x96414345438af6 0x7e12c801e850f 0x7a12cc2df050d) (w 0xb9c146401f85be 0xa2e173828a850f 0x2012146c2e7051d 0x50431f428f8992)) (q (w 0x32c0fc457b8c56 0x6cc0dc858780c6 0x71429741b9842a 0x33443445b58386) (w 0xcf41aa861c8b8f 0x173c3b286148b9f 0x18a41aa86cc8b9f 0x1bec1a0861e8ba3))) (q (q (w 0xd3c36c47658e4e 0x2c42f448058d7a 0x1d6a432c2150496 0x10e432c475b8442) (w 0x4f40b748698e0e 0x228622284e890e7 0x2272451c44509d5 0x5240ec489d8876)) (q (w 0x135c04681ce914b 0x22a60508004914f 0x1fa2455c22f0a01 0xf40c048ad8cda) (w 0xf2c2a3403d835e 0x98442043c5878a 0x1542c082588797 0x20c049873a84b3)))) (q (q (q (w 0x22c612e8404915f 0xd1c044838b061d 0x22d62d4854c9167 0x20761a3881d064e) (w 0x22de08581030c79 0xb0a45cc13d0801 0x15940b648bb8d0a 0x10143cd858a917b)) (q (w 0x230613088bf8532 0x230e1fb842f0801 0x231611d823d00a9 0x231e2f5856302dd) (w 0x201a00ec01d0171 0x4ec44148c98e9a 0x17ac2b688109107 0x232e34e82c28adb))) (q (q (w 0x16fa466c8b30e11 0x1442464c4051192 0x138438048cf8916 0x9b4221840c91a3) (w 0xefe13683be91a7 0x19ea3c6c3610f19 0x4d409e81d9044e 0x235e32982c291ab)) (q (w 0x1412086c5450219 0x8dc31845458906 0xac0b548d98456 0x9c08480bc91b7) (w 0x4e609c84008213 0x19d246ec4750c7d 0x137419348df88ea 0x1fa636e87e891c3)))))))) (q (q (q (q (q (q (q (w 0x5ba471c47b1195 0x11d43f448e5835e 0x239e36882c28fd3 0xca2474c6e70585) (w 0x18042a348eb8b52 0x1d42300c6db0d6a 0x110c20746b580ee 0x4e61fd81388ea3)) (q (w 0x1afa476c14d0009 0xac14c48ef86aa 0x1cfc133884091e3 0xad41fd852e91e7) (w 0x23de247850e91eb 0x12a247cc3f91171 0xd1c41f48fb853e 0x5260a4800491fb))) (q (q (w 0x24060ec88ff829e 0x240e0ed80150291 0x2402482c335061d 0xcd418849078466) (w 0x19cc116863c9213 0x22408188109217 0xd841fa490d83da 0x8a40ed490f85f2)) (q (w 0x244e23288b89223 0x9560dd822704a9 0x144248ac48b0831 0xbdc43e44998932) (w 0xf3402a42f7837a 0x118447c43cd856a 0x1fee0b087fa88c3 0x8e01180850179)))) (q (q (q (w 0x2161cb83cf07dd 0x2f61d182f507e9 0x1c0c20287a31211 0x21f6269869311aa) (w 0x232626981411191 0x1c0c48687631211 0x224464887d0d56 0xfdc26982610696)) (q (w 0x1c6c33086cb0e2a 0x10a422284510896 0x130c3de81d08ec7 0x134c0f381411192) (w 0x232607d80b290fb 0xa922a6c8eb0a99 0x5405548d584ba 0x1f8639f87e091f3))) (q (q (w 0x13a42228451050d 0x5ee099817a850f 0x51e26a814703a1 0x101a0bdc1a102f5) (w 0x98421d88170f46 0x694288491789a6 0x246e3b081ce9233 0x2ea48ac9150a1d)) (q (w 0x10ec015816f1046 0x24761d285009047 0x13fa48fc5af0b91 0x41405b492188ea) (w 0xc9c45a80b69247 0x24961ac84ec916b 0x21f2493c0f507ad 0x1e8c185487d811a))))) (q (q (q (q (w 0x16aa495c3ff1253 0xc3c192892d8e7e 0x17242d78324925f 0x1072499c4191263) (w 0x140249ac5ad0b1a 0xa1420c4937873a 0x10b41fb89349273 0xe0c1c388ae926b)) (q (w 0x230e0a088c2915f 0x127240ac0871029 0x24ee25884a9033e 0x24f6225840d0596) (w 0x10622b6c08d0ad9 0x25c0ed493f8a62 0x101401088d49283 0x1064298858891ab))) (q (q (w 0xb441404943852e 0x43c2f4824c928b 0x77a4a4c24f128f 0x23441f494b826a) (w 0x13be1ae84ee929b 0x21f24a7c7bd03a9 0x128c288487d84c2 0x225e44b81cc8947)) (q (w 0x20ea3e3c35d0f8d 0x78c04381031062 0x24561e0891492a3 0xf261e483c30a8d) (w 0x171242ac26110a9 0xdd442f495390b2 0x1ac036890f07e6 0xa8c155800f006e)))) (q (q (q (w 0x9f2036c36105f2 0x103c25881530596 0xb2e0dd8479081a 0xcaa4aac5a90655) (w 0x16e42734957850a 0x14524adc7e312b3 0x1d5424a84ad07d6 0x257621f885687d7)) (q (w 0xc924afc10f00c5 0x47c4af49618506 0xed423d8504823f 0x258e0a0840692bf) (w 0x10124b2c43f0819 0x73a4b3c1cd0986 0x16e4200407f80fe 0x42c1826892d3))) (q (q (w 0x5a43d484e68003 0x1ea61fc88f48b07 0x12f4261896909cd 0x71403d81d091eb) (w 0x244147407b8282 0x213626b884c92d3 0x1faa4b5c14d03b1 0x6400247eb8dc6)) (q (w 0x18de31b82c292db 0x1aaa4b7c73f1081 0x186a4b8c20d0402 0x21f24b9c091010e) (w 0x241243ec34b0876 0x3c14049758722 0x7840f38610801f 0x19340f1860a92ef)))))) (q (q (q (q (q (w 0x3dc059497792ee 0xb9c00782a281ef 0x18724bcc2b705ca 0x25ee30d861f065e) (w 0x25f61a383350df5 0x25f4377833b0dd9 0xba4287497b92f6 0x20cc34a497d85d6)) (q (w 0x212e42581d29067 0x7ea4bfc21d03b5 0xa1414b498188b2 0x247e48f83289307) (w 0x3dc0fd4985883a 0x207e269881e930f 0x16fa2d0c5a109f5 0x8d427f49898b5e))) (q (q (w 0xe4404485a49317 0x263e2e18418931b 0x26124c8c01704f9 0xa144c2c42d07ee) (w 0x26561e383249327 0x265e13084d30809 0x266612f82630e75 0x20de21683f7106d)) (q (w 0x140a40cc0891031 0x2676118899b876a 0x8644cfc0f703ed 0x268e23784fe9343) (w 0x269632f81eb0c95 0x269e0f981e70d21 0x26924d4c0a30009 0xa1447549a5934e)))) (q (q (q (w 0x72c25c81d4934f 0xb6c06d80ce8397 0x60c0c581f700ea 0x10400c800d0312) (w 0xfdc21684008083 0x62637582c281b7 0x13ea0c5c21f0a01 0x11d43e841d58b7a)) (q (w 0x26ae23984fe8b7b 0x10124d6c8590b15 0x212a0e4c3110392 0x5a2425c0910716) (w 0x23ac2db49af8aca 0xfdc2168261080a 0xcc44d8c28509a6 0x158e2b181cc9367))) (q (q (w 0x24824dac37507ad 0x4cc0b149b78456 0xe04409840c8267 0x26e639a80ea9027) (w 0x237a4ddc6e30585 0x11d44b248df88fa 0x22b623e88ac92cb 0xefa470c33311c1)) (q (w 0x111442b43bf88ee 0x25e64bc879e90af 0x42240fc42d103d 0x1334489410983da) (w 0x1b6228806c9227 0x1ea4a6c3471299 0x85c2c3407b83ce 0x252611689488b0f))))) (q (q (q (q (w 0x24a8c20112a1 0x79c2b6400184ae 0x12e625c88f48adb 0xf321e2c2e10789) (w 0xb841e443cd85c2 0x23d611689468793 0xc3a4a3c4e11329 0x95c4cc499589ae)) (q (w 0x266619f899284af 0x16824d9c4e31365 0x135403d45a1899e 0x230e26a88c280f7) (w 0x24f24ccc4e31331 0xe7427e493d88ee 0x244197884c937b 0x123422d49bf8716))) (q (q (w 0x23a24e0c17908da 0x12aa4e1c47f08da 0x10ec43949c5892a 0x271e0a7800490e7) (w 0x22e24e4c12f0009 0x272e26383f712b2 0x273623b846911d1 0x4de09f81370a5d)) (q (w 0x1209fc09712fd 0x11ac27f452f82be 0x115e22b81f492ff 0x103a4e7c0cd03ed) (w 0x1cfc4ca49d188d2 0x119413085a093a7 0x27561b284f08b43 0x21023d3c7a70bb9)))) (q (q (q (w 0x1402420c2610692 0x22c47949d7875a 0x23ce046830e8117 0x276626584b903a1) (w 0x219a047c08f0b69 0xb5c28048678576 0x15c05949db89fe 0x52c242859693bb)) (q (w 0x165e1108174890b 0x20ea4efc5b90511 0x7a433f49e18e5e 0x26bc2ee49e383de) (w 0x279e046862493cb 0x1a7a4f4c4e10d11 0x50434749eb81ba 0x11fc0cb49ed8e22))) (q (q (w 0x133437849ef8af2 0xd8414549f1899e 0x27d61ac84e893e7 0x27de09183ad07e1) (w 0x1f6e0a087db1185 0x46c36c838d0c6d 0xaf415f82b70252 0xd244bc86bc8237)) (q (w 0x109a4bcc6d1065a 0x1b8a173c2eb05ce 0xba428b86eb0a32 0x93434e49f985d6) (w 0x27e64fc86e693f7 0x145c375851d13f5 0x1228bc2e905d6 0x61c28b49fb814e))))))) (q (q (q (q (q (q (w 0x5fa0c3c6e7031a 0x18620c6c1ad0276 0x5ea28bc6d1069a 0x5ea0c3c2bf030e) (w 0x61e15f818708fa 0x1b9a4fec5150dd5 0xafc26284c70fd2 0x14644fe49ff857a)) (q (w 0x1baa500c2e905d6 0x86c3424a0392fa 0x1b442b68618940b 0xfc449280fd0236) (w 0x13ec28e83810d3a 0x230c0a085bb0bce 0x13d426682e505d2 0x114436f86bd140a))) (q (q (w 0x146c36c84af088a 0x27f40fe82e505d6 0x117417482eb0322 0x93208dc2bd1386) (w 0x147434e81918376 0x11f44e1811b1406 0x33a08dc653057a 0x17c0fa81fb044a)) (q (w 0xff408d8489057a 0x17e0c382bf056e 0x17e02f87f50db9 0x1b9a08dc1291111) (w 0x16ee23a81879402 0x702444c05f0dc6 0x149c25786e708fa 0x16c17282eb0d3a)))) (q (q (q (w 0x27f602f86e300c2 0xcb44bc83a507d9 0x1b524bcc2e505d2 0x46c1b186bd104e) (w 0x209c1dc879c904f 0x1dc04f80970da2 0x1864342822b03b6 0xaf415b81f303d2)) (q (w 0x1e7c40248278872 0x5bc19689790042 0x15942ea882709ce 0x136c3f185c10f36) (w 0x4f417386df07ee 0x69c0dd866d0912 0xb9415b82eb095e 0x1b7421c845d057e))) (q (q (w 0x27fc329888913fa 0x27e2173c05f0dc6 0x2264273479f80be 0x145a444c34904c2) (w 0x1b641f6811b074a 0xba44e5851f065a 0xfdc41384d905ca 0x245a28bc97d0dd6)) (q (w 0x1b6431b86d10716 0x1f5c03b8097013e 0x1864342822b03b6 0xafc15b81f303d2) (w 0xc9436a47d7857a 0x6a40d78293078a 0x101c12f816902d6 0x16a42b2879b08c2))))) (q (q (q (q (w 0x139c2e985dd0baa 0x1abc2fc86d9100a 0x97e09e86bd09b2 0xac1e2c53d0175) (w 0x3f427386190bba 0xfb41f8833d06b6 0x1b4412f83a50daa 0x111c35e87d71112)) (q (w 0x1bac26c85170dbe 0x1e7c456813d12fa 0xaf415f82e505d2 0x1b8c4ff865308ba) (w 0xb9c253842900be 0x1364501425f8dba 0x129e2908a0285cf 0x17c12f869d0dc6))) (q (q (w 0x17e02f86e30b76 0x1a140c3825f8e6e 0x4ec2c1418783d2 0x69c173825f0d0a) (w 0xbac25681bb0cda 0x280a12fc2e500be 0x1b9a173c6d90a3e 0xcb4375825f0a32)) (q (w 0x10a4173811b12fa 0x9241f8425f830e 0x92617282e90a06 0x145e0ec88f903b5) (w 0xa3c36a45bb8456 0xe041d286d10112 0x1b9c4fb86370492 0xafc17482b71402)))) (q (q (q (w 0x18640c38429057a 0x17c17584ad04be 0x7f4281418785ca 0xb9a124c1cb0702) (w 0x194c371869d030e 0x97e0d68168830f 0x140a15bc0870395 0x61a15ec3ad044a)) (q (w 0x77a0c3c6e3094e 0x61c25442bf91fe 0x61e17582e500be 0x13fa173c13b0395) (w 0x61c26286e700be 0x87c37344a78dc6 0x129c2658685098a 0x12a20c3c1870dc6))) (q (q (w 0x17c17282eb0896 0x86c48044a7830e 0x12b44c581c08bf3 0x18402d82e505d6) (w 0x17e40e046af80be 0x12b402d80610482 0x16e172805f05d6 0xfcc1f6811d0779)) (q (w 0x1b4443e861906ca 0x129c36e82e9124a 0x17c25484510d7a 0x1860c382eb05ca) (w 0x1a1403085290db1 0x16e27b865300b6 0xd94368887d0c31 0x1af425386dd124a)))))) (q (q (q (q (q (w 0xb9402f84a908a2 0xc92030c18705d6 0x1b541e38285126a 0xcb403086d905d3) (w 0x137c35784ed0d0a 0x111422886df0d7a 0x1b9c4be84a90dd6 0xb94175865300b6)) (q (w 0x129c36e818700be 0xcb4174405b8482 0x1af425386dd09da 0x25f437584df08a2) (w 0x17c25484450dbe 0x1860c382eb05ca 0x2302174c1051089 0xcfc49286d109a6))) (q (q (w 0x4f41fb84290056 0x1b7425681bb0cda 0x1b541428653094e 0x111436f80610db2) (w 0x1a7425484510d7a 0xbac172805f00b6 0xd9408d405f830e 0x18436c805f0c32)) (q (w 0x16e0c3805b0d3a 0x272202fc8ff1069 0x562030c1d90142 0x56600a811b825e) (w 0x14120c3c07703b9 0x23c0e542e58472 0x33e06880ce811f 0x2762175c0b5133d)))) (q (q (q (w 0x1da408d43bd8282 0x46e0ec801511fe 0x1412253c01904fd 0x86427f45f98446) (w 0x194e13088068c33 0xecc1ce83af0c6d 0xec41cf88e88767 0x19ea1cfc6f70c8a)) (q (w 0x1bea336c8df08f2 0x158c0b7468589c2 0x19e22b1c4bd0966 0x15160fe81ff0a8a) (w 0x17a234ec1031089 0x21f437e45e980b6 0x23f2357c6c10dda 0x1b2c36185730e9a))) (q (q (w 0x12cc046887d03a2 0x1c540a081e7097a 0x1b4629c816a8d7b 0x228c37f46d58ae2) (w 0x1c0436cc4e109be 0x26ea36ec4e109b2 0x1e0236fc39d075e 0x1d8432946e3844a)) (q (w 0x18b2373c34b114e 0x275c1cc863708e6 0x1bae28089db09fe 0x1e7e02d88810585) (w 0x18c23ebc8490e45 0x20164b886450406 0x9e605182790645 0x1eec355820b0ccd))))) (q (q (q (q (w 0x223400a80ea904f 0x1c8a0c9c0490326 0x1a9a41ac67d0416 0x622422c71b0406) (w 0x16c03148498606 0x1f5602d87d480c7 0x1d7a3aac05b0ea9 0x16c3f7475f80b6)) (q (w 0x15e602d85788fdf 0xb0a432c05b10c9 0x16c2c342c380b6 0x6e602d81b88b0f) (w 0x47a3fdc05b0ff5 0x16c4a4411f80b6 0xfae02d83ea911b 0x38a44cc05b11e9))) (q (q (w 0x16c4f740e380b6 0x1fdc441864880b7 0x2306271871a9107 0x23d633884e30ced) (w 0x235a460c8c10e05 0x138c38848f98606 0x138c37d48fd8dfa 0x195a4a4c7091203)) (q (w 0x1b1a4bcc65d09c6 0x19724bec43b085e 0x25f64be864f085a 0x262e36384e30d81) (w 0x275e31d84e30c81 0x7342b985530175 0x1a8427186a693df 0x27e61d788ca93ef)))) (q (q (q (w 0x1a7625e84b30d39 0x100422e84fd1181 0x12ec25988fd0282 0x194e1a5865293fb) (w 0x1bb24ffc3611291 0x158a500c6f309c6 0x1c12501c13b035a 0x1b74502c71d09c6)) (q (w 0x28260fe899e940f 0x14424eec9dd0fa9 0xe044fe44218842 0x15c43a68743061e) (w 0x14a40a081d10ae6 0x28044bc88fd011a 0x10a425e84b306ba 0x78c276832d09d6))) (q (q (w 0x21124fec8a30fea 0x80c3c0870309c6 0x275c4f7824103fa 0x23f4015814112a2) (w 0x12f425989791316 0x42c0f184ed065a 0x1e064fe88a30fea 0x27be36587990cd1)) (q (w 0x11ac45683750a1d 0x127e27f8501093e 0x127c37b86bd0cc1 0x1af60fe820303fe) (w 0x23442687b50fb5 0x1afc36286c70d96 0x1ed625e84b30c9e 0x19bc31c8239093d))))))))) (q (q (q (q (q (q (q (q (w 0x211c34e8a030dee 0x78c21484bd0056 0x1b9c32a469d8216 0x12f43da869d0cb6) (w 0x1e0435e852903c6 0x13ac3fa8a0713fa 0x228c1ec84ed065a 0x1c3c1d686468d3b)) (q (w 0x804280849f0d7b 0x1b740fe81ff0d3a 0xe84161478189d6 0x1c8c21088c08f6b) (w 0x13ac36e82030f02 0x1f6e4ff898a8f03 0x23f2423c9251291 0x1f6c3fa8a010dce))) (q (q (w 0x1a743c088a3108e 0x1a7627684bd03c6 0x1be2373c0b51411 0x1e06331871710fa) (w 0x27da3cfc46f0f3d 0x27f634e80b51342 0x1e8e40f87a30ca5 0x25e24fec8a313f9)) (q (w 0x226412749ff83ce 0x82c0c888f49133 0x27f40fe89f71182 0x262a0c8c8a30d3a) (w 0x12cc1744a0386ba 0x24640b142e9897a 0x2341c487ce9413 0xcb45018a011182)))) (q (q (q (w 0x4ec44688f48f9f 0x158e12681a70ac6 0x1d0c48987f511f9 0x8b447a87590ae2) (w 0xac17489d70ac6 0x10a425d84bd0966 0x6443e7832d09d6 0x230434e89f709da)) (q (w 0x228c4bc88a313fa 0x1e020c8c8a313fe 0x108438786cd124a 0x1dfc36e81910892) (w 0xfa428942e989d6 0x21f437b4563849e 0xac05c47cf8e2a 0x229c2b9855312f2))) (q (q (w 0x2343ed832d097a 0x158c0fe88471402 0x28144a4869d13ee 0x13b436e819105d2) (w 0x1b320c8c2e913fe 0x125403142e98f02 0x64443b87208ac7 0x1eb438c469d8dba)) (q (w 0x238a3c0c70109c6 0x138c38047db88d6 0x4d420948478e32 0xf161e285dc911b) (w 0x1c02453c4dd0d41 0xc0c3f548e3866a 0x7f428049d78e72 0x124422384a893fb))))) (q (q (q (q (w 0xea41cc89ba93ff 0x15cc2a980b89407 0x282e19f8700940b 0x137426d87ad0dfd) (w 0x283e23d82c2941b 0x26ea508c2f913fd 0x284e28089db073a 0x1c8213cc3b104f1)) (q (w 0x6441d8c6dd0f02 0x16e62dc84048323 0x13f236ec3030c6d 0x28561d787818902) (w 0x64634e8a0d0321 0x1b1234ec2770585 0x1ed2506c43d0872 0x13fc28089db08de))) (q (q (w 0x28661c0874a942f 0x6223c0c3a90f01 0x8940fb4a1b873a 0x11bc24082c2943b) (w 0xecc1cf4a1f8606 0xebc16143b3860e 0x136c26e86fe9443 0x11bc2094847908e)) (q (w 0xe841da89ba9447 0x20264048720944b 0x266a477c34d11dd 0x138430e499b890e) (w 0x4643ea4a278c52 0x28ae23982c29453 0x28b62758445140d 0x1c0a517c5290e45)))) (q (q (q (w 0x2540ad4a3189c2 0x5e451285450232 0x6f4021875b032e 0x19e42cb847d0faa) (w 0x7f410081ff0c86 0x23443904119838e 0x18a0deca2d02b7 0x2c40314545806a)) (q (w 0x1bb419b86be8eb7 0xcbc1a186c09467 0x12cc3ee4a339466 0x6f2259c4bb097a) (w 0x188a25ec4eb0842 0x127a3eec61d09c6 0x98425981fd03fe 0x262c22588fd0282))) (q (q (w 0x13ac1b38a010852 0x25e40f084ed0e92 0x230224fc1910fba 0x27dc4a4849f0a52) (w 0x1f720dec1bd097a 0x6f40c884bd101a 0x127e04a8004837b 0x27fa259c2211451)) (q (w 0x11d44b2828b053e 0x6f41d8429f92ba 0x1ce03984aa837b 0x88c27f43b18952) (w 0x11dc23489ba897b 0x11fc23689ba9183 0x28c439148fd8cf2 0x1a16342870e9293)))))) (q (q (q (q (q (w 0x6460c888a30fb9 0x4943eec4a304a5 0x144405881a500c6 0x228c0c88a0709d6) (w 0x44c0314191837a 0x54c20941a5824a 0x644468415384f6 0x6f43d68720837b)) (q (w 0x6460c888470322 0xed416141bd90f2 0xeee1c083ba90f3 0x1c32468c5270e05) (w 0x6f24bcc5270a56 0x8bc3c741bd8f5a 0x19ec11686448f1f 0xa64032802c9317))) (q (q (w 0x13940de8846805b 0x27a434a41918322 0x7b432b41bd8322 0x138437649e98d42) (w 0x23fc33e44e18df2 0x27fe09a816f035a 0x72a500c2010395 0x148c39047618ec2)) (q (w 0x1aaa518c70b0d52 0x1e6c4b34a358a36 0x17b62f785ed0aea 0x1a522f7c51d0e19) (w 0x9844a74a378a46 0x1b2a4a7c4d70282 0x26c0024a398a36 0x28f610d81d89477)))) (q (q (q (w 0x28c251aca350d45 0x642ca4a319146 0x28fe4b2847504fa 0x22ba520c26110b1) (w 0x29041e583f907f6 0x69c2c148af880a 0x1a4c10386649487 0x50445747bb8f76)) (q (w 0x22be130879b0e7e 0x29160f281ef0c95 0x291e235847b11f1 0x29262cb849f1371) (w 0x28fa525c1ad0b05 0x23c0e64a4d85a2 0x96616f8258811f 0x2382017c02f02cd))) (q (q (w 0x14ac51841678b52 0x23e09b808e949f 0x293c09bc5210e1d 0x2444ca4a4f9462) (w 0x14fc2e94a518716 0x1a8c28f86ac8a7f 0x28c65188a4f14a7 0x1dd2527c0c30edd)) (q (w 0x147c3514a558186 0x29661d080e694af 0x296e23a844d081d 0x18ca0c6c1ff0319) (w 0xed40c44a5d850a 0x294c295813694bf 0x29861108a4894a7 0x4ca531c5250d55))))) (q (q (q (q (w 0x29960fa81338342 0x88c5324a67844a 0x29ae23e84bc94d3 0x274c26185c50839) (w 0x8041c58091137e 0xa141968a670c8e 0x1be4331871d086a 0xd9c1af87050d9a)) (q (w 0x294c51885230e42 0x1cfc3cd81c8937f 0x16ac21483f704c2 0x135c19284eb0cb6) (w 0x19541e382850fea 0xd9c1af86570c9e 0x78432f86630cba 0x294c518832d137e))) (q (q (w 0xca43d081688393 0x1e860f081ad0276 0x28dc0e48523145d 0x1e8453486728393) (w 0x1bec142832d0cb2 0x1c241b386c3086a 0x8e43cc47a18cb2 0x17bc3d0870a937f)) (q (w 0x28c40e4868b0e1e 0x1fd435241c994a6 0xc942d588af0f43 0xf1c142843509ae) (w 0xd7c35086990d3e 0x193435186a706ce 0x1a6c34b85f50d5a 0x294c0e4867f0d52)))) (q (q (q (w 0x1c4a0e4ca31065a 0x293c0e448af89a6 0x28de290870a945f 0xfdc13089290809) (w 0x148c51785ee9253 0x1e82529ca57145f 0xf1c1428325126a 0x1aa41b386a10d32)) (q (w 0x28bc35186a714a6 0x1c823d0ca31065a 0x1ab43878a2f8a56 0x1c5a52bc7a114a7) (w 0x77409a89290ed2 0x133c331871d086a 0x1c8c1c480c30e46 0xd7c36686f9149e))) (q (q (w 0x1e843878a5706ce 0x726518832d0392 0x1e8626284cb0d25 0x1c52518c09b03b9) (w 0x252bc4c5098e 0x11343e84001858e 0x299e28d871e858f 0x29a6138844d0545)) (q (w 0x29b61fb842f1225 0x29be291851f0d51 0x1fe04781c500fd 0x23e5378a370d45) (w 0x1a1a51bc21d0c55 0xc12538c4c90996 0xce4350437f86fe 0x27e61ce89f894e7))))))) (q (q (q (q (q (q (w 0x26ca53ac3030585 0xbf41554a778282 0xcdc142893094f3 0x7242764a7b906e) (w 0x25542e9408f811e 0x9840a1853492ab 0x29fe04e800494fb 0x2a0626484c70de1)) (q (w 0xa642ecc5490bb1 0x2a1614183289507 0x294a543c1ad02d9 0x50c0e5408f811e) (w 0x724276808e94a7 0x72610d867c811f 0x277a457c8af0de9 0x19a24efc7a504c2))) (q (q (w 0x12f2544c67504c2 0x11ac46b44838906 0x2a3620584fe9517 0x2962547c1350809) (w 0x26fc3394a59819a 0x1c6421a86c8937f 0xdcc3d44a918bae 0x4c13f4a938592)) (q (w 0x9fe1ce8a208027 0xaa63cb80190551 0xe843cbc46b1159 0x22ea456c50109fe) (w 0x140427f83a108d6 0x1124398495f92be 0x2a5623588e69443 0x14044ed84ff0742)))) (q (q (q (w 0x76404d8148952f 0x26b414b4a9983b6 0x82431849ad84c2 0xe7434e4a9b8742) (w 0x2a2e23d8a8a953b 0x7d413c81790585 0x165c1108303000a 0x100c25b840684f3)) (q (w 0x101e4e381de8807 0x29624e3c46b0585 0x20c1884a59844a 0x24c0a3431189ae) (w 0x51e04982670f7a 0x1ed20bcc179032d 0x1404133c97f13b6 0x11ec4e347b5844a))) (q (q (w 0x20c48d83108f7b 0x11ac0c4431189ae 0xa863b482a09237 0x26c0ebc15503ad) (w 0x186a54fc96b000a 0x1ee2442c353110a 0xd1c47947b994e2 0x2a863ec865e91e7)) (q (w 0x189a551c5230e19 0x148c3774aa58a4a 0x2aa62438504954f 0x18b21dcc8810771) (w 0x18f2456c8ad0f32 0x2aae10081ff137e 0x1ed428089db0771 0x91c2be883a8773))))) (q (q (q (q (w 0x15f60f181ad0276 0x1ed63a98a4d12c9 0x15cc2a9897b016d 0x22dc32c813b1076) (w 0x78c26b8673044a 0x88c30f81fd011a 0xee604785230772 0x89454b497b954e)) (q (w 0x187c28d8626949b 0xf1c40e4a97811e 0x78c294808d0e06 0x25ec2f7897b152e) (w 0x2a6c3ed481d954e 0x14043cc84ff0cce 0x23cc351497b83fa 0x17ac2b9874d09ae))) (q (q (w 0x23ce047861112f6 0x154c47983dd016d 0x2344bd85eb0ae6 0x23c30886a3068e) (w 0x232a1eec81d0d3e 0x842479c3b50742 0x150c2cd42118aee 0x207453786a28a87)) (q (w 0x1a943e585548aef 0x15dc32681350282 0x23c40e897707ba 0x155600c872a87bb) (w 0x232a2bbc08d1329 0xf7451a459b890e 0x46c3b743dd903a 0x4bc0ec411b843e)))) (q (q (q (w 0x20760f7860a8e57 0x1a2a4bdc077016d 0x21ca4cac3dd0a46 0x7b432f4a35835a) (w 0x12d625a830e952f 0x2aa54dc089016d 0x17844ca4aa781a2 0x145a4cac995043e)) (q (w 0x11442754517843e 0x5c60b8817e955b 0x5fe015843d02dd 0x22a2520c4d31481) (w 0x7bc3124aaf92d6 0x26542f74ab183da 0x141c12083070a46 0x26560a6840e8bdf))) (q (q (w 0x1922559c8ff0cf1 0x46c3134ab591fe 0x2ae6199830e956f 0x2aee1fb842f1171) (w 0x2af60f081ef0d21 0x2af655e8a450cbd 0x187419689930c41 0x20f427687f50c2a)) (q (w 0x1dba560c5ef157f 0x189c0af877b0ed6 0x255a3b5cac10c46 0x10d432f4ac18662) (w 0xe643f54ac38862 0x87c562c50109fe 0x2b2610f84fe958f 0x2b2e34781e10cb9)))))) (q (q (q (q (q (w 0x28a62cb849f1451 0x20344518abf0c45 0x2b1c55e4abf8bde 0x2afc28e871f0bde) (w 0xea427e4acd8a42 0x19744cc865a959f 0x27a432788a30fea 0x2b340f684ed06c2)) (q (w 0x7c432f85ef0482 0x7624cccacd03da 0x273c47449e9956a 0x8842cb89b895a3) (w 0xd84143806c9373 0x2b4e50285ea850f 0x164256ac80d0bdd 0x19ec14c81ad117a))) (q (q (w 0x19143818907050a 0x228c275871b0ec6 0x98421d802b0696 0x164422587148b23) (w 0x1a4c14386cb09d6 0x2b5431386611332 0x1f3a2c8c5ef0a3a 0x198418386cb0fea)) (q (w 0x164428e8ad50c4e 0x183a2c8c5ef107a 0x164427b880d0ed6 0xeb43e4476b8bde) (w 0x1dec10f8a8c8f9f 0x241e3e78608917b 0x7f410081ff0dd5 0xb961d682e48dd7)))) (q (q (q (w 0x11ac546c3990585 0x2b5627f850113b6 0x25cc4834ad7843e 0x1432483c6eb0396) (w 0x2a4c24581690486 0xc441858147084e 0x2284222832d13e6 0x101426183f70c46)) (q (w 0x1d3429c874312c6 0x1f7c48385730ae2 0xedc21d82610bda 0x135c4cc83070c42) (w 0x17c42f785910dd6 0x55a121c6170c26 0x24f4258818f02be 0x6413e82bb05ea))) (q (q (w 0x112c23a840f081a 0x90c30a43b79242 0x16443b581c7076e 0x203418385070bde) (w 0xea455442438bde 0x24344b7854e8a1b 0xd2c3e7862f0112 0x164456b868d04c2)) (q (w 0x2b5c34045ed8bde 0x90c2f785910bda 0xedc45e84ea8bdb 0x164428383070bda) (w 0x220c4a845ed8bde 0x1f3c56a863f0446 0xd2c43e802b076e 0x135c0e38507060e))))) (q (q (q (q (w 0x17bc2c885ed0486 0x26644be81688be3 0x96419246138282 0x228419681090d5e) (w 0x8f42858613082e 0xc1c0d6857d0476 0x16a42fb808d09ae 0x14e42b985530ad6)) (q (w 0x50437585eb0ae2 0x164412185ed0d8a 0x4262f885ef1332 0x4244f782230cd1) (w 0x13dc3e786330206 0x17c42f785910486 0xc1c2f681c7076e 0x20f42f785910a0e))) (q (q (w 0xe6446b41098bde 0x12f428684730a02 0x2b5c2c8423b8446 0x8ec441423d8bde) (w 0x193a11dc6eb0bd6 0x15cc3a682870ca6 0x2d411e864b0476 0x16444cc865b157e)) (q (w 0x4263fa81090bde 0x167211dc3310795 0x77211ec3cb134e 0x269c03b85b7151e) (w 0x9841fb84d3047a 0x966071840e8487 0x76404d81490c59 0x1c0a0a4c1db1282)))) (q (q (q (w 0x40c54d42878666 0xbe2a0802e876f 0x1dea2a0c0c903ed 0xe041894591956a) (w 0x4e16a80128bdb 0x270a16ac4751399 0xff433645f188fa 0x184e1ec88848bef)) (q (w 0x2b02329c4e3106d 0x132455c466d89c6 0x8e611c899a8dd7 0xc423b5c6e31499) (w 0x6443f64311838a 0x1fb627189a68fbf 0x1ea241bc4e314f5 0x134c0a347a984b6))) (q (q (w 0x221621789ca828f 0x24a2444c4c71111 0x96c54948bd89a6 0x15f60ff857c84b7) (w 0x140a020c0570081 0x251a483c2cd059e 0xcbc5284929865e 0x221626d8884927b)) (q (w 0x22f2444c4371111 0xd0c52048bd885a 0x96e170825a9283 0x18b2020c2b90081) (w 0xa924a3c2250446 0x5f40bd49638a8a 0x7b40f1864a92df 0x270e0de81089337)))))))) (q (q (q (q (q (q (q (w 0x19e410d8ab303b1 0x1474563871e9397 0x17bc0848691139b 0x27bc0ad86d913df) (w 0x5540ee46d98a0e 0x87441549ef8136 0x2936053852e93e7 0x2ada3b7c9fb0edd)) (q (w 0x20340474a518a3a 0x29443a486f6951f 0x2a4e0e386d90a3a 0x2034047877109c1) (w 0x1b6428382411526 0x1c7a270ca51038e 0x294427086f50ee2 0x13860e386d90a3a))) (q (q (w 0x186c1ac85230c3d 0x2ca528c1910212 0x29443074a9381e6 0x1a1a528c4e109da) (w 0x1bda36cc4e10db2 0x9045474ab38a3a 0x294436c81910a0e 0x73236cca510e92)) (q (w 0x14c4396841d0986 0x4ec0b4855f0ac2 0x13441018191035a 0x14c4329455f83c2) (w 0x1c0413084050b6e 0x10bc1fb83630d92 0xaf452c87ea94a3 0x1dc0488643023a)))) (q (q (q (w 0x5e44dd4a598396 0x140c28683990096 0x6b433c82bd0446 0xcc01a816f034e) (w 0x2b3414682a50042 0x189404786f505f2 0x1a440c885070482 0x98436484e10db2)) (q (w 0x230c202845d04ba 0x29642b885390e86 0x2b3428e871f0232 0x294421783f7082e) (w 0x1bd43dc865f0282 0x6442838241011e 0x1b6431284e10d22 0x10143a28a588097))) (q (q (w 0x5e623e82e48233 0x7fc10086790c86 0x24415e864285cb 0x1b64025871294a3) (w 0x51c12d83268097 0x1c0419883110616 0x98420181910c06 0x1d342b585a90986)) (q (w 0x29642b887430ae6 0x50417282610232 0x2b3421d851d0e3e 0x90404786f50f72) (w 0x1a4431281910a0e 0x46636c871309c2 0x6b4258847d0cf1 0x280c1fa4147834e))))) (q (q (q (q (w 0x96e24684930ebe 0xf401f802f1189 0x3f408e82470c86 0xe6433c87bf0302) (w 0x12a422e87eb08fa 0xbe4223814704b6 0x15fc08c86c906c6 0x15c439985390ad2)) (q (w 0x147438f82e514b2 0x23c37086030282 0x2b3428382410c4a 0x1bd427086910322) (w 0x1b6402587190e26 0xc3a017c6d90cbe 0xbc23a833114a2 0xb9452c85730e9a))) (q (q (w 0x1ee4566851d0e3e 0x141c120808f0dea 0x138434886250322 0x1b6436487010db2) (w 0x1c7c01784750f66 0xc4a01ec6d90a3a 0xe041d686430122 0x9740cf875f0f7e)) (q (w 0xbe420684b10952 0x15cc3a6803d089a 0xb9456687b914b2 0x904312808f08ea) (w 0x138434881910a0e 0x147438f802f0dea 0x120c33c403d8db2 0x1c7c01e865f0276)))) (q (q (q (w 0x1b64348802f0a3a 0x57c4b6402f89c2 0xf621f8595081a 0x1b6401fc51d0e3d) (w 0x27604e83228097 0x90431289d7011d 0x1a4401781910a0e 0xbe02584e10db2)) (q (w 0x2aca025c27b0139 0x2762838a2d0212 0x4661a8833f0df5 0x51e05d86d10aa1) (w 0x28f40ee8a4d0ced 0xc8a0c0c135027a 0x14a432c424792da 0x18ac51b882a84b7))) (q (q (w 0xc4e492825a8623 0x13860ec80a71391 0x51a2a8c9250139 0x7b419f8a7b0302) (w 0xbc085843b0056 0x1c0c2838949078e 0x13840ed41478d96 0x15440a3870c8303)) (q (w 0x147438a8693013a 0xc8a0a3c51d0cc2 0x73403b84c31162 0x1584396879b0396) (w 0x19ec3dd81ad10e6 0x10ec0a084d5038e 0x154605180ea89c3 0x19141d3827909c1)))))) (q (q (q (q (q (w 0x13540f1833f12a2 0xd64017802b0282 0x1b2c04e8aa30e06 0x19840a3851d0e2a) (w 0x270c343409d8a3a 0x46419d86c0828f 0x1a7208cc1190d86 0x11dc20644e18606)) (q (w 0x1b464a481088aff 0x9e440246d98a0e 0x1bdc1ac878284f3 0x2a8c28e809d0db2) (w 0x1c6204ec03f0a3a 0x88c48e451d850a 0x1f3c4a886388db3 0x1bb41ee802b067e))) (q (q (w 0x141c12086550f56 0x1eee41881ca8f67 0x1efe32c8a470e71 0x1ece37881410f65) (w 0x1d4a415c05707ad 0x1ce218ac783062a 0x1ecc35f4831943e 0x6f408486550d0e)) (q (w 0x6023d9c5070236 0x1ef2439c7b3043e 0x231639c88b18606 0x50448ec0870f75) (w 0x1c1c31e8aab0056 0x266c29186590d16 0xc1c3b588b70232 0x21ce3d98873118a)))) (q (q (q (w 0x231443985230d85 0x1fd404e802f0f66 0x21f456b86908f67 0x27401786f50bde) (w 0x1ecc32f87130d92 0x25261d2818a90e7 0x141c3d9815b10e6 0x1f3c3214873813a)) (q (w 0x1a443ec84d512a2 0xac380833f10e6 0x1c4c364865f005e 0xba439c09d0f66) (w 0x1c2a4e1c09d0eda 0x1ecc43985238a46 0x272654b802e90e7 0x1ee43da851d125d))) (q (q (w 0x1d4c39c83810dea 0x141c0ad850b08ea 0x21cc3648701067e 0x2741128643010e) (w 0x1ecc4e18691005e 0x1ee42be865e8a17 0x21c28584750e72 0x89433c86430206)) (q (w 0x274439802f0446 0x2b143d989c30d22 0x1ecc29187b3013a 0x87410d862c813b) (w 0x51e28381468a17 0x1bba28ec83d0139 0x14a4342462d8a52 0x147431685070212))))) (q (q (q (q (w 0x141c36886f68c5b 0x1f1c04e462d8c5a 0x5ec0fd462d8c5a 0x6f41ee81468d0b) (w 0x147410f85070482 0x114404e41478c5a 0x2740a3835d09d2 0x51c175802e828f)) (q (w 0x6f613c8826828f 0xfa13cc1411075 0x51c4e4403f828e 0xaf44e787ea85d7) (w 0x56c2f743dd844a 0x141c10f8ac502b7 0x14760a386f5007e 0x15cc2a983b70de9))) (q (q (w 0xf7432182eb11c6 0x64412085070772 0xfc37a851d0d22 0x17aa1eec02f028e) (w 0xee455083dd05ca 0x90428e86910322 0xbac01f802f0a0e 0x2732172c1470dea)) (q (w 0x3244c043b9828e 0xe041cc80d51376 0x17ac2b987530ab2 0xefc09a83b90d22) (w 0x2b1425481fd14b6 0x113401f847505f2 0x40c175809d05ca 0x51c37a802f0112)))) (q (q (q (w 0x51c37a850702b6 0x56c1d68752805f 0xfc283802f0c86 0x275c0a386f505ca) (w 0x51c2918147007e 0xfe49f85d2805f 0x27621c84370c9d 0xba0a3c4c30b71)) (q (w 0x244500415b8a42 0xbae1cc875285cb 0x117446f84390779 0xf763d484048773) (w 0x5ea28ec50b0bc1 0x17f42a3417b88b2 0x22a415f45238d62 0x151e10e8060857f))) (q (q (w 0x14440ef81310345 0x151e10e81f50a8e 0x3442a3817d0a39 0x151e1be87848a3b) (w 0x17f60fb85b98a26 0xc09880ab03b9 0x14442a381fb0346 0x14742fe821b0a26)) (q (w 0x7da28ec307016a 0x18b610e854786fe 0x153c39f89050e09 0x191c0448391121a) (w 0x20f436686630c5a 0xc1c28e870f0e42 0x14a429384cf02b6 0x18b612187048a3b))))))) (q (q (q (q (q (q (w 0x144c28883d10ac5 0xb7c19286d28ac7 0x1b464d785c08d63 0x1c5c1a584290c59) (w 0x1fd4366871d09d6 0x18b641e8a2d1146 0x1abe34486af0cad 0x23c2291c6d30a45)) (q (w 0xb6c325825d086a 0x18bc02283ab05fe 0x158c3b3848f1176 0x12443478689050a) (w 0x207c34640458a22 0x1524022845d08ee 0x19b42d585ad0f36 0xc12022c90f0d02))) (q (q (w 0x48402242ff8ece 0xcd42b180d10756 0x1a02022c6910d12 0xe44497828500da) (w 0x138c022862f0112 0xcd4347828d1176 0x1a241e08491091e 0x133c05a85130a22)) (q (w 0x147429386910ece 0x69c3ae88c6808b 0x10d422584770962 0x195c35786c10056) (w 0xa3418380b500da 0xb0c17a84910dfe 0x1b6288848f0ece 0x1ac2076c0ed016d)))) (q (q (q (w 0x1b4380454985c2 0xcd445a406d83c6 0x147428983c100da 0x80c04681e30322) (w 0x1161228527008a 0x4ec0c685670bd5 0x3b411f406d83c6 0x11429486fa81db)) (q (w 0x114294868a831b 0xdf41ea40458a3a 0x22d211fc1fb01f2 0xcd428983c1048a) (w 0x2340f18191031a 0x273c0c44045808a 0x159e0ad8704831b 0x105433e46af808a))) (q (q (w 0x153c09a813b0fc2 0x112c36688110ada 0x201a20ac08d0f1a 0x1eec3a6802110b6) (w 0xd8417c84510ae6 0x1c5c17482790282 0xc1c3318245082a 0x23427b87d7099e)) (q (w 0x149c39085290e1e 0x147434a82411066 0x1abc0ad8045066a 0x19141d5870c808b) (w 0x9e63d286c2848b 0x144a20ac47b159d 0xdec182451d9192 0x8e611c82c28adb))))) (q (q (q (q (w 0x276c27f84550585 0x1abe28885011122 0x1d76044838b051d 0x1f7a3c2c21f0d5d) (w 0x1204206478d8972 0x2d428e47a58f62 0x1ece22b81888f63 0x15cc013855301d9)) (q (w 0x1b42f58951033a 0x1ec437486070276 0x1b626b808d02b6 0x352076c7b10acd) (w 0x1c8a0cec1030112 0x1ec40ad80450eda 0x1db61cc891a8acf 0xede4e9854f076d))) (q (q (w 0x1c8c3f0c22509fd 0x201e0ad80450f62 0x14044ed83a10f65 0x201c0228723044a) (w 0x1ece3d8815b0c8e 0x1c8a403c1ed0cc5 0x56c3d88045043e 0x20cc1db86949067)) (q (w 0x1c8c27f84fd0702 0x3b419a80450f62 0xede3d9808902b6 0x169c2ad85410339) (w 0x1c8c28083810aee 0x1ecc0768335008a 0x1ec40ad85670d2a 0x3b419a806c833b)))) (q (q (q (w 0x1c8c111867d0cc6 0x1a541db845d008a 0x56c3d887b30ace 0x56c3d88807033a) (w 0xd1c38540458dce 0x11441b5406d869a 0xc1c05a84eb09da 0x676475856a81db)) (q (w 0x144a1dbc54f0171 0x11ac3f443d387a6 0x156e4a385008a83 0x1c1c361887d0cb1) (w 0x1abe11286ae8acf 0x25d2373c4c91165 0x13b23d9c089099e 0x24b419447e9865a))) (q (q (w 0x20ce48c8062900f 0xba242dc5a912c1 0x1a54183883d0fea 0x3b43d8815b0c5a) (w 0x3b63d8815b0e42 0x1cfc42042e98a4e 0x132421b84e70baa 0x13fc3b685008c5b)) (q (w 0x11344094415882a 0x10523b6c75308ea 0x3b4295870f043e 0x56c3d882e90e46) (w 0xba43e787229027 0x56c076852b0e1e 0x88c33e48418f62 0x191c08186630afa)))))) (q (q (q (q (q (w 0x14ac38784151082 0x1c8c4098695011a 0x1ec4022815b05d2 0x104a022c0ed0992) (w 0xc241ee40e381c6 0x18ba076c3870706 0x1c3a174c20503fe 0x1952184c52b02f2)) (q (w 0x198412d8045124a 0x11bc47c43838cbe 0x13f40228655142a 0xe0e3578382870f) (w 0x15fa1eec97f1425 0x11432a44158d3a 0x15f4189865e8afb 0x4bc18b81dc8627))) (q (q (w 0xc5c2108a08862f 0x7ea18bc4eb09da 0x144c22c83d501f2 0xe941ce88d70a22) (w 0x2da1c3c387142a 0x21c32b87bf0676 0x15cc2a9864b0c56 0x21c1c388830396)) (q (w 0xc4c33083170c96 0x18ac3248103040a 0xc4e32f857d0706 0xc5e26884d50e29) (w 0x197c22589f504b5 0x27a212dc6610afa 0x24ca1c1c17d0436 0x19744be828507ee)))) (q (q (q (w 0xf042458491067e 0x1f1c28985110c9e 0x196c1c1864b0322 0x197c189865704b6) (w 0xe7446b425b8afa 0x276c27f850108e6 0xc4c12d86550446 0x5040b7425b808a)) (q (w 0xa14218841c8627 0x694047438389ba 0x113453c4387824e 0x15fe298841e8843) (w 0x18423dfc1f11039 0x1efe3df864d03e6 0x392409c8210805 0x4f432640e581ee))) (q (q (w 0x250207bc6a50cce 0x20c049879b01da 0x10dc27385350baa 0x644130834309a6) (w 0x7ac1aa87de8127 0xe643a3481d886e 0x1cbc0e54747879e 0x210628c86aa9043)) (q (w 0x222a439c3410d41 0xd4c273488b86aa 0x1be402286289123 0x120453a48a9805e) (w 0x22d601587ba9167 0x1892463c7611209 0x221c08f48c984b6 0x165c39a48878442))))) (q (q (q (q (w 0x237e1e888f68e6b 0x18c2471c41714c9 0x4ec45a48eb843a 0x50450281ca916b) (w 0x230a478c33f0056 0x6441fb842f131e 0x2436298841c91f3 0x23ca487c3891179)) (q (w 0x3b2479c63108d6 0x1cfc52083cb00fa 0x10ec04584d30f36 0x3b621c84e680fb) (w 0x166a1e5c0010809 0x13543ab459b88e6 0x194c427816a8eaf 0x24b6015891b886a))) (q (q (w 0x1a9c35089f71325 0x112c352832d1146 0x2ab4276869909d6 0x24fe14288be9267) (w 0x1a941a081f31109 0x193435486110d4e 0x166c33349418d42 0x132c263868c8b37)) (q (w 0x9ae13582c292c3 0x36a4bac22f0f31 0x75206dc6530b86 0x117430c41d588ca) (w 0x26063f782528b87 0x13c4062898f8162 0x13340ea8a6c9327 0x26be49986a883ab)))) (q (q (q (w 0x209a4e1c331129d 0x1234255482794c2 0x178c3fe49c9888e 0x41448e45e38f36) (w 0x27361a086fe8ffb 0x275e23484770585 0x22ce2098a231165 0x3a24f4c4c3039d)) (q (w 0x15424fac221110e 0x165c0028551808e 0x19dc3208123074e 0x7f4105820d108a) (w 0xccc37f49f78e36 0x280e2b685129403 0x87c502c5290e35 0x84c3534a098d4e))) (q (q (w 0xd9c46686229427 0x28261098a08919b 0xd9431180451425 0x284e2768a090e12) (w 0x284c50fc9250de5 0x28262f08a090e12 0x1a9c504852b0e31 0xc0c18e80e29427)) (q (w 0x1c740ad86a6863b 0x284c4a487089447 0x2524293871a9293 0x25263538a090e32) (w 0x284c38482ff1445 0x6dc3aa42ff9292 0x1baa3aac24d049e 0x84c53249498722)))))))))) (q (q (q (q (w 0x131c44542ff85fe 0x284e0db824c9413 0xfa61f483d11301 0x260617c835714d1) (w 0xb0a237c46f0585 0x268e1d483991346 0x288e26384391121 0x19da516c4390cb9)) (q (w 0x7f442281ff0f32 0x211612082ff0d1e 0xf5251bc22504cd 0x219c34243d587b2) (w 0x88407083d9146e 0x1f2450240e194ca 0x1b8c50240e181c2 0xbfc56540e181c2))) (q (q (w 0x14ac3fa87188d0b 0xcbc4a786c690cf 0x1c4437f88290cba 0x244022862310ce) (w 0x14ac38c82ff0d1e 0x1a140708641108a 0xd44015891c90cf 0x24743a48622923b)) (q (w 0x41c17f868f0282 0x1b1c34280e10c82 0x219c379865d0f8e 0x386422852b0e32) (w 0x38438883151409 0x14ac38c88670de6 0x41e23a861881c3 0x38435385250e36)))) (q (q (w 0x211638887f50e32 0x13fa433c5250e31 0x3640cb4a058462 0x65e08f888702e6) (w 0x7ac21b84b91039 0x38412686a6903b 0x1fbc079824e946f 0x28dc07086a701e7)) (q (w 0x13c446686f2946f 0x15cc22887c70e9a 0x21c29281cb0e32 0x19740a084d507b2) (w 0x13c617f868f108a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,269896318663066720822047588356),(7,1026937276964839561),(9,125357748953229),(14,10330573028832560971783),(15,179227241136199),(17,693273020434064477219677478917),(22,54503702640835042062978554688285376516),(23,8523808833),(30,15839584485),(31,113945612425733335698653254),(32,62871706564247692854304901),(34,5704785945),(37,8449599696438547390597),(38,1693439229918904348),(42,14610172612439680614406),(45,7564011842070027419788),(47,12953493677),(48,103366241001621),(49,11678236816),(50,99135754527523827993837585),(54,1117015858863579161),(57,1071986469257224337),(61,11363649242107258019859),(62,567607771495183776313482201483274891763718),(63,65969186560206413511435385841876443142),(66,9408852907919050186912),(69,15385039469420346548229),(71,1144037463540572278),(73,20106622199802881569434353720883445766),(78,109959283810405),(86,954862088123252885),(94,1013428677710028960),(103,119857371897885),(109,35062833729470460125061156),(110,8154023897059201384501),(111,8707709976289488437405),(112,126450683093057),(113,1031444174590025892),(114,8117288054694446530700),(118,930967483902603383740148678697),(121,12953551025),(123,1026926279699988517),(131,16980418753),(132,1121466134123159617),(134,1947304459941199242945950717706246),(140,123158724812825),(141,2072757),(143,106114550341789),(153,1884331),(155,1144037458775375937),(156,107598678076773038303813667),(159,12147990681),(163,113945538611733791479586852),(164,846776246015983644),(168,127558718234797),(169,1062975420436422789),(172,125355869642901),(173,1040449),(179,1860053172866441301),(184,90675745743992145096056868),(186,12617883811),(188,139103321825437),(189,16040427691),(191,732897075956465328004574511129),(192,14295728309),(195,12148047893),(196,1144042962843959422),(197,16980345013),(198,9371999943920060702846),(200,974901),(201,507612242114560930430376452229),(203,71333744647249071774638237),(206,1391677161949814854),(209,131403183644834),(210,106114550341785),(220,869292046472790173),(222,9298131907779999801397),(228,1144018221348667436),(229,11363464596172608667668),(234,309521885859327508242703425577),(235,1031427680908771461),(264,14610379787920224911388),(284,1139539363216335005),(285,12544240881519320178708),(286,292184982837843489068440690708),(287,15034212522),(289,3671408323546095490650818101289033),(290,9298154421375527026716),(291,8117540287060777386132),(292,762647537465166942979297148948),(298,106115020202144),(299,2150185509078721673959301611405318),(300,1044961022262485156),(301,9408379945285042110489),(303,89464347867014655639887908),(307,139103053512861),(308,11953868503918762827780),(309,1053962173867958469),(316,930998616767747007627949416504),(319,139103926198485),(323,1134975283939188821),(324,13134626772667739963428),(325,1638599),(326,1884359),(327,36573843380488864300204052),(335,140204712976613),(336,1040457422299799733),(340,574473094970082794893888233608),(346,14610298737421724516418),(347,93089501971846010205610009),(350,139104060448925),(351,846776247359127709),(353,15705260236),(355,129757741752521),(357,8560320691077555691693),(361,2089195),(362,130307497607292),(370,93090424349583742737874973),(371,93089501971846010809688084),(372,810733699196231725),(373,139103590686939),(375,1513262256791060496),(379,130855642439825),(383,15436521574),(384,1008921229187940496),(388,76776124377239305281544257),(392,117110135390236),(393,732891939054749636707565772808),(394,139104932896981),(395,138553766879285),(398,1031441424267378837),(447,1736859),(449,13208413748962376998985),(451,9371729704300569567350),(463,9298212976966775767068),(472,130857723297937),(473,1053963823134769180),(475,15348087416881559011336),(476,51180409874169136853606611002113466388),(477,12544781373949824663637),(478,51177732276707787242508639621372780564),(479,15369609417),(482,13909241379132683788296),(484,2150175607069896720337866078683142),(485,32519705022214498696414602182593541679005374136324),(486,8032096675049588280127517135863814),(489,17114554527),(490,122610177523809),(491,139652943790238),(494,1139547059462307960),(500,1148541615004655809),(501,9408902450811942338721),(513,13134568226422339960868),(515,846776247359127700),(522,8634121187518332969165),(528,8449581673792694001800),(555,15906726076),(560,107598678072269438676475945),(567,1139541013222342860),(577,16980418733),(578,1031441426414936227),(588,17114685615),(590,1144045712696983726),(591,89070979195029),(593,17114669233),(595,1026932878649893029),(601,990887036314656916),(602,12544339963460102823956),(604,299614134341569300789526421540),(606,16980476077),(624,128658230124741),(631,136904768659657),(632,4665451898518372356008728663924761),(645,103915995889692),(646,1139534414541717677),(651,1139527266105262232),(654,2089112),(657,32039855021072293331976208),(662,123159530381401),(663,1892484),(664,3383655),(665,14794766178158820032578),(666,2454429084098647435464511446089748),(667,765084727195193116863389728804),(668,3481897),(669,11400650838089163898900),(670,3547417),(671,1697921937013669975),(672,139104127500388),(673,2760969),(674,905319193217540233),(675,1736892),(676,188024407916623),(677,12953493668),(678,1265576372383440966),(680,66498779238551853317988485),(681,3514649),(682,13221847205),(683,3416349),(684,3514653),(685,139102985224220),(686,1008916275814670421),(687,309516445692999615979092025385),(689,17114603664),(690,3547433),(691,68917036760151592574296089),(692,3481901),(694,1827028),(695,1044961021121560709),(698,3547445),(699,12544200349672429494297),(700,11879686302),(701,1026906480504512540),(702,116552594948121),(703,15237542090120239046726),(704,3252551),(705,2454463750953809558981628007882788),(706,3252549),(707,869290397003915408),(710,3481959),(711,3514697),(712,139100367978536),(713,1351829),(714,129757876101284),(715,11611168925),(717,9335119974268372779052),(719,9298154428528259072029),(720,2535603288354815978322932368113709),(722,309521886043754414385807196180),(724,3383639),(727,3514711),(729,3514721),(730,14647012061241271173124),(732,17114038427),(733,9335007370533055725720),(734,1139538264443232457),(737,16980123757),(739,14698422429),(742,15772123309),(743,109961364316249),(744,9371846792941266739289),(747,126457259958377),(748,3088713),(751,1148547662922703024),(752,1540277),(753,8458074324795401645828788655194148),(754,1148544912532775088),(756,106114751766686),(757,93090424327065744601022489),(758,12544781329417523200020),(759,1008876143438897217),(760,130306759041148),(763,130307496837164),(764,139104060407981),(766,17114300572),(768,564532698138107373520033136656),(777,954846692007223385),(780,16980476097),(790,299617156545379324476923510804),(795,1053962173263609884),(809,1612345298226176073),(822,12618036868861838139465),(834,126450682830905),(846,1053968221517553861),(855,17114833053),(856,1540295950055702607),(858,12544673261170488705109),(862,9372085521654668328988),(872,13171443673779413524516),(874,11400556242702826766344),(876,139103322153133),(878,1053959424484540444),(879,9335169522662314254456),(881,16980287645),(883,12544330959009425367065),(885,12544330956260780974100),(914,131403519107230),(915,83571004678233),(916,123158725075033),(917,12617949347),(918,3416373),(919,3088693),(920,136904768561305),(921,3449141),(922,11611119757),(923,139104060186805),(924,139104060448981),(925,2150158270771006118228631549427716),(926,1135036309183602716),(927,3416405),(928,930967483902603376592316465193),(929,3481957),(930,2924853),(931,9408979012007352336529),(932,16711852185),(933,16980345025),(934,3514709),(935,3121461),(936,1062976521022021796),(937,16980418780),(938,15101075644),(939,93091014622876103306788909),(940,762606125262424593148619890729),(941,11678195856),(942,299612925157432217084367183897),(943,123706736386201),(944,12580949705037439074324),(945,76171514163677233965932569),(946,123155503849561),(947,17114603739),(948,15369412773),(949,16979828820),(950,102768029751179598375854100),(951,139102516584610),(952,139102516584601),(953,15369470133),(954,15369412756),(955,125908377051289),(956,139101174407316),(957,16980025508),(958,1062975420436349077),(959,16711999717),(960,139103590686925),(961,16711983320),(962,17114833077),(963,977391630326628438),(964,2535558722512516134796365530431500),(965,13909367499717218050116),(966,2454438988526135712069999804194852),(967,139103590424749),(968,940872213290279997006282137629),(969,1031448023216431277),(970,12544330953511867547668),(971,139104127500332),(972,16980082861),(973,3416421),(974,139102986444981),(975,9335119980317634035900),(976,138550545686645),(977,32644797613784468392681497),(978,139103792046285),(979,113945538395534619878653972),(980,250093812170447533423001124868),(981,125358554120309),(982,2089191),(983,139100369035428),(984,2088985),(985,12544348967910376710169),(986,1139537714687410376),(987,846776247359135892),(988,136353670398069),(989,1785000614852978234564148115701768),(990,16980484314),(991,105563317805113),(992,1139534414273028249),(993,139102516682909),(994,8302025737800751775897),(995,16711852233),(996,16980344989),(997,1139541010738348096),(998,13909259411126936313876),(999,16980385949),(1000,1062977070777934025),(1001,12617900205),(1002,11611119760),(1003,9372081002112122069045),(1004,9150611980239077974053),(1005,1139541012483932224),(1006,140203370487968),(1007,299612924825269210624536494116),(1008,16980476061),(1009,13134626775416653520932),(1010,15369347237),(1011,1013430875927879833),(1012,2039897),(1013,1139547061073166456),(1014,1860043276859138121),(1015,12953460894),(1016,702645662898921500),(1017,129208187396292),(1018,2040037),(1019,125347882704933),(1020,140203706294491),(1021,15503401104),(1022,1967611627137079826317532117278728),(1023,1139541563380924624),(1024,13909241379132213985288),(1025,930967483902603384839660445752),(1026,1135012669683114037),(1027,1535792350025670726),(1028,1144050660230021239),(1029,1139540462862344365),(1030,16711950489),(1031,693273021061321334668216442900),(1032,693272114366956623696335413268),(1033,10957852425724612870180),(1034,693275741144415474181533311001),(1035,102762421346446116274118676),(1036,102762421346442267177754649),(1037,102762421346442267177951261),(1038,2454438987618961664459116862799897),(1039,13134568225872584286281),(1040,13909115278344526790676),(1041,2048741269480695399245617052254233),(1042,2454463750953809577013621186560020),(1043,623988277804180849720545484853),(1044,16711753881),(1045,139652943790225),(1046,930967483902603385389416095785),(1047,117110606307481),(1048,139103590686933),(1049,17114054800),(1050,9372080991117005791285),(1051,3800484196079154946121),(1052,864757654882000960),(1053,762606125446910048283285200916),(1054,16711950537),(1055,12544348973408136634388),(1056,1135012667737448512),(1057,309517654655852345188011106340),(1058,126450683117665),(1059,16644882551),(1060,1144042962508415102),(1061,2352999700990719381210702102691869),(1062,227807566732758231721431154708),(1063,2941225),(1064,16980345037),(1065,12138489076939867480134),(1066,19608222558518589838481820843573321798),(1067,140204444541126),(1068,15385107025613982179396),(1069,15237906886087431356503),(1070,123153423458400),(1071,1044956624216260784),(1072,12953321629),(1073,12953297049),(1074,106114483224729),(1075,1117019159814520929),(1076,1026943868463816800),(1077,20771540461079818391499949978937630756),(1078,3088727),(1079,106114684657824),(1080,8560284664479895593158),(1081,864757654881828889),(1082,762607638485752462089067536425),(1083,139646433435767),(1084,1139539363418030237),(1085,15772000413),(1086,3726625148993387438105),(1087,12953452717),(1088,14832853180),(1089,125355868725285),(1090,299614134304675812642107269161),(1091,869289846644121754),(1092,299617156803692288304013049892),(1093,930967483902603383739142045721),(1094,129757741613093),(1095,83571004350517),(1096,930967483902603385390020100121),(1097,83571004612693),(1098,12953428128),(1099,59156893081821415007425472583243833380),(1100,106115489964189),(1101,13208945181965146710114),(1102,812119194395164532798566768648),(1103,13208400242012188368997),(1104,16711999704),(1105,2040039),(1106,103366241132707),(1107,105561237413952),(1108,1144030863786180673),(1109,139102986444973),(1110,139100837740572),(1111,1117018066141511797),(1112,16980484309),(1113,1139536614101909668),(1114,14622988718104872805160619947348664340),(1115,1008892082800304153),(1116,881448370804924729788666847273),(1117,1053962173263806516),(1118,31133566511759140512669732),(1119,19275915559573569796012425065751937032),(1120,1117023015085490296),(1121,13134568225872584024105),(1122,16980386005),(1123,19275672135992074833968703787346632724),(1124,77078171270106288245637160),(1125,1053962173263904832),(1127,2089071),(1128,138546585976897),(1129,1062976521022054601),(1130,484597983870541474001862198804141142474761),(1131,128657491853352),(1132,1139514621720789020),(1133,89464347903043452390375449),(1134,1139541008322428956),(1135,140203504967839),(1136,1540297599323136085),(1137,1540199),(1138,732891937394493123879929782280),(1139,1053962173800874068),(1140,1135035763589218428),(1141,864795044451188764),(1142,125906229436548),(1143,954873080286224409),(1144,2048738793600764438473051354636308),(1145,9335119975917640220700),(1146,126455380893740),(1147,17114685662),(1148,33249445000048515221987369),(1149,8781713156154645340357),(1150,1117023014346489900),(1151,12148121765),(1152,123153289109600),(1153,103366241132709),(1154,102762974726247580644352020),(1155,139102248345788),(1156,102762974703728481855021076),(1157,8265010643660253265948),(1158,15237542086821637013574),(1159,309516143387879345863430578212),(1160,106115020071060),(1161,107599010100150317097525289),(1162,886442141503232741825787453510),(1163,2190750330402161762012256058769428),(1164,2089135),(1165,255046176679795868403218284552),(1166,16118370213362903162159385742875533337),(1167,1616857143318339654),(1168,16980418748),(1169,84628386437721897362989076),(1170,16711950549),(1171,139652943790241),(1172,12618144956902162473030),(1173,2353026940507877405003854155259972),(1174,255046176679795868403218284569),(1175,2393611563733162676467502080901140),(1176,13245293721362440577094),(1177,16711680064),(1178,12654997915952409550918),(1179,139102919499964),(1180,886400735498763035597200875593),(1181,9372008967614943248592),(1182,12544222867120810532893),(1183,157908300304598933639340867190912580878344),(1184,614087781132756529837653884973),(1185,19608344260406572436250161416688418884),(1186,1026942225304035460),(1187,139100904849436),(1188,102763306898245296610058260),(1189,103366240927781),(1190,12544348973407935045657),(1191,2048741273108100101439453707706388),(1192,287228687880555185774088364040),(1193,13245284713063674191940),(1194,13909376508015984435270),(1195,103367511472574634463518793),(1196,107901094044160026238189624),(1197,20106967047814817423504619951154987044),(1198,140203236565190),(1199,1139514071898628148),(1200,125356406153333),(1201,534852968530387177594783252633),(1202,139103724937412),(1203,59156893081820205970776774724108591140),(1204,299612924972964776347271864349),(1205,125906699329699),(1206,13221798050),(1207,15704875053),(1208,1135012663307706397),(1209,954846687443263509),(1210,16980123821),(1211,105563317280821),(1212,138553498476609),(1213,10330847766004097089561),(1214,126457259827301),(1215,16980467900),(1216,1031448024021803206),(1217,812120101642945084477869203524),(1218,35667112162822691536576582),(1219,1392792),(1220,2924887),(1221,9298028311789867204636),(1222,309521886043736398336352296985),(1223,12953321625),(1224,954875284611965077),(1225,136904768495769),(1226,1062977070777671843),(1227,107598235323386772274618404),(1228,572022029566877753),(1229,98960409042969),(1230,1139540461855711389),(1231,1540248),(1232,16980123800),(1233,1139536614907420860),(1234,136351521906713),(1235,15237542086270874476617),(1236,117108861280405),(1237,139103993036973),(1238,2353017036080536670817511207936070),(1239,12885884992),(1240,292184982837843489068440690724),(1241,3800484190580992712740),(1242,139652943814814),(1243,139103590424757),(1244,990887036516016276),(1245,1117021365079736440),(1246,139104060399829),(1247,1139533861563924524),(1248,15772475565),(1249,2048738797228021530678903909457940),(1250,1148547662922252463),(1251,139104127500492),(1252,1062978720179495088),(1253,136351589531692),(1254,1035894441594527769),(1255,14698381469),(1256,129208187396260),(1257,15384998937023700443156),(1258,136904768757913),(1259,15906676954),(1260,51177732276707787242508639621372739604),(1261,16980222140),(1262,11611119768),(1263,36573806527532013210501156),(1264,933441850868292526219364343828),(1265,864790092622274601),(1266,13909313436727795589156),(1267,9150269673679700271125),(1268,93091568200840899285393428),(1269,66800973817955370804969525),(1270,8486529193584326156325),(1271,125906229338245),(1272,125358553669749),(1273,14295670941),(1274,8117436682278578372748),(1275,76170813151422565392556085),(1276,9335106465120168443968),(1277,117110136389781),(1278,16980344893),(1279,49186588024265381882143223473078870024),(1280,1035894441594527829),(1281,2089172),(1282,139104060186781),(1283,17047535735),(1284,113643491687321266400198681),(1285,1116958684258836505),(1286,1026930674324283433),(1287,139104127631578),(1288,1148547662855545033),(1289,12953551023),(1290,139103590588621),(1291,139103590383773),(1292,16980123741),(1293,76776124651994072762384510),(1294,16979828890),(1295,1121522766152777812),(1296,136904701452441),(1297,930967483902535827544567259161),(1298,9335169522662313795704),(1299,139648178249752),(1300,990895283725639833),(1301,1139541012484030637),(1302,1035894441795960933),(1303,1144050653250461761),(1304,99516809420933),(1305,116561655111769),(1306,732891031327407791653662302216),(1307,126456454496353),(1308,1135017065783763016),(1309,99516675203221),(1311,9335092958719265833160),(1313,3590286117003444518744593852080164),(1314,98964167204921),(1316,8117414164280642871449),(1317,20106967047813607907218033435537121316),(1319,139102785020057),(1321,93091014622876103306747924),(1322,125908645486745),(1323,138553766912117),(1325,139103590490276),(1326,7379400247656378327068),(1327,76776124651994073097543806),(1329,1135012667334598720),(1330,1884348),(1331,1135043454063018081),(1332,8449581680390435315910),(1333,2072749),(1334,13134644787066249257001),(1335,136352327786593),(1336,116560313131125),(1337,864757655418904640),(1338,15705219276),(1339,31133566489239492302905385),(1342,20106683056936119791347795765645123604),(1343,117108861247637),(1344,125358553636981),(1345,113945095817803035383988232),(1346,1540340481887240279),(1347,89464347867014655639887880),(1348,8412616112100734443564),(1349,139104127500328),(1350,1139539363686490316),(1352,1117019164847710249),(1353,1319064),(1354,9335119974269716103252),(1356,103366241132697),(1357,84628054382817771910307865),(1358,9335106469518751998149),(1359,125906699329689),(1362,1134990677102043160),(1363,954846693886558237),(1364,1139531665762648237),(1366,2040009),(1367,1031427680908845205),(1368,1116976274834137129),(1370,99516875636776),(1373,107598678076772488548032553),(1374,136351521972281),(1377,136346489118793),(1380,16980476085),(1384,9298212967625222496380),(1385,1785062513063979080220357192482824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c4311882910cd 0x188c414871889e3 0x1a3c27881e703d2 0x1bca278c65d05fe) (w 0x24431187190e92 0x1d640e981e703d2 0x13c44be88430a6e 0x1a3c32e814109aa)) (q (w 0x2114232838d05fe 0x86410a871b0cee 0x1a9c3208a3703fa 0x47c12744f181c2) (w 0x1a9c2788845842e 0x13c410b8a1301c2 0x47a070c0e10d4e 0x13c610b824f1426))) (q (q (w 0x1972433c1e90cb9 0x188c17f868f03ce 0x35e06b8886919b 0x1c6a4bec7c90e35) (w 0x25f43204a1393fa 0xbfc34782090416 0x28de10a8a6492fb 0x5740314a3d8cee)) (q (w 0x26ae11789aa9483 0x18a523c0910f99 0x1f4c0d2407580ea 0x29461178a4d90ca) (w 0x27f252cc0b10bd1 0x38438481fd1346 0x11be23784fc9347 0x1c22530ca8d0a01)))) (q (q (q (w 0x1c42492c0e1124a 0xbfc347887d0fea 0x29e6091886094cb 0x287c3638a650c45) (w 0x1c2441e80e10e12 0x298241ec65d01c2 0x1c2411789ab0a1a 0x28643e6450d81c2)) (q (w 0xd3417f868f011a 0x114353883d0e32 0x1f3c3204a1f8c46 0x1c2409d883b010e) (w 0x1c64265862301c2 0x298617f868f107a 0x27f453086d90ced 0x1b660708709074a))) (q (q (w 0x19dc320813b056d 0x1b64353850d0f86 0x233431182ff0d1e 0x38438483a513fa) (w 0x3844188708856f 0x1b664e684e68a1b 0x175428687110872 0x188c0c882b70e5a)) (q (w 0x20f438c84cb119a 0xade32e82ff0d1e 0x233431181910db1 0x1a3c41e87190996) (w 0x13c432046d985fe 0x15d40e580871063 0x10e435386d90bba 0x188c388852713da))))) (q (q (q (q (w 0x197441e8719119a 0x1c2415b89f70e36 0x273617f868f01c2 0x4ec33b82150ea9) (w 0x13c432080870396 0x27dc32e88cd0c46 0x1a3c0708709056e 0x149c38c475585fe)) (q (w 0x1d54353871b107a 0xade15b85dd0aea 0x1b642eb828d1301 0x1c640708709056e) (w 0x274a15bc9cd107a 0x287c37946d98722 0x32c4fa4755856e 0x20c239ac7350bd2))) (q (q (w 0x17543aa871b0db2 0xd3417f868f011a 0x114353883d0e32 0x1d5631182b70de6) (w 0x48c15183e907e1 0x25243ca864104ba 0x15cc14686ff0e9a 0x1464105871d0bd6)) (q (w 0xbe4214808d01ba 0x1c243c986770276 0x175c21c871101c2 0xd340c8875509ce) (w 0x20f438c84cb119a 0xadc37980450d4e 0x197417f868f0c46 0x15cc3a6876c87d3)))) (q (q (q (w 0xfa438d89a30bd6 0x1c443c986770276 0x1d5427384390bae 0x114046834d0d4e) (w 0x64432e82b70de6 0x233431180e10e12 0x1a3c41e87190996 0x6d44e242b785fe)) (q (w 0xfa64068718836b 0x1c4436381431111 0x1a3c0c884750f82 0xadc070870905fe) (w 0x38438482bd08ba 0x1b1c04e8a7c857b 0xea43c087c50e22 0xb4c09387470586))) (q (q (w 0x190404882b70ac6 0x1a3c0708709057a 0x1c743428a0105fe 0x1c241f486f302b6) (w 0x1c2204ec2b701c2 0x27415ec0e1118a 0x1d9c51584bc813b 0x88c0ad871d13b6)) (q (w 0x384384809d0cee 0x1c241f482b6813b 0x27438d852701c2 0x14dc4218758813b) (w 0x2922311c46509a2 0xadc04e86a70252 0x19dc32080e10e12 0x1a3c06e820b041a)))))) (q (q (q (q (q (w 0x284c0fe809d05fe 0x1a1607d87ee8cef 0xe042ba86770395 0x4ec3a0828f0bba) (w 0x1c6432e867783d2 0x135c0c884290896 0x1d1e19882ff0d1e 0x64432e85d70ced)) (q (w 0xa4417f868f09ae 0x275438c86778662 0xadc07087090e8e 0x1bac1c087e68e8f) (w 0x38438485730e9a 0x1d5604e86a7056e 0x25f438d83ad0c81 0x1d540e5820b0412))) (q (q (w 0x4ec070870903d2 0x1a3c3a386c70cba 0x113c4ea465d85fe 0x1d1c363865d0e32) (w 0x197615b80e10e12 0x1ce4204840b1165 0xb0a204c0e10e12 0x1c7404280bd05a6)) (q (w 0x1024205c71b0a32 0xd6c04e86a70252 0x1c6415b80e10e12 0x237c3f74409924a) (w 0xb0c234848f0956 0x146438e8085017a 0xd6c04e86a70252 0x1c6415b80e10e12)))) (q (q (q (w 0x143438d8409124a 0x1d02042c65d0de6 0x21437f40bd8692 0x1a9c094840a810b) (w 0x384384835b013a 0xa3a15ec2bd056e 0xbfc347838110ce 0x28b437f82bd0de6)) (q (w 0x1b1a042c0850e22 0x1c2404287e70cee 0x27435382b701c2 0xfa437f82bd0de6) (w 0x21615b80e10e12 0xaf649282bd0e31 0x274353812910c1 0x19040708709056e))) (q (q (w 0x21415e86f30122 0x1a9c51e82ff0d1e 0x1e843484085813a 0x12443fc409d89a2) (w 0xade23484a881c3 0x21215ec77f0109 0x10fc04242ff888a 0x102620b849c87d3)) (q (w 0x212146c4170519 0x109c042440b8922 0x58e20b8162884f 0x21221fc4470109) (w 0x112404244438886 0x111e20b8452888b 0x212220c4410109 0x125c0424449891a))))) (q (q (q (q (w 0x123624d808488a7 0x212248c4930109 0x108c042415f82be 0x109621280848847) (w 0x2120b0c1610109 0x105c2eb44938bca 0x126e2ef8084892f 0x21224ec7510109)) (q (w 0x1fec042450d91a6 0x177e4ae80848baf 0x2122f2c7ad0109 0x2594042464190ae) (w 0x16562ca80848cbb 0x21233bc4171275 0x105c099468f9382 0xa7e14f80848267))) (q (q (w 0x212353c8a30109 0x2844042452f8a5e 0x1bce20b8a068d8f 0x23d237fc4171011) (w 0x105c4234709882e 0x1c6651f80848e23 0x21238dc4171521 0xa84042471d8f6a)) (q (w 0xf601e80848543 0x25023a3c8a10109 0x28840424751882e 0x1d664e480848eab) (w 0x21220bc417146d 0x1364017408581c2 0x130626085a481c3 0x1d342f384b509f5)))) (q (q (q (w 0x13040e985730e66 0xe442678091041a 0x16960438922896b 0x139a173c20905cd) (w 0x200a3b3c4c9069a 0x3cc126476d867a 0x15362a680ba81e7 0x138c1948989103d)) (q (w 0x79c32c477f850a 0x1eb622284ea8f03 0x10ec2b885390625 0x1c1c0d682e70056) (w 0x1f1c18a86730d86 0x1b8c31e808714d6 0x187c27281e304b6 0xc4e351870f0e92))) (q (q (w 0x1b8c18982190bf9 0x1bea189c70d0e1e 0x1c1c3c0865911e2 0x187c04382090fea) (w 0x19cc3e1863d0e92 0x139401786a31356 0x1d2a18ac7c70d86 0xbc351831504fe)) (q (w 0xc4e386831309ca 0x1e7a18ac74b0d45 0xc5430c821913b6 0x22f435343158d46) (w 0x50c41486c30662 0x294433945fd8df6 0x1d2c38383810bfa 0x1bbc18a86a31342))))))) (q (q (q (q (q (q (w 0x67218ac70d0626 0x1abc31e419d850a 0x1b0c0ce85fd85ca 0x13b4227832d0df6) (w 0x196409d81e109d6 0xaf40c881090e1e 0x269c17f419d8dde 0xcb41b386fb0d86)) (q (w 0x6442b584eb09da 0x7842fe80450c3e 0x50c0c881090e1e 0x1c340ce87070cb2) (w 0x42618986ef062a 0x101413088290d85 0x187c26b83f7085e 0x17b427e419d8282))) (q (q (w 0x98421d840308ba 0x1d0c0ce87550d86 0xb942b985710e9a 0x11430f84d70282) (w 0x1c1a0cec1e10122 0x18f432c819d0906 0xc540848673137e 0x42618986ef0e1a)) (q (w 0x19ca0cec52d09cd 0x50409d87070906 0x1c1c3c786728627 0x9e218ac1410276) (w 0x22aa13cc3e9089a 0xb9c4e986730702 0x17742ba85d50122 0x20c1b8873a8907)))) (q (q (q (w 0xb0c003826507f2 0x4e4201840113b2 0x281422e846b08f6 0x1acc36b84830c7a) (w 0x7a418a84cb0bfe 0x17543cd85dd0aea 0x21a438386ef0a5a 0x41c434819d020e)) (q (w 0x1c340f484cb0322 0x294a041c1090e16 0x20c32c42658412 0xc5643687668107) (w 0x15d42ea824913a5 0xa7c43442498bba 0x794265819d0866 0x64435185ef0e1e))) (q (q (w 0x21e4514419d8dde 0x144433989cf08b2 0x18f40fe81ff03ea 0x17742ba82e50396) (w 0x1c2c0f2870d033a 0x1c3c022861f0212 0x64404186a30bde 0x67638683130dde)) (q (w 0x19cc0ff852d0f19 0x5043f0845d08fa 0x1c2c0f2870710d2 0x18f41128a170d46) (w 0x1bbc084819d0122 0x20e32c870d0106 0x1c3c27e82d304fd 0x1c34458870b0a42))))) (q (q (q (q (w 0x116a084c0830212 0x115c13f419d8892 0xc4e30c8501053f 0x1a8c38680830432) (w 0xf4c03140838212 0x20c51d868a8213 0xe761ce89c686e3 0x1c34280829f09fd)) (q (w 0xf4e205850e853f 0x13f422e87651109 0x1794288848f04fe 0x7bc05a80450dde) (w 0x4de09b870d0cb2 0x4dc30f87710e19 0x160a09bc0830d16 0x131c0d681ef0a5a))) (q (q (w 0x4dc42e813d0872 0x87c4b541378cb2 0x11430f89ef000a 0x1c3409b87070dde) (w 0x165209bc0830d16 0x87c14f427f88ea 0xa7e38680830d16 0x22941b84137826e)) (q (w 0x1a2c386823503b6 0x1bbc022861f0106 0x4de14f81370ce6 0x1a8c115831b0a01) (w 0x1c34041868b026e 0x4dc351822b03b6 0xa7e38680830d16 0x25ac002837103ad)))) (q (q (q (w 0x1c34041868b0456 0x20c3ce868a83af 0x4dc351831b8e1a 0x115e115879886e3) (w 0x8ac0ed80bf0b75 0x93408987ee88b3 0x8ac22c824e8907 0xa7c041868b08b3)) (q (w 0x99c09b86a30e1a 0x4dc351822b06e2 0x4de38680830d16 0x8ac0ec81590ef1) (w 0x8ac18f81da82b3 0xc6c041868b0e1a 0x13ac385426786d6 0x99c2288137053f))) (q (q (w 0x1c2c27681370e16 0x4f445e4267826e 0x1bbc22b86c30ce6 0x13b43a4832d06ce) (w 0x1c1c32c831b0702 0x20c345826703ae 0x1a9c09b870b0e1a 0x1c3a0ebc1370e16)) (q (w 0x1a2c09b802f0f0a 0x75c351870d0106 0x27cc45b854c8107 0x1a8a09bc6a303da) (w 0x84c0c041d78426 0x2404196802b026e 0x1a9c1ae86c3050a 0x4de32c84ed0df6)))))) (q (q (q (q (q (w 0x68a0c0c3910b41 0x93428881310306 0x68e10981d903ea 0x18f4339839103a9) (w 0x99e0fe8229044e 0x11435181a30e1d 0x20a18dc1370dde 0x13c431e426784ce)) (q (w 0x20c0ea820f063f 0xdc41c8831e86e3 0x1a9c041831b09ea 0x1bbc02286a30cb2) (w 0x240c339431f826e 0xc6c27a8267063e 0x1a8c32c86a70106 0x152c09b86ef008a))) (q (q (w 0x4dc37780450d46 0x99c3b9870684cf 0x1bbc02281d684cf 0x1c1a09bc267026e) (w 0x1bbc19887f50486 0x1bec48084350e92 0x4dc30f88290d86 0x27c09781dc826f)) (q (w 0x1a9c09b865883af 0x74e29b81d2826f 0x25e2121c4d10f21 0x18f2133c08309ee) (w 0x72c0438919108a 0xc6e09d80830416 0x175427384330bc9 0x1464387831b0e5a)))) (q (q (q (w 0x19cc32c82670d46 0x7ac04184d10322 0x462133c7650c3e 0x46619684e908a2) (w 0x1b0c2db89a70df5 0x1144383865914da 0x20c0c8844b05fe 0x187c3858119053e)) (q (w 0x18f208cc67304ce 0x1dfc353426790c6 0x1bec36184650662 0x1d2441487070dde) (w 0x46404186730fea 0x144c0bd823e8233 0x149c351423f8a22 0xc6e28c8082853f))) (q (q (w 0x1c2c11f831f8e1e 0x175a08cc119047f 0x84c1264125824a 0xac400874086e3) (w 0x1a2c09b823e88af 0x57420341198232 0x89c12581a5017e 0x1a8c52c86a30232)) (q (w 0x7a40f7861f0d16 0x196408c870b03e6 0x187c4328118817f 0x1a2c0f086a303ce) (w 0x8fe05f8659026e 0x5820e9c84303a5 0x46411f81a5082e 0x78435181e70c3e))))) (q (q (q (q (w 0x2fc32c81370d16 0x1bec4e18706817f 0x196441487f50d86 0x25a437d423f817e) (w 0x1c2c1c880bf10d2 0x20c1068091047e 0x12540d28252880f 0x6ec18d84ab0e1e)) (q (w 0x834048823f0e16 0x46420384790106 0xa7e14f80828637 0x9e4226855d0f99) (w 0x2fc203829f0636 0x24411f870b0722 0x126a11fc083041a 0x10a4434843308f2))) (q (q (w 0x14643e684e70e1e 0x2fc32c870b00da 0x6ec0c88083099e 0x1b608c80450d46) (w 0xe4411f861f09d6 0x9e637780910106 0x9e4228844b0acd 0x24411f861f00da)) (q (w 0x1b604186ef0722 0x20c293805f0d45 0x8fe09b870b0232 0x18f2036c06d0d16) (w 0x114351890b1132 0x5f403686ef0c3e 0x238c2f242798232 0x644133808f0442)))) (q (q (q (w 0x18f408c81370d16 0x99a18dc27900da 0x1c2c14f827900da 0x60c0dc406d8636) (w 0x60c0cb824a8307 0x65e18f870a8307 0x4640dcc1bb10fd 0x2ab43858267853e)) (q (w 0x2fc3b686fa84f3 0x136c3618083099a 0x10644678196853f 0x101426d84e50526) (w 0x20c26685d50f36 0x174c298842f07ee 0x8fc3458141053e 0x196438382790d86))) (q (q (w 0xa7c2ee856502d6 0x2fc11f868b0282 0x9e43838659085e 0x2fc48d86fa832f) (w 0x1c1c09b868b0282 0x1b0c32c802b0e16 0x1b413c87490c3e 0x1c2a09bc1970e16)) (q (w 0xb1a0cbc1370fea 0x1b6036811908f2 0x2234015843302d5 0x187c015829904ba) (w 0xa14394811908f2 0x176c2c785dd0aca 0x10cc03686c30eda 0x20c26281370cb2)))))))) (q (q (q (q (q (q (q (w 0x5ae27180bf032e 0x12b40dd8515011d 0x9741e0829705da 0x107c245841312ae) (w 0xa14394811908f2 0x163c2e985310b52 0x1b4361876d0bb6 0x131409b86590866)) (q (w 0x138c05f81970106 0x4dc08c87e502d6 0x1a9c385406d8df6 0x2932036c06d04ce) (w 0x7943084083842a 0x3f405d408f83d6 0x14042398a1a817f 0xbc331411993b6))) (q (q (w 0xb7c1718418826f 0x19bc3e3866882d7 0xf441f941978cf2 0x12c40da85790ebe) (w 0x11e417c8363089a 0x8fe19e8956836b 0x18d436789690da5 0x11d41d687390702)) (q (w 0x14ac372806d0ea6 0x99e0f484330a4e 0x1aea13cc3330da5 0x1b3c369833d058e) (w 0x7a426584e704f2 0x158a149c4330322 0x1ba40948253037e 0x1b94292851900da)))) (q (q (q (w 0x99c34d829308ea 0x185c1a086d28527 0x174c2738293053f 0x10cc0f4816b0a62) (w 0x2602149c4cb0322 0xd54401431b851a 0x101e28c86e4863f 0x1d5a149c2930ca1)) (q (w 0xce4369449b8412 0x9e436788c500da 0x14c42e984cb09ce 0xa4c36d842b02d6) (w 0xfac43744d78322 0x6ec32888f908ba 0x10021f5c2e305be 0xfac33584650286))) (q (q (w 0x135c372852500da 0x132c2e2879b0dd2 0x1b6c215819102d6 0x170c3f143eb8526) (w 0x17143cd81430803 0x1b6c215819102d6 0x25d433544d78526 0xfae1f5840709ae)) (q (w 0xfac26bc1e90ca1 0x231413c86ce87d7 0x14ac27386e500da 0xfac34d81e50a4e) (w 0x5ac29885d30996 0x64414986db0856 0x99c30c869a8527 0x1b6c20384750ca2))))) (q (q (q (q (w 0x1b92133c29307ee 0x1f3c31a43eb8f1e 0x14b610582090dca 0x1b941018a790d35) (w 0xfac34d417982f2 0x5e431a8201041a 0x1db20bcc52d0cd6 0x1b4c11fc23f10da)) (q (w 0xb840c883eb8d76 0x1b3a296c4d70996 0x185c34d8537808a 0x11e40da8793058e) (w 0x4ec13c87de836b 0x135c26186510866 0x14b40da866b02f2 0xfdc36d82670dd2))) (q (q (w 0xc6c36741798526 0xfdc36d852d02f2 0x149437241798526 0x1b6c1638475036b) (w 0x5e4036829307ee 0x7f421987de84cf 0x296c4908651026a 0x1b41a284d70986)) (q (w 0x1b6c13386cf02f2 0x1b40da829307ee 0x132c26b83eb02f2 0x185a0bcc2e10322) (w 0x16a42a441b58e92 0x9e627686e084cf 0x214c14d429382f2 0xb7c16e802b086a)))) (q (q (q (w 0xfae328831b85c2 0x185c26bc6bb0da6 0x644149835f06ba 0x6d2296c1790dc2) (w 0x20a430b41b58636 0x28642bb455d808a 0x157434d88290c2e 0x16ac39f81790dc2)) (q (w 0x15760c882e10d62 0x157435d8435083d 0x64435885ad0b1a 0x157617082e305be) (w 0xfdc21682611285 0x158e17182df05ba 0x14b4367855d0ca1 0x1144370452d8dca))) (q (q (w 0x1b84279855d82f2 0x13ce296832d02f2 0x159e0bc87490dc1 0x159c36783310da5) (w 0x159e27986bb0a5a 0x159c30b833f0da5 0x13ce29684f30d76 0x644196836109ad)) (q (w 0x185c14981790dc2 0x23449786d28527 0xb7c0c883470712 0x13bc36784d105c2) (w 0x1b40bc86e10aba 0x135e27986170526 0xac14d857f0b11 0x135c35d8351086a)))))) (q (q (q (q (q (w 0xb7c16e81910ca2 0xa4c036861705c6 0x1b842ae87308527 0x1b8226bc29302f2) (w 0x1fd436d44f389d6 0x1b3c276832d0ac6 0xa4c0c887490a5b 0x5e437084d70d76)) (q (w 0x1b2149c2ff02f3 0xa4c275436186c2 0xa6c2ec84e68527 0xa6e21e83550056) (w 0xa4c370833d0da5 0x139c13385d289af 0x6440f4843d09ae 0x194414986e10996))) (q (q (w 0x135e2f286e884cf 0x1204286455d8a3e 0x159e462806c8ac7 0x1b840bc86cf0aba) (w 0x11243ff457f8526 0x152421c83148b57 0x1f9c36d8617053e 0x1d9a175c39905d6)) (q (w 0xa7c04884390492 0x18d436d88830c2e 0x26742b188ab0fce 0xbac16183a908f6) (w 0x7a40c882f90b56 0x1574036857f0ca2 0xa4c37082670d76 0x2143de429f82f2)))) (q (q (q (w 0x1b429086e90d8e 0x10fc14f40858aba 0x1aec0bc80850d36 0xa4e14986e104ce) (w 0xa7e02e80570b0d 0x1b2175c35700d9 0xd6403641238246 0xd5e1b2806c862b)) (q (w 0x1b21acc3a500d9 0xf84036435b86b6 0xe961d6806c86cb 0x1b2090c12100d9) (w 0xe9c036411d823a 0xbc6178806c874f 0x1b21d4c3a900d9 0xe8c03643ab8756))) (q (q (w 0xbd617a806c8747 0x1b21d6c3cf00d9 0xf8c03643cf87a2 0xf861f2806c87a3) (w 0x1b217cc2f900d9 0xf9c03642fb85f6 0xd8e1b1806c87c7 0x1b2094c12900d9)) (q (w 0xe640364397872e 0xe6e1cd806c8733 0x1b208bc11700d9 0x4440364115822a) (w 0x4ae095806c8223 0x1b2093c12700d9 0xfb403643e587ea 0xfb61f7806c87cf))))) (q (q (q (q (w 0x1b21f7c3f100d9 0xf64180406d87e6 0xdae1ec836a8603 0xda21b6c3d906d9) (w 0x137c37f436987b2 0x386070899887b3 0xe1a04ec4f70139 0x138c3b6438780b2)) (q (w 0xfce0f3881487e3 0x10521fac4e312ad 0x13342f142b98572 0x8fe271823e882b) (w 0x24a2a4c4d512cd 0x79c48e409384ce 0x161e09d86228aff 0x153211ec4e30479))) (q (q (w 0x4a41f245bb89c6 0x124425745c386c6 0x4ac248c0630fde 0x17661f383e501ea) (w 0xb0a2f1c3590a01 0x14044ed85ed8732 0x17f64db86008bdf 0x10fc17c85ab0bdd)) (q (w 0xa4c341822b0aba 0xa4c3d686e08527 0x185c1ae85368527 0x1b84222873109d2) (w 0x178a29bc2930d36 0x21429b455d843e 0x932042c2930d36 0xa4e12781170fde)))) (q (q (q (w 0x13fc280839d0e39 0x26b229bc08513b6 0x132429b86db086e 0xe041ce86cf0692) (w 0xb744ed84ff0a02 0x1b8404286bb05be 0x99c341821f0d4e 0x2152042c0850d76)) (q (w 0xb7617082df05ba 0x107a1cec5a907e9 0x10c416f84e305c6 0xb841fa4537810a) (w 0x17be04286d3067a 0x17bc2d6858d0a6d 0xb7c20f45378da6 0x19422f7c08505c6))) (q (q (w 0x17ba2ffc0850866 0x138c17082df1262 0x11ac135461f810a 0xd6404f84fd0646) (w 0xccc1a086cf0c2e 0x2140bc8683065a 0x14dc35d85ff0c3e 0x1a6a29bc3ad0da6)) (q (w 0x185c367879d008a 0x1a0c1ab831506ca 0x1b84276808502f2 0x93a29bc5370c3f) (w 0x1a0c115850107c2 0x1a0a311c08502f2 0x18d60428179043e 0x1ba431185210d35))))))) (q (q (q (q (q (q (w 0x178a29bc61f0a6e 0x17fc2f7461f8c6a 0xccc19285ad0b1a 0xb8416f861f0d9e) (w 0x1ba22f7c08509c6 0x17be2f7802f0a26 0x17f22ffc35709d9 0x8ac14945fd8856)) (q (w 0x1a0c29b85ef0d36 0x14de04286d302f2 0x14c028804f0bf9 0x1a0c15982b1055e) (w 0x18022f7c08502f2 0x17bc0b583f71242 0x14c028804f0456 0x1a0c15982b1055e))) (q (q (w 0xc942d6858d02f2 0x1b4c27185370672 0xce616f82e1010a 0x1a6a2f7c52b0a6d) (w 0x13aa19cc5ef0672 0xce437085ef8852 0xb7c19783248bfb 0xce4279432f85c2)) (q (w 0x194419b81b489e7 0x1b3c27984510d76 0x5ac2e485af065e 0x1b4c27186db07ee) (w 0x1b842fe8537010a 0xce437087f50672 0x6d618a84ec810b 0x1464374432f8dc2)))) (q (q (q (w 0x21437285df066f 0x194219cc4dd07d6 0x1b94262888b03e6 0x1b6c4aa84dd010a) (w 0x1aec14584dd0672 0xbac37086d30c2e 0xb7c196831506b6 0xf4c374433985c2)) (q (w 0x1b8404286e50a32 0xf9a1f5c3390e8e 0xb0a279c2f50746 0xbe41f3839711ee) (w 0x101c374833909e6 0xcf41954537810a 0x17242d782e105be 0x10ac1fb84db02d6))) (q (q (w 0x13c29b86bb0a46 0xac4157805300a2 0x9e436d83eb0566 0x1e0c370416b8672) (w 0xcae1cb82c284f3 0x21437288f7066d 0x5ae19c816b04f2 0x29d213cc1f3101d)) (q (w 0x5ae19c84f302d6 0x101a14dc1f30535 0x4a41294337810a 0xfae293869a8673) (w 0x149c34d82130525 0xfaa279c0850dca 0x1ba41e784930fde 0x5e404286e5066e))))) (q (q (q (q (w 0x1a0c13386bb05f2 0x5ae197816b09e6 0x5aa0bcc28b0bbd 0x5ae04286e50a4a) (w 0x14402784e30a45 0xacc15882af00a6 0x1a9c19686d30636 0x13b430b86bb0ca2)) (q (w 0x5ac37087490f8e 0x1b6a133c52d02d7 0x13ac15e842905ba 0x99c0b586cf0fd2) (w 0x110435d86d309c6 0x1a9a133c4eb089e 0x5ac36782dd09c6 0x1b6c55686bb0a46))) (q (q (w 0x13ac196842904ce 0x14c028804f09da 0x13e15982b1055e 0x13c370840709ad) (w 0x10cc20f4051810a 0xc942d6858d0ca2 0xb8c16f86d30666 0x136c0b586cf05c2)) (q (w 0x13e028804f0dc2 0x14630680450ccd 0x93a029c2fb0549 0xbd41f240858906) (w 0x99e4f386f482d7 0xabe04687a70ecd 0xad202ac04f00a9 0x13c29942b1809e)))) (q (q (q (w 0x436027810c8567 0x1ea212bc04f04ad 0x13c39d42b5809e 0x13e027807c857b) (w 0x97409a87610619 0xc3a03ec40d081e 0xd6423742dd8662 0x161415842df942a)) (q (w 0x11a40c4426984d2 0xac61d187d1072e 0x23b215bc449056d 0x30c0ee42e193de) (w 0xb8e52a84ec8187 0x24841c081fd00f9 0x10e438b84750ea6 0x22e438b430d8852))) (q (q (w 0x130c3cd845d08ea 0x139c15785d50492 0x6441a684c903e6 0x234186808d0276) (w 0x622186c34d03e6 0x276c235831b86ee 0x1a54115879d09fe 0xc3602286ad061a)) (q (w 0x1ab418689750cf9 0x12f433e430d808a 0x21c0f982e70772 0x10e42de8716865f) (w 0x1d0427386cd0852 0x7cc197872d0baa 0x132c0c8830d0df2 0xcde1a08704865f)))))) (q (q (q (q (q (w 0xcdc197876b0c8d 0x8ac34a432f861a 0x1ab423a832f09fe 0x10cc1ec84e6865f) (w 0x146438243b989ca 0xe5c0c443d98682 0x45c24843eb8746 0xefc0c444078256)) (q (w 0x1102237c3770883 0xfbc1bd8443056e 0xbe415b840708de 0x146437c80450d5a) (w 0x7cc1ec83b90886 0x21dc3a04441898a 0xf6428c84410d9a 0x110629284c503e6))) (q (q (w 0x11be1148123049d 0x1c5c21c88770ecd 0x7cc28c86f90882 0x120e17c84068883) (w 0x4ac08b816100c5 0xac41f241618772 0x1b3438b82eb05f2 0x139c3a084290872)) (q (w 0x149c356816110ee 0x7cc1ec8519098a 0x175a0b0c5250882 0x4a44c742b1806a) (w 0x18a429386ad0773 0x1c121ecc52502c2 0x155422d44418666 0x11244e887f308d2)))) (q (q (q (w 0x12f61cc88e68923 0xb0a26bc5210d3d 0x17b2279c3990752 0xfa43a987a50922) (w 0x14b61a086ec8a47 0x14ce1cc82d311cd 0x1fbc031812b04a5 0x239a29bc513079e)) (q (w 0x44c055455591ee 0x76c00a83710fde 0x84c0ec84f1049e 0x50448d40ab8d0e) (w 0x2ac0f387f50de2 0x1afc30d86ed0056 0x13b2055c655155a 0x2ac062c253018a))) (q (q (w 0x44c05887ee8227 0x942055c6a70156 0x2a7a089c2170246 0x8644bf45858426) (w 0x276c23584bc8b7b 0x2a5225ec4ff0a02 0xafc2dc45fd88f6 0x86c0ba821b03ee)) (q (w 0x45c0958062857f 0x16e62bc84ac8257 0x1be2300c3770a01 0x1a7a15fc2bf02b6) (w 0x144a15fc2bf00be 0xa2c2134617879e 0x109e07c83d48517 0x187e0f6810b1045))))) (q (q (q (q (w 0x8dc31c81031045 0x186c0f6861f097a 0x29b437b87e90caa 0xac51a85610f36) (w 0x7b43538aad0d7e 0x6b4378813d0c36 0x19bc055869f0caa 0x213c329461f857e)) (q (w 0x293c276462382d2 0x27c406d461f8c3e 0x4f430f86f708ca 0x1bb415f866f0caa) (w 0x2ab435f86f10d4e 0x51413184048c3f 0x98e0d6817e828b 0xe0a31ac3a909f9))) (q (q (w 0x136c19e8285123e 0x187c37a86f107ee 0x146437c43838dda 0xdc43f783cf0c7b) (w 0x4a4036861f0dea 0xe0c35f836305f2 0x1bdc11584bc86e3 0x23540b7437186e2)) (q (w 0x17742ea85650f36 0x1bdc10f84bc8ca3 0x1bd41b8869f0a4e 0x8ac12643718c3e) (w 0x1bdc295869f0fde 0x14941b8861f0dea 0x2c41b8861f0dea 0x187c29086f486e3)))) (q (q (q (w 0x119430c86f68cb3 0xafc337888508ba 0x1bd432a81f30de2 0x14b41b8861b0c3e) (w 0xdc430d861f0dea 0xe641d485548cd7 0x194437b84fd06ca 0x2214273845d08ca)) (q (w 0x1be4376828d0682 0x136c26382f90cb2 0xe0c35f842b07ee 0x1bd40f986f1027a) (w 0x6b41b8861b0c3e 0x19bc32a866b0d3e 0x19ac34f852b057e 0x1be215fc61f0dea))) (q (q (w 0xafc12084d70bca 0x13fa1b8c61f0dea 0xdc434f822b0bfa 0x147c37c43838dee) (w 0xe0c3ce837507a6 0x1a7c11584bd057e 0x187c37a86f706e2 0xdc619e8582857f)) (q (w 0x18f21c1c22b0109 0xafc30f86f50346 0x1a7c29386f48347 0x68e30f82bf0346) (w 0x103215fc56102d1 0x102c2ef83e911f6 0x15562f2863c897b 0xfa42aa84eb0de9))))))))) (q (q (q (q (q (q (q (q (w 0x135c45445558346 0x1a7c38e84bd0df2 0x155437b8475136e 0xf4a25ec0b50346) (w 0x16140d14555875a 0x31a25ec4bd0c36 0x12f426b4561823a 0x1be401785e50df2)) (q (w 0x12f625e869f0bca 0x11d42c2c5270ded 0x17f60ad869e8bbf 0x17f430fc21301e5) (w 0x26540b184bc8c7b 0x18f437c8511092a 0x14ac29941638346 0x112c37a863d0df2))) (q (q (w 0x187c34f81a302c6 0x1bd430f869f0b0a 0x12f60d181630896 0x1d4c25e852b0751) (w 0x112c37a85270dee 0x187c34f81a302c6 0x187c34f81a30bbe 0x58c3fa86f482c7)) (q (w 0x2abc48841638346 0xe640c541a38452 0x14ce0908062897b 0xa92296c52d0c35) (w 0xa1401f458585f2 0x16aa01fc43107e2 0xe6438c818905f2 0x1d4c1f487a506b2)))) (q (q (q (w 0x177e1ac84fc8863 0x10c438b463d8df2 0x2122328c4330872 0xd6427e847b08d6) (w 0x19ae22086598df2 0x132c0c885d509ce 0x19ac39146738ca2 0x1e32335c52b0a4e)) (q (w 0x140c33e845d03fe 0x191c35e82250612 0x149c391852b03ca 0xc2417286588613) (w 0x504339872d0cd6 0x19440f284310e2e 0x10c629585270e46 0xc2422e82e50c79))) (q (q (w 0x149c391852b0fc6 0x17742ba85d50f36 0x132c0c881e509ce 0x1af417286f88613) (w 0xc2438b875306b2 0x139c2ee85750862 0x1c8c328819103ca 0xc26265852b0a4e)) (q (w 0xd6435e8a470df1 0x50438b87530702 0x132c0c884e70612 0x149c391865103ca) (w 0x14ac32c84410a56 0xc2633185270e46 0x1e00480070395 0x191a004c0970ac1))))) (q (q (q (q (w 0x5043314431874e 0x15861ec86628883 0x18f617583eb07c9 0x19462ee853d0b49) (w 0x19663e483a114bd 0xbe408e836307c9 0x19ce23584fc8cd7 0x1f82341c46b1409)) (q (w 0x13fa32cc65908d6 0x276c18d41198232 0x1a2e39185011356 0x15dc03b81db0d29) (w 0x2aec2df874d120a 0xcb4382871709a6 0x13ac276844f088a 0x1a2c33e87c70df2))) (q (q (w 0x13fc280845d0702 0x1c8c10c87230cc6 0x60e10a8182888b 0x60c10a81bb01bd) (w 0x37c16b831a81bf 0x5cc02d818881bf 0x3c408f80d9019a 0x37c10a89b9110e)) (q (w 0x5cc167807480b7 0x540c9800b0332 0x12407480cb000a 0x16c06b818d0b2e) (w 0x173410a80df0e6a 0x20d4323805b842a 0x9f203ac4f7041a 0x119440e40d785ea)))) (q (q (q (w 0xc0c49340d98286 0xc541ac83e507ce 0x13a425284fc81bf 0xc54391835901be) (w 0x864189861a81bf 0x39c00880e881e3 0x186444085408023 0x23aa08fc2190a02)) (q (w 0xbe425441838426 0x6bc08680ba831b 0x2ee0bf802b0352 0xf92086c40707dd) (w 0x6be175819385f2 0xfbc1f682f906dd 0xb3e1d6851284fb 0x64403e84291049))) (q (q (w 0x454031407d8996 0x29fc37b4115824e 0xdbe1ba83d48637 0x1c52227c7870d81) (w 0x10b44cb44a58a36 0x1bcc4d844e987ee 0x1c14061813505fe 0x1b3427584ed065a)) (q (w 0x1c5c3a486f91052 0xc1c1b442e385c6 0x149c1ca43698522 0xacc15e85b10102) (w 0x23844ff8373004a 0x101416483fb07f2 0x159439f879b0616 0x174c2ee85d50b52)))))) (q (q (q (q (q (w 0x21dc3a088890e0a 0x132435c860706d2 0x10e40f783490a6a 0xace3908261026a) (w 0x18c004819b0791 0x31c04083870c8e 0xb241fd83f9057a 0xdcc01080250052)) (q (w 0x23844ff830b080a 0x16a42b2873f0f36 0x22242e985dd0baa 0xacc38284dd0e82) (w 0xd24130853500ee 0x13240f786b90c0e 0x2609a87210872 0x28ba014c43f0d99))) (q (q (w 0x9742c2408185c6 0x8415480290512 0x1e6c19489ff0506 0x17742ea85a90aca) (w 0x1c1419984e70ba6 0xc1c0f7808110ee 0x1c8421c83fd0992 0xb8c00486cd026a)) (q (w 0xd8a014c0b10cc6 0x2436680290a56 0xb8c39086630162 0x1cfc0c387948013) (w 0x1d042ea87050053 0x13240f7834904c2 0x151454280528103 0xcc2c2418780c6)))) (q (q (q (w 0xca4141815d000a 0x61c390833310ee 0x17542d4802904ba 0x1c1419984e70ba6) (w 0x7bc43b80810d9a 0x30c39084390992 0x2c433182e30012 0x2617187210a56)) (q (w 0xa3c1c8877b0e45 0x77403b81ef0866 0x25c323815f0e0a 0x27bc17081dd000a) (w 0xb8c39080090e2e 0xa8436640098cc6 0x10e421e84330e2e 0x15940f7825e8053))) (q (q (w 0x4d40e483d90bba 0xd6c1ac82468103 0xa404087230a56 0x27c41781dd03ae) (w 0xb8c39080090df2 0xd2c0c040098cc6 0xcd4232898c8053 0x18343a486788103)) (q (w 0x60627586788187 0x66e33c85ff0c19 0x24a43fa89350ce9 0x19a433882850e12) (w 0x10641ed89528393 0xf04287848b1286 0xfdc0ebc9350cda 0x1fd433a8a8909a6))))) (q (q (q (q (w 0x1c2414281c90cfa 0x19a42758429065a 0xbfc33884ed06ce 0x30c337860d09d6) (w 0x19ba061c19b0cf2 0x19e4028819b836a 0x13aa028c0c3016a 0x66a0e4c2530946)) (q (w 0x604228866910fa 0x19920cdc6790186 0x1440cd82478c3e 0x1443fa867480a3) (w 0x16ea028c6490cf2 0x79c496419b850a 0x19e435381410186 0x19e2150c6690ce2))) (q (q (w 0x1fd433c42a98f8e 0x192415482a10cea 0xac0cd4247848e 0x7b40cb86a70543) (w 0x19e412386670216 0x14406186710676 0x13b20cbc6490cde 0x19e40c0845106d6)) (q (w 0x2d40cb830700a2 0x149c33d40518186 0x19f2061c66700a2 0x199c183815b1406) (w 0x19bc097876e8303 0x19940c080c30ef6 0x144c1d687968187 0x7140038000832f)))) (q (q (q (w 0x7342a488970386 0xc240cb85de8003 0x261a003c5210a56 0x1c33741978266) (w 0x30c293867b0302 0xf52003c0510cce 0xe9c0d740c381f6 0x86404241818246)) (q (w 0x91e3b4854a838b 0x1a154c00d0009 0x246429b42b381e6 0x19ec28c85250cfa) (w 0xacc00380510432 0x61c35a80c6800f 0xd61b18059006a 0x14621e81f311b5))) (q (q (w 0x16621589590511 0x6ba0c3c09f0645 0x109a144c3590906 0x4a406342b386fa) (w 0x50c20142bd86c6 0xd441a786248593 0x2694447862485c3 0x2214325430b838e)) (q (w 0x1ce0398300869f 0x2f206bc2f901ad 0x2f60f481910992 0x512180c1110a65) (w 0x238a0a2c4c7086e 0x150c0164369843e 0xfc423381f105de 0x174c1ff829700ca))))))) (q (q (q (q (q (q (w 0x1724298879b0b1e 0xfdc26384370b8a 0x194c142833d0a56 0x24342db402d827a) (w 0x10dc016840500cb 0xa141fb84db098e 0xb40328144805b 0xa141fb84db086e)) (q (w 0x1960438264805b 0x7020a2c22f000d 0x123c036818f1056 0x67c465811513a2) (w 0x12c425483990752 0xd8c49082f909fa 0xc4297418f889a 0x85610a8006833f))) (q (q (w 0x1a1a14bc8ab000d 0xb4c45d436b836a 0xdcc1d7885086e7 0x257a1b9c6930606) (w 0x1d3440c862f0462 0xa0c32084e90b7e 0x4f4027858b113a 0x11433f8975000e)) (q (w 0x192c01583730d0e 0x13e34985f306a2 0xfdc14284e303ad 0x1a2435382610876) (w 0xd7c34086870f56 0x13b42ff832d06ce 0x1fd434641d787fa 0xdce32581d783ae)))) (q (q (q (w 0x183a0ddc1bb000d 0xa821cac687008a 0x1a1c18a899b0216 0xcb40eb860f008a) (w 0x20a41ca41d78d12 0x75c32542a186ba 0x75e35382a10d02 0x17143cd8a6d0429)) (q (w 0x934288848b0832 0x1a2427182850946 0x10b41fb84eb0c96 0x1fd43468aad0d02) (w 0xa860eb867f0d4e 0x183c48c804f0a6d 0x2ab434082a106e6 0x1fd434681d70cfe))) (q (q (w 0xa14344404f89da 0x14c448a866c83af 0xa8627182850b52 0x24a21aecaad0d01) (w 0x1a1c1b9c285126a 0x17fc276835f0d12 0x137c3fa868d06ba 0x194a1afc04f0d2a)) (q (w 0x1fd434685ad0b1a 0x1a541e383f506ba 0x183c1ae8351009e 0x1a1e3c68906be) (w 0xbc33f81b98372 0xf26272804f0d2a 0xfdc21681d7117d 0x183c1a5864b0056))))) (q (q (q (q (w 0x1a3413084d306be 0xf220ebc35d0fea 0x1fd434681d7027a 0x1a9c1e3836b0c96) (w 0x1a441a0868883af 0x454036435d83ae 0xd8c175839486bf 0x23a41d2863686d7)) (q (w 0xe541d48244872b 0xe5612d860a848b 0x1a9a1e3c7c70d95 0x1fd438a813d1236) (w 0x198438183c70056 0x187402286ec878f 0x5460a880068793 0xb0a1eac0450c41))) (q (q (w 0x52c00343d985ae 0x13d423284fa8297 0xbe42e143db899a 0x1d4c54e871c87eb) (w 0xdd403643f98cba 0xe6c12243fb87ea 0x10661d784fc87ff 0x109e0eb8a450d21)) (q (w 0xd7a228c4330c95 0xd64282435f85f2 0x11e623c800688cf 0x173a111c223000d) (w 0x110c2b74483835e 0xbdc003444382aa 0xb0c1d4885085ef 0x143e16984f28a0b)))) (q (q (q (w 0x143c1d688510585 0x143e28786730a26 0x14ce40f82a10b6d 0x18a40ad86190c21) (w 0x1404279846b0a1e 0xbe421f84068a6b 0x184410c8534880f 0x14d6287862902b6)) (q (w 0x18440ad851d0c51 0x14ce1fb85328a3b 0x238a29bc1b50c35 0x187c30745418432) (w 0x8d611a80068a87 0x14722a4c15b0c21 0x2464095451d9342 0x8bc2f186ec8adf))) (q (q (w 0x23a2117c6a1069a 0x58c53845778746 0x1a2c5c76709ce 0x58c34340e381c6) (w 0x16b623a85de8b1b 0x374318866b0d31 0xbe422684b08b63 0x95612a80068b77)) (q (w 0x24405e83490f99 0xe0434f86310d32 0x1d4c1ac83a5031e 0xd74307418f88ea) (w 0x13dc03a87d686bb 0x5ce0b9800680eb 0x1d9a1b0c36109d9 0x17c00345c38e5e)))))) (q (q (q (q (q (w 0x9e01388e480bf 0x14c43368509083d 0x1a20fc2850b52 0x89c003421b8436) (w 0x8ce1198006844f 0x1a110c221000d 0x53c003422d845a 0x11f623e8006829f)) (q (w 0x1a23fc47f000d 0x664003446d88da 0x6560ca80068333 0x1a243c487000d) (w 0x5f40e040498092 0x55e0be81568383 0x1222023c047000d 0x11c4003448982fa))) (q (q (w 0x11ce239800688e3 0x1a0bbc177000d 0x61400341b38366 0x10e0218006830b) (w 0x1a284c7d5000d 0x202c00345f38fa6 0x19063d780068c1b 0x1a324c87b000d)) (q (w 0x15e400345cd8b9a 0x199643280068af3 0x1a2f4c5e9000d 0x121400342cb8596) (w 0x1060208006890b 0x1a0bac175000d 0x165c00345f18be2 0x12ce25980068b2f)))) (q (q (q (w 0x1a2fcc5f9000d 0x964003466791fe 0x5ee0be817a84b3 0x1a334c9dd000d) (w 0x25d400342398472 0x3de0be80f68cdf 0x1a338c7b7000d 0x105c00345518aa2)) (q (w 0x19ce3478006882f 0x1a33aca51000d 0xc7400346799356 0x5660be8158863b) (w 0x1a041c083000d 0x464003417d94d6 0x54e0a980068233 0x1a33dca99000d))) (q (q (w 0x2aa4003467d90fe 0x16e62dc80068d17 0x1a02dc05b000d 0x8bc003468f912a) (w 0x8be11a867a800f 0x22a22f0c21b0bc1 0x13940da84ed06ae 0x53e0a780048cf7)) (q (w 0x10121eac3d50d49 0x53c0ef469b899a 0x5d4002414f8ce2 0x53e052814e8ce3) (w 0x11cc4fc42338466 0x86e10d81da8d47 0xb8a1eac3d50de1 0x189a171c4e5005e))))) (q (q (q (q (w 0x23c44546b18a3a 0x1ace0c884c70c22 0x2512240c4810c69 0x116a00bc321002e) (w 0x13c4323417782ee 0x79c1a8802b0ffa 0x243a22dc14100ea 0x18a43a480ab1466)) (q (w 0x1a9c366814108b6 0xe24463870488b7 0x18a405581e7011a 0x50422d88290f8e) (w 0x134433180750e2e 0x72654981c88713 0x12544c981a50fb9 0xe240e4c5110392))) (q (q (w 0x26ca1c4c9af0fea 0x6d40b1445b827a 0x24cc30a8635808a 0x14d235ac5ff0392) (w 0x17fc0e489330c6a 0x24cc31a86268d77 0x18d635d85ff0392 0x119402285330c39)) (q (w 0x6d41ea842902c6 0x18d43fa86a709d6 0x24cc2f085ff0d6a 0x1fb42db45338392) (w 0x186c305814109d2 0x13c19686150c3a 0x7241ab83d50a66 0x13a635381b50fea)))) (q (q (q (w 0x1bb435f81411259 0x1a9c274804504b6 0x13941ab897707aa 0x1fd402781c91266) (w 0xc9212dc533036a 0x10142da8295079a 0x15d43cd85af039a 0x6ac231845f004a)) (q (w 0x172c2e285c90362 0x194c31180db1236 0x5041fb81e10322 0x96c2764025850a) (w 0x185402286be81b7 0x6c621a89388357 0x1bc155828d0925 0xd8406d41cd80d6))) (q (q (w 0x189c02286f681b7 0x26f420c82c284b7 0xc96022851c852b 0x186c31c810b0afd) (w 0x25dc0a18395064a 0x139428b804f05d2 0x2ab40d5817d01b6 0x7243fa83d51266)) (q (w 0xb4c5078294809f 0x13c18186af009e 0xc0c061404f8d5e 0x1a6a061c0db0a26) (w 0x14a412d42958e8a 0x724499804f0186 0xf0441b404f81b6 0x36c2f286ed0a26)))))))) (q (q (q (q (q (q (w 0x1fd43788aad0d7e 0x15b2027c04f0e92 0x13e289804f060e 0x21411584a50e2d) (w 0xb8c49985e108b6 0x8ac38140c3809e 0x30c382851b010a 0x30e02782e31266)) (q (w 0x1b34042822b1471 0xd9c0b189330186 0x13c276874905c6 0x36e53b87168187) (w 0x2aa0e4c04f0e09 0x1d2437c42e38e92 0x13941718933005e 0x36c36642e3809e))) (q (q (w 0x13c41481c905c6 0x36c06181d681b7 0x2c43f780c48187 0x30c0178933018b) (w 0x4dc49940c389ca 0x30c02784e5018a 0xce2061c5ff0d4e 0x119425a40c58fde)) (q (w 0x30e3fa80c281b7 0x42c1a8819b0e09 0xac0f680df0d4e 0x22a43e386cd0c52) (w 0x13c272802f0186 0x42e027867a81bf 0x198c085852901bd 0x37e02784e5005e)))) (q (q (q (w 0x1ff2085c1590cdd 0x42c0eb81e70412 0x191c366802b027a 0x1114331832d0cde) (w 0x1fd427686590e2e 0x30c02786290e46 0x15fa09bc0df1266 0xf1a0cdc1050412)) (q (w 0x19120e4c1e71342 0x13c449942e382fa 0x7f412642e981be 0xba417181050afe) (w 0x21f405581c90376 0x37c49980c30282 0xb8e30f81d68393 0x72606f89330392))) (q (q (w 0x178427581590ec5 0x30c4d086ca82b3 0x2ab406f89330392 0x137c1b9861c8393) (w 0x1a9c556861501e2 0x24cc06181c90c4e 0x3c6330813701be 0x24cc09bc0c31341)) (q (w 0x3c607881c981be 0x1c520cdc13b0335 0x24ca174c0f10fea 0x3c417480df023e) (w 0x24cc09b871481e3 0x198208fc7f501be 0x11bc0eb41378392 0x30c313864510fa))))) (q (q (q (q (w 0x21f408581d685d3 0xff406182e90a6a 0xc54055811f026e 0x42e06f893301e2) (w 0xff443e815903ad 0x2ac08f80c30d62 0x37c49980f1062a 0x42e27681370216)) (q (w 0xd8408581c90d95 0x6e449940f181e2 0x83c040410b81be 0x1b12040c0f10216) (w 0xc5405580810fea 0x185406f893309da 0x3c436684f50186 0x13c431986c1009e))) (q (q (w 0x3c428d80df1266 0x206556804f0d9a 0x3c4272838905c5 0x1c1208fc0df1266) (w 0x75c2f0813d127e 0x198c1fb802b10fa 0x984275842905fe 0x47c0da80ab0696)) (q (w 0x18a43fa8717099a 0x37c49980c3009e 0xa208fc08101e2 0x7f41494029841e) (w 0x18ea09bc0df1266 0xac14c828508de 0x564237862a82b3 0x207c2df858f0052)))) (q (q (q (w 0x24cc0eb85e108ca 0x3c408f84f501be 0x98417f84290696 0x11943d140298102) (w 0x37c49980290372 0xa617f808101e2 0x2340f387f715a5 0x1ecc20f859c82b3)) (q (w 0x75c37e846f0c7e 0x196c015810b02b2 0x112c17f84df0052 0x47c06f89330852) (w 0x2041a580f1026e 0x6d4055402989d6 0x146c06f89330052 0x2612014c11f01e2))) (q (q (w 0x1882055c2850662 0x20435380ab0fea 0x30c0278a270c3a 0xa406185370052) (w 0x47c28d80f08053 0x99433e40298052 0x1c82027c71703d6 0x1432040c029066e)) (q (w 0x1fcc0c4828d08ee 0x11341388a690606 0x122055c2eb05f2 0x2c05487bb0286) (w 0x62419182db00ee 0x840e380b507d6 0x2c22484a88017 0x204014872103d6)))))) (q (q (q (q (q (w 0xbe415680ab0e2e 0x10c4191400b85d6 0x622054c077010e 0x1eec0a1847f08da) (w 0xab4010800b0152 0x204014872103d6 0x2ac38b82eb05f2 0x2c139852e8017)) (q (w 0x139c01083c48017 0x644146842b0556 0xa439084cb03d6 0x1c5c17582f90102) (w 0x1532005c00b0156 0xa8c15682830042 0x18f2054c2eb0322 0x139c356842b080e))) (q (q (w 0xbe401487210a4e 0x72a061c0ab0e2e 0xa439081eb0882 0x149c35640df8aea) (w 0x37c04386470302 0x7ac0c880c30bba 0x20401487210996 0x2c16080ab0e2e)) (q (w 0x37e18486ac8187 0x11f40a180590512 0x9740618723137a 0x7ac0c8800b0152) (w 0x20401487210996 0x1c14055871705f2 0x15d43cd80008017 0x198c2ee85d50282)))) (q (q (q (w 0x644303842909ce 0xa4401487210996 0x7ac05587170016 0xc1c04080290e42) (w 0xa418487208017 0x86422e84668153 0x50c06c878d0e46 0x13a061c43703d6)) (q (w 0x16c323404f810e 0x30c0dd804f01b3 0x17742ba80a90d5a 0x7ac0c883fd1116) (w 0x20401487210996 0x198a027c00b0d9a 0x1c842b9855304f2 0x5cc0ca40f18052))) (q (q (w 0x4d4347812b042a 0x191c04380f10396 0x1c840f581bb00b6 0x2c36680810052) (w 0x37c027871708f2 0x198a027c0290e42 0xa439081eb116a 0x13c00586cd0102)) (q (w 0x13e3f781128017 0x48c10b80e70196 0x1dc0438647074e 0x2e05486ad0016) (w 0x191c06fc13b00b5 0x17542ba86d90bd6 0xc3439181610bba 0x11404686ad0cc6))))) (q (q (q (q (w 0x1c840f5800b0df2 0x72a005c0810052 0xa4517408181be 0x5044108a2281bf) (w 0x21c06f832f0e2e 0x149439186590c8e 0xa439081eb0322 0x13fa005c6630016)) (q (w 0x1964323820908fa 0x2c0fe80750e46 0xd340f98a9a8017 0x1c8c0b085dd0a7a) (w 0x198c0148721061a 0x37c237864681bf 0x1a5437c80450d5a 0x2c34a855d0016))) (q (q (w 0x3c630f86ac81bf 0x37c085c7230a4e 0x2c34a80290e42 0x47e292872081bf) (w 0x4de331813d00a1 0x14ac27f822b0d59 0x9a4162818908d6 0x1ae438283270786)) (q (w 0x1c8418680df06a6 0x2c34a86630052 0x159401181370606 0x174c2ee85a90a7a) (w 0x22e420184bb09ce 0x4f421c84c708c2 0x1964323835303e6 0x47c391830d0df2)))) (q (q (q (w 0x198c014872101be 0x4de43b8a22823f 0x7cc08f879b0baa 0xa4390866301be) (w 0x14ac3bc86ac823f 0x5ce03c80b682b3 0x37c1a9897b02b1 0x7cc08f84650e46)) (q (w 0x1c8400586950cc6 0x176c09b411f8052 0x198c0f9811f0aa6 0x47e014872101be) (w 0x37c331852b065d 0x47c38b80290e42 0x1c8c29280de823f 0x47e0148721023e))) (q (q (w 0x8d418681190df1 0x1c8400586950cc6 0x1c8a005c11f0052 0x1c8406f800b0a4a) (w 0x30c34a400b8052 0x1e7438b86cd03fa 0x16b40d785e30906 0x1c8405a83590cde)) (w 0x40c35680fd0052 0x2c32c8647020a 0x1be418686628187 0x30e01487210186))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3969951892490413074949682695337173298691997702),(3,626434233426621491433856925721),(4,1144013821423108161),(5,139646432706585),(7,1026937276964839561),(8,8117414157133615939717),(9,125357748953229),(11,125359158239381),(14,10330573028832560971783),(15,179227241136199),(17,693273020434064477219677478917),(18,11419275126443774322903422020869087841727616983046),(19,732891937394493123879929847825),(20,249),(22,299612623073551259420485754925),(23,8523808833),(26,31243388898245410851887618170328328732775935565909),(30,15839567974),(31,2454463750954030987487599294750776),(32,62871706555237193722404908),(33,86321394720812),(34,5704785945),(35,86321126219820),(36,112710479093804),(37,8449599696438547390597),(38,1693439229918904348),(39,106113476567136),(40,10921017467325892558873),(41,65289410742128094764662880),(42,1783450743219552262),(44,2454463750953772724057869272940580),(45,1144020418761310252),(47,12953493548),(48,103366241001621),(49,11678236816),(50,93091014604860054992822297),(54,999917878492004448),(57,71939794175223253010284641),(58,1143983582973763637),(61,11363649242107258019859),(62,39216870847063552531112351125735907348),(63,65969186560206413511435385841876443142),(64,51180430047650898782510668071121002516),(65,12953264172),(66,12953551001),(69,15385039469420346548229),(71,864774699459485749),(73,2454421655249375169053997819789318),(78,136351522463861),(84,139646432976949),(85,9371977430870598336608),(86,954862088123252885),(93,1814684252313616854414643009074498558115507056178813411334),(94,13872496525718638207017),(95,10330901809199625478152),(97,139654956302361),(98,106113476534368),(103,119857371897885),(107,954878033189175392),(108,1144020416680263708),(109,309515538445300130192728293405),(110,8154023897059201384501),(112,69824693149753),(113,1031444174589952044),(114,8117288054694446530700),(118,930967483902603383740148678697),(120,139650124464192),(121,1581244),(123,1026926272452075557),(131,16980418753),(132,140202430808208),(133,1144052855964942457),(134,70125888882923499357519968),(136,88521357631584),(137,106114684526688),(138,95668317397088),(139,106113677910112),(141,2072757),(142,88521223381088),(144,88521223315552),(145,106113677893728),(146,106113677860966),(147,88520954880096),(148,106113677860960),(149,106114550341728),(153,1400935),(156,107598678076773038303813667),(159,12147990681),(162,139101174472748),(163,113945538611733791479586852),(164,846776246015983644),(165,125905155678252),(167,959370086870917164),(168,127558718234668),(169,1062975420436095020),(171,810738653508698157),(173,1040449),(175,1335398),(176,13873095526462532165657),(177,14228562004),(179,1860053172866441301),(181,990910679035936864),(184,90675745743992145096056868),(185,84628054252200188375670803),(186,12617801772),(187,1071986469458173996),(188,140203102109798),(189,16040419373),(190,2072620),(191,732897075956465328004574511129),(193,103915996053532),(194,97318255829036),(195,8117540287062857916569),(197,16980345013),(198,1071986469257158752),(199,5132016664295949911601649648312361),(200,974901),(201,990910678767501408),(203,1245287),(204,8707709976288884260908),(205,29319144589005041095122969),(206,129758144053350),(207,84122371432550),(209,125907034874013),(210,106114550341785),(213,954873082366459969),(215,990909029500059744),(216,886400735498758529248056123433),(217,106114751782956),(218,16711852128),(221,12953460780),(222,9298131907779999801397),(224,864788446912315437),(226,16980123801),(229,11363464596172608667668),(230,77077581262574693330985105),(233,20771540461079818391499949978736164884),(234,309521885859327508242703425577),(235,16711581748),(264,14610379787920224911388),(266,12953559084),(269,12147916844),(272,12684861484),(273,16980090924),(275,106115557138476),(278,106115556941868),(279,139100368871468),(281,117110136348716),(284,1139539363216203820),(285,12544240881519320178708),(286,31133566493744192247373844),(287,36574286151890077655572536),(289,114852565098906732856778781),(290,8634071641868808749084),(291,15369511093),(292,7647094889566428519304065089568788),(298,106115020095532),(299,262473817026188621641226010630),(300,1044961022262411308),(301,1135023664531472449),(303,89464347867014655639887908),(305,6003892846235696044437797544951833),(306,93091014604860054992822292),(307,9150539907251877355541),(309,1053962173867958469),(316,693282995252812038763859615764),(318,74961592161384212865417312),(319,139103590187110),(323,1134975283939188821),(325,130857454600294),(326,1630311),(327,36573843380488864300204052),(329,12953550944),(330,93394131719678424294916132),(331,139102986444844),(333,299617157098745611293919879193),(335,106114281889949),(336,1022615545308111231651678953545),(340,11074289801),(343,20106967047813607796497034947701538841),(344,110511187370086),(345,14966546529),(346,30529029805961730265759748),(347,1058473471150522470),(348,1053969871523193037),(350,7416460396481895006304),(351,15348159474477140615204),(353,15705260236),(355,129757741752521),(356,107598382910851808959569965),(357,8560320691077555691564),(359,17114554464),(361,2089195),(362,130307497607292),(366,102762974726247580644745236),(367,1139536614437593184),(368,1116976276981882953),(370,93090424349583742737874973),(371,93089354384378223936118804),(373,119311307448416),(375,1513262256791060496),(376,114912724066400),(378,14027432032),(379,130855642210348),(380,14027399264),(381,114912455172192),(384,95668317429856),(389,136349642858549),(392,117110135390236),(393,139102516682940),(395,138553766879285),(397,9297888680411887796308),(398,1031441423663276076),(399,930967483902603384838653673497),(405,1053963823135424608),(412,106114684493920),(423,3651133342791605352123147338809389),(428,139103053717600),(429,119311307055200),(430,98966247776308),(431,8191327256759149731936),(432,16711753824),(433,119310501748832),(434,122610379333728),(436,16980025447),(437,8006792250477536354356),(438,1117012018827821153),(439,122610378850401),(440,20106967047813607870360574085338308644),(447,1736859),(449,139101174407321),(451,1144002826306986102),(459,121510733455456),(460,139103053766752),(461,121510732996704),(462,15237474527328661594185),(463,9298212976966775767068),(465,121510330736736),(466,139103053258848),(467,121510330343520),(468,139103053652064),(469,121509793472608),(470,140202699612256),(472,130857723297937),(473,1053963823134769180),(475,15348087416881559011336),(476,12953264224),(477,12544781373949824663637),(478,51177732276707787242508639621372780564),(479,15369609417),(484,116558433796161),(485,32519705022214498696414602182593541679005374136324),(487,140202699120736),(488,122610379268192),(489,17114579046),(491,139652943790238),(492,130307833176282),(493,114852638899389978756218925),(494,1139547059462307960),(496,122610378874976),(497,122610110832736),(498,990910679237263456),(499,999920078052524128),(500,15638241382),(502,999920078052130912),(503,999920077515260000),(504,113643491678315167596748856),(505,84628386370166254490329113),(506,990902431893364832),(508,1139539363954753638),(509,542283026876006614683136237664),(511,8634071608333704101916),(512,107603732867464549030993956),(513,13134568226422339960868),(515,905329638778912864),(516,1144045712696524903),(517,17114718310),(522,1032479775680835256241600561188),(523,12952854572),(528,8449581673792694001800),(529,15637995622),(530,16040648806),(531,98960409042996),(543,15638012006),(545,1031434827734229094),(547,1117020815994978407),(548,16040943718),(551,977365239832690760),(552,810714460427444276),(553,140203773485158),(555,2454463750953219195617274421780500),(556,1139527266910773404),(560,107598678072269438676475945),(566,15906725932),(567,106115020071008),(568,130307900350508),(569,139104127639596),(572,15906676780),(574,16980484140),(575,15906480172),(576,139103590522976),(578,1031441426414854188),(579,139104127393836),(580,9298226494919463764013),(582,140203772993638),(584,129208187396198),(585,1148532267679088742),(587,109959283810407),(588,17114685615),(589,93091014604860055328497693),(590,1062975419631042662),(591,89070979195029),(593,17114669233),(595,1026932878649893029),(601,990878239953158188),(602,37782916756040582982565917),(604,299614134341569300789526421540),(606,139102919237728),(608,309517654213071936775535353876),(619,954868682642628692),(624,128658230124741),(631,136904768659657),(632,1581213),(633,139103926198368),(642,139103926173792),(644,10537271340),(645,103915995889692),(647,17114832992),(654,16979787800),(657,139103589679200),(662,954846692007157844),(663,1081446),(664,3383655),(666,139098422247448),(668,3481897),(669,11400650838089163898900),(670,3547417),(671,1697921937013669975),(672,16980123751),(673,106113073053720),(674,905319193217540233),(675,1736892),(676,105563317854232),(677,12953493668),(680,66498779238544706290884652),(682,140202430218336),(683,3416349),(684,3514653),(685,139102985224220),(686,139102516584544),(687,309516445692999615979092025385),(688,1693493106324775033),(689,1139536613565079654),(690,3547433),(691,16980287584),(692,3481901),(695,140200685871200),(698,3547445),(699,76170960707363512788156512),(700,11879563308),(701,1026906480504512540),(702,116552594948121),(704,3252551),(705,2454463750953809558981628007882788),(706,7969898772232433369184),(707,2535558722513401578516302172364841),(709,930994987075689089844652736537),(710,14227767348),(711,3514697),(712,139100367978536),(713,1351829),(714,129757741351014),(715,10940031020),(717,9335119974268372779052),(719,9298154428528259072029),(720,2535603288354815978322932368113709),(722,84628386437721898973634585),(724,3383639),(725,1139539913911959654),(728,31904575417028923024812352340765351964),(729,3514721),(730,14647012061241271173124),(732,1071986467646193708),(733,1062975419631140960),(734,16980467905),(737,93393984208777877796618265),(739,14698422429),(742,15772123180),(743,109961364316249),(744,9371846792941266739289),(747,10268835942),(748,70125815077932806009831520),(751,139104060350560),(752,1482796),(753,139102516641888),(754,2089062),(756,106114751643692),(757,93090424327065744601022489),(758,1139539363417915488),(759,2039913),(760,130306758639660),(761,12617900076),(763,130307496837164),(764,139104060407852),(766,116561118486612),(767,16711360608),(768,16980336828),(774,1139540462862344236),(777,954846692007223385),(779,17114062944),(780,16980476097),(783,1581237),(790,299617156545379324476923510804),(795,1053962173263609884),(800,139100368961580),(804,15771869228),(808,113944837563376656460259353),(814,139103590449254),(818,106113610752044),(819,12148056108),(820,10537336876),(821,990902429477445728),(822,12618036868861838139465),(824,12617547820),(825,15771418668),(826,139101174177836),(827,9372008967614943068263),(828,139103993077804),(830,12953452588),(833,139103993077917),(834,14966857905),(837,1139531665762648108),(839,12953321516),(845,107599010100150317097713700),(846,1053968221517553861),(849,76473302842728862150295596),(851,2039910),(857,930988943590302658417379508277),(872,13171443673779413524516),(874,11400556242702826766344),(876,126035128777207018860814356),(878,1053959424484540444),(879,9335169522662314254456),(883,12544330959009425367065),(885,12544330956260780974100),(904,16643973223),(908,9335083942173625352294),(909,1117002665797935145),(910,1139536614034833510),(914,131403519107230),(915,83571004678233),(917,12617949347),(918,3416373),(919,3088693),(921,3449141),(923,139104060186805),(926,1135036309183602716),(927,3416405),(928,930967483902603376592316465193),(929,3481957),(932,16711852185),(933,16980345025),(934,3514709),(935,3121461),(936,614087175341500981041292640301),(937,16980418780),(939,93091014622876103306788909),(940,1062978718166024294),(941,11678195856),(942,299612925157432217084367183897),(947,113643491687322916472946713),(948,15369412773),(949,16979828820),(953,15369470133),(954,15369412756),(955,125908377051289),(956,139101174407316),(958,1062975420436349077),(964,2535558722512516134796365530431500),(965,13909367499717218050116),(966,2454438988526135712069999804194852),(973,3416421),(974,139102986444981),(976,138550545686645),(978,139103792046285),(981,125358554120309),(984,2088985),(985,12544348967910376710169),(988,136353670398069),(989,1785000614852978234564148115701768),(990,16980484314),(991,105563317805113),(997,1139541010738348096),(998,13909259411126936313876),(1000,1062977070777934025),(1004,9150611980239077974053),(1005,1139541012483932224),(1007,299612924825269210624536494116),(1013,1139547061073166456),(1014,1860043276859138121),(1015,12953460894),(1016,702645662898921500),(1017,129208187396292),(1019,125347882704933),(1026,1135012669683114037),(1027,1535792350025670726),(1032,693272114366956623696335413268),(1033,10957852425724612870180),(1035,102762421346446116274118676),(1037,102762421346442267177951261),(1043,623988277804180849720545484853),(1046,930967483902603385389416095785),(1049,17114054800),(1052,864757654882000960),(1053,762606125446910048283285200916),(1055,12544348973408136634388),(1056,1135012667737448512),(1061,2352999700990719381210702102691869),(1062,227807566732758231721431154708),(1068,15385107025613982179396),(1069,15237906886087431356503),(1071,1044956624216260784),(1077,20771540461079818391499949978937630756),(1080,8560284664479895593158),(1081,864757654881828889),(1082,762607638485752462089067536425),(1086,3726625148993387438105),(1088,14832853180),(1090,299614134304675812642107269161),(1092,299617156803692288304013049892),(1095,83571004350517),(1096,930967483902603385390020100121),(1097,83571004612693),(1099,59156893081821415007425472583243833380),(1101,13208945181965146710114),(1103,13208400242012188368997),(1107,105561237413952),(1110,139100837740572),(1111,1117018066141511797),(1114,14622988718104872805160619947348664340),(1116,881448370804924729788666847273),(1117,1053962173263806516),(1119,19275915559573569796012425065751937032),(1120,1117023015085490296),(1121,13134568225872584024105),(1124,77078171270106288245637160),(1125,1053962173263904832),(1128,138546585976897),(1131,128657491853352),(1132,1139514621720789020),(1133,89464347903043452390375449),(1134,1139541008322428956),(1139,1053962173800874068),(1140,1135035763589218428),(1143,954873080286224409),(1145,9335119975917640220700),(1147,17114685662),(1150,1117023014346489900),(1154,102762974726247580644352020),(1155,139102248345788),(1156,102762974703728481855021076),(1160,106115020071060),(1161,107599010100150317097525289),(1163,2190750330402161762012256058769428),(1164,2089135),(1168,16980418748),(1173,2353026940507877405003854155259972),(1179,139102919499964),(1182,12544222867120810532893),(1187,139100904849436),(1188,102763306898245296610058260),(1189,103366240927781),(1190,12544348973407935045657),(1191,2048741273108100101439453707706388),(1192,287228687880555185774088364040),(1197,20106967047814817423504619951154987044),(1200,125356406153333),(1201,534852968530387177594783252633),(1204,299612924972964776347271864349),(1206,13221798050),(1207,15704875053),(1208,1135012663307706397),(1209,954846687443263509),(1211,105563317280821),(1217,812120101642945084477869203524),(1219,1392792),(1221,9298028311789867204636),(1224,954875284611965077),(1231,1540248),(1232,16980123800),(1234,136351521906713),(1236,117108861280405),(1239,12885884992),(1241,3800484190580992712740),(1242,139652943814814),(1245,1117021365079736440),(1253,136351589531692),(1257,15384998937023700443156),(1259,15906676954),(1261,16980222140),(1263,36573806527532013210501156),(1264,933441850868292526219364343828),(1265,864790092622274601),(1266,13909313436727795589156),(1268,93091568200840899285393428),(1269,66800973817955370804969525),(1271,125906229338245),(1276,9335106465120168443968),(1277,117110136389781),(1284,113643491687321266400198681),(1285,1116958684258836505),(1286,1026930674324283433),(1294,16979828890),(1297,930967483902535827544567259161),(1298,9335169522662313795704),(1304,99516809420933),(1312,10940039312),(1313,3590286117003444518744593852080164),(1314,98964167204921),(1317,20106967047813607907218033435537121316),(1323,138553766912117),(1326,7379400247656378327068),(1329,1135012667334598720),(1331,1135043454063018081),(1334,13134644787066249257001),(1335,136352327786593),(1337,864757655418904640),(1344,125358553636981),(1345,113945095817803035383988232),(1347,89464347867014655639887880),(1349,139104127500328),(1353,1319064),(1362,1134990677102043160),(1363,954846693886558237),(1366,2040009),(1368,1116976274834137129),(1370,99516875636776),(1374,136351521972281),(1377,136346489118793),(1380,16980476085),(1384,9298212967625222496380),(1385,1785062513063979080220357192482824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb406fc5d50ac1 0x15940b686628207 0x11423786ac8233 0x1d40408662823f) (w 0x1a540f5808d0206 0x1c840618723023e 0x191c02286ad0052 0x1ecc39f80de8103)) (q (w 0x1c8c01487210e0a 0x14ba040c0810186 0x2ac3668705050a 0x10f412e829904f6) (w 0xa439080ab0d9a 0x38e0a580e281bf 0x10f401581f1150e 0x54c09a82628207))) (q (q (w 0x40c00289d70826 0x15942c780df0606 0x58401585dd0bb6 0x30c39181f10cc6) (w 0x1be405585d10d9a 0x2d401487210102 0x2ec077832681bf 0x68c34a805b0276)) (q (w 0x16a40f9860701a2 0x17742b2853d0ba6 0x1c8c0b0870509ba 0x174406f86ad0186) (w 0x1be405586cd016a 0xa4390800b0102 0x1fc30f869480b7 0x1ae430381a900aa)))) (q (q (q (w 0x1ab40148721098a 0x1e405c4055841e 0x95402a811880f3 0x191c08080ff0aea) (w 0x37c356843d00b6 0x5842ee800b01fa 0x1b3401580c30e46 0x20437c80ab03e6)) (q (w 0x1a3a02ac0290e42 0x15434a808705ce 0x17742ba805b0c8e 0xa439081f302c2) (w 0x30c391800b01fa 0x2e33180df0d5a 0x4f4232820f0829 0x1c84061810a80ab))) (q (q (w 0x21c06c405b8052 0x50444b81cb08ca 0x1ab402d869500ea 0x17542ba879b0a4e) (w 0x7cc21c81610bba 0x131400587170cc6 0xa439080c30e46 0x1c8406187230a4a)) (q (w 0x494332400b8052 0x11ac440863680b7 0x8640c5861913b6 0x17543cd840080eb) (w 0x7a40148643009a 0x190c31f862b0af6 0x1d603a862f0052 0xff403fc8dd0c31))))) (q (q (q (q (w 0xda4317407580ea 0x190c0f4862a8103 0x4ec31540ab8052 0x17742ba86090bd6) (w 0xa432180ab009a 0x190c20b820b0fe2 0x1d603a86450052 0x18ba05cc56f04a5)) (q (w 0x60a03ac0750c3e 0x149c32140bb8482 0x1d431880c38052 0x16a401a806281b3) (w 0xd62ea873f0ba6 0xf9206fc9190229 0xeb4122863705e2 0xf92077c4990a26))) (q (q (w 0x151417d80530776 0xccc06f80ef00c6 0x13241b1863b051a 0x11430480290c86) (w 0x3640ad86470c2e 0xca2029c0750c62 0x18cc1a4863b14ba 0x174c2d484db00a6)) (q (w 0x79402685d50e7e 0xa432180750c62 0x18c401486430a56 0x364322808100ea) (w 0x1d6183854680a7 0x14c0ad85e50c8d 0x18c410c80748103 0x4a433240758102)))) (q (q (q (w 0x179428c86468103 0x190c03a864500a6 0x89c14940538052 0x36604d852e80eb) (w 0x18e423d846b0db9 0x14ac2ef40df80a6 0x18e4061864501be 0x18c4014864300a6)) (q (w 0x2ac05d862e8187 0x182404f81db0186 0x14c31c862b03e6 0xa432180ab0c5e) (w 0x2ee15c86368157 0x1fe1fe807f0185 0x37e01486430e7a 0x146432385250171))) (q (q (w 0xa4321807f0c8a 0x128c05d40b98186 0x2e40df81b70212 0x191428c864701be) (w 0x18e4014864300fe 0x227a03fc0c300a6 0x14c4245863b09ba 0x10ac055804d0ba6)) (q (w 0xa432185110816 0xeca026c07f0c7e 0x18e427f850108d6 0x1912029c64500a6) (w 0x190c06182190a32 0x1fe02686470052 0x191c03f851900a5 0x1360148643009a)))))) (q (q (q (q (q (w 0x132029c12b0d1d 0x2444026407f827e 0x186026822900c2 0x18a2055c2330099) (w 0x1a2a004c0090016 0x48c02640b98752 0x2600480f08177 0x30e17584070325)) (q (w 0x124206fc14f0099 0x2440e940ef87d2 0x3c610684d10722 0x2600480a90d29) (w 0x21429282190e45 0x2c31480090d5a 0x18a41dc80290e42 0x2600486ad0016))) (q (q (w 0x132005c4f10099 0x1dac02640a9874e 0x132080c20901ff 0x2640264103845a) (w 0xf944da806c8133 0x2e42f685008213 0x13205cc1450cf2 0x166c27f410b823a)) (q (w 0x99208cc5010732 0x10e4326411f8122 0x4960ad88408247 0x140c0fe88750c99) (w 0xb24202845d0986 0x50c26a85d50f36 0x193209bc261086e 0x19ac34c8137017a)))) (q (q (q (w 0x1340ad8125074a 0x3b209bc0090a3e 0x3b626a819103d2 0x193209fc3a50cd5) (w 0x4dc39685d501da 0x1a6209bc00902b6 0x4dc1a28349027e 0x240ad8125009a)) (q (w 0x4de0ad864c824b 0x7a4076872f04c9 0x49441c8091026e 0x36a092c00902b6) (w 0x179400440db8286 0x56c2aa8008826f 0x4fe1cc879d0c9a 0x19820a7c2f90925))) (q (q (w 0x67c3df41598a4e 0x3451841618482 0x9043df81610072 0x31a006c4e5157a) (w 0x49a01ccabd01b2 0x3401c85d70a56 0x3627282410f7e 0x25b415684230549)) (q (w 0x175c038800303ba 0x26c0068033018e 0x9043df84e5157a 0x4bc15440038a5e) (w 0x13940ee8abc801b 0x9043df800d0182 0x4bc4b68584801b 0xc146800d0a56))))) (q (q (q (q (w 0xe62728abd03ba 0x562038c5250cc1 0x98409a802d0c82 0xc3ba865b1366) (w 0x2af432b80390c9e 0xf8428940c189ca 0xb4295825d0646 0x30432a81dd156a)) (q (w 0x148400480390c9e 0x31c3ba86570cb6 0x9043df8003001a 0x8f201cc4e5157a) (w 0x49c0b540c18666 0xa9400b82810a56 0xff4060864f05fa 0x145208077001a))) (q (q (w 0x27c32a80b10136 0x2af412087bf0072 0x5e001828d09ca 0x201a060c28d0841) (w 0xe043a940d98666 0x3644a486eb0cc2 0x196c060864f050a 0x1dc00684db002e)) (q (w 0x19545208097009a 0xe404d8005013e 0x9043df80b10006 0xe32b84e5157a) (w 0xd941cc88f711ad 0x3600487530902 0x4fc1b28a8b09f9 0x196c130802d07a6)))) (q (q (q (w 0x19843278591001a 0x24295852706c6 0x9043df8abd01c2 0x3632b800309ca) (w 0x1efc001852b06b5 0xe00686550482 0x1932006c5ff0c15 0x87c0ac40178426)) (q (w 0xa432f4017802e 0x1cac00bc017005b 0x76c0ec8015000a 0x2940264039802e) (w 0x29601786a88137 0xffa060ca630d51 0x27ac35540d981a2 0x75c34840e18cfe))) (q (q (w 0xcd4260884c824f 0x149c312413f811a 0xb4c06c41618052 0x24172804d0cd6) (w 0xf24350416d82b6 0x60e0d586988303 0x10ac26d84c712b5 0x6562be864c8313)) (q (w 0x1e3425c82af0201 0x50c26e834103d6 0x1d9c0468248833f 0x10fc2d541a3869a) (w 0x16f428241a985f2 0x6de19887008357 0x196a0dcc0891209 0xf5a0e4c42b0866))))))) (q (q (q (q (q (q (w 0x56c35241d381f6 0x14d404781a283cb 0x2426c81250286 0x89e2358ac883e3) (w 0x19fc4f1814100b1 0xd243268227098e 0x13640ad869904c2 0x240f28029014a)) (q (w 0x11ac2ef85fd0a1e 0x19da02cc50f0012 0xb0c23d82f5088e 0x143c01481ab00b2) (w 0x56c0f8867e80b3 0x135c0f8c00903ca 0x10a42ef8223044f 0x13cc23d85030cee))) (q (q (w 0xa40d580a50586 0x16417c850f0012 0x794215822680b3 0x143c0048029014a) (w 0x6ac2ef84ff0446 0x2b2202cc05908d6 0x240d5815b0fb6 0x2b2202cc0590a1e)) (q (w 0x1f2113c05908ea 0x23e29a808f069a 0x244047818f0c99 0xe04052869f0cfe) (w 0x1d4c1d2804d06b2 0x7f428780090052 0x89c290847509fe 0xa40d580a500b2)))) (q (q (q (w 0x148c02cc50f0012 0x278c048862c811f 0x13643268ac90cfe 0x56c34c834903ca) (w 0x23c02c81a90bfa 0x2401481ab014a 0x13f41d2804d0a1e 0x10e40f8822280b3)) (q (w 0x140c0f28029014a 0x143c004805909e6 0x56c32681ab011e 0x135c0d5850f0012) (w 0x143c0048029014a 0x13cc281821f0356 0x1663de85df00b2 0x132047c47d09f9))) (q (q (w 0x12f402c418f844a 0x1641cc84fc8353 0x39654980e48357 0x6ac22e8123033d) (w 0x2944b081250a6a 0x1641cc875303ca 0x19fc28780090052 0x1a842b3869f0352)) (q (w 0x56c02c8399011e 0xd3a047c50f0012 0xc2a091c68d06ba 0x1d2c04741258052) (w 0x17aa02cc0590732 0x21c343419f8b86 0x171c02641a98112 0xfdc15087008357))))) (q (q (q (q (w 0x2940048555085a 0x253c32f41e58052 0x83404887010662 0x2c01480590e3e) (w 0x79601486c903ca 0xa4364823b0e01 0x85c05241f18b3a 0xeb41be800901ce)) (q (w 0x10b44c140e78736 0x171c05280090aaa 0xcc407383ef05da 0x13408e839b0e02) (w 0x7c403b82670122 0x98418381e50b12 0x22073c0290d92 0x47601480a5059e))) (q (q (w 0xa405288330011 0x20ec12e829483cb 0xfdc1468087054a 0x1ac0a78429009a) (w 0x79403781cd0242 0xbac0d783e701ea 0x29400484cd05f2 0x50402c871f0406)) (q (w 0x1aa431280450dea 0x2464004406f8052 0x19a4169896e829f 0xcfc4a8804d130e) (w 0x16438f84cd0e02 0x1b24312802b0282 0x29400488c900de 0x26ea037c0290d52)))) (q (q (q (w 0x1bd403783a305a6 0x2940048625008a 0x1be08e80290d52 0x2940e6c2d30011) (w 0x144400441e58052 0x89601480a503e3 0x5ac1e782d112c5 0x89424a811506be)) (q (w 0x1bc052800906c6 0xa40f289bb05ea 0x1b22037c28d023a 0x1adc217806f004a) (w 0x1aa410184cd0c06 0x197c38080590e3e 0x29400485e50052 0x96c35540258052))) (q (q (w 0x47605a85ce80df 0x10f40f2c0590d95 0x89e06c804c844b 0x132114c15b0011) (w 0x147c004422d8742 0x16428c87148467 0x1b407d8108846b 0x24119823481f7)) (q (w 0x149436541098872 0x8ee28c8008846b 0x16411ec5190ded 0x6ec2fb85ba848b) (w 0x1bac2d3857505ce 0x36402680910e06 0x37411282f9056e 0x7a421984290702)))))) (q (q (q (q (q (w 0x59c38140d980b2 0x4ec17384b50ad6 0x2440f4845d08f2 0x59c34284b082cf) (w 0xf041f2832d00b2 0x59e20382f907de 0x59c02685c703a5 0x59e20382f907de)) (q (w 0x3640b385190d95 0x8cc122822900b2 0x2421e84330212 0x13c02640d98852) (w 0x16428c869282cf 0x187c11980d903a7 0x16442040d98012 0x8a406c851f0467))) (q (q (w 0xc0c16a40d98012 0x1cc15b42558fa2 0x11d41fc82770892 0x95436582250cba) (w 0x10cc08480d90476 0x1c4a06cc429087a 0x42601486c90876 0x42401483031181)) (q (w 0x1124270422581b2 0x1c6c112828b081a 0x36408484290052 0x8ee2388152844b) (w 0x956112842909dd 0x954354821907b9 0x364533822901b2 0x192131c00904aa)))) (q (q (q (w 0x3ea132c127134a 0xbac11486a9080e 0x95406c822504c6 0x3ee112826305f2) (w 0x98e18188c1058d 0x1c4a134c28d054d 0x95407d842f04c6 0x1c7a07dc0d9044a)) (q (w 0x1d3c1734107820e 0x89622e847909f6 0x4ec02e84b502cd 0x117423c84690812) (w 0x59e17c85bb095e 0x32c1538011006d 0x1341c0825d042e 0x1d343d989051212))) (q (q (w 0x4ec10585eb0ae6 0x1fbc0df81bb022e 0x146c19a82f902ce 0xc2c133828d0e02) (w 0x26bc00484290c4a 0x3ec3dc86f50452 0x217a008c0d9024e 0xfd403683750d0a)) (q (w 0x146c17c812906c6 0x2421481070022 0x91c06c8229135e 0x13ac11480d9135e) (w 0x57c4b640118852 0x230401bc40f081a 0x101c17c83ee820f 0xdc23a871f0a36))))) (q (q (q (q (w 0x24083837706f6 0x442f782290d52 0xc2a008c42901b2 0x1aa43b98127010a) (w 0x92a01bc0d90452 0x6442eb8387037e 0x82c07e88b4820f 0xd2c04682cb049e)) (q (w 0x59c083862482cf 0x248438f86f50d92 0x41c3b98126820f 0x1aa438d8429006e) (w 0x36407d80110452 0x97429d81ca806f 0xe442ca840d026a 0xe4404882250122))) (q (q (w 0x41e00484f5099e 0x41c0b3c2170099 0x84c09386f503fa 0x1c6c11486a9006e) (w 0x36421480fb0022 0x11740db84b4820f 0x85c01e804d024e 0x1b24109810702ca)) (q (w 0x3ec37a82290d52 0xdc06c80110e36 0x1c7c3d28718806f 0x1c6c07d8429006e) (w 0x4601480d90022 0x1a0c1188a250a01 0xf649e8700806f 0x3642f780fb0dea)))) (q (q (q (w 0x13417385730e9a 0x1c7c0be830b006e 0x3ec05a82670a36 0x36400482290d52) (w 0x5c414f41078bde 0x44c0278569034e 0x36c0e5804d0ae2 0xcd4347820b08ca)) (q (w 0x101c02c871f0e02 0xc2c1338141020e 0x1bd411486a90212 0x364389842f01f6) (w 0x4605a80110bde 0x1c7c22c80370e3d 0xa4c28d8037824e 0x4409386a90426))) (q (q (w 0x364004822901f6 0x146c06240118bde 0x71438f404f8162 0x13c38f40fb8a36) (w 0x1aa400480fb00b2 0x36400886250452 0x132008c5e50bde 0x10bc008404f81d6)) (q (w 0x1ce03984a88023 0x36649e881b089d 0xb9a075ca81115d 0x23407f40fb810e) (w 0xae416140ff810e 0xc0c138844d0fe6 0x149c02c86f6820f 0xa437a41138a56)))))))) (q (q (q (q (q (q (q (w 0x132089c11302cb 0x8840264171843a 0x85e2898008836f 0xfea10ec2bb0571) (w 0x8961b182f90252 0x424130881302d1 0x132114c7130d92 0x51411881431096)) (q (w 0x91e26184b703fa 0x26a4002804701c9 0x1340ff859704b6 0x18a072c2030402) (w 0x17341cf42558be6 0x96c0fe830701ca 0x39610181ff0402 0x80402681ff0c91))) (q (q (w 0x104168801a84b7 0x7d40188ad1059a 0x1402385090966 0x96c0268597093e) (w 0x80c0ff81fd01ca 0x13450e801b8402 0x33411c40318402 0x13400d81ff0062)) (q (w 0x1340ff86490402 0x14ac312401b8402 0xc608980450a6a 0xb0a020c3af0d15) (w 0x33611180410b9a 0x332072c0290c49 0xd0437e40cd8606 0x5044f080ec83fb)))) (q (q (q (w 0xd0433084cb0036 0x149c295808f11a2 0x1c520ffc0870482 0x904293852b011e) (w 0xc020ffc1ff0403 0x165c00285510be6 0x11408983a70442 0x7fe29581ff009a)) (q (w 0x10ac245803f0001 0x148400485e50a22 0x50c26580450322 0x14ac04785270c0a) (w 0x8043ab84c30482 0x1e6c00d81ff03c6 0x23c29387030baa 0x1982000c2410a56))) (q (q (w 0x149c00081e381da 0x904100852b011e 0x1cb42ea81e28003 0x14ac04785270002) (w 0x1c0a000c2410402 0x23c00081e38682 0x612085270a56 0x5e2047c3ad0011)) (q (w 0x14840048107032e 0x1140898001016a 0x5e6014871e8003 0x401787b10011) (w 0x65e180804c8003 0x61a0ffc0290d91 0x44c34f418786b6 0xe0f780028407))))) (q (q (q (q (w 0x1faa084ca0d0211 0x5144c542218052 0x676235819c8473 0x23f2120c0291181) (w 0xa41ee425b8052 0x9ce1f482b684c7 0x80a07dc1e701f5 0x7cc0bf4277852e)) (q (w 0x9ee04886d882ff 0x21d2140c1f31445 0x136c18f42838996 0x9e61aa82788513) (w 0xd7a12cc14b04b1 0x138c0d8428b86c6 0xa5641388048363 0xfa14cc20b0b0d))) (q (q (w 0x7a41de403f89c6 0xa8626482ae853f 0x1a13ec02904f9 0x134c49540078682) (w 0x48e0918126854f 0x68a01bc029006d 0x45401a41a38322 0xaa62058008806b)) (q (w 0x22156c48f0011 0x123400442af892a 0xae62298008856f 0x22160c3cf0011) (w 0x141c1eb40098a2a 0x32e065804c858b 0x132163c3b50099 0x25c02640498092)))) (q (q (q (w 0x8c6118804c812f 0x13211bc2370099 0x28c02640a18142 0x25604a804c8147) (w 0x132023c0470099 0x43c02640438086 0xb261cd804c821f 0x132165c3ab0099)) (q (w 0x48402642cd874a 0x446088804c8243 0x2ba026c0e90099 0x34409640af81a2) (w 0x3a622382a881a3 0x122c15483f7007d 0x12b407484b0825b 0x16e2074c2eb07c6))) (q (q (w 0xb241f742cf88da 0xb2c46542d38242 0xba604a800485c7 0xbc61e0866d0d41) (w 0x1217ac3c1042d 0x25406342fb8142 0x166a019c52f0066 0x1a8c27f40958606)) (q (w 0xacc10b40c78a02 0x5d60db817485fb 0xbfe04c80a90645 0x7c2051c0a30ce1) (w 0x11540f842b98572 0x12184c8cb0603 0x2440c7430d808e 0x3b422e82490a06)))))) (q (q (q (q (q (w 0x1a9421c81410f1a 0x1aa41a281e90ea6 0x70218ac0590052 0x11243ac81a10762) (w 0xb1c465819d0ce6 0x1f3421f8091045a 0x1e34076869908ba 0x17d421c81410126)) (q (w 0xa4354834503d2 0x24e18a838100b2 0xb0c0ab81310339 0x640488947045a) (w 0x197403e87a51242 0x1a943e583e904fe 0xd1418a83810126 0xa435481e9038e))) (q (q (w 0x147c0f8401980b2 0xa435489f90892 0x6600c820300b2 0x13f422e8a730f19) (w 0x1d4c35284390282 0x1aa40f480590032 0x146409b40198052 0x6435580290d52)) (q (w 0x1f61c889688033 0x32c026818503f1 0x72c07f8a628127 0x50414085dd0aea) (w 0xa435481e90322 0x17742b280508263 0x55e21f818c80a3 0x12c41f781110af1)))) (q (q (q (w 0xbec021804e830b 0x67602c86aa831b 0x68602c851f024d 0xe041c582310a05) (w 0x8c4163850283f3 0x864042812484ff 0x169c2ba811f058f 0x16423d827f1036)) (q (w 0x744041830a862b 0x10a409a84050986 0x241c16c84b10332 0xc5411182970376) (w 0x169c2d185750e86 0x11ec13f881b0122 0xb0c13080590052 0x4d428f8712826b))) (q (q (w 0xa438e80eb00b2 0x9fe28f8058826b 0x68409a80290dea 0x68628f81fe826b) (w 0x276a09ac059026a 0x4d609a82c30456 0x11ac048823109fd 0x10141238084852f)) (q (w 0xa5c40b85a30e86 0x7e41a187d90c4a 0x1bd432f887d04c2 0x3ac13f81270e26) (w 0x10a439b80290e3a 0x16415d844900e6 0x212075c13508d6 0x7e604881358462))))) (q (q (q (q (w 0x3ae02c80eb0341 0x4d20d0c1a100b1 0x21f448b86250716 0xa428f87130dea) (w 0x11f43fb845d00b2 0x1bd40fc8266826b 0x4d609a827f0052 0x4d410c88810a05)) (q (w 0x4d413f8036826b 0x684075871d09ee 0xa428f865e806f 0x1ca01bc03700b2) (w 0x11d41f487a50892 0x98a039c05907f2 0xdc13f80eb8432 0x49c1158262806f))) (q (q (w 0x2141b682a2826b 0x11ec13784a9084a 0x16401485ab0586 0x16f41614085887e) (w 0xdc002808505e6 0xde300815f0626 0x3e151800f0555 0x7643bc8015154d)) (q (w 0x4dc10c8036810b 0x7cc00b8292806f 0x1efc2a18029134a 0x1aa20d0c0290616) (w 0x197c07281ed0c3e 0xa418581a1024e 0x26ea0ecc3b90343 0x76405283770602)))) (q (q (q (w 0xc220ecc2d70052 0x1aac28c82d706ee 0xee402c81d90006 0xabc00441a18342) (w 0x39402286a883b3 0xd2430a41f98052 0x984153424791de 0x9fe23483d884df)) (q (w 0xa41cb80e70de9 0xb042f383da81cf 0xbac132806d0e66 0x39409f86f50152) (w 0x1fbc20387010772 0x10a432f84af085e 0x50c105845510d6 0x11741c0825b1376))) (q (q (w 0x49c17c81a105ae 0x16438f861f013a 0x1c02149c0290e26 0x83414bc0e5027e) (w 0xe5c16482250dea 0x68422e83810526 0xa438f861f024e 0xa5c37a429380b2)) (q (w 0x904083820b044a 0x187c093829308f2 0x1c7c0d0845d0702 0x197a112c0590052) (w 0xb74380429385ce 0x24414985730e9a 0x187c0934297899e 0xe5c16486f5052e))))))) (q (q (q (q (q (q (w 0x6841c084790482 0x89436480590e3e 0xdd410b42978052 0x1c4c07381268547) (w 0x29411282970c3e 0x39e0d080290546 0x50c435843b0cbd 0x1b2430f81270416)) (q (w 0x11741c080a5044a 0x1c4c266825b0342 0xa438f80e70482 0x26ec22a81f100b2) (w 0x39e16b802901ce 0x1222112c0590cc1 0x96e02c82d70602 0xb0a14bc14310d5))) (q (q (w 0x139a12dc25b08da 0xaee26e82ab8f16 0x175427384bb054d 0x10dc1a4826110b2) (w 0x295c36587150dee 0x644137858c85b3 0x149c326426f8976 0xbce160800885bb)) (q (w 0xb043f743018fde 0xb5c13f825a8613 0x114089425b8546 0x9fe00c864c8227) (w 0xc4e12d851901cd 0xc56273833d0e05 0x1b2c21b8a5709b2 0xc7e02c82d50e2a)))) (q (q (q (w 0x1a4c30f825f0d55 0x1e6c45c84c30936 0x17742ea85750aca 0x96c330813d063e) (w 0x1b2c21b8a570be2 0xb5416c80a90e2a 0x68407383770626 0x97e02c838108ba)) (q (w 0x4a403686850671 0xb5c2cf82eb05f2 0xb6612f805906ee 0x1e3416c81e30c4d) (w 0x117430f86930412 0x4f407384390342 0x16416a87150cc2 0xb661bb83130be2))) (q (q (w 0x12e430f82a10d25 0x13640d0845d069a 0x4f4073843904b6 0x17c416a87150cc2) (w 0xb6405486f706ee 0x1c0a18fc31300b2 0x10fc2e9800f10b6 0xbe452b888509ce)) (q (w 0xa1c02c87150872 0x189c1b1806d0782 0x2a405d86f7063e 0x68422e866105b2) (w 0x17c4073825b09b2 0xb5c1bb831305aa 0x3e12f82f900b2 0xc4c007815b0d55))))) (q (q (q (q (w 0x5a2007c05904b6 0x164014871f0872 0x14450440e7827a 0x55c365813d00a3) (w 0x1c7c26c800f0892 0xe8c1cb88e90052 0x69c19c41a180b2 0xc52073c56501ce)) (q (w 0x68431380e70bba 0x56c35584d9098e 0x11240ab86cb086e 0x3c1d1839711d2) (w 0x198402c80290e3e 0x23a422481f100b2 0x39e02c83a3072e 0xd2413082bb0e05))) (q (q (w 0xe040ab86cb086e 0xa438f84c7001e 0x68602c80e70dee 0x10dc1a482610555) (w 0x8415e425f898e 0x2242b2862702de 0x139c14785dd00ee 0x69c1998439027a)) (q (w 0x10fc25887030cc2 0x89c12f86cb05f2 0x112426c815b0d56 0x39c37b81a10552) (w 0x1c7c263800f0702 0x226a073c0590052 0x14c41fb842b09b6 0x12b20b7c0290e3e)))) (q (q (q (w 0x139c2e9816f1486 0x1c7c21584db098e 0xa1c330813d0052 0x164014871f001e) (w 0x1c0a073c2f901ce 0x5be1b186270372 0x13a0d0c3211321 0x3e416240138026)) (q (w 0x26e04d81da81f3 0xbfa0dcc18f0a01 0x11c33840138026 0x64441640478472) (w 0x6fe0df825283b7 0x8e635080010d11 0x22129c3970aed 0x4a4036425f8552))) (q (q (w 0xaae28c80a4850f 0x14643558a6f00b1 0xb160ad8029014a 0xb5e0db80cb03ed) (w 0x12ba16cc30d009d 0x28340e482f90552 0xab416741c98852 0x61c097896c85ff)) (q (w 0x1c4a097c09f03ba 0x806100830d8052 0x1a9218ac2cd0a01 0x4aa18fc2010c3e) (w 0x6ce126824f0366 0x93c08785e90499 0x7241548300821f 0x7144d041c98866)))))) (q (q (q (q (q (w 0x67e0c8819e838b 0x1882180c9370585 0xc7c34680010bfe 0x71410086a48643) (w 0x28e051804e8403 0x2a41ad80990025 0x24e04985e88027 0x80438a85250619)) (q (w 0x43e081810e861b 0xc9605d8167049d 0x1c5419085270e25 0x73416143218402) (w 0xc9e1f6816b011e 0xc94190c3210d49 0x14643894329861a 0x23c1358962865f))) (q (q (w 0x85c15782ad0582 0xcd617c836303e2 0x176219bc2c10515 0xbe421f81570626) (w 0x6ce10a81b28627 0x3f4347433f8642 0x7f4273427984f2 0x188407d872d0baa)) (q (w 0x7a40e4833f0772 0x196c19080290e26 0x1a3410083170322 0x4520e4c329063e) (w 0xa419741fd856e 0xc340e482010e2a 0x8a2100c0250393 0x197c0d6813d08ca)))) (q (q (q (w 0x49c2f085ff0d52 0x1b42114c1c90402 0xab40ab8a6d085e 0xb24165800f1376) (w 0x42c1b182f907ca 0x4a15bc1ad027a 0xadc114816302e2 0x17842ff86a90cbe)) (q (w 0x42c0e48201024e 0x277c14a801882c7 0x3760a084f701ba 0x15e4156846d0955) (w 0xb0404782c3088e 0xa541f6816b04fe 0x37410180a906b6 0x193427284f70d32))) (q (q (w 0x3760e4810b02c6 0x16c41f280a90405 0x374148836305f2 0x52206ec1630216) (w 0x37433f81498a16 0x1194453888881bb 0xccc44281568453 0x3c46586a1055a)) (q (w 0xbe41f282c90596 0x42c114869906c6 0x232a114c1c908ca 0xfb40478291839a) (w 0xd6c054810b02d6 0x37407b82290406 0x18a06ec1630c9a 0x3de28585f305ae))))) (q (q (q (q (w 0x42c0d781b70025 0x149c06e40138152 0xb342ad40dd82c6 0x8dc28041638cc2) (w 0x17fc38f82cd0453 0x3741008237824e 0x1aac4a38118856f 0x2f40a387de8233)) (q (w 0x10e426382610692 0xccc07640bd8282 0x5b439685d50e06 0x4c37b80bd0d96) (w 0x46400d814100b2 0x4e0e480dd056e 0x2ac34989470bc5 0x1b2c4ef81368037))) (q (q (w 0x25c0e4894b00b2 0xb0417f40bd8a16 0xbe41f2806d044e 0x16434980bd06c6) (w 0x42c009801b0406 0x3740b182b701ba 0x1c0c26e85828027 0x131c365834900b2)) (q (w 0x6e02c813d0872 0xd8c17c80e707c9 0xd6c193401b8036 0x6b400d82030152) (w 0x42c0e480590d56 0x89400982b701ba 0x4072401381ba 0x7e405582028037)))) (q (q (q (w 0x2f600d812680db 0x1b600989af00da 0x142c0ba818d01ed 0x444090825481bb) (w 0x80a06ec0dd01cf 0x13e44e940df81be 0x1d9c15085d50972 0x644046834d033e)) (q (w 0x4740c4813681ef 0x11fc46541198c22 0x23c15782cf0b72 0x4841f38063028f) (w 0x6bc17c82eb0222 0xa1412f41638152 0x8e41f782ed0536 0x131c272832701d2))) (q (q (w 0x69c0db80e70392 0x11742ee856502fe 0x58c34c81190d66 0x50407b82030152) (w 0x1b421c81c70322 0x1aac00986110392 0xbe417985b881cf 0x1a8415d82610d32)) (q (w 0xb2c00782c3055a 0xd3426383810592 0x142c21c80dd0c22 0x39c33f850b01be) (w 0x37e03680130392 0x6440a084b90541 0x178c33f845d0406 0x251c00382290a06))))))))) (q (q (q (q (q (q (q (q (w 0x4c30880df059a 0x1e0e4806d0872 0x11429a852700dd 0x48405140df860e) (w 0x17cc16b80630086 0x37c10180a9036e 0x1e009806d000e 0x80a021c5350c4d)) (q (w 0x5c400981f90136 0x26bc009801b024e 0x16042cc82ee8037 0x163c00f8027053a) (w 0x16fc45f838f0aca 0x12ec26e826f0b82 0xac13088890806 0x221421c84c7027a))) (q (q (w 0x1d9a00fc465069a 0x12bc0d389e5114e 0x7c34c82f9087e 0x80c1a688850552) (w 0x7e2328439027a 0x1a6435084dd00a1 0x2792013c611027a 0x10fc27384af034e)) (q (w 0x229c35087510682 0x4440908063055e 0x2a401382f9035e 0x1c09e8465003e) (w 0x6c21c84c709ca 0x67400986110392 0x13741a08582803f 0x10c02c80278e06)))) (q (q (q (w 0x10e400f81ad0a4e 0x1c09e801b098e 0x652003c0130392 0x182c000864b0622) (w 0x1e003864d0026 0x26bc0f085e1084d 0x278c0a487be8027 0x26ea00dc0070026)) (q (w 0x7e16482cb039a 0x1e2401d8171009d 0x4f408486c904c2 0xd8c0c9403b8392) (w 0x5ac25381dc80a3 0xec101835b030e 0x25c2ff801f00a2 0x78421381ad0216))) (q (q (w 0x6c4d78207000e 0x26bc00381ed01ca 0x6c11b80428037 0x1c4d781e103da) (w 0x278c03f87be8037 0x25da00dc0070036 0x197c01c81270bfe 0x1c00d864d0006)) (q (w 0xe5c1d18290800f 0x6e27b89af01c2 0x278c21c807d0d41 0x1a6200fc67f135e) (w 0xa341f8803b866a 0x1a6c3cd85d50d42 0x10e4263832304ba 0x278c00d83f70282))))) (q (q (q (q (w 0x80c1ad867f135e 0xcf401d401b803e 0x175407686a1051a 0x6c03b81cb0e5a) (w 0x8340a0801f0406 0x6e33f89af13c6 0x1cb42ea887301d9 0x6c30880870396)) (q (w 0x26bc4f1820d04fe 0xa7a00dc67f0282 0x1774124857508ba 0x7e0a0843901da) (w 0x7a00dc01b0339 0x17419b401f869a 0xaa414689628077 0xbe401d85b9055e))) (q (q (w 0x15434c8363001e 0xaec2ea825d04c2 0x1a8426e833309ce 0x7244d78439098e) (w 0x17600382030722 0xec1f381470229 0x1a641b182f900a2 0xaec2ea826100aa)) (q (w 0x1a8426e833309ce 0x26bc21c84c700ba 0x1c10183910392 0xe8c0e6832a80a3) (w 0x6c028812f00a2 0x1a82028c1c9000e 0x2244d78439051e 0xf44167405d8722)))) (q (q (q (w 0xab400482ad0582 0x18e1d183970586 0x57a036c47f0585 0x86c0538005047e) (w 0x1a640e489af098e 0xf0405f83ec80fb 0x139c2ee853d00fa 0x131c21c834109ba)) (q (w 0x1a6401581c9135e 0x3a4236806c80fb 0x25e160808f0af2 0x2404dc4c70259) (w 0xa434c807d012e 0x80c35089af00c6 0x6c028861100ba 0xb0a03ec0070392))) (q (q (w 0xa9204bc2cf05ee 0xab4154826b051a 0x23c068806b012e 0xbe40d783e701ea) (w 0x154031807d05d6 0x13741a084e70baa 0x26bc21c84c70d42 0x144308805d0406)) (q (w 0x95a031c1c9000e 0x118403c84030272 0x1f4015813d08ca 0x18c1c285f50d32) (w 0x17543cd85dd0a7a 0x1a841a084dd09ce 0x10e40288611000e 0x1ae0e489af098e)))))) (q (q (q (q (q (w 0xb0c135847f05b5 0x23c0338097055a 0x6bc17c80f501a2 0x19c17583e680cf) (w 0x5cc01182b51226 0x1ac17c81af01fa 0x17742ea853d0f36 0xe041c9838509ce)) (q (w 0x1a8403184dd0682 0x26bc21c84c70bea 0x144308805d0406 0x1460ce81c9000e) (w 0x9842d084bf054d 0x764145405d88ca 0x85c047830480c7 0x7c40bd81fa80cf))) (q (q (w 0x2c4067866700d7 0x1e604f830303ba 0x6c4d787bf00ce 0x6e02881c9000e) (w 0x149c012c025024d 0x19e100812680a3 0x1c0a03ec14105c9 0x1754076833300b2)) (q (w 0x25e101807d0e5a 0x25c04fc0590d25 0x724003805100ce 0x78421340518036) (w 0x14600d805100cf 0xafa02ec33100b9 0x178409e839100aa 0x440e440558392)))) (q (q (q (w 0x17840d680550023 0x144101801b000e 0x25e02c871e80ab 0x7c2051c0550bfe) (w 0x23c1f340a78136 0xd2054c25b0be2 0xd619984dd055e 0x292a054c0a90b71)) (q (w 0xec01a80a9027a 0x29c365836305f2 0x1c0c26e833309ce 0x1640e4843909a6) (w 0x80c00d80550146 0x5ac16882a4806b 0x26ec08a8545051a 0x7c415682af0552))) (q (q (w 0xd8c17c8063011e 0x272c380805d0d92 0x17fc02c871f0722 0x272c05882050022) (w 0x1442ff803503de 0x80c00d80070392 0x440b080428023 0x4600d8203008a)) (q (w 0xc0c05880cf00d5 0x72403c8024806b 0x4a012c011000e 0x440038025006a) (w 0x4e00d8527000f 0x4543658253035d 0x16415682af0136 0x4402c870303e2))))) (q (q (q (q (w 0x1c00d80030026 0x149c05e40038392 0x10c000809e800f 0x1784012c0070027) (w 0x106a01ac0030036 0x14c40f8848b0e22 0x10bc1fb8a6d0b6e 0x72401a8029026e)) (q (w 0x1460da8ab08077 0x940da855d0e3d 0x6c001803b0022 0x131c013804280ab) (w 0x15740e4813d0872 0x15401a8051035a 0x4400180250076 0x400640038036))) (q (q (w 0x235a006c03903ae 0x34326401188e6 0xb7432f400d8006 0xc1128003001a) (w 0x360cb83ee8007 0xa00dc2a90625 0x2043124025864a 0x10bc00d40278006)) (q (w 0x36c078832d0212 0x6e00181c908ca 0x1d3401ac7b30e01 0x26940e580398ae6) (w 0x834048801b004e 0x187c32f81270fb2 0xc014871f0dea 0xee0da801b804a)))) (q (q (q (w 0x230c09b4027804e 0x15c43a181c900a3 0x8344d280870396 0xc02f87d9024e) (w 0x6c438040558cbe 0x1b2422384ab0916 0x1760e483f70cbe 0xf941d183971375)) (q (w 0x12b415782ad0256 0x4dc02e82eb05f2 0x14c402a845d0376 0x83404381cb0ad6) (w 0x17c09387d9134a 0x6c0128003004e 0x6e01d871f0cbe 0xc013c3b90c49))) (q (q (w 0x84c0fa40558076 0x15c43a1805080bb 0x119432f812704ca 0x1c7c00d80550392) (w 0xc30f803b004a 0x2ec08182508037 0xee3478002804b 0xec028c14f0255)) (q (w 0xee4001403b8006 0xf9417c85ce80ab 0xe04028805f865a 0x223c105886b0f1a) (w 0x4f421c8465098e 0x72402a85430c16 0x14601d801b0006 0xc02883b90085))))))) (q (q (q (q (q (q (w 0x15629f84e680a3 0x82c14b838100bd 0x4dc091812b110a 0x131c001861f029e) (w 0x7cc0e4843908ca 0x6c02880b50076 0x18e215813680bf 0x1e3200bc01701e5)) (q (w 0x82c32b80630682 0x5c4d2864b0286 0x72401d846500be 0x14400d84e50006) (w 0x7cc1a08054802f 0x1c0c26384dd0872 0x6c02886610782 0x5e10b80170392))) (q (q (w 0x93c12681170e49 0xc10c800303e2 0x298c4d74003802e 0x14a40bc40178006) (w 0xc29580170006 0xbf40fb4017802e 0x23cc27f401b831e 0xa01dc8d90452)) (q (w 0x76a00dc0170036 0xd14048838b0f9a 0x15611180c680a3 0xc33f80510406) (w 0x7244d78439098e 0x6c3088017045e 0x26bc539888480bf 0x7344fc40198032)))) (q (q (q (w 0x6422e84fd00c7 0x278c10480510406 0x26bc21c84c70cfe 0x14041bb87da8033) (w 0x72400c821f09fe 0x6c02f80170006 0x6e4a388ac8033 0x13b43804051802e)) (q (w 0x1d3449e80e501b2 0x49c028807d0ae6 0xc0e480670a56 0x80a028c5e10032) (w 0x14600b8051019a 0x8b4110818f09fd 0x14ac00b81b9002e 0x5a202fc0190006))) (q (q (w 0x14e409e81ad085e 0x1ae09b807d0ae2 0x1b7a03cc3030441 0x1e603c84fd039a) (w 0x1ac10180e50e92 0x14ac03381c9024e 0x14400b800300be 0xdbc10b40518032)) (q (w 0x144058818b0006 0x98a028c01701ca 0x14ac028405f843e 0x80a00cc0030032) (w 0x4022812700be 0x14600c8017135e 0x7a02fc17d002d 0x1d74350401f811a))))) (q (q (q (q (w 0x10e400f867f0076 0x1ae080813080cf 0x87c27f89370fb5 0x19c101806b0cfe) (w 0x1443df805f0a56 0xc0e48019016a 0x121c0084017802e 0x6600b802c8023)) (q (w 0x5c326852b0005 0x11740d140178032 0x660f5842b0312 0x53c0d281bf0eb5) (w 0x1bd202fc01700a3 0x1494349406781d6 0x1404116822080d7 0x3d4392407d89fe))) (q (q (w 0x7c410b824f049a 0x8c403e409b82ce 0x226c0f840a3802e 0x3ec2b580a78a62) (w 0x10bc0c883f70c4a 0x17c0e480a30052 0xa62051c02d024e 0xa438f830b071a)) (q (w 0xb421780a30136 0x5c00181c9024e 0x3fc0e540a380be 0x2a62ee81010aea) (w 0xd4c0f588910032 0x10ac26381430c16 0x17c051864b09b6 0xa0200cc1c90006)))) (q (q (q (w 0x4f426d801f0152 0xc0e4851d03d2 0x29c2e940a980be 0x64054860f0502) (w 0x10ac02f83f70006 0x6605184db0392 0x17742ba80650135 0x149431381eb1122)) (q (w 0x1ac26d842b098e 0xc0e480a30032 0x17200cc05f002e 0x6400b805d8266) (w 0x28e04d80168033 0x147200cc019026d 0x6433a40a783d6 0x16d410840a9802e))) (q (q (w 0x4415185008163 0x1692008c14509fe 0xd1c05ac9d30a9e 0xe2c28e80bd83ce) (w 0x239a05fc9730006 0x121c23982770546 0x49c00880bf09fe 0x6400b81450146)) (q (w 0x1d7432b40118152 0x14744d280370856 0xc27280170392 0x1d7434440bf8caa) (w 0xc28e81f3003e 0x28c05480bf0872 0xf2a00fc0110392 0x8c1f984c30386)))))) (q (q (q (q (q (w 0x1e6c03d829f03a2 0x17742ea85750a7a 0x76c0a081050047 0x186c2fd8973014e) (w 0x2fc21c801f0d0e 0x72405480110c26 0x4605187ab0006 0x24433081e70169)) (q (w 0xc31383470716 0x4434980830dee 0x4600c80170146 0x51433c80410601) (w 0x5e400fc019002e 0x7c33040418022 0x20c313407b8022 0x21c01182808107))) (q (q (w 0x5040418353020a 0x28c03d843903d2 0x18140c884d50082 0x44183801f0d26) (w 0x6400b80030392 0x392008c0190bc2 0x44001852500be 0x8e10a81f6803f)) (q (w 0x8a020c5250059 0x156402fc0d50192 0x5040f381cb0ae6 0x72400b80190082) (w 0x834001838d020a 0x7c05180870022 0x5c2928126802f 0x642f080110006)))) (q (q (q (w 0x26ba008c51b0007 0x5e001802f0016 0x47c2b9874d0079 0xbc4d78059058e) (w 0x49c00b81c90006 0x26ba00cc1790052 0x5e4001802f00ce 0x9a00cc0290032)) (q (w 0x17041c6857501f6 0xbc4d78a6d03aa 0xc27a81c90412 0x6400883b8803f) (w 0x9e001802f135e 0x30c0ff810911b5 0x13ec12183810dea 0x15c439985390bce))) (q (q (w 0x9c072830b04ca 0x26bc016801f0022 0x8240a184d5005e 0x7242328127002e) (w 0xa4001801909ea 0x6628f80028023 0x2c0ce401f8022 0xc008815b0032)) (q (w 0x9e00180110a32 0x67201ec5190005 0x7c001815b0772 0x10600880030a32) (w 0x16433081e301d9 0x724032872d0baa 0x7c008804303d6 0xc28c8041004e))))) (q (q (q (q (w 0x4400f81d30022 0x26bc1c180118006 0x5e200fc003005e 0x7e001801f0a36) (w 0x8ac09a808500f9 0x26bc00881c702f2 0x146c00f8003005e 0x4200cc0190006)) (q (w 0xc0ad819d0c3e 0xaac00140198032 0x4430f80290032 0x660f582a08023) (w 0x3e200fc02f135d 0x44332402786fa 0x440d9402f8252 0x4404a85f88083))) (q (q (w 0xc0ad86ab06b2 0x7c00185190082 0x8ca032c0030082 0xbc033c00302b6) (w 0x67c06980b6805f 0x2241a6809f0282 0x10e43b385dd0a7a 0x136411281f30392)) (q (w 0x1ee01780430006 0xd3403d84c7061d 0x1d9c2ea873f0112 0x136411281f30872) (w 0x72401780430006 0x19e4161402f807a 0x19c008807480f7 0x914001402f805e)))) (q (q (q (w 0x892017c02f00ca 0x1d600180678a32 0x251c0ba82e905b1 0x17a4065804c80fb) (w 0x1734113824b008e 0xbc00880bb0206 0x67c00e80b0808f 0xd34045808d0032)) (q (w 0x10e400184d90022 0x11a00cc1c90282 0x19fa00ec0030a32 0x1aac00c82cd01ba) (w 0x14f42ea815b0d2e 0x13643df858b0bba 0x742a4834d00ca 0x72403a84390006))) (q (q (w 0xf40178011036e 0xb34008807c8033 0x74001815b0d56 0x146401780190216) (w 0x40c18a40198006 0x80c0018011047a 0x6601780650032 0x56c00c8041135d)) (q (w 0x40c04940198006 0xc28d8018803b 0x440be871e805f 0x20c4d7403d805e) (w 0x44017800302b6 0x10433a851c8083 0xc0ad89af0022 0x5c1c58091017a)))))))) (q (q (q (q (q (q (w 0x4401e85e103ae 0xc28f8019005a 0x147c00c40178032 0xbc0bc40198006) (w 0x25c413f402d8032 0x121c1d7860c805f 0xc00c801f0022 0xf449b807a807b)) (q (w 0xc00f802d028a 0x640b280190022 0x463b48003802e 0xa00bc2710005) (w 0x11d4001401984da 0xf623c8002805b 0xa020c1510005 0x103400140478826))) (q (q (w 0x19623b8002809b 0xa03ac2750005 0x534001407b889a 0x20e0aa800280fb) (w 0xa042c4110005 0xefc001408b88d2 0x2563a980028127 0xa051c7d10005)) (q (w 0xb5400140a7890a 0x2c634e80028153 0xa025c04b0005 0xfa400140b581c6) (w 0x2f624e8002816f 0xa05fc31d0005 0x158c00140c38eee 0x3264f78002818f)))) (q (q (q (w 0xa065c0ef0005 0x41c00140cd84e6 0x3462218002819f 0xa069c14b0005) (w 0x54c00140d584b2 0x36e2dd800281b3 0xa06ec2410005 0x8ec00140df8efa)) (q (w 0x39616f800281c7 0xa073c21d0005 0xb8430a400380e6 0x43544073823a) (w 0xac54140e98c4a 0xb0a075c741087a 0x2dc07383030196 0x38c03680d88197))) (q (q (w 0xf40dd84aa80db 0x12c205bc2a9016e 0x38e17c81bb007a 0x2d2073c29504fd) (w 0x3b616482cb0342 0x23c1f681fd0011 0x223c30740ef8732 0x147c19240f1934a)) (q (w 0x13c056819881e7 0x761658049003a 0x1260ad80f31081 0xbe421f80270219) (w 0x55c2128870804f 0xde4007816f0b3e 0x25bc0fd80270702 0xb9c06685730e9a))))) (q (q (q (q (w 0x198421f80e305f2 0x1a4c06586f70122 0x32c3dc80f10a32 0x115a013c0490a3e) (w 0x1b2c330824712e6 0x146437b86930086 0x32c3dc802701e2 0x2104024851f09b2)) (q (w 0xb04059402782b6 0x4ec0cf4049842e 0x9e0138136809f 0x312019c3630065) (w 0x9c28f85d700ae 0x56c33f4057826e 0x39c060810a8123 0x32c048815b01c2))) (q (q (w 0xba013c02700ae 0x15c013809102b6 0x3442974027826e 0x18428c806e805f) (w 0x9c03f80270196 0x115c3654057826e 0xd3404481f3005e 0x1bdc31386610992)) (q (w 0x4dc26c80cb0a32 0x14ba017c02700ae 0x9c01780578192 0x2f4069896c804f) (w 0xbe21f847d009a 0x151a026c037004d 0x1860658027031e 0x184017820904fd)))) (q (q (q (w 0x9c018804d0cfe 0xc601380030196 0xa03fc0cb0a8d 0x22ea017c027005e) (w 0x56c1b580ef0572 0x246063867f0a56 0x56c1b180ef0609 0x244104827f0a56)) (q (w 0xc401380cb00c2 0x9a017c02f009a 0x9a001c02f0006 0x602001c0030236) (w 0xa4c10a4027851e 0x169c2ba807f02ce 0x18941a380e9107e 0x32c133830b0dea))) (q (q (w 0x1fa017c003024e 0xc09380e9042a 0xb241bd810c8063 0xbe404980cd1376) (w 0xbc074843f0006 0x1d3401a8003024e 0xc2c09d85eb0ae6 0x189406586f50cbe)) (q (w 0x1c7c09380310416 0x14a4354402f8006 0xd628d81368063 0x212019c1290065) (w 0xcc0578075002a 0xac415e843f0196 0xbc001871f006a 0xbe0528136802b)))))) (q (q (q (q (w 0x299a00ac003002a 0x49c07480b70006 0x1c7c018805b0006 0x744dd40338006) (w 0x40c0d585cd11fa 0xc06580330176 0x7413d83b6803b 0x49c18582670e3e)) (q (w 0xac06586f50696 0x197c00a86c90c4a 0xc017805b0006 0xc01a871e803b) (w 0xd2c0158ad28067 0x1bd431282670616 0x197c09d86c90196 0x541dc820b0006))) (q (q (w 0xc38f8127003a 0xdc001802f0066 0x14ba00ac003005e 0x7600a854b0106) (w 0x1aa402280570c49 0x32c00186f5003a 0x12001c6a7002a 0x267a00ac30300da)) (q (w 0x1ec071401d82ce 0x1cb42ea81da805f 0x6600c82da8067 0xd603d803d0145) (w 0x9a417682f507bd 0x1eec2b980210b66 0x1ec01a813b01f6 0x834043833b0a36)))) (q (q (q (w 0x197c3808105134a 0x5c2928625024e 0x8a00bc003071a 0x85c2ba82b30526) (w 0x269428d894d0b4e 0x189409386f50352 0x5e00580170a4a 0x1984219865103b5)) (q (w 0x1a4c39387a103d6 0x2c00b871f0c4e 0x5e001805d0006 0x142010c0d3008d) (w 0x142011c0170a36 0x8c38f80170a3e 0xe41494017955a 0x6a4011c02f024a))) (q (q (w 0x146431281270dea 0xd606780170016 0x162a01bc8930a59 0x195421980fb0e5e) (w 0x186c34381eb005e 0xdc26d80170016 0x114414740398006 0x2c30786890352)) (q (w 0xc2410b40458006 0x182c09f845d01b6 0x1f3427384330cae 0xdc26d804512e6) (w 0xbc10780390722 0x3c4001800b002e 0xd601a809d019e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362510361),(1,102),(3,98966248071233),(4,15973728382),(5,1581084),(6,8191345275005949444124),(7,15906611296),(8,1482917),(9,810731504132685889),(10,14295515180),(11,138551955562593),(12,8707854109071898124428),(13,16978903068),(14,12953255964),(15,12885942392),(16,129755526750252),(17,2765566023711510338167185244792762139429511188),(18,869291491548561436),(19,4300346250892885441749069372784660),(20,249),(22,2072813),(23,110513871388716),(24,1116998269093740641),(25,93393984199770678743179305),(26,623996740617108176883560718457),(29,1139516270988230684),(30,1941548),(31,299616552414578471631283888184),(32,15570739244),(33,83571205996568),(35,15839297700),(36,10201579616),(37,990910679572750469),(39,2454429079261911008725230743265305),(40,12953264254),(41,106114549809196),(42,1139527816598519852),(44,2072672),(47,703208276379363551731985391636),(49,9335047913925556289600),(50,1941709),(51,69827109322792),(53,1135006070264832052),(55,1135023667216056444),(56,138546586066984),(57,9150485864056416378969),(60,1139547059461800056),(61,1908937),(62,12148056227),(64,106113140523052),(69,1941739),(71,122610244370528),(74,2072796),(75,136347764326496),(76,117108257234972),(77,12953042972),(78,136351522463861),(79,98964368785460),(80,99515802624028),(83,117111747010604),(84,15906586748),(85,117110135423004),(88,128657491927237),(90,119859922100268),(92,139101173710892),(95,117108995432492),(96,1135043458424905792),(97,14295670937),(103,1745097),(105,11074297900),(106,127557979889708),(107,954878033189175392),(108,129756667355180),(109,129755862401120),(110,15906586744),(111,129756667609237),(112,76170481051470903827701824),(114,139102852391008),(116,1116998270905679925),(117,20106967047808771650559777303496564761),(118,66800530965506405043634204),(120,1116991673835921465),(125,11363433064927097757721),(135,12952371228),(137,14227611673),(138,95668317397088),(139,106113677910112),(142,109959283679257),(147,12080578612),(153,1400935),(167,1433726),(172,138546585804840),(173,1040449),(187,1071986469458173996),(192,116561118691414),(193,954873085051469896),(194,584377824431582413245234118684),(203,95668316930076),(205,29319144589005041095122969),(206,105561438552128),(209,5132033973996258665695029292728345),(212,954862078995406869),(221,12953460780),(222,9298131907779999801397),(224,864788446912315437),(226,2072769),(230,1925246),(236,14899601534),(237,113643491678315717419507753),(242,109959485063240),(248,1949822),(257,14228652116),(267,1818750),(274,8322285608),(282,1135017065381109832),(284,105565196566553),(287,36574286151890077655572536),(316,693304757135050212603706155028),(318,8191345277204033634400),(321,93091752492637402220044329),(323,8191327260608715497568),(324,113643491678315166657085465),(326,1630311),(328,981896881838735424),(329,762646022028081164756195713044),(342,16040943742),(343,16040452222),(352,122606217838688),(353,15705260236),(354,1572991),(356,121510732496924),(357,121509792972828),(361,8191340771404375916572),(369,70730314890226664668135452),(371,93089354384378223936118804),(376,103371385689655427906216000),(380,14027399264),(381,99516675170332),(397,9297888680411887796308),(402,12952797212),(412,106114684493920),(429,119311307055200),(432,16711753824),(433,119310501748832),(440,20106967047813607870360574085338308644),(447,1736859),(462,15237474527328661594185),(465,121510330736736),(476,12953264224),(498,990910679237263456),(503,999920077515260000),(504,113643491678315167596748856),(505,84628386370166254490329113),(506,990902431893364832),(587,109959283810407),(645,103915995889692),(654,16979787800),(664,3383655),(670,3547417),(672,16980123751),(683,3416349),(687,309516445692999615979092025385),(691,16980287584),(698,3547445),(700,11879563308),(713,1351829),(719,9298154428528259072029),(724,3383639),(743,109961364316249),(783,1581237),(819,12148056108),(830,12953452588),(839,12953321516),(874,11400556242702826766344),(883,12544330959009425367065),(909,1117002665797935145),(918,3416373),(927,3416405),(942,299612925157432217084367183897),(947,113643491687322916472946713),(976,138550545686645),(989,1785000614852978234564148115701768),(990,16980484314),(991,105563317805113),(1014,1860043276859138121),(1015,12953460894),(1032,693272114366956623696335413268),(1080,8560284664479895593158),(1125,1053962173263904832),(1140,1135035763589218428),(1265,864790092622274601),(1268,93091568200840899285393428),(1277,117110136389781),(1285,1116958684258836505),(1313,3590286117003444518744593852080164),(1314,98964167204921),(1331,1135043454063018081),(1362,1134990677102043160),(1377,136346489118793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x6a437a80170045 0xd409380cf0c4a 0x167a011c61f0016 0x1ec438828706ea) (w 0xd8c00583f505f2 0xc01ac28d002e 0x13a011c023019e 0xbc10486610866)) (q (w 0x1a4c0f580170016 0xc011871f0c4e 0x187c01180cf0dee 0xd840678003006a) (w 0x5e0018541002e 0xa011c51f14cd 0x714011402f873a 0x14f41f98aa48047))) (q (q (w 0x3c403884e70bba 0x8d43d084db092e 0x5c087807300d6 0x8c04d40358006) (w 0x189c0cd8070806f 0xdc03582350a4a 0x8c0288017006a 0x153c2ab805e806b)) (q (w 0x21c082819b07e6 0x197c01b820d071a 0x5c36481270c4a 0x8c02880350e3e) (w 0xd60338023838a 0x177429e808704f1 0x10c08e87a103b6 0x10cc05c8693002e)))) (q (q (q (w 0x7940dd80250006 0xcc07d4025802e 0x94005809f0996 0x8c021811d0866) (w 0x1464005c003002e 0xcf45214025806a 0x10cc26d87030672 0x16409d81e90996)) (q (w 0x79404f80810006 0xd40128519002e 0x53c02940258046 0xd601180250067) (w 0x130c0f8848b007d 0x195c00e8087039e 0x182c27385dd0aea 0x82c24b864f01e2))) (q (q (w 0x173c26d864b006a 0xc04e8017004a 0x85c1e0802e806b 0x174c34480170d02) (w 0xd4078843309ce 0x27400b85cf09b6 0x1872017c003004a 0x130c0f8848b007e)) (q (w 0x15d407d82830c2a 0x136c21984e70bba 0x83401980030b9e 0xd4078802f003a) (w 0x27400b8023004a 0x8c0058224803b 0x2e01183b9003a 0xa4a00ec0230649))))) (q (q (q (q (w 0x1c6c347813b0daa 0x1b2432f802b03ce 0x743128087002e 0x96001800b024e) (w 0x8c08b87ef0cf9 0x4ec50587ba805f 0x79c01280fd005e 0x5c364865f0056)) (q (w 0x741068625010e 0x8c04b800b024e 0x8c1dc400b8016 0x2e30f80290016) (w 0x2c34080010d31 0x5601080148003 0x15e200bc00b0589 0xbe406d81850582))) (q (q (w 0x9f200ec03d00f6 0x60c40882f101fa 0x19fc070808d003a 0x3ac12e8014803b) (w 0x4740008239050a 0x136c30880cf0156 0x193401e80290d52 0x72000c00b0006)) (q (w 0x14f42e985a9002e 0x184410187670bba 0xa435484db0866 0x3200ac00b0006) (w 0x3b40ae80d705e2 0xbec05080470306 0x142c02081df00f6 0x174c2d480150cce)))) (q (q (q (w 0x10cc00082030ece 0x1aac29284c50c9a 0x1aa426d86110036 0x2c001803d0052) (w 0x174c3f680028003 0x560058054801b 0x1a64350800d09cd 0x1aac26280cf023a)) (q (w 0x10cc26d8611002a 0x2c01486a90c9a 0x1b9c35440158006 0x2c2ea873f0052) (w 0x6741c8830e8037 0x1d9c2ea873f0036 0x80c1a684c90112 0x43268433002a))) (q (q (w 0xa435484db0c22 0x252000c0030016 0xa2200ac00b00c6 0x47434c86a1001a) (w 0x5435584c5019e 0x5c30880290d52 0x68a006c00b0006 0xb401d867f0276)) (q (w 0x1aa432680c10866 0x6e001800b0052 0x1934219875d0301 0xa435486110036) (w 0xc00682030002 0x23c169401b8016 0x232c1658018803b 0xabc0e08069003a)))))) (q (q (q (q (q (w 0x1ec06d84a9055a 0x65a00cc00b05f2 0x23c00483ef055e 0x3c032808b0586) (w 0x3e00b82f90032 0xb8a004c2ad0011 0x2413e800b0592 0x60c17881d9032e)) (q (w 0x139c2e985a9001e 0x426d864d0866 0x80c2648611069a 0x6c01486a9001a) (w 0x6001800b002e 0x1aa43268433004d 0xe4430880890052 0x4001800b0406))) (q (q (w 0x2c006801b033a 0x2c01486a90f7e 0xa407481268003 0x14ac000400d8016) (w 0x1c000400d801a 0x340098000800f 0x27a420e4007800e 0x3e2948000801b)) (q (w 0x1c00881dd000d 0xc0c05480de8023 0x1ef406f401380fa 0x4c4fd40198606) (w 0x1e003800f0022 0x400381130a39 0x4007806e8003 0x5c024800b000e)))) (q (q (q (w 0x1e005864c8003 0x3e292800b0061 0x52008c0d3017d 0xa400786ab0a3e) (w 0x1e2009c52b0016 0x3c009871f003e 0x22007c00b0052 0x2c411f83c10a32)) (q (w 0x3c181835b0646 0x2600080030996 0x241d185190521 0x278c06786990d42) (w 0x19fc3558303000e 0xc0c072800b001e 0x15d40064009801e 0xfc42e985dd0a62))) (q (q (w 0x33c34c86a1050a 0x136c007835b037a 0x278c219867f0996 0xc0048077000e) (w 0x164c00c80010016 0x3940ac80078012 0x27a004c00f0606 0x3600780070a4e)) (q (w 0x5dc08a84a107c9 0x3c1ad815d01aa 0x1c0a009c0010116 0x6b429381e506e2) (w 0x2c400680130276 0xd6c0258323000a 0xc0c0038a4509b6 0x33c3d080090866))))) (q (q (q (w 0x560008003001e 0x23a200bc527000d 0xe8c00b815b039a 0x3c1818007002a) (w 0x1c0a00ac00f00b2 0xc6a00bc5d507e2 0x16418385270022 0x400a8007001e)) (q (w 0x79439680168023 0x34008852705ce 0x3c06780590f42 0x26403b8007148a) (w 0x40018009002a 0x4a003c0010186 0x29c05a82c30632 0x1c06e80d9000a))) (q (q (w 0x197c561855f0606 0x33c3648701050a 0x1c09380290d52 0xa438f800b0006) (w 0x3c2b34005800e 0x1c0618004800f 0x4cc00140018002 0x7ec000837e8007)) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1512,Z2563,Z3927⟩,⟨Z447,(R Z1763 u97 97),Z2796,Z4022⟩,⟨Z769,Z2059,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4144 u107 107)⟩,⟨Z1102,Z2329,Z3620,Z1102⟩⟩,⟨⟨Z141,(R u93 Z1534 93),(R u83 Z2627 83),Z3954⟩,⟨Z483,Z1849,(R u120 Z2891 120),(R Z4071 u107 107)⟩,⟨Z799,Z2161,(R u64 Z3271 64),Z4166⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2365,Z3710,(R u83 (R u71 Z1167 71) 83)⟩⟩,⟨⟨Z285,Z1606,Z2675,Z3975⟩,⟨(R u75 Z574 75),(R u101 Z1901 101),(R u57 Z2925 57),(R Z4106 u107 107)⟩,⟨Z879,Z2233,Z3353,Z879⟩,⟨(R Z1229 u84 84),Z2382,Z3783,(R Z1229 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),Z1726,Z2760,(R Z3997 u84 84)⟩,⟨Z688,(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57),Z4126⟩,⟨(R u91 (R u83 Z961 83) 91),Z2266,Z3509,(R u91 (R u83 Z961 83) 91)⟩,⟨Z1405,Z2462,Z3868,Z1405⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1517,Z2579,Z3939⟩,⟨Z453,Z1791,Z2804,(R Z4026 u107 107)⟩,⟨Z775,Z2135,(R u64 Z3219 64),Z4148⟩,⟨Z1107,Z2341,Z3652,Z1107⟩⟩,⟨⟨Z160,Z1538,Z2647,Z3959⟩,⟨(R Z487 u73 73),Z1868,(R (R u120 Z2906 120) u128 128),Z4076⟩,⟨Z803,(R (R Z2194 u11 11) u41 41),(R u64 Z3280 64),Z803⟩,⟨Z1183,Z2369,Z3716,Z1183⟩⟩,⟨⟨Z293,Z1646,Z2681,(R Z3980 u84 84)⟩,⟨Z599,(R u37 Z1913 37),(R u57 Z2949 57),Z4111⟩,⟨Z895,Z2237,Z3385,Z895⟩,⟨Z1302,Z2389,Z3791,Z1302⟩⟩,⟨⟨(R u71 Z363 71),Z1734,(R u120 Z2780 120),Z4005⟩,⟨Z702,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4130⟩,⟨(R Z992 u19 19),(R Z2270 u107 107),Z3531,(R Z992 u19 19)⟩,⟨Z1409,Z2468,Z3877,Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1524 u29 29),(R (R Z2591 u113 113) u122 122),Z3945⟩,⟨Z459,Z1818,(R u120 Z2837 120),Z4031⟩,⟨Z788,(R Z2141 u41 41),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z4153⟩,⟨Z1117,Z2348,Z3660,Z1117⟩⟩,⟨⟨Z178,Z1542,Z2655,Z3965⟩,⟨(R u91 (R u75 Z525 75) 91),(R u37 Z1879 37),(R (R u120 Z2911 120) u128 128),(R Z4087 u107 107)⟩,⟨(R u65 Z843 65),Z2225,Z3322,(R u65 Z843 65)⟩,⟨Z1199,Z2373,Z3746,Z1199⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1656 u95 95) u128 128),(R u120 Z2690 120),(R Z3988 u84 84)⟩,⟨Z652,(R u101 Z1936 101),(R u57 Z2953 57),Z4115⟩,⟨Z908,Z2241,Z3436,Z908⟩,⟨Z1312,Z2418,Z3854,Z1312⟩⟩,⟨⟨(R u71 Z369 71),Z1752,Z2786,(R Z4009 u107 107)⟩,⟨(R u71 Z733 71),Z2048,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4134⟩,⟨Z1023,Z2276,Z3568,Z1023⟩,⟨Z1413,(R Z2485 u128 128),Z3895,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u93 Z1530 93),Z2615,Z3950⟩,⟨Z479,Z1842,Z2847,Z4067⟩,⟨Z795,(R u105 Z2148 105),(R u64 Z3265 64),Z4159⟩,⟨Z1128,Z2358,Z3691,Z1128⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1546,Z2662,Z3971⟩,⟨(R Z570 u11 11),(R u101 Z1891 101),(R u57 Z2918 57),Z4101⟩,⟨Z868,Z2229,Z3335,Z868⟩,⟨Z1222,Z2377,Z3776,Z1222⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),(R Z3992 u84 84)⟩,⟨Z680,(R u101 Z1940 101),(R u57 Z3000 57),Z4119⟩,⟨(R Z913 u84 84),Z2261,Z3456,(R Z913 u84 84)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2435,Z3862,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z441,Z1756,(R u120 Z2792 120),Z4014⟩,⟨(R u71 Z746 71),(R u120 Z2054 120),Z3178,Z4139⟩,⟨(R u93 Z1058 93),(R u101 Z2311 101),Z3610,(R u93 Z1058 93)⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R u57 Z2493 57),Z3918,(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1513,Z2564,Z3933⟩,⟨Z450,Z1765,Z2797,Z4023⟩,⟨Z770,(R u121 (R u105 Z2096 105) 121),(R (R Z3208 u125 125) u128 128),(R Z4145 u107 107)⟩,⟨Z1103,Z2330,Z3632,Z1103⟩⟩,⟨⟨Z155,(R u93 Z1535 93),(R u83 Z2630 83),Z3955⟩,⟨Z484,Z1865,(R u120 Z2892 120),Z4072⟩,⟨Z800,(R Z2169 u122 122),(R u64 Z3274 64),Z4167⟩,⟨(R u71 Z1171 71),Z2366,Z3712,(R u71 Z1171 71)⟩⟩,⟨⟨Z287,(R u64 Z1615 64),Z2676,Z3977⟩,⟨(R u75 Z576 75),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u57 Z2927 57),Z4107⟩,⟨Z882,Z2234,Z3359,Z882⟩,⟨(R u57 Z1244 57),Z2383,Z3784,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1728,Z2770,(R Z3998 u84 84)⟩,⟨Z697,(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57),Z4127⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2267,Z3512,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨Z1406,Z2463,Z3874,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1518,Z2580,(R Z3940 u84 84)⟩,⟨Z455,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2806,Z4027⟩,⟨Z777,(R Z2138 u41 41),(R u64 Z3221 64),Z4150⟩,⟨Z1109,Z2342,Z3653,Z1109⟩⟩,⟨⟨Z161,Z1539,Z2649,(R Z3960 u84 84)⟩,⟨(R Z488 u73 73),Z1869,(R (R u120 Z2907 120) u128 128),Z4077⟩,⟨Z804,(R Z2195 u11 11),(R u64 Z3283 64),Z804⟩,⟨Z1187,Z2370,Z3718,Z1187⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z1653 u92 92) u95 95),(R u120 Z2684 120),(R Z3981 u84 84)⟩,⟨(R u93 Z628 93),(R u101 Z1932 101),(R u57 Z2950 57),Z4112⟩,⟨Z897,Z2238,Z3386,Z897⟩,⟨Z1309,Z2392,Z3792,Z1309⟩⟩,⟨⟨(R u71 Z365 71),Z1749,(R u120 Z2781 120),Z4006⟩,⟨Z704,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4131⟩,⟨(R Z994 u19 19),(R Z2271 u107 107),Z3563,(R Z994 u19 19)⟩,⟨Z1410,Z2470,Z3881,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u93 Z1527 93),(R (R Z2592 u113 113) u122 122),Z3946⟩,⟨Z460,Z1822,(R u120 Z2839 120),Z4032⟩,⟨Z790,(R Z2142 u41 41),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z4155⟩,⟨Z1123,Z2349,Z3663,Z1123⟩⟩,⟨⟨Z182,Z1543,Z2656,Z3968⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u37 Z1880 37),(R u57 Z2914 57),Z4089⟩,⟨(R u83 (R u65 Z849 65) 83),Z2226,Z3324,(R u83 (R u65 Z849 65) 83)⟩,⟨Z1210,Z2374,Z3762,Z1210⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z2697 u84 84),(R Z3989 u84 84)⟩,⟨Z668,(R u101 Z1937 101),(R u57 Z2954 57),(R Z4116 u107 107)⟩,⟨Z909,Z2242,Z3437,Z909⟩,⟨Z1313,Z2424,Z3858,Z1313⟩⟩,⟨⟨(R u71 Z370 71),Z1753,Z2788,Z4010⟩,⟨(R u75 (R u71 Z736 71) 75),(R u120 Z2049 120),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4135⟩,⟨(R u93 Z1051 93),(R u37 Z2278 37),Z3569,(R u93 Z1051 93)⟩,⟨Z1414,(R Z2486 u128 128),Z3903,Z1414⟩⟩⟩,⟨⟨⟨Z87,(R u93 Z1531 93),(R Z2616 u19 19),Z3951⟩,⟨Z480,Z1843,Z2850,Z4068⟩,⟨Z796,(R u105 Z2150 105),(R u64 Z3267 64),Z4160⟩,⟨Z1129,Z2359,Z3696,Z1129⟩⟩,⟨⟨Z247,Z1562,Z2663,(R Z3972 u107 107)⟩,⟨(R Z571 u11 11),(R u101 Z1892 101),(R u57 Z2920 57),Z4103⟩,⟨Z875,Z2230,Z3337,Z875⟩,⟨(R u120 Z1223 120),Z2378,Z3778,(R u120 Z1223 120)⟩⟩,⟨⟨(R u71 Z322 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2748 u113 113) u125 125),(R Z3993 u84 84)⟩,⟨Z682,Z1957,(R u57 Z3001 57),Z4120⟩,⟨(R Z914 u84 84),Z2262,Z3458,(R Z914 u84 84)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2437,Z3863,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z443,Z1758,(R u120 Z2793 120),Z4015⟩,⟨(R u75 (R u71 Z749 71) 75),Z2055,Z3183,(R Z4140 u107 107)⟩,⟨(R Z1072 u69 69),(R u105 (R u101 Z2313 101) 105),Z3613,(R Z1072 u69 69)⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R u57 Z2497 57),Z3921,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1514,Z2565,Z3935⟩,⟨Z451,Z1773,Z2798,Z4024⟩,⟨Z771,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R (R Z3209 u122 122) u125 125),(R Z4146 u107 107)⟩,⟨Z1105,Z2339,Z3635,Z1105⟩⟩,⟨⟨Z157,(R u93 Z1536 93),(R u83 Z2639 83),Z3957⟩,⟨Z485,Z1866,(R u120 Z2897 120),Z4073⟩,⟨Z801,(R Z2191 u41 41),(R u64 Z3276 64),Z801⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2367,Z3713,(R u83 (R u71 Z1174 71) 83)⟩⟩,⟨⟨Z288,(R u64 Z1616 64),(R u120 Z2678 120),Z3978⟩,⟨(R u75 Z579 75),Z1905,(R u57 Z2947 57),Z4108⟩,⟨Z883,Z2235,Z3382,Z883⟩,⟨(R u57 Z1245 57),Z2385,Z3786,(R u57 Z1245 57)⟩⟩,⟨⟨(R u7 Z341 7),Z1729,Z2771,Z3999⟩,⟨Z700,(R u101 (R u71 Z1988 71) 101),Z3052,Z4128⟩,⟨Z985,Z2268,Z3515,Z985⟩,⟨Z1407,Z2465,Z3875,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1519,(R (R Z2588 u113 113) u122 122),Z3941⟩,⟨Z456,(R (R Z1814 u67 67) u97 97),(R u120 Z2833 120),Z4028⟩,⟨Z782,(R Z2139 u41 41),Z3237,Z4151⟩,⟨Z1111,Z2345,Z3656,Z1111⟩⟩,⟨⟨Z162,Z1540,Z2650,Z3961⟩,⟨(R Z490 u73 73),Z1870,(R (R u120 Z2909 120) u128 128),Z4078⟩,⟨Z805,Z2223,Z3317,Z805⟩,⟨Z1193,Z2371,Z3721,Z1193⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z1654 u92 92) u95 95) u128 128),(R u120 Z2685 120),(R Z3984 u84 84)⟩,⟨(R u93 Z635 93),(R u101 Z1933 101),(R u57 Z2951 57),Z4113⟩,⟨Z899,Z2239,Z3432,Z899⟩,⟨Z1310,Z2395,Z3823,Z1310⟩⟩,⟨⟨(R u71 Z366 71),Z1750,(R u120 Z2783 120),Z4007⟩,⟨(R u7 Z713 7),Z2011,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4132 u107 107)⟩,⟨(R Z995 u19 19),(R Z2272 u107 107),Z3564,(R Z995 u19 19)⟩,⟨Z1411,(R Z2482 u128 128),Z3882,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u93 Z1528 93),(R Z2593 u122 122),Z3948⟩,⟨Z477,Z1833,(R u120 Z2841 120),Z4033⟩,⟨Z791,(R u105 Z2144 105),(R (R (R Z3262 u95 95) u123 123) u128 128),Z4156⟩,⟨Z1124,Z2353,Z3665,Z1124⟩⟩,⟨⟨Z185,Z1544,Z2657,Z3969⟩,⟨Z546,(R u37 (R Z1888 u5 5) 37),(R u57 Z2915 57),Z4091⟩,⟨Z864,Z2227,Z3331,Z864⟩,⟨(R u120 Z1212 120),Z2375,Z3763,(R u120 Z1212 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1658 u92 92) u128 128),(R u101 Z2729 101),(R Z3990 u84 84)⟩,⟨Z675,(R u101 Z1938 101),(R u57 Z2955 57),(R Z4117 u107 107)⟩,⟨Z910,Z2243,Z3439,Z910⟩,⟨Z1314,(R Z2430 u107 107),Z3859,Z1314⟩⟩,⟨⟨Z386,Z1754,(R u120 Z2790 120),Z4011⟩,⟨(R u71 Z740 71),(R u120 Z2051 120),(R u57 Z3106 57),Z4137⟩,⟨(R u93 Z1054 93),(R u101 Z2304 101),Z3570,(R u93 Z1054 93)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2487 u128 128),Z3909,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1532 93),(R Z2618 u19 19),(R Z3952 u107 107)⟩,⟨Z481,Z1844,Z2858,Z4069⟩,⟨Z797,(R u105 Z2152 105),(R u64 Z3268 64),Z4161⟩,⟨(R u7 Z1143 7),Z2361,Z3707,(R u7 Z1143 7)⟩⟩,⟨⟨Z261,Z1563,Z2667,Z3973⟩,⟨Z572,(R u101 Z1895 101),(R u57 Z2922 57),Z4104⟩,⟨Z877,Z2231,Z3339,Z877⟩,⟨(R u120 Z1224 120),Z2380,Z3780,(R u120 Z1224 120)⟩⟩,⟨⟨(R u71 Z330 71),Z1712,Z2753,(R Z3994 u84 84)⟩,⟨Z685,(R u37 (R u7 Z1962 7) 37),(R u57 Z3002 57),Z4121⟩,⟨(R u91 (R u83 Z954 83) 91),Z2263,Z3469,(R u91 (R u83 Z954 83) 91)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R u64 Z2451 64),Z3864,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z444,(R Z1760 u97 97),(R u120 Z2794 120),Z4016⟩,⟨Z758,(R u120 Z2056 120),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4141 u107 107)⟩,⟨Z1076,(R u101 Z2317 101),Z3615,Z1076⟩,⟨Z1500,Z2541,(R Z3923 u107 107),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z1515,Z2567,Z3937⟩,⟨Z452,Z1788,Z2799,Z4025⟩,⟨Z774,Z2117,Z3211,Z4147⟩,⟨Z1106,Z2340,Z3645,Z1106⟩⟩,⟨⟨Z158,Z1537,(R (R Z2641 u113 113) u123 123),Z3958⟩,⟨Z486,Z1867,(R u120 Z2898 120),Z4074⟩,⟨Z802,(R (R Z2193 u11 11) u41 41),(R u64 Z3277 64),Z802⟩,⟨Z1182,Z2368,Z3715,Z1182⟩⟩,⟨⟨Z290,Z1627,(R u120 Z2679 120),Z3979⟩,⟨(R Z598 u92 92),(R u37 Z1911 37),(R u57 Z2948 57),Z4109⟩,⟨Z884,Z2236,Z3384,Z884⟩,⟨Z1288,Z2388,Z3789,Z1288⟩⟩,⟨⟨(R u71 Z362 71),Z1732,Z2772,Z4002⟩,⟨Z701,(R u101 (R u71 Z1997 71) 101),Z3076,Z4129⟩,⟨(R Z991 u19 19),Z2269,Z3530,(R Z991 u19 19)⟩,⟨Z1408,Z2466,Z3876,Z1408⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1520,(R (R Z2589 u113 113) u122 122),Z3942⟩,⟨Z457,(R (R (R Z1817 u67 67) u97 97) u107 107),(R u120 Z2834 120),Z4029⟩,⟨Z787,(R Z2140 u41 41),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4152⟩,⟨Z1113,Z2346,Z3658,Z1113⟩⟩,⟨⟨Z163,Z1541,Z2651,Z3962⟩,⟨(R Z491 u73 73),(R u37 Z1873 37),(R (R u120 Z2910 120) u128 128),Z4082⟩,⟨(R u83 (R u65 Z840 65) 83),Z2224,Z3321,(R u83 (R u65 Z840 65) 83)⟩,⟨Z1194,Z2372,Z3722,Z1194⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z1655 u92 92) u95 95) u128 128),Z2687,(R Z3987 u84 84)⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1934 101),(R u57 Z2952 57),Z4114⟩,⟨Z907,Z2240,Z3433,Z907⟩,⟨Z1311,Z2411,Z3830,Z1311⟩⟩,⟨⟨(R u71 Z368 71),Z1751,Z2784,Z4008⟩,⟨(R u7 Z714 7),(R Z2035 u56 56),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4133⟩,⟨Z996,(R Z2273 u107 107),Z3566,Z996⟩,⟨Z1412,(R Z2484 u128 128),Z3886,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u93 Z1529 93),Z2594,Z3949⟩,⟨Z478,Z1839,Z2843,Z4065⟩,⟨Z794,(R u105 Z2147 105),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4157⟩,⟨Z1126,Z2356,Z3666,Z1126⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1545,Z2661,Z3970⟩,⟨(R Z569 u11 11),(R u101 Z1889 101),(R u57 Z2916 57),Z4097⟩,⟨Z866,Z2228,Z3333,Z866⟩,⟨(R u120 Z1217 120),Z2376,Z3775,(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1666 1) 37),(R u101 Z2736 101),(R (R Z3991 u84 84) u107 107)⟩,⟨Z679,(R u101 Z1939 101),(R u57 Z2956 57),Z4118⟩,⟨(R Z911 u84 84),Z2260,Z3452,(R Z911 u84 84)⟩,⟨(R (R Z1335 u89 89) u92 92),(R Z2434 u107 107),Z3861,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z440,Z1755,(R u120 Z2791 120),Z4012⟩,⟨(R u75 (R u71 Z742 71) 75),(R u120 Z2053 120),Z3158,Z4138⟩,⟨Z1056,(R u105 (R u101 Z2307 101) 105),Z3601,Z1056⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R u57 Z2490 57),Z3915,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u93 Z1533 93),(R Z2619 u19 19),Z3953⟩,⟨Z482,Z1845,(R u120 Z2886 120),Z4070⟩,⟨Z798,Z2156,(R u64 Z3270 64),Z4165⟩,⟨(R u71 Z1165 71),Z2362,Z3708,(R u71 Z1165 71)⟩⟩,⟨⟨Z264,(R (R Z1579 u27 27) u29 29),(R u120 Z2674 120),Z3974⟩,⟨(R u75 Z573 75),(R u101 Z1896 101),(R u57 Z2923 57),Z4105⟩,⟨Z878,Z2232,Z3341,Z878⟩,⟨(R u120 Z1228 120),Z2381,Z3782,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z331 71),Z1724,Z2758,(R Z3996 u84 84)⟩,⟨Z687,(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57),Z4123⟩,⟨(R u91 (R u83 Z958 83) 91),Z2265,Z3508,(R u91 (R u83 Z958 83) 91)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2457,Z3866,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z446,(R Z1761 u97 97),(R u120 Z2795 120),Z4019⟩,⟨Z759,(R u120 Z2057 120),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4142 u107 107)⟩,⟨Z1098,(R u105 (R u101 Z2320 101) 105),Z3616,Z1098⟩,⟨Z1511,Z2562,Z3925,Z1511⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
