import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2481618 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1392794) (lf 141302345441441) (lf 3162443)) (node (lf 86321931657349) (lf 117111747289221) (lf 16040943787) (lf 3506559)) (node (lf 35736342700049) (lf 101553901283135817486237712) (lf 132507057856721) (lf 11543273516)) (node (lf 97318390292645) (lf 1827035) (lf 141304224555201) (lf 15436734566))) (node (node (lf 581639) (lf 12685058221) (lf 129757741613220) (lf 3277151)) (node (lf 10330573015638421438472) (lf 114912455614661) (lf 139104396091627) (lf 105563317338136)) (node (lf 106113677861009) (lf 14832803989) (lf 827445) (lf 12080242740)) (node (lf 1433771) (lf 105181121517887267174711324) (lf 3482023) (lf 139652204838996))) (node (node (lf 112710479093893) (lf 9298023808193998979228) (lf 66528037642343) (lf 3178861)) (node (lf 51129505521677) (lf 1925327) (lf 8855504637150434525356) (lf 105563585773596)) (node (lf 55528894308389) (lf 53332287348809) (lf 139104127525053) (lf 123158187999296)) (node (lf 132504104607919) (lf 9298167940976811344076) (lf 3522841) (lf 136354743648356))) (node (node (lf 10805715085) (lf 1153027620096835744) (lf 136904835916005) (lf 3473785)) (node (lf 4228112411) (lf 663631) (lf 140203773485287) (lf 12885426216)) (node (lf 10920940896786848227364) (lf 136904298930389) (lf 17114710238) (lf 13422477384)) (node (lf 12148048020) (lf 1144036915530023070) (lf 3350935) (lf 12148048020)))) (node (node (node (lf 4630585349) (lf 68723839311925) (lf 9445746397716005191840) (lf 3293515)) (node (lf 117108257235077) (lf 1630279) (lf 68727060930667) (lf 11543085063)) (node (lf 88521357631641) (lf 132506252353737) (lf 8892402629997261095088) (lf 116559775957036)) (node (lf 130303739125925) (lf 53332555817045) (lf 141303419248833) (lf 16644694136))) (node (node (lf 40134926016521) (lf 16980091053) (lf 196819964199015) (lf 3440993)) (node (lf 84628054252200188107194376) (lf 8560262138234951729288) (lf 139104127639725) (lf 116558433779736)) (node (lf 8265006124671624773776) (lf 119311307415701) (lf 141303956185305) (lf 123157382692916)) (node (lf 35737416622125) (lf 121510733455517) (lf 3195149) (lf 16107044950))) (node (node (lf 647215) (lf 1432213954964602910) (lf 66527500754985) (lf 3375473)) (node (lf 121506840682651) (lf 6241787981) (lf 62129856929895) (lf 13892812828)) (node (lf 125906229436579) (lf 48934106505241) (lf 1153060608667254972) (lf 136352327729216)) (node (lf 132504104607889) (lf 1826911) (lf 3408169) (lf 136354877866086))) (node (node (lf 11879587985) (lf 46734412161093) (lf 136904835915977) (lf 3219847)) (node (lf 14966579355) (lf 1712335) (lf 9372026984762365821102) (lf 1695784)) (node (lf 89464347826477860678565896) (lf 136903762026649) (lf 141304359002305) (lf 131954818023496)) (node (lf 66524816023605) (lf 12986944728738600517712) (lf 3473729) (lf 66524816023605)))) (node (node (node (lf 11074084997) (lf 33538661785629) (lf 1876069) (lf 3342673)) (node (lf 117110136348821) (lf 126457663258823) (lf 68727060930637) (lf 16107044871)) (node (lf 123705863954585) (lf 1794261) (lf 1024121) (lf 126455380754476)) (node (lf 8707709974640019669132) (lf 53332555767885) (lf 3187075) (lf 17047347326))) (node (node (lf 83572548509828) (lf 139101174472885) (lf 16040927463) (lf 3539297)) (node (lf 14563942553) (lf 745549) (lf 139104396091597) (lf 126454038577176)) (node (lf 1400995) (lf 188022797303895) (lf 16712007896) (lf 136351522422836)) (node (lf 26941055115281) (lf 123709890928797) (lf 3244303) (lf 125359358771296))) (node (node (lf 1695889) (lf 11806208975238779502624) (lf 66527500738633) (lf 3482023)) (node (lf 121508719763613) (lf 14027432133) (lf 69826572574767) (lf 125354795368476)) (node (lf 125906229436549) (lf 53332287332377) (lf 210015244632158) (lf 15301640259)) (node (lf 33538661720085) (lf 53332690001951) (lf 3522857) (lf 138554572243056))) (node (node (lf 1220629) (lf 97926681115943859833552900) (lf 136905372803273) (lf 3473789)) (node (lf 35736342749209) (lf 1712209) (lf 62129856716849) (lf 15301640232)) (node (lf 15772000427) (lf 1117015867454554312) (lf 141304358904033) (lf 14227767375)) (node (lf 35737953443865) (lf 12986944728738332016672) (lf 3178821) (lf 35737953443865)))) (node (node (node (lf 11074183301) (lf 12953559221) (lf 130307766132901) (lf 3473751)) (node (lf 1302681) (lf 99135754527527676485877828) (lf 59930162339885) (lf 85772107743256)) (node (lf 123705863938201) (lf 14832836821) (lf 1024101) (lf 139649520484396)) (node (lf 4228243499) (lf 53332555702301) (lf 3326211) (lf 126458065109076))) (node (node (lf 9887797121270329483268) (lf 103915996946589) (lf 62129454243941) (lf 3424615)) (node (lf 10671595675) (lf 1695949) (lf 139104127590573) (lf 139648178307096)) (node (lf 29140078370853) (lf 53332287348821) (lf 68726792364093) (lf 12885549120)) (node (lf 35737416572945) (lf 139103053717709) (lf 3408153) (lf 138553498501216))) (node (node (lf 113261375897744) (lf 140750441906352) (lf 66528037642281) (lf 3375481)) (node (lf 8117414155484147122316) (lf 15906480325) (lf 132507192090855) (lf 138548935098396)) (node (lf 1433763) (lf 53332287234073) (lf 140754603065566) (lf 17046683715)) (node (lf 103915996881045) (lf 105784551419033653416149022) (lf 3473717) (lf 139654889193596))) (node (node (lf 29139004497941) (lf 125908377215173) (lf 1925227) (lf 3383707)) (node (lf 53328528777241) (lf 53331750363153) (lf 13577312605488242360368) (lf 16912449576)) (node (lf 1417261) (lf 6376087579) (lf 141304224751841) (lf 15033172047)) (node (lf 1540266) (lf 141302345490653) (lf 3424585) (lf 1540266))))) (node (node (node (node (lf 1335429) (lf 1548349) (lf 141302345375905) (lf 3195211)) (node (lf 99516339658901) (lf 125907840311429) (lf 130857723322538) (lf 3539327)) (node (lf 53328528744465) (lf 123709085556937) (lf 141303419314353) (lf 109962706092076)) (node (lf 103915728511147) (lf 14967070875) (lf 141303956250849) (lf 16107044943))) (node (node (lf 1122313) (lf 12685058205) (lf 1062977070777794724) (lf 3318163)) (node (lf 10330573028833030774804) (lf 128106595131529) (lf 132507057873069) (lf 109961363914776)) (node (lf 123705863905425) (lf 14295802005) (lf 696373) (lf 13893009460)) (node (lf 16040452267) (lf 123709890978005) (lf 3547567) (lf 15033172054))) (node (node (lf 918828891648401540) (lf 69823350956079) (lf 62129454243913) (lf 3309933)) (node (lf 85837127663781805736280084) (lf 1925339) (lf 9298240007368015970476) (lf 10469531676)) (node (lf 55528894341157) (lf 66526963769431) (lf 140754468831452) (lf 125357211287616)) (node (lf 106114751766673) (lf 8265136760400524181660) (lf 3391773) (lf 138553766936676))) (node (node (lf 10805715081) (lf 565315) (lf 128108608659657) (lf 3506553)) (node (lf 1319071) (lf 647239) (lf 140203773452463) (lf 548904)) (node (lf 10920940892388331913224) (lf 123709622493337) (lf 141304359002361) (lf 123158724870216)) (node (lf 103366241058964) (lf 1843297) (lf 3375425) (lf 103366241058964)))) (node (node (node (lf 4630618117) (lf 35738221912093) (lf 9445746397716005126304) (lf 3342667)) (node (lf 117110136316053) (lf 56630687899719) (lf 62129722712109) (lf 12080021511)) (node (lf 106113677910173) (lf 8855446076609906966728) (lf 9445818464107209818288) (lf 11543429164)) (node (lf 103915728511141) (lf 68725987057755) (lf 9482770506746634698944) (lf 16912449615))) (node (node (lf 40134926082057) (lf 16980091037) (lf 196819561537606) (lf 3473761)) (node (lf 10805780629) (lf 8560262142083443769480) (lf 139104396091621) (lf 10201251864)) (node (lf 1335331) (lf 121510330671253) (lf 140754200363224) (lf 125356405981236)) (node (lf 35737416622121) (lf 139103053766813) (lf 3244301) (lf 16643981398))) (node (node (lf 9961593105864873607174) (lf 1581121) (lf 57731273269289) (lf 3408241)) (node (lf 103914386186389) (lf 7315529805) (lf 69826572574827) (lf 116558702215196)) (node (lf 99517413499013) (lf 66526426882073) (lf 139104060407996) (lf 138551351017536)) (node (lf 864788446912544912) (lf 53332690034775) (lf 3424553) (lf 138553901154406))) (node (node (lf 14027071633) (lf 55531042054213) (lf 136905372803301) (lf 3375485)) (node (lf 1826975) (lf 1695943) (lf 9372026984762097385646) (lf 14227767336)) (node (lf 1400875) (lf 136904298930377) (lf 141304358969585) (lf 136352864600136)) (node (lf 31339638497305) (lf 106389051217826615441096736) (lf 3506497) (lf 31339638497305)))) (node (node (node (lf 13221568645) (lf 68723570810925) (lf 59930162274341) (lf 3391829)) (node (lf 117110136283269) (lf 15436726471) (lf 68727060930605) (lf 16643981319)) (node (lf 123708011454623) (lf 1786068) (lf 991333) (lf 131952938975276)) (node (lf 8707709976289488437388) (lf 68725987057749) (lf 3227907) (lf 14227783764))) (node (node (lf 109960827576452) (lf 106115557073053) (lf 16040911047) (lf 3391845)) (node (lf 88520954912905) (lf 745551) (lf 139104396091565) (lf 131951596797976)) (node (lf 1351717) (lf 188022394642502) (lf 140754200363224) (lf 138550545711156)) (node (lf 62125695672361) (lf 139103322218701) (lf 3260687) (lf 126458870415456))) (node (node (lf 1433759) (lf 11806208975238511067168) (lf 66527500738601) (lf 3506545)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 69826438324327) (lf 126454307012636)) (node (lf 810742502000967812) (lf 48933972287513) (lf 210015244632126) (lf 16107044931)) (node (lf 4094074917) (lf 69825498701855) (lf 3391789) (lf 139654083887216))) (node (node (lf 15944596496403) (lf 117111747322053) (lf 1080992019110461640) (lf 3506557)) (node (lf 53328528793625) (lf 53331750395977) (lf 13577312605488510992464) (lf 15435874344)) (node (lf 15772016811) (lf 1008925627771322520) (lf 141304358904001) (lf 14228774996)) (node (lf 66524816023593) (lf 12986944727638820388896) (lf 3227973) (lf 66524816023593)))) (node (node (node (lf 13221798021) (lf 12953559213) (lf 129757943210180) (lf 3490135)) (node (lf 1294488) (lf 99135754527523827993837576) (lf 110016824881924623630434348) (lf 10200875032)) (node (lf 106113677893777) (lf 14564368581) (lf 1024085) (lf 105565196386356)) (node (lf 7449600047) (lf 68725987057693) (lf 3350935) (lf 131955623329876))) (node (node (lf 95117487743109) (lf 139100905971885) (lf 66527500755045) (lf 3457383)) (node (lf 14698127515) (lf 1794253) (lf 130307497500845) (lf 10469310492)) (node (lf 24741763391493) (lf 48934106603593) (lf 1711436585126035516) (lf 13893107776)) (node (lf 62126769446953) (lf 121510330736797) (lf 3424537) (lf 139653010145376))) (node (node (lf 1187857) (lf 140750441906336) (lf 62129453998121) (lf 3408249)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 140203907735787) (lf 139648446742556)) (node (lf 1892515) (lf 66526963769369) (lf 17181958382) (lf 13422420040)) (node (lf 103366241058964) (lf 140202833862875) (lf 3506485) (lf 103366241058964))) (node (node (lf 46731190542357) (lf 117111478853765) (lf 7449976939) (lf 3408255)) (node (lf 35736342732817) (lf 62127843385361) (lf 13577312604388730732592) (lf 17046683688)) (node (lf 90671650296583557193433100) (lf 14967087323) (lf 141304224751809) (lf 15034081376)) (node (lf 1540250) (lf 123710025212065) (lf 3457353) (lf 1540250))))) (node (node (node (node (lf 1327236) (lf 35738221977645) (lf 9445746397716005191888) (lf 3244363)) (node (lf 117108525703317) (lf 125908377182341) (lf 1941613) (lf 10469212167)) (node (lf 53330676293657) (lf 132505178579145) (lf 9445818464107210014928) (lf 11543371820)) (node (lf 130304007577771) (lf 1794203) (lf 141303956250817) (lf 16107823216))) (node (node (lf 22541666164741) (lf 16980091061) (lf 1892455) (lf 3375457)) (node (lf 10330573028832560971784) (lf 8560262142083443769540) (lf 139104127639781) (lf 10201194520)) (node (lf 123708011454617) (lf 121510599237829) (lf 2039929) (lf 116560312827956)) (node (lf 1958063) (lf 139103322218715) (lf 3383707) (lf 15301640278))) (node (node (lf 647185) (lf 69823350956063) (lf 62129454243881) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 128657491869900) (lf 9298226494919463764140) (lf 109961632350236)) (node (lf 99517413499043) (lf 53332287348761) (lf 140754468831420) (lf 126456722931776)) (node (lf 132504104607917) (lf 9298167940976811278492) (lf 3522845) (lf 139653278580836))) (node (node (lf 11879456905) (lf 581699) (lf 136905372803303) (lf 3539321)) (node (lf 14966595743) (lf 778319) (lf 9372026984762366017742) (lf 13422362664)) (node (lf 10920940896786378424328) (lf 136903762026697) (lf 141304359002353) (lf 125357748158536)) (node (lf 35737953542185) (lf 53332690051161) (lf 3408193) (lf 35737953542185)))) (node (node (node (lf 4630683653) (lf 68723839311917) (lf 9445746397715736690848) (lf 3178833)) (node (lf 99516339626117) (lf 98530627489893313900199942) (lf 68727060930661) (lf 14227767303)) (node (lf 123705863954589) (lf 8265082710607389065360) (lf 9445818464106941382832) (lf 123156845821996)) (node (lf 130304812884133) (lf 53332555816989) (lf 9482770504547611443392) (lf 16913129596))) (node (node (lf 84122371432581) (lf 106115557138605) (lf 1612349146718330950) (lf 3490145)) (node (lf 14563877013) (lf 8560262142083443753096) (lf 132507057823949) (lf 123155503644696)) (node (lf 1351843) (lf 990910679573102740) (lf 17181909224) (lf 126455917625396)) (node (lf 62125695688745) (lf 123709890928845) (lf 3162383) (lf 16912449622))) (node (node (lf 1302673) (lf 11806208975238779568176) (lf 62129454227529) (lf 3441009)) (node (lf 121508719730843) (lf 5167947789) (lf 69826572574823) (lf 10469687324)) (node (lf 125906229502117) (lf 53332287332425) (lf 2089087) (lf 139650862661696)) (node (lf 1080961229026328720) (lf 69825498701915) (lf 3457321) (lf 139653412798566))) (node (node (lf 14027202705) (lf 97926090784102505085681668) (lf 132506789388489) (lf 3391869)) (node (lf 1318945) (lf 1827023) (lf 9372022478413690945710) (lf 704552)) (node (lf 11745468587) (lf 136904298930329) (lf 141304358969569) (lf 138551887888456)) (node (lf 66524279119913) (lf 12986944728738600517664) (lf 3522881) (lf 66524279119913)))) (node (node (node (lf 10000375941) (lf 68723570810909) (lf 13134568226422339960868) (lf 3359063)) (node (lf 810733705035423876) (lf 1646665) (lf 62129722466349) (lf 16912449543)) (node (lf 88521223381137) (lf 1744981) (lf 991317) (lf 136350985551916)) (node (lf 1433647) (lf 53332555767837) (lf 3252619) (lf 123159530176596))) (node (node (lf 24740957921293) (lf 139101174472877) (lf 130857454854342) (lf 3457381)) (node (lf 972865490711117960) (lf 876623) (lf 132507057627309) (lf 136349643374616)) (node (lf 24741763391523) (lf 1540282755513507910) (lf 140754200363224) (lf 139650057355316)) (node (lf 35737416605713) (lf 123709890863261) (lf 3326223) (lf 131956428636256))) (node (node (lf 1695903) (lf 11806208974138999439392) (lf 57731139051561) (lf 3539313)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 69826438291503) (lf 131951865233436)) (node (lf 1026915284114751620) (lf 66526426865689) (lf 210015244501054) (lf 16643981379)) (node (lf 4094074901) (lf 69825364451415) (lf 3522861) (lf 138555109113976))) (node (node (lf 29138736029715) (lf 125907840344261) (lf 1117024664621465800) (lf 3539325)) (node (lf 53330676293663) (lf 62128917192781) (lf 13577312605488510992432) (lf 16107044904)) (node (lf 15771984035) (lf 1117015867454554264) (lf 141304358772929) (lf 704591)) (node (lf 66524816023577) (lf 123710025212121) (lf 3342663) (lf 66524816023577)))) (node (node (node (lf 7231862348606289805445) (lf 12953559197) (lf 129757943210148) (lf 3539287)) (node (lf 1253401) (lf 99135754527527676485877768) (lf 110016824868412175078228012) (lf 94568200896536)) (node (lf 123705863938193) (lf 14564368533) (lf 1024053) (lf 12080144436)) (node (lf 1450159) (lf 68725718556701) (lf 3416479) (lf 136353669906516))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 57731273498697) (lf 3506535)) (node (lf 119857371906203) (lf 1925325) (lf 139104127393965) (lf 94568469331996)) (node (lf 55528357437477) (lf 66526426882133) (lf 141304224653501) (lf 116561118134336)) (node (lf 62125695639569) (lf 139103053717661) (lf 3473689) (lf 126459138850916))) (node (node (lf 2214731785) (lf 1153027620096835744) (lf 66527500509225) (lf 3424633)) (node (lf 4228128799) (lf 15906480269) (lf 140203907735783) (lf 11543085096)) (node (lf 1892527) (lf 66526426767385) (lf 17181958366) (lf 13893173320)) (node (lf 12617949348) (lf 140202833862815) (lf 3522869) (lf 12617949348))) (node (node (lf 29138736029701) (lf 125907571875973) (lf 16040960235) (lf 3441023)) (node (lf 53328528777233) (lf 62128917192721) (lf 141303419363565) (lf 98967589650476)) (node (lf 90673421238059478307651620) (lf 1810651) (lf 141304224686305) (lf 15301640271)) (node (lf 12617859226) (lf 141302345490649) (lf 3490121) (lf 12617859226))))) (node (node (node (node (lf 2483101701) (lf 35738221977629) (lf 8302034753247350751392) (lf 3260747)) (node (lf 99516071190661) (lf 954875284611965060) (lf 62129722712165) (lf 327687)) (node (lf 53330676293649) (lf 132506252353741) (lf 9445818464107210014896) (lf 13892943916)) (node (lf 103915460059301) (lf 1810525) (lf 141303956119745) (lf 16643981391))) (node (node (lf 22541666230281) (lf 12684992669) (lf 1612349146718330950) (lf 3408225)) (node (lf 10330573028833030774792) (lf 7969930299079227113608) (lf 130307900350637) (lf 13892780056)) (node (lf 123708011454609) (lf 121510599237781) (lf 1693419987324829752) (lf 12080300084)) (node (lf 1450033) (lf 139103053766869) (lf 3178765) (lf 15435874390))) (node (node (lf 647199) (lf 1432179870104141854) (lf 66527500755017) (lf 3342703)) (node (lf 85837127663781805736230924) (lf 5436448837) (lf 1957999) (lf 10469629980)) (node (lf 125905692565667) (lf 66526426882121) (lf 140754468700348) (lf 131954281152576)) (node (lf 132503030833297) (lf 9298154428528259072156) (lf 3375401) (lf 131956831289446))) (node (node (lf 14026940553) (lf 1613893) (lf 132506789404873) (lf 3187075)) (node (lf 1302683) (lf 909391) (lf 8855513644349823500462) (lf 647208)) (node (lf 10920940896786848227336) (lf 119311307448473) (lf 141304359002337) (lf 126457259802696)) (node (lf 35737953542169) (lf 53332690051153) (lf 3440961) (lf 35737953542169)))) (node (node (node (lf 4630814725) (lf 68723839311901) (lf 9445746396616225063072) (lf 3244369)) (node (lf 117108525670533) (lf 13826064583) (lf 62129722662957) (lf 15301640199)) (node (lf 106113677910169) (lf 8855378520966094717072) (lf 9445818463007429755056) (lf 125355869110316)) (node (lf 8707709976289488486540) (lf 68725718605853) (lf 9482761497348356702400) (lf 17046683727))) (node (node (lf 110511187370117) (lf 106115557138589) (lf 131407277777095) (lf 3514795)) (node (lf 10805780617) (lf 647245) (lf 132507057823917) (lf 125354526933016)) (node (lf 11476967587) (lf 1540282755513507910) (lf 17181909208) (lf 131953475846196)) (node (lf 35737416605737) (lf 139103322218709) (lf 3211535) (lf 17046683734))) (node (node (lf 1433745) (lf 11806208975238779568160) (lf 62129454227497) (lf 3457393)) (node (lf 103914654638229) (lf 7315628109) (lf 62129856897071) (lf 123155772080156)) (node (lf 125905692565637) (lf 66526963769429) (lf 69826438225983) (lf 704579)) (node (lf 1482805) (lf 69825498701911) (lf 3506473) (lf 136355548954736))) (node (node (lf 7674638256168252833928) (lf 97926681079912863791333380) (lf 136904835899593) (lf 3416479)) (node (lf 35736342749213) (lf 1958095) (lf 1974385) (lf 15033172008)) (node (lf 11611234467) (lf 136903761928345) (lf 141304358969537) (lf 139651399532616)) (node (lf 66524279119897) (lf 12986944728738600452128) (lf 3547567) (lf 66524279119897)))) (node (node (node (lf 11074117765) (lf 68723570745373) (lf 130307766132933) (lf 3424599)) (node (lf 954848893111279748) (lf 40136939708425) (lf 68726792429613) (lf 17046683655)) (node (lf 106113677893785) (lf 12544200349672429617172) (lf 991285) (lf 138550008840236)) (node (lf 7449485359) (lf 68725987057741) (lf 3285391) (lf 125358553464916))) (node (node (lf 9887797112474236461060) (lf 139101174472861) (lf 1908841) (lf 3359079)) (node (lf 1269787) (lf 12175328519692063703106) (lf 139104127590605) (lf 138548666662936)) (node (lf 29139809902627) (lf 1777753) (lf 2072701) (lf 109964048269376)) (node (lf 62126769446957) (lf 139103322218653) (lf 3375385) (lf 136354475212896))) (node (node (lf 1695919) (lf 106115489988768) (lf 66528037642313) (lf 3252619)) (node (lf 8117414157133615939732) (lf 14832738501) (lf 110621361574202983892762670) (lf 136349911810076)) (node (lf 1026919682161262724) (lf 66526963769417) (lf 1720444884026638398) (lf 16912449603)) (node (lf 11363464596172608667668) (lf 69825364418591) (lf 3391797) (lf 139654620758136))) (node (node (lf 15944596496389) (lf 112713432342661) (lf 1117024664621449416) (lf 3359103)) (node (lf 35736342732825) (lf 62128917192777) (lf 111225344864161882050265136) (lf 16643981352)) (node (lf 1053937981860438178) (lf 6376104027) (lf 141304224751857) (lf 1695830)) (node (lf 66524279021593) (lf 123710025212113) (lf 3375433) (lf 66524279021593)))) (node (node (node (lf 73735) (lf 16980123837) (lf 127558718357668) (lf 3178845)) (node (lf 10330428900450345582600) (lf 99135754527527676485861384) (lf 132507057873125) (lf 98966247473176)) (node (lf 123708011454621) (lf 14832804037) (lf 827477) (lf 109963242962996)) (node (lf 16040468655) (lf 68725718491165) (lf 3449251) (lf 138552693194836))) (node (node (lf 95118293049477) (lf 139100905906333) (lf 57731273498665) (lf 3539303)) (node (lf 1286173) (lf 1794255) (lf 9298240007368016167116) (lf 98966515908636)) (node (lf 29139809902597) (lf 48934106603545) (lf 141304224522429) (lf 12885606464)) (node (lf 106114751783085) (lf 139103053652125) (lf 3490073) (lf 131956697071716))) (node (node (lf 5435957257) (lf 140750441808032) (lf 132506789404901) (lf 3449251)) (node (lf 6375612447) (lf 8707854109071898083468) (lf 140203907735727) (lf 12080021544)) (node (lf 15436464290) (lf 123709622493385) (lf 140754603065566) (lf 116561655005256)) (node (lf 12617949332) (lf 1008928926708908190) (lf 3277119) (lf 12617949332))) (node (node (lf 46732801155093) (lf 125908377247941) (lf 15906726059) (lf 3473791)) (node (lf 53330676293661) (lf 101553310987325458780586000) (lf 132507192074417) (lf 105564659515436)) (node (lf 90673421238059478307602444) (lf 14832853147) (lf 141304224686273) (lf 15302516836)) (node (lf 12617859226) (lf 141302345474257) (lf 3539273) (lf 12617859226))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f6e3c983430f29 0x1f761a1835b0d55 0x1f7e1c683cb07d9 0x1f8617a839907e5) (w 0x43608e810d00b1 0x151208ec66f0bad 0xebc2a147e38462 0x164c32b86048fcb)) (q (w 0x184a3f3c001056e 0x112437246138cde 0x168c2f647e98ece 0x18d632886348bdb) (w 0x164e00085950b25 0x19742cac65f0bcd 0x1fb633c86368fd7 0x19b23f7c3690a5d))) (q (q (w 0x1fce2f287f18cde 0x1fd6257814d0839 0x16d23fbc39b07d9 0x64a2cdc04b0b36) (w 0x88c0f14193807a 0x1fe604881e28b6b 0x16e2091c12300b1 0x17722ebc5d70cde)) (q (w 0xd2c3b045dd8b46 0x1ff633c85e28ff7 0x185a3ffc4b70589 0x200e33e88018cbe) (w 0x12402c3bd0a95 0x20260a4880782a2 0xfb2405c0f704a9 0x133427a480d879e)))) (q (q (q (w 0x169430a8330901f 0x204e31b84289023 0x1240ac65f0cb9 0x197c33e48178032) (w 0x7c412948198c72 0x167c30b83309037 0x39c0fd481d8cfa 0x27440fc09b044a)) (q (w 0x208e33c86769043 0x22c412c22503bd 0x1d7c41086a3104f 0x1d94290851f0e3e) (w 0x20ae40481dc9053 0x22c416c80903c1 0x145c3af871f105f 0xfb2418c76b0a2a))) (q (q (w 0x20c2419c39501fe 0x77a418c8290af2 0x20de04588358462 0x202441cc22503b9) (w 0x18e241ec8291077 0x206421446398cbe 0x1d8426683cf0aa2 0x14c421b84610ece)) (q (w 0x158c1b487690ede 0x148c3b5875f0aee 0x1d8c41e871f0a2e 0x952418c8291062) (w 0x171c2f1816103a6 0x6ec21486370b4a 0x11843b386e5099a 0x74e28b876b086e))))) (q (q (q (q (w 0x15440ea84f104a9 0x189433e80a307e2 0x16942cf85b70bc6 0xf3c19886150c2e) (w 0x74c29883370ec2 0x79c08285170ed6 0x7563fe867683a7 0x1dbc3b181d30e6d)) (q (w 0x158c2bc857b0ed2 0x20a428b876b0aee 0x154a0e9c8310d46 0x20f438f44f183aa) (w 0x5340ee41d383a6 0x19de41186488b4b 0xf3c3fec4f50aa2 0x1dbc3b18829899a))) (q (q (w 0x1d9c21b856f0b0e 0x1d94235876908c2 0x1db4288876b0a32 0x15b43b7483183a6) (w 0x13d41cd84cd0ec6 0x1684336864f0a76 0x9542f285e90b3a 0x20c439b80f703e2)) (q (w 0x1b942308767086e 0x14643b2846b0ed2 0x74c3b685110ed6 0x1cdc11687028b3b) (w 0x192a418c1bb0366 0x16743b0483d8fe2 0x20fe19184208b3b 0x1da4418859d090a)))) (q (q (q (w 0x774101846b0dca 0x244362808b0d46 0x1c7c288876b03c2 0x1d9428d875f0a3a) (w 0x16760e9876d0a32 0x167420f83290a61 0x1d7c28e871f03c2 0x1dac28c87650a36)) (q (w 0x16760e9876d0a22 0x19b6336866f0c4d 0x18b2418c3690a61 0x21062f5862d8c5e) (w 0x1d9438f88090b39 0x74c3b685190a3a 0x1676230852c83a7 0x14aa421c3bd0a8d))) (q (q (w 0xc6c20f484588d6 0x1464112876c908f 0x21260f088090eca 0x180a425c2c30789) (w 0x12c15b85af0cd2 0x213e26784c9109b 0x21240e9831d0a5d 0x214633c86489093)) (q (w 0x77c429c12d102d 0x212442bc1dd10ab 0x216607480bc9093 0xb1242dc80903c5) (w 0x151425282db06fa 0x1db40e9875d0a8e 0x1d7c28f87650a36 0x208c312485d9092)))))) (q (q (q (q (q (w 0x1db4112885c90bf 0x2126424875f0a36 0x1ffa42ec4610a55 0x13c412647ff894a) (w 0x21861b787aa89e3 0x1e543d0856d0f39 0x1ccc2bd873090c7 0x159c3a048658e36)) (q (w 0x21a63b9805890cf 0x21ae1b783670f39 0x14d2436c57b0a69 0x4742f245358af2) (w 0x11bc298486f83ae 0x21ce25c854490e3 0x18a22e9c66f0ba5 0x21d61f9859f8b3e))) (q (q (w 0x77243bc4b30a89 0x19bc31948798462 0x21ee13c841e8c67 0x21b22e2c5a30b89) (w 0xbac155487d86de 0x16842ec487f85d2 0x220e2b4855a9103 0x952442c4030251)) (q (w 0x168433048878fd6 0x148429187969113 0x223626e855a9117 0x150a447c23b03b9) (w 0x150a448c2d905ae 0x170a449c485070e 0x51444745c38cde 0x53425c841c8cdf)))) (q (q (q (w 0x225e0a281e2912b 0x147c39548998476 0x222e44587251137 0x227639885230f39) (w 0x1c5a44fc36f0a65 0x1e7a450c2050412 0x229629188a38a3a 0x18da453c5630a55)) (q (w 0x8dc2a3463790a2 0xc0c2074851877a 0x22ae238852a9153 0x1552456c22b0a8d) (w 0x21bc12a48af879e 0x22c62b1854690df 0xada459c22103f5 0x15a42a246038c06))) (q (q (w 0x22de26684f2916b 0x7e245cc2790835 0x2e40fd48bb82da 0x22fe45d8059117b) (w 0xa62442c0e31109 0x1422460c29b00be 0x155a461c2e905de 0xada2abc4cd079e)) (q (w 0x1622c8c5910c02 0xb12462c069033e 0x232625088c78962 0x232e0e481c100b1) (w 0x1b32466c21f0a8d 0x127c20d48cf868e 0x234e18882c491a3 0x10d246ac09900b1))))) (q (q (q (q (w 0x128428248d789b2 0x236e255854291b3 0x21ea46ec4db0ab5 0xd1c36288df88c6) (w 0x1b2c28986d10d9a 0x115c36a48e18a2a 0x107413c84ab0d8a 0x144436c8437083e)) (q (w 0x145436585130da2 0x2396118854691c7 0x202447188e10a4d 0x144c36885170d7e) (w 0x129425b88d291c3 0x1b4428886d90d92 0x108428a86cb0a26 0x149a469c5130da2))) (q (q (w 0x9e43628447119e 0x144c36888e10da6 0x202446985150d96 0x145c28986bf0da2) (w 0x53c0a38004919f 0x16cc32285de91a7 0x92602582490b67 0x18522efc21903b9)) (q (w 0x199c2d346158cf2 0xbf415b80370c02 0x1614296460185ea 0x2f2470c46b0c8b) (w 0x238e100831101ce 0xa72473c35d0a4d 0x149a474c45b05ee 0x44409148eb86ae)))) (q (q (q (w 0x8a40b881908223 0x6462ca85ba8247 0x16fa476c27d083d 0x28c33185bf8c5e) (w 0x165c30348ef8a4e 0x4ec0b44597856e 0x23c613f84208c0f 0x14ba479c2dd01b5)) (q (w 0xac05448f586da 0x14aa47cc35311ef 0x3e447b48fb88de 0xd4408280a291fb) (w 0x24061b7853091ff 0x240e2e686510b79 0x7c401581690152 0x181415b49058376))) (q (q (w 0x241e17b83f28c0b 0x172a484c5950bf1 0x15e43dd45958b2a 0x243622f841c9217) (w 0x172a487c14d03c5 0x16540b445cb8cbe 0x244e2bd852c9223 0x3fc443c8870a4d)) (q (w 0x16862d085cc922b 0x173248bc36f0a5d 0x11a429548899112 0x246e04881de9233) (w 0x245248ec08b03bd 0x247e1ad81f5036e 0x12a2ebc5d70151 0x79c3a645af8b5e))))))) (q (q (q (q (q (q (w 0x6dc0fa88869243 0x168e2d185c09247 0x23f22ddc65f0b75 0x8b40ee45c186b2) (w 0x24961ac890691fb 0x162493c0f907e5 0x10aa0e1c1c3037e 0x22042e649298516)) (q (w 0x220630a85c68b9b 0x24ae238836b0a65 0xbdc29388750cb9 0x24b60d7888690eb) (w 0xcb2497c2f90539 0x152a498c3b106be 0x5dc1004933890a 0x29c0c88254926b))) (q (q (w 0x5042278168926f 0x182e30582b69273 0x171a49dc2090e99 0x12c42a1493d8fda) (w 0x167e2cf8616927f 0x18542fb461787da 0xa644a1c32f1283 0x251e221828b128b)) (q (w 0x19324a4c4dd0869 0x17ca32ec65d0cbe 0x45406d45f38cae 0xf2c1974657807a) (w 0x253624081769297 0x106a4a7c33d0f45 0xbdc27d495188da 0x255616183c092a7)))) (q (q (q (w 0x125e24b84930f7d 0x255e17782e90a19 0x1fa422e84470de5 0x50c09c86f08fd3) (w 0x256e22b86e492b3 0x143c16d847d0589 0x17340b0450d8a1a 0x19e633c881292bb)) (q (w 0x7ea409c0ed04b9 0xd3c4a7495f86fe 0x25860a0870e929f 0xd3e1a783550d59) (w 0x17c21aac5b30095 0xafc1e345b38b22 0xba420643c78572 0xf5442645f185da))) (q (q (w 0x11f42ad43d587ae 0x258e257842287af 0x89c4b2c17103f1 0x7bc0f6869a92cf) (w 0x25ae1bd855c92d3 0x25b625d84a70589 0x144b7c16f03f1 0x25ce01f800492e3)) (q (w 0x15724bac1410dc1 0x89c45f497787b6 0x114c22c87be917f 0x91e1aa824692f3) (w 0x97a1aac4cd0851 0x68c4a6497b8ae6 0x13b617784ec929b 0xf821efc2ed07bd))))) (q (q (q (q (w 0xbbc27543e185da 0x13a617784e889d7 0x1f6a272c2ef09c9 0xbbc27347db929e) (w 0xc2e174830a89cf 0xc3a186c2e90619 0xbbc462430f85d2 0x24ae2c1892a918b)) (q (w 0xa3217fc2e105fd 0x98c136428d8042 0x9c6131827084db 0x135a1ecc2e507b1) (w 0x98c13744d785ce 0xc06170830084df 0x48a442c06b1109 0x82c48f41238952))) (q (q (w 0x21d622b8874923f 0x2412300c2e10c01 0x255c286490588b6 0x62cc80008a1b) (w 0x12a2ccc5b10095 0x182415b404b8b5a 0x16b632885fa856f 0x193a2d8c6510c75)) (q (w 0x18bc2fe45fb8ca2 0x1826317861a8bfb 0x17522fcc65f0bf1 0x17bc2e845d58bde) (w 0x12e333804a8ba3 0x180a2d4c6690b51 0x188c15b45ef8cd2 0x62f08000856f)))) (q (q (q (w 0xa3617182650519 0xa3a148c2eb0521 0xbac149428f85d6 0x17861ab88748527) (w 0x180e1a3835d0d55 0x180e30187fb0d45 0x1f743d1834b0d59 0x95c04c81c28c37)) (q (w 0x89c0c946238436 0x18be02681cc8327 0x14aa31dc48f09f5 0x19462bb864f88ca) (w 0xa1a32fc1910151 0x199e20f841d05b2 0x6dc27d466988c2 0x21d62e5864c8ff7))) (q (q (w 0x6cc27d494f89f6 0x15ec2bc874092fb 0x26061e4855c92ff 0x23a21ecc62107b1) (w 0x14b2310c02b06b2 0x260e2bb88e988ca 0x7724c2c5ad0b79 0x242414f4987828a)) (q (w 0x262e04680049313 0x1d324c6c5d10bfd 0x5fa4c7c57b0ac6 0x5a24c8c1b1006a) (w 0x21324c9c02b08b6 0x1b624cac3cd07a6 0x17e4326499780f6 0x266e26685529333)))))) (q (q (q (q (q (w 0x10d413382890531 0x13e424284c70836 0x26762d685fb09f6 0x267e17c82f31329) (w 0xe261c483910c15 0x15441c8c803065d 0x10d40d284e89007 0x2686101854a89d3)) (q (w 0x194a4d1c4610839 0x18542db49a58c5a 0x41407b86ce934f 0x26ae39182c49353) (w 0x59a4d6c4b7094a 0x187419949af8ba2 0x164430649b18516 0x9142cc49b38602))) (q (q (w 0x4e443749b58486 0x26e62638434936f 0x4e44c949bb8512 0x258609c8960937b) (w 0x16aa4dfc73b0589 0x16cc13645ab8be6 0x2706263855a8b67 0x1ff24e1c4a50a95)) (q (w 0x106a3fec445099a 0x25424e2c27508c6 0x121c27a427584ea 0x13342a844878996) (w 0x27262348530938f 0x27224e5c36b11f5 0x1ba416249c986d6 0xb9c1728550939b)))) (q (q (q (w 0x37406f8554939f 0x274625c854a81bf 0x274e2b4857f0fa5 0x274c3a685650e8d) (w 0x1de42be878293a7 0x1e3c2b4873893ab 0x2766015816693af 0x276e17082e507e1)) (q (w 0x277617082e709f1 0x277e2b385650f69 0x277c3e9857d0f75 0x219e433874c93bf) (w 0x27862b485810f75 0x29a26bc64709ad 0x4cc0b0401f803e 0x9c08080a88c8f))) (q (q (w 0x6cc0dd86fe93c7 0x279e082888693cb 0x27a639784ab0e55 0x231e3df877f118d) (w 0x12dc4f5c7850589 0x12f44f549ed8956 0x27b446349ef8966 0x27c63b982c4918f)) (q (w 0xb124f9c105049d 0x9430349f58f1a 0x27de30a83328c0f 0x21324fcc1b70db9) (w 0x1d463be87510d1e 0x27ee117822d0d79 0x27f60dc810104a9 0x101a15bc2b70c85))))) (q (q (q (q (w 0x53447e44078792 0x6ac121824c8c87 0x1a14361884c93ff 0x65e0cb81608d87) (w 0x12150c2a10a09 0x280e0a58a01828a 0x11a43964a0583ba 0x645004a078e3e)) (q (w 0x282e2b7852c9413 0x213a506c3cf0661 0x13ec27a82fd05ea 0x213e0dd880a85eb) (w 0xa72507c2391409 0xb8417189dd1332 0x284e4c586d29423 0x285635f82330df9))) (q (q (w 0x285e237836b0a61 0x7c403d80f711f1 0xc241b5840e91f3 0x5344b14a198b06) (w 0x286e11781de92c7 0x208c19789bb0aa1 0xf3c2a849bb8c2a 0x287e2638426943b)) (q (w 0x18a2510c2670835 0x20f427a4a238b76 0x154433b84f2944b 0x23560ae88d48cef) (w 0x1de01280770151 0x14ba513c51f0f85 0xdac2974a298b0a 0xe42d485ae9457)))) (q (q (q (w 0xe606180c701c2 0x10aa070c0eb0135 0x1f2c3d6828b086e 0x1f0c237876d08c2) (w 0x16da2d4c63d0a3e 0xa2c1994a2d93ee 0x16a430487ad145f 0x11bc3e5876d06a6)) (q (w 0x16a628f87c308c2 0xa42518c019012d 0x160c295846508e2 0x68409881768523) (w 0x954003865e9467 0x156a003c07d10de 0x17ec2f4465f834a 0x93a51bc4fb146b))) (q (q (w 0x87405e4a3981ea 0x245251dc20103f2 0xac14f4a3d8686 0x29061ab8914947f) (w 0x59a488c91104a9 0x287c2ac4a438b2a 0x7c40dd8992943f 0x291e2d6862a948b)) (q (w 0x13ea524c5630a5d 0x29a525c3f3134a 0x115401581691206 0xebc2bc8546949b) (w 0x29462b1855a949f 0x1512529c6090c79 0x267433f4a558956 0xcc44d380a294af)))))))) (q (q (q (q (q (q (q (w 0x94c2a783f094b3 0x17ec2f3862909f2 0x116c05485bd0b76 0x4140dd802b05ee) (w 0xd3407f8a4a8a9f 0x153a525c39505ee 0xd84297454f83e2 0x297607283e094b7)) (q (w 0xcba52fc5cd1325 0x109c530c63d0c12 0x18642d8842a94c7 0x18de31b842694cb) (w 0x246240dc1051035 0xe9c2a34a6786ca 0x29ae24784f494d3 0x29b617b845b09f1))) (q (q (w 0x1562537c36f11f5 0x18dc27c4a718792 0x299621e8a6494e7 0x170253ac01b050d) (w 0x67c2764a7780f2 0x106c168850f0a0a 0x20c0ef419f88d6 0x13b611e81de85a3)) (q (w 0x169e02585a7006d 0x268c53aca750835 0x95442083f094f3 0x2a40e8816894f7) (w 0x9540e8c5cb0b76 0x29f631886290bda 0x96253fc2f707e1 0x782540c10b0386)))) (q (q (q (w 0x11ac20f4a838116 0xf3c1e88248950b 0x2a260a681e0950f 0xcba1aac43906a9) (w 0xa2c14e459f8b3e 0x20642164a8b8886 0x206626682431336 0xbec545899909f1)) (q (w 0x3e43fb49998052 0xbdc22188b6951b 0x2a464118554951f 0x132e26884cb1099) (w 0x13e2268c3650a61 0x2132549c445099e 0x58254ac243048a 0x14b254bc44f0282))) (q (q (w 0x13fc2ad4a9988d6 0x2a6e1b288aa89ff 0x213250fc3c9143d 0xfa254ec3d10796) (w 0x15bc2974a9f8b3e 0x2a8e2b787ee9543 0x2112552c26b1289 0x41c12a4aa78b06)) (q (w 0x11842984aa98372 0x2ab62b5852c9557 0x1fe2557c0850659 0x217c1f64ab18472) (w 0x168c3414ab38aaa 0xdec2864683814e 0x18c0328a19081a 0xa9415580130062))))) (q (q (q (q (w 0xaae1b585830612 0x4141a8839307d9 0x14362f6861c881b 0xcd250cc6150669) (w 0x134c4264ab58516 0x26164c28a8a956f 0xfc255cc10504a9 0x252202ec05f00ba)) (q (w 0x38c462405f88be 0x1624a4c25b04b2 0x152a55dc11b0216 0x106a55ec3bf0962) (w 0x15944464abf88be 0x2b0e17b83e89583 0xf361c683cd07d9 0x22d2562c14903b9))) (q (q (w 0xd6405448b58972 0x1e244644ac78056 0x1ffe3c487fe9193 0xa2c1a083cf14c5) (w 0x6ec0f2824c94c7 0x6c0024ac98412 0x11f44d1841b1597 0x1184274843502b6)) (q (w 0x1b2636482c4959b 0x2b3e10a82070e95 0x2b460f281eb0d41 0x2b4437081e70d35) (w 0x2141b3832c95a3 0x2b56073809a95a7 0x2b5e08281f1158d 0x1aa435683390d55)))) (q (q (q (w 0xd4419f87a295b3 0x1e541a2879295b7 0x10a256ccad915b6 0x182419844298872) (w 0xf3c26684290c7a 0x10a63f6842895b7 0x2b7617782ed0ab1 0x2b7e3a085850f69)) (q (w 0xd52490c9210e69 0x137c2ad4ae18fda 0x2b962b1852c95c7 0x1892573c1e70e79) (w 0x25fc3dc4ae99022 0x1cf42bd879e92ff 0x2bb628c872a95d7 0x16143d44aef8a3a))) (q (q (w 0x161c3a34af18e7e 0x15dc3a54af38b06 0x15ec3e84af58e8e 0x1c2257acaf50b0a) (w 0x1c6257bc73d036e 0x1e6a57cc7170ac6 0xfb257dc79f0aee 0x158c3e94afd95d2)) (q (w 0x15dc3da4aff8fa2 0x8940fd4b018f72 0x2c1611181de9607 0x154a583c2c30785) (w 0x20a2584c24309aa 0x10a432448298872 0x1334246843909ea 0x1cb40f387448853)))))) (q (q (q (q (q (w 0x2b9e57387248873 0x2c2e2158a530665 0x1c4586c13303c1 0x2c4656a8200961f) (w 0x2c4e1f9866d0a75 0x2c4a58ac0f90736 0x13ca589c39b01fe 0xbdc58a4b178c6e)) (q (w 0x16a43cf4b1586b2 0x29c62638a709633 0xfaa583c2bd160d 0x8ec2a243eb8c52) (w 0x2c764c586d09637 0x1adc34f82090d41 0xa2c21e8b0a963f 0x2c861e7832e9617))) (q (q (w 0xfc221ec43d1251 0x41c1f9492985f2 0x13345314b2385f2 0x7ac38f4b258886) (w 0x146c3754b278dca 0xd94595c6f91653 0x1bc423785311226 0x7ac04e8ad10a42)) (q (w 0x14c4237888a965b 0x2192597cb27062a 0x1344297846f15da 0x7c42928b2f0e4a) (w 0x2cbe5938b2d0dbe 0x11bc5038adb0e55 0x1c9c28d88650a5a 0x2cbc19b83650e4a)))) (q (q (q (w 0x2c9c59686df03e2 0x2c943934b278a4a 0x2cbe56a81fa965b 0x2cce04e8b31843e) (w 0x7ac0f8871b0e66 0x1184596872c966b 0x2cd457781eb164e 0x2cde4dc8676966b)) (q (w 0xa3c59283cf0e5a 0xa54395848d0e4e 0x1ccc593845b05ee 0x7ac0f8871b1226) (w 0x26e43964b39966a 0x1cb24dccb25143a 0xa3c59289b914ae 0xbdc1ac82950e4e))) (q (q (w 0x7ac59a8b2708b6 0x288414f4a579672 0x1a0427485fd094e 0x2c94147872d1372) (w 0xbdc14a84ef0a9a 0x295c0d986fd0e4e 0x7ac22d8b351672 0x26e659383590056)) (q (w 0xc6c20d4a218dbe 0xaf423e8a7894af 0x154253cc43509d2 0x132e1cb838b0996) (w 0x40c2658b310df1 0x1bb41e783f101e6 0x1b8c34386e7013a 0x3ce17b83590cfa))))) (q (q (q (q (w 0x2004265ca0d0dd9 0x274568835901e6 0x189430a84ca81e7 0xf3c37644cb86b2) (w 0xd6426580f307d2 0x12942a240f385ee 0x154610f825a8997 0x2c9c4dc80f31441)) (q (w 0x1bdc0f786de81e7 0x7dc0f5873083df 0x288604780049373 0x3cc0f7c9b903dd) (w 0x26e614589f681e7 0x28ea593c3410f55 0x2f2073c20101ce 0x7ec03782df0192))) (q (q (w 0x440c381810312 0x213a064c03b0036 0x2cb438f418783e2 0x213e3c882c485bf) (w 0xa2c1a48a2d0145 0x2cb611285469477 0xa6259ac1910145 0x151259cc2f70886)) (q (w 0x263c2a34b3b8952 0x2cfe23587d2967b 0x2d0631f85d102c1 0x5825a1c57710ed) (w 0x29525a2c4450376 0x4c40af4b478462 0x25ce4b980da9693 0xb125a5c7890589)))) (q (q (q (w 0x27844334b4d8e0e 0x278625289ec90cf 0x28524f6c4a913dd 0x12ac55f49ef93f6) (w 0x28565798ade93f7 0x9d255fc33d0661 0x15cc5714275895a 0x278e0f889e295bf)) (q (w 0xaaa4fec1f113f9 0x6b454942ab88e2 0x1b0e36386c2835b 0x2c4a549c22712e1) (w 0xb944ca4af3841e 0xf5617283d4932b 0x2a72003c1e7000d 0x8cc5404a9d85ca))) (q (q (w 0x2a1e1728a869503 0x2c2a4cfc2e5133d 0x140c27f4b138692 0x140e22d899889ff) (w 0x26c20e8c1eb03a1 0x277417a49998676 0x153e1ac854e85eb 0x140a0cfc4ad033d)) (q (w 0xce456d41bd837a 0x26c61d385428a07 0x36256dc47f0401 0x128c4fa4b4f8176) (w 0x52c00244a3896a 0x2d460968004896b 0x2d4e256849f13e9 0x4de09f81370b25))))))) (q (q (q (q (q (q (w 0x134209fc58714b5 0x20c582459388e2 0x2d560ad8004960b 0xd045594b57810e) (w 0x2ace1cd80ff079e 0x29a475c1f311d5 0xe5c29d4b598056 0x27cc54885e296b7)) (q (w 0x2d76250854493e7 0x7ea5afc47f03f1 0x127c20e4b618176 0x40c01380a696c7) (w 0x239c44489928207 0xaf4425488988b2 0x255615e89549097 0x35c06c80610085))) (q (q (w 0x1bd459286fa8087 0x35e014892e80c3 0x1f5c3db85710f9d 0x1d342b6874081b3) (w 0x151416d85468ae3 0xa3a5b2c563125f 0x3dc4374b6786de 0x11543b4486f80f2)) (q (w 0x116c3b24b698f7e 0x1bca5b4cb69089e 0x1bbc37286ed00c2 0x2ac60a28ab080c3) (w 0x2dae25e84a90589 0x1cdc3a68b250e89 0x1bc25b6c7410e8e 0x2dbe2778b69089a)))) (q (q (q (w 0x2dc637781bb0f69 0x23c60a384bb11e1 0x1b7a5b9c22712dd 0xa4a5bac72f0376) (w 0x2dde15682a708d2 0x2de637885190df1 0x2dee0f981ed0e35 0x1bac3cb84530f39)) (q (w 0x2dfe28a873c96fb 0x2e061b584690559 0xd4c0b389030149 0x50439649038056) (w 0x64404f4b838f7a 0x2e1e28c8796970b 0x114c3984b898a36 0xa3a5c5c72b0dbe))) (q (q (w 0x13441474b8d86d6 0x2e461b0852a971f 0x2e4e17782eb0869 0x78c5cac0930009) (w 0x2e6628c877e972f 0x2e6e3c2878d095e 0x2e760d7813902f9 0x2e6e1608b9b1465)) (q (w 0xb045cd89ed1465 0x159456e4b9b857e 0x144c463878c973f 0x2e8615f82c10a22) (w 0x1e425d1cadd0f21 0x14642514ba58ac2 0x128e3c282bf13da 0x2f25d3c5770a59))))) (q (q (q (q (w 0x1540fc82010456 0x104425184c5057e 0x128e5cd82c10572 0xcba262c51d0e45) (w 0xf3c55c850d8a1a 0x1ddc353875d0516 0x146c3b9883109a2 0x20c428d87729737)) (q (w 0xcdc5cd81f10d4e 0x15ac3bd87910a62 0x6bc10689570b06 0x144322873b0396) (w 0x2e4c3c0870700ae 0x231c2578b5308d6 0xafc16084a30efe 0x17c2251c6e90f0a))) (q (q (w 0x10d43c04957824a 0x2ea62d180a69737 0x128e2518ba10f11 0x1f8a5d0c11704b5) (w 0x2eae25187850afe 0x28c60ee8a3103bd 0x1ba25d6c0911435 0xbbc2b04baf83e6)) (q (w 0x41c2cd4bb185da 0x16d604885b49767 0x78a5dac1af1571 0x4e40eb4bb79406) (w 0x2eee13e80049773 0x1c8c2888bab0f19 0x10825d5c7890a2e 0x1d725dec1e30656)))) (q (q (q (w 0x230c21b846d1482 0x1c1c0e581af0416 0x1b243748bbd029a 0x152c2be83bd0ef6) (w 0x14416082b90a8a 0x128c3c282bf00ae 0x14443c685150ee6 0x145c39185130efe)) (q (w 0x230e5d5873b0f12 0x14445dec2250f19 0x1e2446185170e46 0x1e245d5873b175e) (w 0x16143fa81ca9187 0x11ac28480570a0a 0x1e1417482ef1186 0x1e3426280510946))) (q (q (w 0x230c23585050aee 0x128c3c282e905de 0x14261108a048397 0x1dca5d5c1cb1731) (w 0x1dfc52d8baf8a3e 0xcba5dfc8c30396 0x1ddc1e7828b14ca 0x14bc19b8bbf0ef6)) (q (w 0x119423887810eba 0x15dc5cf85050f22 0xba41778bab0f1a 0x1dfc46184a30f0a) (w 0x4fc5d741cb8396 0xdb44ab44a38efe 0x230e2e581608f0b 0x2a5a4abc4611725)))))) (q (q (q (q (q (w 0x19525c9c5e70b96 0x12545ce4b9f935e 0x8142784bab840a 0x15404d4bbf83ca) (w 0x1e025e0c09d00ab 0x1dca5e1c77f0a06 0x1a9c3f78bc58a46 0x9f40184bc19782)) (q (w 0x23f243fc2a510fe 0x8f41684bc79406 0x13ec4d28a7e9793 0x1b240d9848f01f2) (w 0x1cec5e38bad0e0e 0xae4353837303e2 0xcdc1f182bf0582 0x2f2e0e582f7052a))) (q (q (w 0x1dfc5e587ef175d 0x14bc592878112ae 0x2f04391852d086e 0x1dca5d7c3cf0396) (w 0xd9423784691786 0x14b40e58baf0eba 0xbb41778ba50a5e 0x147c3bf4baf8eee)) (q (w 0x72c592878112ae 0x1dca5d1c7771746 0x1dea5d1cba30fde 0x1dea5e1cbaf1456) (w 0x2825e5cbaf11ea 0xae408f86c900f6 0x4fc3b982bf0582 0x8c411783c68143)))) (q (q (q (w 0xba4176840b04c2 0x47c07680a0823f 0x266432185a3039a 0x15c028878108e6) (w 0x1ddc1a481cb09de 0x4fc3b9852d0eba 0x2844ab84a28143 0x2f0c050c75d0056)) (q (w 0x2f2c35381f10e76 0x2f043918baf0ef6 0x14bc1b580a0823f 0x2d42050cbc10e46) (w 0x286c046c1dd011a 0x18c21e3c22f04c3 0x1c1c53f81b3135e 0xac3bb8bc7079e))) (q (q (w 0xcdc21b811f0eba 0x1e440e580a10ef6 0x1c8c296852f15ba 0x11bc3bf44a39782) (w 0x1ddc3b987810a06 0x2ebe0e5836508d2 0x1b245d780f90945 0xae4050877b078e)) (q (w 0x14bc29682bf0582 0x2b743c88bc10e46 0x1dec5d1875c8143 0x284353878506de) (w 0x146c3c640a18a5e 0xedc251c773078f 0xbb42f8840b06c2 0x1c4482440b85d2))))) (q (q (q (q (w 0x17c60ee81df0266 0x33c3c2cb0d1221 0x3b40dd85f10406 0x72c1a4802b08b6) (w 0x33c515875c819f 0x1ddc20581190d4e 0x1cec08f8bc10e46 0x80c3c240cf8142)) (q (w 0xdcc01585f10122 0x72c0dd811f0eba 0x1c8c2968437066e 0x1cec35381051782) (w 0x466067877b0142 0xbbc08c8baf1749 0x14b4067877b05da 0x77c11e83c6819f))) (q (q (w 0x33c3f780830ee6 0x33e2978bc10e46 0x80c10785490f19 0x121431885ed04aa) (w 0xe5417b8a4b07e6 0x1dcc1e1875d01fe 0x23d43f7836f0ef6 0xafc16086c90396)) (q (w 0xcdc29684370572 0x72c0dd80550a5e 0x28439d80cf023e 0x286096815480ab) (w 0x33e4ab8ac502bd 0x7740ef80190142 0x10dc407411980ae 0x2f1c10c8118823f)))) (q (q (q (w 0xf1e00c80a08233 0x28140ee840b83be 0x2e6202bc057019e 0x33e02b8bbd12ae) (w 0x13343bd856d0f21 0x17ec29d84f50736 0x72c2f285e90fe2 0x13d42668ba48be3)) (q (w 0xe7429d86710bf6 0x61c353882f0ee6 0x1b2438384930be2 0x14643bf82230442) (w 0xb0417682b905de 0x1cec0dd8055057e 0x111402b82030232 0x2ef40e580cf0f02))) (q (q (w 0x14743c6405780ae 0x1e04592875c819f 0x4660e5895708de 0x1c8a15cc0570989) (w 0x1dfc15fc0570a42 0x1542bc877b0232 0x2e9415c878d0a62 0x2e6a15cc2ed05de)) (q (w 0x72c17582ef164a 0xdb43ae877b174a 0xbbc15c852906de 0x2f1215cc05505da) (w 0x1e44592875d06ca 0x15c39181cb1762 0x15e41b084a28583 0xb0602a82c10ef6))))))))) (q (q (q (q (q (q (q (q (w 0x1d72067c579019d 0x1e041608b2510fe 0xafc3bf89570232 0x1441748bb10f22) (w 0x14615c81cb05d6 0x15402880cf0ef5 0x29fa028c0570e46 0x7ac22d802b14fa)) (q (w 0x1dda02ac1050376 0x145c391405180a2 0x15e0288789044a 0x1c8a067c0bf0179) (w 0x145428b8773123a 0x15c02887890d4e 0x72e04e8ad48233 0x46415cc09d165d))) (q (q (w 0x95a02bc78d00ae 0x4e40b04119822e 0x144402b42bf8366 0x14ea028c0510f12) (w 0x28202bc491073e 0x77400c8a031012 0xb0611c82d08143 0x1ba2174c49116b5)) (q (w 0xa2c59c405180a2 0xbb607f85e085d7 0x14ba177c2290a95 0x87c2a2439f8af2) (w 0x152a262c57b0947 0x1f5438a87cf0966 0xe9c1dc86c88be3 0xea44fa46a7877a)))) (q (q (q (w 0x1b263cf86d90776 0xb261f682c907e1 0x1e7436b83bd0fa9 0x1c244e887968dd3) (w 0x1c8e13c832c8e0f 0x274438a473b86ca 0xc23aec203040a 0x1440e1406380c6)) (q (w 0x1dce2d081648387 0x2d2a3bbc4690dc9 0x210a3bdc3a70772 0x8a438a477f8456) (w 0x1444af82c48f03 0x1e2649d87d88f0b 0x2b3c36c82090d81 0x53c14184228f1b))) (q (q (w 0xa06140832c8f23 0x12ec3c8480f811e 0x1f2c10487448f23 0x24ee188884e90ff) (w 0x162086c0510219 0x14445f405980a2 0x4460288110917f 0x188a465c0511195)) (q (w 0x144162462380a2 0x235602888d4858b 0x2a024abc0511575 0x1444b64a0580a2) (w 0x1460288b6a92db 0xfba515c31f0841 0x258436e4a4b870e 0x8fc4214a7d92b2))))) (q (q (q (q (w 0x2aee18889cc9503 0x13e2567c3250835 0xe1c1964add9382 0x17e407c83ea961b) (w 0xfae17b83590c42 0x2ae25adc3b9137d 0x158c3cf4b6b836e 0x80c5974b998f42)) (q (w 0x158c2b687b89737 0x2e8c48587d89747 0x161c2b787ba9217 0x2c361338b0c9747) (w 0x156a2b8cba30ae1 0xeac4f84ba38862 0x25264a4855a974b 0x1e825cdc09d1735))) (q (q (w 0x2ec63e28baf8a3e 0x57a502ca0504b5 0x147c3cf4bbd8cbe 0xc443ff4bc18f86) (w 0x2f1623188b91787 0x221a5e3c3111695 0x1ba43ae4bcb88b2 0x236a5e6c537040e)) (q (w 0x11643b44bcf8aca 0x4cc2104bd188ba 0x9ee13d832c97a7 0x23225e5c1bb1795) (w 0x80c2a34bd58622 0x176c2df80a497af 0x176e22a81648b7f 0x2f663b583490f55)))) (q (q (q (w 0x2d2a5edc4b10589 0x2f762a3892f074e 0x21421ddc3bb101d 0x12dc2a1480f8ad2) (w 0xb125f0c3b917bf 0x9ec0024be384fe 0x1174229876497cb 0x12944bb82c497cf)) (q (w 0x2f7e1d98bde97d3 0x2fae1dc83a7109d 0xb125f6c22b03f5 0x2fbe18884a5096e) (w 0x151a5f8c3b90589 0x12942104bf38aca 0xeac1df8b4a97eb 0x25262b4894897ef))) (q (q (w 0x152a2d5c5ab04d9 0xb145fcc4bd077e 0x2fee5f689650176 0xef45fec657117d) (w 0x814366870b010a 0x2ffe101873f040e 0x193a600c4a90589 0x2040ab464f8b06)) (q (w 0x5c45fb875d0cae 0x71c01e8193031e 0x1c545b984b3117e 0x80c10382050dae) (w 0x21cc38a403d839e 0x29b20abc203040a 0x26402c418f8376 0x71e01680b48327)))))) (q (q (q (q (q (w 0xc4a32bc56b1531 0x158c5d1475d8176 0x210642082549747 0xe1c4564bf794fe) (w 0x63c53883e89807 0x3016040800494e3 0x10825fec22717f9 0x10bc2ad4c078972)) (q (w 0x1b60368506885f 0x1512283c3bd155d 0x15b43da4aaf8452 0x45402c4c098ad6) (w 0x12ec2538b4a822b 0x12b424f8b4a9817 0x4840878058981b 0x30460a78420981f))) (q (q (w 0x11744754c13850a 0x3056253842091d7 0x108a4e0c9c114d9 0x7c43764bbb9776) (w 0x11942c54c178e7e 0x1c6260cc5310a5e 0xa0c00e4c1b9406 0x26de0d789b68507)) (q (w 0x16345eacbd50a95 0x227460ec3bd1086 0x307e398851d0faa 0x6ec4b2877b0be1) (w 0x308638a87d504aa 0xfb453f83870be1 0x17c661085eb0c5a 0x29fc4dd845f0f9d)))) (q (q (q (w 0x178c2f587c10c5a 0x7940d782550a42 0x308e07f8207079e 0xd9c3b5851d0be2) (w 0x1b5c10380ff113a 0x1bdc0f28337183e 0x1eac1e787310e92 0x1f5260fc7b70fae)) (q (w 0x1cc41158c258a3a 0x1dac6118780984f 0x227428e83670faa 0x1eac60f8c270dae) (w 0x1edc3a487d70dee 0x2fb260fc3370e62 0x1d761b488a50eba 0x29e2613c51b0df1))) (q (q (w 0x148c39e4a7988c2 0x30ae53c888a9853 0x1c9428d87331306 0xda45b3836f0eba) (w 0x30b629187948ebb 0x147c3e24c2f86d2 0x30ce28e87d89863 0x1d0a61ac51b0fb1)) (q (w 0x148c3754c378a3e 0x3fc0dd8bf69873 0x2d9c1b78c2a97ef 0xda4452898306d2) (w 0x30ee28d87b89857 0x2bf261ec5230f41 0xf3c07f8c3f872a 0x1cd439387250d7e))))) (q (q (q (q (w 0x1d7461587290e36 0x1d7619b8c1f06d2 0x1eb260fc51b144d 0x209460f4c2b8a36) (w 0x2d9c1b48a79015a 0x280c4474c4186de 0x123c24687090f3e 0x29fc31585fb09f6)) (q (w 0x2da40dd82f701fe 0x1e6c3cb86cb079e 0xcdc62087930dd6 0xdbc5b3836914f2) (w 0x29e45d8836f1092 0x223e1b78b6706d2 0x2b40ef82251875 0xda4582888f0f2a))) (q (q (w 0x223c61b873c911f 0xda45b3836f14f2 0x13f440389a2911f 0x1194296815b086a) (w 0x310604380049763 0x307c621cb890f3d 0x2d9c4c183691762 0x311611081dc9763)) (q (w 0x223a623c0ad03bd 0xc541b8488f9762 0x2ec610181de86e3 0x1fda624cb050eb9) (w 0x8943ea8c4b95d2 0x22c0ef87ab079e 0x1f5c19b83710f3a 0x1d2462486d701fe)))) (q (q (q (w 0x31363ae888f0f6e 0x218443583cf187d 0x312436b80ff189a 0x223c3db87490fae) (w 0x24323aec75d066e 0x27ec25582870036 0x1ccc10686fc90c3 0x7cc36f488f9142)) (q (w 0x14941b841e983d2 0x12cc2c643718eba 0x145c3ae48a18a96 0x12c418889aa987f) (w 0x210c2a5858d0942 0x149461f8725077a 0x1cd21b8c3710eba 0x1fac2934c498a2e))) (q (q (w 0xdc611583708fd7 0x30fc626c5110e65 0x1eb21b8c3710eba 0x145c6264c4f941a) (w 0x22864508546989b 0x94a628c2d710c1 0xc6445042538356 0x314e29285150e4a)) (q (w 0x82c62ac1af1481 0x1afc22e8c530dfa 0x7a428b86df0e3e 0x1bf2629c3710eba) (w 0x29040d78c578452 0x1b7c38f86bf08ba 0x7a46298203187e 0x1d7462683710eba))))))) (q (q (q (q (q (q (w 0x994590874e86e3 0x91451c474f8c2a 0x196430a8abe9473 0x316628a872498a7) (w 0x1d741b88367187e 0x30fe11489d086e3 0x3be07780fb0b31 0x1ca207dc1b91369)) (q (w 0x1d741b88c5b8a2e 0x3176408865886e3 0xdc462fc5170e35 0x3f449443718eba) (w 0x24a61e787ac81fb 0x144c0f088090f85 0x31040ef4c618a22 0x14543cf4c63844a))) (q (q (w 0x952633c51118cb 0x31ae0f98c69835e 0x313a636c0ad1049 0x2b46304c4f8a22) (w 0xdc63ae837118da 0x144422e83670ed9 0xcdc0f9852718ce 0x31be28886f88ebb)) (q (w 0x1ee2638c5110fb1 0x31d64128c738a22 0x2b44164c77815a 0x31e610586be815b) (w 0x31ee255846d0839 0x149c28a84490f31 0x31fe28b872498fb 0xcd25cec2051739)))) (q (q (q (w 0x6bc48a4c818042 0x1c9a642c20b1907 0xa2c3624c878a2e 0x322e1df884e9913) (w 0xa2c39283670e3d 0x196430a8335157e 0x1c9c22483cf0a4e 0xdc419b85170e5a)) (q (w 0x145c36f4abf83d2 0x316c6248abf191b 0x151c255858c957f 0x4240694c8f8a96) (w 0x2afe55f8c5e9923 0x1d2a02ec05d02d1 0x5c42414c938a22 0x325e29087c0992b))) (q (q (w 0xf601e858d02ae 0x7e40abc1a11691 0xdc45a4c22b0343 0x1eac1b487929933) (w 0x327611481a09937 0x327e36b83690d95 0x14dc38a82290be1 0x6bc28682548be3)) (q (w 0x14361e7820701fe 0x1eac1e7828b0be2 0xcdc3e4879d0ed6 0x328610380ff10d6) (w 0x1c24651c4b3155d 0xa2c3cd8afb0a1a 0x326c3cc875f164a 0x21ac64f8ca106d2))))) (q (q (q (q (w 0xdc419b8c990a46 0x30e2286c537157e 0x143464cc6f706d2 0xda461e450d957e) (w 0x143655f850d0fae 0x2afc28681e51931 0x220644081608a1b 0x30f661283691149)) (q (w 0x6bc09c88810665 0x143461e488183ca 0x2994395450d957e 0x326628d8732987b) (w 0xcbc61e8a990aee 0x1c941e7828b0e5e 0xda4393871f05be 0x1cc439a872d06de))) (q (q (w 0x2afc1b883370a1a 0x220464e870c8a1b 0x2a643da48818dde 0x1ca461787b6987b) (w 0x30a2286cabf0a1a 0x143438d874906d2 0x19bc385450d957e 0x2afe36680050416)) (q (w 0x1432617c51f0f81 0x14443d64c9d98da 0x329664e87ab1943 0x314e1e78c530eb9) (w 0x314c653c51b0fa9 0x1c22629cc9d194a 0x14365866f0416 0x80c0ef80870116)))) (q (q (q (w 0x1c242248c829953 0x1b2a655c1f30f32 0x32aa656cbc9104e 0x21c04580050cde) (w 0x83c16886ca9957 0x80c48e82030f3e 0x32c6288879e995f 0x1c5a659c5110db1)) (q (w 0x31ac3fb8cb58442 0x77c1118cb301fe 0x18b46578cb10116 0x1d7433286630bda) (w 0x1fda3aec3cf066e 0x327c657c0ff0b3e 0x22c14581df0446 0x1f54435879d0ed6))) (q (q (w 0x32941e7875d0f92 0xdc419b8c5318da 0x31b4615475d8a1a 0xe5430b8b209857) (w 0x1db436c828b01fe 0xf3c582851b0f96 0xdbc19b8c6d1856 0x2c1465786ca9857)) (q (w 0xf3c14582250f3e 0x326c623875f0f32 0x14941b783691856 0x14341b883370eba) (w 0x30ae1128c6e8ebb 0x1bac0458c4783be 0x314e3ae850d0a2a 0x1bdc1b48c6d1655)))))) (q (q (q (q (q (w 0x1d76286875d18a6 0x1d742868c770f6d 0xda428d87949657 0x1d7464e87b91656) (w 0x77c1128c928ebb 0x145439e808b1657 0x31de3ae850d18a7 0x2a6464ec51b15e9)) (q (w 0x2c941978a650e86 0x1cf41e78b6d0516 0xdbc1b4873f0e6e 0x1d043a28c770e92) (w 0x1d761b883370eba 0x1f5a63bc2230341 0x32be3ae8ca58a2a 0x8ec36d8c550e31))) (q (q (w 0x315610181f31792 0x1fdc12781ab150d 0x2c1436d80ff1482 0xa2c06b8c550fb2) (w 0x77c3d7876f0406 0x32bc3d083670116 0x198c2f685fd0c5a 0x7cc22485270cca)) (q (w 0x1a5c28683370fae 0x1f3437d874d0f76 0x30d20d5c3710eba 0x6ac1b487a118da) (w 0x22720d5c50d0eba 0x4521b8c3150a2a 0xa2c1c841098212 0x21342698a1c822b)))) (q (q (q (w 0xf3407e82c90486 0x17b4312824f1472 0x3fc1e7861d0c2a 0xe441e7828b066a) (w 0x78207ec3cf0516 0x144c3e14335810e 0x2f2465343918a22 0x1d7611287d48a1b)) (q (w 0x198a61acc4103c1 0x81c3664c558c5a 0xb7c3974c6d8e4e 0x31a61028c68995f) (w 0x21ea65bc2f107e5 0x28346434cb988da 0x32f61058c6a9977 0x308260ec22b1839))) (q (q (w 0x308629b8c690f02 0x3f265fc46d1171 0x8a44b740fd8682 0x1c44db87151983) (w 0x32fc2c64cc38e62 0x73c1b84cc590e6 0x331c63f879c998f 0xf3c62e4cc7839e)) (q (w 0x1cc44128c589993 0x1e7262cccc7104a 0x18546274ca7994e 0x10940f98c7d0cb2) (w 0x329c3ed8cb1184e 0x8145dc4c4f98b2 0x31f6506872698b3 0x3fc3378c6b0e15))))) (q (q (q (q (w 0x28343668abf000a 0x32b46548caa941b 0x1bac28b87251792 0x109462787db0a2a) (w 0x8945628c2e957f 0x2afc3ce889d1882 0x329c6338abf989e 0x185465d4abf957e)) (q (w 0x20940f485270cb2 0xd0c6434c4f8892 0x32344128c4f1957 0x31ac38b4c4f904a) (w 0xf3c65980ff0fee 0x198c2f6862d1942 0x7cc22485270cca 0x32b41a18ca0995b))) (q (q (w 0x77c58282030442 0x313e6278c6f189a 0x254613c84ab12a1 0x14844e387c10f9e) (w 0x30843b585e31046 0x79401e80ff01fa 0x209460e87310dae 0x1a4c3aa8787157e)) (q (w 0x313c3d583cf0dee 0x31be28e8730807b 0x1f3c2428cbf0ed5 0x1f044e3853b0516) (w 0x185441187f1065e 0x1fdc31286270a32 0xa92650c39b079e 0x1f02656c27908da)))) (q (q (q (w 0xbc46568cbb8a32 0x18b44e383ef0f9e 0xfbe33586731046 0x12142498cbf0f9d) (w 0xfbc28c853b0f82 0xe6c6508b270ed6 0x88436b871501fe 0x31bc0ef8b050406)) (q (w 0x1eac1e7803d0faa 0x10940d58293189e 0x3304385403d957e 0x31b400280ff136e) (w 0x7a437687270d9a 0x112462e852687df 0xfbc1a183cf03d2 0x2afc04580850112))) (q (q (w 0x22c646803d00e2 0x22c6268abf007a 0x30921f7cabf007a 0x79407f82071986) (w 0x1bdc39886d7000a 0x22c042808907de 0x68201ecabf007a 0x317c3a443ef8406)) (q (w 0x1d24595803d157f 0x6c402e4b27807a 0x317c0458b7e80bb 0xf601e8749164e) (w 0x3bc12780fb04a9 0x8840ef40ef93fe 0x145c63a872881f7 0x2c9e28987b08363)))))))) (q (q (q (q (q (q (q (w 0x22c595c5150f29 0x1edc0d885170e52 0x2e4648403d807a 0x321c1a18cc88363) (w 0x1c9445c871e989f 0x11745c5845913d2 0x145428b8c4d086e 0x321c1a185270a26)) (q (w 0x31825c5c1f3189e 0x32345c5cb8b104a 0x317611186ba989f 0x2e2e5c58c47189d) (w 0x1cb2623c51518fd 0x2245aa4c4f8a2e 0xf46238c4f18c3 0x1f6c5064c6d9716))) (q (q (w 0x196433286150bda 0x2df43ed8c82941b 0x32a43378ac50e12 0x283428a88cf000a) (w 0x22c63381f3044a 0x2e2c6368083010e 0x145463086ea8fb7 0x1f6c01e86f31716)) (q (w 0x22c28a86ea8fb7 0x28363ed889c919f 0x2e2e3988c1d1849 0x1dac1a08c230be1) (w 0xf3c29087c1178a 0x1cc410380ff03ca 0x1b5c28e87d50f56 0x1bdc3988a0d1716)))) (q (q (q (w 0x17c601e87db0f92 0x7fc1c2c3850625 0x318c11281dd025e 0xe5419c8afc83ff) (w 0x1e7428686d701fe 0x238a286c7ab079e 0x6c196884b02ee 0x8840ae815b000a)) (q (w 0x77c11281e1160a 0x1f242f8850d0116 0xf601e81ab0fb6 0xe9c5ad450d957e) (w 0x1d24629850c8be3 0xc44162403d807a 0x22e413a849f0a1b 0xf462d87b68fb7))) (q (q (w 0x28360ff8c729097 0x212c506882718e5 0x1c4a01ec03d0f6e 0x212e3858703164a) (w 0x1cb4506c5230f31 0x2bec5928792957f 0x11bc0e98caf0a46 0x15dc29885371116)) (q (w 0x222a57ecabf0a5e 0xf40d58afd1556 0x2d6e235888a95fb 0x2d6c5c5c58b0a5d) (w 0x2bf60d5803d15fa 0x14c25adc1bb0851 0x2bf60d5803d15fa 0x3fc0d0822b0d99))))) (q (q (q (q (w 0x63c32a85ed04aa 0x2ffc3b081bb099a 0x1fbc2bb87a70f52 0x105c2a54bc583ca) (w 0x1b1220bc3bd0a0e 0x2ffe36986d5164a 0x30761018207082e 0x1b5220bc22b082d)) (q (w 0x1a443a9878301fa 0x3fc53d40fd964a 0x2fdc369475385ee 0x74c1a080fd0f8e) (w 0xf3c0f28c1d082e 0x15dc4188473178a 0x14843d240fd8fde 0x3fc0ea8254882f))) (q (q (w 0x1efc36881bb138e 0x2d241f785210f7a 0x1fbc2bb8417079e 0x20c407e846f03ca) (w 0x123c62b81a081fb 0x10dc570864909ea 0x1cac39784cd16ea 0x15dc3968caf08de)) (q (w 0x3f607e88310fde 0xb640eacb5f0589 0xef4283854b0622 0x26418880bc87df) (w 0x80c1f780bd83f6 0xfbe11583ee94f7 0x1d9436883410ea5 0x2a5c40885c68ea7)))) (q (q (q (w 0xf3c0f286c50682 0x2e4c12a48118376 0x29ec3a9881101fe 0x105c1e781e50376) (w 0xfbc555883108d2 0x2f220bc1ab007a 0x14843df40bd8452 0x1fbc2bb84170ea7)) (q (w 0x2bf40d580fd1556 0x32544d54417807a 0x8a42a583a70772 0x131c242848f0dfa) (w 0x18ac2fd818f09f6 0xfbc35f80ff14fe 0xd04555872b086e 0x20c450382f70e4e))) (q (q (w 0x1fbc2bb872f084a 0x105c3938b75079e 0x2bf43f7857701fa 0x1bc207ec1ab007a) (w 0x18423784178a42 0xf441887ef0aee 0x204657e80fd0dbe 0x1aec07f8ae914fd)) (q (w 0x1bd43bb834107de 0xf3c41887ef0aee 0x20440d5803d0dda 0x1e9207ecafd01fa) (w 0x1f0a3bbc7ad0a32 0xd0408a48118a3a 0xd041458a60822b 0x14844084a7b887a)))))) (q (q (q (q (q (w 0x2b8657787329023 0x3f42c5846b1022 0xf457e87ef1062 0x2ba65b6873e81fb) (w 0x11bc5a4c5210e85 0x14bc2bb871b15d2 0x3f40d5803d0a62 0xee44b289be95d3)) (q (w 0x152c37f8b6d874e 0x2e4e36082030422 0x5fc56180c114fd 0x195432985d50c5a) (w 0x1bfc4f2848f09f6 0x2db42a540c185ee 0x5045c980c10452 0xc444df4b6d8d82))) (q (q (w 0x2f1625e84a91727 0x2f1437f82110181 0x2bd41f786c116da 0xf3c21b85370a5e) (w 0xd0455587430282 0x1cfc29884690e6e 0xf40d58afd15d2 0x30607e871b0dc2)) (q (w 0x1d2a574c51b0e79 0x147438d4b6d8a32 0x11ac5b68742978b 0x2bf43f788310b16) (w 0x30601e80fd0182 0x7fa07ec3391065 0x20ce06081ff904e 0x2bd257ec51b0f25)))) (q (q (q (w 0xd041974ae995d2 0x1ef43b28bf78516 0x1f0c53d876c983b 0x1fda611c3cf0f96) (w 0xd0407f86150c4a 0x14643b286d1183a 0x1ddc1e78b051846 0x307628c87428eef)) (q (w 0x11ac238877715ea 0x20cc60c858b09de 0x6ac06085310a5e 0xcec44040c1807a) (w 0xb123bbc7b30516 0xe9c1dc84eb192a 0x8a425c89d11176 0x2d1449e842c9067))) (q (q (w 0x1e54419870d0272 0x11cc266828b0eee 0x14c421b85770f66 0x79429b852f1602) (w 0x1ca23bbc7630dde 0x174c5ce4833985a 0x2a5c47185c902d6 0x22060f281bb091e)) (q (w 0xfbc44080bd0e19 0x1ddc55587b11066 0x14dc2978b010f46 0x1d04394803d0356) (w 0x1ec205ec0c10dde 0x2f423783ef8a42 0xf40d585310e52 0x3ea05ec1ff0182))))) (q (q (q (q (w 0x14643d847778116 0x1ee42988b8b08d6 0x6ac01e80c1017a 0x2f6657872c807b) (w 0x30655784a917b9 0x20ce1a183390f39 0x1454440c5130f2d 0x2c062d68660952f)) (q (w 0x14c2611c03d1949 0x18943e28907167e 0xa2c199861514ca 0x30962378c30967f) (w 0x1e84629c5230e69 0x3186582803d18b7 0x1ebc59f8c250edd 0x308c0d585310f9a))) (q (q (w 0x1b6c1ca874d01fe 0x1e84630803d0f76 0x1e843d78339007a 0x30c259fc03d0f76) (w 0x1e846118b3f1556 0x1f1259fc1ab007a 0x31862378c238a42 0xf4631c5170fad)) (q (w 0xccc4a08b3898db 0x15dc13387d31283 0x30cc14583410a0e 0xf439a87ef0f76) (w 0x1dba639cb3f0356 0x20c439a8c7318c2 0x1f343d78b3f007a 0x31ce01e873518da)))) (q (q (q (w 0x29fc3f0847b1539 0x35c53684fb035a 0x17ac2fc85fb0c5a 0xbdc12a85e70bd2) (w 0xa2c1a080ff0376 0x65e0cb8a9c98eb 0x1f1463fc5190fb1 0x1f4c23585771907)) (q (w 0x1a5c3b787af18ea 0x10dc3f781e50eb2 0x1eec3e68b3f1062 0xf43a686db040e) (w 0x20c437d8c7318c2 0xf439a8c6d167e 0x31845558c2298c3 0xf40d5873518da))) (q (q (w 0x20bc4138c828357 0xf659f803d0356 0x2aba0d5cc2f0f39 0x12844e64b3f8972) (w 0x318620c8544985f 0x1fa43e4844b0ed5 0x3d607a8bb298db 0x2fc244ac4631129)) (q (w 0xadc24d4bb3874e 0x126e1e780fc856f 0xb125f8c57714a9 0xefc01f814f0246) (w 0x31ce11589d10756 0x1263ac4691201 0x1c3a639cb7318e6 0x27c2641c7bf1686))))))) (q (q (q (q (q (q (w 0x24bc2a283ab0942 0x21c5004c878a8e 0x2112648c1df03ba 0xd344834ca18aee) (w 0x330626686789953 0x1474661cc4d0fa9 0xb2c15b4cc9839e 0x332e1d38be2856f)) (q (w 0xb12666c46f1171 0x140fc83bb02e2 0xeee5b982270622 0x2b0e1e783411585) (w 0xb1225ac4b503c5 0x226425a4ccf8942 0xbdc3fd44b58476 0x1b323fdc44d091e))) (q (q (w 0x12c4667489997fe 0x266e411899a97ff 0x76a668c80911bd 0x140438cd382a2) (w 0x4cc20a4cd5958a 0x3366237841c99af 0xd3e1ad834f0d51 0x152a44ecc471139)) (q (w 0x31444fd4cdb897a 0x22bc3c94c5191b6 0x2dac2f188230f2a 0x2b9c38482050f2a) (w 0xf429186a9039e 0x21a40b989f099bb 0x169c2a5805b077e 0x2eac0bd807d090a)))) (q (q (q (w 0x1a3409c89b7173a 0x174c05f81050ee2 0x8143ca8b6b0bca 0x1bac0b581cf15ce) (w 0x22f40fd81f90176 0x2bdc66e82450486 0x148c01e86a90e12 0x26dc375405b97f6)) (q (w 0x73c573807d8e12 0x5ce1038079020a 0x50406183870e0d 0x6ec2f2886f0b86) (w 0x1bac1038079030e 0x7ec05b817302f2 0x1aa408281cf15ce 0xf402d86cb0f2a))) (q (q (w 0x4e4375405b8a46 0x1c2457b86cb10de 0x73c57382290456 0xf4354805b0406) (w 0x8ac643405b8a46 0x4145a1807c82e7 0x5cc365820700f2 0x5ec114807c82f7)) (q (w 0x5cc3658079040e 0x2bec3cd8795020a 0x148c3548ae700b6 0x331c0e7803d0a6e) (w 0x1f65b082c480b7 0x16e614805b1149 0x26fa0bdc4b70a95 0xdfc0ea45a7897a))))) (q (q (q (q (w 0x2c0c2a28547125e 0x28441241d5844a 0x16c34f80a1844a 0x4b40ee468d807a) (w 0x21a60f9869a8e0f 0x7e2573c3cf0e4d 0xf45974afb9466 0xb340d78038973b)) (q (w 0x93c4ff89fd0016 0x179c063831704aa 0x16e42dd85c30c26 0x9ba005c07b03e2) (w 0x31c18b85f3059a 0x17b42e2861301de 0x126c31886270a3e 0x2c47c80770e4e))) (q (q (w 0x8ac35f807b072a 0x4141a887210d16 0x1ca45ce820303e2 0x16c36f868d00b6) (w 0x31e0f886f68073 0x28a077c1bb0ded 0x2fc04b426f80f6 0x126e5b9898a862f)) (q (w 0x20922e2c8570071 0x8942e2461390a6 0x269c05240398072 0xefc0bd45c58666) (w 0x189e1128a3082f7 0x5a2285ccb70a15 0x1032346c02b08ba 0x31f2206c73315ce)))) (q (q (q (w 0xd4420686250c2a 0x1a72206c03d0d3e 0x8345d889fd8936 0x77a4ffc20f0d32) (w 0x1ada518c223011a 0x8842d24ae78a36 0x2e76562898a8b4b 0x2eae35b81f10df1)) (q (w 0xd44082892907d9 0x1ec1ca88ff1446 0x1c5a1a8ca310db2 0x23fe0ee81df1412) (w 0xf435b8bab06a1 0x16c01c840d0a36 0xd462a6824b062a 0x103638a849b0dad))) (q (q (w 0x126e0f881f30d69 0x30ea494c62d13b5 0x92c18a83510072 0x52420e40398a9a) (w 0x2eae05086b69413 0x215c5fdc2251969 0x28c404b4c298a36 0x11cc00d8b769877)) (q (w 0x20e435b4c7d82aa 0xccc529842c990f 0x289a529c33b0516 0x1334529876d142e) (w 0x143e8815b0f96 0x21c2c184370f5a 0x78411288f50a62 0x1be2513c36d03ba)))))) (q (q (q (q (q (w 0x1d740f98cb5844a 0x321c51381dd0ebb 0x1ada643c51b0072 0x57463e46138c26) (w 0x4405a84030222 0x160c002808702a2 0xdb447a8531025a 0x310409781f88807)) (q (w 0x100c3ae81df18fb 0x5e401c8c870c26 0x1a7a309c51b1852 0x6823aec24b15a2) (w 0x1cc2614c00502b6 0x1bda643c1e503e6 0x1be2643cc8703d2 0xe7c65bc73303ca))) (q (q (w 0x294a663c03906da 0x109a66ec4cd0886 0xa2c66fc4cd0886 0x1d746638c8699c3) (w 0x1aba309c51b0c26 0x1a8c35583371616 0x160c495852f1532 0x331e2c188e88ebb)) (q (w 0x14b421b84cd14a5 0x1aac1cf836b0d46 0x1aca529c0390af2 0x1d7601c8a530eba) (w 0x56c41c88171049 0x1d7435886b7102f 0x294e19d8ab48ebb 0x1512132c265084d)))) (q (q (q (w 0x2d5c0f04ce3844a 0x339655587ca96af 0x23d2673c36d073e 0x285c3b34ce98af2) (w 0xdb45554ceb8f92 0x14bc2c1847299db 0x7943794cef8a62 0x6dc5354cf18e5a)) (q (w 0x55400880b499e7 0x4460ae815b0222 0x309a67ac3b30a85 0x33e63098cf783e2) (w 0x205c3728cdd0de5 0x33e41cf836b182e 0x184c0f880390496 0x1bcc58986f099f7))) (q (q (w 0x1bd2589c9831532 0x305c3728b1319f6 0x33e41cf836b0af2 0xe4125861303e2) (w 0x184c0f881e70dbe 0x184c0f881f50dee 0x1ac45ad86ae8c27 0x1a6c589c6b70d66)) (q (w 0x289a5adccef06da 0xe457381d90a36 0x289c5628004944f 0xa545ad8ae7010e) (w 0x14643784a278072 0x307c50b884895cf 0x307a513c039144e 0x289e51381e11012))))) (q (q (q (q (w 0x1cca1dac3b501b5 0x289e513851b0a46 0x88c5b98b1d03bd 0x20aa58ec6d10e1e) (w 0x169435e8b5b8446 0x26643d64c1f963a 0x285c3b6802b135e 0x2666222851f0f86)) (q (w 0x33e647c8191030d 0xe40dd851b1331 0x1efa4ccca270c26 0x2d6c36a4a278a32) (w 0x266428d87d099f7 0x77c0968a129333 0x1b4c1118a1383ba 0x33fe291872c99fb))) (q (q (w 0x2664680c51b0f95 0x8846484999984e 0x34165b089f49a07 0x764683c2210221) (w 0xdb45ab8ced10ae 0x2d5e32389a283b3 0x29e24b9cb7312e5 0x34265558a17171a)) (q (w 0x25ca507ca0f0da1 0x2c47c4973844e 0x100a005c0f7073a 0x764399439d8a12) (w 0x148c01c851b1332 0x240a0ecc51b0d6e 0x28c43b68b69132e 0x153418a8d091392)))) (q (q (q (w 0x100e39987d10376 0x582284c5cb02cd 0x100c01c48f9827a 0x146c37c89990c26) (w 0x2a0ecc52303b2 0x160c54c400b86a6 0x100e2c188f486a7 0xaae1b582910555)) (q (w 0x762309cb410859 0x17fa481c0390806 0x16a42964997935e 0x240c35b85a98b06) (w 0x76601c81d90a36 0x14dc47a875d0d3d 0x1d7601c81d90af2 0x22b2481c3a51355))) (q (q (w 0x2d0635f8999876e 0x151c49784a91205 0x3182481c6fd155e 0x1d72685c839044a) (w 0xe94162475d8a46 0x15142a3892f0942 0x56c0a94d0d844a 0xc1c0cf850f0316)) (q (w 0x106c00d8287057a 0x2fc423584ab083a 0x11cc296401b8af2 0x205c239418b884a) (w 0x2d020cfc5790a5a 0x31e4481428799f2 0xa1c183c2031332 0x143e0cf85790e5e)))))))))) (q (q (q (q (q (w 0x205e1d984bd0a91 0x1d740ec850f0071 0xe40cf81d88a1f 0x34320cfc50f0e3e) (w 0xe40ec889b0af2 0x12dc5a6419f833e 0x15e4685852c8a1f 0xc1c2bc82869207)) (q (w 0x240c38f801b0e5e 0x15e42a68315033e 0x148c3ae803903b2 0x67e112888a8037) (w 0x3004143cb5f0981 0x151c2a2892f074a 0xe418a8579033e 0xe400d892b03b2))) (q (q (w 0xe42bc801b1396 0xe944e6401b83b2 0x2abc40b84a90a8e 0x24bc143419f8452) (w 0x15e40cf82250a8a 0x343400d803903b2 0xc1e01c81d90af2 0x1b7453e81b710dd)) (q (w 0x67e4cc819f0d76 0xc1c3aec5230dbd 0x12944e643078036 0x151c2a2892f074a) (w 0xc1c3ae8579044a 0x6e00d803903b2 0x76625d84a71355 0x1af2183c5110f9d)))) (q (q (q (w 0xb440ee80871402 0x83410189ff03be 0x14543ea44bb841e 0x2a223aec01b0a36) (w 0x83c3988715081a 0x1ec4774817841a 0x2d2c01f83b49207 0x5b40b88005021a)) (q (w 0x5b65b98b6103f2 0x13d2137c0f704dd 0x31f40ee43b5890a 0x7fc1b849ff83be) (w 0x14543ae801b0d6a 0x13e416582fe9403 0x18342668ce109ea 0x26b42a5404b8096))) (q (q (w 0xc5400d889c8c1b 0x2fc61128c569683 0x300635a84590d35 0x2d4a148cb8d0521) (w 0xa545b74b538956 0x2f7e2b38bde96df 0x22d21a7c3e3069d 0x8fc5fc48b5846a)) (q (w 0x2fe60f28c68847f 0x20620b9c77f02e5 0x7dc4444819888a 0x21be103886e9113) (w 0x26da5dfc1af177d 0xb8415b49b7840a 0x5b6113816c856f 0x2d12064c04d0191))))) (q (q (w 0x51c6034b4583e2 0x2d1e2bf8b46980f 0x21ba590c3391641 0x7cc5e5486f83ce) (w 0x26de0f289b69797 0x32202ac35900a9 0x8a435e40c98576 0x82c47f4c578456)) (w 0x1674676858a91ff 0x18d3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(3,217897094172643672122158424069),(5,172884213307468835771723482854140011552774),(13,136897721180225),(15,10330573028833030774791),(28,123153825833025),(30,139653010686105),(33,544755279439118144216222564484),(37,275402995014725828207656393666073790980849989662670854),(40,139104127500461),(42,279803768797938281252567457817),(43,14020088508100255383581),(44,11678236816),(45,9371954912322101698613),(46,479166756170136186004127616116083961135121),(47,1148550411634647238),(48,9372026979813892358184),(49,88520887705732),(54,77380144857966264442298513),(59,693273020434064477219677478917),(62,128656552198301),(70,103366241001621),(80,2072757),(86,125908645486745),(94,72544035579970546920333364),(96,77380587624847382408437880),(99,1116958682648092697),(100,62871706564247692854304901),(103,119857371897885),(107,812120101421584147896101838865),(108,9482743415871583944800),(111,210015244001311),(112,1826968),(115,14631313578),(119,1116958685869383729),(121,6641399885817031630873),(122,123616244075262640916799494),(125,12148121748),(126,106389051217823866460577821),(129,84628386437721898168295441),(132,95668317429913),(134,123706736386205),(136,571997215223571426124238102676),(138,14130669884555758592073),(140,869298093987963033),(142,3416373),(143,111229772159303515055644720),(145,1139539909952176268),(155,119988322805682997972582406),(159,136904298897601),(171,1884331),(182,9150598465594389069944),(185,1153060609002283092),(189,1139536613564973213),(195,96718234826097956214775833),(197,9445854494003203473511),(199,111225344864155832655814697),(200,2629913),(201,11678195856),(203,221503636490463051304178511962529654795622759914405894),(207,348491185187354181355788209781713865605145),(208,1884348),(213,136354744402040),(214,13577312601638340780073),(216,6936691930377474965644),(222,279807698138960988214537822225),(225,106114751766686),(227,7969714099905478402181),(229,1269785),(232,69952732866675862573834055676009324552),(233,17248616520),(234,17181941941),(236,8744788135111843749940),(244,98964167204921),(247,136351521906713),(255,16980025497),(287,139101979648157),(291,23576414949478771034554374),(292,38084041293688384998473734),(297,96716463925153882595205152),(304,106115490029725),(306,1612349146718330947),(310,11953868503918762827780),(311,84628054382822721323245593),(312,11953940565911115702276),(314,132506520756425),(317,8117540287063193190533),(320,8117540287063461625989),(321,69218567076679453313663109),(323,8855504633850288898220),(326,179226167279687),(327,1638599),(328,136905372737735),(329,1884359),(336,633898146676459638310772990149),(341,1121528813467541656),(347,307042983687591156904517713964),(348,1540121),(351,89464680084048368416170025),(352,99517413433497),(354,15705260236),(356,12986944728738331992096),(360,103366241001625),(367,60452932380617276169920564),(372,14020088508101597700156),(373,812122821726079750340384202820),(374,299615645240548861401681559581),(375,139104060407981),(378,500914421643819640010762882085025894088710),(383,12396644407632368042000),(384,12396716465226405969936),(387,136355548995696),(389,1080987069898653896),(390,1008921229187940496),(391,1080978823225868432),(395,954846693886558237),(410,99516809420933),(423,954846692007223385),(424,1008876142029611073),(425,136905372770529),(426,1612358493171146853),(440,16644472917),(450,1736859),(452,123314344747336099095494722),(456,16913301625),(462,1121520014421434521),(463,139104932864216),(474,13577871053491706593328),(477,118761551405213),(483,125355869642901),(486,106390158035981287140098077),(490,2576128491667288936085706539925510),(491,140754603057387),(492,14757827656764711682078),(495,123160269373598),(496,139652943790238),(501,2292152473993411412333976445231129),(503,125359358738485),(513,136905372737689),(515,8302025743848535490655),(517,1026924081281597605),(518,9150400294014161354780),(523,15301255208),(532,4686036006804967432240),(535,1153061707977646279),(540,8486367063997740949529),(542,1612345298226176073),(579,111225861386506195044180016),(587,1080989263283986477),(589,1116976274834137129),(593,140754468831425),(602,139100369035412),(605,815220256393371672),(610,139104932954305),(613,1153060608600219836),(616,136904768659657),(619,15053110678730052517934),(626,1144046262788374758),(627,1080995317913796782),(628,9372026982013452738758),(629,1144046262788341934),(630,139100368904340),(632,38387453349228757064810544),(639,140203907686577),(641,38387564200851428122222677),(643,9335025395927688126617),(644,15532626915214236131336),(645,58491224708153871964872293743751528480),(646,15705219276),(647,76473302901284455144849452),(666,1139547610493493464),(679,314470925711887851907893633044),(680,140754468479136),(683,115457101755155197662519358),(696,1157562001888378944),(712,14352044320389790793794),(713,136905372639433),(714,2629929),(715,14794766178158820032578),(716,14610172612439680614406),(717,15089787958356128956422),(718,140754200355045),(719,1589822351414583366),(720,3481897),(721,3547417),(722,15369412781),(723,76473302901278406086074432),(724,76171514199761558939803673),(725,9924726655810712150020),(726,3481929),(727,14462598659850004201478),(728,3481959),(729,2150158272584468679683760567369732),(730,117110136406173),(733,3449113),(735,11400484185107714965512),(736,693275741144415467583658205204),(737,3416349),(738,26599578080273429224914952),(741,3449129),(742,2531625),(744,3547433),(745,3416365),(746,3547437),(747,93392766444406249623814152),(749,89464237222579010133065736),(750,3547445),(751,12953493668),(752,36574175444402937182748704),(758,3547457),(759,14499618272979467206722),(760,9335106465120168443968),(761,3252549),(764,3449161),(765,3481969),(766,3514697),(768,2292174757820739162940198795452420),(769,109961364316249),(770,14610298737421724516418),(771,732891937394506636878170759173),(772,3514711),(773,15053020595190753755202),(774,76473007690322831681683508),(777,272378244514438202783980396580),(778,3383639),(779,12654903335411828588576),(781,123155503849561),(784,99136086609449551411879961),(785,106114483224729),(787,1139527266105262232),(790,3514721),(791,1080961229026328735),(793,3416421),(794,3481957),(795,1661888742619406406),(796,3449191),(797,111225344837136434384470061),(801,125907034874029),(802,136905372795073),(803,10921215642752933822505),(807,1121528813870391512),(808,1139547611097522392),(811,140204444623077),(814,3088753),(815,17181958319),(819,8560320691077555454084),(820,75264155698213596261810308),(822,3121505),(823,139100369035427),(827,38387564232380474274332752),(828,227056533962855),(833,14130602308017198407688),(838,732897075956465328004574511129),(851,1139539363417989148),(865,386269332112014665571836854288),(868,9298212976966775767068),(884,9150580424255361155100),(899,12617949347),(913,8449599696438547783828),(925,9187509993982599438484),(935,1860056471602659395),(936,564532698138107373520033136656),(937,131956697071669),(942,138546988621889),(953,15680200867803442741256),(955,117110136479897),(957,9335169522662314254456),(959,140754468642973),(960,1139547057851138092),(962,128657693180092),(964,9372081002112122069045),(966,1135012669683114037),(968,1044961021390069893),(1005,1085495068914786505),(1006,83571004678233),(1007,106389051204313617468227613),(1008,106389641527145573267013661),(1009,1153060608667033781),(1010,1153060608667295957),(1011,2150158270771006118228631549427716),(1012,126457259958377),(1013,1445722007819452472),(1014,3383655),(1015,140754200207513),(1016,3416445),(1017,3121473),(1018,1085495068914524333),(1019,106390084249006641569333277),(1020,959370086870974621),(1021,111225344823623436009480237),(1022,38387564223370525569056809),(1023,9335169524312118607992),(1024,3449175),(1025,4685968442364189663302),(1026,1139540462392541341),(1027,125906229436578),(1028,15369412773),(1029,96716463916146683407474713),(1030,106390158035981836896362528),(1031,1148557007496159389),(1032,16913301557),(1033,1153027620096835617),(1034,3449209),(1035,74961849987908696287977524),(1036,38387564200834383544180777),(1037,96717644530288697490612249),(1038,210562785673303),(1039,16980025496),(1040,16980025369),(1041,3383679),(1042,16980025492),(1043,139102516584601),(1044,314470926117851349313292787760),(1045,15369470133),(1046,15369412756),(1047,125908377051289),(1048,136904768659609),(1049,1117009262330716247),(1050,139101174407316),(1051,1139527816666587289),(1052,16980025508),(1053,16980418741),(1054,3121521),(1055,1062975420436349077),(1056,13023694083003829846048),(1057,1153060607123488925),(1058,1153058409979617496),(1059,1044961022195703972),(1060,136902620913736),(1061,72542928649196196112113708),(1062,2150158270771006118235229424582662),(1063,1144042962843959422),(1064,1153060607123529885),(1065,1351829),(1066,12617949349),(1067,1540277),(1068,122610177507483),(1069,125906699329684),(1070,1153058409308528856),(1071,3137889),(1072,76473450461726245536760008),(1073,9482581286284998475860),(1074,9482437169997410730036),(1075,1157564200911634496),(1076,684613668176338968),(1077,977391630326628436),(1078,1139547610493419713),(1079,2398315446753187569689),(1080,136904567357641),(1081,1153060608197230765),(1082,3023145),(1083,1153060609002537133),(1084,139101174407332),(1085,1044961021927170212),(1086,9335174025161087656089),(1087,9298194946623871098933),(1088,125358553636948),(1089,140204713033921),(1090,1157540016085541020),(1091,299612924825291730821897912352),(1092,36574175336292354722398233),(1093,15302557876),(1094,140754603090151),(1095,1135006073687121981),(1096,140754468577477),(1097,140754467790941),(1098,9335092958718527447213),(1099,846776247359135892),(1100,72544035579957352780800028),(1101,125356405858356),(1102,16644735156),(1103,1153058409375408281),(1104,628950013665657792779689361581),(1105,138552692867125),(1106,16913170485),(1107,1148557009912398040),(1108,77379554481080115515695264),(1109,1153058409979510985),(1110,140754468700317),(1111,1720444883154165822),(1112,1148557009912299708),(1113,12148121754),(1114,1148557008569901229),(1115,111225861386506744800010320),(1116,1062977070777934025),(1117,12617900205),(1118,12617769117),(1119,11611119760),(1120,99135754527523827993837585),(1121,15532626915214236131364),(1122,131403519107230),(1123,9335119983066211024996),(1124,9335169526511678734456),(1125,132504104607902),(1126,140754468700353),(1127,815235655193796648),(1128,1085496718383685828),(1129,15369347237),(1130,15503401104),(1131,1085496718383702214),(1132,77380587593335932066791632),(1133,1153060609002873052),(1134,140754603090155),(1135,1040457422299799716),(1136,136905372770497),(1137,14295580828),(1138,1153060607593291957),(1139,13872496536163998695449),(1140,140754200436967),(1141,13872496532315708071977),(1142,1044961021121560709),(1143,36573843362457419803467796),(1144,1031441426414936227),(1145,71636972302900499246719124),(1146,140754200305817),(1147,693273021061321334668216442900),(1148,89464348029144242426585129),(1149,1153058409174204617),(1150,106115020202148),(1151,76169263426713059435454493),(1152,136904768561305),(1153,299612924825381800613811298329),(1154,2292130184724847454198364400459796),(1155,106389641527147773028802592),(1156,2695489),(1157,1157562001888608352),(1158,1085497268072390820),(1159,1031427680908976276),(1160,2109531549120834369277268628602888),(1161,139104932921537),(1162,2454429082889721525773491677560861),(1163,140754200109209),(1164,1153058409308422345),(1165,117110606307485),(1166,117110606307481),(1167,299615645498825792032363225113),(1168,9371810779537410039833),(1169,2454451367926048846944040179204121),(1170,106389641527147772021833753),(1171,106389051208817216625811481),(1172,1932097572362117152),(1173,136905372737737),(1174,2454429080168789858892987496734752),(1175,140754468577468),(1176,8301994210404001357972),(1177,139102986403949),(1178,1053937981860364442),(1179,217897094172657182921040535560),(1180,732894659137843769623208861704),(1181,1144042962508415102),(1182,2941225),(1183,1153060609002799309),(1184,279805582297415733728967704644),(1185,1481735960357691462),(1186,257519941175138855090450382916),(1187,279805582186735269287180181572),(1188,140204712665276),(1189,12618009845614873600070),(1190,131403183644834),(1191,10957874945921974403120),(1192,1139543212245557449),(1193,111225344855152483302449200),(1194,1135036313747824852),(1195,106114550341789),(1196,125347882704933),(1197,900786453511741480),(1198,11400556242703296569380),(1199,14832853180),(1200,1026915276597567525),(1201,8892375604548790034605),(1202,15772123309),(1203,15772000413),(1204,83571004350517),(1205,140754602926299),(1206,130307497607341),(1207,12617883811),(1208,12617883780),(1209,990887036516016276),(1210,864746658087739429),(1211,140754602959067),(1212,1080989263015518249),(1213,1148550409084076192),(1214,111225344855152482161369129),(1215,9482747973347549380672),(1216,17181958239),(1217,139104932995303),(1218,695756458033213471552994615304),(1219,103366241132707),(1220,97020134343202075430125576),(1221,99516675235989),(1222,2695465),(1223,1157564209166270528),(1224,742796666782169733297973993489),(1225,732894658104826098746225098777),(1226,2576128492272046993798200480104454),(1227,12138426005651678633992),(1228,140754468741277),(1229,1860056472676524094),(1230,70619943367099216258004313766825107504),(1231,2576128492272047016320048250077190),(1232,139104060407869),(1233,1121526065091354788),(1234,3023201),(1235,2810137),(1236,1008892082800304153),(1237,1053962173263806516),(1238,9335119980317432512564),(1239,15975348772983265370120),(1240,1153060608667246805),(1241,2271892346101135253292025345753104),(1242,119688341966159519812812806),(1243,2398315445104255696916),(1244,1860043276859138121),(1245,124830151204862002740265047),(1246,6003873039194735423450923040841753),(1247,1053962173263904832),(1248,911201249574843656273914101801),(1249,1139539913710731452),(1250,1062976521022054601),(1251,1720444884228038750),(1252,136904701649097),(1253,1153058409174278345),(1254,128657491853352),(1255,25636626511),(1256,1139536614571606189),(1257,1157564200911765568),(1258,1157564199972110415),(1259,1157564200911495232),(1260,89464347903043452860178457),(1261,1585320401054588960),(1262,1657386792259280944),(1263,1157564200911765600),(1264,1139541013222342768),(1265,84628054292737532555853841),(1266,864785694038827049),(1267,2454429082889721525773491677560857),(1268,9335119953372283437108),(1269,1080992568060772464),(1270,1139541012483776624),(1271,869298635421351964),(1272,1053962173800874068),(1273,314466089897892898503926415385),(1274,1135035763589218428),(1275,227055057428550),(1276,774681262677172264),(1277,1139543212379906244),(1278,6678428503397238145048),(1279,12617949337),(1280,69824693149720),(1281,12148121765),(1282,1153027620096811165),(1283,9187527986383426224180),(1284,1062977070777671843),(1285,140204444549313),(1286,126458065109045),(1287,1026920232453439516),(1288,34155991723240808589426696),(1289,1035931280535765020),(1290,1157562000948854848),(1291,136904567431369),(1292,1860038329056813126),(1293,106115020071060),(1294,1720444884026662999),(1295,108208306736950136923742278),(1296,117108861280405),(1297,2892057),(1298,14056927951404959334448),(1299,131956697178224),(1300,136905372664001),(1301,1062975420973621412),(1302,154487289995334),(1303,1540287703315832905),(1304,1482909),(1305,15704883371),(1306,3023169),(1307,11843318661460032880688),(1308,96718751479049958212435999),(1309,31133049917339087981977620),(1310,2454429082889684632285344258457629),(1311,812120101089506725772176728089),(1312,2454429082889168123451280391012381),(1313,11843278100472325808136),(1314,89464679944441726964629529),(1315,2892105),(1316,140204713124056),(1317,12987503176741796053024),(1318,2048741269480695399245617052254233),(1319,1139547610023633084),(1320,140204713124078),(1321,12618036868861838139465),(1322,1153060609002873020),(1323,1062977070777966805),(1324,28413003779744714541178900),(1325,140754200305877),(1326,139652943790241),(1327,765081099126245985893602328601),(1328,1616843949178806342),(1329,38387453524891685003911241),(1330,1544791303815503942),(1331,1153058409308397769),(1332,1153060607526346940),(1333,111225344864159682825420845),(1334,111225344864155832655675433),(1335,1153058409174081689),(1336,4103816276642727498769136426713362124610478121),(1337,34156213156240481751449648),(1338,71335183677954199131848869),(1339,693275741144415474181533311001),(1340,628948804444721803117698023622),(1341,3800484196079154946121),(1342,125355868725285),(1343,106389641527148872540430368),(1344,1153060607123366045),(1345,117110136406169),(1346,1121528813735936164),(1347,29319956398876567586078726),(1348,125906229502100),(1349,812122821726039217393512292360),(1350,106390084249006641569308697),(1351,111225861386506744732852297),(1352,227057674731582),(1353,11611119748),(1354,21103644591356310488466182758950109190),(1355,15302557817),(1356,140754200436965),(1357,1153058409979486409),(1358,2150175607069896720337866078683142),(1359,29319919527920164951162950),(1360,140204444418241),(1361,1148554808472903833),(1362,2109620691080713150666704438239302),(1363,1121528813736173784),(1364,96717644530287598515855377),(1365,136904701681880),(1366,140204444623080),(1367,140754468831405),(1368,959366238043398301),(1369,314474552489409750589858365469),(1370,12618036868861905264713),(1371,172881887523589297107181947861687311925254),(1372,96717644530287598515912729),(1373,128657156309032),(1374,1139543210634739869),(1375,126458065748070),(1376,140204713058535),(1377,106390158108042179981795401),(1378,125906699329699),(1379,693275741144415467583859531796),(1380,96718677764131257546350633),(1381,13221798050),(1382,9372067517708566831302),(1383,8707908163813372534997),(1384,105563317280821),(1385,8117526769666905841817),(1386,1269912),(1387,84628386370172851560062996),(1388,123159530635353),(1389,15906726042),(1390,111230621285991657729818672),(1391,140203907358895),(1392,138553767395380),(1393,140754603090095),(1394,140204713124072),(1395,15301845032),(1396,9482747966755043147840),(1397,9482747966750479515712),(1398,125356406186036),(1399,15302295677),(1400,1157562000948772928),(1401,37782916796574630708518941),(1402,1157562001754292288),(1403,7822284272946888998961),(1404,9482747944760381505580),(1405,15705014444),(1406,14228103254),(1407,9482747982143776850032),(1408,3088713),(1409,16980025498),(1410,12147990681),(1411,1058469072567173276),(1412,1720444883556638767),(1413,463926292862656585),(1414,972894627433259077),(1415,12147007509),(1416,1392792),(1417,5111761500860724957122414715936792),(1418,309519165960682791220285775897),(1419,34156213174255431560331334),(1420,9298280537564161998873),(1421,1153060608666935469),(1422,1026920227554033692),(1423,9298023803244316696600),(1424,12618144956902162473030),(1425,106389051208817216156344337),(1426,4685981958111478079561),(1427,125359358943328),(1428,14228103208),(1429,123159530381408),(1430,140754468700341),(1431,1540248),(1432,16980123800),(1433,16980123673),(1434,11843206042877214007316),(1435,4706091016191851436927770568671312),(1436,812122821726079750339444654148),(1437,1153060608599883949),(1438,9335174018563144925248),(1439,140754468774061),(1440,98964570021953),(1441,1139547611097170093),(1442,89464680079549715785744409),(1443,1139543212245393589),(1444,125357210992693),(1445,1117021365079736440),(1446,1053962173263740972),(1447,8117553784115227164812),(1448,1351812),(1449,1085497817693896828),(1450,1892484),(1451,6004209808155605349271954296012841),(1452,84628054328774576985866265),(1453,15369412765),(1454,1153060609002922172),(1455,15906726076),(1456,14698381469),(1457,1085496718383685796),(1458,1148557009912176828),(1459,136903761911961),(1460,1080989268317118505),(1461,792315780876008606474164346905),(1462,138551350829120),(1463,125351909728329),(1464,1080987062314213425),(1465,11611168925),(1466,1080962870977921073),(1467,9187451440589568508040),(1468,16913301544),(1469,864790092622274601),(1470,1117018066141388884),(1471,116561118437440),(1472,75264155680196998796443784),(1473,8486529193584326156325),(1474,11843061914494528815112),(1475,125358553669716),(1476,15302557821),(1477,76776087826070365852598464),(1478,136904298930375),(1479,136904768659655),(1480,1153058409375604949),(1481,1053959424484835392),(1482,117110136389781),(1483,959370086870974626),(1484,9482747966750614061140),(1485,499737),(1486,1031427680908845205),(1487,13614165531548442763272),(1488,1153027620096680089),(1489,1148557009912406247),(1490,76473192162263870943240276),(1491,139104932995304),(1492,15975276715388153569288),(1493,99516003876888),(1494,117110941851805),(1495,139652204839013),(1496,12147916861),(1497,139103926198485),(1498,792310943992116007042155880473),(1499,103366241132692),(1500,93089501971846010809688084),(1501,8707908163812029923490),(1502,140754602999970),(1503,38387453349228756594958377),(1504,138553767657596),(1505,9335169524312118567032),(1506,105565196886080),(1507,1117021364744192120),(1508,139100368904345),(1509,36574175403855696256901152),(1510,626472621728367790005898682421),(1511,1148557009375502556),(1512,1080973869852729385),(1513,129757741613093),(1514,76473708761174326008840312),(1515,140754468700221),(1516,1117002666804453401),(1517,1139543212782600410),(1518,77380587624858928958374008),(1519,1148557008570163405),(1520,1153060608197435597),(1521,1053968221517553861),(1522,8117540287063193305236),(1523,1026930674324283433),(1524,77380661434354872274919628),(1525,9372085528807870210174),(1526,16979828890),(1527,139104127590613),(1528,139100904914988),(1529,1148557009375428796),(1530,1139539913710534820),(1531,12618036870511575359561),(1532,11806208970289970487328),(1533,103915996545068),(1534,990887036314656916),(1535,139104396091610),(1536,1116976278055755800),(1537,140754468184157),(1538,89070979195029),(1539,1139536612960870563),(1540,1157565308677783648),(1541,9150652539580336939128),(1542,9150670558377631498360),(1543,106114550341785),(1544,1062975419295572101),(1545,1062975420436422789),(1546,1058471819668201636),(1547,105558888095769),(1548,76776087826065418050273472),(1549,1144013822228414508),(1550,125357211492416),(1551,99512513560604),(1552,435603471524732911630122852962195030220832),(1553,139653278580789),(1554,9372067513858262024277),(1555,16912130088),(1556,1540228),(1557,103915996520488),(1558,123159530176565),(1559,9335137999113988702248),(1560,139653278580821),(1561,139654889193525),(1562,99516809494681),(1563,125357211164736),(1564,14227513384),(1565,954862637006626948),(1566,9445854487955620364384),(1567,139103590645933),(1568,99516675203221),(1569,138553767657556),(1570,12148121764),(1571,14228553849),(1572,139650057355385),(1573,37782510954694210685763613),(1574,16912908409),(1575,126455917781094),(1576,77380587593332083373277384),(1577,139650057355349),(1578,3088737),(1579,139100904849436),(1580,93089686439286747905204244),(1581,139652205281406),(1582,103915995856924),(1583,105565196853312),(1584,9445872504553489268901),(1585,139654620758069),(1586,138552693194873),(1587,16913170553),(1588,628949711471168440913649729689),(1589,96718529974003135836135456),(1590,1117019164847710249),(1591,136351522463864),(1592,139654889193593),(1593,139103590260893),(1594,136904701452441),(1595,15436521629),(1597,1139543212245459108),(1599,139654889193573),(1600,1540282755513507847),(1601,76473745596098079307366444),(1602,2454429082889721525771291916050461),(1603,136351521972281),(1604,7379400247656378327068),(1605,76776124651994073097543806),(1606,12080586792),(1607,628950013665680312978728550588),(1608,103366241132697),(1609,138551350992960),(1610,130857723322541),(1611,136354743648309),(1612,138550545391668),(1613,977365239832690772),(1614,1157562000948764736),(1615,8006589573652508475420),(1616,1139547611097506008),(1617,140754468872365),(1618,139654620758101),(1619,138555109834872),(1620,106389641527147772827476000),(1621,98964167467097),(1622,72846230213461798211363014),(1623,72542928685224993131077684),(1624,138552693170260),(1625,138548935073820),(1626,103915996545064),(1627,1135006070465896505),(1628,1085493418573504676),(1629,136354743689336),(1630,96718529973994889230417949),(1631,1085497267938042057),(1632,1860056472676532327),(1633,138555109572732),(1634,345768926657662135466694422337405140304045),(1635,136905372786913),(1636,16913465397),(1637,9335106469518751998149),(1638,1121526064957006025),(1639,1139543212782469324),(1640,1040457422299799733),(1641,1031427680908771461),(1642,125906699329689),(1643,13134824933800324931652),(1644,1121526064956907684),(1645,1139531665762648237),(1646,4685981958110806974537),(1647,13208440776058034790470),(1649,140754468831413),(1650,9298280535365407178854),(1651,9187509996727351345254),(1652,139104932864153),(1653,8486533721924173611080),(1654,1121523316178034841),(1655,9187514501981078749384),(1656,1035926877187350585),(1657,111225344864159682825560109),(1658,1153060608667295949),(1659,1134953839704088601),(1661,1080989816797921308),(1662,126455984734236),(1663,126455917625429),(1664,138553900974165),(1665,12148121753),(1666,9298212967625222496380),(1667,4685801187111497199379749100789908),(1668,76775977105068579482247380),(1669,1153060608466002101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x280263cc9650e29 0x72e3ae8b030396 0xc543aec3851605 0x31f60bc8a329403) (w 0x79c36f4ce196be 0x27e412a4cf983e2 0x1c524fcc0f7030e 0x343639886f7136e)) (q (w 0x10aa5a0c1cb1681 0x5440f040218042 0x19e43244087810e 0x124c33cc4f50857) (w 0x169434e4d0f899a 0x1acc22281bb1a1e 0x2c4e21285371626 0x1aba688c58314b5))) (q (q (w 0x167c1f64d138a32 0xcdc355828b079e 0x11ac6894d158a62 0x1ab407f839b1a2a) (w 0x2c4c2c986a31a22 0x6bc2228d0e9627 0x345e111891a9a2b 0x1aa435a8b130d32)) (q (w 0x16943844b139682 0x6ec2148d150f2e 0x289a214c08b0f36 0x3ec3874d199a2a) (w 0x2c4c2148d190a32 0x2d04214882d1682 0x20243e044299626 0x1e7404581e10a32)))) (q (q (q (w 0x2c4c01e84290806 0x10a65a0854d0496 0x344a589c09316a9 0x344a68cc3611556) (w 0x92c68c858b0b3a 0x295a68cc5370a9a 0x1464357843509fa 0x119460c8b8f0a5a)) (q (w 0x1ad43588d19198e 0x2d042a6824b0d52 0x1ef260cc4290a6e 0x77c0f085191a0e) (w 0x331e1b68b890116 0x22c1b1811103c1 0x331c3ce87c90eee 0x331e60c84291682))) (q (q (w 0x31a6634882f0f31 0x331c634882f0f39 0x14dc5a0854d0496 0x92c01e8c190852) (w 0xf2634cc190a9a 0x1f22663c54d0806 0x1ddc1b188090222 0x1e7401e808b03c2)) (q (w 0x10a460c8c69198e 0x4465a0854d0496 0xd52214c361073d 0x20921aac67f0b62) (w 0x4445d54777972a 0x22c1ce81e09757 0x92c01e8ce90f3e 0x2d040888bab0a9a))))) (q (q (q (q (w 0x3066674803c873b 0xe743ce88270fa9 0x4465a081111756 0x20bc573439d8d36) (w 0xe7408886eb1757 0x209c37c4c699682 0x4445a08c690dd6 0x2a2434e4111873a)) (q (w 0x1442a5439d841a 0x15f446487e480a3 0x14843574c698622 0x341e071809a998f) (w 0x346620d828502a5 0x2b3268dc51d0d3d 0x2b5410081571306 0x1adc1b2828f0a9a))) (q (q (w 0x6c3548cc71a36 0x12146664d1d8d3e 0x1432690c6a31a3f 0x2fbc2a14d23894a) (w 0x15e41d78cc71a4b 0xbba693c01b0d52 0x348427a4d29890a 0x5ec03e4d2194da)) (q (w 0x3fc34c822b1386 0x348432a85ed04aa 0x1aa40dd8445099a 0x1a6203ec1e50036) (w 0x814103869d18e6 0x1f455586b098e7 0x32843598d270d5a 0x1ac203eccc718e6)))) (q (q (q (w 0x63c22d84cd16ae 0x172c2fd8ccd0d46 0x3fc12a85e70bd2 0xef41628699094a) (w 0x31cc03e83b9074e 0x331c65086b30376 0x6c3548d270d5a 0x347468d86b703ca)) (q (w 0x1f6088869b0d3e 0x1c925abc36d0079 0x2292639c1111682 0x1534125803d19d2) (w 0x1fba639c07d18e6 0x346e3998cc78af2 0x1534125803d0a32 0xeec4714d1d8e56))) (q (q (w 0x71e04481c69a43 0x1f4639851d1a39 0x148468e4d278222 0x3476088807d18e6) (w 0xf46938cc70f85 0x1f4639854d0496 0xbec1ea4d1d9a3a 0x13e44e384890922)) (q (w 0x18e4324867d09ea 0x206421684cd0fda 0x285c38f87270516 0x1a2c26681bb088a) (w 0x1534125803d0e3a 0xbec201872e85f7 0x1534125803d0dbe 0x1534125803d1a36)))))) (q (q (q (q (q (w 0xbec676872c85f7 0xbee125854d007a 0x22400288f10589 0xf561888be3065a) (w 0xf561ea84a71929 0xf5427284811a41 0x347428e82fa87ab 0x100e088807d18e6)) (q (w 0x122625388d31455 0x27d2253c1390c25 0xf541d183ad0912 0x1eb414584a70e2e) (w 0x1f4421b84cd0376 0x285c55388310eda 0x10942a6824b007a 0x2d5c2018cb70df2))) (q (q (w 0x347417d854d0496 0x331c088807d18e6 0x31cc2a6824b007a 0x147467343a380fa) (w 0xbec2a6824b007a 0x31cc088807d0746 0x44444e407d9a3a 0x56c56542fb80fa)) (q (w 0xe8e22f890d0836 0x4441d6ccc90e61 0x22419643d580fa 0x1f464b87308807) (w 0xa1420144898222 0x129e2be88da8807 0x30844e380ed080d 0x18e417885ed0cfa)))) (q (q (q (w 0x133466f8a730c7e 0xa2c25387cf0376 0x1eac0ad87c918da 0x2f343b58c870dee) (w 0x12242018005062a 0xf41ea83af06c6 0x444398854d0496 0x44603e86b505f6)) (q (w 0x1f3a203c08904f5 0x4b421044a798d2 0x122413c83110ffe 0xd8c0888407000a) (w 0x92c01e83d5075e 0x1f435a82fb0a9a 0xbee00d8c428223 0x2c721eac5190f3d))) (q (q (w 0x29a244c20d041e 0xd243d144e58b6e 0xf3c4f9461386b2 0x193e1b0864e8c73) (w 0x16f605387730b79 0x31140f08b130e21 0x1b323b9c133027a 0xcb240cc7271a2e)) (q (w 0x2e5407d48f19596 0x27ce62e891a81f7 0x22ec047810d12e5 0x1afc5b983b1000a) (w 0x24c5a8410d911e 0x2ec44fac1dd12e7 0x28642724a2b8406 0xfc4523829c9627))))) (q (q (q (q (w 0x252c1c58616963b 0x2f3652181868c2f 0x344421b87bf0376 0x30861b081f10a62) (w 0xac6108d170da1 0x283a610c7650222 0x6bc314870f0fee 0xf3c05389370b76)) (q (w 0xd2461087b1020a 0x44401581f10f4a 0xbec37884890eca 0x1b62244c5190e56) (w 0x14242f381871a2e 0x33bc32787d10376 0xbec01581f106c2 0x4443e184550e66))) (q (q (w 0x77a327c4890eda 0x56c3278203172a 0x1ccc17d836119de 0x1dcc2de464f8912) (w 0xac0f8834914f6 0xf3c088810508aa 0x1dce0d789108b7b 0x16f63b685bd0f59)) (q (w 0x1ee23fbc9f503bd 0x1ccc17d864f0b7a 0x122437c84890f86 0x16f610188fe8913) (w 0x193e00f89a71901 0x28ea47fc51d0911 0x2a524d3c07903ce 0x41449449f585f2)))) (q (q (q (w 0x1a064e787790d02 0x2c4a3bcc08f01b5 0x24a61e783590516 0x23fc507c5210f85) (w 0x33dc37544898912 0x6ec48848ff83e2 0x1d7c3cd844b0056 0x153453c801b0f32)) (q (w 0x2c4e00d87249477 0x28ee5c683531475 0x61c3af85951325 0x2a2cacb410376) (w 0x1e6c3c187690d22 0x3dc51d8aa70b2a 0x1c9463b86ca8017 0xd4c2a68a790036))) (q (q (w 0x33ec3974595971a 0x307c68a8a129477 0x1c9436582231a12 0x16545538a3b1682) (w 0x24da2cac4110a9a 0x1d7c3cd802b0376 0xd4e19b83530036 0x7840c380711709)) (q (w 0x1d7c392879b0056 0x4cc1a98aa71682 0x165410780f70016 0x44445288ff1652) (w 0x6bc49b400b8912 0x1694384820d06a7 0xac082835903e2 0x1d7c39287950dd6))))))) (q (q (q (q (q (q (w 0x2d6c36745958036 0x165408848ff8e52 0x2c02d800b0912 0x343a005c54d0496) (w 0x165637986dd036e 0x2aac37a85a5086e 0x284e0f88cf90a62 0x61c60f8d1519f9)) (q (w 0x6ec0b385cb0bce 0x6bc52182549653 0x2ca451d871301ee 0x1c0a51dc5a50822) (w 0xac67587691a2a 0x28ee2d281111476 0x10dc51d85950de9 0x284c2988aab0b4a))) (q (q (w 0x16560888361154e 0x171c51dc3491371 0x2aac39681670e4e 0x2a9c397845b0056) (w 0x1b7c5ba871f06c2 0xd845538a130b2a 0x20ac08641678222 0x12240b38203041e)) (q (w 0x1114372410d8016 0x116c3b341678886 0x4322cac1670de6 0x212438f410d8a3a) (w 0x26a449b802b1057 0x167c5464a1383e2 0x1bcc1e7859f8516 0x305c37286ef1487)))) (q (q (q (w 0x284a594c24b03e2 0x16943868b5b835e 0x16da5c2c7290dde 0xf3c1458b8d9432) (w 0x1c44385802b014e 0x2ada610c5a51092 0x2a7c531861705e6 0x1cb422583cf0516)) (q (w 0x1a2c38e871f0e4e 0x284c0dc81af1842 0x26a412182450d02 0x1b9452186ec8373) (w 0x2ca45c2839b0372 0x2d6c60f41b9841e 0x6e435f86bb1456 0x33e2509c3370822))) (q (q (w 0x27ce05f81f113e6 0x2c7426982f313e9 0xf3c1458a630c2e 0x1c9c396802b0896) (w 0x1a2c38e871f0dbe 0x2fc47f81051a2e 0x27d619b86811426 0x305c3728ab30ddd)) (q (w 0x1d8a509c24b03e2 0x2c244cf4a4396b2 0xfcc3d3876108f6 0xe6c3a788af0a76) (w 0x208c2a98555041e 0x154c52186ee8aa7 0x1fc42dd862d003e 0x178c2f285e70bd6))))) (q (q (q (q (w 0x7e1078a13049e 0x1b3451581f10c71 0x7c47f86bf0d76 0x93e4fa83371352) (w 0x1cb4082802b1251 0x23fc38f86df0e4e 0x93c05f89f31a2e 0x287442f8a8c849f)) (q (w 0x2d6c3854553879e 0x154c37687270b4a 0x154e05f820f170a 0x28ac2d28b5b0d79) (w 0x155619b86bf0d76 0x1c9c01586831439 0x27cc68b871f0dbe 0x154c47f81050aaa))) (q (q (w 0x118421a84c7066e 0x93e28e828f049e 0x298c17982f9156d 0xa2c2258617163a) (w 0x93c0884553879e 0x93e086800b0912 0x345c07b81b9003d 0x1d8c39488ff0c26)) (q (w 0x6e605f81b88aab 0x14c468b846b1131 0x1cb401585528c2f 0x193c30b871d0e3e) (w 0x1a040dc8819079e 0x9142aa810503e2 0xd143b041b98486 0x45439645538c26)))) (q (q (q (w 0x185c1e788af0e3e 0x154c0dc801f1032 0x1d8a00fc555020a 0x7a0dcc6130aa6) (w 0xc445f1401f8a3a 0x13f426c841b0aa7 0x118442e84350b16 0x184235853089fb)) (q (w 0x92c14784fd003e 0x1224088824f0a9a 0x106a005c10d0016 0x16f40c3401f895a) (w 0x345c28486d90bce 0x12a086c1bb03e2 0x171c2e587ed0c9a 0x26e42db80a48097))) (q (q (w 0x12c522813700ea 0x1f2c26681bd136a 0x15341228243159a 0x7c434a87570f16) (w 0x1f4422d81bb0056 0xeec3c6404b8692 0x2efc2f18717049a 0x6ec12584cd1336)) (q (w 0x434399804b19ca 0x116c01581f107c6 0x1e7c1b08aa70fa2 0x1db414787ad0036) (w 0x1be400584890222 0x2ea430e404b8016 0x7c40828a951296 0x29454884e4814b)))))) (q (q (q (q (q (w 0x298c17982f909a6 0x1e2c145844b163a 0xd6408286950eae 0xf3c3b6802b03e2) (w 0xc445a940a58f5a 0x2b3418d810d8836 0x1f2c230824b09fa 0x1e7c3dc828f014a)) (q (w 0x12c244854d0036 0x2c37c81110016 0x10340b687148017 0x12e106820f0dae) (w 0x2c052ccbb0fa9 0x6f609e877282db 0x329a127c1f1126d 0x3dc49b42f98016))) (q (q (w 0xd2401581f1081b 0x2c3b581110f56 0x20243fc4489835e 0x24c4b844ad8446) (w 0x1b5a269ca890442 0x1f5402584ad0912 0x2c0b684d30e2a 0x12261ac89368097)) (q (w 0x12c10687b7020a 0x1f542698715035e 0x1dac088802b03e2 0xbe4637816d0016) (w 0x2e00587d50dee 0x205a025c51b0f39 0x28467c416d8412 0x266407b86be85f3)))) (q (q (q (w 0x11540158579037a 0x139636f872b0e52 0x6f227ecad517d9 0x1b7c39584550056) (w 0x1b440d7886e8aab 0x16f629089590de2 0x16f427281050aa9 0x28417c809d09fa)) (q (w 0x13f443786c489cb 0x1b9438f81af12c2 0x5e4050809d09ca 0x2745f88b2e89cb) (w 0x1c3c1148a4e8aab 0x320a2dec5210f62 0x1c3c1e7822900aa 0x16f429086f10f4a))) (q (q (w 0x21ba02ac5551116 0x2d0c36287690376 0x1c0c0a084fd0452 0x154372871f0eca) (w 0x15604e80a109ca 0x152272c5d703ad 0x50c43740559736 0x1e44db4555836e)) (q (w 0x1b2c38480f70b7b 0x16c2bc8999167e 0x153412586eb0e4a 0xc444d645c78036) (w 0x2f22ebc5790fca 0x2f6147854d159a 0x15dc650831911b5 0x175c39480bd0c27))))) (q (q (q (q (w 0x15e45f787e4817b 0x1b3c4d387b28baf 0x153a30bc9a90f46 0x153e30b889900f2) (w 0x81c03c8b35030d 0x26a40dc854f0d8a 0x2a22a7c54d00c2 0xf3c1458079171a)) (q (w 0x1f1c36a87b50056 0x1842a787690f52 0x6e4147854d159a 0x13f42eb86131352) (w 0x171c05e82f9013a 0x44400580550142 0x1861d389aa80ab 0x24bc2a285470942))) (q (q (w 0x2f603c84e48153 0x6e62a6805b0e49 0x1ec417cc51f0f29 0x2094193854689fb) (w 0x1484398454f844a 0x2c41081108b8f 0x1543e085c70baf 0x185e06381108c27)) (q (w 0x8a4686463980aa 0x8ac36b807901ee 0x175c39881110016 0x2f0c2a545d780aa) (w 0x175c5a0879d075e 0x193e02a800b0c26 0x1b5c340c0791a19 0x9540d786f68d07)))) (q (q (q (w 0x17b44b287150416 0x4141e783ed0c62 0xe1c3bd86e90222 0xd443ce85d7191e) (w 0x92c31c864f0f6e 0xd242a6800b0a6e 0x1543b581110f56 0x1ba4647400b8c26)) (q (w 0x2a02ac3150a6e 0x2c4a1a8c2fb142e 0x2de21a8c351044a 0x1ef22ebc11103e2) (w 0x14643788d151392 0x2e043e546138016 0x8c17884cd04ce 0x6f427d8cf3082a))) (q (q (w 0x1be4247844f027a 0x179431986130f86 0x6dc12a85e90bf6 0x1f422ebc00b0bae) (w 0x2c49585d7144e 0x184e28c870e8baf 0x44407b85d717f6 0x1b622ebc2210406)) (q (w 0x88c2eb86d10a32 0x18c6237887a8baf 0x175e0058a170bad 0x23c002812d10f5) (w 0x18e613c846f1262 0x121421181331689 0x172c266844509ea 0x193e2f485fb0bce)))))))) (q (q (q (q (q (q (q (w 0x9e446f818d0835 0x634327872c831b 0x92c35f8241030e 0x2c13c82030222) (w 0x18e42778b750dbe 0xd442eb8ae108de 0xa4465646398016 0x2b8431c872f0612)) (q (w 0xd44005836b0bae 0xa441b5839e8523 0xd4645282918016 0xa422ebc8110521) (w 0x4bc43d46398a3a 0x23c0658201000a 0x23e13c846f1262 0x11142fd83b50845))) (q (q (w 0x1f2c2f48133099a 0x1b640c6818710de 0x80c088824b0482 0x6ec0058279039e) (w 0xa4431c86f9011e 0x2c2eb846f06a2 0x32e28e87d0811f 0x2c04e82ab011e)) (q (w 0x1b42047c1110522 0x6360dd886f0a42 0x8a4115819f14fa 0x44414881e70406) (w 0x15e44e5808f0af2 0x1d4a0cfc00b011e 0xa44088809d0556 0x15e44e5819f0016)))) (q (q (q (w 0x310a047c00b011e 0x92c5c5419f9682 0x67c1b284ef0a9a 0x14b20cfc08f0016) (w 0x162c0cf829188de 0x1534047824b09de 0x6c3cf419f8016 0x11c426882fa8557)) (q (w 0x1534047824b0b16 0xd9429743518016 0xd4417d800b076b 0x88c62586ca85f7) (w 0x1e540dc83cf020a 0x92c56c801b0f26 0x6e60478111013a 0x2c1a8c36510e1))) (q (q (w 0x8020dcc1b905f6 0x11bc08644239466 0x1f44155800b04f2 0x4360cf82fb0372) (w 0x1534125805b1625 0x67e086808f044a 0x33e20dcc1b70de9 0xaae0868111044a)) (q (w 0x1ca217dc2250219 0x23e04787b10a42 0x1cbc2ab84871529 0x10dc2388a0700ba) (w 0x1c743458721052a 0x1760d7813d079e 0x123c24385b30829 0x14ac2bb872f089e))))) (q (q (q (q (w 0x1dc3ef82c900ba 0x16ec2e585fb0c5a 0x17a42f588230c66 0x9542f185e50bce) (w 0x2fc435f813d035e 0x1c741a283cf0456 0x1b7c393872b0e42 0xc540868203052a)) (q (w 0x23c08881050556 0x2c0cf836505f6 0x1c4c2de86d480bb 0x8a41158a7d031a) (w 0x105c0c6c111020a 0xbec047810d08e2 0x1aea155c05d0016 0x8a411586dd0aaa))) (q (q (w 0x15dc0c686f10dea 0x23c02e82ab0a56 0xd94086811105f6 0x333202ec00b033e) (w 0x174237852b0a7a 0x434005819f06ca 0x23e029809a80bb 0x17602e82b90221)) (q (w 0x21ea086c8bd0135 0xa9403380310022 0x2e3c018c2790552 0x11bc018406788de) (w 0x14643ea418d86ca 0x67e02e87c100ba 0x2d2a154c05d194d 0x11b40a4827516c6)))) (q (q (q (w 0xaac4c5885a8557 0x185a155c22316c2 0x20245dd42b980ba 0x25bc07d42fb9412) (w 0x47c3e440fb8442 0x124c40488df10f6 0x32b46688292823f 0x17ec08f87cf0612)) (q (w 0x7c40d782550bd2 0x1c5436b80f70dee 0xd7c08880fb095a 0x67c0b6800b0552) (w 0x3322243c05d0faa 0x121c398453d80ba 0xbea243c05d0a7a 0x1b5c1cd853b090a))) (q (q (w 0x47c3e7846d0556 0x17942f487f10bf6 0x134c38a81af1572 0x1f540b684870f6e) (w 0xaa40cf86f703e2 0xeb4088805d0016 0x2d043ce411f80ba 0x174c0be419f80ba)) (q (w 0x61c0fc85e502d6 0x82c0db848f027a 0x3ec11287150dee 0x67c08f805d0222) (w 0xaae112854a8553 0xaa602e82a90f81 0xbbc25484bd178d 0xaa439885550e2a)))))) (q (q (q (q (q (w 0x67c1d781110f82 0x67c253805d023e 0x47a154c05d023e 0x8ec06042fb844a) (w 0x113c46140c18e2a 0x2dac37b85e7027a 0x3bc088820b0c2e 0x30402e87b70f9e)) (q (w 0x1742a6824b0b1a 0x2032060c11f033e 0xe1c3d580ef868a 0x17ac3168bd5090f) (w 0xbec37b81af04aa 0x47c0cf820b0572 0x1743db811101ee 0x31e43bd40c18182))) (q (q (w 0x30438a823b1142 0x47c0cf854d0496 0x1f0415485c700ba 0x8ac08f40c180ba) (w 0x44404e810c8553 0x17406086d70552 0x1ffc42984208183 0xebc1af832d0622)) (q (w 0x1534647410d84f2 0x47c0cf80c1021a 0xaa602e824b0016 0x9542f5862d090e) (w 0x185c10586f7035e 0x4142a682fb00aa 0x67c060810d0f6e 0x92c088800b023e)))) (q (q (q (w 0x8ac341405580ba 0x4340bc87b7020a 0x2c08f819f0182 0x17402a87310222) (w 0xaa434086e88573 0x5e402a87310572 0x1edc08283150a6e 0x47c0cf80c1021a)) (q (w 0x15602e81110016 0x331402e811f0f02 0x43402a87150972 0x2c2a6824b0182) (w 0x2e0cf811f00ba 0x2d0444040558722 0x27f434c405d8016 0x2c7c1ce820f041a))) (q (q (w 0x1072060c24b0d6e 0x114c293410d94ea 0x67e2408a328223 0x2eda154c94d0ab5) (w 0xe0c42c42b99316 0x7ec1cec55d05f7 0x129e0f88bb4890f 0xf7c23882c309cd)) (q (w 0x197c075843106e6 0x15742ad852d0a5e 0xb8c19787748a7b 0x155e60587148aab) (w 0x26a2d9c4590dbd 0x8022e3c55d07ba 0x2d8442745d7870a 0x27440f87ac8c2f))))) (q (q (q (q (w 0x23e231cc7270a36 0x136c162464f889e 0x2af45f9855b12d6 0x33d2340c23d0aca) (w 0x3842ae46838962 0x14f23a7c56301c3 0xc5404e856b0b52 0x242c2e3453d8a36)) (q (w 0x6445b545a98f72 0x22cc36c871704de 0x1f442d4851b1462 0x1f5456a8b410a7a) (w 0x18e419f809d0a36 0x9be28a851b0e66 0x3dc29ec07b14b1 0x171e1c083128b53))) (q (q (w 0x139a3a9c23b10e5 0xb120d1c4810346 0x11f41624781847e 0x151c4b5892f0a8a) (w 0x26b444547f98ab6 0x25dc18a83b70a86 0x16a435f480d8ac6 0x15741e4833f101a)) (q (w 0x18e41378a010ac6 0x12c41df85428b53 0xeac46d888a901b 0x1cbc26d880d1356) (w 0x20365288563062a 0x17ac3168c0307d9 0xcfc40681bb04aa 0x4142b1855d0792)))) (q (q (q (w 0x28042d486df0e52 0x1afa406c63904de 0x1ca4082880d0a7a 0x158c2ae83c90b52) (w 0x18e41378a01067e 0xc541378a01113a 0x23cc2a5426f9736 0x14f62b187f8867f)) (q (w 0x1bda17ec2fd07e5 0x1be40fa82250a7a 0x33e428d826f03e2 0x106a137c52304de) (w 0x213a2d4c891096e 0x20843ec463996be 0x314c1378b410a36 0x1512137c26f1682))) (q (q (w 0xeac31c480d8456 0x1bea31cc547125e 0x1fac1264811936e 0x57a126c1bb08b2) (w 0x11c4556408f811e 0x205e2328aac8fd7 0x278446384a10f7d 0xb1425087b49033)) (q (w 0x1fe611587f8903f 0xf82410c5170f6d 0x159443b43818702 0x20964b6842087c3) (w 0x216610582050d7d 0x28da42dc56d14b5 0xbdc0db8b6b0886 0x147425686de90ef))))))) (q (q (q (q (q (q (w 0x1be4573826f0dd6 0x2f842528aba9143 0x158c2a1826f0dd6 0x22842b187f89167) (w 0x1fcc29d48a18dee 0x130a45ec49316d6 0x2d745ee44c385b6 0x12ac5678bce9187)) (q (w 0x23ce17b8adc918f 0x7a47cc2250a79 0xe6c45e401f97c6 0x24a613786ea91ff) (w 0x2c5247fc20b11fd 0x11ac573492b891a 0x1bba498c6f70a5a 0x24c437a88ff14b6))) (q (q (w 0x228435d86f71252 0xc740f049318dba 0x2e8c5de4959825a 0x2586296852f12b2) (w 0x12041ef80e90401 0xe9c4e68a510aba 0x105c4598be1075e 0x24c437c89610dbe)) (q (w 0x1bd220bc6f71252 0x1b7437c86ef11fe 0x158c2b6856b0d76 0x105e45086f7082e) (w 0x2112240c3a9169d 0x147436f48a18ad6 0x1be4494841709a6 0x27b2269c6f915ce)))) (q (q (q (w 0x8a45578547074e 0x12a41d389cc9167 0x158c5b285450a8e 0x1bdc26986eb0452) (w 0x802269c26f082e 0x37405342a98552 0x24a60a0816891ff 0x24c62b0856d07bd)) (q (w 0x21a24b0c59d1779 0x7dc350486983ea 0x6e24b8c8690dc2 0x270c28641b9835e) (w 0x8f44c5c17b12ef 0x35656a80d49333 0x1d0c37f813d0dc1 0x1c542bd86fe9337))) (q (q (w 0x187419849a78016 0x193a4dac345079e 0xb0c260464f8366 0x2c9439f49b98576) (w 0x22e424f8b929393 0xda4524427584ea 0x27861b288fa9397 0xf213ac2750e6d)) (q (w 0xef436049ed8ac6 0x27ce03f80790e7a 0x2c3d0826f0d71 0x2b94685847293eb) (w 0x2a624fec2950ac6 0x27f2500c74715ea 0x1cdc01e85630b3a 0x33a429b8a0109de))))) (q (q (q (q (w 0x2806237890093fb 0x27944de49fd93fa 0x12dc28649bd8dfe 0x139601584e49427) (w 0x95250bcb731441 0x109a515c0ff0416 0x2d043544a378992 0x293e28b800a9487)) (q (w 0x2a53ac5110d6d 0x2b145ca4a7d8a22 0x144c357822503be 0x293c34f8a430016) (w 0x1432544ca7d0d6e 0x144c3574a918942 0x2ab628b869e954f 0x2ace20280e50701))) (q (q (w 0x68255bc64d11e5 0x17cc3074abb884a 0x2b3610b853a8c1f 0x20bc3a14ad98926) (w 0x1d2c28d85190e7a 0x146c4fe874a95bb 0x272c60c49fd986e 0x27f656e89fd0e7a)) (q (w 0x307256ec2230d81 0x2a12570c1e11012 0x2bd457088530652 0xca63a3846b0a62) (w 0x2a1638d851d15e9 0x2bd457483291839 0x16c3a64329950a 0x139609c84e480b7)))) (q (q (q (w 0x75a542c3290a59 0xd2401581410b7e 0x1d1c2388a848b7f 0x7ec0c1820095c3) (w 0xd941b58b068307 0x276622589d895cf 0x21122d3c4a90b4d 0x1d1a422c46b118e)) (q (w 0x24f40b248c791d2 0xac0b2c44b087a 0x1d14585873e927b 0x11ac3a18337118e) (w 0x14bc39b8747150a 0x2c9439b48c795c2 0x1d1402d873f13c2 0x1d341f1858b0b3a))) (q (q (w 0x158c02d4a8589de 0xca44634ae18af2 0xca44e487448653 0x11bc3a0874d0e6e) (w 0x2e4a463c53108c2 0x29244634ae9894a 0x150c25b8ae8918f 0x231e46383af0af2)) (q (w 0x18de266863709e9 0x2cda574c4cf0859 0x1d141e7844d05ee 0x1b02583c329164a) (w 0x80c0eb80790456 0x121418c854a9617 0x2b444ba8b0b160e 0x162c35089b50bba)))))) (q (q (q (q (q (w 0x1cdc194873f09de 0x16c1b2828f0a52 0x295a4bac3e30a9a 0x25d43a184e9094a) (w 0xa3c27785290b16 0xca439f8b250e8a 0x153402d83650e6e 0xb3420a497587c6)) (q (w 0x2a42166c49902fe 0x15f43f284998d06 0x1d3443388e48d07 0x7dc1a5892c936b) (w 0xe7c3eb4a9188b2 0x1bec3d7820b1522 0x26d407b86830fa6 0x1b6c1f1835f075e))) (q (q (w 0xe7e04586b90122 0xe7c38c823b00a1 0x2cb21cfc311075e 0xe7e1d7839f0ace) (w 0x13ea341c3d70589 0x26d60db85270cba 0x1bfa070c56701c1 0xbec10045a78b4e)) (q (w 0x159c055847f0812 0xab421782928157 0x22a418180b3054e 0x21405582c51122) (w 0xd7c2b387e501c2 0xc0c55940ab875e 0x2ce1d7835f1152 0x2cc16284a51845)))) (q (q (q (w 0xe7c05587350fca 0x15e463140b38622 0xc4405587350166 0x144c3eb40ab873e) (w 0x144c21487d68167 0xebc19682790f8a 0x1caa070c35f0156 0x1f921cfc5170a26)) (q (w 0x1434070856707ae 0xebc055832d04e6 0x9cc16240ab86be 0x9ce11a8b4281c3) (w 0x207208ac115115d 0x2bc41e788af0682 0x28543b48aa30fa6 0x1fba214c7ef0496))) (q (q (w 0x11bc513442f8af6 0x92c29784d115ea 0x10a63cd842906d2 0x227a40ec5850fdd) (w 0x232c12f48a988e2 0x161429980b10132 0x25ec56f8c0e8a67 0x45250ac53309fe)) (q (w 0x23d43ca8793079e 0x28543d088e90f32 0x20742c288a90ebe 0xe6c56c41158852) (w 0x4d409d87e68853 0x4ee1948748826b 0x2f23f3c451089a 0x15fc2a2481d81f2))))) (q (q (q (q (w 0x28561a587a691eb 0x1f32513c5130f79 0xb12548c00b09a6 0xef411589c302f6) (w 0x2fd45094ab38622 0x8c14f4b078842 0x15e4458803c9627 0xef45694b1f8af6)) (q (w 0x15bc2ae4ad384f2 0x2cde32c85269653 0x1de6002803f0ef1 0x20c3cc826f0d61) (w 0x81c12a4b438122 0x16943884b4581fe 0x22c0ab85d69697 0x33643b34b4f83c2))) (q (q (w 0x14ec2e087bd090a 0x179c3f885bb0a32 0x1ac40c381f10bca 0x1f1c3e5839b169e) (w 0x2c3e6856b0ac6 0x1b4c0ee820300e2 0x2d3e3e481e11686 0x80c107853d0f95)) (q (w 0xac28485e704aa 0x1ac4379876703e2 0x2c3e6836906ca 0x14bc29684370a4a) (w 0x884388453d81fe 0x2d6e1128d0096b3 0x17540be816b11c5 0x14ec50186750e22)))) (q (q (q (w 0x1f1c09981bb091a 0x20bc2b581e10f7a 0x1bcc10187ef0116 0x1f3468b86d30736) (w 0x2d8e3e585250016 0x1c4428c814d0f79 0x6ec45e853d169e 0x149468b86d30736)) (q (w 0x6bc5ac4b4f83e2 0x2d3c3e3856b0a7a 0x345c3698b630d62 0x80c292800b0f9a) (w 0x1d1229ec6f30f96 0x14f629e8b4f8432 0x2d663e6800b0e89 0x158c52489591779))) (q (q (w 0x8c43a2800b0f9a 0x1e6229ec5250a7a 0x2d3a29ec53d16b6 0x1ecc1b686b104de) (w 0x72c3a249598a7a 0x2d3e2b685870f9a 0x1ecc5a789590a5d 0x216c5ac49598a7a)) (q (w 0x1ecc4ac8799027e 0x14f642b85250a7a 0x78442dc809144d 0x2d3e43d87e892b3) (w 0x256629e89590f91 0x1f2407b8cbd1695 0xc8c4124b4b8a7a 0x10dc5a743238622))))))))) (q (q (q (q (q (q (q (q (w 0x2d3c50a8526969f 0x289c5a585e7102a 0x2d0c36986f310b6 0x256404586b103ea) (w 0x216e3a2853d0f92 0x1e624accbe90a85 0x1f2442d8a158a2a 0x8640d0453d8a7a)) (q (w 0xe54493453d8a7a 0x7060e0825890b7 0x14bc296836f08e5 0x2d0e25282c4944f) (w 0x150a5a5c49312f9 0x5c0214b4f8aca 0x5e15d84810176 0x1fe2021c53d189d))) (q (q (w 0xf843e644818aca 0x12cc40287990072 0x81c10286d30e22 0x14f4396820310fe) (w 0x333c2a243e18496 0x2d6e11583ab077e 0x108a1efc3e307bd 0x1f242b58b5b12aa)) (q (w 0xf8c021800b0f9a 0x3360d08227019a 0x15ac06688ad1a01 0x1f2400587990f9a) (w 0x14743e540cd8086 0x14f4396877f0343 0x2c3e6856b019a 0x33c2066c0430f92)))) (q (q (q (w 0x14f467f44238a7a 0xd6401580bc92ab 0x2f43f786b0817b 0x3fc29e872d0282) (w 0x1d9c21180cd0da6 0x25543cc86f31536 0x1f2400587cd0ad6 0x3361f183e10086)) (q (w 0x3343de88450341 0x1f342b589550f32 0x1cb402187c90016 0x23843a240cd8a7a) (w 0x145c3e440cd819a 0x14f439680cd07c3 0x147439640cd8f7a 0x2d6e3e584238a7a))) (q (q (w 0x255a08cc21d0231 0x70610e825b0382 0x14f439685210199 0x48c25e850c819b) (w 0x5421187cb05de 0x2c7c2a340158032 0x2e0c37941238452 0x14ec33a85dd03ae)) (q (w 0x14f43968411091a 0x1ef40a3832296c7 0x1c406687c716c6 0x1f2c1cd8215000a) (w 0x1cb400a80950246 0x25650b86d30a7a 0x254091c0430f91 0x1d1410d81f8812b))))) (q (q (q (q (w 0x14f439686f303ca 0x54002809502de 0x2140ab88e2802b 0x87c2bd8546812b) (w 0x4144db8a9082df 0x14940b787450872 0x1cb41f0853d0e5a 0x5438880710a7a)) (q (w 0x1cb40d080950d62 0x7ac37940158a7a 0x61c0c88ad6812b 0x14f43a284391522) (w 0x1cb20c8c0cd0f8e 0x256358853d012a 0x2a44191c1bb1571 0x27b221cc0cd0f8e))) (q (q (w 0x14f455f49ed8af6 0x1d1200ac015142f 0x6ec5a24a9182de 0x2d1611a89d09573) (w 0x3e44774b638e22 0xd043d34b7980f2 0x2e162bd852e9703 0x10c3e485190f96)) (q (w 0x14643e54b8b866e 0xf8c5c5803d1492 0x2e2e19b80430f92 0x2e36453887d0079) (w 0x1c8c3cc83390f4d 0x1d9c00a8b8b0f7a 0x1e9a3dec3371702 0x1ef435847a7868a)))) (q (q (q (w 0x210448347a78f4e 0x1fbc4f681a08f7b 0x1e641f1853d0e5a 0x210602187c912aa) (w 0x2a425c0c47d0a19 0x2e2e02187c90016 0x29444488b810a85 0xcb45c587cd0ac6)) (q (w 0x5602187c9002a 0x1e64528c26f1521 0x1f2442086b1002a 0x294435840158086) (w 0x294602187c91082 0x20745c1813916c5 0x14f439688510da6 0xac5eb80950f4e))) (q (q (w 0xd943b388410d62 0x1f2400a8a510f32 0x17ec47947a78086 0x10e40dd87cd0bd2) (w 0x116c3d387450016 0x25435880cd0f8e 0xd943b38bd71082 0x1f2400a8a510f32)) (q (w 0x2d6200ac6f30086 0x1f2400a857b0ac6 0x281200acb5b0086 0xef450644398466) (w 0x1e9e00a853d0e5a 0x1e12502c4230f96 0x54262892f0952 0x1c4409184230f96)))))) (q (q (q (q (q (w 0x1cb450286d30422 0x1b4a3c2c2030a7a 0x9bc1038799077a 0x14f439687850e8a) (w 0x1e1621187cb002a 0x28362118b330f95 0x6442978ae70ecd 0xb1450680430f92)) (q (w 0x25543cc83b9074e 0x1e1450286d300f2 0x14f439684230f96 0x8d459d4191802a) (w 0x1f242bd81a08847 0x145c0c8853d0e5a 0x6823c2c53d0e5a 0x149400587cd0ac6))) (q (q (w 0x48c0c8853d0e5a 0x2afa091c7850e8a 0x14f41f189ed0fde 0x1e163d386d28323) (w 0x1c444b2837d0589 0x14f439687850422 0x28523c2c0150406 0x6443e487850772)) (q (w 0x64609186b1002a 0x45c10986230e21 0x21fc3e582150da6 0x1ac429e872d0322) (w 0x1fe436941918246 0x92c3de803d01fe 0xcdc0c88015070e 0x2cfc38881b30ece)))) (q (q (q (w 0x14b4297836f08e6 0x1f2409186b113da 0x3343e383e30086 0x2c412d40158de6) (w 0x14bc00a8745043e 0x10c3e483e313da 0x165200ac1230d62 0x682021c4371202)) (q (w 0x5629e872d002a 0x252066c5690ab9 0x150a00ac0151082 0x4fc3cc40959686) (w 0x9bc52d87988247 0x15e4598813f8e8a 0x64635880150f66 0x1ecc2c3856d16b1))) (q (q (w 0x1ac2109c525002a 0x543d98213027e 0x48c0c88d00827f 0xf8409f80150f66) (w 0x2fa2091c53d0e5a 0x84c00a87b317be 0x4fc24c8472827f 0x2e443e680ab0fca)) (q (w 0x1ecc3e4800b0426 0x1cb450b8517002a 0x22414040ab8a7a 0x6463f98ad8827f) (w 0x14f439680ab0341 0x48c09285508157 0x2d6c00a87b30b02 0x1cc200ac0ab0e8a))))) (q (q (q (q (w 0x48e28e80ab989a 0x2392092c48d09e5 0x53460a41a18ad2 0xa0624f85048427) (w 0x11d21f0c59d0029 0x119400a4475884a 0x117e22f801488cb 0x13aa149c4250525)) (q (w 0x137400a4499884a 0x10d621a8014893f 0x57a26ec42509cd 0x119c00a415f884a) (w 0x118e231801488cf 0x52234c4690029 0x1094239446188c2 0x136626c801488e7))) (q (q (w 0x52270c4e10029 0x10c400a44e389c6 0x56e0ad80148863 0x52219c4330029) (w 0x217400a415d82ba 0x13ae46f801489cf 0x5229ec4250fd1 0x267400a45518ca2)) (q (w 0x16764d180148b2b 0x52311c9c50029 0x26ec00a465191aa 0x17e02f80148d63) (w 0x52369cac10029 0x223400a46f39556 0x1cb64fd80148e23 0x523a2ca670029)))) (q (q (q (w 0x13a400a4767921a 0x19a6334801489d3 0x520abc42502ad 0x2d5400a47859306) (w 0x1e9e43080148f33 0x523d9ca790029 0x109463647c7912a 0x1f2e21288988f93)) (q (w 0x523e6cc510029 0x246400a47e599a2 0xe8e1d180148fd3 0x523f9c8d70029) (w 0x109404747f9902e 0x205e63a8014811f 0x68a00ac8e90029 0x109451341a3884a))) (q (q (w 0x10e21280429083 0x10962c2852909d1 0x37e1e980df07d9 0x107a1e9c2111771) (w 0x257c4f5485d88c2 0xb6c09f486185b6 0x341c0c28256827f 0x2240c2c47f1466)) (q (w 0xc1c1b4818490ff 0x6163e8887f065a 0x12fe14282d9097d 0x11fc25f88610309) (w 0x12f451941858e8e 0xc444f544bf88fe 0x61623f8185097e 0x4563e781150d65))))))) (q (q (q (q (q (q (w 0x616614818503f1 0x96c12c810f0385 0x38c0348058897f 0x1a612c825b033a) (w 0x29a430c1c70009 0x291c310487f945a 0x7ac377488d924a 0x1ed46048a9a912b)) (q (w 0x168449448998f76 0xf4c01584550bb2 0x1c343b187b1035e 0x1ed44598899108a) (w 0x134c3bf86cf00f2 0x1fbc356852503ce 0x23ec1f748998f76 0x1684522876306ca))) (q (q (w 0x1e409c83d30bb2 0x12a45d943ef83ce 0x22ce1148aaf1162 0x2b4444c83ef082d) (w 0x1fbc35685250e82 0x22cc386877f0d9e 0x87c24343ef8f76 0x242c3dd877f07de)) (q (w 0x6cc61e43ef8f72 0x112c2ec85a102d2 0x7ac09c83d30056 0x1e8a20bc0790dde) (w 0x1ec444a86ef0b7e 0x105e03c8211082e 0x75c2ec85a10bb5 0x118456745a18286)))) (q (q (q (w 0x16843d884a509ce 0x105c44a86ef0056 0x8443f786ad00f2 0x108c38688510d9e) (w 0x1d8c292800b0e82 0x16fe2528ccc882f 0x1e40f5802b0b41 0x1ec437787ef0d5a)) (q (w 0x1d8c20b8543094a 0x1c343678211076a 0x2c3a0842310a2 0x2ecc0b744178a4a) (w 0x14940058741082e 0x1ee41f7800b12fe 0xfbe4108c2d0a4a 0x201220bc4a50a85))) (q (q (w 0x15fc49f45a18456 0xfbc62087288bb3 0x24bc1d3881e8bb7 0x1eec4ef8bf30a8a) (w 0x248a40fc7b50f72 0x1b3c4d488218416 0x1b3c4d48cbc912b 0x141128ac49133)) (q (w 0x1e5413786ad010e 0x1ca43dc85130f62 0x12ac3b348b387de 0x186c68b88948ecf) (w 0x89440f8459013a 0x15343dc83ef0e52 0x1ab230dc6ef1166 0x22cc112861b123a))))) (q (q (q (q (w 0x186e3dc83ef0e52 0x1d8c40fc45d11cd 0x151440a858d197e 0x2ecc44c84a50bce) (w 0x1ca41128c8f077a 0x7cc29287b907de 0x1ab428987b10dde 0xe43ca824b007a)) (q (w 0x1c3201cc61b0f76 0x1ca43dc8039096a 0x19bc5ca44b587de 0x1ee401c870d096a) (w 0xe645983ef0e52 0x2e541188ac5164d 0x1d043dc83ef0e52 0x1d0411881df0072))) (q (q (w 0x1ee41f787290072 0x142ed8cd28073 0xfbc3948231158a 0xb0c18944b58f72) (w 0xe601c8b2a8bb7 0x186e12c810f1195 0x8c40ee83c71069 0x1edc0b787b8878f)) (q (w 0xc9c0ef48958072 0xfbc39487b90462 0x22661b98895912a 0x2264148889509f9) (w 0xe43db87b90af6 0x1edc3dc857b0a5e 0x1fbc17c42918072 0x15ec14884b50f62)))) (q (q (q (w 0xa4601c87b70f72 0x2c3db88f90f75 0x1ee41f787290072 0x95201cc2910e82) (w 0x1b3c4d485e7041e 0x1d8c0158d170a12 0x1ed42228293031a 0x7c44508b710072)) (q (w 0x2a843a0809d0dde 0x124c31b42918de6 0x11ac37787b50366 0x1c343dd8039086e) (w 0x1d8c14585310c86 0x1eec00587410de6 0x63414887a30a4a 0xa4604e86f30526))) (q (q (w 0xbe63da86370f75 0x341c04d862f04bd 0xbe42b7896102b2 0x1ed438684930366) (w 0x1bbc01c88e10c86 0x345c4d4887e82b3 0x112c0ac874103e2 0xcdc04e86ef0056)) (q (w 0x1e8c1b287630516 0x202442341598522 0x5641f7c46105f3 0xac0b141598522) (w 0x1ec428c80388523 0x1fda0acc159096b 0x6044a644fd8432 0x7e412c855b025e)))))) (q (q (q (q (q (w 0x146c01c418183ba 0x5660ac87950c87 0x1ab461a88070969 0x52433344b582b2) (w 0x22c09681e08ccf 0x1ab432187950d9f 0xe20acc4b502b2 0x11a429844b58a3a)) (q (w 0x197e32f84dc8c87 0x1942356c12d02a5 0x14443db46ef8242 0xe425a872902b2) (w 0x56610c82588073 0xb1c136860f05fd 0xbfe2b7825e84db 0x12d63d98b670de5))) (q (q (w 0x12fa307c3491515 0x231c5a444bf8436 0x1d243bf89750e1b 0x1d3402d803d0a2e) (w 0xd1452c405b8072 0x3e41e78ad10d42 0x1cfc02d86c100f2 0xe43a6803d0d42)) (q (w 0x1ca64e4873680b7 0x1d0a3a0c05b16d9 0xca402d8741150a 0x16e28b80390e92) (w 0x21bc36d877f18fd 0x1bec3e281410376 0x2a6c1b287d311f6 0x1b6a3a0c00b0fae)))) (q (q (q (w 0x80c10387891086 0x1f4c24288768ec7 0xef438c88db0a86 0x2c40847959502) (w 0x213a3d1c079020a 0xee41d3832511a2 0xc9665088db08d6 0x1ef43d8c1bb0df5)) (q (w 0x1c6425c8543070e 0x1b6c19287d30f46 0x2c3eb81050f2a 0x1f143b18c3306b2) (w 0x24843a0876f0a42 0xf44fa86b9039e 0xe402d85170016 0x1dce09c87728e83))) (q (q (w 0x1ec23cac5190f89 0x34a427d47a38016 0x9541c385e90bf6 0x41457c87a30f7a) (w 0xe417b86b906b2 0x1f642bb87d30886 0x2a723d1c00b0fae 0x1ebc138828b1182)) (q (w 0x133c1bb86050be6 0x13e453f84950916 0x17ec316852109f6 0x179c2f485eb0bf2) (w 0x6dc5b587bd000e 0x1f4c17b84430f46 0xd6428e87d90aee 0x1a5c0e789210f1e))))) (q (q (q (q (w 0x27d418a87d70eb2 0x145c00586b9020a 0x1d0401c805b007a 0x16fc5098ccc8f47) (w 0x13bc2c58c230f63 0x27d43d1876f0e82 0x16c00587d7007a 0x164c3e947b58a2e)) (q (w 0x1dbc01e89f50f6a 0x16c00587d70f46 0x12a430b47a38a2e 0x2be436d85a1047e) (w 0x8141038789047f 0x1d043d182030412 0x16c4fa800b0fae 0x1d8a30bc517007a))) (q (q (w 0x8141038789047e 0x2c3eb82030412 0x145c01e805b13ea 0x13a423e841a847f) (w 0xa141478741886a 0x308c2bb87b108c2 0x185c01e89f50f32 0x16c00587d90fae)) (q (w 0x50448847638a2e 0x1bec3e281bb0056 0x14ac27387d3086e 0x150a2a8c1050aa2) (w 0x118427484a5159e 0x154427785210f8a 0x1f4a274c7450ede 0x1d1414784e90f0a)))) (q (q (q (w 0x73c49087d90ec6 0xf44fa80390d72 0x145c02d800b0fae 0x147401ec23f0c2e) (w 0x8fe57b879a80b7 0x13a617182e7084d 0x1c24381856b1535 0x1dc22a8c7150e26)) (q (w 0x158c02d461784de 0x1fbc35247458af6 0x1b1c07f87388ec7 0x276c1c388ad02de) (w 0x1d1417282e107d2 0x145c3c3878b07c6 0x185417285548d8f 0x1ce22aac6c70c4a))) (q (q (w 0xebc3c3800b02de 0x15e45f089588d8f 0x14843be4745875e 0x1b1c3c787450f13) (w 0x1e1c3c585550072 0x250c14e45558a2e 0xb8c170802b0896 0x1d1637386c785ca)) (q (w 0x1dc23b1c6c70ec5 0x1dd22aac5550a46 0x1e8e2aa8039068a 0x1e1c3c4c46f0f11) (w 0x1a943d185350a2e 0xcdc28b87870f16 0x2c39c45358aaa 0x1e2c67485348f47)))))))) (q (q (q (q (q (q (q (w 0x2e323d8c5170f0e 0x1e2c29a87b10f12 0x155419b85170f0e 0xe41a087748a6b) (w 0x1e2629a875b0aaa 0x1ec628b8cc70f0d 0x1ec43b8833b0ee9 0x14d43ad85550f16)) (q (w 0xd243ba433b8f12 0x14d43ad833b0d4a 0x1e8c3c7433b8aaa 0x14d63c3856d0b0e) (w 0xcea2aac7450eb5 0x15bc44f433b8a3a 0x1e3c2b787388e8b 0x19f44ed89cf020a))) (q (q (w 0xe430a88010c4a 0xf229ac5250a6a 0x2b94489852d0af2 0x1e2628c877c807b) (w 0x1dd23d1c51b0ee1 0xe23d8c771154a 0x14d4197436b86d6 0x1ed60dd89dc8a6b)) (q (w 0x16a311c4b70c45 0x236202dc5650afa 0xd7c01c47b789b2 0x16062c0803886bf) (w 0xe22b6c56d0071 0xd8401c45798af2 0x15d62ba803886c3 0xe22c3c5870071)))) (q (q (q (w 0x15f401c45678ace 0xdb61b680388afb 0xe21d7c3af0071 0x160c01c436386c6) (w 0x16262c480388b07 0xe21fec3fd0071 0xedc01c43f587ea 0xec61d88038876f)) (q (w 0xe2181c3030071 0xfe401c43b38766 0xf6e1ed803887f3 0xe21eec3dd0071) (w 0xfec01c43f787ee 0xc26184803887f7 0xe21ffc3ff0071 0xe9401c44018802))) (q (q (w 0x44e0898038874b 0xe2093c1270071 0x101401c440f881e 0xe62048038880b) (w 0xc32185c3e30615 0xf8c2c7430d87c6 0x16361f1858c8813 0xf021b9c3e306e5)) (q (w 0xf8c1e143c187c6 0xf161f183c48787 0xdd2094c3e30251 0xf8c2c5437587c6) (w 0x48e29b812287c7 0x101a02dc57f00b5 0x15dc422440786ce 0xf629b803c8b17))))) (q (q (q (q (w 0x2ba2253c20d094d 0x7ac53b458f888a 0x1eee2b183e08f73 0xc920c0c56f0301) (w 0x7c419143258b16 0x162e10688bc8647 0x266200fc2bb003d 0x79455c42bb877a)) (q (w 0x5e1d48016900f 0x26f21d4c56f07c1 0x15bc212481183d6 0x2f60f580bc884b) (w 0xb8c3ba83431005 0x92c4eb82e505ce 0xebc2a348038b02 0x211e289877c908b))) (q (q (w 0x8c42a28877894a 0x2256401833b0e42 0x151c49783a50589 0xcec3908231112a) (w 0x14543b848999006 0x225416283a7113f 0x8c44018547125e 0x244a401c33b0e42)) (q (w 0x200e401878708d2 0x229c35283650c2d 0x2c234878f1202 0x185e40187390f0e) (w 0x1b9a401c2251089 0x145430b489583e6 0x229e04987989143 0x22843b887e5108d)))) (q (q (q (w 0xcec39046178c2e 0x6ec37346178c2e 0xcec41d87209143 0x22f62bd83e09167) (w 0xacc02388b30ea1 0xad40228049055e 0x1ec246ac5131183 0xb9417182e106c2)) (q (w 0x69c40947b1866e 0x1a940158a11163a 0x1ec428f87710fde 0x1b9c19b84370f06) (w 0x15ec2978913002a 0x1e1c00587390462 0xb9417182e111aa 0x185c3ad833b0e42))) (q (q (w 0x12843c147b19182 0x205447586e69027 0x275c45089dd0c9a 0x15943c184570ace) (w 0x185c3ad87b10f1e 0xe9c43b82c49143 0x228449785450a8e 0xfac4094877913e)) (q (w 0xef435282c50d86 0xb8c48e83af074e 0x124023804505ca 0x1c8415a82b3055e) (w 0x1d421f5c3870676 0xfac3b8851f07c2 0x22c42b185450dce 0x124023804516ca)))))) (q (q (q (q (q (w 0x1d6c15a82b3055e 0xfae3d8878f0c2e 0x8941f588770f0d 0x2ad21f5c33b0e42) (w 0x111c27446178c2a 0xb9455a444787d6 0x1b0e1f58775068e 0x1b0c30c85b1088d)) (q (w 0x1b0e27483ea888f 0x1ec61f584490dcd 0xb941718a610d85 0x1e0c0dc8a729027) (w 0x1ce407087050942 0x6842a1832d0476 0x1a941d788450116 0xcdc19e834b0ee2))) (q (q (w 0x1c8417382e305c2 0x3862b383eb0676 0x1c1617282e31431 0x1d6c3d880e11025) (w 0x3861ed8775088e 0x1dc40d0826f0e71 0xdb41b083f50d4a 0x1e1c297833b0e42)) (q (w 0x96a070c56701c2 0x1ce4118854707f6 0x1c843c3800b0af2 0x686070878f0676) (w 0xfee19d82250e41 0x6841fd8845113d 0x204e3828b36888f 0x1a940458723108d)))) (q (q (q (w 0x204c1a3834b0eb6 0x11043b88347912a 0x27541fe87390396 0x684223858107f2) (w 0xcec39080e10f1e 0x1c82070c77507d6 0x1a920d0c33b068e 0xcdc1b1881303ea)) (q (w 0xfac4ea84410342 0xfec42241a1875e 0x1ec436141a18342 0xcf419786190b62) (w 0xb9417181a10ee2 0x15e42ae878e8343 0x6860d087870016 0x72e39c85810a5d))) (q (q (w 0x72c19b836b0aa9 0xdb429741cb87d6 0x16040e586a5067b 0x1dd407081a10e72) (w 0x72c44c87868397 0x1dd407081a10e72 0xfac22286e681c3 0x6845d387828343)) (q (w 0x68646a8787086e 0xb941718339065d 0x23545d387868397 0x1b9c1a08762868f) (w 0x1dc41a384710eb6 0x13a431e86090396 0x68407083eb0eea 0xd1e46a87870aee))))) (q (q (q (q (w 0x2c9439c887d0eb5 0xfac572878f0016 0x23543c380e10eea 0x23921fcc3470f06) (w 0x1ce41f4857b070e 0xb84572878f0016 0x1e1c19d872105ca 0xd14382862511aa)) (q (w 0x1dd407083f90d4a 0xfee1b28b8487f3 0x72c3b888d50f0e 0x684274863d0c12) (w 0x3863ba83eb01c2 0x11cc07087b50e71 0xfe41a387830dce 0x22cc27487ed0c92))) (q (q (w 0x1012070c3eb0342 0x2c5a01cc03900d6 0xb9c17182e1091a 0x22e2035c0e10f16) (w 0xd8429741a188c6 0x72c28887868397 0x1e2a1a3c0e10f16 0xfe607083eb8a22)) (q (w 0x1e3a1fec1f711ed 0x161c2b68739023e 0xd1c1f580e10f0e 0xa3c02f411f81c2) (w 0xfae0fb881e868f 0x164c21b806b0f05 0xfe43c383650a62 0xfe43c383650c86)))) (q (q (q (w 0x111e149818c80d7 0x27403580670ea1 0xabc0248047008a 0x1e1c1b282b50566) (w 0x20bc3c4404587f2 0x3843c580450d4a 0x2a7a022c33b0e42 0x20c421b8945161a)) (q (w 0xb8c17083690116 0x1e1c19d872105ca 0x1d6c3ba834107f2 0x492023c11f008a) (w 0x17e43c1877d0c9a 0x1b1c14e846508c2 0xb8421b86e70056 0x3843c582e705c6))) (q (q (w 0x1dd41a083f90f0e 0x1a9408f80450eb6 0x14d42964049808e 0x1e1c02386a50092) (w 0x1d6c3ba834107f2 0xb94171811f008a 0x116070878b0f46 0x1bfa023cc5507d9)) (q (w 0x1c5a024c69d04de 0x186c12d40678a36 0x3861e789c680d7 0x6cc09c8a5f07a5) (w 0x297c0eb411f83d6 0x14c31741258366 0xabe2bd8ae0853b 0x922159c1b31111))))))) (q (q (q (w 0x1142cc4249808a 0xb860228604856b 0x166a171c0450b5d 0x11430542e5808a) (w 0xcee02285ee85cf 0x16421fcc0450b2d 0x1144264465808a 0xe26022838889d3)) (q (w 0x3d2123c045048d 0x11454a40f5808a 0x4d602281348a6b 0x10d2022c0451365) (w 0xebc04a4555898e 0x3dc65e409597c2 0xb862f982e08b23 0xa022cbc441123d))) (q (q (w 0x2634310428189b2 0x199c00245999326 0x166e417846b010e 0x16be3e285191215) (w 0xcb41338cd703c1 0x247404583690a7e 0x192c319851f0f42 0x123c2d783e30ff6)) (q (w 0x1dbc12587d3089a 0x15dc63f45af8f8a 0x16be3e285af0bdf 0x28bc3d7459b8b36) (w 0xe5465486250c2a 0xd345e486db01fe 0x20bc3d0824b07c6 0x6058fa6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(3,217897094172643672122158424069),(5,8523808833),(10,140754200436838),(11,66196547783647646604042388),(13,136897721180225),(15,8892384613399527071949),(16,196819561537543),(24,70126147119328882098487448),(28,9445732885817342435424),(30,139104932921397),(33,1121480427438940263),(34,277330608654923735874344075280),(35,13909281932424078098464),(36,864785696656367660),(37,136353669947512),(40,1139531666635063469),(42,138553766961217),(43,14020088508100255383581),(44,11678236816),(45,141304224686133),(46,125358553686081),(47,1148550411500175462),(48,76473192162264420699242548),(49,88520887705732),(51,138550008520748),(52,17181450428),(53,1153054008711544985),(54,77380144857966264442298513),(59,693273020434064477219677478917),(62,1121466134257213464),(67,125906229338245),(70,103366241001621),(71,10872881255),(74,9445872502353728020576),(80,2072757),(82,138555109965944),(84,77380587593322185016901684),(85,138555109572660),(86,125908645486745),(89,139654620758117),(94,1967574488935790530401647559155737),(96,9298190421031528144920),(99,1116958682648092697),(100,62871706564247692854304901),(101,138554572144693),(102,140204712902849),(103,119857371897885),(106,8117288054694446530700),(107,812120101421584147896101838865),(108,9482743415871583944800),(111,115465402853035462873514015),(112,14093884491596093464663),(115,14631313578),(119,106390158035981836828803097),(121,6641399885817031630873),(122,15089873537195483340806),(125,14295670957),(126,106389051217823866460577821),(129,84628386437721898168295441),(132,95668317429913),(134,8707908163812768448712),(136,13872496534515737886761),(137,106113677910112),(138,72542670160583735942561816),(140,106114684526745),(142,3416373),(143,279796513730261465448019337236),(145,16644472957),(146,18776826204932734907985017010993176596),(147,106113677795424),(148,7084274890716363227233),(154,2150158270166174178968100162125830),(155,119988322805682997972582406),(157,105561170247744),(159,8744729585569586421893),(171,1400935),(172,140750441849008),(173,1335398),(174,1433702),(175,11678269543),(178,255046176679795868403218284552),(179,109958746939495),(182,9150616453602135777341),(183,139104932823233),(185,1153060609002283092),(189,1139536613564973213),(192,1148554807130685621),(193,11879686298),(194,8855504625602877325376),(195,96718234826097956214775833),(197,9445854494003203473511),(198,9187509990133503410328),(199,111225344864155832655814697),(200,11843372707403534802973),(201,11678195856),(203,221503636490463051304178511962529654795622759914405894),(207,16040427691),(208,1062975420436652134),(209,131957435752551),(213,136354744402040),(214,13577312601638340780073),(216,6936691930377474965644),(220,131945757810733),(222,2109620682314967801158933888106504),(224,140753663172765),(225,106114751766686),(227,7969952794534355280005),(229,140754200207456),(232,69952732866675862573834055676009324552),(233,17248616520),(234,17181941941),(236,8744788135111843749940),(244,98964167204921),(247,136351521906713),(255,16980025497),(265,1058471819668267181),(287,8855392024066247000113),(291,2361466993502127783942),(292,4648863258642112184326),(294,299615644908385864837321130025),(295,217897094172621150275730874376),(297,96716463925153882595205152),(304,106115490029725),(306,1612349146718330947),(310,29017319088586640263872516),(311,5704785945),(312,11953940565911115702276),(313,1139547611097211053),(314,72846340952473034549690432),(317,8117540287063193190533),(320,77380144844453266335596646),(321,69218567076679453313663109),(323,8855504633850288898220),(326,179226167279687),(327,1638599),(328,89464347903039054343864345),(329,1630311),(334,131953275011231),(336,633898146676459638310772990149),(340,1153061703883440282),(341,139104060407989),(343,9482766001495859527733),(345,36574175336290705454956569),(346,1783450743219552262),(347,307042983687591156904517713964),(348,846776247359127709),(349,1139536614101786781),(351,89464680084048368416170025),(352,99517413433497),(354,15705260236),(356,12986944728738331992096),(358,7221280614359363798183568682098724),(360,103366241001625),(367,60452932380617276169920564),(368,1463728159052103746),(369,1765436344710070278),(370,1841997538375368710),(371,1837526928123854914),(372,14020088508101597700156),(373,812122821726079750340384202820),(374,299615645240548861401681559581),(375,139104060407981),(378,500914421643819640010762882085025894088710),(380,1044961022195703989),(381,14966554779),(382,106389641527147773028466705),(383,1148554807130587296),(384,12396716465226405969936),(385,114912724066400),(387,136355548995696),(388,132505178546272),(389,1080978823225868385),(390,941364485729419361),(391,1080978823225868432),(395,954846693886558237),(401,96718234970215894344867865),(402,77380587629366377950388350),(404,136902083477568),(410,99516809420933),(413,1769972933713297474),(414,140754199715936),(415,76472675581359015945543828),(419,1148550411500191846),(423,954846692007223385),(424,136904567333065),(425,1785012995462407628983313457422344),(426,1724948483855409253),(431,119311307448416),(432,136903762026592),(433,119311307055200),(437,136903761928288),(438,136903761535072),(440,16644472917),(441,977397680794959969),(442,1117012018827821153),(448,17047478430),(450,1736859),(452,15053020599040051159106),(456,16913301625),(462,140754602393755),(463,15302295673),(465,132506990714982),(466,139103053766752),(468,1148554809546645606),(470,138555109572728),(471,139103053717600),(472,121510330343520),(473,139103053652064),(474,140754200207561),(475,139103053258848),(477,118761551405213),(480,9298154428528259072097),(481,8154442781860312612961),(482,9298154428527721807969),(483,1139536063003795628),(486,106390158035981287140098077),(489,93089354384378223936118804),(490,138552693006420),(491,140754603057387),(492,14757827656764711682078),(493,140202699612256),(494,140202699120736),(495,122610177523809),(496,140754200338534),(497,9482770506746634436705),(501,1693419985244069913),(503,9187509992333331832934),(506,122610379333728),(507,122610379268192),(508,1806001730732261442),(509,1139547609218228417),(510,693282995252812038763859615764),(511,141302076940384),(512,141301808111712),(513,8449599696438547390597),(514,9445732885817342951520),(515,990909029500002437),(516,9482761497348356440161),(517,1026924081281597605),(518,217897094172657182920839208968),(519,9445723876418527690848),(523,1153060608600219868),(529,1153060608599924909),(530,77682671442750254937022566),(532,14020088508101597437981),(533,202867278151783),(535,1139547609218162841),(536,16040927334),(537,16040648806),(538,130857454583910),(540,140750441783453),(542,1612345298226176073),(547,9187509990133503033447),(559,132506789388390),(560,136904835899494),(561,128108474212454),(562,1751958535203815490),(563,132506789159014),(564,136904835670118),(569,1080992018976014439),(570,1117024664621219943),(576,140204713058461),(579,140754602655900),(580,1967574490447206126897557441552392),(587,1080989263283986477),(588,1144046262787883111),(589,1116976274834137129),(591,140203907735654),(593,140754468831425),(595,96718677692073662367473689),(598,125908377051293),(602,628948804444712786571788755046),(605,815220256393371672),(607,140750441783449),(609,9298240007368016109740),(610,139104932954305),(613,1153060608600219836),(616,136904768659657),(617,9408379945285042110489),(619,15053110678730052517934),(620,132507192090726),(622,1080995317913337959),(624,140203773485158),(625,140203772993638),(626,14622988718104872805160619947348664340),(627,1153058409174204518),(628,262470491963644309505084358662),(629,1031441426146426982),(630,139100368904340),(632,38387453349228757064810544),(638,14295769269),(639,140203907686577),(641,38387564200851428122222677),(643,9335025395927688126617),(644,15532626915214236131336),(645,58491224708153871964872293743751528480),(646,15705219276),(647,76473302901284455144849452),(665,1121528813937238169),(666,2576128490155725788161253572739078),(670,109959283810407),(679,1153060607392129205),(680,77075367220887499546624044),(681,128658230124741),(682,127556637286502),(683,9150652539580336504876),(691,141304359002208),(694,141304358969440),(696,1157562001888378944),(698,141304358510688),(700,141304224751712),(702,141304224686176),(704,141304224292960),(705,141303956250720),(707,141303955857504),(708,141303418986592),(709,309519165554831899202223972377),(710,9482770504547611181153),(711,13208377720163478659113),(712,96718529973994889230393369),(713,136905372639433),(714,70619943362112396920043567895135461424),(715,299615645461932303884944121881),(716,2292152467645739126044641764605977),(717,42706601713196734665586507858343108653),(718,1121526064956604518),(719,2535556245424471101235251376267289),(720,139104060350621),(721,3547417),(722,15369412781),(723,9335119974268372779052),(724,1153060608398893261),(725,9924726655810712150020),(726,3481929),(727,42706601713192805656672760313525313581),(728,3481959),(729,810714460964331572),(730,117110136406173),(733,3449113),(734,19647000126294062669209625),(735,9335174026812234309833),(736,693275741144415467583658205204),(737,3416349),(738,26599578080273429224914952),(739,1827028),(741,3449129),(742,2531625),(744,3547433),(745,3416365),(746,3547437),(747,1736874),(748,1139543211641512129),(749,1925332),(750,3547445),(751,12953493668),(752,36574175444402937182748704),(758,3547457),(759,9482770505097433563237),(760,9335106465120168443968),(761,3252549),(764,3449161),(765,3481969),(766,3514697),(768,2292174757820739162940198795452420),(769,109961364316249),(770,349852481051936247643246006985975415775297),(771,732891937394506636878170759173),(772,3514711),(774,76473007690322831681683508),(775,812122821726034709945124069384),(777,125355869315116),(778,3383639),(779,15237474527328661594185),(784,99136086609449551411879961),(785,1139536613565079654),(787,1139527266105262232),(790,3514721),(792,1121522215592468644),(793,3416421),(794,3481957),(795,38387564223371075929030704),(796,77380624540866722103795838),(797,111225344837136434384470061),(801,136903694819430),(802,136905372795073),(803,10921215642752933822505),(807,10920981453923043090473),(808,10268835942),(811,140204444623077),(814,3088753),(815,9445881515601706172519),(820,75264081834669508272357478),(822,3121505),(823,139100369035427),(827,38387564232380474274332752),(828,4169459615997977485360),(832,1148557009375109277),(833,1153061708245975244),(838,732897075956465328004574511129),(851,1139539363417989148),(854,98967590576260),(856,124830150736473897598386263),(868,9298212976966775767068),(871,117110136397977),(873,140204713058406),(884,9150580424255361155100),(887,106113677860966),(889,136904567357542),(899,12617949347),(902,76473745542068633042681909),(904,140754603090022),(913,8449599696438547783828),(916,60453375102475045199159360),(918,1139543212245418086),(925,9187509993982599438484),(928,76775645027645354099114086),(930,9408961001455925862553),(935,140204713123992),(937,1153060608197173421),(942,16980279477),(947,1139543212245155942),(953,2109531549120834391797466124255240),(955,139102516584610),(956,66498779238551853452230813),(957,9335169522662314254456),(959,140754468642973),(960,1139539363216335005),(962,139104932995174),(966,1135012669683114037),(968,1044961021390069893),(970,139653278580861),(972,1081446),(979,76473450452709699896279142),(985,628948804444712786571789123686),(987,77380587593334282597826662),(988,84628386370166254490329113),(989,1148557009912373350),(990,18777313062001057206856291759597944864),(995,9335083936124767674470),(996,1117002665797935145),(997,72542928577138602074185756),(998,77380587593330982720700518),(1005,1085495068914786505),(1006,83571004678233),(1007,106389051204313617468227613),(1008,106389641527145573267013661),(1009,1153060608667033781),(1010,1031441426146566246),(1011,864748859594186816),(1012,1153058408301666406),(1013,140204444623049),(1014,3383655),(1015,140754200207513),(1016,3416445),(1017,1085496718383431782),(1018,1085495068914524333),(1019,14295728309),(1020,140204444622950),(1021,111225344823623436009480237),(1022,38387564223370525569056809),(1023,9335169524312118607992),(1024,3449175),(1025,1153060607123431520),(1026,1139540462392541341),(1027,96718234970215893875105821),(1028,15369412773),(1029,96716463916146683407474713),(1030,140754468831389),(1031,1148557007496159389),(1032,6004068663643959567901621242634265),(1034,3449209),(1035,136902687793254),(1036,1139541012483276900),(1037,96717644530288697490612249),(1038,1967611627137079826317532117278728),(1040,2454451367926048846935792969555993),(1041,3383679),(1042,1031444174590025892),(1043,139102516584601),(1044,314470926117851349313292787760),(1045,136902620020788),(1046,15369412756),(1047,125908377051289),(1048,136904768659609),(1049,1117009262330716247),(1050,139101174407316),(1051,1139527816666587289),(1052,16980025508),(1053,16980418741),(1054,3121521),(1055,1062975420436349077),(1056,9445854494003203088487),(1057,1153060607123488925),(1058,1153060607123488864),(1060,136902620913736),(1061,72542928649196196112113708),(1063,1144042962843959422),(1064,1153060607123529885),(1065,1351829),(1066,12617949349),(1067,1540277),(1068,810733699196231725),(1069,106389051190801168848887833),(1070,1121522214451314790),(1071,3137889),(1072,7969952795634336735377),(1073,9482581286284998475860),(1074,9482437169997410730036),(1075,1157564200911634496),(1076,83571004416057),(1077,977391630326628436),(1078,1139547610493419713),(1079,2398315446753187569689),(1080,136904567357641),(1081,1153060608197230765),(1082,3023145),(1084,139101174407332),(1085,1044961021927170212),(1087,26599578080273429694717960),(1088,125358553636948),(1089,140204713033921),(1090,1157540016085541020),(1091,299612924825291730821897912352),(1093,15302557876),(1094,279803768724151307705702940697),(1095,1135006073687121981),(1096,140754468577477),(1097,140754467790941),(1099,846776247359135892),(1101,125356405858356),(1102,16644735156),(1105,138552692867125),(1106,16913170485),(1107,117110136283238),(1108,1153058409979388057),(1109,1153058409979510985),(1110,140754468700317),(1111,1720444883154165822),(1112,1148557009912299708),(1114,1148557008569901229),(1115,111225861386506744800010320),(1116,1062977070777934025),(1117,12617900205),(1118,1139547610291904614),(1119,11611119760),(1121,77380587624862777249071224),(1122,131403519107230),(1123,76473745600617078876274752),(1124,9335169526511678734456),(1125,132504104607902),(1126,140754468700353),(1127,815235655193796648),(1128,1085496718383685828),(1129,15369347237),(1133,1153060609002873052),(1134,140754603090155),(1136,136905372770497),(1137,14295580828),(1138,1153060607593291957),(1141,13872496532315708071977),(1142,1044961021121560709),(1143,36573843362457419803467796),(1144,8117540287060777386132),(1145,911201249574843660123815616560),(1146,1139543212715155644),(1148,140204713124021),(1150,106115020202148),(1151,84628054283738580041015304),(1153,299612924825381800613811298329),(1154,2292130184724847454198364400459796),(1155,106389641527147773028802592),(1156,2695489),(1157,1157562001888608352),(1159,1031427680908976276),(1160,2109531549120834369277268628602888),(1161,139104932921537),(1162,2454429082889721525773491677560861),(1163,140754200109209),(1165,117110606307485),(1166,117110606307481),(1167,299615645498825792032363225113),(1169,2454451367926048846944040179204121),(1170,106389641527147772021833753),(1171,106389051208817216625811481),(1173,309519165702428374188352053273),(1174,2454429080168789858892987496734752),(1175,140754468577468),(1176,9482775008696860360862),(1177,139102986403949),(1178,1053937981860364442),(1179,217897094172657182921040535560),(1180,732894659137843769623208861704),(1181,1144042962508415102),(1182,255046176679795868403218284569),(1183,1153060609002799309),(1184,279805582297415733728967704644),(1187,279805582186735269287180181572),(1188,140204712665276),(1189,12618009845614873600070),(1190,131403183644834),(1191,10957874945921974403120),(1192,1139543212245557449),(1193,111225344855152483302449200),(1195,106114550341789),(1197,900786453511741480),(1198,11400556242703296569380),(1199,14832853180),(1201,8892375604548790034605),(1202,15772123309),(1203,15772000413),(1204,83571004350517),(1205,140754602926299),(1206,130307497607341),(1207,12617883811),(1208,105563317805113),(1209,117110136414357),(1211,9335083946572275876028),(1212,1080989263015518249),(1213,1148550409084076192),(1214,111225344855152482161369129),(1216,17181958239),(1218,695756458033213471552994615304),(1219,103366241132707),(1220,97020134343202075430125576),(1221,9335083946572275744925),(1223,1157564209166270528),(1224,742796666782169733297973993489),(1225,732894658104826098746225098777),(1226,2576128492272046993798200480104454),(1227,12138426005651678633992),(1229,1026926279699988517),(1231,2576128492272047016320048250077190),(1232,139104060407869),(1234,3023201),(1235,9482765959158958063660),(1237,1053962173263806516),(1238,9335119980317432512564),(1239,15975348772983265370120),(1240,1153060608667246805),(1242,2454451369135565065962815947735085),(1243,2398315445104255696916),(1244,1080994217999425708),(1247,1053962173263904832),(1248,911201249574843656273914101801),(1249,1139539913710731452),(1251,1720444884228038750),(1253,1148557009912242329),(1254,128657491853352),(1256,1139536614571606189),(1257,1157564200911765568),(1260,89464311009555305441075225),(1264,1153058409174180041),(1265,84628054292737532555853841),(1266,864785694038827049),(1267,2454429082889721525773491677560857),(1268,9335119953372283437108),(1271,869298635421351964),(1272,1053962173800874068),(1273,76472712416232191306178581),(1274,1144030863786180673),(1275,227055057428550),(1276,792333613122143732613196783641),(1278,1121501872479477824),(1279,12617949337),(1280,136904567234713),(1281,12148121765),(1283,9187527986383426224180),(1284,1062977070777671843),(1285,140204444549313),(1287,138553766936629),(1293,106115020071060),(1294,1720444884026662999),(1295,108208306736950136923742278),(1296,117108861280405),(1297,2892057),(1298,14056927951404959334448),(1300,136905372664001),(1301,96717644530285398955761693),(1304,1482909),(1306,3023169),(1307,13208377722364784074822),(1308,96718751479049958212435999),(1309,1860043276791914521),(1310,2454429082889684632285344258457629),(1311,812120101089506725772176728089),(1312,2454429082889168123451280391012381),(1313,954846692409614360),(1314,89464679944441726964629529),(1315,2892105),(1316,140204713124056),(1317,12987503176741796053024),(1318,2048741269480695399245617052254233),(1319,8523358261),(1321,12618036868861838139465),(1322,1153060609002873020),(1323,1062977070777966805),(1326,139652943790241),(1329,38387453524891685003911241),(1330,1544791303815503942),(1332,1153060607526346940),(1333,111225344864159682825420845),(1334,111225344864155832655675433),(1335,1153058409174081689),(1336,4103816276642727498769136426713362124610478121),(1338,138548666638360),(1341,3800484196079154946121),(1342,8523849793),(1343,106389641527148872540430368),(1345,117110136406169),(1347,29319956398876567586078726),(1348,83571407069208),(1349,812122821726039217393512292360),(1350,106390084249006641569308697),(1351,111225861386506744732852297),(1353,11611119748),(1355,15302557817),(1356,140754200436965),(1357,1153058409979486409),(1358,2150175607069896720337866078683142),(1359,29319919527920164951162950),(1360,140204444418241),(1361,1148554808472903833),(1363,125354527105048),(1364,96717644530287598515855377),(1366,98966248038424),(1367,140754468831405),(1368,959366238043398301),(1369,139103590588573),(1370,12618036868861905264713),(1371,1039947013660523208713324535856),(1373,1540199),(1374,1139543210634739869),(1377,106390158108042179981795401),(1378,125906699329699),(1379,693275741144415467583859531796),(1380,96718677764131257546350633),(1381,13221798050),(1382,14020088505352482824221),(1384,105563317280821),(1385,9335083942723179487385),(1386,1269912),(1387,84628386370172851560062996),(1388,14020088508101261893661),(1389,15906726042),(1390,864795044451188764),(1391,140203907358895),(1393,140754603090095),(1394,140204713124072),(1397,9482747966750479515712),(1398,125356406186036),(1399,15302295677),(1400,1157562000948772928),(1401,37782916796574630708518941),(1402,1157562001754292288),(1404,9482747944760381505580),(1405,15705014444),(1406,14228103254),(1407,9482747982143776850032),(1408,3088713),(1409,16980025498),(1410,12147990681),(1411,1139536614101909668),(1412,1720444883556638767),(1413,6247608613620005392018080983711769),(1415,12147007509),(1416,1392792),(1417,99136972084698533870510148),(1418,309519165960682791220285775897),(1420,9298280537564161998873),(1421,1153060608666935469),(1422,2109610787560398836092710112460808),(1423,9482766001496397414553),(1424,12618144956902162473030),(1425,106389051208817216156344337),(1426,4685981958111478079561),(1428,140204444467393),(1430,140754468700341),(1431,1540248),(1432,16980123800),(1433,16980123673),(1434,11843206042877214007316),(1436,812122821726079750339444654148),(1438,9335174018563144925248),(1439,140754468774061),(1440,8523522113),(1442,1139536614571647149),(1443,1139543212245393589),(1444,125357210992693),(1445,111225787599528249327460393),(1446,1053962173263740972),(1447,1148557009375559900),(1448,1351812),(1449,1085497817693896828),(1451,1144051209113960601),(1454,1153060609002922172),(1455,15906726076),(1456,14698381469),(1458,1148557009912176828),(1459,136903761911961),(1460,1080989268317118505),(1461,792315780876008606474164346905),(1463,125351909728329),(1465,11611168925),(1466,1080962870977921073),(1467,9187451440589568508040),(1468,299612925157436704740874625049),(1469,864790092622274601),(1470,1117018066141388884),(1471,116561118437440),(1474,139104932790465),(1475,125358553669716),(1476,15302557821),(1479,136904768659655),(1481,1053959424484835392),(1482,117110136389781),(1483,959370086870974626),(1484,9482747966750614061140),(1486,1031427680908845205),(1487,13614165531548442763272),(1488,1153027620096680089),(1490,76473192162263870943240276),(1491,139104932995304),(1492,15975276715388153569288),(1493,959366236700909608),(1494,117110941851805),(1495,139652204839013),(1496,12147916861),(1497,139103926198485),(1504,138553767657596),(1505,9335169524312118567032),(1506,105565196886080),(1508,139100368904345),(1509,36574175403855696256901152),(1510,18777454972011057539135551994618650632),(1511,1148557009375502556),(1512,1080973869852729385),(1513,129757741613093),(1516,1117002666804453401),(1517,1139543212782600410),(1520,1153060608197435597),(1522,8117540287063193305236),(1523,1026930674324283433),(1525,9372085528807870210174),(1526,16979828890),(1527,139104127590613),(1528,139100904914988),(1530,1139539913710534820),(1531,12618036870511575359561),(1532,11806208970289970487328),(1533,103915996545068),(1534,990887036314656916),(1535,139104396091610),(1536,1116976278055755800),(1538,89070979195029),(1539,1139536612960870563),(1542,9150670558377631498360),(1543,106114550341785),(1544,1062975419295572101),(1545,1062975420436422789),(1549,1144013822228414508),(1550,125357211492416),(1553,139653278580789),(1554,9372067513858262024277),(1555,16912130088),(1557,103915996520488),(1559,9335137999113988702248),(1560,139653278580821),(1561,139654889193525),(1564,14227513384),(1565,954862637006626948),(1567,139103590645933),(1568,99516675203221),(1569,138553767657556),(1571,14228553849),(1572,139650057355385),(1574,16912908409),(1577,139650057355349),(1578,3088737),(1579,139100904849436),(1580,93089686439286747905204244),(1581,139652205281406),(1583,105565196853312),(1584,9445872504553489268901),(1585,139654620758069),(1586,138552693194873),(1587,16913170553),(1589,96718529974003135836135456),(1592,139654889193593),(1597,1139543212245459108),(1598,15704875053),(1599,139654889193573),(1602,2454429082889721525771291916050461),(1603,136351521972281),(1604,7379400247656378327068),(1605,76776124651994073097543806),(1606,12080586792),(1608,103366241132697),(1609,138551350992960),(1611,136354743648309),(1612,138550545391668),(1613,977365239832690772),(1614,1157562000948764736),(1615,8006589573652508475420),(1617,140754468872365),(1618,139654620758101),(1621,98964167467097),(1623,72542928685224993131077684),(1624,138552693170260),(1625,138548935073820),(1626,103915996545064),(1628,1085493418573504676),(1630,96718529973994889230417949),(1631,1085497267938042057),(1632,1860056472676532327),(1633,138555109572732),(1636,16913465397),(1637,9335106469518751998149),(1638,1121526064957006025),(1642,125906699329689),(1645,1139531665762648237),(1646,4685981958110806974537),(1648,130304745758765),(1649,140754468831413),(1660,98960409042969),(1665,12148121753),(1666,9298212967625222496380),(1667,1319064),(1673,125354527137816),(1675,14295670941),(1676,584377824689805289691714724002),(1679,1121522215592468589),(1681,1139541013222301900),(1682,1153060608197492949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e84297851b1215 0x1812305c36d105e 0x2b4297853108d6 0x1c62302c76f0c16) (w 0x12d41f0814d0b36 0x20bc04386050cd2 0x47e03c811e8b37 0x4e40f581b30b31)) (q (w 0x18161be884e8b33 0x213a305c34b0f5d 0x201425984a1002e 0x8f404881e3157a) (w 0x1cd428a87a10fa6 0x1cd200bc7d70a2e 0x12ac28b85450462 0x186e3a687d313a6))) (q (q (w 0x162317c21916bd 0x86448e415d82ba 0x1c9402d8b3e8ccf 0x73c35646698f8e) (w 0x2b2a334c66918f6 0x9f433487251412 0x1e7c2558c7b0836 0x11643cd84370a22)) (q (w 0x14945be845d0ebe 0xe944f846698892 0x16a42be88db0f6e 0xc24288879f0afa) (w 0x15f43e646a588be 0xb12352c6a51962 0x2202356c3a50766 0xdac14746a58d4a)))) (q (q (q (w 0xe9446e89f08d87 0x16409382fe8d8f 0xbfe59483dd1196 0x25a1eec4ff12f5) (w 0x640ac88cb021e 0x7740e0825b03be 0x25e39285850432 0x23843cb814102c9)) (q (w 0x1e4c015809703d6 0x14b204bc75f0d52 0x161404b815988e2 0x2c429740978dd6) (w 0x25c2c286e784be 0x1c1404c88ca8e0b 0x25e2c28015012e 0x33520b9c1730d95))) (q (q (w 0x87c5ae47058432 0xe84232861e8e43 0x14b421b85088743 0x7ec15c839c8a13) (w 0xae6110896f0442 0x162023c0470a4d 0x1baa093c113024e 0x29f439e439d83e6)) (q (w 0x1ce6289800a8c3f 0x1723a8c37d0a8d 0xae615c87a10b4a 0x96c12c80e30385) (w 0x70e15c873d0442 0x10d215cc2f715e5 0xb0c1e145a5851e 0x8941ea44c18982))))) (q (q (q (q (w 0x3a607483de87ab 0x1b2a243c0bf090d 0x2c3d084871462 0xf56440879707aa) (w 0x102a0c0c2190301 0xf5439e85df0432 0xecc2a143d58386 0x5ce10581728817)) (q (w 0xd3e04e834f13cd 0x1aa243c7110f41 0xa8420d475b8462 0x17e24f805f08be) (w 0x117c288852d0f39 0x543ce42a187aa 0x19a41a7476383ee 0x6bc02f89f50d4a))) (q (q (w 0x295439e87cd0406 0xa843cf84ab168e 0x70c38486eb0ec6 0xf5202fc09d07aa) (w 0x17e02f86a90e0a 0x121a150c4ab1961 0x17c3b3879f0c3e 0x17e1ea880907aa)) (q (w 0x1cf400582a107a9 0x338c30f879e869f 0x38c465434f869e 0x38e10c825b04b2) (w 0x8f42a2434f869e 0x57c02f44878956 0x1e842ad84df1412 0x245202fc3d5069e)))) (q (q (q (w 0x2904363461f9066 0x1e840b984870d96 0x11b43af8437069e 0x6bc235879d073a) (w 0x1cf41ea805f0dd6 0x32c40e1870901c6 0xf5402f846b0f3a 0x1b2c52083b28d4b)) (q (w 0x5cc5e784870d4a 0xe740d785110f3e 0x11b43ce86eb0ebe 0x1c2402f843708d6) (w 0xd3c3d083d50386 0xf5415080e30e7a 0x17c54c879c80bf 0x2b4297405f87aa))) (q (q (w 0xc61d40ad87aa 0x2b440481e1011e 0x1e741ea852d08c2 0x2b65ce8a1a811f) (w 0x8c466a4173845e 0xd3e288808e8543 0x150c2a2823d0785 0xb0c1a7879f094a)) (q (w 0x1e4a1cec3d5057a 0x1cf436581f30c3e 0x14941018231047a 0x11640e187090366) (w 0x23c02f879b0dd6 0x24bc1be89f08387 0x32c41ce81c30a8e 0x129467141c3811e)))))) (q (q (q (q (q (w 0xf5459683a513e2 0x32c40e18b2d0766 0xdfc58141c3811e 0x24bc2a284a513e2) (w 0xd3c3cf823111ca 0x9b427d434f87aa 0x9b62fd8635082a 0x75a1bfc3af0a85)) (q (w 0x2b32006c00f001a 0x14543d0400f872a 0xe7610f874c83af 0xf5645683ab1915) (w 0x2032243c4a10a85 0x5a1eac3d50942 0x5e27783d50aee 0x7c4015820b126d))) (q (q (w 0x4141ac86fb035e 0x2ec412786fa87ab 0x4141ea86db0122 0x1bec0d7802b06b2) (w 0x84c195890e849f 0x12e411d854b17d6 0x8e455887788427 0x1ae416086da8657)) (q (w 0xcaa160c10501fe 0x27d407b86db0762 0x14941608d030d72 0x309448940ed81da) (w 0xb063ec83b50f42 0x2972195c5850029 0xebc20784050622 0xe0401c43d586c2)))) (q (q (q (w 0x150c16a830f009a 0x2ebc1b083af07aa 0xe63ec82951216 0x1e8412785af0d71) (w 0x104411d87190a3e 0x148439a898f052a 0x174452286b8849f 0x4f43d08655123a)) (q (w 0x195216ac51f0ff6 0x7c41ac802b1752 0x2b5c5878a44861f 0x29321c0c5a30ba2) (w 0xe042ff829f0826 0xd640f8830f09f6 0x113448e86b90056 0x1c6407681bb05ee))) (q (q (w 0x27d2076c73505aa 0xb5438c80ed1922 0x1494290824f0e6a 0x3b62bb87d3131e) (w 0x1bea127c5290079 0x14042a140ed81da 0x15e41ea80390a56 0xe61b087d9075e)) (q (w 0x3b63ec80ed1215 0xf6216ac4690e89 0x16c651438187f2 0xf66255854a87ab) (w 0xfe63e8823d0e5d 0x128c2a384a11765 0x1aa435984138afe 0x27a447a4501843e))))) (q (q (q (q (w 0x257c40c452b8e5e 0x15de10f85470946 0x157230fc21915b9 0xefc19f463587b6) (w 0x11d40ad433f858a 0x1a964698420877f 0x1b6a363c37b07bd 0x146c3e147458f96)) (q (w 0x1dc629087348ec7 0x14ba3bacb410f25 0x1df61b687798ada 0x306a2cdca010b35) (w 0x34444245af8b5e 0x14565840716ee 0x92c09680af06d2 0x22c0f085af123a))) (q (q (w 0x2d42057c59b0fde 0x16bc05780b5005e 0x22c3f7836903c2 0x166c618402f8b36) (w 0x3294017c02f0f42 0x1f143f2876e815f 0x346229845d0892 0x28f41b183af11e1)) (q (w 0x8ec36d8719035e 0x34428887d91792 0x78410187af0d9e 0x2bc3d0808b123a) (w 0x1bec01787d703e6 0x34602d88c2815f 0x101e2ba812704bd 0x161438c800b0dfd)))) (q (q (q (w 0xdac3f4459b8ad6 0x1b3e290870e8b5f 0xce619c83cf0d61 0x16142b7884b0e31) (w 0x80c48e888e8f07 0x1e2628e86fc8f0f 0x2be22cdc59b0e29 0x1e2e38a8717134e)) (q (w 0xa2c4a0478f8a32 0x1e223d1c2670682 0x1e2c3c7870f105e 0x1a7438a87ef0d3a) (w 0x1e3c03387088f1f 0x1ed629687148f63 0x1f1e38a833d0d39 0x2c8454c8a650e1d))) (q (q (w 0x1c0c385828b1096 0x8c429186fc8fd3 0x3d41c447fb9292 0x1fec37f83e907e2) (w 0x163c51b8269153a 0x16c43128b3901ae 0x1a2430c86150b5a 0xccc17b828b0e02)) (q (w 0x1c3a1c4c28b0e26 0xe2454c86898a3e 0x10dc19b87e90e32 0x14bc1b787030a5a) (w 0x8c44a443898e16 0xe241f086888e03 0x1e3c384869d0dba 0xe263e387150f62))))))) (q (q (q (q (q (q (w 0x5bc26282db0981 0x1a2628d87088983 0xe261c4878b0f1e 0x1c6434ec3610ef1) (w 0x1bfc024800b0e12 0x1de61c4809d0e2a 0x13fe4bd84ff0a59 0x1bf23c7c5870a59)) (q (w 0xd8434447b181c6 0x161c29747c78e2a 0x1f1c38a87790fd3 0x143e252850e8f8f) (w 0x1de43e38b310e2d 0x21e23bcc389013a 0xe223e3c23118c2 0x128414347fb9666))) (q (q (w 0x15141d3850f169a 0x1c5438c88b116ca 0xe2404e80490e12 0x1e2c3fd86ff0016) (w 0x143e29b8bfb0a6e 0xc8a406c28b10fd 0x195432685ed03a2 0x4144f2845b11e6)) (q (w 0x1b3a0e8c3590056 0x1de40e88713064a 0x1c6404e80490e12 0x14dc3c5800b0e2a) (w 0xe243fd86ff0dba 0x1b3a0e8c50f0dfa 0x1bf40e8870313c2 0x1fec02487090a1e)))) (q (q (q (w 0x27438a85370f16 0xed438141d18712 0xe2438a826f0e12 0x1c54284864c864b) (w 0x14261c486dd03e2 0x142422d81bb11e5 0x1b740dd83250056 0x1de41c4800b0e32)) (q (w 0x74428e8716864b 0x27bc48d45098dfa 0x249407c850f8d7a 0x1c240e787790712) (w 0x1b3e19286ff0a12 0x1c24367839b0a1d 0x73c0e887170ef2 0xc9628483250dfe))) (q (q (w 0x17e454583e10c25 0x1c5c19286290e16 0x1de417b835903a2 0xc9638a83890056) (w 0xc94033c1d100cd 0xed438443258dba 0xc94381871500ce 0xe240f5893c864b)) (q (w 0xc9438980150282 0x143e381870b0e2a 0x1c541928a9b0e25 0xc9454c87128d9f) (w 0x1b3c287870f0e2a 0xc9438987b10dba 0x1b3e015880c8a1f 0x7c438c8551002a))))) (q (q (q (q (w 0x143c37f800b020a 0xd1438a83250e26 0x1c243bc83890e16 0xdcc29740158dba) (w 0x1de438a87b508e2 0x5418a83250e26 0x184a00ac389013a 0x1c5c192c4d108de)) (q (w 0x1de2287c71503a2 0x154600a87150f06 0x1b74133845b147d 0x17e42a884610836) (w 0x2c543878629090a 0xd6417b892b124a 0xe6c07c850f0e06 0x1c5c3bc83890d7a))) (q (q (w 0x542cd871303a2 0x143e38a80670e12 0x56c23e8d190b39 0x1bcc5c78425086a) (w 0x543bc878308c2 0x143c3098bad0e2a 0x74438b80670e12 0x1c5c0338709064a)) (q (w 0x1c5a033c71503a2 0x1c0a192c1d10a32 0x1c54492853b1a3e 0x1c2408281d10e2e) (w 0x17943f8809d0092 0x1b7419185eb0c5a 0x19c37f87790712 0x1c3c00a859b0e26)))) (q (q (q (w 0x345c3c44015864a 0x1c2400a839b0d7a 0xe2404e80670092 0x560e887170ef2) (w 0x5410187f70a11 0x560e887170d12 0x52024c3650c85 0x144400a40678a2a)) (q (w 0x4b43bb41d18e2e 0x1012192c8390e12 0xebc1af857d0612 0x2e5a184c3c9079e) (w 0xd7c5f2438997e2 0xc940e84405875e 0x24d2033c6fd00ce 0x74604d8ad500a6))) (q (q (w 0x5600a851700cd 0x2112033c0eb07bd 0x37c12343258b02 0x142640485de81bf) (w 0x236a287c21900d1 0x159c5f0455180b6 0x184e27085608b37 0x2fc2314c08b0659)) (q (w 0xbf22a8c54b0aa2 0xe0c0744107820e 0xbf6118832481d3 0x36a1c1c39b124d) (w 0xb6416e832d0802 0x20141de80911726 0x15e43a48c5f1086 0x144c3a142d99086)))))) (q (q (q (q (q (w 0x15e43a482d91386 0xb661de83251086 0xb760bd89c3137d 0x2d22200c5170e91) (w 0xb761de831105ba 0x1c6a344c1430829 0x1f0216ec91b05ba 0x148428b83bd1316)) (q (w 0x1af616e83bd02de 0x1cba36ec3bd12ed 0x15fc2a346fd975a 0x1bf637e86ff877a) (w 0x1cac36f813d0565 0x264a381c69f0e62 0x1c2e2478709929e 0x1bf637e8bad0e05))) (q (q (w 0x1bf4381c17b0db9 0x1bf616e86bd002a 0x10d2387c57b10a1 0x1cd4657847d08ee) (w 0xc4441b833f100a 0x21408b86ff101e 0x1bf43818295051e 0xb6416e86bd0e1e)) (q (w 0x25a435a42d98456 0x1aa216ec1cf03de 0x7b40fb872505a2 0x17ec31d41ed846e) (w 0x2e84354433f8f2e 0x2bac1a7872503d6 0x14dc37581ed0f3a 0xcfa0f6c73d046e)))) (q (q (q (w 0x149c354866119aa 0xd5c15981b305ee 0x4cc3ce879b17a2 0x7742bd857f0b02) (w 0xcfe11b82950386 0xeda23bc6eb113a 0x6cc22d816f12a6 0x25c3cd8797091e)) (q (w 0xccc3c9463b802a 0x18cc49c8689052e 0x195432586150ba2 0x1e5c247863b0c92) (w 0x6cc22d833f0e4a 0xa5e00a80970f36 0x151c0bd84cb1749 0xa5c19b8b8482f7))) (q (q (w 0x14dc23b8aeb02f6 0x1bac0f6873d046e 0x22720f6c2d9002a 0x1cf42bd8237015a) (w 0x15ec289879c852f 0xa5e39e82970f2e 0x1e5c1a785210e49 0x1cf414b823702f6)) (q (w 0xa1e1438804852f 0xa5a16cc2bd15f5 0x15fc143433f9a2e 0xd3e16c82970dba) (w 0x1b7414b82d9050d 0xcfc1a7871b00b6 0xa5c3bf82d9052e 0xefc002405b8456))))) (q (q (q (q (w 0x10742108279050a 0x89462f42879012 0x1b6036830c852f 0xb661f9837707e1) (w 0x98e13182e104e1 0xb862a384230d4d 0x2186c2350029 0x22aa000c2e70256)) (q (w 0xd5450e412b8b0a 0x161c39a84cd0e4e 0x11bc395852f0ade 0x1cbc38f8531140e) (w 0x22aa095c71f0256 0x2abc00a42e78ad6 0xd3e28c8732867f 0x2c39a852f0ac6))) (q (q (w 0x4ae292812b0e36 0x1c7c09588710e55 0x219400580ec8257 0x3b639985250ac6) (w 0x15ac38d800b0e69 0x3b21aac5250b0a 0x1cac095852f15de 0x1cac28c80ec877f)) (q (w 0x86c00a44778256 0x18ee076852e8437 0x18ec344c3611115 0xdb41df463b8822) (w 0x1af60e587248d4f 0x150c25e81bd0029 0x1cd45b283b90406 0x23ca36ec5250016)))) (q (q (q (w 0x4143978b75061e 0x26aa187c6df08aa 0x1b7418886fd91ba 0x1154399810519f2) (w 0x176236ec0ed0056 0xc4437e86ff8772 0x1ccc07686dd0e36 0x3b428f872481db)) (q (w 0xda444540ed8dbe 0x1caa36ec411077e 0x158c36ec6dd1532 0x71400a46fd8e66) (w 0x1c3e137869e838b 0x15ac36e47138e4a 0x33e408286ce8dbb 0x1a7c137872506c2))) (q (q (w 0x1b3e39383370dba 0x1b761b288a90e25 0x1b7438f86cf0dbd 0x2bb2367c7f90ad6) (w 0xbfa36ec56b1532 0x1bf434f8adf01da 0x1c6c3f5871f0dba 0x15ac54c872b0d9e)) (q (w 0x3b42b5852e81db 0xbd429c832281db 0xf441e585ed0c9a 0x2c7444685ff0bf2) (w 0xac22d828b1516 0xbd608282f706b2 0x1cbc38e868b0e4e 0x4ac36f80ed16ea)))))))) (q (q (q (q (q (q (q (w 0x158c2b687330de6 0xbfe38d852f08ee 0x10d42638b9f031d 0x158c39982f50a73) (w 0x33e438e868b0a52 0xd84147872716ea 0xac076872f08b6 0x1c9417f83650e3e)) (q (w 0xbd638d86df04de 0x14e622d84610a71 0x14e454585f9156d 0xbdc17a830f0e56) (w 0xa3c38f845b0056 0xcdc1b083650e4e 0x1c9436f8b7505fe 0x1cbc38d826f19f2))) (q (q (w 0x118421a42f581da 0x3b44e0872e85ff 0x1c9a187c2f50ade 0x17e431086cf8516) (w 0x3b4397830f0c9a 0x2bb436ec2f50752 0x5409e81628dfb 0x1c4e01588b1046a)) (q (w 0xee42ad84e11355 0x1bf43998713074e 0x17e414f826b0e4a 0x15bc32a864d0ba2) (w 0x116c17a82f7066e 0x1cac01580ed0e5e 0x2a2c393426b8dba 0xc3c326826b0bf2)))) (q (q (q (w 0x1cbc17b83370056 0x156a135c6df01da 0x15bc0c5430f8ade 0x3b420882f5052a) (w 0xc3e18782f48317 0x8ce119895704b9 0x12341c189a509e5 0x151c5b2806089e7)) (q (w 0x1afc2798733046a 0x138428f87250466 0x5418784c709c6 0x11340c586df0366) (w 0x1cbc17b83370ade 0x9ac0d382f501da 0x223436783a880c3 0x22d439980f90736))) (q (q (w 0x9ac36f81b3002a 0x1cbc030872b05ea 0x10e435f406181da 0x1b7c0d9801500c2) (w 0x15bc076872f04d6 0xb0c32f406185ea 0x15bc59480eb07be 0xbd4076830f0317)) (q (w 0x281c50582f48467 0x1a24030c0610466 0x1ccc4d685428467 0x2ca41fa83db0a36) (w 0x1841b087250466 0xbd2030c2f50ade 0x222a030c0611542 0x8ce030869f1546))))) (q (q (q (q (w 0xbdc4a383c90199 0x1fb450f8a52819b 0xf0a11ac28b0c2a 0xb0c2658417046e) (w 0x1824529426b857a 0x654245863d153a 0x131c26e84f7084e 0x35c2ad828b05ee)) (q (w 0x1a2c11a85f70c92 0x1cbc0d9828b0e3a 0x54066826904d6 0x1b7c5518725116a) (w 0xcdc076872f0086 0x280438f852f06da 0x1a7c11983e10e4e 0x2a7a066c56f00c2))) (q (q (w 0x1ccc1c981959302 0xdb417b8337019a 0x1c94076872f0a5e 0x280438f828b1546) (w 0x1a7c11983e10e4e 0xb8a066c56f00c2 0x8ce19d858f01ae 0x1cbc17b828b0329)) (q (w 0x6563998393069a 0xbdc312864914e1 0x3b40ca8726846b 0x6543f78724832b) (w 0x4aa0cac0610d3e 0x254a134c71f06de 0x8d632482351126 0xa2c36f8b7513ee)))) (q (q (q (w 0xcdc1b68727032a 0x9a422180cd0e36 0x3b439780610d3e 0x139c1df41958a5e) (w 0xda41f0888a84d7 0x1a7c0ca826b84d6 0x28dc119419580c2 0x192432687ed0bf2)) (q (w 0x291c06b42338886 0x6b42648a9d1646 0x110c17b8233031e 0x6b61e583d10516) (w 0xb8e0ca85631931 0x1c941b486f3077d 0xbd6030869f05c6 0xa640ec82670d49))) (q (q (w 0x19343c385f90622 0x1c6c24889530a76 0xbdc2b18733019a 0x1cbc13481950ada) (w 0x1a7c1b483bf01da 0x1c9c14581ad00c2 0x1a2c338862b07d2 0xbdc066871b0e3a)) (q (w 0x1cbc22181950ada 0x1a7c36f826901da 0x6b439341d980c2 0x3b4397871d0d16) (w 0x6542b680cd0e36 0x18434f86df04d2 0xcb41338946835b 0xe1c1cd86bf010a)))))) (q (q (q (q (q (w 0x6b454f430f85ee 0x7642fd89530922 0x15b417b85630e66 0x3b43978443032a) (w 0x1a7c134828b0e4a 0x2d2c00a41ad80c2 0xc3c1e8823316e6 0x110c17b871d0d16)) (q (w 0x1afc1c583970516 0xe1c20180050736 0x6542b685630e66 0xefc36f80ed0e5e) (w 0x9a4171872506d2 0xbd439380610d3e 0x7645ba81ac83b3 0x3b417182f50e4e))) (q (q (w 0x1c9a066c0cd0e36 0x1a7c13480cd0682 0x1860ca856d00c2 0x1c92066c4710c89) (w 0x4ac38f83650a36 0x11c4281872e81db 0x1c9c1b5852d140e 0x4ac38f83650e4a)) (q (w 0x1cd400580ed10ca 0x2192076c52500c2 0x2c29681958a36 0x1c9403087350a4a) (w 0x1cac237812b06ca 0x28a076c71f01da 0x3e403d885b1446 0x12342aa867680f7)))) (q (q (q (w 0x18439a80ed05ee 0x6b623e84348257 0x1d04395844d0255 0x4ae27780ed00c2) (w 0x4aa0ecc6f308ed 0xa3c0ec85290636 0xf3c076829505be 0x149400588650e4e)) (q (w 0xd3a095c0610e6a 0xf84395809d1662 0x3b414a82df0256 0x18439a800b0e36) (w 0xbdc03d412b8a4a 0x1cd407980ed06b2 0x1ee095872500c2 0x4ac392819500d1))) (q (q (w 0x1c6c03d86bf043a 0x149403087350016 0x1ec135869e80f7 0x1c9425a889a81e7) (w 0xa5407981d906d2 0x1ec34f84ef01da 0x18439a8caf00c2 0x1ee27780ed052a)) (q (w 0x52079c5870679 0x3374076412b9822 0x1af403087350e4e 0x2c38d807b0b0e) (w 0x65629280610e6a 0x1ec3958aef0c75 0x161c0ca83e101da 0x1cd4005871b00f6))))) (q (q (q (q (w 0x1c6a03dc52500c2 0x18439a800b11c2 0x65603d872f0a4a 0x7661458a651641) (w 0xefc1b487270e4a 0x65439580ed0d4e 0x10f2119c0610e6a 0x65439586190b62)) (q (w 0x1cd41e78ab501da 0x1a7c076835900c2 0x226a076c7270466 0xd5407686bd032a) (w 0x1cbc195807b0e5e 0x1cd4005871b00f6 0x1c9a03dc52500c2 0x3b603d87310696))) (q (q (w 0x3761e880dd07e1 0x1a820cac1bb0f79 0x134c34d423393fa 0x7c4082819484d3) (w 0x20f429d419586b2 0x20aa135c4931696 0xbdc38542e38a3a 0xbd609e84550366)) (q (w 0x14c2187c8e10fa1 0x2c9423087410636 0xa54147830f09de 0x20a214ac7ad0a9a) (w 0x11bc0d987c3091e 0x14c4321858715ea 0x92c3b683650a5e 0xbd4187c7ad0df2)))) (q (q (q (w 0x2c57a874b0b0e 0xc3a19dc6f90a4a 0x1494005874b052a 0x161c19d87c3052b) (w 0xcee292800b0e96 0xbd43e881650655 0xac14a87c3027a 0xcec0e587ad061e)) (q (w 0x1be4292800b0e96 0xa563fa801482cb 0x52187c26f0d5d 0x116c36a40fb81f6) (w 0x116c359433b8d8a 0xb6c162434f8d46 0x5216dc7230622 0x2c3a14147828e))) (q (q (w 0x2c19443558f8a 0x25c3cd43978fa6 0x236c66587cc877f 0x31040ed43cb8e5a) (w 0x1efc2bf857687a3 0x10e62228cc0882f 0x1cc221ec3b9169d 0x1b7a226c07b03d2)) (q (w 0x22744a8871f08ba 0x11c603d8731073e 0x1ccc23885b30e5d 0x149c03d87310a22) (w 0x11c6226807b0e62 0x318a23bc3af0a95 0xd04355448d86ca 0x12be25780148923))))))) (q (q (q (q (q (q (w 0x142a114c2290029 0x52279c3870a7e 0x19bc00a44f793a2 0x14a62be88da8a17) (w 0x2c2928bef050d 0xebc39c86af0a52 0x30fc00a45299486 0x14a4527869e8aab)) (q (w 0x23b2294c00b14ea 0x63a231c15108c6 0x522bbc8eb0cba 0x12142498421029a) (w 0xb141d985d8829b 0x9540d384f28767 0x199433185ed0c5a 0x15f446e41a78406))) (q (q (w 0x24fc16244f38d5a 0x15742be84f307b6 0x15f427984870afa 0x13ce2bc852e890f) (w 0x16ce2a384cb0d59 0xd842ecc51f0d51 0x87c2d94609970a 0x18262bc86090d5e)) (q (w 0x1a84544874f0d71 0x1ad2304c6090c77 0x1aa231ec6090a2e 0x18f434f46438a2a) (w 0x1ae429486a08c7b 0x1ad2322c5670b02 0x1a8411885b3154e 0x191431e86090a52)))) (q (q (q (w 0x151c1eb86ac8a53 0x191429486b90a8a 0x1aba1ebc63d044a 0x145428986a912a2) (w 0x179c40a88eb0d46 0x14a61eb81af1456 0x14a400a84b31635 0x1ae42b286810d32)) (q (w 0x345c32145299512 0x1f7448a45b38d32 0x14a435981bb0416 0x624155460987ae) (w 0x540e783891766 0x544b2896f0c86 0x300411281f90c12 0x21a429486b30a4a))) (q (q (w 0x62655685b30d36 0x521c4c21f1575 0x2cc43504529968a 0x123c4be41898312) (w 0x18260d98a6a8b67 0x220a11dc23b0029 0x4c40af463d8316 0x190e2ad8b11034a)) (q (w 0x19162ae83c91569 0x292a32eca890d41 0x12142ac85430792 0x18b40c78953098e) (w 0x201c2f485eb0bf6 0xbdc22d81bb01fe 0x62431d86b48cbf 0x18ee21888828313))))) (q (q (q (q (w 0xf0a0c4cb310311 0x1842337c8e5125e 0x209400a461185ca 0x1a060e187248cef) (w 0x101a344c21f03f5 0x1a7a203c053053a 0xeec00a46a581da 0x1194320849c8777)) (q (w 0x12761b5852e88cb 0x1cba320c8730029 0x23f400a46a78a2e 0x1b3e28a879a8d7b) (w 0x1b7643c88531069 0x1f3c1cb85870a1d 0x101c04d46fd8d9e 0x9bc3a38857045a))) (q (q (w 0x1bf43cd877d0d66 0x1aca203c6cf0f9e 0x2a1a37ec26f13fe 0x9444c8817d0332) (w 0x17b42ea862d01fa 0x3c33a86730f52 0x1a440dc8497027a 0x1b5407f87d10dea)) (q (w 0x52007c7bf0e8e 0x12ec00780fd8442 0x1d1c3e886fd04de 0x1409885d6801f) (w 0x9bc359800f010e 0x2c143cd84070e8e 0x1e6c3a3826f0d66 0x3e36787cf0302)))) (q (q (q (w 0x60610c88550bbd 0x1b3c3e7800f072e 0x6660bc8240801f 0x52110c22d0029) (w 0x89c00a422d8472 0x53e0a78014844f 0x520a5c14b0029 0x12e400a4145828a)) (q (w 0x90625980148473 0x5da128c4bd0029 0x5e40e6417782f2 0x54e0bc8152839b) (w 0x520aac17902a9 0x12a400a403f807e 0x5c60b88014880f 0x520dfc1bf0029))) (q (q (w 0x22fc00a403b8076 0x12ce45d80148953 0x5225cc9670029 0x5e44a644bb92ca) (w 0x1bf60bc89e4897b 0x52385c9630029 0x234c00a47139526 0x32606480148e2b)) (q (w 0x5238bc96f0029 0x1e4400a471992da 0x1d3e5b980148e73 0x523bbcbfd0029) (w 0xbbc00a4779980e 0x1e0e501801485df 0x27e23c3cb3f0029 0x5e40cf478982f2)))))) (q (q (q (q (q (w 0x1e063c08014833f 0x52154c1790551 0x5e44cd427384e6 0x1e4644b80148f17) (w 0x2042028c0510029 0x5e426147b182f2 0x108e21180148987 0xf1a3dac9870029)) (q (w 0x5e411f43c782f2 0x60e0c18014847f 0xa7225fc4bf0029 0x84c00a429d82f2) (w 0x1f7665180148427 0x521eac3d50029 0x324400a47f59826 0x1d4e3a980148ff7))) (q (q (w 0x52402ccdb0029 0x5e40f6401585c2 0x16e0bc805a83db 0x26e2170c1790981) (w 0x5e40e844c182f2 0x151c1be866e82f3 0x1f3c2a683970462 0x74605f83150d9e)) (q (w 0x74436a823104c1 0x153400d839715ea 0xc5436787cf0fa2 0x2d944b583c28037) (w 0x1f3c11281d19162 0xb42130c3150d9e 0x1f4c13081cf07f2 0x1f3c00d8aff0fa2)))) (q (q (q (w 0x1d1a130c3150d9e 0x984359826f0e02 0x6e3e8801b0fa6 0x27d2130c0fd10ad) (w 0x14940e5852f06da 0x52e0a5800485a3 0x9ea187c30f0e85 0x1213dc005172a)) (q (w 0x101c1624145828a 0x1e440a581e286fb 0xfe61168091072f 0x142203c23b03bd) (w 0x101c380c3110642 0x288c56344078476 0x158c320480f924a 0xc3e18787969023))) (q (q (w 0xbe292800b005d 0x8843da814b0d79 0x204e0c486b68f6b 0x1ee20c5c18b0ab5) (w 0x341c27f481f8b46 0x14cc60783dc89ff 0x15ac2ad84ff09be 0xb9e1b582e687bb)) (q (w 0x72c187851f00bd 0xf742b5833d1532 0xdb42ec830e80bf 0x15ac0e58a9907ba) (w 0x1d7c0a0893c89bf 0x137c13784d30f26 0xdb4568830f0ff2 0x13bc1ee83290a4a))))) (q (q (q (q (w 0x15ac0e58a9900c2 0x17e2b5852f00be 0x137e351826f0ebd 0x1e7a02fc2e700bd) (w 0xb12173c6b704de 0x62221ec9b1087a 0x41405e44ff84de 0x9a427f86a90d96)) (q (w 0x18442c8ad10286 0x1f7402f85250c4e 0xca43f584df0ad6 0xf7432b830f09de) (w 0x50e2b588dc80c3 0x15ac0a18bdb0879 0x184188848100c2 0xc4403340618902))) (q (q (w 0x19e02f856b0aba 0xb9c32b8519061d 0xf74194806100ce 0xf2453d406189de) (w 0x15ac38887930aba 0x1e5c3f5875f00be 0x15ac3f7856b1532 0xc542e3405f80c2)) (q (w 0x17e2b5855d00be 0x1e82030c7ef012d 0x184194800b0fde 0x18602f852509de) (w 0x182033c05f0bdd 0x17c3e280671862 0x26446586e680c3 0x2c19480678b0a)))) (q (q (q (w 0x186277852500c2 0x1ea0a1cb570a61 0x19c0a1426984c2 0x18602f806108d6) (w 0x1bec0f8802b06a5 0x83408285250016 0xcdc4fa85930ede 0x11ac5d387d90a62)) (q (w 0x2c35c8a990b06 0x19e02f80610a4a 0x14c403384af14ad 0x17c03089f508d6) (w 0x20343d740678a4a 0xe43c2810506b2 0x1ae401581f10fb2 0x1dbc125806706aa))) (q (q (w 0x2c03089f50b26 0xd5428c805f0a4a 0x17c292824b00ce 0x17c292800b0df6) (w 0x19e1e382728073 0x1ec0f582111039 0x1dbc015813d00ce 0x1bec19b82730db6)) (q (w 0x2e1400b87c50582 0x17c35c87d911c2 0xe4194858500c2 0x84405e406789de) (w 0x2cc40b2414381f2 0xf5436c416583d6 0xca42c281c084e7 0x962160c4ef0072))))))))) (q (q (q (q (q (q (q (q (w 0x9cc07c80bd0406 0x25c0b281c50582 0x161403081410a3e 0x19c27780390652) (w 0x1ec2c280e2812f 0x13bc01c8329012e 0x2f6598876c812f 0xe4194809700c2)) (q (w 0xca42c2815909de 0xca204bc4ef0072 0x5062778039019a 0x1a8c28081d90d55) (w 0x25c35b87850282 0x13bc01c832900c2 0x2cc2033c6f900ce 0xe4194809780c2))) (q (q (w 0x50a033c06709de 0x23843e141418272 0x13bc01c832900ce 0xe447083288287) (w 0x105c194415989de 0x50c0ac84ef0072 0x25c3e1406780ce 0x2a6427780390652)) (q (w 0x13bc01c83290b0a 0x19c1b083bf0a3e 0x14bc27780390652 0x13bc01c83290b0a) (w 0xe4514832880cf 0x146c033409789de 0xca404b8361077e 0x19a04bc4ef0072)))) (q (q (q (w 0xe419480cd05c6 0x23843ca40cd89de 0x13bc01c832900be 0x704368405f80ce) (w 0x50c1ac859e8287 0x19c04b8585079e 0xe419488e100be 0x23843d280cd09de)) (q (w 0xcac27780390652 0x146427780390652 0x147403d405f80ce 0x344a066c261012f) (w 0x13bc01c832911c2 0xe6030805f00ce 0x144c3e2405f98c6 0x19e01c8ca480c3))) (q (q (w 0x14443eb41438f42 0x24c0a241598072 0x51611081df0d7a 0x1cd40a1857d1005) (w 0xe43eb8c7100be 0x2ce01c80b28287 0x1dba0b2c0730145 0x2454224845d0342)) (q (w 0x1b6c3d0820b035e 0x5c28a861b0956 0xd6c37d81f709de 0x1f1401c87d70286) (w 0x1cc09a40b38166 0x1f5c0598c7080e7 0x1f7c3d740b38072 0x114c29386630c5a))))) (q (q (q (q (w 0x1b6c3d082130f8a 0x1bec0fb80170a2a 0x50c1ad805f0e6a 0x31c405980390fae) (w 0x1f1209ac0390fae 0x14543d082130222 0x1bec0fb85110fb2 0x1f6410980608223)) (q (w 0x1f5c02f87350166 0x8b41cb40618072 0xac02283830db6 0x28c08180a700e2) (w 0x18439a87590df6 0x198c31681350f42 0x2cc08886650b46 0x1bec0fb814306b6))) (q (q (w 0x17c01c87d70e6a 0x2b1c3b7404589de 0x1e4414a807108da 0x1bec0fb87f5000a) (w 0xd6c08886650b46 0x1cd401c87d70286 0x18605984af00be 0xe43eb85150089)) (q (w 0x9045f5854a808b 0x1f62051c4790476 0x19c3d080a302b2 0x19e02f87350166) (w 0x4cc0f183210a95 0xfcc15b82c7082a 0xe6403087c508a6 0x145412086db0f42)))) (q (q (q (w 0x5643ec80170476 0x18b403380450562 0x44432d86630c66 0x1bec0a1835b0166) (w 0x1f5c277805f0e6a 0x3122022c7590072 0xe43eb83af11ca 0x3e407b88670e9a)) (q (w 0x75c02280170db6 0x19da022c0390fae 0x114638405f828e 0x2182022c0390fae) (w 0x186328815b0242 0x1672032c0650231 0x1bcc1f08425035a 0x28e290807a80cf))) (q (q (w 0x80c3c688591021 0xac24440a780f6 0x1b5408281bb0d8a 0x1b62059c6bb0072) (w 0x2cc4f085630a3a 0x1ec05186d1014e 0x1a64360826f0d96 0x163c4d7863e814f)) (q (w 0xb1c00682708167 0x4742fe8a8b0536 0x1712081c5c90b9e 0x40c522813700ea) (w 0x40407882b50be6 0xac059834904de 0xc6c3a040758376 0x146c36580b3971e)))))) (q (q (q (q (q (w 0x1bcc1f080390ade 0x29c2b640f188c2 0x406360800b0db6 0x149434c81eb01e2) (w 0x3c61f081cf0d76 0x6ec0c7887502c1 0xea426386c103ca 0x1b1419d84b505fe)) (q (w 0x2804418836d16ce 0xe436a813301e2 0x3c637984610d76 0x1494081c51b193d) (w 0x149408041118de6 0x146c365410187c2 0x4040338b8f0233 0x3c4088869903d6))) (q (q (w 0x19e0e786bb08c2 0x1b2c22380390e89 0x1712078c0670a36 0x1b2c366807f1912) (w 0x7ac19b83610203 0x14bc35d86c50056 0x3c42c3878f08de 0x402078c69900ce)) (q (w 0xcdc2b781eb0396 0x40635d86c50056 0x4462b780390315 0x15bc297846f0202) (w 0x1a6403380f11416 0x7ac0e780a681e3 0x2c36d86bb0d32 0x1b2c34e85250d82)))) (q (q (q (w 0x1b04005826f0db6 0x3c6292869901e2 0x149407881030a5d 0x163c06e82488243) (w 0x16c43128ac91552 0x187430c86150bda 0xd0419940dd83ca 0x1b341a08c8901ba)) (q (w 0x4842b786c10f1a 0x2804362877d05ee 0x19c29b86850a9a 0x3c401c86d50d76) (w 0x28043e580f281bb 0x149400586c10072 0x37436d80f10243 0x1464368406780ce))) (q (q (w 0x643cc406780ce 0x46206ec1dd03be 0x1b44033807b105e 0xf3c36640f18a32) (w 0x124c35d81b30ffa 0x1b54033807b04c2 0xd4436241358072 0x17a436585fb12a6)) (q (w 0x15bc36084a704de 0x3c434c81350db6 0x1ec13084930366 0x111428c86d100ce) (w 0x3c601c86d50d76 0x4d636d800b0d81 0x1494078856d0b0e 0x32241a489f681e3))))) (q (q (q (q (w 0x1a643c7846f0d8a 0x13d432486cd0242 0x1b6c16884cd0d82 0x1ec13084930366) (w 0x111428c86d100ce 0x3c401c86d50d76 0x4843be86428243 0x183c366412181e2)) (q (w 0x19342fc82f70056 0x14b423786c512a6 0x111428c86d101e2 0x9840d984930242) (w 0x1b5435d806700f6 0x40c34c41218072 0x1494078852f0242 0xd8436187b281e3))) (q (q (w 0x40e01c856d06d6 0x1bcc23080390165 0x1b4407881190167 0x17ec4a941198a32) (w 0x205c33886c50676 0x9bc1c986990a76 0x1b5424986bb0366 0x83437981030072)) (q (w 0xf8408c856f0d82 0x98428c86d101e2 0x1b2a08cc06700f6 0x1184379811905f2) (w 0x1ec28c86d101e2 0x158c09a406780ce 0x19c36c85250af6 0x2c1e386c081e3)))) (q (q (q (w 0xf8403386d90a4a 0x1b6a08cc0f104c2 0x19c36c811911f2 0x14b431d80a68233) (w 0x7ac0e580670db2 0x3c43f786bb0d32 0x52053c11900f6 0x2c17a86c1061a)) (q (w 0x1a640f580a70db6 0x72c08c87ef00f6 0x1b5429280490d8a 0x19c36c86bb0072) (w 0x5607883e10da2 0x1b4400a851f0d95 0x1ea00ac0f107c2 0x191436640a78a46))) (q (q (w 0x3c40dd82350c2a 0xcdc35d8015088a 0x1b5403386d91492 0x87c0e841198072) (w 0x3c418a81190d82 0x265a08cc0670db2 0x1b0430781bb03e2 0x1a6436681110056)) (q (w 0x149417b8119193e 0x1b5435d8015088a 0x19c36c8a490072 0x9bc31e86c08223) (w 0xdbc1b286990d96 0x5401c81110d8a 0x44603386d91492 0x1b043e3810100f5))))))) (q (q (q (q (q (q (w 0x1b2c239869904de 0x4440e5836b06da 0x1b6401c8ae51492 0x40600a80f100ce) (w 0x1b6c0058b310d81 0x19c36c85250202 0x4441b68b848223 0x40436d800b0d82)) (q (w 0x44603386d90a4a 0x19c36c83fb0e89 0x149400586c1002a 0xe408086db0222) (w 0x54237874480cf 0x14b401c81010222 0x140c36640f181e2 0x19c36580f10da2))) (q (q (w 0x5408086db0222 0x1b5a00ac0390daa 0x187a033c0150a2a 0x89465940f18496) (w 0x1b2c3fb80150dae 0x145c35f406780ce 0x5600a86d700ce 0xa7a033c56706fd)) (q (w 0x2652080c2f706ae 0xdfa088c8231612 0x116c4a941198b02 0x1f14500876f0243) (w 0x10a433885fb0a32 0xe43e981b30926 0xf4209ac2610df6 0x19bc2608ac50832)))) (q (q (q (w 0x263c489891d0a8a 0x92c09a87d90462 0x4d605f82610072 0x3cc09a8b050029) (w 0x23450d801481e7 0x31fa046c015045e 0xc9c04741358af6 0x1f641188b3d0a3e)) (q (w 0x92c09a852f0a32 0x1f1c296408f8fae 0x124c10b8b14826b 0x1dbc09a87d9026f) (w 0x1f4c130852d08de 0x13443d041358072 0x2c543b7846f0a36 0x1f640a1c493042e))) (q (q (w 0x23c3e281350af6 0x1f5c01c87d304c2 0x50c130408f811a 0x76a09ac0390fa6) (w 0x8c44c7891318c2 0x4d612581350fb2 0x1f1428c83c70fb1 0x984046808f026a)) (q (w 0x172c327408f8fae 0x6cc0f88a2b0bce 0xe642458072826b 0x254c2e08a4505b2) (w 0x116c17b819506b2 0x4d41aa83510ede 0x16ec2e585fb0c5a 0x28ac2f385e90bd6))))) (q (q (q (q (w 0x6cc3ac86970416 0x1f5c01c87d304c2 0x1bec0f8809d13ea 0x1ce047874d020a) (w 0x124c2538a3512a5 0x1dbc22d82bb0fb2 0xe43e981b306a2 0x1f620a1c2610df6)) (q (w 0x50c3e2851909da 0x27d403980150122 0x2743eb808f0e9a 0x23e2bc81ca80e7) (w 0x1cc04e89f518fe 0x72c5d741438fae 0x1cc3eb81430ae2 0x1d342b8850e8287))) (q (q (w 0x116c0158bcc828f 0xe43e981b30ede 0x98410586fb03e2 0xd440a384ad002a) (w 0x50c3e2814713ea 0x1ce3eb809d00e6 0x1ae4079802f13f9 0x52017c7d700e6)) (q (w 0x144c017407387f2 0x142c0a540f38f8a 0x51e2da80148287 0x239449784cb0c09) (w 0xdfa0a5c0f30462 0xaec00a891f17de 0x52c3a6826f0f42 0x1f4c22c80f30ea6)))) (q (q (q (w 0xbc37d86b9008a 0x3dc30588208297 0x1e8410982bb002a 0x1164079874d04de) (w 0x1bec35c80450fa6 0x12dc49d4159805e 0x56411889c30a96 0x191c5fa416181e6)) (q (w 0x174413c816117d6 0x16041ad85270cca 0x52c22c81f702b2 0x3cc10981b3005e) (w 0x1ae402287d30df6 0x13ec23d826282c3 0xbdc5368101071a 0x5843b7802b0bc2))) (q (q (w 0x5430380f90fc2 0x1e8410987030366 0x174411880f30822 0x198c31685fd0cca) (w 0xd6c29386610bf6 0x11640fb81590b02 0x1bec35c80450fa6 0x3ca0b0c02f0296)) (q (w 0x2b60ac8231015a 0x2b400a80f91205 0x5642c0835b02c2 0x1143e984590296) (w 0xbc37d86b903ee 0x11415080f2808b 0x2b4057874c815b 0xbe0178c71008a)))))) (q (q (q (q (q (w 0xbc3b840459892 0x316a057c7c5015b 0x3fc4db40f3805e 0x151c2658bea8297) (w 0x5861a087ae82b3 0x2fac2df876f120e 0x17ac31680ff070e 0x1cd401c87d3100e)) (q (w 0x16f435c418b805e 0x3fc0c58b1f09ee 0x3cc0ac898f1216 0xbc39a8537015e) (w 0xd0417540af8fae 0x1cd40578c3282b3 0x147439a40af805e 0x8e4666418b805e))) (q (q (w 0x170462c81ad8ede 0xbc39a81e500f2 0x11ec00682628383 0x10c17b89530532) (w 0x1ebc536828b0682 0x1ae43798a010ede 0x16ec2fc85fb0382 0x17942f385e9023a)) (q (w 0x13cc4038399071a 0xbc39a81e5062a 0x104401c87d30376 0x1f5c057820301e6) (w 0x8e409c886e801b 0x93c5ab85430d72 0x92c0178735001a 0x1f5c01c87d30376)))) (q (q (q (w 0x1cd43ec8c23070e 0x5843de400d805e 0x2804485876f01fe 0xbc39a81e50a5e) (w 0x3401c87d30376 0x2bc10180ad0f8a 0x203c0d640f38fae 0x1e407b84f30296)) (q (w 0x1f4c07986b913ea 0x1cd40f287d90072 0x2b43e2800d005e 0x1ef43b740f38fae) (w 0x27d407b8361091a 0x3cc19b8b570d72 0x92c0f281bb001a 0xe43e9802f0e6a))) (q (q (w 0xe7405782030fae 0x114057818b0fb2 0x263c31c8544801b 0x9aa022c74d046e) (w 0x482057c39305ee 0x2aea079c1b30926 0x146c3d080b3043a 0x14643e2800d002a)) (q (w 0x3400a80450fb2 0xbc39a8c630e9a 0x4760178c52808b 0x2d5c297822b163d) (w 0x11412585130fae 0x5408e87a1077a 0x1e8c2834121801a 0x1f4c5ab86f309e6))))) (q (q (q (q (w 0x2b4c3b787af002e 0x92c09087c518c6 0x1e84022802f0e6a 0x30cc0068015023a) (w 0x5200bc02f0e6a 0x2acc3d0411d8e26 0x1f1461986b904de 0x540228017015a)) (q (w 0x360178735001a 0x1bea00bc3b10029 0x16c00a400d801a 0x52017c2050422) (w 0xe6c1968045810a 0x247403d40ad870e 0x48629d82030a3a 0x3320b0c4390cd5))) (q (q (w 0x17e458940cd8926 0x45c3b0864d016a 0x99c13c88b7010a 0x2b41f383e5002a) (w 0x584090418b8736 0x1bcc22280cd0316 0x2b413c876082c3 0x17ec0668121151e)) (q (w 0x271c33d867f0fe2 0x1bb43d286f302c2 0x586292800b15e2 0x2b0c05980490ec9) (w 0x19cc411862d01c2 0x386090800d0cd6 0x20c415180650065 0x21408b80b50026)))) (q (q (q (w 0x4c1cd80148027 0x3340704013815a 0xd0430b40338026 0x19f406b80de80cb) (w 0x185440085ad0c4a 0x135414583410c32 0x13a2042c44b14c6 0x21455a40ad85e6)) (q (w 0xf3c292800b0682 0x21601c86910dea 0xe40428a010ed1 0xcc08a87bf0de6) (w 0x34292809d02c2 0x14dc01c83e30026 0x1c145c340138a32 0xf8c009851d00f6))) (q (q (w 0x1a02009c5370072 0x4c3f780130a3a 0xce2c387ee8027 0x2f12009c0130fd1) (w 0x34292800b13fa 0x12d45c440138026 0x1d7c3cd8c9b164a 0xda401c852506de)) (q (w 0x4e009836d001a 0x27403d86670465 0xcf2042c5250016 0x1d7c3c9879b164a) (w 0x16c17040cd8072 0xe4292800b0e7a 0x12d4297836d097e 0x2bac01c879f019a)))))))) (q (q (q (q (q (q (w 0x34292800b0e7a 0x2c57589170026 0x16e009800d0a4a 0x2c3a588c706a9) (w 0x1f0a066c00d0a4a 0x334217876d1402 0x16c1b480130a42 0x38659287ac81bf)) (q (w 0x343e887c30de6 0x4c06680330072 0x2e1406f805b06d2 0x16c1b48013019a) (w 0x3843b640138a42 0x16c00980848067 0xcc25a4013801a 0xe43e88013062a))) (q (q (w 0x1d2c3e187e9001a 0x16e292800d0016 0x27f438d82af0a5d 0x4c18a800d0016) (w 0x16c5c2805b0a4a 0x1d8a02dc0130a36 0x4c02d8a01170a 0x2145008354810b)) (q (w 0x4a02dc52500b6 0xe2425a4085814e 0x4c1b783150072 0x26941f440a796ae) (w 0x12141c381b309f6 0x15ec262816f097e 0x1efc150800e819b 0x29e053805a81bf)))) (q (q (q (w 0xf3c3788b6f0199 0x29c3b287a505ee 0x21406f836f066e 0xe4009831516ae) (w 0x29e02d836d001a 0x1d8c25a851b0065 0x2d5c04280df014e 0x3402d836f06da)) (q (w 0x16e00983150072 0x4e02d851f0025 0x1bc202dc6d30019 0x146465a40858a26) (w 0x321c41686f103be 0x92c4b888cf0a4a 0x309a053c525190e 0xc4402f40cd844a))) (q (q (w 0x3ac498405f84f2 0x67c2b082a90586 0x2c4456a813118fa 0x1b84005800d04c2) (w 0x2eac61586f70432 0x33665a80cd0dd6 0x77400c80050e0e 0x5206fc0cd03be)) (q (w 0xe437a40918122 0x3ae005874881c3 0xa0a08acc930e91 0x3cc3a340418082) (w 0x6bc37e8746822f 0x1cdc08b874a8243 0x58603d8730822f 0xeca0c5c4df0e6d))))) (q (q (q (q (w 0x1bc20cfc57d0e42 0x1d0a0d6c43b0892 0x144c07541c180ba 0x1cf20e2c1c10072) (w 0x12c41bf851500ba 0x67c075857d058a 0x746243800d0072 0xdfc24381c50019)) (q (w 0x744250857d033e 0x12ac2be8ce2833f 0x236c1d7889d033e 0x67e01c857d033e) (w 0x70402e85210e35 0x15f40cf83a511b6 0x67c1888487001a 0x7461158014838b))) (q (q (w 0x67c1d28b2d0389 0x341c06a41c58afa 0x7142be88cc81ab 0x320cfc19f074a) (w 0x2b8c00641d78c6a 0x76e173874a83b3 0x180a095c27d0255 0x7c2864211813a)) (q (w 0x1942109c28f0fe6 0x1dd20e3c6ef038e 0x1d843d487a50fb6 0x1164229845d086e) (w 0x52110c00d0016 0x2d04334420f841e 0x8be0cf876c845b 0x1a9a11ac45d17a2)))) (q (q (q (w 0x8ee00587db0fca 0x10dc11d821317a1 0x34005844908b2 0x84e006800b045a) (w 0x70416283b90555 0x52116c24b17fe 0x3ec2d081af1456 0xa24197861d0bda)) (q (w 0x7cc5ff822d0fe6 0xd0c12581c10612 0x1efc188800b033e 0xe440e0c24b0382) (w 0x1d941cf800d0016 0x114c22c82210426 0x10dc005845d0892 0xeac00a4213801a))) (q (q (w 0x8b62bf875a8443 0x7740ad809302a9 0x15fc11887dd03be 0xe7c28a83910f2e) (w 0x1d0c22c87bf0892 0x1d7a11dc21308a6 0x9265a3876d0a36 0x1124127c4630f31)) (q (w 0x116422e86cf0492 0x2d8400a42498476 0x2dfc1248c4684d7 0x9d43a342498426) (w 0x20645a987d084e3 0x9d645c831104e7 0x9fc26c806d0501 0x15fc39684ab0796)))))) (q (q (q (q (q (w 0x9d45e8876d046a 0x8ec12482710a22 0x1174224845308b2 0x1da211ac213086e) (w 0x1f020b3c44b02ce 0x2da401c876b08aa 0x9261888c0c8477 0x9c611a823b0072)) (q (w 0x169420d84d90aa5 0x10dc01c87c904e2 0x1f3a138c2350476 0x2cc13ac76b08b6) (w 0x8d411d827102ce 0x1d1c22d87368167 0xa0638a84ea84e3 0xa0e1e783450d61))) (q (q (w 0xa56059843709a1 0x1d242bf821f1185 0xa661098235052a 0x113c3e08bc30341) (w 0x2cc11a82990f9e 0x20240914299852a 0x1f0414c87d509d6 0x8d405987cf089e)) (q (w 0x9240d0429f852a 0xa8668b80148493 0x2cc14f82490149 0x92614a82350532) (w 0x32fa14cc14910f5 0x1f3c14fc311181a 0x92421f84450f82 0x2ce11a80b3052a)))) (q (q (q (w 0x111409d8509113a 0xdaa124c213046a 0x3c29b886d0036 0x58214ac3bf0072) (w 0xa561df82950a46 0x10dc222813b0492 0x92605982350426 0x2cc11a84370529)) (q (w 0xa8e2c385ae852b 0x1ea154c3390c49 0x924291824f849e 0x10a43368a8c855f) (w 0x5ce1308173002a 0x1e7c0b988a50e49 0x1aa41e783451226 0xa5415182af0f26))) (q (q (w 0x4c059800d086e 0xf412741738492 0x92421b851b0e96 0x5cc10980b30e7a) (w 0x14231889c82e7 0x5cc12480b302b6 0x87610e801482e7 0x92611a80b30095)) (q (w 0x1f542bf85a90f4d 0x1f2405984370492 0x5cc13a82130e92 0xa3c3d94249846a) (w 0x5cc124803902ce 0x146c3cb41738166 0x1d0a127c7c30493 0x5cc1098747089e))))) (q (q (q (w 0x14b42bd8762852b 0x1e5c01c8295086e 0xa8e0b980b3089e 0x84c21b8c9d0a59) (w 0xa5415180b3077e 0x15fc39042138072 0xa8e3088300852b 0x8d405981730355)) (q (w 0x14840b040b38426 0x84e04c83de82e7 0x141211acc7d0401 0x2a5c0d5406d80da) (w 0xabe03c83d28357 0x1e403f81ed0029 0x234400f82c480ff 0x7e188827908da))) (q (w 0x1e7a0f6c3310ec1 0x2c292889d1076 0xac600585250356 0x1a340b480270545) (w 0x2b5c4f182a2856b 0xad409981e300e2 0x151c35b03e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,403600492662010000414735384580),(3,217897094172643672122158424069),(5,8523808833),(6,2080894),(7,1135039061721260144),(9,17047691417),(10,1277980),(11,121510329843740),(13,8855252375090376745045),(15,132506520821961),(16,196819561537543),(23,1139456889307177005),(24,70126147119328882098487448),(25,76169705905376451808256097),(28,2040049),(29,79724056453164),(30,139104932921397),(31,86321126219820),(32,69218567076684401652859013),(33,1121480427438940263),(34,117108257234972),(35,299612925157463746132197179424),(36,136903493492838),(37,136353669947512),(40,1139531666635063340),(42,138553766961217),(43,14020088508100255383581),(44,11678236816),(45,139104395182182),(46,125358553686081),(47,1031441426146418732),(48,972894630453649510),(49,88520887705732),(50,15237474528978331689033),(51,1148557009039827040),(52,17181450428),(53,1153054008711544985),(54,633898146676459638310974324833),(57,117110135423004),(58,5675137564017445321970235367878105127438301880289274039050246),(59,693273020434064477219677478917),(61,16711581748),(62,1121466134257213464),(63,76467251603519573124653077),(66,15301812264),(67,125906229338245),(70,12953493532),(71,139104932765792),(72,117110136283164),(74,9445872502353728020576),(75,16711581821),(80,2072757),(81,16711581797),(82,138555109965944),(83,66524816023592),(84,77380587593322185016901684),(85,138555109572660),(86,17614238560735380040744109782501294086),(87,2535581006340987660112296336007209),(89,17046511657),(94,900826038547742792),(96,9298190421031528144920),(99,1116958682648092697),(100,62871706555237193722404908),(101,138554572144693),(102,12685058088),(103,119857371897885),(104,76473708761170476039864373),(106,990878239886049420),(107,812120101421584147896101838865),(108,9482743415871583944800),(110,12617949286),(111,1482792),(112,16711024680),(113,140753663172789),(115,14631313578),(116,14966546529),(117,136352327786616),(118,98962019614745),(119,106390158035981836828803097),(120,106115557138460),(121,111225787599524400567001129),(122,15089873537195483340806),(125,14295670828),(126,12685058092),(128,812125239946685391217179000840),(129,9482747976102569623648),(131,106389641527147773028737041),(132,95668317429913),(134,8707908163812768448712),(136,562167573798013890136103402028023119216646),(137,106113677910112),(138,138555109670976),(139,7464550728466543286922830999298089),(140,1139540462392582240),(142,8858730524),(143,34154847867463557793947673),(144,1080969466973888553),(145,16644472957),(146,18776826204932734907985017010993176596),(147,106114550341728),(148,7084274890716363227233),(149,1062975419630788652),(154,279804977834402320531058827289),(155,37783101264007119117721625),(157,105561170247744),(159,8744729585569586421893),(160,29319144589005041095122969),(161,139100368969772),(162,117110941851692),(163,117110136406044),(165,29318849441099861742297108),(166,8449491590800131104877),(167,125905155432492),(169,810738653508698157),(170,1026911435622481965),(171,1400935),(172,99136086636484344456749124),(173,1335398),(174,10604380262),(175,11678269543),(176,12080578612),(178,84628054252200188375670803),(179,1080973868778971177),(182,9150616453602135777341),(183,139104932823233),(184,15771983916),(185,12080578661),(187,1053937981793255469),(188,128653733330989),(189,77380587539278439732453460),(192,1581237),(193,11879530540),(194,8855504625602877325376),(195,96718234826097956214775833),(196,16979787800),(197,954873085051469896),(198,9187509990133503410328),(199,111225344864155832655814697),(200,11843372707403534802973),(201,11678195856),(202,279803768724151304958199013401),(203,221503636490463051304178511962529654795622759914405894),(204,9298023808193998848045),(207,16980516960),(208,1062975420436652134),(209,131957435752551),(211,4204034875726167622785266265824379653287510048),(213,16644866260),(214,125352446599271),(216,6936691930377474965644),(220,131945757810733),(222,2109620682314967801158933888106504),(223,106114751782956),(224,2821360087537701550671480485249947671036698665),(225,140751716917332),(226,139104395722848),(227,7969952812676297039974),(229,140754200207456),(230,1080961229026099245),(232,16980090908),(233,17248616520),(234,17181941941),(235,140752186228832),(236,140753663025278),(237,1135023667216056444),(244,98964167204921),(246,1540341030032441416),(247,136351521906713),(255,16980025497),(263,85770296107069),(264,109959283679257),(265,122610177482849),(269,12953559084),(270,12953559068),(272,139103053766684),(275,12684861484),(276,16980090924),(278,1139543209829376153),(279,1085477469681352776),(281,1121501872478748696),(282,15704735789),(284,139104127590444),(285,1026930674257174569),(287,8855392024060341133357),(288,139104396091436),(291,2361466993502127783942),(292,125358553669732),(294,299615644908385864837321130025),(295,138553767657572),(296,139104127393836),(297,96716463925153882595205152),(304,1482796),(305,32040223973972566092587012),(306,1612349146718330947),(308,16710533164),(309,14698381340),(310,4739062180264293245549874890880678384057319428),(311,5704785945),(312,8855337980866222096425),(313,8744788135108085153892),(314,9150666034429723222057),(317,8117540287063193460898),(320,1031441426145919020),(321,124830150736473897799704601),(323,9150666054228248273077),(326,179226167279687),(327,1638599),(328,89464347903039054343864345),(329,1630311),(330,139104396075201),(331,1139516271525568576),(332,8560320691627378516131),(334,131953274904621),(335,9150670553978511106168),(336,14295670812),(337,121781399102228611349116978217918864273294394729669378838685229062),(340,106696263442254460179112021),(341,139104060407989),(343,93089354384378223936118809),(344,954832948313096257),(345,36574175336290705454956569),(348,309519165960682799467495694365),(351,89464680084048368416170025),(354,15705260236),(356,12986944728738331992096),(358,7221280614359363798183568682098724),(362,9408960984412958433382),(365,71637488919836350890975380),(366,136349642858549),(367,60452932380617276169920564),(370,1841997538375368710),(371,1135023664531472449),(372,14020088508101597700156),(374,299615645240548861401681559581),(375,139104060407852),(378,279804977834438355375660277785),(380,1044961022195703989),(381,14966554779),(382,1139527816666587232),(383,1121527164468510822),(385,114912724066400),(387,136355548995696),(388,76473450380646053376155735),(389,1080978823225868385),(390,139101174472748),(391,1026937276159164516),(395,954846693886558237),(401,96718234970215894344867865),(402,1139527816666644576),(404,136902083477568),(410,99516809420933),(415,140754468831276),(419,1148550411500191846),(423,8855337958875989352472),(424,136904567333065),(431,119311307448416),(432,136903762026592),(433,119311307055200),(437,136903761928288),(440,16644472917),(441,977397680794959969),(442,1117012018827821153),(446,1139541012484030508),(447,1153060608667197536),(448,262472306053458114634186244126),(450,1736859),(452,16980123751),(456,16913301625),(459,103366240927788),(463,15302295673),(464,307041169708493863709141647388),(465,132506990714982),(466,139103053766752),(470,138555109572728),(471,139103053717600),(472,121510330343520),(474,140754200207561),(475,139103053258848),(477,118761551274028),(479,1121512868400726100),(480,9298154428528259072097),(481,8154442781860312612961),(482,9298154428527721807969),(483,1139536063003795501),(485,77380587593333732640620646),(486,106390158035981287140098077),(491,139098422247448),(492,1139543212245614780),(493,140202699612256),(495,122610177523809),(496,140754200338534),(501,1693419985244069913),(503,9187509992333331832934),(506,122610379333728),(507,122610379268192),(510,693282995252812038763859615764),(511,141302076940384),(512,136352327270453),(513,8449599696438547390597),(514,9335011878529454473312),(515,139102516584492),(516,9482761497348356440161),(517,1153060608667132000),(518,217897094172657182920839208968),(519,9445723876418527690848),(521,1139543211171651772),(529,1153060608599924780),(530,77682671442750254937022566),(532,14020088508101597437981),(533,202867278151783),(536,16040927334),(537,16040648806),(538,130857454583910),(540,1860056472676524073),(550,98960409042996),(559,132506789388390),(560,136904835899494),(561,1031434827734229094),(562,307042076882518959892279607340),(563,132506789159014),(564,136904835670118),(568,1693452421843918900),(569,1080992018976014439),(570,1117024664621219943),(571,1139540462392541280),(584,684600475647549464),(587,1080989263283986477),(588,1144046262787883111),(589,1116976274834137129),(590,140754200109152),(591,140203907735654),(593,140754468831425),(595,96718677692073662367473689),(596,10537271340),(601,12617900076),(604,15771869228),(605,15772123180),(606,131403116462125),(608,1080994217999425581),(609,9298240007368016109613),(613,1153060608600219836),(617,9408379945285042110489),(619,15053110678730052517934),(620,132507192090726),(622,1080995317913337959),(624,140203773485158),(625,140203772993638),(626,14622988718104872805160619947348664340),(627,1153058409174204518),(629,1031441426146426982),(632,38387453349228757064810544),(635,1139536614571606060),(638,14295769269),(639,139098422157377),(646,15705219276),(660,1139536614571647020),(661,76471679380613440696254516),(666,2576128490155725788161253572739078),(668,2776754508765847221284697028072889652338827272),(670,109959283810407),(679,1153060607392129205),(680,9335137998564971216940),(682,139103590645804),(683,9150652539580336504876),(691,141304359002208),(694,141304358969440),(696,1157562001888378944),(698,141304358510688),(699,36574175502952481117708329),(700,141304224751712),(704,141304224292960),(707,141303955857504),(708,141303418986592),(709,309519165554831899202223972377),(710,9482770504547611181153),(712,96718529973994889230393369),(714,70619943362112396920043567895135461424),(715,299615645461932303884944121881),(716,279803768023161512760277540889),(717,9408979014205973307488),(721,3547417),(723,9335119974268372779052),(724,1153060608398893261),(725,9924726655810712150020),(729,111225344837136434384445481),(733,3449113),(737,3416349),(741,3449129),(742,2531625),(744,3547433),(745,3416365),(746,3547437),(747,1736874),(749,1925332),(750,3547445),(751,12953493668),(752,36574175444402937182748704),(758,3547457),(760,9335106465120168443968),(764,3449161),(765,3481969),(768,2292174757820739162940198795452420),(772,111225344864159682825396265),(774,76473007690322831681683508),(775,812122821726034709945124069384),(777,140203504943206),(778,3383639),(779,15237474527328661594185),(784,99136086609449551411879961),(785,1139536613565079654),(788,8117540287062857916569),(790,3514721),(791,130307900055733),(792,1121522215592468644),(793,3416421),(795,38387564223371075929030704),(800,1153060608197230636),(803,10921215642752933822505),(808,10268835942),(814,105563317854232),(815,42540468505998054720683613661327335453),(828,4169459615997977485360),(832,140751716122676),(833,1153061708245975244),(836,16980123802),(846,140204444393568),(850,98966247776308),(851,131953475919984),(854,139103926198368),(867,122610378850401),(868,9298212976966775767068),(871,131955623403632),(878,16980123829),(884,9150580424255361155100),(889,136904567357542),(895,1139543211171750081),(896,1139527816330780716),(900,18777536198214840466400313523868827673),(901,8892375604548790034476),(902,76473745542068633042681909),(903,810731501515186228),(907,12617801772),(908,130307497607212),(912,1153060609002922177),(913,8449599696438547783828),(916,60453375102475045199159360),(918,1139543212245418086),(924,1044961021389742124),(925,9187509993982599438484),(935,10940031020),(936,140754468692156),(942,16980279477),(947,1139543212245155942),(953,2109531549120834391797466124255240),(955,990878239953158188),(956,1139536612960788524),(957,9335169522662314254456),(958,140204443902048),(959,140754468642973),(960,1139539363216203820),(961,12148056108),(963,140754468773932),(964,792315779695394465558854606873),(965,1026926272452075557),(972,1081446),(984,6004068645810827948521499654430745),(986,12953493548),(987,77380587593334282597826662),(988,84628386370166254490329113),(989,1148557009912373350),(990,18777313062001057206856291759597944864),(996,1117002665797935145),(998,77380587593330982720700518),(1009,1153060608667033781),(1010,1031441426146566246),(1011,864748859594186816),(1014,3383655),(1015,140754200207513),(1016,3416445),(1018,1062975420436095020),(1021,103366240968748),(1023,9335169524312118607992),(1024,3449175),(1025,1153060607123431520),(1026,1139531665762648108),(1027,96718234970215893875105821),(1028,15369412773),(1029,96716463916146683407474713),(1031,2292152473388247449674723707002900),(1033,10201563160),(1034,3449209),(1035,136902687793254),(1037,96717644530288697490612249),(1039,130869798970425820422840345),(1040,2454451367926048846935792969555993),(1041,3383679),(1043,139102516584601),(1044,314470926117851349313292787760),(1046,15369412756),(1047,125908377051289),(1048,136904768659609),(1050,139101174407316),(1055,1062975420436349077),(1056,9445854494003203088487),(1058,1153060607123488864),(1060,136902620913736),(1067,1540277),(1070,1121522214451314790),(1071,3137889),(1073,9482581286284998475860),(1075,1157564200911634496),(1077,977391630326628436),(1079,2398315446753187569689),(1082,3023145),(1084,139101174407332),(1088,125358553636948),(1091,299612924825291730821897912352),(1093,15302557876),(1096,140754468577477),(1097,140754467790941),(1102,16644735156),(1105,138552692867125),(1107,117110136283238),(1110,140754468700317),(1111,1720444883154165822),(1118,1139547610291904614),(1121,77380587624862777249071224),(1122,131403519107230),(1123,76473745600617078876274752),(1124,9335169526511678734456),(1125,132504104607902),(1128,1085496718383685828),(1133,1153060609002873052),(1137,14295580828),(1138,1153060607593291957),(1141,13872496532315708071977),(1143,36573843362457419803467796),(1151,84628054283738580041015304),(1154,2292130184724847454198364400459796),(1155,106389641527147773028802592),(1156,2695489),(1157,1157562001888608352),(1160,2109531549120834369277268628602888),(1162,2454429082889721525773491677560861),(1166,117110606307481),(1167,299615645498825792032363225113),(1169,2454451367926048846944040179204121),(1170,106389641527147772021833753),(1174,2454429080168789858892987496734752),(1175,140754468577468),(1176,9482775008696860360862),(1177,139102986403949),(1179,217897094172657182921040535560),(1189,12618009845614873600070),(1191,10957874945921974403120),(1193,111225344855152483302449200),(1197,900786453511741480),(1198,11400556242703296569380),(1208,105563317805113),(1209,117110136414357),(1212,1080989263015518249),(1218,695756458033213471552994615304),(1220,97020134343202075430125576),(1223,1157564209166270528),(1231,2576128492272047016320048250077190),(1232,139104060407869),(1237,1053962173263806516),(1238,9335119980317432512564),(1240,1153060608667246805),(1242,2454451369135565065962815947735085),(1243,2398315445104255696916),(1249,1139539913710731452),(1251,1720444884228038750),(1253,1148557009912242329),(1254,128657491853352),(1257,1157564200911765568),(1260,89464311009555305441075225),(1264,1153058409174180041),(1268,9335119953372283437108),(1273,76472712416232191306178581),(1275,227055057428550),(1279,12617949337),(1280,136904567234713),(1287,138553766936629),(1294,1720444884026662999),(1296,117108861280405),(1298,14056927951404959334448),(1304,1482909),(1307,13208377722364784074822),(1308,96718751479049958212435999),(1309,1860043276791914521),(1312,2454429082889168123451280391012381),(1323,1062977070777966805),(1329,38387453524891685003911241),(1332,1153060607526346940),(1335,1153058409174081689),(1342,8523849793),(1343,106389641527148872540430368),(1345,117110136406169),(1348,83571407069208),(1349,812122821726039217393512292360),(1355,15302557817),(1358,2150175607069896720337866078683142),(1361,1148554808472903833),(1366,98966248038424),(1370,12618036868861905264713),(1373,1540199),(1381,13221798050),(1384,105563317280821),(1387,84628386370172851560062996),(1388,14020088508101261893661),(1389,15906726042),(1397,9482747966750479515712),(1402,1157562001754292288),(1406,14228103254),(1408,3088713),(1409,16980025498),(1411,1139536614101909668),(1412,1720444883556638767),(1413,6247608613620005392018080983711769),(1416,1392792),(1418,309519165960682791220285775897),(1420,9298280537564161998873),(1425,106389051208817216156344337),(1426,4685981958111478079561),(1430,140754468700341),(1431,1540248),(1432,16980123800),(1434,11843206042877214007316),(1444,125357210992693),(1445,111225787599528249327460393),(1455,15906726076),(1459,136903761911961),(1461,792315780876008606474164346905),(1468,299612925157436704740874625049),(1469,864790092622274601),(1479,136904768659655),(1482,117110136389781),(1484,9482747966750614061140),(1496,12147916861),(1497,139103926198485),(1504,138553767657596),(1506,105565196886080),(1509,36574175403855696256901152),(1511,1148557009375502556),(1512,1080973869852729385),(1513,129757741613093),(1516,1117002666804453401),(1523,1026930674324283433),(1526,16979828890),(1531,12618036870511575359561),(1532,11806208970289970487328),(1533,103915996545068),(1535,139104396091610),(1538,89070979195029),(1542,9150670558377631498360),(1543,106114550341785),(1550,125357211492416),(1559,9335137999113988702248),(1564,14227513384),(1569,138553767657556),(1574,16912908409),(1578,3088737),(1579,139100904849436),(1583,105565196853312),(1586,138552693194873),(1587,16913170553),(1589,96718529974003135836135456),(1602,2454429082889721525771291916050461),(1603,136351521972281),(1606,12080586792),(1609,138551350992960),(1611,136354743648309),(1621,98964167467097),(1624,138552693170260),(1628,1085493418573504676),(1630,96718529973994889230417949),(1631,1085497267938042057),(1633,138555109572732),(1636,16913465397),(1638,1121526064957006025),(1648,130304745758765),(1666,9298212967625222496380),(1681,1139541013222301900),(1682,1153060608197492949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fea158ca7d0561 0x14843cb40fd81fa 0x3462185630d02 0xad6440879d0562) (w 0x3cc3548a010ebd 0xad42f2864b094e 0xade37580390f36 0x5428e8a310e49)) (q (w 0x1e6c15b87f10852 0x8ac0bd42b78072 0x2e643cf82b5002a 0x1d7a0bdc2b1056e) (w 0x21bc32f86a914de 0x1e6c15a813902f6 0x1e7c01c824b047e 0xadc5cc8681001a))) (q (q (w 0x1e1a0bdc6eb0562 0xad428e879f1732 0x5ec13087250562 0x8ae3be800c82f7) (w 0x2c4211fc2b102f6 0xe411f855b0346 0xac40bd8863001a 0x218c15a83e10a4a)) (q (w 0x5ee29282b102f6 0x1e7211fc55b0019 0x52158c17b0a2e 0x1d7465842238446) (w 0x5ec3ce82b10e4a 0xad62ae800c8563 0x1f9215bc5150561 0xaee3e78275088a)))) (q (q (q (w 0xa7c160c7c9068d 0x2ca14fc0b30576 0x2b6a15dc01f0582 0x802160c61301d2) (w 0xb040bc42c782ee 0x5e63e780b3088a 0x1a0c23f80e70811 0x5e4435813f05b6)) (q (w 0x54c00c87ff062a 0x11140d084eb0aae 0xa7c15d82750f9e 0xfdc2ac40e78166) (w 0xab439184e107fe 0x68413c835f05b6 0x54c008801901ce 0x13ac059829f086e))) (q (q (w 0x1f3c22281a10aae 0x13ac09682bb04ea 0xaec13a87cf088a 0xfc06a40b38622) (w 0x1d3c1738a21000a 0x8241038015040a 0x35425d86c881ab 0x81c1738203062a)) (q (w 0x12e206ac209040a 0x39e1038015040a 0xb4c06482d70039 0x1ddc0fc802d1a0a) (w 0x3014002803f0952 0x35407380150e9e 0x81c10482050406 0x81c00a8bed003b))))) (q (q (q (q (w 0x32405d87808193 0x81c00a801d040a 0x81c00a82050972 0x3262b3800c803b) (w 0xb1206ac3b91009 0x39e11480d50976 0x1aca09fc341120d 0x39a0bcc6b50072)) (q (w 0xd2c3d240e78622 0x9bc07382b0840b 0x8261ed800c840f 0x14e419189091515) (w 0xcdc1b082f70056 0x1cec196876d051e 0x1eb401c87d10376 0x2f4a13ac26f0562))) (q (q (w 0x7427289050e32 0x79c005800d09a6 0x9bc15883110a2e 0x139c1458074853f) (w 0x116c14f81051216 0x34269801d0692 0x104428b81e70016 0x242c08289b680eb)) (q (w 0x1db466689e10e32 0x1a54188831d00ea 0x1eb401c87d10eae 0x9d4038826f0562) (w 0x2c00684d30faa 0x9d600e81e70a2e 0x252c0bf860107e5 0x11e430a85d30c5a)))) (q (q (q (w 0x178c2f285eb000e 0xd1414084850986 0x106c082832310de 0x242c09987ad0526) (w 0x2784318846f0512 0xac404e801d031a 0x1f440dd875704de 0x3426987d50072)) (q (w 0xe1c28b81e70016 0x1d43d6400784ea 0xd841d8801500f2 0xe1c003876d032a) (w 0x34269801d04ea 0x1d5c34a81e70016 0xe43e8826f0562 0x2622003c5170faa))) (q (q (w 0x116c191835905ee 0x242c0e540758056 0x99c13c876d00ea 0x34269801d000e) (w 0x2c13782b103ce 0x145c3ea80390fa2 0x1a740064007941e 0x1e28e8006803b)) (q (w 0x1d63b580390ed1 0x81c00a80790295 0x2c00684d3000e 0x34920a5c51703ce) (w 0x9bc158814b077a 0x2cc15f4195800e 0x2f3c0ca85630f9e 0x9bc158814b077a)))))) (q (q (q (q (q (w 0x134c5fc85e70b96 0x34003820703ce 0x65608285170016 0x6560ca8517192d) (w 0xef40ca85631159 0x1c13782b10296 0x52e28b800b001a 0x92c0e281cb0f9d)) (q (w 0x9bc158814b0ace 0x145c005800d000e 0xac42b381ca832b 0x145c005800d04de) (w 0xaba0e2c0070296 0x81c0d7813912ba 0x7143e0844f000e 0x79c005800d09a6))) (q (q (w 0x520cac1950a2e 0x52c2b381950efe 0x34003826f0562 0x348a0cac5170016) (w 0x52c03381950b36 0x145c005800d000e 0x624003c26f0562 0x1f400685630fde)) (q (w 0x5ea033c0070a4a 0x1ada033c0670a46 0x52e00380670a3a 0x1c292807d0455) (w 0xe4065417b8296 0x1041e040cb80ce 0x36c02c80bb005a 0xfc04081b101a6)))) (q (q (q (w 0x12cc0028109029e 0xeea01fc2270e9e 0x1db201fc03f06d2 0x13e427a82f70926) (w 0x2ec49884c70856 0x1bcc02181570402 0x6dc04c8a010a5e 0x19c0a5817b007e)) (q (w 0x1c292807d001a 0xe1411a40418196 0xfc02083690bb6 0xfe033814b02f6) (w 0xc2c1c2818300dd 0x1bcc41887390162 0xb401d815f08c2 0xc5008039009e))) (q (q (w 0x80417d8560805b 0x194402c8157034a 0x12f40fc403b8132 0xb40af819905fe) (w 0x13c500828f0006 0x238c2eb40038076 0x92c00180050262 0x149403e800d039e)) (q (w 0xfc033814b000e 0xd8c314400382f6 0xee2528482805b 0xe1c1d8820f0a75) (w 0x106158873c807f 0x102021caa30025 0x7cc0534067877e 0x1f65f3823a80df))))) (q (q (q (q (w 0x2baa040c0391191 0x272c00940a78562 0x2ee16a80128163 0x3032065c77d0025) (w 0x104413940d38072 0x42601c88c281b7 0x4a098c00713e5 0xe406840138f76)) (q (w 0x52e1ae83fc81a3 0x18220afc2410aa1 0x113c2d9417b889e 0x40622b81008307) (w 0x1ec20cac1f30499 0x3dc4104199800e 0x71610587888363 0x21020f3c0071615))) (q (q (w 0x7943b942078072 0x69e0d3819e841f 0x32113c56f0019 0x15a4006422b8ac6) (w 0x8ee2b2800c846b 0x32126c5730019 0x136c0064273893e 0xa06271800c84eb)) (q (w 0x32144c4e10019 0x15d4006429f8ada 0xabe2af800c855b 0x1262006c5610019) (w 0x15342c642bb8a9a 0x2e605c80148583 0x52041c0830029 0x8f400a4237846e)))) (q (q (q (w 0xb461de8014847b 0x5208dc11b0029 0xedc00a410b8216 0xb4e05f83c4802b) (w 0x4a216ac0bf0785 0x9cc28240bf817e 0xb5e26382ae8253 0xca417b894f02c5)) (q (w 0xac01c81210fce 0x1d2a0b1c7370d42 0xb6642b851b044a 0xb6616c85230e35) (w 0x4e40cc85cd03cd 0xb8e18885a685c3 0x102175c0b115a1 0xbee4c782d9076a))) (q (q (w 0x17fc320881f18ad 0xbdc145860f0b32 0x231c1b083e10e7e 0x263c194871b1692) (w 0x1a8417d87370056 0x1b8416c80410162 0x131c1e482ae85ff 0x18543f6842d17ee)) (q (w 0xf84145860f0bee 0xca417b86a10056 0x123c0b143018e7e 0x23c18087430f16) (w 0x1cdc13882ff04c2 0x263c37080b105f6 0xb6402083290072 0x29fc07c823c82c7))))))) (q (q (q (q (q (q (w 0x60c329862d10ae 0xca404782f7079e 0x9840b182d90082 0x1b84047c2330692) (w 0x1cda138c7430e7e 0xb640208271076a 0x123c090882884e3 0xca401c873f0dc2)) (q (w 0x15e43a1826102c6 0x10439b804904e2 0x23c3a1427185b2 0x23e370873f04e2) (w 0x1cdc39f8b2507dd 0x23c463836506c2 0x58c16c80410652 0x1c6c230803c811f))) (q (q (w 0x3e44074271811e 0xe1c168813105f7 0x1c6c175832905de 0x10405886a1011e) (w 0x11a439b86e105b2 0x4c42bc837e8263 0x2112098c2d90082 0xb8617a82e10af2)) (q (w 0x1a8417082e30261 0x1b8417587370162 0xb64020832908d2 0x9c43a1808f0e36) (w 0xf6047871b007a 0x23c38d83610e19 0x102058c2d90082 0x23c38d82d90e1a)))) (q (q (q (w 0x23c1b28728811f 0xca40b1803d0162 0x1b8201ec2d90082 0xcdc4fb85f70c42) (w 0xca41b083690d42 0x1cfc1b287370516 0x662047c2d90082 0x53c38d811710ea)) (q (w 0xe4142885d07de 0x1cdc1b0803d0652 0x1041b486a106ca 0x56a058c08f05b2) (w 0x2c4002408f811e 0x1d2c60e86e1011e 0x3a40fd408f807a 0x23c3798c1c8163))) (q (q (w 0x10208bc03d0e96 0x1cfa098c2d906a2 0x14bc2b886370516 0x8cc0478217162a) (w 0x48401e874b0926 0xca422282610072 0x20b2047c1170e6e 0xb64020808f0122)) (q (w 0xf43a58c1d0262 0x68c0fc408f8dc2 0x23c5e24117801a 0x80201ec03d0e96) (w 0xd2414d408f819e 0xa2411f41318516 0x66623e823e82c7 0x1d2210bc03d0801))))) (q (q (q (q (w 0x8ce3a1803d0a26 0x9c63a3819f0e95 0x1e1c2aa82c1075d 0xa1600585250496) (w 0x13d416881d11265 0x14440db81b10e66 0x236a170c0ed0562 0x8dc2a442e38afe)) (q (w 0x15fc3e681aa85d7 0x136403642f58072 0xf2c255845f0b52 0x87c068406d833e) (w 0x422068c2f50a2e 0xbfe2bf81610462 0x34410f87e30151 0x29a45ff857f05ea))) (q (q (w 0x2a62bf82f5043e 0x10cc03583750549 0xb1425882770a0a 0x67c2bf80390f6e) (w 0x1c84162406b88ce 0x142bf806b060a 0x1ae0ad84130152 0x1ae035857f0ea1)) (q (w 0x77441a8019062d 0x34662a80ee8153 0x324a035c21f00d5 0x67c37c4277833e) (w 0xbd61bd82b4854b 0x52a158c26f0561 0x52e038809101ee 0xd6c44382030545)))) (q (q (q (w 0x88c0ef42a3820a 0x101409681e28603 0xc2e413805c860b 0x67c4bc82050a4d) (w 0x1bc41858a890016 0x7060e087a4840b 0x149c21b8459035a 0x2a24005820506b6)) (q (w 0x1c02102c6f10616 0xd2c18280910362 0x67c4bc87bf0f4a 0xc2c544805d0016) (w 0x752182c6f1044a 0x149412584ef0582 0x119c0e041d58016 0xa8a0e0c1d50f7e))) (q (q (w 0x9040d7881b048a 0xfc416483870a96 0x89402e830901de 0x1efc2e885ed0d1e) (w 0x2c241ad810503aa 0x18b418281c1035a 0x2a2433285a30cc6 0x1964411800b0616)) (q (w 0x7063d286f1040a 0x7020eac2410581 0x70602a800b0a26 0x8f4102c09103bd) (w 0x2a22151c05d0483 0x52e005808b0296 0x2c2f68cbd0109 0xfac378408581ee)))))) (q (q (q (q (q (w 0x2c04286650a26 0x5dc5af854503a6 0x50c18880cf00a6 0x2c0c02e81e3025e) (w 0x7fc544822503f2 0x2f9c49640858546 0x1bc422888ee825f 0x1c5c105812f0dca)) (q (w 0x3dc0428071172a 0x8940ff8a890422 0x154151805d0016 0x29a41be40558382) (w 0x15202ec0d5067e 0x17202ac00b00de 0x17611482ef03aa 0xb4462b831100a1))) (q (q (w 0x2c02a839e80a3 0x9cc126823e80ab 0x97c14081cc810b 0x97a042c085047e) (w 0xfaa06ac1c9049a 0x40601581011602 0x17b4226820b1015 0x1c07684710cca)) (q (w 0x50e13a823e825f 0x1c2a0bbc273055d 0x149a0e0c46d04f2 0xd0c0fb80f901a2) (w 0x11e07c804681a3 0x8ec13a81a70a89 0x2dec07f847100aa 0xaf416984a10e36)))) (q (q (q (w 0xd0c39341c98586 0x44413a41c98392 0x11e42a2806d034e 0x18b41f686590942) (w 0x94a036c3870cc6 0x8ec1e6899f0a6a 0xfcc1f682f300da 0x198c2f6862d1646)) (q (w 0x1c7c1ab88eb0cca 0x2dec07f81c9197e 0x11e4345871d0e36 0xb4c25082d5070e) (w 0xb4c14a82c3057a 0x7ea036c2c3057a 0x24418740b98172 0x3f418740838106))) (q (q (w 0xc0207ec0fb0496 0x2472041c24b0106 0x33840fc41118446 0xf2411d8176834f) (w 0x32141f68979035a 0x14441ad87c300aa 0x32f42f5862d03e6 0x1504094417781fe)) (q (w 0x25e40d682f10a7e 0xfcc1c88055086e 0x77c3d28343190a 0x18b40bb86af0116) (w 0x3f465e81f30bd6 0x1bc404180ff070e 0x4a41d783908253 0x5de0968aca8253))))) (q (q (q (q (w 0xd9c1b1807d1229 0x5dc196407d866e 0x1bc40d781e100fa 0x3f4041820b0116) (w 0x25e203ec06f0252 0x149c1c881ad00b6 0x205402a806f0696 0x3f41058c6b0bce)) (q (w 0x1abc378808301ee 0x16e54b87a500fa 0x2a0c103822b049d 0x2c3e0812d02b6) (w 0x81c218406f80b6 0x1f6115852d047e 0x5f4188816b011d 0x146c33a87970baa))) (q (q (w 0x1f43e184970852 0x1bc00283350266 0x20c10580cb0132 0xe43df81b70016) (w 0x1be02d87c101fa 0x1bc35781f10de1 0x254c44987bc80fb 0x14b41b284370eca)) (q (w 0x10a43e1822b0a5e 0x6dc005820b068a 0x16c3e080390f7e 0x7404180f701fa) (w 0x17942f487f10bf6 0x1abc18780f704aa 0x82c125807d00de 0x1efc0db800b0106)))) (q (q (q (w 0x16c3e080fd0072 0x664162405b8f4a 0x130431782c480df 0xe41308545125e) (w 0x16c3a1857b0462 0x211406580a880fb 0x151a041c2310af6 0xbdc384408f802a)) (q (w 0x4a62bd87e281fb 0x13d426682270a5d 0x9241b28049088a 0x19c42fd80f30eca) (w 0x125c02d87430852 0x1efc13086f10366 0x5ae03e87c30072 0x3c4102807d049d))) (q (q (w 0x1f602d874302d6 0x3c602d82190e85 0x14b41b5847301ba 0xe403e85870a5e) (w 0x49a03ec05b0e86 0x37612c825b037e 0x1f0202cc11b00b1 0x77203ec07d0a22)) (q (w 0x8c403440f181e2 0x16c1e3874280d3 0x3c202dc07d0f86 0x1a2202dc05b0f06) (w 0xbaa03ec2b501d2 0x1d4416240f1802a 0xc34251842304a2 0x303c0ce8258824f)))))))) (q (q (q (q (q (q (q (w 0x5ae598821f04b6 0x15ec3e0805b073d 0x148c395416b82d6 0x1fbc3cb417780b6) (w 0x1abc3e0822b02ee 0x15402d872b000e 0x45a0b5c16b0e86 0xe7c0b5411781d2)) (q (w 0x1474395416b80b6 0x16e0b587c300b6 0x16a0b5c1e90015 0x144c02d41778a32) (w 0x67601e874882fb 0x540d6c23d0a8d 0x58406587d50192 0x16a0dfc05b0a42))) (q (q (w 0x5dc0df41c98a42 0x5820dfc05b0a26 0x541eb81ad000e 0x145402041ad8192) (w 0x74e1eb86b6839b 0x1f520eac0730e65 0x6b40bb82e7003a 0x16c28981bf033a)) (q (w 0x6fe10b871a835b 0x77615a82090625 0x7ce02d851f0081 0x1ba0fbc51f00b5) (w 0x5cc02d406f9122 0xdfc037802c83ff 0x1f5418880c9075e 0x7cc0bb81ff0196)))) (q (q (q (w 0x13d410482d6805b 0x16c289802c80df 0x17b41018186805b 0x67c33288450e5e) (w 0x3b439984710192 0x3b628c81d3000e 0x17a2102c01d0935 0x9c015802504da)) (q (w 0x6bc09e81bd04aa 0xa7c06c848f089e 0x72c40187d481b3 0xc54130820b01b2) (w 0x7cc102805b01da 0xb40bb81d301ee 0xb60be81ad0466 0x1ec00380cb0d35))) (q (q (w 0x36601686e101be 0xb406c85130ded 0xe944e6402d80b6 0x3b628886f681b3) (w 0x72a0d6c0cb03a5 0x70a0dec02d055a 0xab402d888b0a3e 0x29605281bd005a)) (q (w 0x2920dec21903f1 0x44c46240a582fa 0x1daa089c25b04b2 0x1bdc3e78161023e) (w 0xab4089823e83f3 0x294016821f005a 0x16c2908732805b 0xaf402782c6814b))))) (q (q (q (q (w 0xc4416980bf019e 0x2b2c008832d016a 0x784088812d02aa 0x9843ea83690132) (w 0x7cc052808b005a 0x16c28981770d6e 0x76c00381d48023 0xda027c74b013a)) (q (w 0x5fc20a82cd0b56 0x9c01285d30c66 0x80c19189110bca 0x113c24780fd03be) (w 0x41413780390fa2 0x1c399809103e2 0x221a012c13d035e 0x1f54229835b1762))) (q (q (w 0x24402781af004a 0x41404e81db00b6 0x1c39981f1005a 0x960bb80110e96) (w 0x76c00380fb0e65 0x5dc008874b013a 0x114c1ad8c84804f 0x4d43e880390faa)) (q (w 0x1d2c0f88025004e 0x44016805b02ee 0x1c06f86de804b 0x4600880250dc2) (w 0x1f3a012c1430be1 0x5ca013c22b0476 0x8cc02d8315056e 0x1b44d5403784c2)))) (q (q (q (w 0xdc0738040809f 0x144c0ff40378022 0xc44040408b80b6 0x150c0a1877a813b) (w 0x1b1c15a409d813a 0x440c48099014b 0x84c15a40b5805a 0x13bc05a85430982)) (q (w 0xb401b80110312 0x2fe29f89fe816b 0x13bc18984c10555 0x62404580b5017e) (w 0x6244138011006e 0xb201bc0110116 0x22c04c8b2d014a 0x4401b802702f2))) (q (q (w 0x1f3c1128108806f 0x16c28980368133 0x1c1308160806f 0x2c0a052c037033a) (w 0x9040b040b5822e 0x6741378041000e 0x4402d80a5026a 0xb601b819d005a)) (q (w 0x584013854f0a5d 0xb40138099000e 0x1c13781610082 0x5f401b8011033a) (w 0x1bdc06f80a28023 0x46008802d80b6 0x29a42a2892f185d 0x16c2898010806f)))))) (q (q (q (q (q (w 0xde11d80368023 0x2661f481071539 0x28e3b5813f0f55 0x76460780d50325) (w 0x89c29640a5849a 0x151c1108080817f 0x39402c40818a8a 0x8740ec825d056a)) (q (w 0x2e44654059849a 0x6f202cc21d00b2 0x22c00880b982ae 0x3f6374854681ab) (w 0x41e2968431047d 0x3f201ac0350189 0x148c03340c58a6e 0x1f5401c87d081fb))) (q (q (w 0x89c11a87d48223 0x22c03480108227 0x1a408387d480d3 0x146406a80110226) (w 0x7ea008c17d00b6 0x1a606180b70436 0x1f3c3ce857f0211 0x30e2c381ca816f)) (q (w 0x1bd205bc21f016d 0x8b404540d5854a 0x41e008800b0276 0x16c08385190221) (w 0x19c29b801a820f 0x41c3e78043001e 0x44005813b0116 0x15fc054808080cf)))) (q (q (q (w 0x73c088823105fe 0x44005813b0116 0x1a02033c17700ce 0x2bd41188129030a) (w 0x1f3c0e781110036 0x44005813b0116 0x5f402d851900ce 0x160400a88e48037)) (q (w 0x1f3c041801b0116 0x9c40458111033e 0x5600d801100aa 0x9c42c480e30115) (w 0x19e00d801100aa 0x19c36782fd0fa1 0x4402a8271002a 0x16c28c801b0116))) (q (q (w 0x16040d380f0802b 0x44005819d046e 0x15611b808e8037 0x1eaa033c5870939) (w 0x6cc02d848f1052 0x8c40d583250dee 0x2c0ce87d503fe 0x20d2040c011002a)) (q (w 0x7fc0d58081114e 0x44005819d0faa 0x70a040c05b0a32 0x147c4458083814e) (w 0x16c28c808100b6 0x1334215817a8117 0x4400a805b089e 0x22c0248080811f))))) (q (q (q (q (w 0x312024c02d011e 0x25cc41a4081846e 0x6740e4816110f2 0x1f540d580110016) (w 0x147c041408b82ee 0x22c0ff805b0107 0x7fc0248848811f 0xa440c440a78116)) (q (w 0x10c22781b3027a 0x1744045800b033a 0x4417b81830caa 0x2a602d802d002a) (w 0x174405482910d6d 0x29c17b81830caa 0x2c0ce808f0086 0x6cc09e808b0022))) (q (q (w 0x5402d802d089e 0x6c08f81ac8087 0x10c016808b002a 0x1db40658b30802b) (w 0x67404580430092 0x2f0200dc0110016 0x161c0e5801b002a 0x2c0ce808b0086)) (q (w 0xd8404140158022 0x161c00a81610a5e 0x44005819d0086 0x560bb805b0116) (w 0x5200dc29d04bd 0x2c0ce401582fa 0x10e0b5871a805b 0xc92024c22f0ed1)))) (q (q (q (w 0x372041c7d5061a 0x46c0ae408b8b0e 0x5ca047c2570216 0x54008802d028a) (w 0x1ea008c05b02fa 0x1e7400a82610392 0x460fb817d0022 0xab40eb40158822)) (q (w 0xd9c46882da80b7 0x4422f82790342 0x2a64048010814f 0x42062c46f0021) (w 0x12ac00840dd84f2 0x3c6210801081c7 0x42083c41d0021 0x12dc008410984fe))) (q (q (w 0x44e13e80108217 0x4208bc1490021 0x107c008411b82a2 0x4d625280108253) (w 0x27a209dc5950021 0x26b4008413d802a 0x50e46d8010827f 0x420a2c9c30021)) (q (w 0x1ffc00841498e5a 0x5563bc801082a3 0x420aeccbf0021 0x100c008416b8c1a) (w 0x306060801082e7 0x420b6c16d0021 0xc40084177831a 0x43608680108063))))))) (q (q (q (q (q (q (w 0x420bdca570021 0xe8c008417d960e 0x60e230801082ff 0x420c2c45f0021) (w 0x13ac008418d8e46 0x67641780108327 0x420d3c8bd0021 0x188c00841ab8ece)) (q (w 0x6f665c8010835b 0x42043c0870021 0xbe400840138026 0x72600a852a8387) (w 0x4200fc01f0021 0xa1c00841cb87b2 0x766265801083ab 0x420efc01504c5))) (q (q (w 0xd4400841a18342 0x57e0af801083e7 0x420fbc4630021 0x13dc00841fb87c2) (w 0x816294801083ff 0x42103c5550021 0x54232414d829a 0x8263c38010802b)) (q (w 0x42109c7f50021 0x34c00842198472 0x53e0a7801081a7 0x4202fc05f0021) (w 0x40c0084221905a 0x88e14c80108207 0x42001c0030021 0xec00840b38166)))) (q (q (q (w 0x36e06d80108077 0x42115c83f0021 0x254008412b8256 0x8b61428010812b) (w 0x42117c2e30021 0x280400841c18382 0xa0c31280ee8023 0x882118c39b01f2)) (q (w 0x2ae055815b172a 0x14c204dc29d0135 0x1ec119c1830386 0x2f444ad40ab8156) (w 0x1d2211ccbd10dea 0x1ea124c6b5000e 0x93601e80038006 0x404397424f84c2))) (q (q (w 0x40636f869f0e3e 0x6b4128c1350589 0x49a0d6c1a10622 0xc440a84127846a) (w 0x332405542538342 0x86410980048157 0x4cc078425782b6 0x40439782670566)) (q (w 0x1b7403586df0e3e 0x2a40d541018312 0xb444d041ab83aa 0x6bc642888704b3) (w 0x1c7c38d845d020a 0x4044b881ab0dbe 0x6241ad82570342 0x42c09a850c8203))))) (q (q (q (q (w 0x406055810104b7 0x1c6c39781b103a1 0x95c0d584770232 0x67c0d682390422) (w 0x2ac0c4810104b6 0xb4411b854a84bb 0x97628b825c84bf 0x97c1c3807905f5)) (q (w 0x14dc10c82050106 0xbc09c81248107 0x7bc3e7808300fe 0x1b74035876b02c2) (w 0x1bdc00580eb04a6 0xc54055818904ba 0x1fe08582508017 0xdfa041c3110356))) (q (q (w 0x6aa092c0c904b6 0x4040b0831102a2 0x40600580ab024a 0x150c11c8387008d) (w 0x1ac1ad81a104be 0x8d40b1850c808f 0x11c085800b0156 0xb7411a82b50792)) (q (w 0x2c05581890202 0x68608582c4808f 0x8d40b1837f03ae 0x2020b1c007042e) (w 0x58c023825303f2 0x85c0358235024e 0x62408081cf000e 0x2e18a800b0156)))) (q (q (q (w 0x10d4212847d02f5 0x60c2968b8f0a62 0x2e0058233049a 0x64c053801902a5) (w 0x6140ad8435051e 0x2aa00cc00b04e6 0x6b4055404784ae 0x152c0a281a080d7)) (q (w 0x150c0bf82c08103 0x87c04040a780fe 0x29e0558311014e 0x2c053831900c1) (w 0x1c7c2bb86de80c3 0xbb438f41018e36 0x1a9c28b871b0086 0xb4418f814900c2))) (q (q (w 0x1ac05580a7070e 0x39402680848087 0x11c11a82b507be 0x135a026c0ab0622) (w 0x66c4da80f50916 0xd0c17b81951796 0x4fc0808c871342 0x1c9c345871f0dbe)) (q (w 0x2ac18885170e36 0x134353806b0472 0x6602380430032 0x8fc006853f0161) (w 0xee418882c50512 0x3602180190156 0x1e6200cc0830155 0x341d7836302e6)))))) (q (q (q (q (q (w 0x36055800b0032 0x1e642a58319038d 0xc440a8800b043e 0x34075800d0156) (w 0xfc424581968087 0xe640148953031e 0x83c2e585fb0c5a 0x179c2f485eb0f7a)) (q (w 0x6cc09c880701fe 0x744014c2f70682 0x10c0268749190e 0xc54017817f0f9e) (w 0x58405982530ed6 0x1d5437b87ab0032 0x5442a580470d26 0x1ba4055800d0622))) (q (q (w 0x1343a48c870052 0x1d5434985370086 0x1dac37b80b30f56 0x1f3c18a8161005e) (w 0x94c188815102fe 0x3400c80470156 0x46407580c88033 0xc440a88019012a)) (q (w 0x20c2006c0ab001a 0x2e005800d0306 0x152006c70f0e35 0xe9409f40198b02) (w 0x160410f84a30a8e 0xbe085840a8053 0x1e62021c00b1139 0x2c633404783ee)))) (q (q (q (w 0x1560438798809b 0x13602180a10099 0x186089814f0251 0x15142a383a502a1) (w 0x177c08d879880d7 0x15435a40838086 0x1e74041874904de 0x10e021800b009a)) (q (w 0x10c0c180610239 0x87404d808e809b 0x2ec02680430072 0x14c2026c043049a) (w 0x14b42c3800b06e6 0x134021824d0306 0xaf423e810c80c3 0x20e5b38435084a))) (q (q (w 0x14b4298804d00c2 0x10c0c1800b049a 0x2ba030c047009b 0x76c0c580c1069e) (w 0x40c01c800f04c2 0x37c0c185310a5a 0x10c01e826f00c2 0x2c026808d0082)) (q (w 0x228a026c04d00aa 0x10c03d85230016 0x1aa4118879280c3 0x40c026800b0f3e) (w 0x60c29682270a62 0x3ba042c043102e 0x1adc3d680f90552 0x205c04283950a36))))) (q (q (q (q (w 0x14b41138103009a 0x21602181830a62 0x1e7c3af81370d51 0x6cc22d813a810f) (w 0xbdc492862b01be 0x146c35b876d01f2 0x9840268087072a 0x40c01c800b001e)) (q (w 0x18429883370a5a 0x20c04280430306 0x2c2968531010a 0x932030c0430306) (w 0x11e0218061008e 0x1494016829f03f5 0xd3415c40838086 0x1040ed818b0926))) (q (q (w 0x3c041804700aa 0x18401e824d049e 0x10c01c800b009a 0x13602181a7008f) (w 0x13401e84ff0081 0x2c02180470026 0x3a40d181fc8017 0x87455d800a8027)) (q (w 0x5c048818c8087 0x48c661404786be 0x15600580b9009b 0x2bf2030c29302ed) (w 0x10a43358823143a 0x2fc0bb800f099a 0x147403d82690526 0x15406280390086)))) (q (q (q (w 0x18402a400f8016 0x217c07740618016 0x2fc3d684cd143a 0x3e4030879f072a) (w 0x10c00781110d6e 0x2c02a80c50a4a 0xc1a007c0550022 0x6cc5124011803e)) (q (w 0x133433c405595b2 0x17c008814d0366 0xc421b80dd04f6 0x3b4149835f0246) (w 0x152008c00b001e 0xc1c26687b50926 0x7c0218011070e 0xd7c0918031086e))) (q (q (w 0x2c0768293001e 0xa9c031840e8023 0xc418182c48063 0x2a404980f10332) (w 0xd7c18880dd031a 0xc841104031855a 0xa4c09180110062 0x12a008c00b001e)) (q (w 0x4600880318a22 0x44091819d0061 0x319427e8cc30023 0x3c03380110faa) (w 0x461c381fe801f 0xd6c29384390cb1 0x1aa018c00b0882 0xe24007404b843e))))))))) (q (q (q (q (q (q (q (w 0x38c251400f8016 0x6e087801a80ab 0x84c02fc1550009 0x18606e831102a2) (w 0x8bc37f89b1009d 0x4f439782370afe 0x13e36f82df0392 0x18e11b81410619)) (q (w 0x145c005800f009d 0x19e30b800a809f 0x1dac3d58b25016d 0x2c026800f009e) (w 0x164026c371113a 0x1a2027cc4d0f9e 0x5043dc85b90b86 0x8541cd807901f2))) (q (q (w 0x58435a86f7009e 0x31343ea800f0ed6 0x13462687cf014a 0x8d402a86a6809f) (w 0x62202ac04f009a 0x151437b80a500c6 0x5843b587cf01c6 0x3c027823500aa)) (q (w 0x19c393404f809a 0xbdc0d984f90c92 0x110438f86df06ae 0xf2426385170016) (w 0x8d409382b5047e 0x13c026800f189a 0x151c17a8150809f 0x15611a821f0946)))) (q (q (q (w 0x13c02a804f0759 0x67c626404d809a 0xa60148732809f 0x156399819f0e5d) (w 0x13409185170051 0x1eb40cf87a88053 0x33242c0804a80b3 0xa60148161009a)) (q (w 0x12e00583cf00c9 0x19f445788ff048d 0x17dc06b8ab51002 0x298c26a804b0b6e) (w 0xac0f580390d22 0xa2c1e7835901c2 0x1da43d481670016 0xe412580e10d66))) (q (q (w 0x2c007802900f6 0x147459880328097 0x12c007802900f6 0x30c014404b8016) (w 0x134291875e809b 0xa4025807b001e 0x12c10d808a80c7 0x13407e40658052)) (q (w 0x136025802900f6 0x1e7a033c0970051 0xa403d80c30a46 0x5bc0ec80d880d3) (w 0x47c2c3802f043e 0x1ec03380690032 0x18c02680290096 0x14740e9401980ca))))) (q (q (q (q (w 0xa403d804b0032 0x2c01981108033 0x64065851d0712 0xa403d8525001e) (w 0x4c15a40198016 0x641138039047e 0x4e10d800b0052 0xce01480fd00f5)) (q (w 0x89c033807d0df1 0x2f2025c0290032 0x1ee2026c00f00ce 0x1eb417b802b130a) (w 0x18e00581110d6e 0x18c09381410311 0x10c03d8525009a 0x89c297833700ce))) (q (q (w 0x12e02580290032 0xf7c16181a509b9 0x4c00d82b5047e 0xa4113804b0072) (w 0x30e2009c00b0032 0xa403d80130186 0xfd409a85428037 0x1db401782b5058a)) (q (w 0x14bc009805b001e 0x19c0148019044e 0x47c0938b18801f 0x19c0e98033001e) (w 0x32c061852d0036 0x6411380430026 0x3e0c0802900f6 0x3c39980070e95)))) (q (q (q (w 0x3c288802c8027 0x3c62f802c8033 0xa60368bb28037 0x1c292805100ba) (w 0xce007802d033e 0xcc642825918d5 0x19942f686df0892 0x1c08281f508e2)) (q (w 0x67c071835b0036 0x197401680190026 0xb2019c00f0016 0xcc020800f0a2a) (w 0xb440e54033801e 0x34439f4043847a 0x3c0168449070e 0xa5c0e5404b8016))) (q (q (w 0x1d2c37080430096 0x6432e802d0066 0x2fec0f1404b801e 0xfac33285a30296) (w 0x704203876d0df2 0x64025802d0f06 0x136007865d0066 0x80c2e8864703c5)) (q (w 0x149c04888870cca 0x1be42248c85035e 0x19740fa810506b6 0x16e007800b005a) (w 0x28e41e680ad07e5 0x6a40da85ed0c5a 0x198c34386e30dca 0x149c64289150cca)))))) (q (q (q (q (q (w 0xb1423c815d0a7a 0xd6c1c383b9074e 0x38c01681f5020a 0x197402d80430416) (w 0x13402580330032 0x321202ec00f0016 0x72c06680638892 0x13402d804300ba)) (q (w 0xd6c00c804b03ea 0x2c019865d005a 0xb413b8043801e 0x2fec1cb404b801e) (w 0x4cc2c88146809b 0x52c02681af02d2 0x6402480d50056 0x19942f685a30ba2))) (q (q (w 0x12c0fa853d0a4e 0xb4021801f0422 0x2c01984ef0cba 0x3c01681cd001e) (w 0x144626802c8067 0xb40e68073001e 0x17ec1704043801e 0x7d435285270cc2)) (q (w 0x110400d826f000e 0xcc32e86a7099a 0x3c005802d0086 0x1d2c12081cc8037) (w 0x10e007802d0032 0x197402182a10561 0xea00dc00f0036 0x12cc35682bb02e2)))) (q (q (q (w 0x82410382290582 0x149438d851d0026 0xee007800b005a 0xec01684071925) (w 0xb432e81cd001e 0x313201dc00f0066 0xb41588033045a 0x3ec007865d0076)) (q (w 0x3c32e803b0562 0x3c14b84768077 0x3c016825b0087 0x643a58031039a) (w 0xb43a389710dc2 0x6600780330cba 0x14441ad834b00b1 0x1bd40908449110e))) (q (q (w 0xc6007800b03ea 0xb941bb83790069 0xb2c24585f50702 0x271c27c84f5051a) (w 0x17ec1328021084e 0x9143f688230b86 0x178c2f285e90486 0x9541ae834b09e2)) (q (w 0x11040db8923123e 0x3dc1058031099a 0x6c01d801903ea 0x2c016865d0066) (w 0x940a14019801e 0x324c007874713a6 0x3c00c803d0e92 0x8605480f08037))))) (q (q (q (q (w 0x96020800f05b1 0x2aea00dc00f0036 0x177438d813903ce 0x6c22085270cca) (w 0x1a8401e874906b6 0x904007800b0dc2 0x3c01e811500a2 0xd6c2208b788063)) (q (w 0x3c005803d0e92 0xd600781be8067 0x89405a403b84c2 0x1fc4214874b09de) (w 0xd6c22085270cb6 0xcc38d803d0e92 0xc401d800f0016 0x3c350801b0032))) (q (q (w 0xb1200dc00f004a 0x1d24021813503ae 0x64433802f007a 0xf43a48c93001e) (w 0x1d240e6800f0036 0x1d244b8800f007a 0x58200dc00f007a 0x3c00d80030492)) (q (w 0x4e00986b6804b 0xe00d80030245 0xbe00180e70025 0x5aa018c23b0285) (w 0x17b45b5820304d6 0x1c1ad84710cca 0xb4401886a70312 0x6c012802f0032)))) (q (q (q (w 0x1b7a018c0030026 0x6c003812f035e 0xbc0128031155a 0x4fc2fd806e8063) (w 0x198422081b7090a 0x1a94238805506fe 0x74c00980070192 0xbc012801b0032)) (q (w 0xe001800b0062 0xc02085230019 0x6c01281e9001e 0xc05481bc8007) (w 0x361508002800f 0x2a009c0fb0005 0x165c005402580c6 0x1be40668036805f))) (q (q (w 0xbc37a80030032 0xd6c2888013004a 0x204a017c00d0036 0x2762017c02f0a22) (w 0x2cba018c00b0ba2 0x6c2019c003019a 0x24b201bc00b0882 0xbc01b80d50892)) (q (w 0x34009820b01ee 0x3600585110036 0xc443d680c90129 0x64288800d0696) (w 0x14440e9400d805e 0x102006c00d005e 0x6240ed40138a36 0x3400d82b10a22))))))) (q (q (q (q (q (q (w 0x360078971001e 0x24da017c2610005 0x6bc24d80378056 0xbc003876b01be) (w 0x9043ea816d020a 0xee00d800d0006 0x17ec5a583e70661 0x162c2f185e90c2a)) (q (w 0x37c059849b094e 0xbc01d87cf0f56 0x6c00182410faa 0x31c00d403b801a) (w 0x5440ea403d801a 0x1f5400680030622 0x2dac2f287f10852 0xf400680070f9e))) (q (q (w 0x6c017803b0416 0x82c0828936800f 0xac00d802f035e 0xec003876b01be) (w 0x1e0068003007a 0x834006803700e9 0xbc00d81f1020a 0x2d2c1f381ec806f)) (q (w 0x17ec01b858b01e6 0x129c2f185e90c2a 0x59c0f8802f0372 0xc0f9801b01be) (w 0xde00580070072 0x179c2fc860f0f59 0xac0f8810504aa 0x1db45d8800b05ee)))) (q (q (q (w 0x37c0dc80370222 0xc048824103e6 0xe400d802f001a 0x7840014039800e) (w 0x8aa01dc0030152 0x10608b831101b6 0x1db4188807f0455 0x61c2f385bb15ae)) (q (w 0x1c45ca81170082 0x37c01b81f30076 0xc00380390416 0x1eaa003c01b005e) (w 0xde0038345001a 0xd1401b81f30ec1 0x77a003c00706b2 0x2a2c0ac8a370012))) (q (q (w 0x14ec1c586ab0516 0x1fb43f885f905d2 0x254c324864b0c9a 0x6dc18a820d0926) (w 0x110c17b801b005e 0x5e435a81f30d46 0x1244005800d000e 0x7cc35181890d6e)) (q (w 0x1e00680070d6a 0x622004c00f0026 0x4e00d80070562 0x1c009800903b5) (w 0xe3c0004007801e 0x14ec03b84c904f6 0x59427a803f00ae 0x2cc3f885bb0bf6))))) (q (q (q (q (w 0x124c2f285e70bd2 0x3dc0e280df0372 0x7c023835f0f9e 0xbc10680070006) (w 0x343aa86930036 0x82000c00b007a 0x4c4133831101a6 0xf400180310bfe)) (q (w 0xbc0d780b30f9e 0x1eac019802b0036 0x2c00680010ed6 0xa6c51d85f68013) (w 0x5c0e1832d04ce 0xac221828b0006 0xcc00484ef08ea 0x43b580070f56))) (q (q (w 0xac206800b001a 0x6dc01e820d0066 0x1dac004802f0036 0x952000c00d0002) (w 0x1c404880f7166a 0xf400481b70002 0xbc00d820d0006 0x60038019003a)) (q (w 0x34004c01d0d69 0x22009c019000e 0x1c00680190002 0x7141c381908003) (w 0x7c023818d0f9e 0xf43d583490ed6 0xcdc001802f001a 0x74003801b0002)))) (q (q (q (w 0x2f62004c0070032 0x5e00687cf003e 0xbc41538023013d 0x37c21b82931696) (w 0x1c419b80dd0446 0x17ec2f385bb172a 0x3dc01e82550bd2 0xbc00d820d036e)) (q (w 0x240488001002e 0x345ec800b0006 0x1c00c801d0002 0x32440140018026) (w 0x3400180190faa 0x6400e80070002 0xa7c0ee4001800e 0x3400082b10d6a))) (q (q (w 0x600d8019000e 0xe000819d0245 0x3c000819d0499 0x41b3818c800f) (w 0x374095805e8013 0x3c62f400d8432 0x5e0288c4c8027 0xc39980291919)) (q (w 0x5c399815f000e 0x145c35380070006 0xb440e881ca802f 0x1a9c00380030e66) (w 0x32ac01240198a2e 0x4c00b80190037 0x5e0078c8d16f6 0x12544a583a10131)))))) (q (q (q (q (w 0x198c4da86150c5a 0xa2c26784c90cb2 0x1c7c080847105ee 0xb4439380090686) (w 0x1c74345873300a2 0x11240038003062a 0x11400b8c8d16f6 0x4007800b006a)) (q (w 0x80c00840198a2e 0x4607f8a410bc2 0x4428b800d0e3d 0x112401a81bb189a) (w 0x6400b8c8d16f6 0x4a006c00b001e 0x2dec00c800d0036 0x272006c00f191a))) (q (q (w 0x1f5401687cf004e 0x3c0038003001a 0x1c00686f68023 0xb3c1c680148027) (w 0x63c4a980a30992 0x17a42f585fb0c5a 0x110c00988070376 0x14403080ff0ed6)) (q (w 0x1f543aa874902c2 0x440038003001a 0x20200ac00f0016 0xc5437481d104d6) (w 0x1c00680030faa 0x179c2e582be8007 0x4c05981e5100e 0xc3a48011002a)))) (q (q (q (w 0x3c003800d02c2 0x41a001c001033a 0x11d4002807f025a 0x67c1d7800902e6) (w 0xd8c0038311189a 0x2600580010006 0x36001804f0d4d 0x33a008c12d02f9)) (q (w 0x120c10082bb00a6 0xc44162813f02ea 0x1462680110212 0x11400684ef0112) (w 0x494000800b0012 0x67428b8003189a 0x1c66440058002 0x492003c00502c2))) (q (w 0x3c002802d0006 0xc0ce80068007 0x55c00540018002 0x80400083848007) (w 0x6 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h58 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z2480,Z3661⟩,⟨Z477,Z1756,(R u101 Z2742 101),Z3885⟩,⟨Z775,Z2034,Z2897,Z4003⟩,⟨Z1103,(R u105 (R u101 Z2313 101) 105),Z3306,Z4123⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u93 Z1531 93),(R (R Z2592 u113 113) u122 122),Z3754⟩,⟨(R Z568 u11 11),Z1845,Z2781,Z3945⟩,⟨Z801,(R u105 Z2150 105),(R u58 (R u57 Z2955 57) 58),Z4023⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2354,Z3335,Z4139⟩⟩,⟨⟨Z291,Z1552,Z2652,Z3810⟩,⟨Z667,(R u101 Z1896 101),Z2802,Z3965⟩,⟨Z879,Z2228,Z3204,Z4072⟩,⟨Z1217,Z2376,Z3439,Z4155⟩⟩,⟨⟨(R u71 Z362 71),(R Z1658 u92 92),Z2675,Z3862⟩,⟨(R u7 Z719 7),(R u37 (R u7 Z1962 7) 37),Z2843,(R Z3984 u84 84)⟩,⟨(R Z992 u19 19),Z2261,(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z4106 u107 107)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2434 u107 107),Z3613,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1513,Z2484,Z3668⟩,⟨Z481,Z1765,Z2755,Z3901⟩,⟨Z785,Z2054,Z2908,Z4008⟩,⟨Z1109,Z2330,Z3310,Z4127⟩⟩,⟨⟨Z160,(R u93 Z1535 93),(R (R (R Z2616 u19 19) u49 49) u59 59),Z3760⟩,⟨Z572,Z1868,Z2788,Z3951⟩,⟨Z808,Z2158,Z3095,Z4027⟩,⟨Z1184,Z2362,Z3373,(R Z4143 u107 107)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1579 u27 27) u29 29),Z2656,Z3826⟩,⟨Z682,(R u37 Z1907 37),Z2807,Z3970⟩,⟨Z899,Z2232,(R Z3208 u125 125),Z4076⟩,⟨Z1228,Z2382,Z3509,Z4159⟩⟩,⟨⟨(R u71 Z368 71),Z1723,Z2681,Z3868⟩,⟨(R u71 Z746 71),(R u101 (R u71 Z1988 71) 101),Z2856,(R Z3989 u84 84)⟩,⟨Z996,Z2265,Z3294,Z4110⟩,⟨Z1407,(R Z2456 u64 64),Z3617,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1517,Z2541,Z3696⟩,⟨Z485,(R (R Z1814 u67 67) u97 97),Z2767,Z3931⟩,⟨Z791,(R u121 (R u105 Z2096 105) 121),(R u58 (R u57 Z2947 57) 58),Z4012⟩,⟨Z1127,Z2340,Z3318,Z4131⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1539,(R u83 Z2627 83),Z3764⟩,⟨(R u75 Z579 75),(R u37 Z1875 37),Z2793,Z3955⟩,⟨(R u83 (R u65 Z849 65) 83),(R (R (R Z2193 u11 11) u41 41) u59 59),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4031⟩,⟨Z1194,Z2368,Z3385,Z4147⟩⟩,⟨⟨(R u71 Z322 71),(R Z1630 u64 64),Z2661,Z3830⟩,⟨Z694,(R u101 Z1932 101),Z2815,Z3974⟩,⟨Z910,Z2236,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4091⟩,⟨Z1305,Z2389,Z3515,Z4163⟩⟩,⟨⟨Z440,Z1737,Z2690,Z3877⟩,⟨Z764,Z2011,Z2869,(R Z3993 u84 84)⟩,⟨(R u93 Z1058 93),(R Z2270 u107 107),Z3298,Z4114⟩,⟨Z1411,(R Z2460 u64 64),Z3632,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u93 Z1527 93),Z2580,Z3721⟩,⟨(R u91 (R u75 Z525 75) 91),Z1839,Z2772,Z3939⟩,⟨Z797,(R u105 Z2144 105),(R u58 (R u57 Z2951 57) 58),Z4016⟩,⟨(R u7 Z1143 7),Z2344,Z3327,Z4135⟩⟩,⟨⟨(R Z270 u5 5),Z1543,Z2648,Z3787⟩,⟨(R u93 Z628 93),(R u101 Z1889 101),Z2797,Z3959⟩,⟨Z875,Z2224,Z3178,Z4068⟩,⟨Z1199,Z2372,Z3433,Z4151⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1654 u92 92) u95 95),Z2665,Z3858⟩,⟨Z703,(R u101 Z1937 101),Z2833,Z3978⟩,⟨(R u91 (R u83 Z954 83) 91),Z2241,(R (R Z3258 u123 123) u125 125),Z4101⟩,⟨Z1331,Z2404,Z3568,Z4167⟩⟩,⟨⟨Z452,Z1752,Z2700,Z3881⟩,⟨Z771,Z2029,(R Z2884 u64 64),(R Z3997 u84 84)⟩,⟨Z1076,(R u37 Z2291 37),Z3302,Z4118⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),Z2464,Z3654,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1500,Z2481,Z3663⟩,⟨Z478,Z1757,(R (R Z2748 u113 113) u125 125),Z3886⟩,⟨Z776,Z2048,Z2903,Z4005⟩,⟨Z1104,(R u101 Z2317 101),Z3307,Z4124⟩⟩,⟨⟨Z141,(R u93 Z1532 93),(R Z2593 u122 122),Z3756⟩,⟨(R Z569 u11 11),Z1860,Z2783,Z3948⟩,⟨Z802,(R u105 Z2152 105),(R u58 (R u57 Z2956 57) 58),Z4024⟩,⟨(R u71 Z1171 71),Z2356,Z3339,(R Z4140 u107 107)⟩⟩,⟨⟨(R Z296 u69 69),Z1562,Z2653,Z3816⟩,⟨Z675,(R u101 Z1901 101),Z2803,Z3966⟩,⟨Z882,Z2229,(R (R Z3205 u122 122) u125 125),Z4073⟩,⟨Z1222,Z2377,Z3452,Z4156⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1666 1) 37),Z2676,Z3863⟩,⟨(R u75 (R u71 Z736 71) 75),(R u37 (R u7 Z1971 7) 37),Z2850,(R Z3985 u84 84)⟩,⟨(R Z993 u19 19),Z2262,Z3291,Z4107⟩,⟨(R (R Z1339 u89 89) u122 122),Z2435,Z3614,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1514,Z2485,Z3670⟩,⟨Z482,Z1773,Z2757,Z3903⟩,⟨Z787,Z2058,Z2909,(R Z4009 u107 107)⟩,⟨Z1113,Z2332,Z3314,Z4128⟩⟩,⟨⟨Z161,(R u93 Z1536 93),(R (R (R Z2618 u19 19) u49 49) u59 59),Z3761⟩,⟨(R u75 Z573 75),Z1869,Z2790,(R Z3952 u107 107)⟩,⟨Z811,Z2161,(R (R Z3099 u122 122) u123 123),Z4028⟩,⟨Z1187,Z2365,Z3375,(R Z4144 u107 107)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1606,Z2657,Z3827⟩,⟨Z684,(R u37 Z1908 37),Z2808,Z3971⟩,⟨Z907,Z2233,(R (R Z3209 u122 122) u125 125),Z4077⟩,⟨(R Z1229 u84 84),Z2383,Z3510,Z4160⟩⟩,⟨⟨(R u71 Z369 71),Z1726,Z2684,Z3873⟩,⟨(R u75 (R u71 Z749 71) 75),(R u101 (R u71 Z1997 71) 101),Z2857,(R Z3990 u84 84)⟩,⟨Z1023,Z2266,Z3295,Z4111⟩,⟨Z1408,Z2457,Z3618,Z1408⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1518,Z2560,Z3708⟩,⟨Z486,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2768,Z3933⟩,⟨Z794,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R u58 (R u57 Z2948 57) 58),Z4013⟩,⟨Z1128,Z2341,Z3321,(R Z4132 u107 107)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1540,(R u83 Z2639 83),Z3776⟩,⟨Z583,(R u37 Z1879 37),Z2794,Z3956⟩,⟨Z864,(R (R (R Z2194 u11 11) u41 41) u59 59),(R (R Z3103 u92 92) u123 123),Z4032⟩,⟨Z1195,Z2369,Z3386,Z4148⟩⟩,⟨⟨(R u71 Z330 71),(R Z1631 u64 64),Z2662,Z3831⟩,⟨Z699,(R u101 Z1933 101),Z2817,Z3975⟩,⟨(R Z911 u84 84),Z2238,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4095⟩,⟨(R u58 Z1306 58),Z2392,Z3528,Z4164⟩⟩,⟨⟨Z441,Z1749,(R Z2696 u84 84),Z3878⟩,⟨Z765,Z2022,(R Z2880 u64 64),(R Z3994 u84 84)⟩,⟨(R u93 Z1064 93),(R Z2271 u107 107),Z3299,Z4115⟩,⟨Z1412,(R Z2461 u64 64),Z3635,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u93 Z1528 93),(R (R Z2588 u113 113) u122 122),Z3722⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z1842,Z2777,(R Z3940 u84 84)⟩,⟨Z798,(R u105 Z2145 105),(R u58 (R u57 Z2952 57) 58),Z4019⟩,⟨(R u7 Z1149 7),Z2345,Z3328,Z4136⟩⟩,⟨⟨Z285,Z1544,Z2649,Z3789⟩,⟨(R u93 Z635 93),(R u101 Z1891 101),Z2798,(R Z3960 u84 84)⟩,⟨Z876,Z2225,(R (R Z3182 u61 61) u64 64),Z4069⟩,⟨Z1200,Z2373,Z3434,Z4152⟩⟩,⟨⟨Z334,(R (R Z1655 u92 92) u95 95),Z2666,Z3859⟩,⟨Z704,(R u101 Z1939 101),Z2834,Z3979⟩,⟨(R u91 (R u83 Z958 83) 91),Z2242,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4103⟩,⟨(R (R Z1335 u89 89) u92 92),Z2411,Z3569,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z453,Z1753,(R u37 Z2703 37),Z3882⟩,⟨Z772,Z2030,(R Z2885 u64 64),(R Z3998 u84 84)⟩,⟨Z1097,(R u101 Z2304 101),Z3303,Z4119⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2465,Z3656,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1511,Z2482,Z3665⟩,⟨Z479,Z1758,Z2753,Z3897⟩,⟨Z777,Z2049,Z2906,Z4006⟩,⟨Z1106,(R u105 (R u101 Z2320 101) 105),Z3308,Z4125⟩⟩,⟨⟨Z155,(R u93 Z1533 93),Z2594,Z3758⟩,⟨(R Z570 u11 11),Z1865,Z2784,Z3949⟩,⟨Z803,Z2154,Z3052,Z4025⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2358,Z3341,(R Z4141 u107 107)⟩⟩,⟨⟨(R u7 Z306 7),Z1563,Z2654,Z3823⟩,⟨Z676,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2804,Z3968⟩,⟨Z895,Z2230,(R (R Z3206 u122 122) u125 125),Z4074⟩,⟨Z1223,Z2379,Z3458,Z4157⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1672 1) 37),Z2678,Z3864⟩,⟨(R u71 Z740 71),(R u37 (R u7 Z1973 7) 37),Z2853,(R Z3987 u84 84)⟩,⟨(R Z994 u19 19),Z2263,Z3292,Z4108⟩,⟨Z1405,Z2436,Z3615,Z1405⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1515,Z2486,Z3689⟩,⟨Z483,Z1787,Z2764,Z3921⟩,⟨Z788,Z2059,Z2910,Z4010⟩,⟨Z1120,Z2333,Z3315,Z4129⟩⟩,⟨⟨Z178,Z1537,(R (R Z2619 u19 19) u59 59),Z3762⟩,⟨(R u75 Z576 75),Z1870,Z2791,Z3953⟩,⟨(R u83 (R u65 Z840 65) 83),(R Z2169 u122 122),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4029⟩,⟨Z1189,Z2366,Z3382,(R Z4145 u107 107)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1628 u64 64),Z2659,Z3828⟩,⟨Z688,(R u37 Z1912 37),Z2811,(R Z3972 u107 107)⟩,⟨Z908,Z2234,Z3211,Z4078⟩,⟨(R Z1231 u84 84),Z2385,Z3512,Z4161⟩⟩,⟨⟨(R u71 Z370 71),Z1734,Z2685,Z3874⟩,⟨Z758,(R u101 (R u71 Z1999 71) 101),Z2858,(R (R Z3991 u84 84) u107 107)⟩,⟨(R u93 Z1051 93),Z2268,Z3296,Z4112⟩,⟨Z1409,(R Z2458 u64 64),Z3619,Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1519,(R Z2564 u49 49),Z3716⟩,⟨(R Z487 u73 73),Z1818,Z2769,Z3935⟩,⟨Z795,Z2117,(R u58 (R u57 Z2949 57) 58),Z4014⟩,⟨Z1129,Z2342,Z3322,Z4133⟩⟩,⟨⟨Z261,Z1541,(R (R Z2641 u113 113) u123 123),Z3780⟩,⟨(R Z598 u92 92),(R u37 Z1880 37),Z2795,Z3957⟩,⟨Z865,(R (R Z2195 u11 11) u59 59),(R (R Z3104 u92 92) u122 122),Z4033⟩,⟨Z1196,Z2370,Z3390,Z4149⟩⟩,⟨⟨(R u71 Z331 71),(R Z1632 u64 64),Z2663,Z3832⟩,⟨Z700,(R u101 Z1934 101),Z2824,Z3976⟩,⟨(R Z913 u84 84),Z2239,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4097⟩,⟨(R u58 Z1307 58),Z2394,Z3534,Z4165⟩⟩,⟨⟨Z443,Z1750,(R Z2698 u84 84),Z3879⟩,⟨Z768,Z2025,(R Z2881 u64 64),(R Z3995 u84 84)⟩,⟨(R u93 Z1067 93),(R Z2272 u107 107),Z3300,(R Z4116 u107 107)⟩,⟨Z1413,Z2462,Z3651,Z1413⟩⟩⟩,⟨⟨⟨Z87,(R u93 Z1529 93),(R (R Z2589 u113 113) u122 122),Z3724⟩,⟨Z546,Z1843,Z2778,Z3941⟩,⟨Z799,(R u105 Z2147 105),(R u58 (R u57 Z2953 57) 58),Z4020⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2348,Z3331,Z4137⟩⟩,⟨⟨Z287,Z1545,Z2650,Z3791⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1892 101),Z2799,Z3961⟩,⟨Z877,Z2226,Z3199,Z4070⟩,⟨Z1201,Z2374,Z3436,Z4153⟩⟩,⟨⟨(R u7 Z339 7),(R Z1656 u95 95),Z2667,Z3860⟩,⟨(R u7 Z713 7),(R u101 Z1941 101),Z2837,(R Z3980 u84 84)⟩,⟨(R u91 (R u83 Z961 83) 91),Z2243,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4104⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2418,Z3570,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z454,Z1754,(R u101 Z2729 101),Z3883⟩,⟨Z773,Z2031,Z2887,Z3999⟩,⟨Z1098,(R u105 (R u101 Z2307 101) 105),Z3304,Z4120⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),Z2467,Z3658,(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1512,Z2483,Z3666⟩,⟨Z480,(R Z1760 u97 97),Z2754,(R Z3899 u84 84)⟩,⟨Z778,Z2051,Z2907,Z4007⟩,⟨Z1107,Z2329,Z3309,Z4126⟩⟩,⟨⟨Z158,(R u93 Z1534 93),(R (R Z2615 u49 49) u59 59),Z3759⟩,⟨(R Z571 u11 11),Z1866,Z2786,Z3950⟩,⟨Z804,Z2156,(R (R Z3077 u59 59) u64 64),(R Z4026 u107 107)⟩,⟨Z1182,Z2361,Z3372,(R Z4142 u107 107)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1574 u27 27) u29 29),Z2655,Z3825⟩,⟨Z678,(R u37 Z1906 37),Z2806,Z3969⟩,⟨Z897,Z2231,(R (R Z3207 u122 122) u125 125),Z4075⟩,⟨Z1224,Z2380,Z3508,Z4158⟩⟩,⟨⟨(R u71 Z367 71),Z1712,Z2679,Z3866⟩,⟨(R u75 (R u71 Z742 71) 75),(R u37 (R u7 Z1974 7) 37),Z2855,(R Z3988 u84 84)⟩,⟨(R Z995 u19 19),Z2264,Z3293,Z4109⟩,⟨Z1406,Z2437,Z3616,Z1406⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1516,Z2487,Z3691⟩,⟨Z484,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2766,Z3927⟩,⟨Z790,Z2060,Z2911,Z4011⟩,⟨Z1126,Z2339,Z3316,Z4130⟩⟩,⟨⟨Z182,Z1538,Z2626,Z3763⟩,⟨(R u75 Z577 75),(R u37 Z1873 37),Z2792,Z3954⟩,⟨(R u65 Z843 65),(R (R Z2191 u41 41) u59 59),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4030⟩,⟨Z1193,Z2367,Z3384,(R Z4146 u107 107)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1629 u64 64),Z2660,Z3829⟩,⟨Z690,(R u37 Z1913 37),Z2813,Z3973⟩,⟨Z909,Z2235,Z3231,(R Z4087 u107 107)⟩,⟨Z1288,Z2388,Z3514,Z4162⟩⟩,⟨⟨Z386,Z1735,Z2687,Z3875⟩,⟨Z761,(R u101 (R u71 Z2000 71) 101),Z2859,(R Z3992 u84 84)⟩,⟨(R u93 Z1054 93),Z2269,Z3297,Z4113⟩,⟨Z1410,(R Z2459 u64 64),Z3620,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1520,Z2579,Z3719⟩,⟨(R Z488 u73 73),Z1822,Z2771,Z3937⟩,⟨Z796,(R Z2139 u41 41),(R u58 (R u57 Z2950 57) 58),Z4015⟩,⟨(R u7 Z1139 7),Z2343,Z3324,Z4134⟩⟩,⟨⟨(R Z269 u5 5),Z1542,Z2647,Z3784⟩,⟨Z599,(R u37 (R Z1888 u5 5) 37),Z2796,Z3958⟩,⟨Z866,Z2223,Z3158,Z4067⟩,⟨Z1197,Z2371,Z3432,Z4150⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1653 u92 92) u95 95),Z2664,Z3854⟩,⟨Z701,(R u101 Z1936 101),Z2832,Z3977⟩,⟨(R Z914 u84 84),Z2240,(R (R Z3236 u59 59) u64 64),Z4099⟩,⟨(R Z1309 u25 25),Z2401,Z3564,Z4166⟩⟩,⟨⟨Z451,Z1751,(R Z2699 u84 84),Z3880⟩,⟨Z770,Z2028,Z2882,(R Z3996 u84 84)⟩,⟨(R Z1072 u69 69),(R u37 Z2278 37),Z3301,(R Z4117 u107 107)⟩,⟨Z1414,Z2463,Z3652,Z1414⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u93 Z1530 93),(R (R Z2591 u113 113) u122 122),Z3742⟩,⟨(R Z567 u11 11),Z1844,Z2780,Z3942⟩,⟨Z800,(R u105 Z2148 105),(R u58 (R u57 Z2954 57) 58),Z4022⟩,⟨(R u71 Z1165 71),Z2349,Z3333,Z4138⟩⟩,⟨⟨Z290,Z1546,Z2651,Z3792⟩,⟨Z652,(R u101 Z1895 101),Z2800,Z3962⟩,⟨Z878,Z2227,Z3200,(R Z4071 u107 107)⟩,⟨Z1210,Z2375,Z3437,Z4154⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1657 u92 92) u95 95),Z2674,Z3861⟩,⟨(R u7 Z714 7),Z1957,Z2841,(R Z3981 u84 84)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2260,(R (R Z3262 u95 95) u123 123),Z4105⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2430 u107 107),Z3610,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨Z456,Z1755,(R u101 Z2736 101),Z3884⟩,⟨Z774,Z2033,Z2892,Z4002⟩,⟨Z1102,(R u101 Z2311 101),Z3305,Z4121⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2475,Z3660,(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
