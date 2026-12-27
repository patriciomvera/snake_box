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
private def p2481618 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0x1f6e3c983430f29 0x1f761a1835b0d55 0x1f7e1c683cb07d9 0x1f8617a839907e5) (w 0x43608e810d00b1 0x151208ec66f0bad 0xebc2a147e38462 0x164c32b86048fcb)) (q (w 0x184a3f3c001056e 0x112437246138cde 0x168c2f647e98ece 0x18d632886348bdb) (w 0x164e00085950b25 0x19742cac65f0bcd 0x1fb633c86368fd7 0x19b23f7c3690a5d))) (q (q (w 0x1fce2f287f18cde 0x1fd6257814d0839 0x16d23fbc39b07d9 0x64a2cdc04b0b36) (w 0x88c0f14193807a 0x1fe604881e28b6b 0x16e2091c12300b1 0x17722ebc5d70cde)) (q (w 0xd2c3b045dd8b46 0x1ff633c85e28ff7 0x185a3ffc4b70589 0x200e33e88018cbe) (w 0x12402c3bd0a95 0x20260a4880782a2 0xfb2405c0f704a9 0x133427a480d879e)))) (q (q (q (w 0x169430a8330901f 0x204e31b84289023 0x1240ac65f0cb9 0x197c33e48178032) (w 0x7c412948198c72 0x167c30b83309037 0x39c0fd481d8cfa 0x27440fc09b044a)) (q (w 0x208e33c86769043 0x22c412c22503bd 0x1d7c41086a3104f 0x1d94290851f0e3e) (w 0x20ae40481dc9053 0x22c416c80903c1 0x145c3af871f105f 0xfb2418c76b0a2a))) (q (q (w 0x20c2419c39501fe 0x77a418c8290af2 0x20de04588358462 0x202441cc22503b9) (w 0x18e241ec8291077 0x206421446398cbe 0x1d8426683cf0aa2 0x14c421b84610ece)) (q (w 0x158c1b487690ede 0x148c3b5875f0aee 0x1d8c41e871f0a2e 0x952418c8291062) (w 0x171c2f1816103a6 0x6ec21486370b4a 0x11843b386e5099a 0x74e28b876b086e))))) (q (q (q (q (w 0x15440ea84f104a9 0x189433e80a307e2 0x16942cf85b70bc6 0xf3c19886150c2e) (w 0x74c29883370ec2 0x79c08285170ed6 0x7563fe867683a7 0x1dbc3b181d30e6d)) (q (w 0x158c2bc857b0ed2 0x20a428b876b0aee 0x154a0e9c8310d46 0x20f438f44f183aa) (w 0x5340ee41d383a6 0x19de41186488b4b 0xf3c3fec4f50aa2 0x1dbc3b18829899a))) (q (q (w 0x1d9c21b856f0b0e 0x1d94235876908c2 0x1db4288876b0a32 0x15b43b7483183a6) (w 0x13d41cd84cd0ec6 0x1684336864f0a76 0x9542f285e90b3a 0x20c439b80f703e2)) (q (w 0x1b942308767086e 0x14643b2846b0ed2 0x74c3b685110ed6 0x1cdc11687028b3b) (w 0x192a418c1bb0366 0x16743b0483d8fe2 0x20fe19184208b3b 0x1da4418859d090a)))) (q (q (q (w 0x774101846b0dca 0x244362808b0d46 0x1c7c288876b03c2 0x1d9428d875f0a3a) (w 0x16760e9876d0a32 0x167420f83290a61 0x1d7c28e871f03c2 0x1dac28c87650a36)) (q (w 0x16760e9876d0a22 0x19b6336866f0c4d 0x18b2418c3690a61 0x21062f5862d8c5e) (w 0x1d9438f88090b39 0x74c3b685190a3a 0x1676230852c83a7 0x14aa421c3bd0a8d))) (q (q (w 0xc6c20f484588d6 0x1464112876c908f 0x21260f088090eca 0x180a425c2c30789) (w 0x12c15b85af0cd2 0x213e26784c9109b 0x21240e9831d0a5d 0x214633c86489093)) (q (w 0x77c429c12d102d 0x212442bc1dd10ab 0x216607480bc9093 0xb1242dc80903c5) (w 0x151425282db06fa 0x1db40e9875d0a8e 0x1d7c28f87650a36 0x208c312485d9092)))))) (q (q (q (q (q (w 0x1db4112885c90bf 0x2126424875f0a36 0x1ffa42ec4610a55 0x13c412647ff894a) (w 0x21861b787aa89e3 0x1e543d0856d0f39 0x1ccc2bd873090c7 0x159c3a048658e36)) (q (w 0x21a63b9805890cf 0x21ae1b783670f39 0x14d2436c57b0a69 0x4742f245358af2) (w 0x11bc298486f83ae 0x21ce25c854490e3 0x18a22e9c66f0ba5 0x21d61f9859f8b3e))) (q (q (w 0x77243bc4b30a89 0x19bc31948798462 0x21ee13c841e8c67 0x21b22e2c5a30b89) (w 0xbac155487d86de 0x16842ec487f85d2 0x220e2b4855a9103 0x952442c4030251)) (q (w 0x168433048878fd6 0x148429187969113 0x223626e855a9117 0x150a447c23b03b9) (w 0x150a448c2d905ae 0x170a449c485070e 0x51444745c38cde 0x53425c841c8cdf)))) (q (q (q (w 0x225e0a281e2912b 0x147c39548998476 0x222e44587251137 0x227639885230f39) (w 0x1c5a44fc36f0a65 0x1e7a450c2050412 0x229629188a38a3a 0x18da453c5630a55)) (q (w 0x8dc2a3463790a2 0xc0c2074851877a 0x22ae238852a9153 0x1552456c22b0a8d) (w 0x21bc12a48af879e 0x22c62b1854690df 0xada459c22103f5 0x15a42a246038c06))) (q (q (w 0x22de26684f2916b 0x7e245cc2790835 0x2e40fd48bb82da 0x22fe45d8059117b) (w 0xa62442c0e31109 0x1422460c29b00be 0x155a461c2e905de 0xada2abc4cd079e)) (q (w 0x1622c8c5910c02 0xb12462c069033e 0x232625088c78962 0x232e0e481c100b1) (w 0x1b32466c21f0a8d 0x127c20d48cf868e 0x234e18882c491a3 0x10d246ac09900b1))))) (q (q (q (q (w 0x128428248d789b2 0x236e255854291b3 0x21ea46ec4db0ab5 0xd1c36288df88c6) (w 0x1b2c28986d10d9a 0x115c36a48e18a2a 0x107413c84ab0d8a 0x144436c8437083e)) (q (w 0x145436585130da2 0x2396118854691c7 0x202447188e10a4d 0x144c36885170d7e) (w 0x129425b88d291c3 0x1b4428886d90d92 0x108428a86cb0a26 0x149a469c5130da2))) (q (q (w 0x9e43628447119e 0x144c36888e10da6 0x202446985150d96 0x145c28986bf0da2) (w 0x53c0a38004919f 0x16cc32285de91a7 0x92602582490b67 0x18522efc21903b9)) (q (w 0x199c2d346158cf2 0xbf415b80370c02 0x1614296460185ea 0x2f2470c46b0c8b) (w 0x238e100831101ce 0xa72473c35d0a4d 0x149a474c45b05ee 0x44409148eb86ae)))) (q (q (q (w 0x8a40b881908223 0x6462ca85ba8247 0x16fa476c27d083d 0x28c33185bf8c5e) (w 0x165c30348ef8a4e 0x4ec0b44597856e 0x23c613f84208c0f 0x14ba479c2dd01b5)) (q (w 0xac05448f586da 0x14aa47cc35311ef 0x3e447b48fb88de 0xd4408280a291fb) (w 0x24061b7853091ff 0x240e2e686510b79 0x7c401581690152 0x181415b49058376))) (q (q (w 0x241e17b83f28c0b 0x172a484c5950bf1 0x15e43dd45958b2a 0x243622f841c9217) (w 0x172a487c14d03c5 0x16540b445cb8cbe 0x244e2bd852c9223 0x3fc443c8870a4d)) (q (w 0x16862d085cc922b 0x173248bc36f0a5d 0x11a429548899112 0x246e04881de9233) (w 0x245248ec08b03bd 0x247e1ad81f5036e 0x12a2ebc5d70151 0x79c3a645af8b5e))))))) (q (q (q (q (q (q (w 0x6dc0fa88869243 0x168e2d185c09247 0x23f22ddc65f0b75 0x8b40ee45c186b2) (w 0x24961ac890691fb 0x162493c0f907e5 0x10aa0e1c1c3037e 0x22042e649298516)) (q (w 0x220630a85c68b9b 0x24ae238836b0a65 0xbdc29388750cb9 0x24b60d7888690eb) (w 0xcb2497c2f90539 0x152a498c3b106be 0x5dc1004933890a 0x29c0c88254926b))) (q (q (w 0x5042278168926f 0x182e30582b69273 0x171a49dc2090e99 0x12c42a1493d8fda) (w 0x167e2cf8616927f 0x18542fb461787da 0xa644a1c32f1283 0x251e221828b128b)) (q (w 0x19324a4c4dd0869 0x17ca32ec65d0cbe 0x45406d45f38cae 0xf2c1974657807a) (w 0x253624081769297 0x106a4a7c33d0f45 0xbdc27d495188da 0x255616183c092a7)))) (q (q (q (w 0x125e24b84930f7d 0x255e17782e90a19 0x1fa422e84470de5 0x50c09c86f08fd3) (w 0x256e22b86e492b3 0x143c16d847d0589 0x17340b0450d8a1a 0x19e633c881292bb)) (q (w 0x7ea409c0ed04b9 0xd3c4a7495f86fe 0x25860a0870e929f 0xd3e1a783550d59) (w 0x17c21aac5b30095 0xafc1e345b38b22 0xba420643c78572 0xf5442645f185da))) (q (q (w 0x11f42ad43d587ae 0x258e257842287af 0x89c4b2c17103f1 0x7bc0f6869a92cf) (w 0x25ae1bd855c92d3 0x25b625d84a70589 0x144b7c16f03f1 0x25ce01f800492e3)) (q (w 0x15724bac1410dc1 0x89c45f497787b6 0x114c22c87be917f 0x91e1aa824692f3) (w 0x97a1aac4cd0851 0x68c4a6497b8ae6 0x13b617784ec929b 0xf821efc2ed07bd))))) (q (q (q (q (w 0xbbc27543e185da 0x13a617784e889d7 0x1f6a272c2ef09c9 0xbbc27347db929e) (w 0xc2e174830a89cf 0xc3a186c2e90619 0xbbc462430f85d2 0x24ae2c1892a918b)) (q (w 0xa3217fc2e105fd 0x98c136428d8042 0x9c6131827084db 0x135a1ecc2e507b1) (w 0x98c13744d785ce 0xc06170830084df 0x48a442c06b1109 0x82c48f41238952))) (q (q (w 0x21d622b8874923f 0x2412300c2e10c01 0x255c286490588b6 0x62cc80008a1b) (w 0x12a2ccc5b10095 0x182415b404b8b5a 0x16b632885fa856f 0x193a2d8c6510c75)) (q (w 0x18bc2fe45fb8ca2 0x1826317861a8bfb 0x17522fcc65f0bf1 0x17bc2e845d58bde) (w 0x12e333804a8ba3 0x180a2d4c6690b51 0x188c15b45ef8cd2 0x62f08000856f)))) (q (q (q (w 0xa3617182650519 0xa3a148c2eb0521 0xbac149428f85d6 0x17861ab88748527) (w 0x180e1a3835d0d55 0x180e30187fb0d45 0x1f743d1834b0d59 0x95c04c81c28c37)) (q (w 0x89c0c946238436 0x18be02681cc8327 0x14aa31dc48f09f5 0x19462bb864f88ca) (w 0xa1a32fc1910151 0x199e20f841d05b2 0x6dc27d466988c2 0x21d62e5864c8ff7))) (q (q (w 0x6cc27d494f89f6 0x15ec2bc874092fb 0x26061e4855c92ff 0x23a21ecc62107b1) (w 0x14b2310c02b06b2 0x260e2bb88e988ca 0x7724c2c5ad0b79 0x242414f4987828a)) (q (w 0x262e04680049313 0x1d324c6c5d10bfd 0x5fa4c7c57b0ac6 0x5a24c8c1b1006a) (w 0x21324c9c02b08b6 0x1b624cac3cd07a6 0x17e4326499780f6 0x266e26685529333)))))) (q (q (q (q (q (w 0x10d413382890531 0x13e424284c70836 0x26762d685fb09f6 0x267e17c82f31329) (w 0xe261c483910c15 0x15441c8c803065d 0x10d40d284e89007 0x2686101854a89d3)) (q (w 0x194a4d1c4610839 0x18542db49a58c5a 0x41407b86ce934f 0x26ae39182c49353) (w 0x59a4d6c4b7094a 0x187419949af8ba2 0x164430649b18516 0x9142cc49b38602))) (q (q (w 0x4e443749b58486 0x26e62638434936f 0x4e44c949bb8512 0x258609c8960937b) (w 0x16aa4dfc73b0589 0x16cc13645ab8be6 0x2706263855a8b67 0x1ff24e1c4a50a95)) (q (w 0x106a3fec445099a 0x25424e2c27508c6 0x121c27a427584ea 0x13342a844878996) (w 0x27262348530938f 0x27224e5c36b11f5 0x1ba416249c986d6 0xb9c1728550939b)))) (q (q (q (w 0x37406f8554939f 0x274625c854a81bf 0x274e2b4857f0fa5 0x274c3a685650e8d) (w 0x1de42be878293a7 0x1e3c2b4873893ab 0x2766015816693af 0x276e17082e507e1)) (q (w 0x277617082e709f1 0x277e2b385650f69 0x277c3e9857d0f75 0x219e433874c93bf) (w 0x27862b485810f75 0x29a26bc64709ad 0x4cc0b0401f803e 0x9c08080a88c8f))) (q (q (w 0x6cc0dd86fe93c7 0x279e082888693cb 0x27a639784ab0e55 0x231e3df877f118d) (w 0x12dc4f5c7850589 0x12f44f549ed8956 0x27b446349ef8966 0x27c63b982c4918f)) (q (w 0xb124f9c105049d 0x9430349f58f1a 0x27de30a83328c0f 0x21324fcc1b70db9) (w 0x1d463be87510d1e 0x27ee117822d0d79 0x27f60dc810104a9 0x101a15bc2b70c85))))) (q (q (q (q (w 0x53447e44078792 0x6ac121824c8c87 0x1a14361884c93ff 0x65e0cb81608d87) (w 0x12150c2a10a09 0x280e0a58a01828a 0x11a43964a0583ba 0x645004a078e3e)) (q (w 0x282e2b7852c9413 0x213a506c3cf0661 0x13ec27a82fd05ea 0x213e0dd880a85eb) (w 0xa72507c2391409 0xb8417189dd1332 0x284e4c586d29423 0x285635f82330df9))) (q (q (w 0x285e237836b0a61 0x7c403d80f711f1 0xc241b5840e91f3 0x5344b14a198b06) (w 0x286e11781de92c7 0x208c19789bb0aa1 0xf3c2a849bb8c2a 0x287e2638426943b)) (q (w 0x18a2510c2670835 0x20f427a4a238b76 0x154433b84f2944b 0x23560ae88d48cef) (w 0x1de01280770151 0x14ba513c51f0f85 0xdac2974a298b0a 0xe42d485ae9457)))) (q (q (q (w 0xe606180c701c2 0x10aa070c0eb0135 0x1f2c3d6828b086e 0x1f0c237876d08c2) (w 0x16da2d4c63d0a3e 0xa2c1994a2d93ee 0x16a430487ad145f 0x11bc3e5876d06a6)) (q (w 0x16a628f87c308c2 0xa42518c019012d 0x160c295846508e2 0x68409881768523) (w 0x954003865e9467 0x156a003c07d10de 0x17ec2f4465f834a 0x93a51bc4fb146b))) (q (q (w 0x87405e4a3981ea 0x245251dc20103f2 0xac14f4a3d8686 0x29061ab8914947f) (w 0x59a488c91104a9 0x287c2ac4a438b2a 0x7c40dd8992943f 0x291e2d6862a948b)) (q (w 0x13ea524c5630a5d 0x29a525c3f3134a 0x115401581691206 0xebc2bc8546949b) (w 0x29462b1855a949f 0x1512529c6090c79 0x267433f4a558956 0xcc44d380a294af)))))))) (q (q (q (q (q (q (q (w 0x94c2a783f094b3 0x17ec2f3862909f2 0x116c05485bd0b76 0x4140dd802b05ee) (w 0xd3407f8a4a8a9f 0x153a525c39505ee 0xd84297454f83e2 0x297607283e094b7)) (q (w 0xcba52fc5cd1325 0x109c530c63d0c12 0x18642d8842a94c7 0x18de31b842694cb) (w 0x246240dc1051035 0xe9c2a34a6786ca 0x29ae24784f494d3 0x29b617b845b09f1))) (q (q (w 0x1562537c36f11f5 0x18dc27c4a718792 0x299621e8a6494e7 0x170253ac01b050d) (w 0x67c2764a7780f2 0x106c168850f0a0a 0x20c0ef419f88d6 0x13b611e81de85a3)) (q (w 0x169e02585a7006d 0x268c53aca750835 0x95442083f094f3 0x2a40e8816894f7) (w 0x9540e8c5cb0b76 0x29f631886290bda 0x96253fc2f707e1 0x782540c10b0386)))) (q (q (q (w 0x11ac20f4a838116 0xf3c1e88248950b 0x2a260a681e0950f 0xcba1aac43906a9) (w 0xa2c14e459f8b3e 0x20642164a8b8886 0x206626682431336 0xbec545899909f1)) (q (w 0x3e43fb49998052 0xbdc22188b6951b 0x2a464118554951f 0x132e26884cb1099) (w 0x13e2268c3650a61 0x2132549c445099e 0x58254ac243048a 0x14b254bc44f0282))) (q (q (w 0x13fc2ad4a9988d6 0x2a6e1b288aa89ff 0x213250fc3c9143d 0xfa254ec3d10796) (w 0x15bc2974a9f8b3e 0x2a8e2b787ee9543 0x2112552c26b1289 0x41c12a4aa78b06)) (q (w 0x11842984aa98372 0x2ab62b5852c9557 0x1fe2557c0850659 0x217c1f64ab18472) (w 0x168c3414ab38aaa 0xdec2864683814e 0x18c0328a19081a 0xa9415580130062))))) (q (q (q (q (w 0xaae1b585830612 0x4141a8839307d9 0x14362f6861c881b 0xcd250cc6150669) (w 0x134c4264ab58516 0x26164c28a8a956f 0xfc255cc10504a9 0x252202ec05f00ba)) (q (w 0x38c462405f88be 0x1624a4c25b04b2 0x152a55dc11b0216 0x106a55ec3bf0962) (w 0x15944464abf88be 0x2b0e17b83e89583 0xf361c683cd07d9 0x22d2562c14903b9))) (q (q (w 0xd6405448b58972 0x1e244644ac78056 0x1ffe3c487fe9193 0xa2c1a083cf14c5) (w 0x6ec0f2824c94c7 0x6c0024ac98412 0x11f44d1841b1597 0x1184274843502b6)) (q (w 0x1b2636482c4959b 0x2b3e10a82070e95 0x2b460f281eb0d41 0x2b4437081e70d35) (w 0x2141b3832c95a3 0x2b56073809a95a7 0x2b5e08281f1158d 0x1aa435683390d55)))) (q (q (q (w 0xd4419f87a295b3 0x1e541a2879295b7 0x10a256ccad915b6 0x182419844298872) (w 0xf3c26684290c7a 0x10a63f6842895b7 0x2b7617782ed0ab1 0x2b7e3a085850f69)) (q (w 0xd52490c9210e69 0x137c2ad4ae18fda 0x2b962b1852c95c7 0x1892573c1e70e79) (w 0x25fc3dc4ae99022 0x1cf42bd879e92ff 0x2bb628c872a95d7 0x16143d44aef8a3a))) (q (q (w 0x161c3a34af18e7e 0x15dc3a54af38b06 0x15ec3e84af58e8e 0x1c2257acaf50b0a) (w 0x1c6257bc73d036e 0x1e6a57cc7170ac6 0xfb257dc79f0aee 0x158c3e94afd95d2)) (q (w 0x15dc3da4aff8fa2 0x8940fd4b018f72 0x2c1611181de9607 0x154a583c2c30785) (w 0x20a2584c24309aa 0x10a432448298872 0x1334246843909ea 0x1cb40f387448853)))))) (q (q (q (q (q (w 0x2b9e57387248873 0x2c2e2158a530665 0x1c4586c13303c1 0x2c4656a8200961f) (w 0x2c4e1f9866d0a75 0x2c4a58ac0f90736 0x13ca589c39b01fe 0xbdc58a4b178c6e)) (q (w 0x16a43cf4b1586b2 0x29c62638a709633 0xfaa583c2bd160d 0x8ec2a243eb8c52) (w 0x2c764c586d09637 0x1adc34f82090d41 0xa2c21e8b0a963f 0x2c861e7832e9617))) (q (q (w 0xfc221ec43d1251 0x41c1f9492985f2 0x13345314b2385f2 0x7ac38f4b258886) (w 0x146c3754b278dca 0xd94595c6f91653 0x1bc423785311226 0x7ac04e8ad10a42)) (q (w 0x14c4237888a965b 0x2192597cb27062a 0x1344297846f15da 0x7c42928b2f0e4a) (w 0x2cbe5938b2d0dbe 0x11bc5038adb0e55 0x1c9c28d88650a5a 0x2cbc19b83650e4a)))) (q (q (q (w 0x2c9c59686df03e2 0x2c943934b278a4a 0x2cbe56a81fa965b 0x2cce04e8b31843e) (w 0x7ac0f8871b0e66 0x1184596872c966b 0x2cd457781eb164e 0x2cde4dc8676966b)) (q (w 0xa3c59283cf0e5a 0xa54395848d0e4e 0x1ccc593845b05ee 0x7ac0f8871b1226) (w 0x26e43964b39966a 0x1cb24dccb25143a 0xa3c59289b914ae 0xbdc1ac82950e4e))) (q (q (w 0x7ac59a8b2708b6 0x288414f4a579672 0x1a0427485fd094e 0x2c94147872d1372) (w 0xbdc14a84ef0a9a 0x295c0d986fd0e4e 0x7ac22d8b351672 0x26e659383590056)) (q (w 0xc6c20d4a218dbe 0xaf423e8a7894af 0x154253cc43509d2 0x132e1cb838b0996) (w 0x40c2658b310df1 0x1bb41e783f101e6 0x1b8c34386e7013a 0x3ce17b83590cfa))))) (q (q (q (q (w 0x2004265ca0d0dd9 0x274568835901e6 0x189430a84ca81e7 0xf3c37644cb86b2) (w 0xd6426580f307d2 0x12942a240f385ee 0x154610f825a8997 0x2c9c4dc80f31441)) (q (w 0x1bdc0f786de81e7 0x7dc0f5873083df 0x288604780049373 0x3cc0f7c9b903dd) (w 0x26e614589f681e7 0x28ea593c3410f55 0x2f2073c20101ce 0x7ec03782df0192))) (q (q (w 0x440c381810312 0x213a064c03b0036 0x2cb438f418783e2 0x213e3c882c485bf) (w 0xa2c1a48a2d0145 0x2cb611285469477 0xa6259ac1910145 0x151259cc2f70886)) (q (w 0x263c2a34b3b8952 0x2cfe23587d2967b 0x2d0631f85d102c1 0x5825a1c57710ed) (w 0x29525a2c4450376 0x4c40af4b478462 0x25ce4b980da9693 0xb125a5c7890589)))) (q (q (q (w 0x27844334b4d8e0e 0x278625289ec90cf 0x28524f6c4a913dd 0x12ac55f49ef93f6) (w 0x28565798ade93f7 0x9d255fc33d0661 0x15cc5714275895a 0x278e0f889e295bf)) (q (w 0xaaa4fec1f113f9 0x6b454942ab88e2 0x1b0e36386c2835b 0x2c4a549c22712e1) (w 0xb944ca4af3841e 0xf5617283d4932b 0x2a72003c1e7000d 0x8cc5404a9d85ca))) (q (q (w 0x2a1e1728a869503 0x2c2a4cfc2e5133d 0x140c27f4b138692 0x140e22d899889ff) (w 0x26c20e8c1eb03a1 0x277417a49998676 0x153e1ac854e85eb 0x140a0cfc4ad033d)) (q (w 0xce456d41bd837a 0x26c61d385428a07 0x36256dc47f0401 0x128c4fa4b4f8176) (w 0x52c00244a3896a 0x2d460968004896b 0x2d4e256849f13e9 0x4de09f81370b25))))))) (q (q (q (q (q (q (w 0x134209fc58714b5 0x20c582459388e2 0x2d560ad8004960b 0xd045594b57810e) (w 0x2ace1cd80ff079e 0x29a475c1f311d5 0xe5c29d4b598056 0x27cc54885e296b7)) (q (w 0x2d76250854493e7 0x7ea5afc47f03f1 0x127c20e4b618176 0x40c01380a696c7) (w 0x239c44489928207 0xaf4425488988b2 0x255615e89549097 0x35c06c80610085))) (q (q (w 0x1bd459286fa8087 0x35e014892e80c3 0x1f5c3db85710f9d 0x1d342b6874081b3) (w 0x151416d85468ae3 0xa3a5b2c563125f 0x3dc4374b6786de 0x11543b4486f80f2)) (q (w 0x116c3b24b698f7e 0x1bca5b4cb69089e 0x1bbc37286ed00c2 0x2ac60a28ab080c3) (w 0x2dae25e84a90589 0x1cdc3a68b250e89 0x1bc25b6c7410e8e 0x2dbe2778b69089a)))) (q (q (q (w 0x2dc637781bb0f69 0x23c60a384bb11e1 0x1b7a5b9c22712dd 0xa4a5bac72f0376) (w 0x2dde15682a708d2 0x2de637885190df1 0x2dee0f981ed0e35 0x1bac3cb84530f39)) (q (w 0x2dfe28a873c96fb 0x2e061b584690559 0xd4c0b389030149 0x50439649038056) (w 0x64404f4b838f7a 0x2e1e28c8796970b 0x114c3984b898a36 0xa3a5c5c72b0dbe))) (q (q (w 0x13441474b8d86d6 0x2e461b0852a971f 0x2e4e17782eb0869 0x78c5cac0930009) (w 0x2e6628c877e972f 0x2e6e3c2878d095e 0x2e760d7813902f9 0x2e6e1608b9b1465)) (q (w 0xb045cd89ed1465 0x159456e4b9b857e 0x144c463878c973f 0x2e8615f82c10a22) (w 0x1e425d1cadd0f21 0x14642514ba58ac2 0x128e3c282bf13da 0x2f25d3c5770a59))))) (q (q (q (q (w 0x1540fc82010456 0x104425184c5057e 0x128e5cd82c10572 0xcba262c51d0e45) (w 0xf3c55c850d8a1a 0x1ddc353875d0516 0x146c3b9883109a2 0x20c428d87729737)) (q (w 0xcdc5cd81f10d4e 0x15ac3bd87910a62 0x6bc10689570b06 0x144322873b0396) (w 0x2e4c3c0870700ae 0x231c2578b5308d6 0xafc16084a30efe 0x17c2251c6e90f0a))) (q (q (w 0x10d43c04957824a 0x2ea62d180a69737 0x128e2518ba10f11 0x1f8a5d0c11704b5) (w 0x2eae25187850afe 0x28c60ee8a3103bd 0x1ba25d6c0911435 0xbbc2b04baf83e6)) (q (w 0x41c2cd4bb185da 0x16d604885b49767 0x78a5dac1af1571 0x4e40eb4bb79406) (w 0x2eee13e80049773 0x1c8c2888bab0f19 0x10825d5c7890a2e 0x1d725dec1e30656)))) (q (q (q (w 0x230c21b846d1482 0x1c1c0e581af0416 0x1b243748bbd029a 0x152c2be83bd0ef6) (w 0x14416082b90a8a 0x128c3c282bf00ae 0x14443c685150ee6 0x145c39185130efe)) (q (w 0x230e5d5873b0f12 0x14445dec2250f19 0x1e2446185170e46 0x1e245d5873b175e) (w 0x16143fa81ca9187 0x11ac28480570a0a 0x1e1417482ef1186 0x1e3426280510946))) (q (q (w 0x230c23585050aee 0x128c3c282e905de 0x14261108a048397 0x1dca5d5c1cb1731) (w 0x1dfc52d8baf8a3e 0xcba5dfc8c30396 0x1ddc1e7828b14ca 0x14bc19b8bbf0ef6)) (q (w 0x119423887810eba 0x15dc5cf85050f22 0xba41778bab0f1a 0x1dfc46184a30f0a) (w 0x4fc5d741cb8396 0xdb44ab44a38efe 0x230e2e581608f0b 0x2a5a4abc4611725)))))) (q (q (q (q (q (w 0x19525c9c5e70b96 0x12545ce4b9f935e 0x8142784bab840a 0x15404d4bbf83ca) (w 0x1e025e0c09d00ab 0x1dca5e1c77f0a06 0x1a9c3f78bc58a46 0x9f40184bc19782)) (q (w 0x23f243fc2a510fe 0x8f41684bc79406 0x13ec4d28a7e9793 0x1b240d9848f01f2) (w 0x1cec5e38bad0e0e 0xae4353837303e2 0xcdc1f182bf0582 0x2f2e0e582f7052a))) (q (q (w 0x1dfc5e587ef175d 0x14bc592878112ae 0x2f04391852d086e 0x1dca5d7c3cf0396) (w 0xd9423784691786 0x14b40e58baf0eba 0xbb41778ba50a5e 0x147c3bf4baf8eee)) (q (w 0x72c592878112ae 0x1dca5d1c7771746 0x1dea5d1cba30fde 0x1dea5e1cbaf1456) (w 0x2825e5cbaf11ea 0xae408f86c900f6 0x4fc3b982bf0582 0x8c411783c68143)))) (q (q (q (w 0xba4176840b04c2 0x47c07680a0823f 0x266432185a3039a 0x15c028878108e6) (w 0x1ddc1a481cb09de 0x4fc3b9852d0eba 0x2844ab84a28143 0x2f0c050c75d0056)) (q (w 0x2f2c35381f10e76 0x2f043918baf0ef6 0x14bc1b580a0823f 0x2d42050cbc10e46) (w 0x286c046c1dd011a 0x18c21e3c22f04c3 0x1c1c53f81b3135e 0xac3bb8bc7079e))) (q (q (w 0xcdc21b811f0eba 0x1e440e580a10ef6 0x1c8c296852f15ba 0x11bc3bf44a39782) (w 0x1ddc3b987810a06 0x2ebe0e5836508d2 0x1b245d780f90945 0xae4050877b078e)) (q (w 0x14bc29682bf0582 0x2b743c88bc10e46 0x1dec5d1875c8143 0x284353878506de) (w 0x146c3c640a18a5e 0xedc251c773078f 0xbb42f8840b06c2 0x1c4482440b85d2))))) (q (q (q (q (w 0x17c60ee81df0266 0x33c3c2cb0d1221 0x3b40dd85f10406 0x72c1a4802b08b6) (w 0x33c515875c819f 0x1ddc20581190d4e 0x1cec08f8bc10e46 0x80c3c240cf8142)) (q (w 0xdcc01585f10122 0x72c0dd811f0eba 0x1c8c2968437066e 0x1cec35381051782) (w 0x466067877b0142 0xbbc08c8baf1749 0x14b4067877b05da 0x77c11e83c6819f))) (q (q (w 0x33c3f780830ee6 0x33e2978bc10e46 0x80c10785490f19 0x121431885ed04aa) (w 0xe5417b8a4b07e6 0x1dcc1e1875d01fe 0x23d43f7836f0ef6 0xafc16086c90396)) (q (w 0xcdc29684370572 0x72c0dd80550a5e 0x28439d80cf023e 0x286096815480ab) (w 0x33e4ab8ac502bd 0x7740ef80190142 0x10dc407411980ae 0x2f1c10c8118823f)))) (q (q (q (w 0xf1e00c80a08233 0x28140ee840b83be 0x2e6202bc057019e 0x33e02b8bbd12ae) (w 0x13343bd856d0f21 0x17ec29d84f50736 0x72c2f285e90fe2 0x13d42668ba48be3)) (q (w 0xe7429d86710bf6 0x61c353882f0ee6 0x1b2438384930be2 0x14643bf82230442) (w 0xb0417682b905de 0x1cec0dd8055057e 0x111402b82030232 0x2ef40e580cf0f02))) (q (q (w 0x14743c6405780ae 0x1e04592875c819f 0x4660e5895708de 0x1c8a15cc0570989) (w 0x1dfc15fc0570a42 0x1542bc877b0232 0x2e9415c878d0a62 0x2e6a15cc2ed05de)) (q (w 0x72c17582ef164a 0xdb43ae877b174a 0xbbc15c852906de 0x2f1215cc05505da) (w 0x1e44592875d06ca 0x15c39181cb1762 0x15e41b084a28583 0xb0602a82c10ef6))))))))) (q (q (q (q (q (q (q (q (w 0x1d72067c579019d 0x1e041608b2510fe 0xafc3bf89570232 0x1441748bb10f22) (w 0x14615c81cb05d6 0x15402880cf0ef5 0x29fa028c0570e46 0x7ac22d802b14fa)) (q (w 0x1dda02ac1050376 0x145c391405180a2 0x15e0288789044a 0x1c8a067c0bf0179) (w 0x145428b8773123a 0x15c02887890d4e 0x72e04e8ad48233 0x46415cc09d165d))) (q (q (w 0x95a02bc78d00ae 0x4e40b04119822e 0x144402b42bf8366 0x14ea028c0510f12) (w 0x28202bc491073e 0x77400c8a031012 0xb0611c82d08143 0x1ba2174c49116b5)) (q (w 0xa2c59c405180a2 0xbb607f85e085d7 0x14ba177c2290a95 0x87c2a2439f8af2) (w 0x152a262c57b0947 0x1f5438a87cf0966 0xe9c1dc86c88be3 0xea44fa46a7877a)))) (q (q (q (w 0x1b263cf86d90776 0xb261f682c907e1 0x1e7436b83bd0fa9 0x1c244e887968dd3) (w 0x1c8e13c832c8e0f 0x274438a473b86ca 0xc23aec203040a 0x1440e1406380c6)) (q (w 0x1dce2d081648387 0x2d2a3bbc4690dc9 0x210a3bdc3a70772 0x8a438a477f8456) (w 0x1444af82c48f03 0x1e2649d87d88f0b 0x2b3c36c82090d81 0x53c14184228f1b))) (q (q (w 0xa06140832c8f23 0x12ec3c8480f811e 0x1f2c10487448f23 0x24ee188884e90ff) (w 0x162086c0510219 0x14445f405980a2 0x4460288110917f 0x188a465c0511195)) (q (w 0x144162462380a2 0x235602888d4858b 0x2a024abc0511575 0x1444b64a0580a2) (w 0x1460288b6a92db 0xfba515c31f0841 0x258436e4a4b870e 0x8fc4214a7d92b2))))) (q (q (q (q (w 0x2aee18889cc9503 0x13e2567c3250835 0xe1c1964add9382 0x17e407c83ea961b) (w 0xfae17b83590c42 0x2ae25adc3b9137d 0x158c3cf4b6b836e 0x80c5974b998f42)) (q (w 0x158c2b687b89737 0x2e8c48587d89747 0x161c2b787ba9217 0x2c361338b0c9747) (w 0x156a2b8cba30ae1 0xeac4f84ba38862 0x25264a4855a974b 0x1e825cdc09d1735))) (q (q (w 0x2ec63e28baf8a3e 0x57a502ca0504b5 0x147c3cf4bbd8cbe 0xc443ff4bc18f86) (w 0x2f1623188b91787 0x221a5e3c3111695 0x1ba43ae4bcb88b2 0x236a5e6c537040e)) (q (w 0x11643b44bcf8aca 0x4cc2104bd188ba 0x9ee13d832c97a7 0x23225e5c1bb1795) (w 0x80c2a34bd58622 0x176c2df80a497af 0x176e22a81648b7f 0x2f663b583490f55)))) (q (q (q (w 0x2d2a5edc4b10589 0x2f762a3892f074e 0x21421ddc3bb101d 0x12dc2a1480f8ad2) (w 0xb125f0c3b917bf 0x9ec0024be384fe 0x1174229876497cb 0x12944bb82c497cf)) (q (w 0x2f7e1d98bde97d3 0x2fae1dc83a7109d 0xb125f6c22b03f5 0x2fbe18884a5096e) (w 0x151a5f8c3b90589 0x12942104bf38aca 0xeac1df8b4a97eb 0x25262b4894897ef))) (q (q (w 0x152a2d5c5ab04d9 0xb145fcc4bd077e 0x2fee5f689650176 0xef45fec657117d) (w 0x814366870b010a 0x2ffe101873f040e 0x193a600c4a90589 0x2040ab464f8b06)) (q (w 0x5c45fb875d0cae 0x71c01e8193031e 0x1c545b984b3117e 0x80c10382050dae) (w 0x21cc38a403d839e 0x29b20abc203040a 0x26402c418f8376 0x71e01680b48327)))))) (q (q (q (q (q (w 0xc4a32bc56b1531 0x158c5d1475d8176 0x210642082549747 0xe1c4564bf794fe) (w 0x63c53883e89807 0x3016040800494e3 0x10825fec22717f9 0x10bc2ad4c078972)) (q (w 0x1b60368506885f 0x1512283c3bd155d 0x15b43da4aaf8452 0x45402c4c098ad6) (w 0x12ec2538b4a822b 0x12b424f8b4a9817 0x4840878058981b 0x30460a78420981f))) (q (q (w 0x11744754c13850a 0x3056253842091d7 0x108a4e0c9c114d9 0x7c43764bbb9776) (w 0x11942c54c178e7e 0x1c6260cc5310a5e 0xa0c00e4c1b9406 0x26de0d789b68507)) (q (w 0x16345eacbd50a95 0x227460ec3bd1086 0x307e398851d0faa 0x6ec4b2877b0be1) (w 0x308638a87d504aa 0xfb453f83870be1 0x17c661085eb0c5a 0x29fc4dd845f0f9d)))) (q (q (q (w 0x178c2f587c10c5a 0x7940d782550a42 0x308e07f8207079e 0xd9c3b5851d0be2) (w 0x1b5c10380ff113a 0x1bdc0f28337183e 0x1eac1e787310e92 0x1f5260fc7b70fae)) (q (w 0x1cc41158c258a3a 0x1dac6118780984f 0x227428e83670faa 0x1eac60f8c270dae) (w 0x1edc3a487d70dee 0x2fb260fc3370e62 0x1d761b488a50eba 0x29e2613c51b0df1))) (q (q (w 0x148c39e4a7988c2 0x30ae53c888a9853 0x1c9428d87331306 0xda45b3836f0eba) (w 0x30b629187948ebb 0x147c3e24c2f86d2 0x30ce28e87d89863 0x1d0a61ac51b0fb1)) (q (w 0x148c3754c378a3e 0x3fc0dd8bf69873 0x2d9c1b78c2a97ef 0xda4452898306d2) (w 0x30ee28d87b89857 0x2bf261ec5230f41 0xf3c07f8c3f872a 0x1cd439387250d7e))))) (q (q (q (q (w 0x1d7461587290e36 0x1d7619b8c1f06d2 0x1eb260fc51b144d 0x209460f4c2b8a36) (w 0x2d9c1b48a79015a 0x280c4474c4186de 0x123c24687090f3e 0x29fc31585fb09f6)) (q (w 0x2da40dd82f701fe 0x1e6c3cb86cb079e 0xcdc62087930dd6 0xdbc5b3836914f2) (w 0x29e45d8836f1092 0x223e1b78b6706d2 0x2b40ef82251875 0xda4582888f0f2a))) (q (q (w 0x223c61b873c911f 0xda45b3836f14f2 0x13f440389a2911f 0x1194296815b086a) (w 0x310604380049763 0x307c621cb890f3d 0x2d9c4c183691762 0x311611081dc9763)) (q (w 0x223a623c0ad03bd 0xc541b8488f9762 0x2ec610181de86e3 0x1fda624cb050eb9) (w 0x8943ea8c4b95d2 0x22c0ef87ab079e 0x1f5c19b83710f3a 0x1d2462486d701fe)))) (q (q (q (w 0x31363ae888f0f6e 0x218443583cf187d 0x312436b80ff189a 0x223c3db87490fae) (w 0x24323aec75d066e 0x27ec25582870036 0x1ccc10686fc90c3 0x7cc36f488f9142)) (q (w 0x14941b841e983d2 0x12cc2c643718eba 0x145c3ae48a18a96 0x12c418889aa987f) (w 0x210c2a5858d0942 0x149461f8725077a 0x1cd21b8c3710eba 0x1fac2934c498a2e))) (q (q (w 0xdc611583708fd7 0x30fc626c5110e65 0x1eb21b8c3710eba 0x145c6264c4f941a) (w 0x22864508546989b 0x94a628c2d710c1 0xc6445042538356 0x314e29285150e4a)) (q (w 0x82c62ac1af1481 0x1afc22e8c530dfa 0x7a428b86df0e3e 0x1bf2629c3710eba) (w 0x29040d78c578452 0x1b7c38f86bf08ba 0x7a46298203187e 0x1d7462683710eba))))))) (q (q (q (q (q (q (w 0x994590874e86e3 0x91451c474f8c2a 0x196430a8abe9473 0x316628a872498a7) (w 0x1d741b88367187e 0x30fe11489d086e3 0x3be07780fb0b31 0x1ca207dc1b91369)) (q (w 0x1d741b88c5b8a2e 0x3176408865886e3 0xdc462fc5170e35 0x3f449443718eba) (w 0x24a61e787ac81fb 0x144c0f088090f85 0x31040ef4c618a22 0x14543cf4c63844a))) (q (q (w 0x952633c51118cb 0x31ae0f98c69835e 0x313a636c0ad1049 0x2b46304c4f8a22) (w 0xdc63ae837118da 0x144422e83670ed9 0xcdc0f9852718ce 0x31be28886f88ebb)) (q (w 0x1ee2638c5110fb1 0x31d64128c738a22 0x2b44164c77815a 0x31e610586be815b) (w 0x31ee255846d0839 0x149c28a84490f31 0x31fe28b872498fb 0xcd25cec2051739)))) (q (q (q (w 0x6bc48a4c818042 0x1c9a642c20b1907 0xa2c3624c878a2e 0x322e1df884e9913) (w 0xa2c39283670e3d 0x196430a8335157e 0x1c9c22483cf0a4e 0xdc419b85170e5a)) (q (w 0x145c36f4abf83d2 0x316c6248abf191b 0x151c255858c957f 0x4240694c8f8a96) (w 0x2afe55f8c5e9923 0x1d2a02ec05d02d1 0x5c42414c938a22 0x325e29087c0992b))) (q (q (w 0xf601e858d02ae 0x7e40abc1a11691 0xdc45a4c22b0343 0x1eac1b487929933) (w 0x327611481a09937 0x327e36b83690d95 0x14dc38a82290be1 0x6bc28682548be3)) (q (w 0x14361e7820701fe 0x1eac1e7828b0be2 0xcdc3e4879d0ed6 0x328610380ff10d6) (w 0x1c24651c4b3155d 0xa2c3cd8afb0a1a 0x326c3cc875f164a 0x21ac64f8ca106d2))))) (q (q (q (q (w 0xdc419b8c990a46 0x30e2286c537157e 0x143464cc6f706d2 0xda461e450d957e) (w 0x143655f850d0fae 0x2afc28681e51931 0x220644081608a1b 0x30f661283691149)) (q (w 0x6bc09c88810665 0x143461e488183ca 0x2994395450d957e 0x326628d8732987b) (w 0xcbc61e8a990aee 0x1c941e7828b0e5e 0xda4393871f05be 0x1cc439a872d06de))) (q (q (w 0x2afc1b883370a1a 0x220464e870c8a1b 0x2a643da48818dde 0x1ca461787b6987b) (w 0x30a2286cabf0a1a 0x143438d874906d2 0x19bc385450d957e 0x2afe36680050416)) (q (w 0x1432617c51f0f81 0x14443d64c9d98da 0x329664e87ab1943 0x314e1e78c530eb9) (w 0x314c653c51b0fa9 0x1c22629cc9d194a 0x14365866f0416 0x80c0ef80870116)))) (q (q (q (w 0x1c242248c829953 0x1b2a655c1f30f32 0x32aa656cbc9104e 0x21c04580050cde) (w 0x83c16886ca9957 0x80c48e82030f3e 0x32c6288879e995f 0x1c5a659c5110db1)) (q (w 0x31ac3fb8cb58442 0x77c1118cb301fe 0x18b46578cb10116 0x1d7433286630bda) (w 0x1fda3aec3cf066e 0x327c657c0ff0b3e 0x22c14581df0446 0x1f54435879d0ed6))) (q (q (w 0x32941e7875d0f92 0xdc419b8c5318da 0x31b4615475d8a1a 0xe5430b8b209857) (w 0x1db436c828b01fe 0xf3c582851b0f96 0xdbc19b8c6d1856 0x2c1465786ca9857)) (q (w 0xf3c14582250f3e 0x326c623875f0f32 0x14941b783691856 0x14341b883370eba) (w 0x30ae1128c6e8ebb 0x1bac0458c4783be 0x314e3ae850d0a2a 0x1bdc1b48c6d1655)))))) (q (q (q (q (q (w 0x1d76286875d18a6 0x1d742868c770f6d 0xda428d87949657 0x1d7464e87b91656) (w 0x77c1128c928ebb 0x145439e808b1657 0x31de3ae850d18a7 0x2a6464ec51b15e9)) (q (w 0x2c941978a650e86 0x1cf41e78b6d0516 0xdbc1b4873f0e6e 0x1d043a28c770e92) (w 0x1d761b883370eba 0x1f5a63bc2230341 0x32be3ae8ca58a2a 0x8ec36d8c550e31))) (q (q (w 0x315610181f31792 0x1fdc12781ab150d 0x2c1436d80ff1482 0xa2c06b8c550fb2) (w 0x77c3d7876f0406 0x32bc3d083670116 0x198c2f685fd0c5a 0x7cc22485270cca)) (q (w 0x1a5c28683370fae 0x1f3437d874d0f76 0x30d20d5c3710eba 0x6ac1b487a118da) (w 0x22720d5c50d0eba 0x4521b8c3150a2a 0xa2c1c841098212 0x21342698a1c822b)))) (q (q (q (w 0xf3407e82c90486 0x17b4312824f1472 0x3fc1e7861d0c2a 0xe441e7828b066a) (w 0x78207ec3cf0516 0x144c3e14335810e 0x2f2465343918a22 0x1d7611287d48a1b)) (q (w 0x198a61acc4103c1 0x81c3664c558c5a 0xb7c3974c6d8e4e 0x31a61028c68995f) (w 0x21ea65bc2f107e5 0x28346434cb988da 0x32f61058c6a9977 0x308260ec22b1839))) (q (q (w 0x308629b8c690f02 0x3f265fc46d1171 0x8a44b740fd8682 0x1c44db87151983) (w 0x32fc2c64cc38e62 0x73c1b84cc590e6 0x331c63f879c998f 0xf3c62e4cc7839e)) (q (w 0x1cc44128c589993 0x1e7262cccc7104a 0x18546274ca7994e 0x10940f98c7d0cb2) (w 0x329c3ed8cb1184e 0x8145dc4c4f98b2 0x31f6506872698b3 0x3fc3378c6b0e15))))) (q (q (q (q (w 0x28343668abf000a 0x32b46548caa941b 0x1bac28b87251792 0x109462787db0a2a) (w 0x8945628c2e957f 0x2afc3ce889d1882 0x329c6338abf989e 0x185465d4abf957e)) (q (w 0x20940f485270cb2 0xd0c6434c4f8892 0x32344128c4f1957 0x31ac38b4c4f904a) (w 0xf3c65980ff0fee 0x198c2f6862d1942 0x7cc22485270cca 0x32b41a18ca0995b))) (q (q (w 0x77c58282030442 0x313e6278c6f189a 0x254613c84ab12a1 0x14844e387c10f9e) (w 0x30843b585e31046 0x79401e80ff01fa 0x209460e87310dae 0x1a4c3aa8787157e)) (q (w 0x313c3d583cf0dee 0x31be28e8730807b 0x1f3c2428cbf0ed5 0x1f044e3853b0516) (w 0x185441187f1065e 0x1fdc31286270a32 0xa92650c39b079e 0x1f02656c27908da)))) (q (q (q (w 0xbc46568cbb8a32 0x18b44e383ef0f9e 0xfbe33586731046 0x12142498cbf0f9d) (w 0xfbc28c853b0f82 0xe6c6508b270ed6 0x88436b871501fe 0x31bc0ef8b050406)) (q (w 0x1eac1e7803d0faa 0x10940d58293189e 0x3304385403d957e 0x31b400280ff136e) (w 0x7a437687270d9a 0x112462e852687df 0xfbc1a183cf03d2 0x2afc04580850112))) (q (q (w 0x22c646803d00e2 0x22c6268abf007a 0x30921f7cabf007a 0x79407f82071986) (w 0x1bdc39886d7000a 0x22c042808907de 0x68201ecabf007a 0x317c3a443ef8406)) (q (w 0x1d24595803d157f 0x6c402e4b27807a 0x317c0458b7e80bb 0xf601e8749164e) (w 0x3bc12780fb04a9 0x8840ef40ef93fe 0x145c63a872881f7 0x2c9e28987b08363)))))))) (q (q (q (q (q (q (q (w 0x22c595c5150f29 0x1edc0d885170e52 0x2e4648403d807a 0x321c1a18cc88363) (w 0x1c9445c871e989f 0x11745c5845913d2 0x145428b8c4d086e 0x321c1a185270a26)) (q (w 0x31825c5c1f3189e 0x32345c5cb8b104a 0x317611186ba989f 0x2e2e5c58c47189d) (w 0x1cb2623c51518fd 0x2245aa4c4f8a2e 0xf46238c4f18c3 0x1f6c5064c6d9716))) (q (q (w 0x196433286150bda 0x2df43ed8c82941b 0x32a43378ac50e12 0x283428a88cf000a) (w 0x22c63381f3044a 0x2e2c6368083010e 0x145463086ea8fb7 0x1f6c01e86f31716)) (q (w 0x22c28a86ea8fb7 0x28363ed889c919f 0x2e2e3988c1d1849 0x1dac1a08c230be1) (w 0xf3c29087c1178a 0x1cc410380ff03ca 0x1b5c28e87d50f56 0x1bdc3988a0d1716)))) (q (q (q (w 0x17c601e87db0f92 0x7fc1c2c3850625 0x318c11281dd025e 0xe5419c8afc83ff) (w 0x1e7428686d701fe 0x238a286c7ab079e 0x6c196884b02ee 0x8840ae815b000a)) (q (w 0x77c11281e1160a 0x1f242f8850d0116 0xf601e81ab0fb6 0xe9c5ad450d957e) (w 0x1d24629850c8be3 0xc44162403d807a 0x22e413a849f0a1b 0xf462d87b68fb7))) (q (q (w 0x28360ff8c729097 0x212c506882718e5 0x1c4a01ec03d0f6e 0x212e3858703164a) (w 0x1cb4506c5230f31 0x2bec5928792957f 0x11bc0e98caf0a46 0x15dc29885371116)) (q (w 0x222a57ecabf0a5e 0xf40d58afd1556 0x2d6e235888a95fb 0x2d6c5c5c58b0a5d) (w 0x2bf60d5803d15fa 0x14c25adc1bb0851 0x2bf60d5803d15fa 0x3fc0d0822b0d99))))) (q (q (q (q (w 0x63c32a85ed04aa 0x2ffc3b081bb099a 0x1fbc2bb87a70f52 0x105c2a54bc583ca) (w 0x1b1220bc3bd0a0e 0x2ffe36986d5164a 0x30761018207082e 0x1b5220bc22b082d)) (q (w 0x1a443a9878301fa 0x3fc53d40fd964a 0x2fdc369475385ee 0x74c1a080fd0f8e) (w 0xf3c0f28c1d082e 0x15dc4188473178a 0x14843d240fd8fde 0x3fc0ea8254882f))) (q (q (w 0x1efc36881bb138e 0x2d241f785210f7a 0x1fbc2bb8417079e 0x20c407e846f03ca) (w 0x123c62b81a081fb 0x10dc570864909ea 0x1cac39784cd16ea 0x15dc3968caf08de)) (q (w 0x3f607e88310fde 0xb640eacb5f0589 0xef4283854b0622 0x26418880bc87df) (w 0x80c1f780bd83f6 0xfbe11583ee94f7 0x1d9436883410ea5 0x2a5c40885c68ea7)))) (q (q (q (w 0xf3c0f286c50682 0x2e4c12a48118376 0x29ec3a9881101fe 0x105c1e781e50376) (w 0xfbc555883108d2 0x2f220bc1ab007a 0x14843df40bd8452 0x1fbc2bb84170ea7)) (q (w 0x2bf40d580fd1556 0x32544d54417807a 0x8a42a583a70772 0x131c242848f0dfa) (w 0x18ac2fd818f09f6 0xfbc35f80ff14fe 0xd04555872b086e 0x20c450382f70e4e))) (q (q (w 0x1fbc2bb872f084a 0x105c3938b75079e 0x2bf43f7857701fa 0x1bc207ec1ab007a) (w 0x18423784178a42 0xf441887ef0aee 0x204657e80fd0dbe 0x1aec07f8ae914fd)) (q (w 0x1bd43bb834107de 0xf3c41887ef0aee 0x20440d5803d0dda 0x1e9207ecafd01fa) (w 0x1f0a3bbc7ad0a32 0xd0408a48118a3a 0xd041458a60822b 0x14844084a7b887a)))))) (q (q (q (q (q (w 0x2b8657787329023 0x3f42c5846b1022 0xf457e87ef1062 0x2ba65b6873e81fb) (w 0x11bc5a4c5210e85 0x14bc2bb871b15d2 0x3f40d5803d0a62 0xee44b289be95d3)) (q (w 0x152c37f8b6d874e 0x2e4e36082030422 0x5fc56180c114fd 0x195432985d50c5a) (w 0x1bfc4f2848f09f6 0x2db42a540c185ee 0x5045c980c10452 0xc444df4b6d8d82))) (q (q (w 0x2f1625e84a91727 0x2f1437f82110181 0x2bd41f786c116da 0xf3c21b85370a5e) (w 0xd0455587430282 0x1cfc29884690e6e 0xf40d58afd15d2 0x30607e871b0dc2)) (q (w 0x1d2a574c51b0e79 0x147438d4b6d8a32 0x11ac5b68742978b 0x2bf43f788310b16) (w 0x30601e80fd0182 0x7fa07ec3391065 0x20ce06081ff904e 0x2bd257ec51b0f25)))) (q (q (q (w 0xd041974ae995d2 0x1ef43b28bf78516 0x1f0c53d876c983b 0x1fda611c3cf0f96) (w 0xd0407f86150c4a 0x14643b286d1183a 0x1ddc1e78b051846 0x307628c87428eef)) (q (w 0x11ac238877715ea 0x20cc60c858b09de 0x6ac06085310a5e 0xcec44040c1807a) (w 0xb123bbc7b30516 0xe9c1dc84eb192a 0x8a425c89d11176 0x2d1449e842c9067))) (q (q (w 0x1e54419870d0272 0x11cc266828b0eee 0x14c421b85770f66 0x79429b852f1602) (w 0x1ca23bbc7630dde 0x174c5ce4833985a 0x2a5c47185c902d6 0x22060f281bb091e)) (q (w 0xfbc44080bd0e19 0x1ddc55587b11066 0x14dc2978b010f46 0x1d04394803d0356) (w 0x1ec205ec0c10dde 0x2f423783ef8a42 0xf40d585310e52 0x3ea05ec1ff0182))))) (q (q (q (q (w 0x14643d847778116 0x1ee42988b8b08d6 0x6ac01e80c1017a 0x2f6657872c807b) (w 0x30655784a917b9 0x20ce1a183390f39 0x1454440c5130f2d 0x2c062d68660952f)) (q (w 0x14c2611c03d1949 0x18943e28907167e 0xa2c199861514ca 0x30962378c30967f) (w 0x1e84629c5230e69 0x3186582803d18b7 0x1ebc59f8c250edd 0x308c0d585310f9a))) (q (q (w 0x1b6c1ca874d01fe 0x1e84630803d0f76 0x1e843d78339007a 0x30c259fc03d0f76) (w 0x1e846118b3f1556 0x1f1259fc1ab007a 0x31862378c238a42 0xf4631c5170fad)) (q (w 0xccc4a08b3898db 0x15dc13387d31283 0x30cc14583410a0e 0xf439a87ef0f76) (w 0x1dba639cb3f0356 0x20c439a8c7318c2 0x1f343d78b3f007a 0x31ce01e873518da)))) (q (q (q (w 0x29fc3f0847b1539 0x35c53684fb035a 0x17ac2fc85fb0c5a 0xbdc12a85e70bd2) (w 0xa2c1a080ff0376 0x65e0cb8a9c98eb 0x1f1463fc5190fb1 0x1f4c23585771907)) (q (w 0x1a5c3b787af18ea 0x10dc3f781e50eb2 0x1eec3e68b3f1062 0xf43a686db040e) (w 0x20c437d8c7318c2 0xf439a8c6d167e 0x31845558c2298c3 0xf40d5873518da))) (q (q (w 0x20bc4138c828357 0xf659f803d0356 0x2aba0d5cc2f0f39 0x12844e64b3f8972) (w 0x318620c8544985f 0x1fa43e4844b0ed5 0x3d607a8bb298db 0x2fc244ac4631129)) (q (w 0xadc24d4bb3874e 0x126e1e780fc856f 0xb125f8c57714a9 0xefc01f814f0246) (w 0x31ce11589d10756 0x1263ac4691201 0x1c3a639cb7318e6 0x27c2641c7bf1686))))))) (q (q (q (q (q (q (w 0x24bc2a283ab0942 0x21c5004c878a8e 0x2112648c1df03ba 0xd344834ca18aee) (w 0x330626686789953 0x1474661cc4d0fa9 0xb2c15b4cc9839e 0x332e1d38be2856f)) (q (w 0xb12666c46f1171 0x140fc83bb02e2 0xeee5b982270622 0x2b0e1e783411585) (w 0xb1225ac4b503c5 0x226425a4ccf8942 0xbdc3fd44b58476 0x1b323fdc44d091e))) (q (q (w 0x12c4667489997fe 0x266e411899a97ff 0x76a668c80911bd 0x140438cd382a2) (w 0x4cc20a4cd5958a 0x3366237841c99af 0xd3e1ad834f0d51 0x152a44ecc471139)) (q (w 0x31444fd4cdb897a 0x22bc3c94c5191b6 0x2dac2f188230f2a 0x2b9c38482050f2a) (w 0xf429186a9039e 0x21a40b989f099bb 0x169c2a5805b077e 0x2eac0bd807d090a)))) (q (q (q (w 0x1a3409c89b7173a 0x174c05f81050ee2 0x8143ca8b6b0bca 0x1bac0b581cf15ce) (w 0x22f40fd81f90176 0x2bdc66e82450486 0x148c01e86a90e12 0x26dc375405b97f6)) (q (w 0x73c573807d8e12 0x5ce1038079020a 0x50406183870e0d 0x6ec2f2886f0b86) (w 0x1bac1038079030e 0x7ec05b817302f2 0x1aa408281cf15ce 0xf402d86cb0f2a))) (q (q (w 0x4e4375405b8a46 0x1c2457b86cb10de 0x73c57382290456 0xf4354805b0406) (w 0x8ac643405b8a46 0x4145a1807c82e7 0x5cc365820700f2 0x5ec114807c82f7)) (q (w 0x5cc3658079040e 0x2bec3cd8795020a 0x148c3548ae700b6 0x331c0e7803d0a6e) (w 0x1f65b082c480b7 0x16e614805b1149 0x26fa0bdc4b70a95 0xdfc0ea45a7897a))))) (q (q (q (q (w 0x2c0c2a28547125e 0x28441241d5844a 0x16c34f80a1844a 0x4b40ee468d807a) (w 0x21a60f9869a8e0f 0x7e2573c3cf0e4d 0xf45974afb9466 0xb340d78038973b)) (q (w 0x93c4ff89fd0016 0x179c063831704aa 0x16e42dd85c30c26 0x9ba005c07b03e2) (w 0x31c18b85f3059a 0x17b42e2861301de 0x126c31886270a3e 0x2c47c80770e4e))) (q (q (w 0x8ac35f807b072a 0x4141a887210d16 0x1ca45ce820303e2 0x16c36f868d00b6) (w 0x31e0f886f68073 0x28a077c1bb0ded 0x2fc04b426f80f6 0x126e5b9898a862f)) (q (w 0x20922e2c8570071 0x8942e2461390a6 0x269c05240398072 0xefc0bd45c58666) (w 0x189e1128a3082f7 0x5a2285ccb70a15 0x1032346c02b08ba 0x31f2206c73315ce)))) (q (q (q (w 0xd4420686250c2a 0x1a72206c03d0d3e 0x8345d889fd8936 0x77a4ffc20f0d32) (w 0x1ada518c223011a 0x8842d24ae78a36 0x2e76562898a8b4b 0x2eae35b81f10df1)) (q (w 0xd44082892907d9 0x1ec1ca88ff1446 0x1c5a1a8ca310db2 0x23fe0ee81df1412) (w 0xf435b8bab06a1 0x16c01c840d0a36 0xd462a6824b062a 0x103638a849b0dad))) (q (q (w 0x126e0f881f30d69 0x30ea494c62d13b5 0x92c18a83510072 0x52420e40398a9a) (w 0x2eae05086b69413 0x215c5fdc2251969 0x28c404b4c298a36 0x11cc00d8b769877)) (q (w 0x20e435b4c7d82aa 0xccc529842c990f 0x289a529c33b0516 0x1334529876d142e) (w 0x143e8815b0f96 0x21c2c184370f5a 0x78411288f50a62 0x1be2513c36d03ba)))))) (q (q (q (q (q (w 0x1d740f98cb5844a 0x321c51381dd0ebb 0x1ada643c51b0072 0x57463e46138c26) (w 0x4405a84030222 0x160c002808702a2 0xdb447a8531025a 0x310409781f88807)) (q (w 0x100c3ae81df18fb 0x5e401c8c870c26 0x1a7a309c51b1852 0x6823aec24b15a2) (w 0x1cc2614c00502b6 0x1bda643c1e503e6 0x1be2643cc8703d2 0xe7c65bc73303ca))) (q (q (w 0x294a663c03906da 0x109a66ec4cd0886 0xa2c66fc4cd0886 0x1d746638c8699c3) (w 0x1aba309c51b0c26 0x1a8c35583371616 0x160c495852f1532 0x331e2c188e88ebb)) (q (w 0x14b421b84cd14a5 0x1aac1cf836b0d46 0x1aca529c0390af2 0x1d7601c8a530eba) (w 0x56c41c88171049 0x1d7435886b7102f 0x294e19d8ab48ebb 0x1512132c265084d)))) (q (q (q (w 0x2d5c0f04ce3844a 0x339655587ca96af 0x23d2673c36d073e 0x285c3b34ce98af2) (w 0xdb45554ceb8f92 0x14bc2c1847299db 0x7943794cef8a62 0x6dc5354cf18e5a)) (q (w 0x55400880b499e7 0x4460ae815b0222 0x309a67ac3b30a85 0x33e63098cf783e2) (w 0x205c3728cdd0de5 0x33e41cf836b182e 0x184c0f880390496 0x1bcc58986f099f7))) (q (q (w 0x1bd2589c9831532 0x305c3728b1319f6 0x33e41cf836b0af2 0xe4125861303e2) (w 0x184c0f881e70dbe 0x184c0f881f50dee 0x1ac45ad86ae8c27 0x1a6c589c6b70d66)) (q (w 0x289a5adccef06da 0xe457381d90a36 0x289c5628004944f 0xa545ad8ae7010e) (w 0x14643784a278072 0x307c50b884895cf 0x307a513c039144e 0x289e51381e11012))))) (q (q (q (q (w 0x1cca1dac3b501b5 0x289e513851b0a46 0x88c5b98b1d03bd 0x20aa58ec6d10e1e) (w 0x169435e8b5b8446 0x26643d64c1f963a 0x285c3b6802b135e 0x2666222851f0f86)) (q (w 0x33e647c8191030d 0xe40dd851b1331 0x1efa4ccca270c26 0x2d6c36a4a278a32) (w 0x266428d87d099f7 0x77c0968a129333 0x1b4c1118a1383ba 0x33fe291872c99fb))) (q (q (w 0x2664680c51b0f95 0x8846484999984e 0x34165b089f49a07 0x764683c2210221) (w 0xdb45ab8ced10ae 0x2d5e32389a283b3 0x29e24b9cb7312e5 0x34265558a17171a)) (q (w 0x25ca507ca0f0da1 0x2c47c4973844e 0x100a005c0f7073a 0x764399439d8a12) (w 0x148c01c851b1332 0x240a0ecc51b0d6e 0x28c43b68b69132e 0x153418a8d091392)))) (q (q (q (w 0x100e39987d10376 0x582284c5cb02cd 0x100c01c48f9827a 0x146c37c89990c26) (w 0x2a0ecc52303b2 0x160c54c400b86a6 0x100e2c188f486a7 0xaae1b582910555)) (q (w 0x762309cb410859 0x17fa481c0390806 0x16a42964997935e 0x240c35b85a98b06) (w 0x76601c81d90a36 0x14dc47a875d0d3d 0x1d7601c81d90af2 0x22b2481c3a51355))) (q (q (w 0x2d0635f8999876e 0x151c49784a91205 0x3182481c6fd155e 0x1d72685c839044a) (w 0xe94162475d8a46 0x15142a3892f0942 0x56c0a94d0d844a 0xc1c0cf850f0316)) (q (w 0x106c00d8287057a 0x2fc423584ab083a 0x11cc296401b8af2 0x205c239418b884a) (w 0x2d020cfc5790a5a 0x31e4481428799f2 0xa1c183c2031332 0x143e0cf85790e5e)))))))))) (q (q (q (q (q (q (q (q (q (w 0x205e1d984bd0a91 0x1d740ec850f0071 0xe40cf81d88a1f 0x34320cfc50f0e3e) (w 0xe40ec889b0af2 0x12dc5a6419f833e 0x15e4685852c8a1f 0xc1c2bc82869207)) (q (w 0x240c38f801b0e5e 0x15e42a68315033e 0x148c3ae803903b2 0x67e112888a8037) (w 0x3004143cb5f0981 0x151c2a2892f074a 0xe418a8579033e 0xe400d892b03b2))) (q (q (w 0xe42bc801b1396 0xe944e6401b83b2 0x2abc40b84a90a8e 0x24bc143419f8452) (w 0x15e40cf82250a8a 0x343400d803903b2 0xc1e01c81d90af2 0x1b7453e81b710dd)) (q (w 0x67e4cc819f0d76 0xc1c3aec5230dbd 0x12944e643078036 0x151c2a2892f074a) (w 0xc1c3ae8579044a 0x6e00d803903b2 0x76625d84a71355 0x1af2183c5110f9d)))) (q (q (q (w 0xb440ee80871402 0x83410189ff03be 0x14543ea44bb841e 0x2a223aec01b0a36) (w 0x83c3988715081a 0x1ec4774817841a 0x2d2c01f83b49207 0x5b40b88005021a)) (q (w 0x5b65b98b6103f2 0x13d2137c0f704dd 0x31f40ee43b5890a 0x7fc1b849ff83be) (w 0x14543ae801b0d6a 0x13e416582fe9403 0x18342668ce109ea 0x26b42a5404b8096))) (q (q (w 0xc5400d889c8c1b 0x2fc61128c569683 0x300635a84590d35 0x2d4a148cb8d0521) (w 0xa545b74b538956 0x2f7e2b38bde96df 0x22d21a7c3e3069d 0x8fc5fc48b5846a)) (q (w 0x2fe60f28c68847f 0x20620b9c77f02e5 0x7dc4444819888a 0x21be103886e9113) (w 0x26da5dfc1af177d 0xb8415b49b7840a 0x5b6113816c856f 0x2d12064c04d0191))))) (q (q (q (q (w 0x51c6034b4583e2 0x2d1e2bf8b46980f 0x21ba590c3391641 0x7cc5e5486f83ce) (w 0x26de0f289b69797 0x32202ac35900a9 0x8a435e40c98576 0x82c47f4c578456)) (q (w 0x1674676858a91ff 0x31e64b2871498d3 0x1d7458181cb1401 0x1d761c28b028397) (w 0x5e45194a01862a 0x1b7a670cb5f18fb 0x95267cc1f103ce 0x27e607b818713f2))) (q (q (w 0x1cc437b89b70e29 0x2d060e58b409a1b 0x782010c0210855 0x1922043c08702a2) (w 0x19e627a842b8cf2 0x1a72687c4cd0926 0x11140dd8d0f0b4a 0x109429b8b130d66)) (q (w 0x34462c18a5a9627 0xfb2689c5190d5d 0x1aac14583cf0b3e 0x344a68ac531066e) (w 0x3fc1cd8d1508d6 0x164c3518d110d5a 0x11146874b139626 0x88c48d4d15835e)))) (q (q (q (w 0x1ad458986991a2f 0x1c22589cb410d52 0x10a468a87970b4a 0x10a6045879b0376) (w 0x1c3a68ccd15144d 0x10a468c851901f6 0x10a44168b411626 0x1f02214cb131682)) (q (w 0x22c0f085191012 0xf421484030f3a 0x2d042a6824b1626 0x2c4e0498b548853) (w 0x34661b08aab1a25 0x34642c5859d1a25 0x346629b854d0496 0x1abc21a84fd14ad))) (q (q (w 0x30645c7852d0a32 0x1ac468c8cc708ca 0x153412586a90d6a 0x306621485371682) (w 0x78428c8d070f79 0xdb45c4808b03be 0xd8c08881e0998f 0x1e743e487770116)) (q (w 0x30642148b41198e 0x31a44178798998f 0x31a4417879c98d3 0x2d042a6824b198e) (w 0xf460c84290a6e 0x31a660c854d0496 0x331e2a684030079 0xd8c40481110f91)))))) (q (q (q (q (q (w 0xf404581e10eee 0x30646348cc70f3a 0x2d042a6824b0852 0x10a61b0839e8223) (w 0xd5633f85b106a9 0x2eaa3bbcb951049 0xe740f04bab8222 0xf4674879f0116)) (q (w 0x4445d5854d0496 0x33a401e439d9682 0x1e7441387d49833 0x2d040888bab073a) (w 0x2b9a1cec69b0223 0x4443758bab905e 0x1be2634cb41073a 0x2d0463486eb104e))) (q (q (w 0x1a72088c39d0222 0x152a1cec20d1512 0x23243f2405180a2 0x1aba634c3110afa) (w 0x38c04d4cc78a42 0x106c14281529a0f 0x346e28e869e9a33 0x8040ab89831599)) (q (w 0xd94147854d15aa 0x1aa46638d1b0d6e 0x333268ec69f0036 0x34863518d1f890a) (w 0x150a691c4a50a19 0xebc6638d2597de 0x349e00d86a90af2 0x13d2694c48505dd)))) (q (q (q (w 0x1f2690ca6d1a42 0x1a6411589c302f6 0x19542f6825501fe 0x6ec22284cd1a42) (w 0x1f60f2801b0d52 0x81c34e8c730d31 0x2aac3584c73840a 0x1acc69386ad00fa)) (q (w 0x1f66638c731942 0x116c2668b570d61 0x17ec66686a3031e 0x9542f385e90b96) (w 0xb1434c84a501fe 0x1f41dc83a7077a 0x328435981bb18e6 0x1aa469386ad198e))) (q (q (w 0x346c35b81e50036 0x44434d869f1a3a 0x2d5e1b6803c80fb 0x31ce0888b410e49) (w 0x92c01e8ce91149 0x31ce03e8c730a9a 0x1ccc663c5790fdd 0x92c01e85191a37)) (q (w 0x238a68ec72b0a9a 0x2240e34d218776 0x31cc28e8d1c838f 0x3472693c11100fa) (w 0x44403e8c730a42 0x349c66387c29a3b 0x31cc2a6824b007a 0xf5268ecd1d00fa))))) (q (q (q (q (w 0x271c244849105f6 0x192433e84f509f2 0x10b426687ed0c72 0x1c7c393828b1032) (w 0x13340dd8445142e 0x92c01e871d0d16 0x100c39742fb8a9a 0x92c01e86df05f6)) (q (w 0x92c01e8d1b0a9a 0x33b439642fb8a9a 0x92c2a6803d05f6 0x1447882c485f7) (w 0xc445f1832d0112 0xf542538c9487ab 0x13942408d2087ab 0x147417d43d587aa))) (q (q (w 0x44403e8c731a3a 0x129c4698a2a8807 0x129e09c86128913 0xe8c1d6848913e9) (w 0xa2c253871707aa 0x10dc26681bb0f5a 0x2a9c418876d0fa2 0x1534125803d142e)) (q (w 0x100c65b86f9084a 0xbec2a6824b16ae 0x44403e8c731a3a 0x1534125803d198e) (w 0x339a1d1c07d18e6 0x1534125803d0a3a 0x44403e83a305f6 0x227203ecd1d18e6)))) (q (q (q (w 0x2b2a17dc07d0222 0x117c486841b02b6 0xeb666487308747 0xcb21eac07d0222) (w 0x325c39844038112 0x100a244c11100fa 0x15f446d4403850a 0x271c0768406894f)) (q (w 0xbc42f6867d1842 0x337c539863f0c72 0x129c3e781bb099a 0x56c3e48c6d0516) (w 0x1dac64386f70f56 0x100c0028315179a 0xf541d783630912 0x1cc42a6824b007a))) (q (q (w 0x1f435a82fb0222 0x101e044827a8223 0x1082253cc690f9d 0x9e418887ff025a) (w 0x44420380050912 0xf41ea83af06c6 0x1ad417d854d0496 0x6c621411180fa)) (q (w 0xf5628c879e85f7 0x1226106820f1639 0x1e8a272c5b7014d 0x27ca309c3590692) (w 0xd843274639879e 0x29c3b985bc8c9f 0x78458987108b7b 0x1dce099813d188a))))))) (q (q (q (q (q (q (w 0x20663938d170d99 0x3ea478cacb0659 0x317448d40fb972a 0x23c086897293e7) (w 0x2dcc1d880051176 0x2d42086c88f0d7e 0x27d60ee89738126 0x1392515c2031762)) (q (w 0x291c14e4b139432 0xe2c30b4b1d87e2 0x290c0c346179296 0x10dc3df81bb179b) (w 0xd840f885311a22 0x308468b86d09843 0x30863b281110056 0x18a438787f7141d))) (q (q (w 0x29c49b85bb035e 0x30843d88105079e 0xac0f887a50692 0x1bc424487650222) (w 0x122628c872b05f6 0x179c0c38d170db1 0x193c3e881bb0a12 0xac0f8836119de)) (q (w 0x1f0c22a873305f6 0x193e244876d0222 0x193c1018b9503bd 0xbec1b08cef02b6) (w 0x16f2327c4890e66 0x7c41a48a7b0ee6 0x44408284550056 0x6bc48845bd879e)))) (q (q (q (w 0x1db42de87ac8ee7 0x1fde4fa81de8b7b 0xbec32785bd0f71 0x1be424487c30e66) (w 0x80c47f44898912 0x7c4d38c808b7b 0x23fe28e84888c9f 0x269e03c81e71475)) (q (w 0x24a24fac2f91529 0x273c3bc8681020a 0x1de604780da8d03 0xf3c1ac828b1625) (w 0x283e29087c29253 0x1baa244c48911fe 0x244247fc1f119ee 0x1e6c225802b0376))) (q (q (w 0x29e400d87990ebe 0x6c3924a3b8a9a 0x2e341a98a3a9627 0x1d7c2ca89929477) (w 0x16565a081bb030e 0x1e0c3b486910015 0x28ec55385950f36 0x31dc365400b81ee)) (q (w 0x153453c801b0e4a 0x1cba2cacb8d06a6 0x34545094a3b99f6 0x1b2c1118d09183e) (w 0x2a9c51d8b410e4a 0x1656208854d0b2a 0x1e6c01581bb126d 0xcdc1a9801b0ebe))))) (q (q (q (q (w 0x61c0388b8486a7 0x1c943cd802b03c2 0xd4c5538b410ebe 0x83c07b800b0266) (w 0x229447f8b290b2a 0x24da005c4890222 0x1c241068353835e 0x4141ac81f10b4a)) (q (w 0x1c943ca86eb0056 0x1b3a2cac01b0ebe 0x44247fc72916b6 0x16c00584890b2a) (w 0x2e2a6824b0016 0x1bcc36e81b71a1d 0x1bd42d284370b2b 0x7c467c85311556))) (q (q (w 0x307c68a8cfc9427 0x59c2e585e7030e 0x290c12a4b298376 0x28ec38980f7035e) (w 0x28ee2d284111652 0x33ac3b48d150e05 0x16940888a3b0056 0x28ec2ca86f49477)) (q (w 0x14c455585a5086e 0x4441b08aa71426 0x28ee1a489b88b2b 0x1cb40b387270b8e) (w 0x1cbc22d802b1556 0x2dd438f8361154e 0x2a9c50985950dbe 0x4320b3c11106c2)))) (q (q (q (w 0x59c101820f1056 0x1b92086c00b0912 0x1d9a0b3c443088a 0x16560b386f308b6) (w 0x1c7a086c51d0219 0x24dc015882b9092 0x2a32509c1f11352 0xf3c2cfc28b0b3e)) (q (w 0x1b943778a438de6 0x2ca612581f1182e 0x1c345adc1af1425 0x2e1639486ef0b4a) (w 0xa2c5c6ca190b6d 0x1c2c01580a7079e 0x30862d288490e22 0x298c30b82f3156d))) (q (q (w 0x112c1e7828b153e 0x1c7438f87270e5a 0x6e40d78c210d16 0x90c12286811426) (w 0x290c37641b99352 0x2e141cd81b90dca 0x307a0dcc20f1652 0x1afc35d8a2b16b6)) (q (w 0x284e19b84110372 0x2fc0f889f319f1 0x134c17989f493e7 0xa2c5318617163a) (w 0x1cb4015844b079e 0x1c7438f86df0e4e 0x23fc0828d170d16 0xcdc3408a13017e)))))) (q (q (q (q (q (w 0x1b9455986ee93eb 0x284e12581f1182e 0x267a521cb590ec5 0x1e9c3b0847b1612) (w 0x1d3c457853b07e6 0x154c2aa820f0736 0x290c37745539046 0x16ec316801f0aa6)) (q (w 0x17942f385eb0fe2 0x83c509824f0bc6 0x28ac0f88638803f 0x23fc35f86bb0d9a) (w 0x27d419b89a9003e 0x4140158928849f 0x1c7c36f87270e5a 0x2fc4f98d1711fe))) (q (q (w 0x217c546424f849e 0x1c2a2a9c3cf143a 0x1bb439385a516b6 0x2fc1078b850aa6) (w 0x16945ad86bc8aa7 0xcdc35f86bb1456 0xac3418a1c8aab 0x345c38f86df0e4e)) (q (w 0x23fc082855513e6 0x10d426383370aa6 0x1474147824f08c2 0xbcc17c8ab6849f) (w 0x112c30b8b1d14c6 0x4422a9c3cf0516 0x4340058489049e 0x3dc0dc801e849f)))) (q (q (q (w 0x1ca447f86131a2e 0x2fc0dc45558ec6 0x345c23588988373 0xac2a946178a62) (w 0x185c38e871f0e5a 0x6e440c83cf0c9e 0x155408281f10d02 0x1d820dcc243048a)) (q (w 0x1cb22a9c613068a 0xf3c457871f022a 0x6e400f88190c2e 0x7e2aa81050aa6) (w 0x6e630985530ec5 0x2f8a00fc51d003d 0x136420d85538622 0x217421a858b09fa))) (q (q (w 0x11ac29844fd88c2 0xa3c27e801f00c2 0x444127854d0496 0x2e086800b0912) (w 0x61a00fc4ad0835 0x142436c85e70b7a 0x4360dd81f11a2e 0x172c3f6864d0095)) (q (w 0x16dc052404b8b8e 0x291409b80751372 0x13340de89b50096 0x9141218acd0f96) (w 0x1a543ab878b0a9a 0x116c0dd802b03e2 0x1e32025c3490fa2 0x178c38b824d0776))))) (q (q (q (q (w 0x92c266899b177e 0x1ccc0258ce50376 0xac0f883e3021a 0xd8455387d108b6) (w 0xa3c3d6801b0f3e 0x2c24481110eda 0x1872025c00b0df2 0x41454a894b1752)) (q (w 0x2a4427240a583e2 0xbcc17c84d3014a 0xa2c2258b1d14c6 0x41434a87570f16) (w 0x1db401581f106b2 0x2d4a052c7ad079e 0xc6c086c41b0622 0x118412584fd159a))) (q (q (w 0x1ee414780a50f96 0x12242a6801b0f3e 0x1be4088800b0096 0x5b438a400b8016) (w 0x83410786d7081a 0x29665d87d48097 0x4f43b9416d8016 0x93e0f88936837b)) (q (w 0x24da17cc00b194d 0xac0f8840d81ee 0x1dac08887ab0692 0x1fe2244c1af0016) (w 0x25c2256c2231012 0x134e54482210126 0x12c25684890dad 0x5b426987150faa)))) (q (q (q (w 0xd6449b404b8016 0x8343db81050913 0x134c38a81af0096 0x44401581f10faa) (w 0x31bc0b6800b0ed6 0x2c3ea86f705f2 0x12e28d879c8017 0x33e20b6c209102d)) (q (w 0x3dc35f42f98142 0xac2bc81bd1332 0x1b7c395872908aa 0x13f656a8bec89cb) (w 0x1cac22a802b0379 0x6bc43745558dbe 0x14844ac86f10da2 0x139408285548b7b))) (q (q (w 0xbe404e84fd0b7a 0x21bc36244e58142 0x1c7c0d7896109fa 0x28404e84e50dca) (w 0x2fc459744e582f2 0x8a45274555813a 0x16f629087b10e1e 0xf3c11480551905)) (q (w 0x148437887a50e1e 0x1562aa888b0b7a 0x1b143b481bb10dd 0x50427e82291686) (w 0x1b9438f87650e06 0x27405084e500aa 0x13962eb81d680ab 0x21ba02acb9b00a9)))))))) (q (q (q (q (q (q (q (w 0x26da2aac1b70286 0x1c2407b85bd80f2 0x15e44cc8b3f0d96 0x92c375872500b6) (w 0x26b22e3c01b0a9a 0x175e2bc87e50622 0xa3c2a68acd0179 0x328418c88da817b)) (q (w 0x1ca405e86138aee 0x2fbc3f240bd8bae 0x269c3d945d78af2 0x185e4d487a30d9e) (w 0x185c44c80790a9d 0x1e459a81868a9f 0x6e42a786c5040e 0x153e2a680611352))) (q (q (w 0xa2c03c8b8d0151 0x1b543da802b079e 0x153c3b487a90f8e 0xa3c2a68acd00c2) (w 0x175c30989a90372 0x2f417c809d09fa 0x2c02a80a10b8e 0xe9c4d540558222)) (q (w 0x15142a384a100c3 0x1e427240a9925e 0x153402d8724817b 0xbe628f87948373) (w 0xc9c2a344fd8f62 0x1cc22a7c225104a 0x208408845c78a42 0x1f042e385d78016)))) (q (q (q (w 0x31c088461380aa 0x343231cc0550c2f 0x1b5c03c80f70452 0x1cc4088800b0456) (w 0x152a2ebc0550bae 0x2d043ce83af1786 0x15400586130bae 0x1a0603c8d0c8c9f)) (q (w 0x6bc37b46838dae 0x259438a820b04aa 0xf3c1f686310bda 0x1dec3748111020a) (w 0x1e742eb8c8f070e 0x18e432787b706a2 0x153400585370496 0x1dac08887ab0692))) (q (q (w 0x323a005c61300aa 0x15618a85370dd2 0xd4617d8a170015 0xd461a882251625) (w 0x175e08881f116f1 0x1bc468a89c90f79 0x1f2a309c00b0a32 0xbc426682671702)) (q (w 0x13ec67984150046 0x123c227813d037a 0x18cc30987c30df2 0x9542f485fb0bca) (w 0x175e00585d7036e 0x24ac2eb8a270fa1 0x146438745d78016 0x3dc2eb8bfb0c27))))) (q (q (q (q (w 0x175e11082030222 0x175c36885190db1 0x11bc43d45d78446 0x2c50b85d68c63) (w 0x14096887a8baf 0x9e42378931011e 0x108c0998b448c73 0x133422284f5090a)) (q (w 0x17a42fd85e70b96 0x237c0c6841a8c9f 0x193c396418d84f2 0x1afc1208187031a) (w 0x9e410181110496 0x13bc5ba86df0016 0x175c570846f0c72 0x32b231cc00b06a2))) (q (q (w 0x18e439783090522 0x2c1b585d715c2 0xdac1cf429186a2 0x2294148c00b0522) (w 0x175e408829086a3 0x21ea31cc51d0521 0x32c1008005025e 0x9e42378931011e)) (q (w 0x17ec1da8422811f 0x17a409984cd088a 0x6340c3886f0f96 0x44412582410db2) (w 0x2c13c81cf0406 0x18e437c808f0376 0x175c23783510522 0x14743e8408f8016)))) (q (q (q (w 0x274155808f0197 0x23e08882910016 0x6ec43785210da1 0x8ac0cf8a7d031b) (w 0xa440f382030452 0x272c04785790222 0x67e005808f0af2 0x44404e82ab0ea5)) (q (w 0x272c0cf800b0522 0x23e005808f0af2 0x2e2a0cfcb411885 0xd94277854d0496) (w 0x67e047800b033e 0x67c148c46f0a59 0x23c12584ef0b16 0x1e7a0cfc00b0a9a))) (q (q (w 0x134417d42ab8036 0x23c125858b08e2 0x14ba1a8c00b0a9a 0xbec00583b586ca) (w 0x312c36542fb86a2 0x6e41e781050446 0x2b6400d87930f2a 0x23c088809d0496)) (q (w 0xd461b288708373 0x6e60dc82fb0016 0x432211ca330401 0xaac005827908de) (w 0x67c17d81b90fa2 0x92c02d8b12821b 0x43404782250a9a 0x6e60db86f4833f)))))) (q (q (q (q (q (w 0x434088822519f1 0xbee112810c8557 0x23c3d885210e51 0x155c2438a94811f) (w 0x11c4503805d0e5e 0x1a2c3908295086e 0x6bc09e83cf0e3a 0x121c2d9841480bb)) (q (w 0x15dc397844f091e 0x1f7c164805d0a56 0x172c2fd862d00ee 0x17ac41186330b76) (w 0x178c2f285e70bd2 0x1afc09e81af04aa 0xd141e7822b17e2 0x1c9c39587210e3a))) (q (q (w 0x43410182950dbe 0x44408282ab062a 0x67c1b282fb011e 0x16f436a405d8016) (w 0x8ac53e818d0e26 0x63608881050452 0x23c0868471082e 0xaae02e800b05f6)) (q (w 0x8ac36e85550d75 0x63437886f50452 0x174155852b0aee 0x43408882fb011e) (w 0x176005819f06ca 0x11bc295853d1999 0x2c0cf836500ba 0x14c04d405d821a)))) (q (q (q (w 0x17415c8110811f 0x43645e809a80bb 0x19c018801110f5 0xc613c82a9054a) (w 0xc2033c46f171e 0x1f520c6c36508de 0x1743e0805d0a32 0xaa602e8ca6833f)) (q (w 0x52413a8b631695 0x262c42d42ab88da 0xaae1118b610556 0x2eea15cc05d0c2d) (w 0x3ea17dca091012 0x1f2207dc22112de 0x202446f887b023e 0x3344149411f8926))) (q (q (w 0x47c3e78309195a 0x6bc12a85e90bf6 0x1b5c07b86f703e2 0x44407d84ad0e2a) (w 0x5b400582a906be 0x121e02e87d5033e 0x1cc229ec05d1991 0x121e02e853d090e)) (q (w 0xe6c29d848505f5 0x1f3c23682ab0dae 0x17a43f885fb023e 0x1c540d78ab90bca) (w 0x5b424387b709a6 0x67c37b81f10faa 0x44402e800b0552 0x1e7208fc05d075a))))) (q (q (q (q (w 0x5f20cfc05d1682 0x7e42f2816b0ba6 0x6dc247813d030e 0x89438a86f70416) (w 0x47c02e811101f6 0x8942a542a9833e 0x17415487c08557 0x12a425e8bc68553)) (q (w 0x1cc42aa871505de 0xebc08887c10552 0x129c02e811f033e 0xaa602e811f033e) (w 0x30217dc225023d 0x230a060c7150476 0x1bdc2f3813d089e 0x444105861716d6))) (q (q (w 0x1743db87cf01de 0x1534125858d0182 0x30608f819f00ba 0x1eac077c3451019) (w 0x18b45ea8487870e 0x1bdc0d782550bd6 0x67c10582b905f6 0x1edc08880f7023e)) (q (w 0x1dea060c0c100ba 0x1c5411d88a118f2 0x67c2a6824b0182 0xaa42e3805d023e) (w 0x47a060c05d0f82 0x27408642a98456 0x30436b82a90222 0x214c21040c180ba)))) (q (q (q (w 0xd7c19683110ffe 0x323a086c279075e 0x67c060810d0a9a 0x174125800b023e) (w 0x17ac31684870553 0x82c37b81af04aa 0x153417d80550c2e 0x30408687b7020a)) (q (w 0x444005811f033e 0x1a0a02ac05d0496 0x5e43db81050456 0x47c0cf80c1021a) (w 0x15439881110016 0x1a0437442b980ba 0x15439882b90552 0x41418a853702f2))) (q (q (w 0x67c060810d0f6e 0x174088800b023e 0x17408f878100ab 0x15438a84b9198a) (w 0x153412580c1021a 0x67c08f805d0016 0x220202ac3910017 0x1a6202ec00b1682)) (q (w 0xe74107820d13fa 0x30612586b7163e 0x149a086ca750839 0x1204519411188a6) (w 0xaa64a6855a833f 0x216215cc98b176d 0xe762ae82fb8706 0x7c45da448783f6))))))) (q (q (q (q (q (q (w 0x11c416184e6894f 0x3ac218837307be 0x156c296852f0cbe 0xcbc3ba453d8aba) (w 0x302c38a455585c6 0x16ce22c86de8aaf 0x171e2ae83dd0135 0x213a2ebc3850401)) (q (w 0x207c3d6461796c2 0x18e6393851b013a 0xb12327c44f11f1 0x2fcc2ad896b09b6) (w 0x1a0611e8565157a 0x1572341c4b119e9 0x1d3e2b180e181c2 0x2742b585a90a79))) (q (q (w 0x171a29ec51b062a 0x2daa2d4c7b91216 0x1b6438b826f0322 0x16a428d8a311166) (w 0x2b545a0853d0fa2 0xcfc04e851b0faa 0x145428d87330c72 0x14f603d8a5884df)) (q (w 0xe0418945a981ee 0x1d4e11d88728b8f 0x68e24081a309cd 0xb123c0c23f0589) (w 0x25ac497854508fa 0x222a3fcc55b0a8e 0xc541db8543135a 0x1afa406c56312ee)))) (q (q (q (w 0xf2419f880d0b52 0x9bc50085630aba 0xefc2a145a98c72 0x236c445480d8962) (w 0x136c40689ab0756 0x29442b183150e5e 0x18b460183ec901b 0x20340dd82550bd6)) (q (w 0x158c2ae83c9067e 0x16a436f8729020a 0x203631c826f1402 0x414406853d0d7d) (w 0x15741e485a90e52 0x9bc500833f0ac6 0x9bc500889d0c72 0x152a137cb9b062a))) (q (q (w 0x158c3fc433f91e6 0xbf617e83f28a7b 0x7d4112853d0ded 0x146c13781f10df2) (w 0x9be291826f19f2 0x16a644884b70835 0x1f6231ccb5f109d 0x9bc5a0851b1042)) (q (w 0x9be1378b4118a6 0x18e2406c22b0a89 0x18e62a3892f0756 0x932408c9b70df5) (w 0x9360dd84590fd6 0x2ab2047c08f02bd 0x119455647eb88e2 0x231c25087be902f))))) (q (q (q (q (w 0x12843da481993c2 0x8ac3fc481f858a 0x208628b87b68ff3 0x21da1c0c38107c1) (w 0x25b421043e18aca 0x82c10286be904b 0x216e2b68a5a90b3 0x6dc5b58443146d)) (q (w 0x12b436f487785ee 0x2b9c13786eb0a3a 0x129455d48a18df2 0x150c13786eb17c2) (w 0x158c3fc48b38ac6 0x14ea450c6f71142 0x22f62498b6b0fe6 0x2f72261c2db0985))) (q (q (w 0x2b3c5e748c396ba 0xbdc56e48c78956 0x23e6112853c91e7 0x22f200fcbe3003d) (w 0x9bc37548ff8736 0x23fe10588fe9253 0x2b9a495c48d1629 0x24c637b852d08d6)) (q (w 0x1bd447f8a5b0ddd 0x1aec37b89291262 0x782498c6dd1142 0x2ef24acc12d063a) (w 0x14b429789591746 0xf7c074820092c3 0x2734528855d0902 0x22cc5f083af074e)))) (q (q (q (w 0x1be44b086df082e 0x105e37b89291262 0x1be437788ff0de9 0x15b42b586bb0dba) (w 0x228437b84170ac6 0x12061d48b4e882f 0x1b7a450c56b1089 0x24a420b84d30a3a)) (q (w 0x134e37c8ae70df2 0x2abc2a383a713d9 0xe9c4e648b38452 0x2d942a285470952) (w 0x134c37582290ac6 0x134e13784170dee 0x29a154c2a90401 0x5040b448ff81ba))) (q (q (w 0x15842b683de9253 0x25862ce8bbc9263 0x1a82434c1f510d1 0x25c643486e103ee) (w 0x14320dcc1af0371 0x262e0bd89779386 0x2b5406a4999847a 0x1bfc09e86e081ab)) (q (w 0x15ec37f499b8e86 0xcc24d3c00b0e2a 0x26d61a283cf0c3a 0x1302327c1b30c9d) (w 0x1cfa4dcc2bb0586 0x127c5c949c9964a 0x292213ac2751172 0xd9447d49cb86d2)))))) (q (q (q (q (q (w 0x9d613a873693c3 0x1b024f6c5630079 0x1fc03c873d077a 0x1e8413786b893e7) (w 0x342c23949f58016 0x27f614a856315ca 0x28063a38af51531 0xf42b1859d13f9)) (q (w 0x14dc50084ef0e6e 0x11bc48049fd99d2 0x26f24fec9fd1403 0x14324dec6ff13ca) (w 0xac2724a13896e 0x285e5b98a2089cb 0x28ae07f820b04a9 0x1aa251bc4c9084d))) (q (q (w 0x145c0054a439682 0x29d628886b6949f 0x2e5253ec5110015 0x1abc11281df158a) (w 0x1a7c521800b0a26 0x2a2653e86b7149e 0x1aba548c4a10a19 0x145c34f4aa78a26)) (q (w 0x10140728380955b 0x2ade32688f29567 0x183a55dc4250341 0x85c29d460f8be6) (w 0x1d0a56cc493159b 0x146c28c873d105e 0x27f43a54add8e96 0x30624fecc370a36)))) (q (q (q (w 0x2b744fe873d1396 0x2b7611186c093fb 0x2b860f088091839 0x2b8442983291509) (w 0x1d1c235853115ea 0x1c6c28e8af48653 0x2ba41948c1c950b 0x1d32194ca8515ea)) (q (w 0x4e4272405b80b6 0x2a16194852c89cb 0xac0a085bf03ad 0x11c454245bf8692) (w 0x60c1004ae18e8e 0xdac583418383f6 0x112c4ec4ae786ca 0x169e25485a693b3))) (q (q (w 0x211623588c71089 0x592463c8e90e8d 0x596225843d127a 0x2c2c39f493d8056) (w 0x1d0c19b88c70e8a 0x1cdc3a38a8508d6 0x1cda463cae10a5e 0x16c39f89e1164a)) (q (w 0xf8c2c5859d0e8a 0x16a542c4ef0e9a 0x231a570c5790ac6 0x27243a243298652) (w 0x1d043a687370652 0x231e298846108de 0x231a574c4a51725 0x12dc57448c79492))))) (q (q (q (q (w 0x231c1d785790a86 0x133431b84f4918f 0x2ba6267842c8c6f 0xf3c22682f7166d) (w 0x2c1e1948b250e8a 0x75c03c822b0d81 0xc642a54b0b8406 0x25d45858b07090a)) (q (w 0x1a844da85dd15a2 0xca439f84ef0b16 0xd9414785290e6e 0x25d61f1854d00b6) (w 0x1d0c27484a514ad 0x13bc294858b12ea 0x1cfc5928745051e 0x16c1b287370652))) (q (q (w 0x10524bac3e30a9a 0xb3624c817f059a 0x1f9424cc6831521 0x219c47246838afa) (w 0xd2c49649b58e9a 0x1f5a548c45903ee 0x1ebc1058a91073e 0x3dc34187d30df6)) (q (w 0xf8c1af83af136a 0x22c35c80910db6 0x1c6411d8050873f 0xe7e18883af073e) (w 0xebc1cf85671659 0x1a0e1eb82c4873f 0x6dc293865d09f5 0x3862b380e0936b)))) (q (q (q (w 0x8022d3c5a70dfd 0x2ac23f840905f6 0x10bc14940ab8ace 0xc0c05982a7055a) (w 0x2ac16288911152 0x159c3f280e1010a 0x2aca055c3af06be 0xebc1af88a90606)) (q (w 0xb142528c228167 0x2ac39a87e50166 0x318a059c311073e 0x2ac39a80b30af2) (w 0x1f5a055c39f0622 0x10a43eb40b38a26 0xcb413c87c50a26 0x3861af80ab075e))) (q (q (w 0xe7e28b85130e55 0x3842b383d70fc9 0x2ac19682730a1a 0xb12055c35f075e) (w 0x8d45a140e184e6 0x45608a88ae84e7 0xf3c45783411039 0x1da455187d315e2)) (q (w 0x10a63f7824b142a 0x289a217c57b0fdd 0x14bc2688af508de 0x1e6c21483690496) (w 0x20762c287ee8853 0x97a454c471113d 0x14cc05880991196 0x2b7c60745338b0a))))))))) (q (q (q (q (q (q (q (q (w 0x285629984ff12f6 0x1e543c983cf0229 0x1e84474879911ea 0x1614454875f142a) (w 0x2b6208ac429103a 0x4ec3f344298736 0xca43a44135826a 0x1f9e228844d0277)) (q (w 0x151240ec0f90179 0xd2c3d348f58afe 0x289e28987bc942b 0x2a4600584d30f99) (w 0x8ac4e1817b0589 0x284a559c311077a 0xa7a583c42117ea 0x22c401e4b138046))) (q (q (w 0x2b4a58fc57b0af2 0x1572569c279077a 0x19642934b298ade 0x1401f8778966f) (w 0x1e6413786b08ef3 0x9525a1c0910106 0x1c425a2c0ff040e 0x55c2eb4b4b8b4a)) (q (w 0x1d9a5a7c1e10116 0x17043de848519b2 0x1fc42dd85190a76 0x61c0f885e50bce) (w 0x1f2c1cd8b4f0d62 0x1f342b585630f8e 0x77410180710016 0x1f240f08b430da6)))) (q (q (q (w 0x83c29e87ca969f 0x14242f382550406 0x1bcc3b381f10056 0x1f341b483650d62) (w 0x14b421b85250016 0x1c4229ec0ff0a5e 0x8946804b598442 0x5f40b588e296b7)) (q (w 0x280c33a87110baa 0x4cc0dd848d0a76 0x15ac0f087bd0f8e 0x80c3f7808b105e) (w 0x345c369839b0de6 0x1f2c292800b0f9a 0x14640a687bc96c7 0x22f429e8b4f0e22))) (q (q (w 0x345c369839b0376 0x2d625a7c1f10a4a 0x1f1c2b5853d035e 0x1b4c5b186b1169e) (w 0x149400587cd1a2e 0x14f637987cb0406 0x14f45a7c2190e89 0x1f3400587448a7b)) (q (w 0x29244ac8bbc96b3 0x1d1400587cd0ac6 0x14f6292853d0462 0x14f629e8b5b0f31) (w 0xdb4358826f169d 0x1d124acc53d0f66 0x15b42c387cd0396 0x2d3c4ac852e969f))))) (q (q (q (q (w 0x2d624acc53d0f66 0x25643cc813f10b6 0x215c292853d0f66 0x216e4048a268a7b) (w 0x21ec3f4495983c2 0x14f44ac87c8969f 0x3dc65e8b4a92b3 0x20925a5c53d0f92)) (q (w 0x2d3a191c3110646 0x28542934b4f886e 0x2d2c2f38815169e 0x1b4c379885b144e) (w 0x22c35881f51686 0x1d1429e87c912b2 0x25665f4854290b7 0x216c50ac5150f31))) (q (q (w 0x68229ec53d0f92 0x249a29ec53d0432 0x70412c485b872a 0x14b41b784728383) (w 0x12941624a278a5e 0x2d2e249897c9687 0x10a5a7c5650a85 0xaec24080bb002e)) (q (w 0x10e29e8c4e802f 0x1f32240c5650ff1 0x20143cc803907c2 0x81436987110966) (w 0x1cb4101887f040e 0x15121f0c24b0a7a 0x8ac1d583bf199e 0xf7e1f183de96b7)))) (q (q (q (w 0x15ac5ad89550845 0x10c00587cd0f92 0x68411380cd07c6 0x3344568d00819b) (w 0x2c3cc87cd0ad6 0x1f2a066c0430f92 0x1cb43bf81a18a3a 0x1f342b580cd0a7a)) (q (w 0x33602187c90016 0x33fa211c53d19e1 0xac05e49558a7a 0x1fbc35840bd86b2) (w 0x14f43968141017a 0x108c06686d301fe 0x1e643798a9b0ece 0x2c3e6856b12aa))) (q (q (w 0xf8c1f080430f92 0x1ef442281a0819b 0x15ac4aa8799019a 0x10c3e4800b0f9a) (w 0x1d12066c53d0e5a 0x1f22066c0cd11c2 0x1cb406683e18a2e 0x1cb2066c7bd0a7a)) (q (w 0x1f2c211c53d0a3a 0x46610e811896b7 0x87412d81c112ad 0x1cb429080cc8383) (w 0x12f428640cd8a7a 0x108c3e582ef0246 0x151a00ac019002a 0x1bca091c229163e)))))) (q (q (q (q (q (w 0x19d42ee81d71706 0x1cb4208848d0a76 0x51c1914b638a7a 0x3343e38b630f7a) (w 0xe6c10a800500e2 0x5404a81230f96 0x285c369853d0e5a 0x48e02187c8812b)) (q (w 0x86c0fc4095812a 0x1cb437981e50e8a 0x1404a816f0a7a 0x55c4714015802a) (w 0x15ec2a34095810a 0x26dc548416f843e 0x5bc3a28439020a 0xf8429e872d0a4a))) (q (q (w 0x1c44038853d0e5a 0x68404a86b1002a 0x1bca00ac53d0e5a 0x64456b409583d6) (w 0x1d1421c8a91030e 0x64606687c70a7a 0x1ac429e80950e59 0xc8e0dd8ab8812b)) (q (w 0x10e606687c71522 0x2afa4f6c57b13d9 0x5600a8a178a7a 0x2d12548c16f0e89) (w 0x8d44e84ab98376 0x23ba5b1c711168b 0x1e9a5bcc07901f2 0x15ec2974b818682)))) (q (q (q (w 0x1f2428c87cb170b 0x1f2a5c5c3370086 0x2e2c01e8a490a32 0xcdc02187c907c6) (w 0x229c43e803c9717 0x1e6419c87a6971b 0x545c587bd0e46 0x1ef619b8b810ece)) (q (w 0x1ac23d3c3450f4d 0x241a3d3c7a70f7a 0x27b40d047bd9082 0xf8c29e872d0fde) (w 0x10c3e489550f32 0x2e0623e850c9083 0x10c3e4800b1521 0x22445c085429717))) (q (q (w 0x2e2c3e6856314a2 0x10c3e48015065a 0x29461378a90802b 0x210435880150f32) (w 0x1ac200ac0430f92 0x10c3e4884114a2 0x2e0c09c8b6294a3 0x1cb442886d3103a)) (q (w 0x2f5c04a87a70a7a 0x1d9c42086b10056 0x54528879906ca 0x23ca3d3c0430f92) (w 0x6ec3e685e90bf6 0x1e9c3a2800b0872 0x1ac406687c708b6 0x1d9c5eb8841012a))))) (q (q (q (q (w 0x54528879906ca 0x5637980430f92 0x542bd856316b1 0x565ad80430f92) (w 0x283221cc2331409 0x5429e872d077a 0x281621187cb0f4f 0x131449784a90f09)) (q (w 0x48c21187cb002a 0x281436982110e22 0x1e16101853d0e5a 0x81c3cc83bd0da5) (w 0x1cb43c2874504de 0x108c3e580150a7a 0x108c59987ca8f0b 0x14bc5738766941b))) (q (q (w 0x283402187c90322 0x1e641dc83a7058a 0x2814369807912aa 0x1cb421187cb0f0a) (w 0x2cea0c8c0150a7a 0x15ec0d04423846a 0x64429e872d0f92 0x1e1629e872d0a2e)) (q (w 0x2c3e685630341 0x64429e872d0a4a 0x48e3c287450246 0xf8c4f687ef157d) (w 0x1e9c36941918a7a 0x25941be82c48f0b 0x1cb43c282110e22 0x1e1600a82030a7a)))) (q (q (q (w 0x1f243c283b91429 0x48c35880150322 0x84c31187108323 0x1f2c10a86d3022e) (w 0x14f4396819110fe 0x1b4a0c8c1230d62 0x1ef401e80ff0ff2 0x64400a83870496)) (q (w 0x1c440d98767066e 0x14bc1b78473167e 0x48c35889ed0a5a 0x1f1c1f180430f92) (w 0x96a00ac6f3019a 0x543a2821f0162 0x1f241f189ed0a5e 0x5609186b10086))) (q (q (w 0x10e21b89010b29 0x14f439680150341 0x3362b4855c802b 0x5600a88410129) (w 0x1e6204acb430a85 0x296c3cc4123827e 0x2cc409fc74504de 0x1ac400a87b30af2)) (q (w 0x161c2b68b588323 0x84e29280150f66 0x1ecc109813f0d61 0x644680413f802a) (w 0x4fc00a87b30246 0x48e29e872d07c2 0x543d98bdf17d1 0x1264239413f8426))))))) (q (q (q (q (q (q (w 0x1f3405587e5027e 0x1f2400582131722 0x285c28b80150f66 0xa02055c53d0e5a) (w 0x1fcc56c413f8112 0x1cb405581a08323 0x4942a840ab8a7a 0x543d985810246)) (q (w 0x56055874516b6 0x1474055cc4d0e61 0x49624684f28247 0x30520d0c56911c9) (w 0x127c2824213829a 0xf862ce80148503 0x5223ac42508e9 0x117c00a446588ca))) (q (q (w 0xa4e212829288bf 0x5224cc42509d5 0x10d400a449f89ba 0x137621284e6886b) (w 0x520afc42502bd 0x118c00a446788ce 0x11a6234801488c7 0x11ca230c4610029)) (q (w 0x136400a4473884a 0x1386270801489b3 0x52271c4e30029 0x56c00a44318862) (w 0x10ce219801482b7 0x520aec15d0029 0x237c00a44e790ba 0x14f621287e889d7)))) (q (q (q (w 0x522a8c6510029 0x268c00a4595933a 0x188e4e280148b3b 0x52328c8d50029) (w 0x17c00a46b19376 0x1b4e560801480bf 0x52379caab0029 0x27ec00a4711911a)) (q (w 0x1d1653380148e5b 0x523b3c90d0029 0x19a400a44e989d2 0x55e21281568cd3) (w 0x523c2c9830029 0x218400a479996aa 0x1ece53c80148f4f 0x31b23e3c8950029))) (q (q (w 0x109444c47c9884a 0x1f3662880148f97 0x523f2ccd10029 0xe8c00a47e99232) (w 0x1fce46b80148747 0x23a3fcc8170029 0x31d400a408f884a 0x564748014902f)) (q (w 0x289a0d1c4250345 0x10940214841884a 0x161429484e88087 0xf4c06f83ec884b) (w 0xf4e1088bb881bf 0x27aa42ec461083d 0x4fa430c2db12be 0x61412b413f85b6))))) (q (q (q (q (w 0x61623f8a331a0e 0xda40c2487f8112 0x1f4443f832d060e 0xa1416c84be830b) (w 0x12fc4308184897f 0x28ca0c2c74708fe 0x27aa25fc47f097a 0x11fc0c284bf0622)) (q (w 0x1f3c08a86b2830b 0x30a40c281f8822b 0x96408781c2830b 0x1a402c44bf84b6) (w 0x96412d819d01c6 0x21860e3800480d3 0x188243fca2d014d 0x1bba446c925148e))) (q (q (w 0x302454d489583d6 0x24a244cc7bb0f6a 0xac22a85d90b42 0x1d8c3d881af07a6) (w 0x22cc44c88450e1a 0x1dfc36780790f6a 0x1ab429281e709a6 0xfba44cc7bb0fde)) (q (w 0x29143b1836511f6 0x4e41e985d90b42 0x2eca1f7c1e700f2 0x8a455788b10952) (w 0x22641f784169167 0x1ab4292874115a2 0x1c343bf86cf0fde 0x121a1f7c7bb1166)))) (q (q (q (w 0x1eec3bf83ef043e 0x30f21f7c7b91216 0x17642d081690366 0x4e41e9802b0896) (w 0x105e03c86ef03d6 0x225437785bf0f45 0x1e410884170f62 0x17642d085da882f)) (q (w 0x2b3a2d0c14303ae 0x1ec425284e708c2 0x2254377802b0b42 0x1fbc3568079082e) (w 0x1c3442886cf0422 0x149400587410846 0x129466644178ec6 0x7ac01585a08b7f))) (q (q (w 0x1bbc3f786ad00f2 0x105c2a184a50f62 0x1b3c10883b50ec6 0x1d0421188510e1a) (w 0x5ba20bc5250016 0x2c3a084171766 0xfbc005897f0a4a 0x208461685250f72)) (q (w 0x105e252854287df 0x24fa2d0c22b1009 0x310439445d98afe 0xe9c40f45db87de) (w 0x277c5f98545125e 0x207e3da87b90f76 0x26a4410c20b1245 0x26a465e48958d9e)))))) (q (q (q (q (q (w 0x89456248998d9e 0x9bc3568087000a 0x1ee428987b10f2a 0x1d9a459c3ef0e52) (w 0x345c44a47678956 0x207c22c809d0c36 0x1ee41f78729044a 0x186e37788b30a9a)) (q (w 0x89430d891d0d59 0x1ee41f787291166 0x207e22e88e68c37 0x20542c68cbf0ec6) (w 0x226425285e70a8a 0x89464783bd1766 0x14943dc83ef0e52 0x144c3d886ef03e6))) (q (q (w 0x1e54125803d0d5a 0xe630d87bb0072 0x1ee401c84b50e19 0x2e5225ac3ef0e52) (w 0xe438684b50cde 0x22cc1f787290f72 0x8c45628b268073 0x1ee41f78729172a)) (q (w 0x8c40ef80390e82 0xfbc39480390e82 0x176c66940398f72 0x1ca41188ac5000a) (w 0xc4a25ac7b907de 0xe459545db8586 0x96408788ca8073 0x7741e388348c37)))) (q (q (q (w 0x5bc3dc43c78462 0x77a44ac0390f6e 0x1ca43dc8231064e 0xdcc44ac89507de) (w 0xa4444a84fc9133 0x1edc3dc857b1132 0x1ee42bd852f0072 0xbe2148c0390f6e)) (q (w 0xa4425a87b10fde 0xe43db87b90af6 0x1edc47c87ba8523 0xfbc39480390016) (w 0xe614887410f72 0x26a42f3820f04a9 0xac68b85090d9e 0x1114149818d0ec6))) (q (q (w 0x22845b880390f6a 0x1d0404e86ef03e2 0x18da148c6f31542 0x1bbc3da81b30926) (w 0x1eec01c843708d6 0xa2c29886430e1a 0x2c3a086f30ec6 0xa443d185250f76)) (q (w 0x2743798293031a 0x1ed431b87ba8523 0x26c317825e85f3 0x15bc4b081591a0e) (w 0x1c3424981b305f2 0xe447086430f6a 0x26a443f41598dde 0x5643a081f11a2e))))) (q (q (q (q (w 0x274377802b0896 0xd943b1828b066e 0x211a0acc2910f46 0xfbe23082f99012) (w 0x58a0acc29102b2 0x146401c42918056 0x5660ac84b58f62 0x253227ec2190fed)) (q (w 0x9642ad812f0302 0xe20c0c1dd03f2 0x5643ca86438a36 0x30d440384b482b3) (w 0x199a25ac1590d5a 0x4b40f046678292 0x190c3ca86cf8116 0x56625a81590d5a))) (q (q (w 0x14c225ac51d0071 0x197c26e464388d2 0x1ab609681528cbf 0x1eda377c1210ca1) (w 0x12d439481590a22 0x86412c40398072 0x9b430782fe82b3 0x15bc12f426d858e)) (q (w 0x1ecc5b386f285ff 0x183e1a48a8a896b 0x2d2225fc21b097d 0x1dfc4ba870d918e) (w 0x16c01e85170e92 0x296202dc0390e9a 0xf3c56886a1068a 0x16c360807901f2)))) (q (q (q (w 0x1d3401e86a10e7e 0x272439b405b8072 0x1d0602d8b6c8e53 0x16c3a08a850e85) (w 0x145c01c87490652 0x1b6c3bf8c7e80b7 0x1f140a081bb10de 0xd943e988fb0df6)) (q (w 0x1d0600587d71536 0x81c3c488430db5 0x121443b47638406 0x1c6446d85430fa6) (w 0x20423caca81077a 0x1e8e03c81050016 0xe9c19288d1109d 0x328446d846b0772))) (q (q (w 0x1ec60dd86fa864b 0x12e42a183870f7a 0xc943e987a30e32 0x1f5c08287950db6) (w 0x1d8c61983590016 0x1d043b785210f8a 0x27d435c81cf1242 0x16c28b800b007a)) (q (w 0x4e43b947418072 0x1e5628c87c48ee7 0x13ea3d1c00b0f61 0xe1c2f485fb1a52) (w 0x2be43d187bd04aa 0xbdc35c8359020a 0x15dc3e984430072 0x1e8e00587d70fb2)))))))) (q (q (q (q (q (q (q (w 0x9c414588c11539 0xddc30285f30f5e 0x29fc24a848b099e 0x18b429084fb09f2) (w 0x17a42f585f90bf6 0x2dac3de80070bce 0xbdc22187a3036e 0x14743ec85770fa6)) (q (w 0x73c490878f06b2 0xc543eb87590d2e 0x2c35c810513ea 0xe402d803d0a2e) (w 0x284c66647a38e82 0x162c61187b18b7e 0x1e8c3b7874109de 0x2c3eb803d13ea))) (q (q (w 0x1f4a3dac51700b6 0xf44fa87b50b26 0x2c3eb87a30ede 0x185a3d1c51700b6) (w 0x1b6c2d0823f0952 0x81c3c4823f95f2 0x1e8c1018209040a 0x27d400587d70e82)) (q (w 0x185e28b803d00b6 0x81c3c4823f0ec5 0x1f5c1018209040a 0xf402d89f50016) (w 0x11f420d423f8a2e 0xa3c3a0c43509d2 0x15dc3d88461050a 0xf44fa87991846)))) (q (q (q (w 0x2c3ec87d70c2e 0x24423b1c51700b6 0x1f140dd802b0282 0x139c3e984370df6) (w 0x154608285510a56 0x13a42528acf0a85 0x13bc29087c508c2 0x13a63a2876f0aa2)) (q (w 0xa3c27487850fa5 0x24843ec87630e8a 0x27d401c86b9039e 0x16c00587d7007a) (w 0xf611f86170a2e 0x2bdc3cd405b8a3a 0xb8c1738426847f 0x1c0c2b58a9a89d3))) (q (q (w 0x154638a87130e12 0x16a30bc26f0ee1 0x1a923a2c57b0ac6 0x3fc39c47638fde) (w 0xe1c456816f0d8e 0xb9417083e913b6 0x1e1c3c583e30e8a 0xb942aa46c78a2e)) (q (w 0x155636386250c2a 0x1e1c005816f0e71 0x2f844ac46c7875e 0x1df23a2c3af0af2) (w 0x1e3c3a287898a42 0x1e2c2aa80390d8e 0xa722aac5170f0e 0xb84015844b1286))))) (q (q (q (q (w 0x1b9c363c2e505c6 0x1d8e36387628e8b 0x15562aa85230ee1 0x155401c83450ee9) (w 0x1e2623787888f47 0x1e8c29a85170f0e 0x145c3c3878b0d4a 0x1ce229ac555066e)) (q (w 0x33a429a47a38016 0x1ec628b87870f16 0x14d43d887891719 0xcdc28b87870f16) (w 0xd043ba45358aaa 0x14d43ad85550072 0x145c66387868f13 0x1dc419d87748f63))) (q (q (w 0x1d6c2aa878b0f62 0x1dd219dc7890a6a 0x1d6c19d86a50692 0x1e3a19dc5550a6a) (w 0x1e1c2b685870f46 0x15563a2875a8a6b 0x227a19dc51d0675 0x15bc39c47458ade)) (q (w 0x276c4e781050f1e 0x185440086250cfa 0x14d629285350072 0x244c29685790079) (w 0x14643be403d95ca 0x1e8e28d87708f13 0x1ec63b88aa50ee9 0xcba1b5c36b0071)))) (q (q (q (w 0x6ec4ee45358a6a 0x188e25b86228f6b 0x16e2b2857d00b5 0xe23dbc4d911b1) (w 0x160401c435f86be 0x15b62b680388b03 0xe22bcc5790071 0x15d401c436186c2)) (q (w 0x161e2c380388aeb 0xe22b3c5670071 0xdb401c457d8afa 0xebe1d7803886db) (w 0xe21b1c3630071 0x162401c45838b06 0xff61fe80388b13 0xe21fac3f50071))) (q (q (w 0xec401c43b7876e 0xc0e18180388763 0xe21d9c3b30071 0xf6c01c43f987f2) (w 0xf761ee803887b7 0xe21fbc3f70071 0xc2401c43fb87f6 0xffe1ff80388613)) (q (w 0xe2200c4010071 0x44c01c43a5874a 0x49e09380388227 0xe2207c40f0071) (w 0x102401c4405880a 0xc2e1f1830a8073 0x163a186c3e30619 0xf8c2c6440987c6)))))) (q (q (q (q (q (w 0xdce1f183728b1b 0xf0a1e0c3e30781 0xf8c1e243c387c6 0x4a61f18128878b) (w 0x162a1bac3e306e9 0x14dc09143e387c6 0x16e2bf805a8247 0x2112203c367080d)) (q (w 0x14dc01e458b8aee 0x129e10684a6807b 0x29da2c7c44515d1 0x158c1f047b983d6) (w 0x6062b781808f77 0xc8a192c58b0649 0x83445e432383e2 0x7e15d801e8b17))) (q (q (w 0x2ae215dc3bd1331 0xea400b480783ca 0xea62b783e0802f 0x1092408c1eb1379) (w 0x7ac05e44258ade 0x1dd41a18802817b 0x275c17282e705c6 0x151a401c5810496)) (q (w 0x144c3be4845875e 0x151443bc4a5108f 0x200c19d87210462 0x24bc1d282c4912b) (w 0x1c8411888950a8e 0x1dc244cc8030676 0xb141d3889f8a2a 0x200c2a3892f112a)))) (q (q (q (w 0x200e19d87210462 0x200c3c384691225 0x1a941b286169007 0x11a43c78901114e) (w 0x200c39c87870016 0x200e11288448c2f 0x185a44ac1f30dcd 0x24c3cc48a18a2a)) (q (w 0x1dc43f28846914f 0x1c8230bc6171142 0x1b9a30bc6170676 0x20ec39048a18376) (w 0x15ec1f048b38676 0x11c4598750917b 0x11402482af0566 0x235628988c1856a))) (q (q (w 0xb8c17083610f61 0x204a3d8c33705ca 0xac5088b1d034e 0x147c3b887ef0d4a) (w 0xcdc21b87830f62 0x14bc48980150dce 0x2c39c82310af6 0xb8c17088d50f0e)) (q (w 0x1d6c19d872105ca 0x1e0a3d8c8c10c2e 0x23ac37348138942 0x22844ee864d102a) (w 0x1e0c22b856713ae 0x1d6c3d8878f0aca 0x21dc16248a18c2e 0x24bc2a28547074e))))) (q (q (q (q (w 0x204a43bc89f1142 0x1a9416286c307d6 0x24741d783a7077a 0x11c02282e505c6) (w 0xad415982af0092 0xfae1c3833b0e42 0x1dc428f83e10ea1 0x158c2a286e707d6)) (q (w 0x11c0228b651162 0xad415982af0092 0x1ec43c786170eb6 0xfac43b878687d7) (w 0xfae19d8721044a 0x13a230bc6151569 0x2ad2223c3eb088e 0xfac3ba834705ca))) (q (q (w 0x18642d884468d87 0x13a41f544478d86 0xfac22486e68d87 0xb8c53086c28f63) (w 0x6e4539481385ca 0x38438284a10f06 0x150c196823b0e72 0xebc422808b0342)) (q (w 0xcf41a587710d4a 0xb9c17182e1066e 0x159c1f5833b0e42 0xb941718a1881c3) (w 0x1ec407088128e0b 0xf6c3ba84470eb6 0x684137873881c3 0xd841fa86a50ee2)))) (q (q (q (w 0x14bc19d872106da 0x3862b380e10f0e 0x8c42a383fb04b5 0x1e1c00585790e72) (w 0x3843c7833b0e42 0xcec11287208343 0xfec422889e87f7 0x1c1459b44478342)) (q (w 0x22c39188469027 0xd1c1a5875b0d4a 0x1dc41a3c8951026 0xff439c81cb0882) (w 0x111c2c083f913aa 0x1c84070878f0342 0x3863ba83eb0676 0x68619d83470e41))) (q (q (w 0xd8c40981f50d49 0x275422081a1066e 0x21120d0c3af07d6 0x1b0a0d0c1a107f6) (w 0xcbc30c85b10f62 0xb8c0d08771067a 0x15743c741a185ca 0x6843c3800b0af2)) (q (w 0x1ce42c0852e8343 0xcdc1b585548397 0x14ba0e5c3eb0396 0x72c352833d86da) (w 0x3840d087390b02 0x22643c341cb8eea 0x3840d087390396 0x111437340e18eea))))))) (q (q (q (q (q (q (w 0x2e9c3c141a187d6 0x23543c384370342 0xb8c19c832e8343 0x2e9c3c341cb85ca) (w 0xd043b1434791aa 0xd1c238875b0dce 0x18f430481cb0ee2 0x3841f5877509d2)) (q (w 0x23543c385770342 0x1ce443e875a868f 0x2b943c7800b164a 0x1e1c070877507d6) (w 0xfe61a3878311aa 0xfa42bd838711c9 0x2b943c7800b0e72 0xcec39082e505c2))) (q (q (w 0x1c1431288d50f0e 0x3841fc86a5068a 0xd945c243f98eea 0x1dc446a878707f7) (w 0x13a431e86090396 0x1dd41f580e10342 0x3843da873881c3 0xd1c3c186e708e6)) (q (w 0x13a43f6864907f2 0x3861f581a11166 0xe601c806b0809 0xb8c170848d162d) (w 0x1ae070878b05ce 0x14ba0d0c4631171 0x14443c341cb86c2 0xd1e070878b0396)))) (q (q (q (w 0x3841f5c5110f15 0xff60fb88f687f3 0x15b439c811f0f1d 0xfac07087870b0e) (w 0x17a08fc0e1068e 0x7dc40f4347851e 0x10dc035878287d7 0x1e1c1b285310b26)) (q (w 0x1e1c1b2864307f2 0xa4c0c6406b87f2 0x1ac0338750888f 0x1240238045013a) (w 0xd9415a82b3055e 0x1e22022c3f90f0e 0x1e2c02286a5105e 0x11619d872101c2))) (q (q (w 0x10dc4a28b0d153d 0xb841b4808b1062 0xcec39082e505c6 0x1dd41a083f90f0e) (w 0x11e08f80450eb6 0x1e0c3be864d0249 0xa7423284610bf2 0x10dc373802b0d8e)) (q (w 0x1e2c17382e305c2 0xd041fc878701c2 0x47c022875b0eea 0x14b2024c0470d4a) (w 0x11c35280490a6a 0x1dd41a083f90f0e 0xb8c08f80450eb6 0x3843c587a305ca))))) (q (q (q (q (w 0x11e62a83ec808b 0x12634e826f0dfd 0x96a033c51b0e2d 0xf3c4e3406b8c36) (w 0x4e452f83d281c3 0x75a08fc1eb0366 0x18ba092c1b314be 0x15ec570429d80a6)) (q (w 0xace0d98888855f 0x1662124c0450491 0x11430242b5808a 0xb8e02285ae85c3) (w 0x182a172c0450b35 0x1142f742e7808a 0xfe602285968677 0x2132232c0450b21))) (q (q (w 0x1141c444e9808a 0x91e02282468713 0x2a5207ac04501e9 0x11409a4535808a) (w 0x11602289b2826b 0x2522aac4c70869 0x32f204acbe1075e 0x17cc170459181ee)) (q (w 0x165e220891e85c3 0x1882140c4d90501 0x122ccc993131a 0x20bc23580870cce) (w 0x1f1428c890a8b37 0x99c66b81e08b5f 0x22c1b4853f065a 0x18cc28f87a1123a)))) (q (q (q (w 0x16bc1f187fb0c96 0x92c3e9844d091e 0x31fa2d7c7c50ede 0x1f142d785ef8aee) (w 0x1eba2cdc59b0b5f 0x32a43128615145e 0x2f2436d80ff072a 0x1e8412583e3069a)) (q (w 0x242a302c7d3105e 0x20bc3d0852f0a36 0x11ac302460b86da 0x182c056852f0a62) (w 0x166c38c46058ede 0x19a425a83e1029a 0x166e41780870c0a 0x166208fc079023d))) (q (q (w 0x166609c81eb0366 0x1eba302c37d109d 0x5c427460b8696 0x2af440284b30942) (w 0x1f4c11e809103c6 0x145c39a85150f42 0x8c439a40178fae 0x274c25585170a8a)) (q (w 0x2d7a30dc74d0fa6 0x57402c462f8432 0x199e10c891c82bb 0x1f1c392805b167d) (w 0x31ec0e786ac8cd3 0x282456546698cd2 0x106c13e86690e4a 0x14443cf84ab18f6)))))) (q (q (q (q (q (w 0x1d7c22c879b086e 0x11242928b7d08ba 0x1edc1d289f08cd3 0x15f42d4857d11b6) (w 0x117c18485110f3e 0x32c42be87cc8d4b 0xecc16246a58d4a 0x1a9444046ad874a)) (q (w 0x1b0e1b5828e8d4b 0x1b1e1d288dd13e1 0x232c02c812705fd 0x25ea17fcb2907ba) (w 0x43c04b43dd89fe 0x77c00c81591196 0x8640ee81c104b6 0x59204bc7250b0a))) (q (q (w 0x7ac47087970282 0x1aa43c9802b012e 0x11c429640978ebe 0x1bac2c2809702b3) (w 0x97c058852e812f 0x1c1604b85850dcf 0x25c38280991195 0x1b2a04bc585002a)) (q (w 0x86466a417382e6 0x1c8610f8b5c8e0b 0xe861d084650c3d 0x142629684370a11) (w 0x8840fd82b90739 0x149a15cc22112de 0x49c02c4047808e 0x7cc37541278226)))) (q (q (q (w 0x187e53e873c873b 0x151a39cc5130015 0x169402e475186fa 0x70a15cc2b90f42) (w 0x88412d825901c6 0x2bca0e1c2b90e7a 0xa3c21a42b985ee 0x130416183c28b4b)) (q (w 0xf5611283d48983 0x121a074c0e907bd 0x28c43654487817e 0xf5400587a1090e) (w 0x6021eac8810f2e 0x86420541818432 0x70c1ea873d0bbe 0x102e1d9854287ab))) (q (q (w 0x279a0b9c20b02e5 0x1e821a7c09d069e 0x8c403544878e22 0x117c150841a8eb7) (w 0x1e7202fc49f00be 0xf5422f85110a5a 0x7dc00a879c8543 0x1a94334834e8ec7)) (q (w 0x80c0d7805f13ea 0x2d1c52a873d0f9a 0x1d8c150879f0956 0xf540e187090dd6) (w 0x1c141ea405f813a 0x32c202fc05f0d52 0x187c24342a18956 0xf5402f87670f3e))))) (q (q (q (q (w 0xf5202fc3d51012 0xd3e39e800b0542 0xd3c671861f0f3d 0x96407188ca869f) (w 0xd3c071c21904b6 0x12ac11e8544869f 0x28240af805e890f 0xd3c3d0855b09be)) (q (w 0x20cc48a405f87aa 0x1b2c52086c68c3f 0xd3c3d08173090e 0xe74236875f086e) (w 0x1bac0d7846b0f3a 0x38c39e83d500be 0x1e7465881c30e12 0x1a961ea805f08d6))) (q (q (w 0x1a943658a410765 0x1e7c0b98bcf090e 0x1d7c1ce81af0a22 0x11ac236879d0dd6) (w 0x70c384805f086e 0x1cf41a787a107aa 0x17e1ea82a101c6 0xf5402f8a990f39)) (q (w 0xf54056852e80bf 0x23c0018c3a815b 0x1184056880903c2 0x23e3ce83d50a5a) (w 0x8bc056cb9d1435 0xa861188cd482e7 0xf0a1a7c511011d 0x12942a18545047a)))) (q (q (q (w 0xaf4161834f0f3e 0x187c3c9439d87aa 0x8f439e86cb03e6 0x6cc29282030462) (w 0x1bac22c81c30e12 0x70e047805f0f36 0x151c497837d13e1 0x23c658839d0386)) (q (w 0x27c42528ce28387 0xecc1ea8b2d074a 0x23c65881c3165a 0x27c41bf8b028387) (w 0x23944978545094a 0xf541a7879f0462 0x105413684fa869f 0x150a136c5fb0c6a))) (q (q (w 0x340eb437f875e 0xe54566400d801e 0x75e28a87a0801f 0x322a1cec21f0e99) (w 0x150a1eac8ad0756 0x128440644878942 0x15dc00b43d587aa 0x24da00bc4ef07aa)) (q (w 0x6bc0f8802b0416 0xf5608283590df6 0x2445d8824f0df5 0xd6408283d50db6) (w 0x93e37d81af0056 0x2fac109832b121d 0x84e25c823b0a96 0xcae11c8ab10ef1))))))))))) (q (q (q (q (q (q (q (q (q (q (w 0x3fc35c82c10db5 0xec419542c1820a 0x1ae44fa80f70db6 0x3b429282c11a06) (w 0x1e84612891281db 0x52160c7d9076a 0xc4452e432b8b0a 0xd841d7840f080a)) (q (w 0x1341c0803887ab 0xf542a182d5061e 0x242c5d78361075e 0x1ae201cc7d9052a) (w 0x147c3d0824f0b5e 0xa54208823b0e32 0x93e2908735131e 0x24742e88a450d71))) (q (q (w 0x1fec09e87a10caa 0x2ea432a42d58a3e 0xc3e0f883590056 0x174456b8b0f1489) (w 0x104c52643818b46 0x13ec1c085ff053e 0xac1ac81f1061e 0xbdc226891d0d72)) (q (w 0xb5438c80ed0376 0x32444fa40ed8e6a 0x1cd416a871901da 0x263c2928521049e) (w 0xf2076c5770fa6 0x3b437d424f8a52 0x14ac280854281db 0xebc2bc83d50072)))) (q (q (q (w 0x242a01cc3610fb2 0x1d12076c7d901da 0xfe41ec42d588d2 0xf5602d8ca28703) (w 0x1cba1ecc4ab0a95 0x2eca1fcc7d1047a 0x15fc25185470942 0x87c35486b30827)) (q (w 0x1cbc4f488f48a03 0x128c4af88188a57 0x2b722bbc21f0a8e 0xf6c2ae461f8432) (w 0xb141df833e8c6b 0xefe23a815a867f 0xf7a352c8d30841 0x1f2c36d46c786f6))) (q (q (w 0x1d8e28d87c28e8b 0x1e4a3b8c5210e69 0x15b429747759682 0x166a3bec36d0ef3) (w 0x16bc60d459b9402 0x2ddc06888848b5f 0xda40028acb080e 0x2474125812d015e)) (q (w 0x1fbc04581e10b5e 0xbc5a840af8b36 0x7842d780af016a 0x166c04587ef06d2) (w 0x1e842cd8c30805f 0x2be652802f805e 0x11243e287e50edd 0x23c2068c45308ba))))) (q (q (q (q (w 0x6bc51e8363075e 0x2f2411d86db0e32 0x1b3c06885110fb2 0x24740f082030f5e) (w 0x7cc05787a10116 0x2be37d802f0fae 0x97a068c05b1185 0x1bfa203c575024e)) (q (w 0x15ac2c287190016 0x16be1b587e88b37 0x1ac2367c5210e1d 0x1c6219cc339079e) (w 0x1e0e2c2856f1096 0x1e1e101891d111d 0x1c523c4c51d0df9 0x269c57c459b8b36))) (q (q (w 0x14643c5c7150e2e 0xd0414589408f1f 0x20bc3c447a384ce 0x1a743c5878f0e1e) (w 0x1e3e34e87150fde 0x1ec63c780670e11 0x1a723dac52d0e29 0x1c3a3e3c715067a)) (q (w 0x212c5908a9914ca 0x1fa6381870b0516 0x252411885230df9 0xfc407a83888ff7) (w 0x2a743fd86ff07d2 0x35c2c78a3704d2 0x16b42d886251672 0x1c0434486190c2a)))) (q (q (q (w 0x1c4c19982f70516 0x147c38743898516 0x1c641c48a990d13 0x14b421b83370fd2) (w 0x1c2c297836f0e06 0x1c0611889488713 0x1b741c483e10d11 0x1ec43c787090d3a)) (q (w 0x13021c4c7c70e2a 0x13060b784c505b6 0x1e3c344c51b0e11 0x1de21c4c3890f16) (w 0x1c2438c869d86c2 0x1c5437f80490016 0x14b23bcc389013a 0x14b227fc97b09fe))) (q (q (w 0x38c37e478f8b0e 0x1c541b086888f63 0x1fa62c3852e8f8f 0x1f1e3e387150ef2) (w 0x1c5a287c4a50a1d 0x2743bc87c71662 0x318443c47798712 0x2ccc1c447c78462)) (q (w 0x2d3425082868ff7 0x2d942a283a70a1e 0x1c2438a87191162 0x2c1c4809d0092) (w 0x14dc3c587fb0dfe 0x21fa287c53717f6 0x744191480d8516 0x23cc32a864d0bda)))))) (q (q (q (q (q (w 0xac08289e508b6 0xc9436741d186b2 0x1c243bc81d10e26 0x1c5438c809d0092) (w 0x1b7429b878b0016 0x1bf41c487fb0dfe 0x278436741d18a1e 0x143c37e81d10e06)) (q (w 0x1e2c3fd80490e12 0xe2404e87150a6e 0x1c241da870283a3 0xc961c4871504de) (w 0x7c438a85090c99 0x23ca284c3890dba 0xac284845b0376 0x1c6436e81bb064a))) (q (q (w 0xc963bc83890016 0x1bf40e8851d0e2d 0x1af44f7891a8a13 0xe2449280f90a1f) (w 0x142438481cf0ef2 0x143a367c3250dfe 0x1de438486cf0736 0x1bfc0e781d10e2e)) (q (w 0x184a192c509064a 0x1c2c2fc8a8b07c2 0x74438b83250c52 0xac3bc82f706b2) (w 0x19a192c7150712 0x1b74192806783a2 0x19c1da8708864b 0xc9619287030e2a)))) (q (q (q (w 0x5041c481eb1279 0x1c541928713002a 0x1c4a287c7030e16 0x1b3e38a83251536) (w 0x1c541928a990e25 0x1b74367850f0e1e 0x143e19287130f62 0x54367c02b1019)) (q (w 0x4140f887190aa2 0x1c4c28786ff0016 0x1c2c1a28715064a 0x1b7438487790712) (w 0x11c41b9852e802b 0x1c4c3bc87150f6a 0x27400a8315064a 0x11bc30940158712))) (q (q (w 0x74438b832589a2 0x1e0c3bc450f8e2a 0x28fa2a8c0150e2a 0x106c36e826708b6) (w 0x12142fc855108c2 0x249458a870f0c52 0x1c0c1ac82f71256 0x1af41cd80f90a1e)) (q (w 0x74438b87790712 0x1c2400a859b0e26 0x1672287c71500ce 0x10d40ad847d1a32) (w 0x11843798b8f084a 0x1c5400a87790f06 0x1c242878613175a 0xc940e8871700ce))))) (q (q (q (q (w 0x74438b80670e12 0x146438b40678e2a 0x347c381432583a2 0x1c5c38a89250a76) (w 0x124384810503a2 0x18b42f287f1013a 0xe2436e83230bd6 0x1c4c03386ff0ef2)) (q (w 0xc9438780150b36 0x1af468b8788802b 0x12438480150736 0x1de41c4809d00ce) (w 0x142200ac1d10e2e 0x1a2400a82030fee 0x190a00ac1d10e2e 0x145400a404986ca))) (q (q (w 0x1c5c288801480cf 0x1c24096877683a3 0xc2420243259072 0xf3c1d7835f0afa) (w 0x2fc45cb43098792 0xebc1af8be48713 0x19c19281d0880b 0x14c49a40678dfa)) (q (w 0x19a0e8c09b15aa 0xf7a00ac0150a2e 0x1604422406781d6 0x37e06f8246864b) (w 0x1a2284c8090bbd 0x16c46d450f8432 0x166e2b38be08aa3 0xcb2309c4e10ac1)))) (q (q (q (w 0x15445f846298116 0x41c17e45518a96 0x3a61c180e8820f 0x249a17ec2310649) (w 0x100406d43838736 0x2e4c16c82dd065a 0x210c40283bd0122 0x210c2bc874918be)) (q (w 0x270c289874285b3 0x210c2bc874905b2 0x26fa16cc3bd064a 0x1d2216ec17b1386) (w 0xb745a444018a2e 0x105216ec3bd0622 0xb7438d46898286 0x262c3e042dd9236))) (q (q (w 0x5bc2908517077a 0x25da35ec2dd077a 0x2eb439746dd877a 0xef42bf85468dfb) (w 0xaca37ec6fd0dff 0x1cc439586df027a 0x253c4c947038d3e 0x1c0a385c48f0e13)) (q (w 0x1b7237ec6fd175a 0x5437e870382f6 0x214237ec2dd0d7a 0x11dc21a470f8af6) (w 0x201439a8caf08fa 0x203c1888837067e 0xa3c04281170dfe 0x1c3c37e8703052a))))))) (q (q (q (q (q (q (w 0x8ac16c82dd0d7a 0x7bc4b486b485b3 0xb4435442dd839e 0x8dc0f681f70e4a) (w 0x1e5c2fd863a83db 0x7ac5d086a8867f 0x1e74575834f0e4a 0x8dc29b86eb03da)) (q (w 0x335419f41ed8e7a 0xbdc29386a90cc2 0x2f441ab82b30366 0x1604099879d0f36) (w 0x70c0ee857b0afe 0x227419fc237052a 0x254c1db44778dd6 0x123c0d9845b02de))) (q (q (w 0x5404b879b0f2e 0xa5c19987928c77 0x174431989390d12 0x192432a864b0c2a) (w 0x1c943cb848f0c76 0x1e6c0d9845b067e 0x2e9214bc015012e 0x5ee2a3817b0996)) (q (w 0x5ec14b83371709 0x8dc29b847715d6 0x5437581ed0e7a 0x2b444e41ed85b2) (w 0xa5e39e857b046e 0x1e5c2bd85130f39 0x1c9214bc73d052e 0x5ec3cb834f0a42)))) (q (q (q (w 0xa5e39e8297046e 0x2bea143c2871009 0x345c14b42d9857a 0x1b742bf8286867f) (w 0xa1a1a7c2d9052e 0x16c36e829705b2 0xa5c19f834f0e36 0x8ac14b877f05b2)) (q (w 0xa141df800480b7 0x202420e842104f2 0xa5e1128c5e850f 0xfc2036c06d0619) (w 0x9c216cc3f306ee 0x1a9a131c26305c2 0x52170c5470846 0x4ac000430d846a))) (q (q (w 0x1614455400185ce 0x1c9c1aa8a1c8257 0x15bc2c38735099a 0x281c237872b0a5e) (w 0x4ac397871f0a62 0x15ac455412b8e3e 0xcfe557801485cf 0x158c1a7c5190e65)) (q (w 0x1c6c00587350a5e 0x1caa095c5250256 0x4ae38f812b10e2 0x158c432800b01d9) (w 0x1cd2076c7330a4a 0x16142b5871b0016 0x2bbc07643558a4a 0xefe395812b0a5e))))) (q (q (q (q (w 0x4ac395851901d9 0x86e10d801488ef 0x222a31dc0ed0a5d 0x104431d868986c2) (w 0x1a9e1b683be8c77 0x5235ec1cb0e49 0x80c2a184bd037a 0x2c39a8b650772)) (q (w 0xc3c47946dd8a4a 0x1154082872f16ea 0x23744d5430f8dbe 0x33e436e83110dfb) (w 0xac22a8733020a 0xee42ec46dd81da 0x1c6c18886fd0dff 0x3b639980ed0dba))) (q (q (w 0x1b7c076851f0e49 0xefc1b4888a81db 0x2a6439546dd8822 0x1ccc2b186dd8dba) (w 0x7160e280148dfb 0x1c94387c26f0d3d 0x1b762b586dc8e27 0xd8467c81050d9d)) (q (w 0x1b7434f826f0e4a 0x1c4a367c727066e 0x1b7a36ec3651152 0x15ac36e871f0d9e) (w 0x2a6457646cf8ff2 0x3b417f46dd8ad6 0x1b7437e869f15be 0x1b3c38d87eb0e3e)))) (q (q (q (w 0x3b62b58a990e56 0x3b6076856b0a5d 0x193417a85390645 0x17e41e883cb0bda) (w 0x2a2c58e888d0bfe 0xd64015845b0516 0x1c9c17ac10505ee 0x2dd4397871d0d16)) (q (w 0x1bcc09586df01da 0x11dc2b1856d0e66 0x63a17fc71b0a5e 0x14e621a84c7173e) (w 0x14a42b1873305ea 0x2dd467c871d0d16 0x116c1b0828f0e4e 0x1c7c01580ed0e5e))) (q (q (w 0x9bc39282ff06ca 0x14e217ac71b0dbe 0x2ada29cc45b08c2 0x1cac29c8a8b0bf2) (w 0xac17b82f5061e 0x1c9c147871f08b6 0xbfc19b836106ca 0x33e439286df16ea)) (q (w 0x3b4397871b04de 0xbfe230843485eb 0x15bc07689c10e5d 0xa2c393430f85ea) (w 0x19342fc86210d9f 0xea4076872f061e 0x1bf657686dd85ea 0x8d400a813d02c5)))))) (q (q (q (q (q (w 0x26aa389c02b1162 0xe9c1dc855b09c2 0x1c9437e87330e26 0x17442fc829f04d6) (w 0xcdc2b786550c9a 0x1cbc22d82f505ee 0x1b74395802b01da 0x17e4545872684d7)) (q (w 0xac187864d04d6 0x3b439782f7066e 0x15bc2ad426b8dbe 0xa542b7818a861f) (w 0x62e076841105ea 0x972187c30f05e9 0x13ca119c23312ae 0x13ce2468383134a))) (q (q (w 0x8d42a38b6500c1 0x8cc35f84f30e66 0x138c270851f0e4a 0x6cc00a830f098e) (w 0x15bc226818b0dbe 0x3b439782f7066e 0x18613581a705ea 0xe6c44686cf0751)) (q (w 0x5445a873301f2 0xbd413586df0366 0x3b439780610e56 0x18421c86be80c3) (w 0x9ac36f81b3002a 0xbd42b780ed0e5e 0xf7c161865e80c3 0x62e2b78b2901d6)))) (q (q (q (w 0x8ce17a80ed061e 0x8cc5038a0b05e9 0x8ce344806180c2 0x146c39989ad0a85) (w 0x8cc59483f507b6 0x15bc03083610e4a 0x2a8417a406185ea 0x2a8c445406180c2)) (q (w 0x332119c0610d3e 0x33617b89470792 0x18543f68a1f14a5 0x8dc1e142358516) (w 0xaf416184cb082e 0x2a743048a5284d7 0x109c0ca848b0c7a 0xbdc26384dd09ee))) (q (q (w 0x192406b855b0516 0x1c7434582350bee 0x9ac39781b30516 0x22d400a80cd04d2) (w 0x10c36f8aa30e4a 0xdb419b80ed0e5e 0x1c9c500871f0a5e 0x18434f823307c2)) (q (w 0x260454f40cd8ade 0x3343998393032b 0x14bc1b682f7066e 0x2a8c39280ed0e5e) (w 0x1c9c500871f0516 0x18434f823307c2 0x35c17140cd8ade 0x652119c33b0b1e))))) (q (q (q (q (w 0xd3439782f70516 0x29c20cac7330726 0x8d617b86250c92 0x65607681950e4d) (w 0x1a7c0ca87ef0e49 0xdbc095419580c2 0x224c4a942698e3e 0x27dc11ac649046a)) (q (w 0x65414586df16ea 0x1c6c19b836d0e4e 0x1a7c1348443019a 0x14bc076872f00c2) (w 0x9ae27383be832b 0x9ac1b483e11115 0x18434f819504d7 0x17e451b8232832b))) (q (q (w 0x110c324864d0fda 0x2c8c52380d68467 0x63c0d684c9153a 0xa2c22182f70466) (w 0x32620d6c3cb07a2 0xefa171c1950ac6 0xb8c39283690de6 0x1a9217ac0610d3e)) (q (w 0xc4414c81d904ce 0x14ec32687870bf2 0x33438d849112a6 0x15b417b85630e66) (w 0x3b43978269032a 0x18434f8369077e 0xfa4393828b035a 0x1c7434586710c56)))) (q (q (q (w 0x15b417b80cd0e36 0x3b43978443032a 0x18434f86df04d2 0x1a2c0d6872683b3) (w 0x1c6c076872f0e3a 0x9a40ca856d019a 0x6b6030869f0dbe 0x2141968267128d)) (q (w 0xbdc1c3839b0d7e 0x12440d68a9e861f 0x1ccc0ec85fb12a6 0x6542b682f70ac6) (w 0x1c94076872f0886 0x18434f82690516 0x2dcc5a58014835b 0x1a2c18783d10466))) (q (q (w 0xa2c22182f70e3a 0xe6c35f838b072e 0x1ccc1c38403000a 0x1cbc0ca856d0ac6) (w 0xda41df86df01da 0x1a7c13482e30e4a 0x76617a872700c2 0x1c9c0ec8b750359)) (q (w 0x1c6c07682e305ea 0xd0439340cd819a 0x18434f8269019a 0x1912030c1950ada) (w 0x146c39240cd88e2 0x3b6095871f06ca 0x281c23885030e5d 0x1c94393836b0a5a)))))))) (q (q (q (q (q (q (q (w 0x2194095871f06ca 0x18439a800b01da 0x146c43240ed8a4a 0x1494005852d032b) (w 0xd9439280610e6a 0x3b4395846f0256 0x288c05140ed8e3e 0x1ee07c807b10b6)) (q (w 0xbdc24685550ced 0x4ae030873501da 0x4aa0d6c47d0869 0x1843a0872b089a) (w 0x11da095c4ef01da 0xc6c09541d98de6 0xb7c14781d90a52 0x1c9c1e780ed052a))) (q (q (w 0x1cd4292800b10ca 0x2cc41a7412b80c2 0x4ac1f0872b013a 0x1c6c076829505be) (w 0x149403087350016 0xd6417b807a8257 0x18439a80f301da 0x1a203dc12b0e4a)) (q (w 0x8740958725032a 0x2c38d807b0d7e 0x1ee29280610e6a 0x3ce03d826b0d3d) (w 0xda439284b51135 0x3b414a80f303b2 0x18403d869f09de 0xa540308735195e)))) (q (q (q (w 0xcf203dc4ef01da 0x304400a40f38b0e 0x1c9c66e80ec8257 0x161c35e80610e6a) (w 0x1cd4005871b00f6 0x18ea0cac52500c2 0x3b403d872b15de 0x1ec2c3819507c2)) (q (w 0x18439a800b0e36 0x238438d407b8a4a 0x149403087350016 0x2c820cac07b0e5e) (w 0x1c940ecc28b14ca 0x1a9c1df83690e4e 0x1cd40ca872b01da 0x16c421e423380c2))) (q (q (w 0x3b40ca872b0c32 0x18439a83cf156a 0x8cc34f80ed06b2 0x65444d40ed8e4e) (w 0x1cbc1aa80ed0d7a 0x1ec397832b00f6 0x18439a800b0e36 0xd2c393407b8a4a)) (q (w 0xfc2076c07b0e62 0x1ef206ec3d101ba 0x27f435041958376 0x9a6269869a8467) (w 0xd640f881050329 0x2d2c41e853a832b 0x1474415426b8926 0x6cc17b870a85c7))))) (q (q (q (q (w 0x1f4217ac13d08aa 0xc6c298430f91c2 0x13bc59284610e82 0x153414a828f061e) (w 0x123c41442958f5a 0x2bd423781b30f86 0x14bc29886430b0e 0x1be4125876d06ca)) (q (w 0x161c17a830f8f5a 0x14940058af50e96 0xa54187433b8df2 0xa56292800b0e96) (w 0x1d2c2c3833b0f86 0xcaa19dc5250016 0x4f417a87d102ca 0xc3c01582950f86))) (q (q (w 0x1d2c19d81cb0f5a 0x59637c85250016 0x1aba14ac7f50029 0x3ec00a430f84de) (w 0x1b1422d86d481f7 0x1a8c22d86b28677 0xc4416d82c4869f 0x51c00a42db8e46)) (q (w 0x1f140058742828f 0x1f4c005832886ab 0xefe04b879a872f 0x1cb446d8ccb0f99) (w 0xf4662081da8797 0x105e3df857f0aed 0x2d3a21cc4451981 0x7a4398443d8772)))) (q (q (q (w 0x117436f444d80f6 0xe7c44e89510e3e 0x1cba238c07b0e62 0x144439984710b66) (w 0x1cc4293807b0e62 0x152a238c44d00f6 0xd946314477875e 0x12461a086aa891b)) (q (w 0x52257c4af0029 0x14fc28542298452 0x274400a44f3870e 0x142e337801489ef) (w 0xa1a294c57d11b5 0x14a4005852517de 0x290c1d787390d5e 0x155661f80148a53))) (q (q (w 0x29d42948a4f0d3d 0x118c47645298016 0x19740c7446382a2 0x53400a457791d6) (w 0x53624284930842 0xece16283b30bb1 0x18b412a81a709e5 0x80c33286630bda)) (q (w 0x1ab42be88dc834f 0xf6c49f82c489e7 0x15f42ae857d09e6 0x121e2be84f3090e) (w 0x1ab2279c5790a5d 0x1aa22d9c5470996 0x2e141b085d98a3e 0x1abc10f85b28c13)))))) (q (q (q (q (q (w 0x1ae2304c5790c12 0x18ee3508a890e9e 0x145c35a46098c12 0x1454354463d8c12) (w 0x18f631e869e8c87 0x160435c85290d41 0x2a9c35a46458ace 0x14a435082310b66)) (q (w 0x14a6322863d0c12 0x15142a383d70d59 0x89432285290d72 0x254435743d78c7a) (w 0x1a8c28a85130d52 0x28ac2f3881511d6 0x2c6a294c3d7035e 0x1a6429480150966))) (q (q (w 0x2a2435c85650d02 0x1a6468b86428a53 0x82c3ee89148b67 0xf5c29486b30376) (w 0x2ecc0c482aa8c13 0x190c00a81cf0712 0x182400a896512de 0x1494600822503f2)) (q (w 0x1a6c43485290d66 0x2aea0c4caad0b66 0x2d1400a4389843e 0x62459886a08a53) (w 0x16ce247897c8313 0x52304c1b314d5 0x62c441423b8476 0x694098815e8c7b)))) (q (q (q (w 0x2ad2321c55b1622 0x1a82322c55d0792 0xf24525465d9512 0x131c24285590a86) (w 0x17ec316818f12a6 0x3fc40385e90bd6 0x197e17b845b0376 0x6260c4863b0d69)) (q (w 0x62231dc4311105 0x24bc1e141899662 0xb94308466f91ca 0x19de41280148c23) (w 0x7ea340c1c30e49 0xa742034689843e 0x3b434f440780a6 0xeee1dd80148d4b))) (q (q (w 0x119623286410939 0x5224ec36b0a5d 0x145c397464190e6 0x1af647e80148d4f) (w 0x20d2367c5150f35 0x143a36ec87910a6 0x1b3c3e783970b0e 0x8b4203809a8dfb)) (q (w 0x1acc137874710ae 0x1f3c37e879b0efa 0x27fc35944078d9e 0x66454346fd84de) (w 0x3f4128899102fa 0x1ea42f685d50c5a 0x4f400786750ce6 0x1bd434881b9092e))))) (q (q (q (q (w 0x1d1c36a80ff0fa2 0x88400a400f8f7e 0x9bc25d800f01fb 0x3e3a387d10dfa) (w 0x21c00281310bad 0x1d1c13786b3001e 0x1acc582879b080e 0x6043cd874704de)) (q (w 0x177a007c6cf0f9e 0xe5c0c0c21910aa 0x3e36787cf001e 0x520ccc1790481) (w 0x8e400a4221845a 0x89e1138014845b 0x520a7c14f0029 0x51400a414b8296))) (q (q (w 0x8e625c8014828b 0x52120c4b30029 0x5e40bb4251897a 0x7360bc81cc82ef) (w 0x5520a9c17902a5 0xfc00a415582f2 0x101e2548014807f 0x520b8c1710029)) (q (w 0xec00a41bf837e 0x12a645f80148077 0x52259c8bb0029 0x259400a44b992ce) (w 0x12f60bc894c8977 0x5237ec17913c9 0x2a4c00a470b92c6 0x1c5646980148e27)))) (q (q (q (w 0x52064c0c90029 0x25b400a471792de 0x1ce63c880148e33 0x523a7cb730029) (w 0x301c00a477797fa 0xbbe17780148ef3 0x523c1ca030029 0x5e44fc4787967e)) (q (w 0x67e0bc819e8f13 0xaa23c0c7810029 0x9cc00a42a982f2 0x1e2e0bc899a84e7) (w 0x523c8c8970029 0x5e4408405180a2 0x130e0bc84c28f63 0x52211c4230029))) (q (q (w 0x5e41e347b5930e 0x8fe0bc823e878f 0x520c1c1830029 0x5e414e44bf897e) (w 0x84e1098014853b 0x523eecca30029 0x304c00a43d587aa 0x1fee64880148feb)) (q (w 0x523a9c7530029 0xb8400a480599b6 0x7b60bc81ec802b 0x130202dc17900b5) (w 0x5e44dc42e182f2 0x5e60bc81d08983 0x8c42a3837d0cdd 0x1b3c3e7854d072e))))))) (q (q (q (q (q (q (w 0x9820e8c0bf062a 0x2bd40e886d50462 0x1f442a6801b072e 0x6e18a86cf0f9e) (w 0x22c45b2896b0785 0x1b3c3e7822503a3 0xfe41684261862a 0x1f443e98261039e)) (q (w 0x1b3c3e7801b15fe 0x1c043a34261862a 0x1f4c13086b304de 0x215a00dc7d10036) (w 0xdb44fa426181fa 0xb4629281cb0a5e 0x1d0a0a5c14b0009 0x2e5413d430f861e))) (q (q (w 0x514002427b800a 0xdf620382c4828b 0xe5e3c8814b03c5 0x77a1fcc22d0122) (w 0xc8402844078476 0x8ec20387018622 0x24945118ac6880f 0x20462b18640901f)) (q (w 0xba187c30f0f2d 0x1af2017c5250016 0x1ed611087b50296 0x156a409c1890d6d) (w 0x168c3dc418b8316 0x13fe68384fe903f 0x137c2998c0f07b9 0xf762b5855b09fe)))) (q (q (q (w 0x17a173c36b05cd 0x2a640e5830f0a3e 0x17e1ee856b067a 0xf741b685d9061d) (w 0x137e2b581cb1532 0x1e4c3af81411279 0x1fe426f826f09a6 0x14941b68ad1061e)) (q (w 0x18427783dd0652 0x17c2b581cb1532 0x1d7a02fc56b0a5e 0x17a26fc6a304de) (w 0x9bc3cf405f85ce 0x10f416242e78d6e 0x9bc0c4443d9362 0x1b2c08280bc89ff))) (q (q (w 0x50c13484ff0d52 0x189c030885915a2 0x15ac3ee805f0a4a 0x13bc19487eb09be) (w 0x1861ee8657061e 0x10f20a1c56b11b9 0x1842b5814317b6 0x120403083110902)) (q (w 0x1574188806680c3 0xc3a033c05f0ad6 0x19c17386570a32 0x13bc1ee832900c2) (w 0x15741e48a7a80c3 0x17c2b587110f26 0x2a643cb87eb0ebe 0x1842b587ef0ad6))))) (q (q (q (q (w 0x17c18a85c680bf 0x25a02fc56b0aba 0x1fbc3d040618fde 0x13bc03083290016) (w 0x17ba030c05f0a4a 0x30c4030406780be 0x18602f87c500ce 0x161404c88cb0dcd)) (q (w 0x184005832900cf 0x14c2030c4ef0a4a 0x98403d414396ae 0x11ac033814284d3) (w 0xd4a030c05f00c2 0x2c37d81f10056 0x1dbc10681050a4a 0x14c419b89f50b26))) (q (q (w 0x160c2358ba70fb2 0x149400586b91532 0x295a033c05f00c2 0x11ac2988067095e) (w 0x149402f806113ea 0xd6440687ae80cf 0x1f6401c8785020a 0xd5435c802b03e2)) (q (w 0x164c3b7824b00ce 0x1494005806113ea 0x19c1aa851900be 0x1bec02f85250496) (w 0xe602f85250016 0x2072033c3c704e5 0x19c03d81eb0422 0x1b6c3b7802b027a)))) (q (q (q (w 0xb0437d833704e6 0x23845c280170f8a 0x18402f86b90fb2 0x13bc01c83290b0a) (w 0x3e410880bc80cf 0x7ac59881648287 0x9ce1ea86d882cb 0xe419485850381)) (q (w 0x80c12c42c189de 0xb0413980f9017a 0x147c04b8165038a 0xca42c280610282) (w 0x25e03384ef0072 0x25c03d858501c5 0x25e27780390652 0x18405ecb310ed9))) (q (q (w 0x13bc01c8329012e 0xe4194858502b2 0x334194409789de 0x1aaa0a0c4ef0072) (w 0x504351850103b2 0x18404b86b70f0a 0x19c27780390652 0x18459840678df2)) (q (w 0x13bc01c8329012f 0x4e40a1406780ce 0x19c47087c28283 0x50e27780390652) (w 0x13bc01c88e10651 0xe420b832882b3 0x19c0a1815909de 0xca404b87c280cf)))))) (q (q (q (q (q (w 0x161454c84ef0072 0x147c27780390652 0xca40338361077e 0x161429784ef0072) (w 0x19e27780390652 0x13bc01c8a290651 0xefc28d8066812f 0xe4194809706c2)) (q (w 0xb8c033409789de 0x13bc01c8329019a 0x17c4708794819b 0x19c27780390652) (w 0x50e0e086d080bf 0xf3c0a183590b3d 0x17c03380970b0a 0x13bc01c832911c2))) (q (q (w 0xca447087a5019a 0xca419584ef0072 0x19c28c84ef0072 0x25e28e807a80bf) (w 0x238468940cd84c2 0x19c27780390652 0x318c01cc06100be 0x18628987c480bf)) (q (w 0x1e84033c0391949 0xe428887d68287 0x1af4049814482b3 0x200a0a2c22103be) (w 0x17c39a81430afa 0x50e01c87d718e2 0x28a059c0390165 0x6843b7416580e6)))) (q (q (q (w 0x6bc48a844908ba 0x12ac36d87a10416 0x13bc00b85150c36 0x50c1ad86fb03ee) (w 0x2cc3e280390fae 0x1ce03981348167 0xe43eb80b318e1 0x18b43ef87ae8167)) (q (w 0x1f1422985270cc6 0x145436d87a10426 0x1cd437d81f7002e 0x1f5c0a1835b00be) (w 0x1f5c63880b30072 0x4443e241358072 0x1f6428a87a10426 0x44637d81f70a22))) (q (q (w 0x2cc3ec821300c1 0xe43eb805f0e6a 0x1b6c116839680c3 0x1c401580450706) (w 0x1bec0518103014e 0x1e8403087350eb2 0x168c331862d026a 0xd6c05981110cca)) (q (w 0x1cd437d81f70286 0x13bc02f80390fae 0x11b4563876e808b 0x143c8829500e2) (w 0x168c37d81f70fea 0x50c1ad81110cca 0x17c39a80390fae 0x112030c0b3095e))))) (q (q (q (q (w 0x11601c87d70a2a 0x8ec1208beb0a95 0x5643ec40a388f2 0x2cc03387a10146) (w 0x152a033c05f0e6a 0x105409981e30642 0x114c1f982b7058e 0x1e841cc80610f8a)) (q (w 0x8ec28a82410db6 0xac40ac87d9002e 0x18cc3168067008a 0x2cc088865b0cc6) (w 0x1cd437d814306b6 0xe43eb84ef00be 0x239462440458eb2 0x1d3401c87d7075e))) (q (q (w 0x1b6c07c80f710ce 0x1f5c0eb8045002e 0x51c33b40458072 0x1f5c0228c7080bf) (w 0x48443040458072 0x462030c65102b6 0x6b42ce406580ca 0x19e37983e1084a)) (q (w 0x2042051c52100f5 0x1ec101878d10b2 0x1b140158488814f 0xe436a81050376) (w 0x147436c40b38d76 0x29c05989e10ac6 0x1b2c03d80a30da2 0x29e34c86c104de)))) (q (q (q (w 0x2ce2c789af0c7d 0xa6c163800d04e1 0x173c08e85fd1516 0x1d42e241038b92) (w 0x17cc0818a45026e 0x9bc08080f1056a 0x6ec01580b30692 0x2e3c18d874080eb)) (q (w 0x15bc28d86cb0167 0x118437983e10072 0x1b6c053856c81e3 0x3c4080c6c10016) (w 0x1aec292869903d6 0x582078c3e1039e 0x7940dd818f10ea 0xbfc1d484c70d82))) (q (q (w 0x2d9c362833b096a 0x3c4500883106da 0x1aec01c86d50266 0x327a078c6f308c2) (w 0x1bcc29281038a36 0xf8429281008223 0x46628d86ca8203 0x7ac0808067171e)) (q (w 0x118407881110d32 0x1d12033c1cf0d76 0x146c36584470072 0x32242e240f180ce) (w 0x40636586cd00fe 0xac0f5833706c2 0x11bc29786bb0d8a 0x19c07885870f1e))))))))) (q (q (q (q (q (q (q (q (w 0x72c08040f18d32 0xac19b856f03d6 0x62a080c6bb0d8a 0x404088c56f0072) (w 0x282c2b7852f08de 0x3c634c806701e2 0x1a640f581cf014d 0x1b0400586db0d76)) (q (w 0x1b6c365869d0a4a 0x3c4360800b04de 0x14ba078c5250d32 0x48629280f10206) (w 0x2aa42c780dd0491 0x17b42d886251592 0x79430e86190c2a 0x3741a0833281bb))) (q (q (w 0x1e3436683411912 0xbdc090856f0d82 0x153450086c50efa 0x1aec03385370d0a) (w 0x37607880390daa 0xe450087cb01e5 0x486292800b0d82 0x19c06e86db01e2)) (q (w 0x19c28c86d080cf 0x77c00c879880cf 0x20bc08c40dd83ba 0x1464368806700f6) (w 0x1ff41e786cc81e3 0x98424986bb0366 0xe436a806700f6 0x254c1a886c4826b)))) (q (q (q (w 0x9bc2f486cb0bf6 0x1b6c2b786c1094e 0x6cc0788699026a 0x19c03d82610926) (w 0x1aec22285190da2 0x1b02078c0390daa 0x161c09ac6db0016 0x3c629280f10ada)) (q (w 0x1b14644834913ed 0x48434c878f08de 0x1b0427a86490d9a 0x6cc36d82d1099a) (w 0x19c03d82610926 0x1aec22285190da2 0x48607880390daa 0x3c4090877d0c85))) (q (q (w 0xac30786cc8243 0x254c32685f905ee 0x3c4296846f0d8a 0x48422285190da2) (w 0x1ec13081b30926 0xe436a86bb00ce 0x48408186988243 0x3c629280f10a5e)) (q (w 0xdac1b086c30f65 0x2ca081c0390ada 0x2ce37984610072 0x146436880f10232) (w 0xcec2fd89528233 0x14ec40b86710d8a 0x6cc13783930d32 0xe436a84930d76))))) (q (q (q (q (w 0x1b0410686f30206 0x3c41f081190ade 0x1ec13085190da2 0xbe4365411980ce) (w 0x3c423086f30232 0x19c03d85190da2 0x15ec2b1813480cf 0x3c603386d90a4a)) (q (w 0x149400583c70d81 0x9841f080670db2 0x23e436d411981e2 0x46603386d90232) (w 0x1b64296863b014d 0x1a640f581cb00ce 0x1ec07887ef0d76 0xc3400a40a78232))) (q (q (w 0x1b6c00582f50d82 0x1ec34c81eb014e 0x1b140e581190fde 0xe436a85250092) (w 0x1b4403386d90d76 0x1b2a00ac0f107c2 0xf8436880150a3e 0x148c03d401581e2)) (q (w 0x185432286cc814f 0x111407881bb046a 0x292419b86bb002a 0xe436a80670db2) (w 0x1b0410f81d08233 0x1b6407883150232 0x7c44cb411980ce 0xac360860f0376)))) (q (q (q (w 0x327c34c86cd0222 0x111429282f70232 0xe436a86bb002a 0x44603386d91492) (w 0x1b2c137863d0d81 0x1b141b783650d32 0x292400a80390222 0x1ea088c0670db2)) (q (w 0x9bc36087c70202 0xdb436584730d32 0x292408881cb06d6 0x19c36c803915ca) (w 0x1b02080c01501e2 0x40436d800b1662 0x44603386d90a4a 0x1b04088836d1709))) (q (q (w 0x149408086db0016 0x1d12088c0670db2 0x5403386d907f6 0x444292800b0d82) (w 0x19e01c81010db6 0x44400a846f0e89 0x3c429680390202 0x1b4428186cc81e3)) (q (w 0x44403386cb01e2 0x1b5400a81010db6 0x145436b40158072 0x92c30f4067802a) (w 0x1b5c1128cb281e3 0x19c36587f7002a 0x19c28b86be80cf 0xdfa00ac0150dae)))))) (q (q (q (q (q (w 0xd5c14f40678ace 0x2c244ca410185ee 0x16041bf41119046 0x48622d89528233) (w 0x14643e28a010ede 0x124c21486710bf6 0x1bec01c87d30366 0x10641e8413584c2)) (q (w 0x151433784c1158a 0x8c44c78913123a 0xe412581350fb2 0x5209ac0bf04c2) (w 0x3ce0798135160a 0x8bc0468a1b0029 0x15ec63f408d802a 0x147c193808e826b))) (q (q (w 0x14643ec8231167a 0x1f5c12581350a5e 0x4d63e3852c811f 0x4de24982171629) (w 0x11bc3b781350fb2 0xe43e982610a5a 0x146c26887a0826b 0x85c58a876f08de)) (q (w 0x15ec3ec81438926 0x98404787c5026a 0x2343eb80390fa6 0x1f4c0a18260811f) (w 0x31840ed41358072 0x1f64118898f1226 0x1f6209ac24b026a 0x4d43e28519078e)))) (q (q (q (w 0x1f5c130808d011e 0x179c2e5864e811f 0x4d60d981f11456 0xb641cc848b00e5) (w 0xd644a985c1148a 0x1dbc22d82f7032a 0x18b409a835506a2 0x17ac2dd85cb0bf6)) (q (w 0x82c51585e70bd2 0x9840d987590d2e 0x27d43eb80390fa6 0x41437d81f1013a) (w 0x254a039c08f0e9a 0x1f6424984a7146a 0xd443b7845b0576 0x1bec01c87d30366))) (q (q (w 0x13b43ec414384c2 0x2440a187c50a32 0x1d344fa8073002a 0x1ce04e87d7011e) (w 0x31fc047c5790395 0x1f5c039809d13ea 0x15c40e58bae8287 0x50e03987d70286)) (q (w 0x51e3a685710a1d 0x1dbc22d802b1799 0x7c401c87d30366 0x54130820b0df6) (w 0x27d41a88147095a 0x1cc0a187c5028e 0x27f2039c7d7013a 0x1cc35c80f3005e))))) (q (q (q (q (w 0xfe400a402f8fae 0x1f14289802e80e7 0x50e285814a81e7 0x18120a3c5b50029) (w 0x8c4472892f0996 0x2fbc1bf414b81e6 0x1e8415d8015123e 0x1d4c0a5874d04de)) (q (w 0x1143e9845901e6 0x52e01786fb0d72 0x5407b860b1041 0x9bc3d082130576) (w 0x1f4c22c80f30e9a 0xbc37d86b9008a 0x152c25b893a82b3 0x3cc0ac82311386))) (q (q (w 0x2fac3238bf482c3 0x19942e8827902c2 0x5642c0835b0a4e 0xbc0a5845903ee) (w 0x1bec07982130366 0x58635c80450fa6 0xe3427d847b04c5 0x178417b8a6d0202)) (q (w 0x1f840b0876f0056 0x6cc00a860701f2 0x10443d082130e06 0x19942e8823101e6) (w 0x17ec331862d0bfa 0x16041ad85270cc2 0x1f4c22c81f702b2 0x52c37d86b9008a)))) (q (q (q (w 0x2b40794161805e 0x240a056c1590462 0x584056801501f2 0x52c0ac858106b6) (w 0x7dc02287d308b2 0x11601786fb0d72 0x2b602282a101e5 0x11405680af0e99)) (q (w 0x3124017c02f18e2 0x2b60178770808b 0xbc62d40af8f8a 0x52e07f89b681e7) (w 0x5662a384cb17d5 0x241c0b0c3410f5d 0xe1c5f585bf0ede 0x201c2f5862d01fe))) (q (q (w 0xbc39a80390fa6 0x13dc2de86b88317 0x242c07f818b163e 0x2bc0798159131e) (w 0x1f5c01787350a6e 0x5661a082ea815f 0xbc39a80af1865 0xbc28e8734815f)) (q (w 0x1dbc11c8ccc8317 0x1e42e08c59035b 0x706017873503ca 0xa6423d800d04c5) (w 0xd0402182f712a6 0x1dbc3d78a6d0516 0x70435c86f31402 0x4742dd85f90bf6))))))) (q (q (q (q (q (q (w 0xe342f285e70bd2 0xc5427988070732 0x6ec017873503ca 0x3cc20880390fa6) (w 0x363eb80af0406 0x1ae411c813910dd 0x341278b570a86 0x6ec125802f0e6a)) (q (w 0xe1c3eb80390fa6 0xbc39a87d91846 0x3fc0b087bc801b 0x14bc500890b0ede) (w 0x6ec017873503ca 0x1f1400680390fa6 0x1f5c0578203015a 0x52c40781ac81e7))) (q (q (w 0x27d403c80f709e6 0xe43e980f30d72 0xbc39a81e50fb2 0x1f5c05687c5001a) (w 0x12343de876e81e7 0x1ae44fa80f706c2 0x34079833716ae 0x1cd412581e50376)) (q (w 0x1f5c01c87d3005e 0x1f641ce80af0406 0x3602280af0316 0x8dc4c786390a89) (w 0xbdc13540458e9a 0x124c09040af8726 0x87455d40f38366 0x5428d87a10166)))) (q (q (q (w 0x1f6428c87c5001a 0x1d340068015008a 0x116017873518c6 0x2c7a08ec02f18a5) (w 0x1f5c5ab852f0456 0xef4022824b0a26 0x3400a811d0f42 0x13cc3d185068243)) (q (w 0x5c3e98b570de6 0x318c569876f0f5e 0x1cd412581210f8a 0x4743d08045005e) (w 0x1cd4619800d002a 0x1c4c00a4017805e 0x9bc55987a0823b 0x2b43e28c330d72))) (q (q (w 0x3400a8045002e 0x52006c02f0e6a 0x3437d40178762 0x84402d8014801b) (w 0x21400a402f840a 0xe1c1cd832d008b 0x147448e807a815b 0x19aa090c53b0406)) (q (w 0x124c06641618872 0x2d42fc8b12819b 0x21408b87610c9a 0x541338279116e) (w 0xe6c05683e707ca 0x62c0b081208317 0x5863798445019a 0x2a3c05682790ec1))))) (q (q (q (q (w 0x1fc42fd80cd0242 0x5844e3867b0cfe 0x2bc437687a50de6 0x1d920b0c5250016) (w 0x38456180b30092 0x19ac33988230c5a 0xca070c121001a 0x4c41882a300ca)) (q (w 0x4e0428117016a 0x2b4009839b0029 0x4c06680e08027 0x1961a086168067) (w 0x189433e80d701bd 0x186430a88010b5a 0x298c26a828b0682 0xbcc27440858896))) (q (q (w 0xd040428ab4815b 0x1bd41e785250016 0x1da2042c0390d22 0x1bcc01c80851402) (w 0x58401981150f7e 0x4c0068525013a 0x146429b803907c6 0x1ec3828b868027)) (q (w 0xe41f180130a3a 0x147434040138a6e 0x4e00987ef0026 0x1fa2019c5870fdd) (w 0x27f45e240138026 0x4c00685250016 0x2c9425a8b888027 0xdbc3af879b1936)))) (q (q (q (w 0x341b480390a4a 0x8ca009c01306da 0x2c04e807b0cce 0x2c9419e40858a4a) (w 0xe43af87930f36 0x1cf402d82e0819b 0x12fc01c85250016 0x33425a852f06da)) (q (w 0x1cf457580390f3e 0x4c00685250016 0x14940058aeb122e 0xd5202dc013001a) (w 0x1494005874b118e 0x28043e140cd801a 0x1484066842f0eda 0x37e02d83690026))) (q (q (w 0x1bcc070cb250f59 0xe400687d10f86 0xda400980cd0066 0x3345c280df00b6) (w 0x148402d83690026 0xce070876c8027 0x3402d80130109 0xc5401984b48027)) (q (w 0x3401c87d10026 0x2c3a587c30fd2 0x14ba02dc525001a 0x2c4fe871b055e) (w 0x14940098315001a 0x146c02d8b8500b6 0x2e143b1405b8026 0x216009805b1402)))))) (q (q (q (q (q (w 0x16c0428a0106a9 0x29c009405b8a4a 0xe41c484b4810b 0x2d5c009836f062a) (w 0x13ec4d283e8814f 0x12fc24283870366 0x3362bd84c502de 0x37e3df82a1001d)) (q (w 0x332053c0a700b5 0xbdc1e786f116de 0xcdc05387650f4a 0x2d5c04280df06de) (w 0x3401c8013062a 0xca053c05b06da 0x29c3b184b50a36 0xdb45ab808501be))) (q (q (w 0xe4006805b06de 0x4a02dc013062a 0x32009c05b0a3e 0x144c378405b8da6) (w 0x77c28c8cb4810b 0x1494643882d0de2 0x321c1258971119e 0x89461340a78a4a)) (q (w 0x9e4188805e819b 0xb0c075893080bf 0x31f40cf85610552 0x9845888ad50262) (w 0x864370800b001a 0x1bac5d58c2b0dee 0x1c1c066ccb5019a 0x77c0ee8019000a)))) (q (q (q (w 0x24400a40df819a 0x38601c86f48123 0x1d22075c00b0e91 0x10414141159926) (w 0x45e07987468083 0x4860d786fd0e8d 0x45e39b81170e95 0x1cda0b0c07b0e61)) (q (w 0x1c841d9418b89be 0x1124378419f8afa 0x1743a141ad8876 0xe428980ea8383) (w 0x17439e41c58382 0xb14258837f0a2a 0xe40cf80eb0afa 0x320e8c487001a))) (q (q (w 0x67c1bf8487038a 0x67e0e884a10afa 0x67c255857d19c5 0x67c46d83af113a) (w 0x1c6a0cfc0390afa 0x236c0e0805d0a42 0x342be819f074a 0x7160cf8311090e)) (q (w 0x7120e8c22b0029 0x15f40cf83a5165a 0x35668380d4838b 0xe940e2857d1199) (w 0x18d4006419f833e 0x766571800c83af 0x4aa0edc2e70e95 0x274301412b84fa))))) (q (q (q (q (w 0x1fcc00f850c8423 0x71c3284213851e 0x1f6c3ba41c78dde 0x10dc3b087a90f4a) (w 0x2c22c845308ba 0x83c00a4221801a 0x8b65a08668841f 0x2f44117c19f0ed9)) (q (w 0x1f94353423588ba 0x2f4211dc00b0fb6 0x116421b823b0426 0x8b4006800b0892) (w 0xaaa109c00d0016 0x2ffc0e082c50772 0x28ac00a422d8496 0x17b407d85a1035e))) (q (q (w 0x1fcc144832f0c3a 0xc240f98bff045a 0x67c1a1824b0382 0x7043df83110016) (w 0x2c1c881c18496 0x84c3b2839f001a 0x112422984590442 0x3421b800b08ba)) (q (w 0x8861d580148427 0x552116c57f0eb5 0x77c0ee815b0126 0x1e5c2bf82310fba) (w 0x11241cf85150722 0x114c3a184590f7e 0x146c3af423b8426 0x1e62124cb470eda)))) (q (q (q (w 0x924224824f88c6 0x8ec22c845d0d9e 0x9ae5b080148493 0x84c5bf8249188d) (w 0x9c613a87468493 0x9ce40c8b530fa1 0xa0213ac8b90622 0xf2c13f84d900da)) (q (w 0x8d42bf872d0956 0x144413a8bd10eda 0x116411d824904e2 0x10dc22e844908a6) (w 0x59c3b442358426 0x11543e041678896 0x8ee5b480390ed6 0xe4124c3111819))) (q (q (w 0x154a138c2350476 0x9c42d2841b09b2 0x8ec21b80390f92 0x116c3e74271846a) (w 0x59c05982758ed6 0x2ce11a823b04e2 0x9c63a3845b0e6d 0x1ac2140c71509d5)) (q (w 0x1342141c3cf068a 0x230a14ac0b3086e 0xa543a4857f043e 0x68214cc213046a) (w 0x1f3c22787c11786 0xa5405982350532 0x13ac40481228533 0x113c3e082990faa)))))))) (q (q (q (q (q (q (q (w 0xa5411a80b30f9e 0x92612481a0853f 0x292150cd170029 0xa64059829f0492) (w 0x21ea124c295046a 0x303465f42998292 0x1f043e7829f8622 0xa54124843f088a)) (q (w 0x2274059c2350166 0x8d4222813b0a12 0x6c1b542498426 0xe4007853710da) (w 0x148c0b04295877e 0x92414ac3bf052a 0x84c21b84450276 0xa52124c0b3046a))) (q (q (w 0xa560598235086e 0x1892151c5870b5d 0x93c03d42a98672 0xabe1248523049f) (w 0x54214866d1519 0x1c920b9c26102e6 0x244c3cf8173114a 0x1e4c35483cf068a)) (q (w 0x10dc14a82a3055e 0x92400980b3001a 0x1d2c01e824e82e7 0x1cf412484370a36) (w 0x5ce0b982130166 0x56c00284631139 0x5ce0b982490166 0x12a10ec21d0029)))) (q (q (q (w 0x1e9a124c2350166 0x9243ea857f0b52 0x1d243e480b3086e 0x8d40b982750426) (w 0x59c14787b28493 0x2cc0b982490072 0x92628d879682e7 0x113c3a1424f8f86)) (q (w 0xa560b982130e8e 0x10dc296857b0ec5 0x113c3cb8039052a 0x14b2151c1730166) (w 0xefc1098437193a 0xe414a82a30166 0xa562bf87208427 0x6aa151c6110601))) (q (q (w 0x84c11a80b302e6 0x5ce29081608167 0x802109c09907bd 0x1b4282423598fa) (w 0x6ae54b81aa80db 0x52157c07907a5 0x1fe03c807f03da 0x11b4468801f0589)) (q (w 0x1d8200fc31104f2 0x20ec3cf41ed8662 0x6ac0058525113a 0xa8a158c00b0a4a) (w 0xad63468169004e 0x1c456b89e30545 0x7cc15a813303c6 0x29f415842a386b6))))) (q (q (q (q (w 0x3f607e87fa8563 0x158c34085210f2d 0x1e74158800d1886 0x28043af42b59102) (w 0x192c25380f30d52 0xe43cd82b50bca 0x28c439242b78dd6 0x1fc421480150a3a)) (q (w 0xade01c879b056e 0xad400a822b02f5 0xac415b8b990f3e 0x1aa4537875e82f7) (w 0x4e40bd886f0cbe 0x92c11f879b056a 0x1a04006879f0072 0x1bac15882b71732))) (q (q (w 0x1e7c5cc878682f7 0x1c9415882b50a3a 0x320bdc17b04c2 0xac40bd822b8efa) (w 0x156c0d18b10847f 0x218c0068039047e 0xf8429282b102f6 0xac40bd8863056a)) (q (w 0x156c006417b8a4a 0x5ec28b879c847f 0x88e11180148563 0xac4392875d1961) (w 0x32158c17b0f3a 0x145415842b58aba 0x9d422287e4856f 0x1f241a342bb8f9e)))) (q (q (q (w 0x2cc15d829f0583 0x7c16080b2853f 0x184c0748ada8577 0xb1e0bb82008583) (w 0x2cc22282c102f1 0x39c20441798f9e 0x4fc16d868308fe 0x1ffc18a817910d6)) (q (w 0x13ac2ab81530032 0x9d43e784450342 0x39e059829f0576 0x13841ff83f70ab1) (w 0xd7c16d82ad0e46 0x6407381a104f2 0xa7c21b81530022 0x6842ab84eb0166))) (q (q (w 0xaec13a87cf088a 0x1f3c22284eb025a 0x2ce18882bb04ea 0x2884002803f01a9) (w 0x54102874f05ce 0x1b2206ac209040e 0x80c18a80d50976 0x824102820705ce)) (q (w 0x5410284b881ab 0xb5c00e40e7840e 0xb468282d30192 0xfc254877703f2) (w 0x543a78c05000a 0x81410180d501ce 0x2fb400ec2070412 0x1e02064c207002a)))))) (q (q (q (q (q (w 0x7410280c90176 0x81425c8207002a 0x3200ec207002a 0xee440240c98ace) (w 0x35425d82c481ab 0xd0448340e78452 0x1ad401c86b2827f 0x39e18880e682f3)) (q (w 0xac2102c34b0f49 0x32103c26f01ce 0x2424545420987b6 0xbdc01585390646) (w 0x1db4147833706c2 0x1f440dd873b065a 0x9bc15887ad0072 0x241438c8bd284eb))) (q (q (w 0x34269801d09ca 0xc4428b81e70016 0x1d214fc26f0562 0x41448584e70516) (w 0x741a4845b053e 0x79c005800d09a6 0x26da03ac4110a2e 0x278438c890b020a)) (q (w 0xc7403a876d199a 0x1f443ab86950622 0x9bc15887ad0072 0x134c3ea827500e2) (w 0x79c28b800b001a 0x18041f94275803a 0x174c316894b02fe 0x17ac00384790c2a)))) (q (q (q (w 0x121426185e30bca 0xc8c43783450502 0x1eb4149841b020a 0x11bc144890b0266) (w 0x740c689e10c62 0x1d5c13782b1013a 0x1f5401c87d10376 0x79c005800d09a6)) (q (w 0x1e13a83870a2e 0x5403c80750f59 0x1db40ca83610762 0x7413a8387000e) (w 0x79c005800d09a6 0x9bc15887570d2a 0x145c3ea80390fa2 0xd6417b8988800f))) (q (q (w 0x1d6015845b0646 0x1db403a890b0395 0x74003826704f2 0xac40f3800d09a6) (w 0xe43e8800b04de 0x1e50785170faa 0x1a00ec69d0019 0xe43b440078a3a)) (q (w 0x1e40a540758ed6 0x134c0038207002a 0x145c0f3800b001a 0x52c1de8d248297) (w 0x656003826f0562 0x158c3e780b3057d 0x52c1de8bcf032a 0x179c2e5826f0562))))) (q (q (q (q (w 0x81c0f384d317f2 0x145c005800d000e 0x145c64b4195820a 0x158c4564195832a) (w 0xac40a583bd032a 0x2c006800704de 0x72c3e7414b8a2e 0x52c2b3824b038a)) (q (w 0x34003826f0562 0x72a0cac5170016 0x3413782b10ace 0x1c0a585170016) (w 0x4e44ae82ae838b 0x113c0038207035e 0x3426981c50f82 0x65428b81e70016))) (q (q (w 0x6543bf8014832b 0x9bc158814b0ace 0x145c005800d000e 0x6542cd8d22832b) (w 0x34003814b00ce 0x9bc15885170016 0x158c3f78189000f 0x1c292807d001a)) (q (w 0x19c291817a80cf 0x19c28e86b680cf 0x1f4115414b800e 0x5ee0a580070a4a) (w 0x32e03380390195 0x2ec01680410781 0x6c406980db00b2 0x4240a7803f0102)))) (q (q (q (w 0x89c3a784b3000a 0xfc1b483ba807f 0xbdc249876c807f 0x131c21584f909ea) (w 0x55c10080bb1262 0x280429786f30086 0x5ec01f81b70132 0x1f400680670296)) (q (w 0x10606580070a4a 0xda42ed83850469 0x52c0bd803f0082 0x60c037403f80ce) (w 0x1ce4058830b070a 0x57c23086f31062 0xe4027802d0076 0x1582016c0031402))) (q (q (w 0x55c0d2820105f6 0xee04c865100b2 0x66417f84bd03f1 0xa3c001802d02be) (w 0xe01d804f1402 0x1409888e30bad 0x340e7824b0006 0x52c003852500fa)) (q (w 0xe0bd803f00ce 0x120a016c3630c51 0x83c29d403b894a 0x1cf201fc3870762) (w 0x2a8c00940418562 0x19e1df80408087 0x8ea037c1f3014d 0xe4464407d97ce))))))) (q (q (q (q (q (q (w 0x29e1588aea8103 0x4a058c9cb0025 0x1df400940bb85aa 0x34e01c8c0c8197) (w 0x230a06dc41104e5 0x1c4f941098072 0x4e3dd80128263 0xff2068c03901a1)) (q (w 0x9042a8414b86ba 0x5ee227860882bf 0x4020c1c44f0b65 0x7cc126410188ae) (w 0x66600387b0832b 0x1e220d8c0f71041 0x1c58541c58416 0x81e01c884083cf))) (q (q (w 0x67a107c1e50ee5 0x15bc00641a7834e 0x8ae2b1800c844f 0x3211ac5690019) (w 0x15cc006423b8aca 0x9ce24f800c849b 0x3213ac4db0019 0x1384006428189c6)) (q (w 0xa7e2b6800c8513 0x32156c5750019 0x158400642af8abe 0xaee2a68498801b) (w 0x52160c54d0b19 0x20c00a40b98172 0x8de11b80148107 0x5211ec23d0029)))) (q (q (q (w 0x46c00a42d1877a 0x42e08580148237 0xf1200ac3b70029 0x2fc1e142d3817e) (w 0x2fe05f812885ab 0xaba094c2730a09 0x253c0b142d7898e 0x4843f3832905ee)) (q (w 0x1cdc350802b0072 0x146c112874a82c7 0x148c38d42d990ae 0x17340f342d985b2) (w 0x169a170c1390332 0x2c456842e38622 0xb641da804085d7 0x207c62b42fb931e))) (q (q (w 0x183c2cc85ff0c82 0xf8439f82f70516 0x1c6c5a488c706c2 0x1cdc015898f0652) (w 0x10405886a105f6 0xaba17fc6e105b2 0x10b45fb84c70792 0x183c2fb86150fda)) (q (w 0x1a8401583e10516 0xc0639f832905ee 0x1d0c3c5848f02c5 0xbfc130808f0602) (w 0x2c417d873704e2 0xca401c898f0dc2 0x8f20b1c2d90082 0x18b442b8a7f01f2))))) (q (q (q (q (w 0xbdc1e781830ca6 0xb640208329011e 0x8cc1a4826102c6 0x1d0c39f86e1011f) (w 0x9c41da873684e3 0x20a2138c2d90082 0x1cfc370848f0242 0x9840b183290072)) (q (w 0x12413885790e86 0x9c616c80410e6e 0x1cfc138808f0e85 0x2c941f7408f8dc2) (w 0xd941b087370e7e 0x104194808f118e 0xf2047c16305b2 0x9c6047871b08c2))) (q (q (w 0x4c417dc0f9101d 0xca4177838705a2 0x1a84047871b05d6 0x1b8416c80410162) (w 0xdfa098c4690e6e 0xb6402081310af2 0xb842bc88448263 0xb8c09842e185ea)) (q (w 0x1cdc05886a105c2 0xca423486e105d6 0x23c38d82d90082 0x1c6c01e82710e86) (w 0xd84386403d811e 0xb64020808f0e36 0xb6438680408163 0x1ca2047c08f0e36)))) (q (q (q (w 0xf4058808f06ca 0xb64020832902c6 0x17dc31086e0807b 0xda4350833713ee) (w 0x1cdc145832906c2 0xb64020873f06ca 0x45c43a8198811f 0x21741f7814f0e36)) (q (w 0xf41948039050a 0x1a841b2873706c2 0x23c16c804106d2 0x23e047815a8163) (w 0x1b8404780b10009 0x23e01e874b183a 0x3072058c0e903f5 0xf43a5808f0de6))) (q (q (w 0xb641a88040822f 0x18dc145873e8263 0x85c58a852f0ae2 0x1d2c2498233011e) (w 0x98401c8121007a 0x45c39b8329088a 0x23c048882c811f 0x307409882d90082)) (q (w 0x23e370803d0e96 0x45e00681a303f1 0xf43a5808f1789 0x23e0678200807b) (w 0x4c614583490535 0x8fa0b1c289047d 0xf4200419988fa 0xf42898748842f)))))) (q (q (q (q (q (w 0x67c3a542338e86 0xb041d742718e8e 0x149412587870aaa 0x74449942858016) (w 0x6c439984f505a2 0x3b41588511036e 0xb8e2bf88da85c3 0x6aa175c2370a91)) (q (w 0xbd601c857f0f9a 0x117c2d484d900d9 0x1b60cf83cb0956 0xbd428b821f01a1) (w 0x584118810881a3 0x1f8c05442ff8afe 0x15fc17a80d1043e 0xbd410f8a6917fe))) (q (q (w 0xdd415240a98afe 0x9dc282843300d6 0xe43db82c50962 0x1ae233819f0afe) (w 0x1ac18287210589 0x104c05480050afe 0x15fc3a8406b82b6 0x6418b406b80d6)) (q (w 0x3ba054c1dd106a 0x87c03540d198aa 0x9de0cf8c9280d7 0xad2152c19f0df1) (w 0x9bc15842f586f6 0x24407b814a8563 0x80c151414b80e2 0xa8e082835b110e)))) (q (q (q (w 0x78a180c22303bd 0x172182c405025a 0x814293430b904e 0x2a24005819f12f2) (w 0x1e92102c6f10616 0x11640d681c18382 0x8141ad8527086e 0x1bc41858a890016)) (q (w 0x2440d88700840b 0x1efc3d2834b060a 0x174005819f12f2 0x1bc4112830b1512) (w 0x13bc16081d4860b 0x75600585250496 0x7543df84670381 0x206c12282a28383))) (q (q (w 0xe1c2a58241035e 0xc2407783f10592 0x17b4347822500ba 0x4140ea87bf0ba2) (w 0x7040d68b0906b6 0x168c331862d060a 0x2c1858a890cca 0x1bc410286591046)) (q (w 0x90416041c18f4a 0x2c28981c083ab 0x2440ef41c180aa 0x174120c23d040b) (w 0x22c0a58a888547 0x32f4042414b8016 0x21607b800b0bda 0x199428983eb0de1))))) (q (q (q (q (w 0x15140e9800b010a 0x33c029817716be 0x78c09781430622 0x8940fc8b0300ba) (w 0x21615181ff1512 0x23ba097cbe71259 0x4bc37286f108a2 0x1c45ca87170416)) (q (w 0x2a2410880f7010a 0x174005822503fe 0x1560e080550546 0x35419f8a6906f9) (w 0x2c037805480bb 0xbbc0ea805c80ab 0xc44028405d8452 0xe7a028c2d118ae))) (q (q (w 0x8fa02ac00b00aa 0x732042c273049a 0x21411f825f0502 0x724126825e810b) (w 0x40458083ea81ab 0x82c40541018056 0x11c433285ed089a 0x8fa097c00701da)) (q (w 0x9cc157414384ea 0x11b413c870a82ef 0x3e406885268383 0x11a068c34303ee) (w 0x69c2a2404781f2 0x11c402a823b04ea 0x128438d8b7b01fe 0x72616182bd05a6)))) (q (q (q (w 0x7260e483430e4d 0x1b40d3811104e9 0x196425084790a8a 0xe1c331862d07da) (w 0x267c29a825280db 0xbcc036823b079a 0x18b459183f307da 0x23ac33286630bda)) (q (w 0x72465f871f06ae 0x1c7438d8b7b01fe 0xb541c384790d16 0xb0c15e82d30942) (w 0xb0c15e82d3052a 0x2e605c81fa80db 0x20e0418091061d 0x3ec12580fd061d))) (q (q (w 0x92c041830081fb 0x446111891c8107 0x5da0d3cce103f1 0x25e40d683c90476) (w 0x1f0c02a8c8507da 0x18b40f9851106b6 0x5de07f8cbd0bd6 0xbc429f85410251)) (q (w 0x15421b8979035a 0xd0c64283f30722 0x1abc04581df0f4a 0x7cc2f5862d02ee) (w 0x3fc1c380fd197a 0xe42094c6f10106 0x2b2a094c129075e 0x1f448a4177825a)))))))))) (q (q (q (q (q (q (q (q (w 0x1f619b836706c6 0x78403e81770659 0x82c04586f1035e 0x1bc09480fd0106) (w 0x6b402d897880fb 0x1bc1a585270722 0x31ac2f3881500aa 0x20c07b80fd0416)) (q (w 0x1e9403e86af0de2 0x8ac127405b952e 0x4b40ad8a83040e 0x1be02d800b0f82) (w 0x14b411f82070861 0x5ac047407d8456 0x1e5c2ea817d0622 0x125c214851b0cea))) (q (q (w 0xcd4099807d0f86 0x32c04c806f000a 0x6dc00580830416 0x1f0407e80390f7e) (w 0x7c4378406f80b6 0x1ef203ec06f0d5e 0x10dc3b289531126 0x8ac297852d06ca)) (q (w 0x82c1a284290f86 0xe43df81b70016 0x3dc07e805b0f82 0x1fc42fd801d0106) (w 0x3dc12a85e50bd2 0x1f403786af061e 0x2c041820b0496 0x3f401c87bf036e)))) (q (q (q (w 0x16e3d2805b0f82 0xb12037c1990589 0x151449784c10c5e 0x15ec118803904c2) (w 0x2a203ec05b0e86 0x8c42bd88450196 0x23e00a85468107 0x1f8a07ec2f70e11)) (q (w 0x89c29741298af6 0x12422284f5099a 0x3cc3b2824906ca 0x1d0c21486710bf6) (w 0x1bc40d9849700b6 0x1f0c01c87bf04c2 0x1f4127416b80fa 0x1d0c0b580f1040a))) (q (q (w 0x8643a1407d80b6 0x11cc06e80f180b6 0x161c297852d06d6 0x16c3a1803900fa) (w 0x96c0df812680fb 0x46c02c40dd84b2 0x1f428887c080b3 0x3c607881dc80fb)) (q (w 0x1d0a034c23100d1 0x1f43e1805b078e 0x16c3c180f080b7 0xad4074868880b7) (w 0x3c600a82ea80fb 0x108c12887510589 0x962093c30d0946 0x87c12d8c0f033a))))) (q (q (q (q (w 0x16c1cf416b9662 0x5ae0b5857b0f82 0x5de02d85230e55 0x8ac0bb87ef0f2d) (w 0x1cac00386af0f82 0x5ac3a1805500b6 0x45e074811682d7 0x5ae02d839f02d5)) (q (w 0x1f0c02d851d0e55 0x7a4005405b82d6 0x5de28c805a82d7 0x1d220bec51300b5) (w 0x8f42a3419d807a 0x1f540648015035b 0x16c29081610196 0x726290805a837f))) (q (q (w 0x16c2898177037d 0x6b40038160837f 0x6b6064801507ae 0x1ada0e6c5150081) (w 0x1cc39941d387ae 0xb9c00e87d483ab 0x6fc0ce81ad02ee 0x1c6a0d6c05b0a26)) (q (w 0x82418941bf842e 0x147c02041dd856a 0x147c02d41f380b6 0x1be448806e83ef) (w 0xb20ffc17300b5 0x3241d7837f00de 0x7fc06587d50622 0xb5a016c1f302ee)))) (q (q (q (w 0xb2037c4f50412 0x61a016c05b0a26 0x211439785ed0406 0x11c4064819f0cca) (w 0x74c00380ed0e66 0x7424d40ed8a32 0x9413685e8840b 0x6f412a80270056)) (q (w 0x123c22781af027a 0x1f5206cc29f01b2 0x82c06c81cb1006 0x16c076831504c2) (w 0x74c07b81f3040a 0x6b4119802d02ee 0x32c34d402d82fa 0x1b8406f807b000e))) (q (q (w 0x144c37b40d9805a 0xb602d802d01b2 0x1bda06cc3a51399 0x32c0e940ed8a22) (w 0xb415681ca835b 0x222c28f81c2837b 0x6f401682ad00b6 0x8640fc40a5814a)) (q (w 0x2960be80a4837b 0x96c12c81131189 0x58408f876a8227 0x8fa0fcc6f70f9e) (w 0x87c01682ad0226 0x1cca016c0a5005a 0xb1a052c05b0a42 0x2fc06782bd009e)))))) (q (q (q (q (q (w 0xcb405a831105a6 0x4b40aa8acb0022 0xda404c81e10222 0x22c01682610faa) (w 0x5dc35b81f3014a 0x752008c05b0a26 0x1d2c04e81db000e 0xb342d58036809f)) (q (w 0x174c319817f082a 0x24442f28027004a 0x3f40ef82030646 0xe43e8844f091e) (w 0x2440f8810504de 0x4f40d780070e66 0xd6c5d88886804b 0x6bc01287d508a6))) (q (q (w 0x76c02d8091009e 0x7c40168105013a 0x443a580070e66 0x3ec399402582ee) (w 0x1d2c04e81db000e 0x3212013c1770022 0xe43ea845306b6 0x9401381350fa2)) (q (w 0x16c0bb874b03e2 0x1b7a012c011005a 0x94370800701be 0x50c2f840118022) (w 0x8ac11d87ce804b 0xc5415b8172804f 0xde130823300b6 0x102027c06d1355)))) (q (q (q (w 0xde008803701ce 0x22e02d851303fd 0x1dea04ec3110101 0x27604e85430286) (w 0x264052c6c70569 0x2d601680110312 0x150c26082130569 0x440c484ef016a)) (q (w 0x27fa05ac02d006e 0x130415540bf8a7e 0x2d405f84ef0626 0x4401b81890116) (w 0x440458189104e 0x2cb4052802c806f 0x9c0bc808b0132 0x42201bc011006e))) (q (q (w 0xda04cc7cf044a 0x58201bc05b0a26 0xdc0ce800704c2 0x2d608b8b02814b) (w 0x104003824102c1 0x29409a819d04de 0x674016801100b6 0x153c297402d806e)) (q (w 0x2640038161004e 0x584020802d004e 0x440ce800704de 0x28a008c17d006e) (w 0xb602d86f701be 0x24bc61740118022 0x4201bca690a8a 0xda008c05b0a26))))) (q (q (q (q (w 0x41c54e40378476 0x4fc3d5409987d2 0x3540c940a38ed6 0x29612681d9181e) (w 0x20205fc2270a59 0x2062a285470442 0x97415a80e500b1 0x166126821d03b2)) (q (w 0x87402c80b91195 0x2e60ab81bc80b3 0x151a06ac08b0022 0x10c411f40fd8dd2) (w 0xd406241078a5a 0x31629b80fc806b 0x1f4207ec52300cd 0x1f52088c7d50072))) (q (q (w 0x42089c227046a 0x1f52034c08b00d2 0x440898069020e 0x5f402d851901aa) (w 0x2dc10d81fa8023 0x15fc08440698186 0x72a05bc7cf0f3a 0x87c05b40c38b0e)) (q (w 0x35615286f4816f 0x2c09d822d0115 0x146408841078022 0x6a083c05b020e) (w 0x10c00780670a6e 0x4ec04581070f9e 0x202033c0110016 0x8c417f857f0152)))) (q (q (q (w 0x4ec04581cf0222 0x5dc03380110016 0x4a40c2868080cf 0x44400d8af50462) (w 0x4ec04587cf039e 0x146403380110016 0x239200dc17d00b6 0x6c0458581002a)) (q (w 0x4440cf87cf0106 0x4402a82710116 0x38c04540158036 0x4402a82710b12) (w 0xbf43e840678036 0x9c400a80670d9e 0x6c045801100aa 0x3c200ac05b0a32))) (q (q (w 0x67411b8581034e 0x23a00dc0110016 0x161c24e4055846e 0x123c41487aa80cf) (w 0xc9437b81b300b6 0x1f540ff82310356 0x4400a800b033a 0x20445388348103)) (q (w 0x6743ea81ff0356 0x16c28c80110016 0x20e05381c28103 0x20402d851f1116) (w 0x5ea045c05b0a32 0x16c22784cd0856 0x202047c011002a 0xb4047808b0092))))))) (q (q (q (q (q (q (w 0x20611b80c48093 0x58443c89731069 0x44005819d0392 0x22e0bb87d50356) (w 0x16c041c51f0105 0x2122047c08b03fe 0x29e04581ff0092 0x6cc09e82910311)) (q (w 0x2c0ce8043089e 0x60c32a85d10116 0xb400a801105ee 0xa4435b40a980b6) (w 0x60c32a85d10152 0x23c02180a705ee 0x22c008800b033a 0xb422781b3027a))) (q (q (w 0x6b2021c01500b6 0x22c00a801b023e 0x2cc200ac043005a 0x10c024876d0196) (w 0x44005819d0116 0x6c00a8bc08037 0x22c02185870396 0x56008800b033a)) (q (w 0x58429783610105 0x6740218587002a 0x16c04580110016 0xa7412f401582ee) (w 0x560be80148037 0x1c6a016c00b0339 0x8bc3b4404382d6 0x1f5418683248093)))) (q (q (q (w 0x22e2c380dc8107 0x95c085811b02b9 0xb40a28172811f 0x16c0be80150022) (w 0x9840e4807a8023 0x5f4008879d002a 0x56208801183ee 0xb6a02dc2ad03ad)) (q (w 0x9e40d0836711a2 0x42053c01108be 0x11bc00840a99012 0x37613c8010818b) (w 0x42071c4ab0021 0x107400840f18842 0x42613f8010820f 0x42085c4b70021))) (q (q (w 0x524008411384fa 0x46e0a88010822f 0x42094c41f0021 0x16540084135894a) (w 0x4f600a89e88277 0x4209fc9ad0021 0x270c008414391b6 0x5263968010828b)) (q (w 0x420a8c7ff0021 0x32fc00841558ef2 0x5ae306801082bb 0x420b9c4030021) (w 0x5b400840c18182 0x5de0c6801082db 0x42018c0310021 0x295c008410d821a))))) (q (q (q (q (w 0x5f6583801082f7 0x420bfc3a30021 0x117c008418388c2 0x6363918010830b) (w 0x420c9c4eb0021 0x22f4008419d905e 0x6ae3b38010834f 0x420d6c6230021)) (q (w 0x21c00841bd9972 0x4e0098010810f 0x14aa0e1c2f90021 0x7c00841c9802a) (w 0x72e1ec8010803f 0x420eac2870021 0x5413141d98996 0x6860d0801083bf))) (q (q (w 0x420f9c3510021 0x118c008415f82be 0x7ee1f0801083ef 0x420ffc4f70021) (w 0x155400842058a52 0x5360a68010840f 0x4200ac01508c9 0x1fd400842098f0e)) (q (w 0x86611c80108427 0x42069c0d30021 0x17c008414f829e 0x886416801080bf) (w 0x42081c1030021 0xc00842238532 0x2ce05980108007 0x4201dc03b0021)))) (q (q (q (w 0x20fc00840db81b6 0x4ae09580108457 0x4204ac0950021 0xb8c008422d850a) (w 0x7060e08010845f 0x3ba008ca010021 0xe6c07c82830c4a 0x56c5ca82208463)) (q (w 0xa7404d40ab8156 0x60c0e185308137 0x2ae055807b0467 0x2f4437a8bd112b5) (w 0x1ad400387488473 0xe001807a8493 0x93e130824d807a 0x1a7c38f81010e5d))) (q (q (w 0x4d416241018dbe 0x68418881ad04a3 0x49e11a8126835b 0x94e0d0831102a1) (w 0x12055ccc90155 0x95e0ad82190426 0x99c159813301e1 0x1b7c38f81010e5e)) (q (w 0x4060c486dd00d6 0x6ae0ea80a90355 0x221c12cc2d11341 0x117408281af190a) (w 0x6ac36f871f0e36 0x95c0d0810112e2 0x1432080c18906b6 0x40412dc10b026a)))))) (q (q (q (q (q (w 0x6c40e841018156 0x11dc08c871b0e5e 0x8e410882570356 0x40412d819f035a) (w 0x152a12ec0ab0312 0x97212fc2d1046e 0x1e417d425d8a2e 0x814041825f070e)) (q (w 0x492041c5370432 0x20c03f802f0272 0x1dac0b081ef0f9e 0x3ac12986dd00d6) (w 0x62412e86f70016 0x942005c3150156 0xc440d5807f8216 0x32412d837e8107))) (q (q (w 0xc440a881aa824b 0x2ac092810102c2 0xe1c02341018016 0x68412f85430472) (w 0x1432023c06b06b6 0x2c055823502c6 0xad41e480470216 0x62408082dd046a)) (q (w 0xb12023c00b0156 0xdfc0eb81a18216 0x1c10b823502c6 0x94c0fc808082c7) (w 0x8d40938163008e 0x73c003821700d6 0x2c05581890202 0x11f40bd400b862a)))) (q (q (q (w 0x2e3c2988435084a 0x8cc12681830a5a 0x640a9400b8016 0x10d41478193014e) (w 0x2c139818502b6 0x11e12b80aa8033 0x682035c1ad0155 0xb02040c54b028a)) (q (w 0x29e03f854302fe 0xc44053821f0101 0xc6403040a78156 0x1b7a030c00b014e) (w 0x40638d871f0aee 0x1c6c02182ed0e3d 0x52403086a70a2e 0x29c1c382d1063e))) (q (q (w 0x212021c06b0156 0xad41ef80e5009a 0x2ac1888047046a 0x3d424584d6809b) (w 0x6545e5819b136a 0x321c4d0834305ee 0x1c7c36f813f0202 0x145c38d87270d16)) (q (w 0x1ac11c80ab0622 0x10c00c804d0d4e 0x14fc0584019808e 0xb14144823f001a) (w 0x6405583b90622 0x20c055400d8086 0xd8c0b987988033 0x2c00c800d075e))))) (q (q (q (q (w 0xc640e3400d8156 0x2c10f87990a96 0x34055831102a2 0x65a021c00d01d6) (w 0x254c0c783f10916 0x17ec31683990052 0x17ac3de820f0b96 0x201c07f85e70bd2)) (q (w 0xbdc1a081b30272 0x1d2464381d10053 0x5fc3e78043009a 0x94c3b58315005e) (w 0x1eac00c81610166 0x11c34987550dee 0x3418881510a96 0x321c01486e90156))) (q (q (w 0x14dc021804d0e92 0x2cc3d587550d26 0x584017876b0dee 0x5440bf87cf062a) (w 0x11c05582530622 0x32200cc00d0032 0x6404a811901d6 0x2ac006831102a2)) (q (w 0x340c18830801b 0x1c3c38d400b8016 0x662c08054801b 0x128c2a383a5027d) (w 0x102a014c581043e 0x2c44e402f8216 0x11e0fb87988087 0x1e62026c00b18cd)))) (q (q (q (w 0x2840264055810e 0x53c094404d8086 0xe940a840618226 0x1e62035c5450a8e) (w 0x20e02185df0236 0x1d2413780550d69 0x2c026879d0106 0x18408e40438086)) (q (w 0x23a026c0430306 0x10c01c821d0136 0x10c12680bb009a 0x2c1b98530809b) (w 0x9340c1852d0b0e 0x432030c04d0086 0x10d421282bd08fa 0x134030808396ce))) (q (q (w 0x2c126852d0a62 0x11c026c0430306 0x3041a780ae80c3 0x3c13081db0316) (w 0x14c429681030072 0x9bc03080df0306 0x2340208043007a 0x13402a800b009a)) (q (w 0x148c00588a2809b 0x1e4a030c04300f6 0x2c3cf86a90462 0x89c2988103009a) (w 0x10c40b81830a5a 0x3e415480ee810b 0xe5428d86b70f5a 0x40c0268817010a)))))))) (q (q (q (q (q (q (q (w 0x60c298852d044e 0x4dc35440858086 0x4ea043c79f0ebe 0x18ac06f81b308b6) (w 0x1db407c82f7124a 0x21c1ca851b0d6e 0x2c0078261009a 0xcdc29681030072)) (q (w 0x10c0c180610a62 0x14c40428083010a 0x10c0c1800b0a5a 0x184023824c80c3) (w 0xa7c0fd40478086 0x20e0218525005a 0x62c249834d0571 0x11c02a804103b6))) (q (q (w 0x934127800f0106 0x2c0268061007a 0x69c023c0430072 0x13fc020404d8086) (w 0x11c009804d007a 0x7f2005c00b0086 0x2a009c0e90346 0x632021c21d1576)) (q (w 0x11e1af80170122 0x2e4026c1231985 0xa4c0bb40558016 0x208c50e8afc80c3) (w 0x3c26684290cd6 0x9a414980bf02ee 0xe4021851d00f6 0x3e0058055018a)))) (q (q (q (w 0x186005806100a9 0x133450e885f01dd 0x1e7c1ca80bf0f5a 0x44435b80f900c2) (w 0x3142928043001e 0x154008800b00aa 0x4600f8306801f 0x15656c81b31449)) (q (w 0x5340d984cd0cf1 0x37413d805f0022 0xd7c0918031086e 0x2c00780ed0526) (w 0x1ed424980548023 0x441c38307099a 0xc421b801f0086 0xa4c007835f0246))) (q (q (w 0x103a008c00b01da 0xb12018c2a700c6 0x3c40cc80310606 0x3740c680a90126) (w 0xc6156835f0622 0x4401883210441 0x2c00782930246 0xc6288804a8023)) (q (w 0x67401840118022 0x330c008c0110246 0x443ea8c6509fa 0x7fa007c00f00ce) (w 0x10e432c4011870e 0x2c220835b0a4e 0x12e10f806a8063 0x3e0058389001d))))) (q (q (q (q (w 0x6a02ac0e30945 0x554002401b821e 0xc440a8821300bf 0x26c4027406181ba) (w 0x8dc2bf822f0dfe 0xb7c0e4813d0e5e 0x504186404f8dbe 0x3c0274063846e)) (q (w 0x2a027c5170016 0x2c9405b40678c2e 0x3c027876b0f56 0xdc444e800b009a) (w 0x31343e78059009b 0x16e42e18068809f 0x1e407c81410f72 0x1bdc02782150736))) (q (q (w 0x3c3b581610d6a 0x1f3c0528c4d0faa 0x1a9a027c04d189a 0x13c026823500aa) (w 0x294031818880ab 0x1f3c07185450dee 0x8d402a81610ed6 0x13e026800f009e)) (q (w 0x13e432480670e4d 0x1b7c1ab82f70366 0x145c00584410e3e 0xad411f83c9098e) (w 0x3c6268235024e 0x542027c04f009a 0x87c251854705ea 0x13c1d64055846a)))) (q (q (q (w 0x136026804f00aa 0x1cca027c19f1899 0x67c39740298052 0x145c01440558e66) (w 0x1ea2014c04d0246 0x12a02cc7ad033e 0x5840268cc90b02 0xf3c03240298052)) (q (w 0x23fc123404b8016 0x2ad4400867d115e 0x12c2db85f701ae 0xe43488a6309aa) (w 0xd64070802b03d6 0x59c005828b079e 0x38435987690f52 0xa403d80390496))) (q (q (w 0xca025c00b001e 0xa403d851d1662 0x12e005804b001e 0x1d7a026c0c30051) (w 0x1ec007804d0a46 0x22a031c0290096 0x196014804b0436 0xa403d804d01f9)) (q (w 0x25c014404d8096 0x30c291879e80cf 0x362034c02900f6 0xbc10f816f03b2) (w 0x1a400c811f0b0e 0xa4025807b00ce 0x660328063009a 0x12c00c851d03a5)))))) (q (q (q (q (q (w 0x44200cc02900f6 0x14741c4800b0066 0x149400780190196 0x66005802900f6) (w 0xe411f80130569 0x2c0148019044e 0x3f403d40138436 0x1f437c40338052)) (q (w 0xa400c822700ce 0x3c03380bc8097 0xac4c287b8809b 0x44435b87ad05ee) (w 0x5040c440638016 0x14940268063024e 0xcdc033804300f6 0xa400c82270a5e))) (q (q (w 0x69426e404b8096 0xad411f83df0586 0x12c01c80130036 0x2c00c8029044e) (w 0x4c0618c388027 0x150a00dc02900f6 0xad416283f5026a 0x16c007876d005e)) (q (w 0x64113852f0026 0x2c62007c0670052 0xcc007811f024e 0x14b400d806703a6) (w 0x10c00980cb0186 0xa403d8019044e 0x1c3a5400f8302 0xb2009c00f0e66)))) (q (q (q (w 0xb200cc00f0a22 0x2eca00dc00f18be 0x14402e802980da 0xb40cf80070a4a) (w 0x9646354033801e 0x1b7c2248033190a 0x7d423886650bda 0xd6c00d8007020a)) (q (w 0x64009819f01c6 0x3c005865d005a 0x3c28a802c8067 0xce00780330082) (w 0x10e11e82d10395 0x11241c380d10e7d 0x12e005800f005a 0x10c02582970395))) (q (q (w 0xb4019874b0dc2 0x12e00780190cba 0x168c0a58bfb03c5 0x1db437c83eb0cca) (w 0xb43c181c1080e 0x197401980190096 0x191c0f1404d801e 0x221c33282030ba2)) (q (w 0x32140d785270122 0x4141ad86f90892 0x2c016865d03ea 0x2b41f9405b801e) (w 0x17b43168a39079a 0x1b8c37281a9036a 0x245433286630d0e 0x57429e8527190a))))) (q (q (q (q (w 0xee41d382c508f2 0x7d4082835b070e 0x10c10580e3005a 0xcc00c865d00b6) (w 0x3c005804d0096 0x18e2248c8480bb 0x10c02e81cb019a 0x12c0fa804d00b6)) (q (w 0x1974016835b0032 0x10e007800b0066 0x12e007802d04ee 0x51a026cbfb072d) (w 0x6bc0b481330b22 0x354015814b009a 0x168c2e880190092 0x14f429386650bda))) (q (q (w 0x7c108804b03ea 0x13bc32e802d0086 0x734007800b0066 0xb2019c00f005a) (w 0x1cc0078051189a 0x10e007802d039a 0x149c33085fb05c1 0x9bc00381f50d4a)) (q (w 0x1a9c26684410036 0xb402180330cba 0x73200dc00f0016 0xb400c874b0482) (w 0xa841584043801e 0x3c00d865d0086 0xaec0b8803a8037 0x8a416084b30d5a)))) (q (q (q (w 0x14740098209040e 0x2c01685250e36 0x101c649403b801e 0x734007803b005a) (w 0x3c019802d0cba 0xcc1168c4c8077 0x197401d802d0562 0xec15880fb001e)) (q (w 0x11da01dc00f0cba 0x96c021c00f052e 0xc40e6800f005a 0x25c437080190e96) (w 0xcc32e802d0e8e 0xd2c02c4019801e 0x1124443851106b6 0x2c0fa86f50242))) (q (q (w 0xde401a4031801e 0x17d41c082e506ee 0x13d414682cb0916 0x8421389c709f2) (w 0x208c2e185fb04ca 0x17a412182450fda 0xd2c27885e30bca 0x248c48f825506ba)) (q (w 0xc42668441036e 0x640fa80f70416 0x1974019801b0076 0x66007800b005a) (w 0x1d1c4e980250285 0xf43a48c93001e 0x3c200dc00f0032 0x3c16c40218152))))))) (q (q (q (q (q (q (w 0x3c00d80258082 0x4e40f38aba8037 0x149c33285dd0e36 0x1d241ad801b0882) (w 0x2c37086a1007a 0x4540288241001e 0x2de2018c00f007a 0xf43a4835b0882)) (q (w 0x6fa019c00f0016 0xee1308035801e 0x1d2c27782250169 0x149c32d87f10852) (w 0xf43a4835b0882 0x3c00580330e36 0x6c00c80310076 0x3c012800f0d42))) (q (q (w 0x4d40eb82c48037 0xbc01e87490086 0x324c007801910ce 0x3c00d803d0e92) (w 0x3c01e8749039a 0x3c01e874912e2 0xc12481608037 0x1ada012c00f0036)) (q (w 0xc09140138026 0x39c00940038036 0x8ec0a1402f8006 0x80c135816a8063) (w 0x11c433285ed16d6 0x1a9c0c4800706b6 0xbc00c82d10062 0xc009801b004a)))) (q (q (q (w 0x4bc0d786de8063 0xc4556801b000e 0x1ba018c02f004a 0x6dc242813f0bf6) (w 0x1541bf86610882 0x1c06486a508e2 0x6c00c81d30026 0x2c018802f004a)) (q (w 0x148c00640038006 0x7a400780030082 0x6f2001c01b004a 0xa003c0030152) (w 0x3ec001400d8542 0x96031800a8027 0xda017c5970015 0xc00c86f9019a))) (q (q (w 0x4c012802f0dea 0x3400d835b0a22 0xbc2888812805f 0x2c2e889d8805f) (w 0xc0668b2e8063 0x2c22081b08067 0x354224892c806f 0x82c07b802f006e)) (q (w 0x144400d800d0026 0x32404a400d8016 0x341a583110f5a 0x3601780190a22) (w 0x34017851103a5 0x4e28d8040801b 0xac4288818903b5 0x25c4007800d0036))))) (q (q (q (q (w 0x984001400d801e 0xde0158936805f 0x1dac06f81af0936 0x5b4082802f000e) (w 0x3400182410faa 0xf9c198403b8036 0x17a430a85fb1696 0x126c253858b0bc6)) (q (w 0x1f3c3d580df0166 0x9043ea802f0076 0xee006801b0006 0xf600680c70035) (w 0xc188815103a9 0x1fc421487d5001a 0x1c3e78b6b0bca 0xec105803d001a))) (q (q (w 0x24da003c01b005e 0xbc0d7820b020a 0x1dac06f802b0036 0xc01e803b000e) (w 0xdc03a4007801a 0x7c4082820d001a 0x7b201bc02f0036 0x162c0798b4b07ce)) (q (w 0x17a430a85fb006e 0xbc0dc84a70bc6 0x6c06f816703e2 0x1c01c800303e6) (w 0x183c3d640378016 0x41412a85e70bf2 0x2c17b802b03e2 0xdc088876d1762)))) (q (q (q (w 0x9040f980df0372 0xbc00680030122 0xe600380390036 0xc05481e10005) (w 0xc4406d822a8077 0x1fc1154041822e 0x16ec56b876d0622 0x45c02081870bce)) (q (w 0x7cc01d8071172a 0xe410580df006e 0x6c0178003000e 0xd1400687aa800f) (w 0x7cc3b04037800e 0x1c1ac8345006e 0x28dc00481de800f 0x1aac1458a8b02b2))) (q (q (w 0x17e4174853b0716 0x192c32687ed0fe2 0x83424989530c92 0x6c01781b7062a) (w 0x7cc351844305ee 0x3400381790d6a 0x62435b84910016 0x1c35a81f30d46)) (q (w 0x3c0098007801a 0x1c15881888013 0x240ed40138036 0x1e00780070026) (w 0x132413d838f0001 0xfc02b853b00ee 0x16ec2fd816509ea 0x179c2f480b30fe2)))))) (q (q (q (q (q (w 0x37c0dc84930bca 0xd7c3e780f7038a 0x1c001801f008e 0x1a4c00d802f041a) (w 0x2c01e800d0eaa 0xc4406980208003 0xc42ff813104ce 0x2cc3e7803d0006)) (q (w 0xac00d802f035e 0x43b587ab0066 0x17da004c00b001a 0xcb4133829b1476) (w 0xa2c00180170386 0x13bc23a802b0886 0x1c3d580330012 0x2c00680010ed6))) (q (q (w 0x834019802b081a 0xbc00d81b7007a 0x34000876b0012 0x3dc59a82548003) (w 0x6dc00080710122 0x834001803d0012 0x6400e802f0036 0x7435a4001800e)) (q (w 0x64003800d0013 0x6400080088027 0x642000c007001a 0x6343e781c5070e) (w 0xd243b5801f008e 0xbc006803d0f56 0x6c00083370006 0x1c00c801d000e)))) (q (q (q (w 0x1f3c00f8bd88013 0x8c04f4017801a 0xa4c5a582f1054e 0x37411180df086e) (w 0x16ec5ca8071066e 0x9542f485fb0bce 0x8340db80f7007a 0x400b802f0036)) (q (w 0x2c00180090122 0x74000800d17b2 0x600980070032 0x643ea80c91005) (w 0x1c000800d0006 0x60038019003a 0xac435a829f03b9 0x64003800d0002))) (q (q (w 0x67409140018036 0x67412640038002 0x632003c00f0002 0x17a004c00106ce) (w 0x3610c80dd0256 0x3132009c00f18bd 0xa4646401780a2 0x57c00380030e66)) (q (w 0x1c00180170e66 0x72a00bc5170d4e 0xc39982d103a2 0x6628b86a7000e) (w 0x6400dccab0049 0x32345bd8013002e 0xe8404c4017801e 0x185431684951296))))) (q (q (q (q (w 0x132432c8663136a 0x11c417b828b099e 0x241a1871f0202 0x1ccc02882d10e4e) (w 0xc18a871d0d16 0x32345bd8449000e 0x2c01a8045002e 0x6628b8001001e)) (q (w 0x29042f082030021 0x3438f401181fe 0x6ec62680110a2e 0x32345bd8449006a) (w 0x2c0078019002e 0x3400d8012801b 0x3c6468b7b0032 0x1f3c013809c801b))) (q (q (w 0xc00687d5005a 0x1bda008c00f000e 0x52009c007001a 0x28c26482cf071a) (w 0x17ec316818f12a6 0x201c0dd85e90bd6 0x3fc3b584430026 0x1d240b0805100c2)) (q (w 0xc00687d50eaa 0x3c0058011000e 0x7441358080802b 0xc3ea83150dd2) (w 0xafa001c007001a 0x79440385e70b96 0x4400a80130166 0x340b080030e92)))) (q (q (q (w 0x40ce800f000e 0x1fc09681068007 0x240b98475000a 0xc44626819f075e) (w 0x40018363000e 0x13c35340098016 0x4b40be400d8006 0xaec02980ce8023)) (q (w 0x4fc0ba84830402 0x440848311058a 0x13bc0448005189a 0x2c0048045001a) (w 0xc62681250002 0x16000819d0a2e 0x140b080071991 0xb40018124800f))) (w 0x1a001c00f000a 0x60008003033a 0xe12001c1570015 0x182010002)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2481618 : (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) p2481618).2 = 0 := by rfl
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
  exact refute (finish_target 6 217 (init4 good) p2481618 ok2481618)
