import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2455115 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 62126769446957) (lf 119311441764553) (lf 10470088732)) (node (lf 1140957193) (lf 1414164371881812010) (lf 15504007331) (lf 100066832859176)) (node (lf 88520954929301) (lf 869299194305118384) (lf 111225898279995991999184976) (lf 12482895930)) (node (lf 29139809902627) (lf 15906611405) (lf 3457321) (lf 15034138710))) (node (node (lf 78582687194285503361908741) (lf 103916265447573) (lf 136904298930329) (lf 1835143)) (node (lf 1220629) (lf 35738221977629) (lf 131407143526599) (lf 100067101294636)) (node (lf 837756402579759250) (lf 117111747322053) (lf 2040024) (lf 15033958464)) (node (lf 100617059377319) (lf 1008921229322190992) (lf 3391803) (lf 136354877866086))) (node (node (lf 22541666230281) (lf 104465954168982) (lf 14832853149) (lf 13087473688)) (node (lf 117108525703317) (lf 1564735) (lf 66527500738633) (lf 102266661453876)) (node (lf 12819095707) (lf 40136939708425) (lf 211114890559600) (lf 15436636262)) (node (lf 101166882300040) (lf 121510599237781) (lf 3342673) (lf 101166882300040))) (node (node (lf 42334217805837) (lf 136902151184565) (lf 8265145767599913156766) (lf 105563585773596)) (node (lf 47832446984211) (lf 140200551866527) (lf 59930162339885) (lf 12214362166)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 3326223) (lf 14362001487)) (node (lf 1062946280693907596) (lf 999917878962176198) (lf 3539313) (lf 1062946280693907596)))) (node (node (node (lf 1597573) (lf 97318524526761) (lf 136904298930391) (lf 12214255623)) (node (lf 10805715081) (lf 104466222637226) (lf 13134568226422339960868) (lf 109962437656616)) (node (lf 88520954912905) (lf 869298094524989600) (lf 111225898279995991730552880) (lf 15033909306)) (node (lf 29139809902597) (lf 909391) (lf 3457325) (lf 136353804124246))) (node (node (lf 73735) (lf 12349513876) (lf 1794139) (lf 1106032)) (node (lf 29139004497941) (lf 103916399665325) (lf 127008761233574) (lf 109962706092076)) (node (lf 85837127663781805736230924) (lf 125907571875973) (lf 15906611389) (lf 136352327729216)) (node (lf 127005875364007) (lf 14698602707) (lf 3440961) (lf 17047683192))) (node (node (lf 79791760533807327459983364) (lf 106115288719541) (lf 15101305037) (lf 117657945423896)) (node (lf 117108525670533) (lf 35738356211759) (lf 66528037642281) (lf 12080242740)) (node (lf 14966841503) (lf 99135754527527676485877768) (lf 3252619) (lf 2080963)) (node (lf 32438747488291) (lf 990910679573217428) (lf 3539287) (lf 32438747488291))) (node (node (lf 647185) (lf 106115288604825) (lf 123710025212065) (lf 10469629980)) (node (lf 118209782161559) (lf 9371810785588751483038) (lf 15906676941) (lf 13893025846)) (node (lf 123708011454617) (lf 1794243) (lf 3375385) (lf 1695856)) (node (lf 16040468655) (lf 999917328870719638) (lf 3449251) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 123709622493385) (lf 1597575)) (node (lf 7674638256168252833928) (lf 1548349) (lf 15369781444) (lf 117659019165736)) (node (lf 7969822190145161576596) (lf 1630403) (lf 991333) (lf 136351925076026)) (node (lf 56628003282983) (lf 1958095) (lf 3424565) (lf 1835120))) (node (node (lf 1122439) (lf 170428463505430) (lf 14967070931) (lf 85772107743256)) (node (lf 46732801187861) (lf 106115557138605) (lf 66528037642343) (lf 117659287601196)) (node (lf 103914654638229) (lf 8412634141899923931268) (lf 15839494332) (lf 14227767363)) (node (lf 57727112224777) (lf 1744981) (lf 3547567) (lf 57727112224777))) (node (node (lf 92919001391241) (lf 106115288719529) (lf 14832738461) (lf 10201464856)) (node (lf 7822122132367603810436) (lf 140200686117051) (lf 16040960235) (lf 15033860148)) (node (lf 35736342732825) (lf 110514274869385) (lf 3482023) (lf 15034024008)) (node (lf 1053937981860438178) (lf 1761367) (lf 3359079) (lf 1053937981860438178))) (node (node (lf 1187975) (lf 7084382990303170461848) (lf 1013431976714764448) (lf 15033663516)) (node (lf 7896026205551489900678) (lf 11806492703664705601568) (lf 1067481769849749676) (lf 125356540198966)) (node (lf 8265006124671624773776) (lf 5436448837) (lf 3490073) (lf 2080975)) (node (lf 16040452263) (lf 48934106603545) (lf 3187075) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 864788446912544912) (lf 119311307448473) (lf 14228185172)) (node (lf 10403094675) (lf 33539064504365) (lf 1612349146718330950) (lf 11275206696)) (node (lf 1269787) (lf 46734143692805) (lf 827445) (lf 12885549120)) (node (lf 56628540203047) (lf 123709085556937) (lf 3473719) (lf 15301738596))) (node (node (lf 1122313) (lf 105015777091735) (lf 1810525) (lf 100065759117336)) (node (lf 117108525670547) (lf 12685058221) (lf 66527500754985) (lf 11543642156)) (node (lf 10805829783) (lf 7896134315035445444742) (lf 17114710206) (lf 1835075)) (node (lf 828759099802173576) (lf 121510330785989) (lf 3375433) (lf 828759099802173576))) (node (node (lf 1155085) (lf 136901614297257) (lf 140202833862875) (lf 94568469331996)) (node (lf 47830433718291) (lf 140200686117039) (lf 16040943787) (lf 136351522422836)) (node (lf 123705863954589) (lf 972891882211803272) (lf 3178765) (lf 136352864600136)) (node (lf 90673421238059478307651620) (lf 12617996333166656798742) (lf 3375473) (lf 90673421238059478307651620))) (node (node (lf 1433735) (lf 9150449853405433495704) (lf 15504023779) (lf 136349911810076)) (node (lf 10330573015638421454868) (lf 106115691421873) (lf 140203773485231) (lf 17047142454)) (node (lf 15235080355) (lf 14832771277) (lf 3227943) (lf 126458065109076)) (node (lf 62126769446959) (lf 48933972287513) (lf 3342721) (lf 62126769446959))))) (node (node (node (node (lf 1106053) (lf 62126769446953) (lf 136903762043093) (lf 11275395112)) (node (lf 5435957257) (lf 1414164371881811994) (lf 15772442787) (lf 102265856147496)) (node (lf 84122774184073) (lf 869299194305118368) (lf 111225898279995991999184944) (lf 13893058618)) (node (lf 29140078370853) (lf 663631) (lf 3506473) (lf 125358687682646))) (node (node (lf 10000343173) (lf 103366442524820) (lf 136903761928345) (lf 15301640199)) (node (lf 15944596496403) (lf 35738221912093) (lf 131407143526567) (lf 102266124582956)) (node (lf 981871590655615122) (lf 125907840344261) (lf 2039992) (lf 125357211287616)) (node (lf 127005338443943) (lf 14430150867) (lf 3350935) (lf 17047535718))) (node (node (lf 40133852274697) (lf 101167352037526) (lf 123709890928845) (lf 109961363914776)) (node (lf 99516071190661) (lf 35738356244535) (lf 66527500738601) (lf 105565196386356)) (node (lf 14966579355) (lf 44535120453641) (lf 3162371) (lf 1597552)) (node (lf 32438747504683) (lf 119311307415701) (lf 3391829) (lf 32438747504683))) (node (node (lf 9887797112474236461060) (lf 101716973658265) (lf 9371950412022486253726) (lf 10469531676)) (node (lf 47832447049751) (lf 140200551833775) (lf 15906726117) (lf 13087719478)) (node (lf 123705863938193) (lf 1679555) (lf 3490065) (lf 1835087)) (node (lf 91277957943850287122169894) (lf 999917878962176150) (lf 3252619) (lf 91277957943850287122169894)))) (node (node (node (lf 1204359) (lf 106114751783085) (lf 123709622509721) (lf 12214919222)) (node (lf 11879456905) (lf 104466222637210) (lf 130307497681093) (lf 11274936360)) (node (lf 101715631349909) (lf 565315) (lf 111225898279994892218925104) (lf 125356808634426)) (node (lf 1368103) (lf 1712335) (lf 3457327) (lf 17047404630))) (node (node (lf 188423) (lf 12617949332) (lf 14967087323) (lf 16643981319)) (node (lf 46731190542357) (lf 12685107381) (lf 1071983720075411622) (lf 11543371820)) (node (lf 103914654638235) (lf 125908377247941) (lf 1933532) (lf 17047224384)) (node (lf 6715398561535624495238) (lf 14430134419) (lf 3473729) (lf 6715398561535624495238))) (node (node (lf 79791760605864921497911300) (lf 101717107974313) (lf 15101304989) (lf 15033630744)) (node (lf 117110136348821) (lf 35738356211743) (lf 62129453998121) (lf 13893009460)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 3350935) (lf 13422420040)) (node (lf 102815948431523) (lf 972894631594852500) (lf 3514795) (lf 102815948431523))) (node (node (lf 647199) (lf 136902151184553) (lf 123710025113761) (lf 13892812828)) (node (lf 118209782145171) (lf 1581121) (lf 15906676909) (lf 116560447045686)) (node (lf 123708011454609) (lf 1925315) (lf 3408153) (lf 16643981391)) (node (lf 12819226795) (lf 1777753) (lf 3473785) (lf 12819226795)))) (node (node (node (lf 1597603) (lf 106114751733905) (lf 136904298930389) (lf 13422878792)) (node (lf 1204243) (lf 35738222026805) (lf 129757741859012) (lf 15033761832)) (node (lf 7969822186296669536392) (lf 1728707) (lf 991317) (lf 17047175226)) (node (lf 56628540153895) (lf 1712209) (lf 3473717) (lf 16644833400))) (node (node (lf 1237127) (lf 170427993604118) (lf 14967070875) (lf 92369177608216)) (node (lf 86321931657363) (lf 12953559221) (lf 62129454243913) (lf 15033794604)) (node (lf 1302559) (lf 56630687899719) (lf 15839494332) (lf 14228676692)) (node (lf 10920940892388331929636) (lf 12544200349672429617172) (lf 3178821) (lf 10920940892388331929636))) (node (node (lf 110511187435657) (lf 106115288719513) (lf 8265136760400524181660) (lf 136349643374616)) (node (lf 7822230218758660702340) (lf 106115691372719) (lf 15906726115) (lf 125356405981236)) (node (lf 35736342732817) (lf 7969930299079227113608) (lf 3547567) (lf 125357748158536)) (node (lf 1053944579064430763) (lf 1540282755513507910) (lf 3457383) (lf 1053944579064430763))) (node (node (lf 1302673) (lf 9150449853405433594024) (lf 1013431976714698912) (lf 125354795368476)) (node (lf 7896026205551422750854) (lf 11806492703664705503264) (lf 1957999) (lf 126456051843126)) (node (lf 8265006124671490523280) (lf 7315529805) (lf 3522841) (lf 117661971955796)) (node (lf 16040583343) (lf 66526426882121) (lf 3219847) (lf 16040583343)))) (node (node (node (lf 4630618117) (lf 864788446778294416) (lf 136903762026649) (lf 14362001415)) (node (lf 10403111059) (lf 33539064504349) (lf 1612349146718330918) (lf 136350717116456)) (node (lf 32437673631771) (lf 55530236715013) (lf 696373) (lf 13893107776)) (node (lf 88859811120685952352403462) (lf 123709085524113) (lf 3506487) (lf 136354743648356))) (node (node (lf 22541666164741) (lf 105015642742935) (lf 123709890978005) (lf 102264782405656)) (node (lf 117110136283283) (lf 12685058205) (lf 57731273269289) (lf 136350985551916)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 17114579134) (lf 1835203)) (node (lf 101166882300070) (lf 121510330785941) (lf 3490121) (lf 101166882300070))) (node (node (lf 24740957921293) (lf 136901614297241) (lf 140202833862871) (lf 98966515908636)) (node (lf 30238650343447) (lf 140200686117023) (lf 1071986469458690218) (lf 17047126068)) (node (lf 106113677910169) (lf 647245) (lf 3162383) (lf 17047289928)) (node (lf 90673421238059478307602444) (lf 1540282755446259734) (lf 3441009) (lf 90673421238059478307602444))) (node (node (lf 1433759) (lf 9150449853405299277976) (lf 15772459235) (lf 17046929436)) (node (lf 10330573011789929414664) (lf 106115691421857) (lf 140203773452463) (lf 105565599039546)) (node (lf 15235113123) (lf 15906513101) (lf 3375401) (lf 14227996756)) (node (lf 35737416605737) (lf 66526426865689) (lf 10200743943) (lf 35737416605737))))) (node (node (node (node (lf 1204357) (lf 62125695639569) (lf 119311441764505) (lf 11543830572)) (node (lf 82209907429036952849055752) (lf 105016045559979) (lf 8634112179769926238370) (lf 105564391079976)) (node (lf 119307280507029) (lf 869299194305052832) (lf 111225344864161882050265136) (lf 116560715481146)) (node (lf 24741763391493) (lf 647239) (lf 3522857) (lf 126458199326806))) (node (node (lf 13221666949) (lf 12617973941) (lf 8265118743802991411352) (lf 15301927012)) (node (lf 29138736029715) (lf 33538661785629) (lf 130857387704518) (lf 105564659515436)) (node (lf 1286173) (lf 125908377215173) (lf 16711876792) (lf 126456722931776)) (node (lf 127005875314855) (lf 14698586323) (lf 3375425) (lf 16643981424))) (node (node (lf 40134926016521) (lf 855785096552431766) (lf 15101305045) (lf 10201194520)) (node (lf 117108257235077) (lf 35738356244527) (lf 57731139051561) (lf 13087703092)) (node (lf 12819095703) (lf 48933703852041) (lf 3195139) (lf 16643981379)) (node (lf 32438613270563) (lf 121510330671253) (lf 3359063) (lf 32438613270563))) (node (node (lf 918828892453732493) (lf 136901614280873) (lf 123710025212121) (lf 13087506460)) (node (lf 100615582834835) (lf 140200551833759) (lf 130307900350637) (lf 109963377180726)) (node (lf 106113677861009) (lf 1794253) (lf 3358995) (lf 15301640271)) (node (lf 11879702699) (lf 972895731106496662) (lf 3375481) (lf 11879702699)))) (node (node (node (lf 1335431) (lf 106114751783081) (lf 136903762043081) (lf 12483354682)) (node (lf 11879587985) (lf 103366643761306) (lf 129757741859012) (lf 13892911144)) (node (lf 6789122479188201341064) (lf 581699) (lf 1859795) (lf 126456320278586)) (node (lf 30239321546787) (lf 1695943) (lf 3375413) (lf 15302656100))) (node (node (lf 319495) (lf 1499191) (lf 14832853203) (lf 16644104312)) (node (lf 29138736029701) (lf 12685107373) (lf 66527500755045) (lf 13892943916)) (node (lf 103914386186389) (lf 125908377182341) (lf 1933500) (lf 13422362691)) (node (lf 8486285992611741450374) (lf 14698569875) (lf 3506497) (lf 8486285992611741450374))) (node (node (lf 92918464454789) (lf 101717107974297) (lf 14832804045) (lf 125354526933016)) (node (lf 117110136283269) (lf 34638576148527) (lf 66527500509225) (lf 116560312827956)) (node (lf 18144022470681) (lf 114912455614661) (lf 3391749) (lf 116561655005256)) (node (lf 129205167022243) (lf 990909030104334484) (lf 3391845) (lf 129205167022243))) (node (node (lf 647215) (lf 136902151184537) (lf 1013431976714764496) (lf 116558702215196)) (node (lf 6715326495144419672198) (lf 11806208975238779502624) (lf 130307497500845) (lf 117659958689846)) (node (lf 7084274890716363292816) (lf 1925339) (lf 3424537) (lf 16644694136)) (node (lf 16040452267) (lf 48934106603593) (lf 3506553) (lf 16040452267)))) (node (node (node (lf 873787397950718084) (lf 864788446912544936) (lf 123709622493337) (lf 1695879)) (node (lf 1234000593027235859) (lf 35738222026797) (lf 15839568068) (lf 125355600674856)) (node (lf 7969822190145161576584) (lf 1859779) (lf 991285) (lf 13087801408)) (node (lf 56628003266595) (lf 62127843385361) (lf 3359031) (lf 2080992))) (node (node (lf 1368199) (lf 1396149973036613654) (lf 14698569883) (lf 94568200896536)) (node (lf 99516071190675) (lf 12953559213) (lf 62129454243881) (lf 125355869110316)) (node (lf 2214846487) (lf 98531217785703672605851654) (lf 140203773386943) (lf 14362001475)) (node (lf 10920940892388331929608) (lf 119311307530437) (lf 3227973) (lf 10920940892388331929608))) (node (node (lf 110512261243017) (lf 136902151184567) (lf 1826911) (lf 17046896664)) (node (lf 1237015) (lf 106115691372703) (lf 15906726059) (lf 126455917625396)) (node (lf 35736342700049) (lf 936859236700815496) (lf 3178761) (lf 126457259802696)) (node (lf 1053944578930204834) (lf 1540282755513507862) (lf 3506535) (lf 1053944578930204834))) (node (node (lf 1433745) (lf 9150449853405433594008) (lf 1013431976446263456) (lf 126454307012636)) (node (lf 1253401) (lf 11806492703664571285536) (lf 62129856897071) (lf 12214730806)) (node (lf 2617548835) (lf 5167947789) (lf 3391773) (lf 15034122324)) (node (lf 1450033) (lf 48934106505241) (lf 3416479) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 136904298930377) (lf 14362402902)) (node (lf 14161207443) (lf 33539064438813) (lf 1612345848116068390) (lf 17047027752)) (node (lf 32437539397651) (lf 97926090784102505085681668) (lf 2039929) (lf 116561118134336)) (node (lf 100616656707747) (lf 1008921229322191048) (lf 3522871) (lf 17047519332))) (node (node (lf 40133852209157) (lf 855785096552431766) (lf 15101305051) (lf 105563317338136)) (node (lf 86321931657349) (lf 12684992669) (lf 66528037642341) (lf 17047060524)) (node (lf 14966595743) (lf 8486466157489704943750) (lf 140203706269886) (lf 15301640259)) (node (lf 96768366002312) (lf 117112149942421) (lf 3195211) (lf 96768366002312))) (node (node (lf 42334217707533) (lf 106115288703145) (lf 140202833862815) (lf 100066027552796)) (node (lf 47830836387863) (lf 140200551866551) (lf 1941613) (lf 102266795671606)) (node (lf 123705863954585) (lf 745551) (lf 3211535) (lf 14227767375)) (node (lf 130304007577771) (lf 122610110881991) (lf 3457393) (lf 130304007577771))) (node (node (lf 927837191354318982) (lf 1531963) (lf 15369789603) (lf 94569274638376)) (node (lf 10330573015638421454856) (lf 106115557171361) (lf 1076488969238724782) (lf 13087752250)) (node (lf 124256223805603) (lf 14832738501) (lf 3408169) (lf 136353669906516)) (node (lf 26941055115281) (lf 66526426767385) (lf 10201653272) (lf 26941055115281))))) (node (node (node (node (lf 1335429) (lf 62126769446929) (lf 123709622509769) (lf 12080701492)) (node (lf 10805715085) (lf 105016045559963) (lf 1876069) (lf 13087604776)) (node (lf 88520954929289) (lf 869299194036617376) (lf 111225898279995991998988336) (lf 117660227125306)) (node (lf 55528357437477) (lf 778319) (lf 3391789) (lf 14362214486))) (node (node (lf 882786900221427845) (lf 103366442524820) (lf 9150593986187843141784) (lf 15436144742)) (node (lf 15944596496389) (lf 12953559227) (lf 130857387704486) (lf 13087637548)) (node (lf 85837127663781805736280084) (lf 117111478853765) (lf 16711876792) (lf 12885819456)) (node (lf 127005875298467) (lf 14295916691) (lf 3408193) (lf 2080880))) (node (node (lf 40134926082057) (lf 104465886920854) (lf 123709890928797) (lf 116558433779736)) (node (lf 117110136316053) (lf 35738356244511) (lf 66528037642313) (lf 109963242962996)) (node (lf 14966579351) (lf 99135754527523827993837576) (lf 3227907) (lf 16644595832)) (node (lf 58827831877675) (lf 990910679573217476) (lf 3490135) (lf 58827831877675))) (node (node (lf 918828892453707908) (lf 136901614280857) (lf 123710025212113) (lf 109961632350236)) (node (lf 100615985504407) (lf 7084410014100092207262) (lf 15906726061) (lf 12214460470)) (node (lf 123705863905425) (lf 1925325) (lf 3391763) (lf 917583)) (node (lf 12819243183) (lf 999917878962077846) (lf 3424633) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 136903762043033) (lf 12886007872)) (node (lf 14027071633) (lf 104466155389082) (lf 15839568098) (lf 116559507521576)) (node (lf 7969714099905612644488) (lf 1614019) (lf 1851602) (lf 12483166266)) (node (lf 30239724216359) (lf 1827023) (lf 3391797) (lf 15436873830))) (node (node (lf 581639) (lf 170428463505446) (lf 14832853147) (lf 2080903)) (node (lf 46731190509573) (lf 12685107357) (lf 57731273498665) (lf 116559775957036)) (node (lf 121506572230805) (lf 7822338331541218279556) (lf 1802428) (lf 13423370312)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3522881) (lf 1384489))) (node (node (lf 92919001325701) (lf 136901614297269) (lf 14832803997) (lf 126454038577176)) (node (lf 6641530511650192507012) (lf 34638576148511) (lf 1925227) (lf 117659824472116)) (node (lf 35736342749209) (lf 119310502125765) (lf 3449251) (lf 117661166649416)) (node (lf 837765199746654370) (lf 990910679573102740) (lf 3539301) (lf 837765199746654370))) (node (node (lf 9961593105864873607174) (lf 136901614182553) (lf 8302034753247350751392) (lf 117658213859356)) (node (lf 7895918115861830975622) (lf 11806492703664705601584) (lf 15906480301) (lf 15033876534)) (node (lf 8265006124671624773784) (lf 1053962173398220994) (lf 3473689) (lf 2080847)) (node (lf 12819226791) (lf 66526426882133) (lf 3539321) (lf 12819226791)))) (node (node (node (lf 872488965) (lf 797232803100295312) (lf 136903762026697) (lf 14227767303)) (node (lf 10134659219) (lf 35738222026781) (lf 1892455) (lf 126455112319016)) (node (lf 7969822190145161560200) (lf 1613893) (lf 827477) (lf 109964048269376)) (node (lf 56628540137507) (lf 12396576851988690042896) (lf 3408183) (lf 126459138850916))) (node (node (lf 1630343) (lf 105015777091751) (lf 999920078253867162) (lf 98966247473176)) (node (lf 117108257235091) (lf 12953559197) (lf 66527500755017) (lf 126455380754476)) (node (lf 4228112407) (lf 127008023060679) (lf 17114710238) (lf 14362894422)) (node (lf 10920940892388331913224) (lf 119311307530389) (lf 3227975) (lf 10920940892388331913224))) (node (node (lf 7379454317793297612932) (lf 101717107875993) (lf 123710025195735) (lf 92369446043676)) (node (lf 30238247673875) (lf 140200686117047) (lf 16040943843) (lf 12080513076)) (node (lf 10625473221738958618640) (lf 972888033719779464) (lf 3326217) (lf 13422690376)) (node (lf 1417261) (lf 1540279456911376406) (lf 3539303) (lf 1417261))) (node (node (lf 1302663) (lf 9150418326558640242840) (lf 1013430876934635680) (lf 10469900316)) (node (lf 18143619768341) (lf 106115691421881) (lf 140203773485287) (lf 136351656640566)) (node (lf 11476983971) (lf 14027432133) (lf 3178785) (lf 125358553464916)) (node (lf 35737416622121) (lf 66526426882073) (lf 3383707) (lf 35737416622121)))) (node (node (node (lf 4630814725) (lf 1387141674136010772) (lf 123709622395033) (lf 1835015)) (node (lf 14161240211) (lf 35738221977645) (lf 13208364209916567142438) (lf 98967589650476)) (node (lf 50031738724379) (lf 97926681115943859833552900) (lf 1693423836756508760) (lf 117660629778496)) (node (lf 127004935774371) (lf 941365585509941392) (lf 3359035) (lf 15435956326))) (node (node (lf 40134925950981) (lf 104465954168998) (lf 14832853205) (lf 10201096216)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 62129454227497) (lf 100067638165556)) (node (lf 10671579287) (lf 1646665) (lf 70926621089857) (lf 15302418532)) (node (lf 101166412513416) (lf 121510599237829) (lf 3244363) (lf 101166412513416))) (node (node (lf 24740957888517) (lf 106115288703129) (lf 140202699612375) (lf 102265050841116)) (node (lf 47832447000599) (lf 140200551866543) (lf 62129722662957) (lf 105565330604086)) (node (lf 123708011454623) (lf 876623) (lf 3244303) (lf 14228774996)) (node (lf 130303739125901) (lf 122610110881943) (lf 3482023) (lf 130303739125901))) (node (node (lf 1187857) (lf 34638576050203) (lf 15772475619) (lf 98967321215016)) (node (lf 10330573015638421438472) (lf 106115557105825) (lf 1144045712696787118) (lf 109963645616186)) (node (lf 24741763391523) (lf 15906480325) (lf 3424553) (lf 17047388244)) (node (lf 62125695672361) (lf 123709622509781) (lf 10469212167) (lf 62125695672361))))))
set_option maxRecDepth 65536 in
private def p2455115 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12b625e84ad0f3d 0x12b43cb84b10f31 0x1eae19283c6895b 0x1eb63c083f30ea1) (w 0x1ebe0cc84f50935 0x1f23d8c2630449 0x163a3d9c16302b2 0x153c2c8458f8bea)) (q (w 0x1646159852c8a9f 0x16fa3dac4450a55 0x41b085470bc6 0x1cc03a82e68b7f) (w 0x10f4224836e8f6f 0x170e2fa85c28f73 0x1eee16b82dd057d 0x1ef621f844d06dd))) (q (q (w 0xfa22d7c5530b5d 0x15242a347bf8752 0x17cc2ae45478002 0x1516000806f0a8a) (w 0x179c2a4c5e90b51 0x16523e1c2f10f83 0x1f1e2d287c58bee 0x7ec0c982ed045e)) (q (w 0x1f2e2fb85d08f93 0x143a3e6c2650a45 0x93c29147cf875a 0x1f4e20d85248fa3) (w 0x152c2b047d584b6 0x32c115454b80de 0x156c2f885548ac3 0xf22025c06f0096)))) (q (q (q (w 0xf822aac0b7074e 0xfdc3a747d78746 0x1f6e0c9849a8fb3 0x523eec3a307c5) (w 0xbd23efc0bb019a 0x26c07647e182a2 0x11e425347e3827e 0x124c1dc850e8fcb)) (q (w 0x179a3f3c7bd08f6 0x154c2ce47e98bd2 0x1fae1d183e48b3b 0xf223f6c2670fa5) (w 0x113c29747ef888a 0x1fce20987ee8fe3 0x14b429784e70f79 0x1fde22383c88feb))) (q (q (w 0x8fc121814501dd 0x15742f985bc8ff3 0x15a21b0c06f06c2 0x3e42aec5950bee) (w 0x16f62fb85d88b2b 0x48a2f9c4030a49 0x120c28741438286 0x1ff623e84908ff7)) (q (w 0x1f223ffc7c50af5 0x93c29247c98586 0x200e13181be9003 0x201620f81690229) (w 0x1bf637e860d0029 0x1f2403c0b70029 0x52404c6190ebe 0xc8c24947338e66))))) (q (q (q (q (w 0x87c2c785a68647 0x2036275852c9017 0xf2a2c3c5f50b0d 0x201e286847d100e) (w 0x1732407c3a50791 0x83403e45cd8bea 0xc944038490841b 0x16262ef8588900f)) (q (w 0x164a408c4230a4d 0xb4c11e48138aa2 0x205e09d807c902b 0x68440a41e783ce) (w 0x20661928490902b 0xbb240dc7c105e9 0x146c3bb481d8586 0x14aa410c519103f))) (q (q (w 0x1084293482389d6 0x209e15c8224904b 0xdf61bf837d0a55 0x5b2414c2e50481) (w 0x20ae2368477027a 0x123a2bac5f50ae9 0xae4115482d89d6 0x20c628b86d2905f)) (q (w 0x1df2419c8210d9a 0x1f241ac6d90a36 0x16f42e848378342 0xb6416d807c8b7b) (w 0x20e629f87908ba3 0x14ba3fac7f50cb1 0x20f6227883b856e 0xf2241fc39908ed)))) (q (q (q (w 0xb7412048418a1a 0x2116157852e9087 0x1f2423c45b0a75 0x2072424c2df05c2) (w 0x11f4247481d8526 0x5bc03981729097 0x5ce0a0812082df 0x213604681e900f9)) (q (w 0x14e2427c2d70a75 0x14fc33b485185b2 0x215606283ca90a7 0xf8242bc4791031) (w 0x123a42cc4570752 0x217623c885b89c6 0x19da42fc32d0921 0x143a430c667098e))) (q (q (w 0x219623c88638746 0xfcc31888070ccd 0xfac432866f07ee 0x144c33685110ce6) (w 0x2182403c6010cca 0x14443398491064a 0x19c2430c5130cda 0xacc2974865888a)) (q (w 0x21a629f866110cf 0x1242435c6770f7a 0x138c435486d88f2 0x2184403851f091e) (w 0x145432d866b0cca 0x19cc23c85130cda 0xe941e648078a22 0x13a41b787bd10c3)))))) (q (q (q (q (q (w 0xcb4066849309c6 0x19ac3328479100e 0x144433985150cb6 0x147a403c5130cda) (w 0xf1c1f5886990d2 0xdbc3de84b1074a 0x199427184e90cee 0x19cc28a865b0cd6)) (q (w 0x19d4289866d0a22 0x1f7c1e647bd900e 0x124c286847d0fce 0x19ac33286010f7a) (w 0x144433985150cb6 0x18c23dec5130cda 0xfac1fe83c9018e 0x144c33685150cb6))) (q (q (w 0x144c432866c8fbf 0xe943ef88688fcf 0x14ac271867706de 0xcac33384b70fce) (w 0x19ac33287bd064a 0x144433985150cb6 0x201c33a85130cda 0x84c13483068f7b)) (q (w 0x17dc2e247df82ca 0x111420983ce8b8b 0x201e21f88608fcf 0x12be25781930365) (w 0x2186015802d0465 0x147a432c193045d 0x3a4121486987fa 0x21be23c848e90d7)))) (q (q (q (w 0x1242438c5490ad9 0x1ee429548738652 0x172c2b847b988f6 0x147c07c85ed0ae3) (w 0x63c166822e8bdb 0x21de14a82ee90eb 0x8fa43cc185036d 0x13bc299487b833a)) (q (w 0x41e08381b890fb 0x1caa43fc53f0f4d 0x96c41248818586 0xfe402380fe9107) (w 0x221e20e8520910b 0x1492444c3170765 0x3a4120488b881e 0x223e2108794911b))) (q (q (w 0x15ba448c4230a41 0x3fc2b7c5810bbe 0x224e1018047036e 0x89244ac15105e1) (w 0xa5c44a48978566 0x15262a4857e912b 0x89244cc3eb0a41 0x17a42bf489b84ba)) (q (w 0x227613085228aff 0x74a44fc81b0a3d 0x1f343d441e583ca 0x228e29f889e9143) (w 0x14822a8c5510b01 0x32c11348a5881a 0x106c29048a78576 0x22a611085248837))))) (q (q (q (q (w 0x15ca451c2011145 0x14843d445538aa6 0x15b62f4856c8ae7 0x1f2455c2b10449) (w 0x8c2105c2110416 0x6743fc48ad81be 0x16064098580915f 0x204e06d80d70a89)) (q (w 0xb0c17687c71159 0x22ce0fd889e9163 0x90c12081ef102d 0x22d621f8436902f) (w 0x22de1d184010791 0x902293c2610a4d 0xaa411548b9849e 0x22b43e382f08553))) (q (q (w 0x22f613282229177 0x16e240ac2511029 0x143a2dcc3d30b8a 0x17a42ed48bf8902) (w 0x178c2da45e78bce 0x17c42a180008b6b 0x150e0e5817c8003 0x1f22f4c4d903a1)) (q (w 0x13ec25348c18c1a 0xb9403e41a38346 0x84c10648c385c6 0xb54169807c841b) (w 0x10b421583e08427 0x12c42638754918b 0x8fc0738836918f 0x10bc14548378482)))) (q (q (q (w 0x232e1bc83a09193 0x201601980311009 0x23361c7838b08e9 0x15da467c4f70a71) (w 0x15de037855b0be2 0x2302468c4d10a71 0xd411e48c18e06 0xd412348d38066)) (q (w 0x10ac29d48d58066 0x236623e817c91af 0x167a046c08d03cd 0x3541f241e78bee) (w 0x130c26487988b3f 0x236e06f83d48987 0x1f246ec45b08e1 0xcc3f148df8736))) (q (q (w 0x17a60f685e88fc7 0xcea02bc03100ad 0xc4419c433b8622 0xcf6188833c8673) (w 0x118a230c38f08c1 0xc542424463871e 0x13fe1c884fe890b 0xeba198c30f0661)) (q (w 0xd40d543af8626 0x13f61c884fc8357 0x3c20d6c0350359 0xcc07640f18066) (w 0x3ce01980f281db 0xe72077c03301dd 0xe2c1d0439d8716 0xe7e1c5839e8743))))))) (q (q (q (q (q (q (w 0x2132197c30f065d 0xe2c465484d8722 0xe5e1c183968717 0x12219ac02f0669) (w 0xc2c18e40498052 0xc7e185831e863b 0x200a016c02d0335 0xe9445a405580aa)) (q (w 0x1ee618a87b88337 0x12a401c3f111b5 0xa543e440298052 0x1f2633287f48097) (w 0x204a3fac4cb1125 0x95c41b48138056 0x862a68020906f 0x1ba2a6c55f00dd))) (q (q (w 0x158c042406f8ab6 0x156e2b38094810b 0x78a04ac5650129 0x17dc04a41e38b16) (w 0x157e2ef85d2812b 0x78a2b1c5df0bb9 0x172c2dd41e38bbe 0x159e2e585c68acb)) (q (w 0x1682042c5cb0109 0x17d4010458b8bea 0x156e2fa855a8043 0x1ba2c2c5b10b09) (w 0x178c2db406f8be2 0x15e62f185788b43 0x522abc5a30aad 0xc3c00a4315862a)))) (q (q (q (w 0xd8e1b18014861f 0x52189c3130029 0xc4400a436b86d6 0xda61b480148623) (w 0x522d1c72f0029 0x1a1c00a45b18d4e 0x16ee3a480148b6f 0x522e3c73f0029)) (q (w 0x1d0400a45cb8cca 0x177639b80148ba7 0x522efc6c50029 0x1b8c00a45e38e2a) (w 0x17d63a380148be3 0x522fbc6410029 0x1d0c00a46418e76 0x46008836e802b))) (q (q (w 0xdba004c00906dd 0x18441b740138026 0xe14186833486df 0xcd61c6833a861b) (w 0xcf219cc38d0671 0xdc188433b871a 0xcf630a836e8623 0x16c21b7c6130b45)) (q (w 0x180c2db438d8c0a 0x16c631785ba8b47 0x172a2dbc6250b8d 0x189c2e945bb8c02) (w 0x172e30e85dc8b8f 0x177a2e9c6190e65 0x183c2f145dd8c0e 0x178e30585f08bbf))))) (q (q (q (q (w 0x17da2f8c62d0be9 0x188432045f58bfa 0x5631480148bef 0xf322fec66b0f91) (w 0x442e94601861e 0xe041bf83cc8c23 0xa3e16e828e8c2b 0x1d4230cc47b0a1d)) (q (w 0x1922320c64b07fa 0x190a332c3f307fa 0x1d6a332c6650fb2 0x192a343c65507fa) (w 0x172a353c78107ee 0x6e2362c5f507ee 0x116421b46e3841e 0x11fc26d4715874a))) (q (q (w 0x187c2a244db89ee 0x1292397c7390ec6 0x63c117473389ee 0x1cee0c381b68e6f) (w 0x22c43b984090ee9 0x1cfe14e815103f6 0x1c72039c073042d 0x6341174217913a)) (q (w 0x1cb43a587371026 0x3fc01d80470082 0x16a43e2856d01f2 0x3fa396c2f10b4a) (w 0x7ec02382f510e2 0x1cb416186a30dfe 0x1d0605581510e5b 0x1d0e14b82a30d45)))) (q (q (q (w 0x1244247837f065d 0x1aea3a4c4790e8f 0xa5432f47c98a42 0x1ea23a1c7430cb2) (w 0x1e4c23887d988b6 0x224e1f885210f12 0x22d638b82610d8d 0x232e36882610e41)) (q (w 0x1b6246dc2610e55 0x2386290872910ce 0x17c2471c18d1025 0x19c2472c0130022) (w 0x1f14456866f0812 0x197c16182ef0b4a 0x7ec3a183eb0e82 0x3e406f878091cf))) (q (q (w 0x54417a85a90ada 0x103433881fb0156 0x1d0c1f588e7083a 0x23a6203879291cf) (w 0x5443a088b10f12 0x7ec47387110cf2 0x1b3a475c3eb0e86 0x148a476c71f113a)) (q (w 0x22d429148cb9196 0x102446548b5808e 0x115429d48ed91da 0x22b440188ef8582) (w 0x1cac2b487c50b8a 0x37c38b804701f6 0x200c47786da91e3 0x1f142e282b3115a)))))) (q (q (q (q (q (w 0x37c07d85690a5e 0xfac47688f1116a 0x227436048b58156 0x227433048ed8df6) (w 0x107446548ef8cb6 0x238a45ac8ef116a 0xe54328418f831e 0x116022805b010a)) (q (w 0xc6401f81850041 0x112010c0af00be 0x842a3854d02a6 0x8bc07180e1031a) (w 0x192c20486490462 0x19142fd863f0c86 0x1f1439b85ad0b4e 0xa740fd82ef0b4a))) (q (q (w 0x107432540218586 0x107437740218042 0x15b407f80470dca 0x7ec0a882f50b52) (w 0xfe14e80ab07d6 0x1aca022c89d0dbd 0xfac3a18741083a 0x102434940858cb2)) (q (w 0x16943e288ad0d22 0x2be31982c3112a 0x14ba070c0130c21 0x54e36680e38572) (w 0x61600980110b75 0x1bf218cc0e30cb5 0x1b021cac0130022 0x38c31b45ad81c6)))) (q (q (q (w 0x17ee13c882681c7 0x184617585210db2 0xae4363840d0d9d 0x15b445688850a5e) (w 0x22542d285a90f8a 0xc6416180ab02a2 0x38e07181530b5a 0x22143c488e90eb1)) (q (w 0x16a43e2856d115a 0x2ac0a888950b4a 0x194c38886790586 0x38e30880e30efa) (w 0x14ba0a9c8eb0a41 0x7ec43b43198576 0x16b63e28864881b 0xe32308c2710a49))) (q (q (w 0x19b231fc0110026 0x1cfe29088e70e7e 0x1cfc35780850a41 0x18c40108520810b) (w 0x8604286350c8e 0x1a8c38281530c75 0x9c429140218042 0x8b429782bb010b)) (q (w 0x38a010c02105d6 0x14ba071c021045a 0x8601080e3057a 0x8b4175821d0109) (w 0xbac2fd40218042 0x38e01086d9045a 0x3543c987d907cd 0x224c39680f9066e))))) (q (q (q (q (w 0x23ac33c81510156 0x21943c487a10632 0x16a43e2856d115a 0x1aec14a840d0b4a) (w 0x194c3be86d901c6 0x146c01087110586 0x14ba010c0210efa 0x146c32340e3856a)) (q (w 0x18f444e863702a7 0x4400485de8bf7 0x22d4470472d8026 0x1c74361852f0576) (w 0x4400485dc8e7f 0x22d429047418026 0x2274366852f056e 0x8b4042473f8e7e))) (q (q (w 0x2431f47d9843a 0x20ec054866c8c7f 0x1abc14c858f043e 0x102446e483b81c6) (w 0x7f402d81da90ef 0x714409823083fb 0x76c0ec805b00be 0x2a410f85930b12)) (q (w 0x22d60ff877a9127 0x20ec2cb87371126 0x1d74357866d0306 0xadc26e851b0e62) (w 0x14bc2958291056a 0x204c04a47378fb2 0x17c13f81c50a8e 0xb342a681db03b2)))) (q (q (q (w 0x16240fe88b5059e 0x2a410f858d0b26 0x1abc15b81830cda 0x1cc43ae871d01c6) (w 0xa4426e851b0c2e 0x1cfc39b852f0a56 0x6da04ac0210bf6 0x2392071c0470996)) (q (w 0xacc41a427f8012 0x8404a87290a5e 0xb360048394812b 0x1c44382851b11d9) (w 0xc32010c021012a 0x11ca04ac54d0b42 0x1f4431b430d8726 0x13cc28143958c72))) (q (q (w 0x168612a85228b1b 0x13fa1cac51b0729 0x13fe25284a903e2 0x6b22fdc24f0449) (w 0x274287473783de 0x1f662e285688e7f 0x4c00480110bc5 0xfc29046e98dd2)) (q (w 0xae415d86a10cba 0x19c201fc6bf0a5e 0x1024290483b82a2 0x22d604b80ee9127) (w 0x232e11f8243028a 0x1d02470c4d109f9 0x13a441846cb8d96 0x14ec26884590d96)))))))) (q (q (q (q (q (q (q (w 0x1b6c36885390a56 0xa4410182ef0582 0x13a427186ca8e83 0x14dc22c883311c7) (w 0x14ac26e850309e6 0x107436384cb0db6 0x16ac2b186d10a42 0xfc29787d10e82)) (q (w 0x1b0201fc3950406 0xfe01f86dd0fa2 0x1f44022c0450d7d 0x16843614395807e) (w 0x8401f8045072a 0x1b5c3e886f4807f 0x61201fc021007e 0x1c6c39640458012))) (q (q (w 0x1a942d086a0830b 0xfe28d803e872b 0xf5238dc8231041 0x102429d877308aa) (w 0x3dc16087750efe 0x16ac10f82f505de 0x15f42a885c50b1e 0xfac0c182930af6)) (q (w 0x1d3420e87748e5b 0x1abc0c1872d01c6 0x14e238dc2030e36 0x1c6c290472d89e6) (w 0x24070471b8d9a 0x191c38d877a81c3 0x168438e471b8e0a 0xfc37587d10e36)))) (q (q (q (w 0x164048403f8042 0x141c0d8839303b6 0x230c27982150a06 0x1ea429d853705c6) (w 0x1e241f880ff0072 0x11e428783a90862 0x161c35d862d0eda 0x15b42d585630b4e)) (q (w 0x1ca410182f50b52 0x14dc22c879280b3 0x12d428187a909e6 0x138c13f80590f42) (w 0x14ac26e876d09d2 0xbd42d585630156 0x80c297829102a2 0x145c3cd40598e52))) (q (q (w 0xaec33c80590363 0x1bdc29782b30572 0x20d43d286530efa 0x22e2010c021007e) (w 0x168a01fc0d50582 0x16600480130022 0x19fa283c51b0d1d 0x19fa283c5070fa2)) (q (w 0x1a1444e85a38a36 0x1a3402c471b8d1e 0x216175808480b3 0x22b434888dd0d25) (w 0x2bc44a85a50f8a 0x14bc04282bb0cae 0x1a0438d82c30d3a 0x1a0c319869b0a0e))))) (q (q (q (q (w 0x13ac29840218042 0x7dc16282ee810b 0xc4c18a850e815f 0xae415d865883ef) (w 0xe0c1c485088a0f 0xacc15d86608d1b 0x6cc00c81b48e37 0x1d0612482248033)) (q (w 0x20860ff82030d49 0x1b5a411c2c10a71 0x101c46e48e58a36 0x23a628a86d691cf) (w 0x4c00480110029 0x23ae27487698ed2 0x82476c4ef0ed1 0x1d7c07048ef8a26))) (q (q (w 0x11c422d877281c3 0x1dd445183eb07ee 0x1c74357866d02a2 0xa4415982b90576) (w 0x23c628a86cc8ebf 0x14bc3bd877f0ebe 0x13243bd475f8c8e 0x1d7e01088ef0ebe)) (q (w 0x6d2477c2cf0461 0x5d40da402d805a 0x5542a64175836e 0x8bc0c7823091e7) (w 0x5fc0c681b2831f 0xee01d887882ff 0x228a0bfc17f0a8e 0x144c347418d82a2)))) (q (q (q (w 0x23d61d4850e90f3 0x863af88790041 0x1d9439e862306c1 0x1cf644484928c47) (w 0x1d323afc8610c11 0x198c1b0476587fa 0x36c47746638bfe 0xc2410885d081b7)) (q (w 0x53409348618606 0x80c3f0411b8236 0x1f861278228829b 0x218243cc5670b35) (w 0x54444248618562 0x7c40d548858156 0x21820d5c4a9094a 0x208c117486184c2))) (q (q (w 0x208e0c9849b09e6 0xf2a444c4f90a71 0x116c3eb48ef8a1a 0xc94477849091ef) (w 0x23e606382a891df 0x12742eb859d10c9 0x15ea24ec4bb0326 0x12be0c384af0b5a)) (q (w 0x151606e80d90a89 0x11c22d6c24d0485 0x237a47dc43b08b2 0x237e238847708ba) (w 0xf2447ec0250661 0x240609c80ec91ff 0x200a481c14501d9 0x14e243cc8ad10f2)))))) (q (q (q (q (q (w 0x1f5a482c1ef03e2 0x158c2d549078806 0x242e222852e9213 0x145436082b30e12) (w 0x243e20a8708921b 0xb34488c4e30a55 0x1c0c48783c9074a 0x243e38484450656)) (q (w 0x5441fe88a30e1d 0x133448789138c76 0x8a2487c3250dfe 0x131c387491584c6) (w 0x245448949178dfe 0x1bfc4878683122e 0x11ec166490f864a 0x1c0c294844d0926))) (q (q (w 0xf3428684909227 0x1a8c48788071226 0x1bec11582910572 0x1444385865f121a) (w 0x8aa486c5150d82 0x1454360890d0576 0x243e23c84a8921b 0xb322a4c5490369)) (q (w 0xb3638184e309d2 0x1c22381c7e70e11 0x1fce48687110fe6 0xbd2489c4790a1d) (w 0x80c07149099212 0x6dc2b780fc922b 0x14822b7c4c5008e 0x1c443f98703076a)))) (q (q (q (w 0x10f41664703921a 0xbb2166c52f0a5a 0x99c41247f38b52 0x115429d8712921b) (w 0x171445688030582 0x37c07c85690f8a 0x224c36e870707e2 0x1bec0a880ab0fa2)) (q (w 0xb3415d865f0566 0x145c38585130e22 0x1c14166c51b0d82 0x243431d48038e06) (w 0x1b0428987111006 0x1c0e38187050a36 0x12722eac5670ba9 0x1c0c384449d8666))) (q (q (w 0x200e3ec83d68e07 0x246629084130e11 0x994360851b0e0a 0x92c457491b8a46) (w 0x226e159889a923b 0x1bfc48b83fd113d 0x1a8c3a183250402 0x54429f882d0922)) (q (w 0x11f4387889b0df6 0x33432f863b0dfa 0x1b0406580c70176 0x144c28a870b0e0a) (w 0x1c0c48d87110a22 0x1c244498706922f 0x246e1fe83f50e22 0x1c2c382847d1031))))) (q (q (q (q (w 0x1c4248fc5110a26 0x246c37f891f1132 0x248620e87089237 0x1c3424084a90672) (w 0x1834119818b0326 0x1c1c06f89170d06 0x248437f460d8a42 0x166c2b880fb008e)) (q (w 0x28406f85210c1a 0x246c48b86830e06 0x11f4287460d8e0e 0x14641db870b1243) (w 0x14843e886c101a6 0x34e003800f0e06 0xede1ea87d901f1 0x3d430680d30db9))) (q (q (w 0x34c449870881a7 0x6363a1818c81a7 0x1c3c0c688670df5 0x1244351865f078a) (w 0x11f441680cb099a 0x1c2c38286c10dfe 0x14442898515123e 0x1c0c48d80d30e22)) (q (w 0x1b02069c9170d06 0x144c28a8705018e 0x2044197460d8e06 0x11f4248848f06fe) (w 0x145c360870b04ce 0x1c4400387050a36 0x1a0e069863b0c1a 0x1a0c306841b0e21)))) (q (q (q (w 0x208a069c0d30c76 0x1492306c7c50f96 0x33437e46838826 0x1c1436086dd8176) (w 0x34c38185130a2a 0x34c36e87028df7 0x30c05a86fc8dff 0x1bf2411c0d30e06)) (q (w 0x146c38280c5016e 0x34c38188230d82 0x1bec48c871081a7 0x1bee360851b0e0a) (w 0x34c31d82cd0e11 0x34e37d86ff0e0a 0x38a166c4130a41 0x7ec25745818b02))) (q (q (w 0x14dc0f984fc895f 0x13f237dc4590a76 0x16f424c46ff85b2 0x1c0e17184fc8b7b) (w 0x14ba388c4170a41 0x16f42844823887e 0x245e21f83c88b7b 0xf1a48cc47f0a1d)) (q (w 0x1564031491b8746 0x25c076406380de 0x1be1f283e1028e 0x1d1a1f2c5950461) (w 0x69c123455988fa 0x247e06382288e8f 0xd22408c2671021 0x1eaa491c4b30666))))))) (q (q (q (q (q (q (w 0x96429149258746 0x1fde06587f6924f 0x24a606f833307ad 0xeac07681450a75) (w 0x24ae22d83e107ce 0x24b62e4859d0465 0x37c1fa833307ae 0x24c61358522925f)) (q (w 0x24ce1d184030791 0x14da49ac0e71051 0x1bfe21588d70dfe 0x24de08b81390225) (w 0xc72428c4fb10a1 0x912000c0010b66 0xe3c29b424581ce 0xcf40fb431d8722))) (q (q (w 0x33a1c7c0110012 0x10da1c8c0110012 0xe3a2d9c3ad0132 0xcc3df49398026) (w 0xda61b485cb0622 0x1db427184e904fd 0x11633580448f7f 0x2c605880a90c8d)) (q (w 0x19ae0dd808b037d 0x1fba49dc4590a75 0xf407f47ef87fe 0x4fc077493d815a) (w 0x25061f88780927f 0x14ea4a1c64b0eea 0x1f42e88307027a 0x251e26a81d0928b)))) (q (q (q (w 0xf241e380bb061d 0x1c7410086ae9293 0x2536155828a9297 0x24fa1d0c37b0741) (w 0x694121409b8136 0xe9c04b83cc927f 0x83c02681c0929f 0x684171823e809b)) (q (w 0x6ec335821892a3 0xcc01a824292a7 0x14dc0a4846092ab 0x51c45a49578a72) (w 0x256e1d7850e92b3 0x14ac29682bb08a5 0x13f41b3836d09a2 0x257629d853703e6))) (q (q (w 0x8fa4afc2dd0a71 0xfa24b0c243028a 0x22ba075c3ab01d6 0xaac11248af801e) (w 0xce601b833892c7 0x129427f84d110dd 0x25543fc44a588f2 0x1fe6271852c89ff)) (q (w 0xf5a4b2c1a5121d 0x99411249678b8a 0x4c00885b092d3 0x64c497496b8ee2) (w 0x25b6273852c925f 0x8a249bc93701e5 0x80c0d9496f8186 0x244b54971896a))))) (q (q (q (q (w 0xdc19a496b8ee2 0xcee01b833a866b 0x18fa13fc76d04fd 0x11fc399463f8d5a) (w 0x1cce27188ea8d5b 0x1db635c84e711d9 0xc8a38ac43b0e29 0xfb4494432388f2)) (q (w 0x22be00688ae87db 0x198a40bc955102d 0x3c48e46638cd2 0x156600385588cd3) (w 0x237a000c30b0001 0xac2a2430b919a 0x1bfe1b686fe8a8b 0x25120c6c1250319))) (q (q (w 0x1d410d48cd863a 0xe8c3f74215842a 0x19a600686688437 0x14aa0c6c1d70319) (w 0x143424647ef887e 0x1316262873a891b 0x14ea2a1c4810a85 0x15fc3f9473b8582)) (q (w 0x15762ae82308fe7 0x151a0abc57702ad 0xba20c0c1890302 0x258411f817d03d6) (w 0x151e26a828885d3 0x14ba02bc02300ad 0xe0429745778896 0x108c19c43818a5a)))) (q (q (q (w 0x13b4009440f881e 0x13bc273801289db 0x13b627284ec91bf 0x23ae34982030f21) (w 0x23b636b82030cfd 0xd622a1c19f0a85 0x16140da491d883a 0x8d63e282349253)) (q (w 0x251634c84c30f49 0x76206bc0d70465 0x22c24b9c1fb0306 0x92c112497582a2) (w 0x25e6159874092ef 0x89a4bdc2ab044d 0x60c10f4227849a 0x25fe126822892fb))) (q (q (w 0x1dc2076c3ab01d9 0x2fc113431d863a 0xeae19983d2844f 0x14b2041c0830a11) (w 0xb0c17747718556 0x89e15d82269303 0x26024c1c2ab0a5d 0x261629f8201052a)) (q (w 0x113c21f844d0089 0x1df42278678930f 0x262e19283ce9313 0x112421e896d04fd) (w 0x145c3c1498d8a5e 0x264620087aa931f 0x264e0058003019d 0xf1c1e4837d11f9)))))) (q (q (q (q (q (w 0xf1c01283c891fb 0xabe15787f0804b 0x19624c6c98d0d75 0x15dc21e804509ce) (w 0x265629783810a5a 0xe3e18e88c9071d 0x23264b5843d0f29 0x265e21e84410ce1)) (q (w 0x14b422084e712d5 0x1af433d852f0702 0x1ece18e87b29333 0x1ee203ec31d00f9) (w 0xc7440b47b9863a 0x20de18e8836902f 0x21222e8c31d0ba1 0xc744614849863a))) (q (q (w 0x23618e808c9187 0x4a109c31d0425 0xc741054013863a 0x4618e80108417) (w 0x2182004c31d0011 0xc7449c4861863a 0xe4618e83909273 0x237a276c31d09d9)) (q (w 0xc7410648df863a 0xc761d18990841b 0xed42874991888e 0x266e245850e876b) (w 0x138c24a499d879a 0x14341dc8492892b 0x267e15e87f08773 0x14824d0c44511f9)))) (q (q (q (w 0x8e41f349a38806 0x269e15e880c934b 0x12a24d4c6af0cda 0x224c3ba49ab846e) (w 0x26be2738058935b 0x14bc273844101c1 0x1dd4225866c9363 0xe9421f87aa9367)) (q (w 0x80c264889e936b 0x112421e827e936f 0x101c22289249373 0x25c09880ce880f) (w 0xf8c012852f08e2 0xe8c1ff84450436 0x10fc13f421b88b6 0x14aa492c52f0702))) (q (q (w 0x26f622689bb89d2 0x4400980090b8d 0x44009830e937f 0xcac4e1c33d1383) (w 0x4c2fb49c5865a 0x172a4e3c0110012 0x272600480110026 0x20fa4ddc4491375)) (q (w 0x25aa4e5c4430822 0x1f24e6c44d087e 0x12f43a949cf8342 0xb7412349d1898e) (w 0x275622689c693a7 0xf2a4ebc251047d 0x114413f43cb80de 0x114437449d98882))))) (q (q (q (q (w 0x139c13f49db8882 0x13dc23f84aa93bb 0x3429f801488ff 0x9fa255c00b0006) (w 0xfec3b249df89ee 0x278626783608ecb 0x14ea4f1c53f0f3d 0x14c03e49e588be)) (q (w 0x6a4073807c93cf 0x2554461823f0482 0x27a630c89c48353 0x6fa4f5c25b0a49) (w 0x230c41b49ed833a 0x69c25449ef92aa 0x27ce221827e93e3 0x19ac4f7c25713dd))) (q (q (w 0x2cc2f8466b84ae 0x2ce0b0810d017a 0x2f635984e7138d 0x16da0b0c2ad0a59) (w 0x27d600480110026 0xbba4fbc26f0a45 0x17d24fcc2c903f2 0x9b429149fb8022)) (q (w 0xd2e1c9834a84db 0x56e0b2815b00f9 0x8fa4fec32d0925 0x21524ffc5f1034e) (w 0x13942494855865a 0x2400989fa9403 0x2ec06681f693f7 0x27c624089f09407)))) (q (q (q (w 0x147a502c0b50ba5 0xe1404a4a078f82 0x28260fd82f4812b 0x282e14f81fb05dd) (w 0x279a506c2a30cb5 0xa7c4b949e78062 0x1cde39b85ac92e7 0x234e46989cf0479)) (q (w 0x6e2300c3130c01 0x196a4e7c2090342 0x19b2507c2970526 0x22440b4a11930e) (w 0x3a607481130222 0x23c2088c29f12f9 0x202c50548178a26 0xeba405c29f0306))) (q (q (w 0xab434f4435886a 0x282e06285f091e3 0x44a509c0310225 0x5f250ac0b501ca) (w 0x21ec23e82e9050a 0x14443bb42e9833a 0x1df250bc51310f7 0x13ac0b04a198362)) (q (w 0x6ac00387489437 0x139c350474988f2 0x44004836e943b 0x10fc4ea4a1f89ce) (w 0x6600c804893ab 0x1a7a024c3390e91 0x1492510c2bb057a 0x5040914a2384ce))))))))) (q (q (q (q (q (q (q (q (w 0xbc2512c289051a 0x11ec42d42f18546 0x23fe47f891a90b7 0x1f0e33c87c30f79) (w 0x245a513c263123d 0x2d41144a29874a 0x20d640b88349457 0x123a228c45110f9)) (q (w 0x155c2e04a2d88f6 0x170627781848aaf 0x3ea517c24b104d 0xbc207dc3d70fb2) (w 0x6d2178c6711076 0x5d40164a31808e 0x23ce0a788f2805b 0x2112519c43d0d95))) (q (q (w 0x139c5194a358896 0x1a7c0b0852f0702 0x28de44980489467 0x10f402282a30c7d) (w 0x14b4297838109c6 0x139c21e80449473 0xa8414f89949477 0x283451949958522)) (q (w 0x2872506c291146a 0x197421e86e90546 0x28d4297852d0702 0x112443e4a1d8522) (w 0x14bc51d852c9467 0x237c50f4a3b9466 0x199c21e82a30d52 0x28d4297852d0702)))) (q (q (q (w 0x28d451c4a1f8522 0x13a431f4a398522 0x289404c822a947b 0x28fe27884d5051a) (w 0x134c2424a4183ae 0x290e15d8576890b 0x20b2522c8870d8d 0x3e2523c4eb0f72)) (q (w 0xe5a524c1510156 0x292e281850906e6 0x209a526c4c90369 0xaac4784a4f849a) (w 0x275622289d491e3 0x2852528c26312dd 0xbc04a4a15849a 0x25615e8450805f))) (q (q (w 0x26da228c29712e9 0x286c51c49758a7e 0x19e411386d8936f 0x27e04f84349473) (w 0x24fa21ac55d1491 0x694123455d8496 0x33405d85f4927f 0x237e46f853094a7)) (q (w 0x1f9c1be89af0f69 0x27c42f847e79452 0xcb406283ce935f 0x2de05b8a0a93e3) (w 0x1e024f9c43b13e5 0x2ec00a4a0b87ea 0x944a44a55819a 0x12cc25a86889293))))) (q (q (q (q (w 0x1a5c26587548967 0x282c3a844b38966 0xfa43f184368d13 0x7ec3f984c487d3) (w 0x19744978674898b 0x139c51f46978cde 0x131614a84c48fc7 0x25a23f9c4d50519)) (q (w 0x9943414a578576 0xf061e0852e94b3 0x13124bdc2ab12f6 0x80434c44c5808e) (w 0x7bc45a88b894b7 0x22d612788cb00f6 0x297628684811291 0x941e383211385))) (q (q (w 0x297e4ea852e9387 0x280a530c19d0be1 0xc9424888ef08fa 0x11ec4f987aa91df) (w 0x14c24f9c4110a1a 0x28bc35d4a638556 0x299610182010d36 0x299e08c84550335)) (q (w 0x1eac1d287bf0925 0xc94222841113e6 0x6640cb881293e7 0x17d2409c22f0462) (w 0x1b82534c00b0006 0xd82535c7451172 0x50a30dc7350c36 0xf7c40041438866)))) (q (q (q (w 0x24aa1efc8b90a76 0x1d8430d48b98812 0x29162658a448c37 0x27e147809f0a1d) (w 0xba536c4d909ae 0xf4c03e834100fe 0x2722017c45508ba 0x4c1c74341887a)) (q (w 0xe04297845f09b2 0xaac144853b0a72 0xa2426a8340871f 0xaac1c0852d0a5e) (w 0xe3a1a0c2c1108e 0xd061a087810582 0xd0438388470e11 0x211c36843418582))) (q (q (w 0xd0616083410d9e 0x1ba21c7c3df0f25 0x1bba1efc52d09a2 0x61c0d94707908e) (w 0xe3c3834a6f897e 0xb041618513108e 0xd0416088470da2 0x1f442898788871f)) (q (w 0xb0c1c786cf0dda 0x3c4ad43418682 0x143c21883ae871f 0x6b4383c00f02f2) (w 0x276a538c90512b7 0xaec18c852d09a2 0xf7e1c083de93b7 0x247434088850dc9)))))) (q (q (q (q (q (w 0x1124295837b0f9a 0x276c32e86e906fa 0x19c10a8090923b 0xebc292800504ca) (w 0x1f4232846908ce 0x135c27c852b0a1e 0xe448e836709a2 0xf441d882eb01fe)) (q (w 0x2ac0a8860b07e2 0xae422e89db0cba 0x145c378446787be 0x134437489bb123b) (w 0x47c4f04a738a56 0x49c374805b00c2 0x29cc21c84490252 0x197405586e70aea))) (q (q (w 0xf7c15c86a113b6 0x16c2b5846680b7 0xf7c15580d3058a 0x29ac09b802b1276) (w 0x19740a8853b01aa 0x1bdc160853913b6 0xae4406402b81be 0x37c01586ee826f)) (q (w 0xe0426c89388057 0x253415582890866 0x1bbc49d805a87bf 0x19740a88a490ad6) (w 0xb0c370860913b6 0xf7c06982c5058e 0xfc4160853b0a72 0x13444ec402b8056)))) (q (q (q (w 0x16e15d83190a5a 0xe0429684d104fd 0xec44dd8a18858f 0x135c1c781ac87bf) (w 0x24ec1ef827f119e 0x92c48285390762 0xe3e3e88241048e 0x1e4c1c780d5076d)) (q (w 0x16c33c81510156 0xfc429d853908aa 0xac16083d10fa2 0x13640f684fc8057) (w 0x1bbc161870880b7 0x14b4268893883db 0x14bc46b84338702 0x92c4ad44678a72))) (q (q (w 0xaa2b5c241048e 0x238c418402b8a26 0x24ec225852b0c13 0x14ec53882468dc3) (w 0x238c3dc848e8dd3 0xb0449d83b11066 0xac36883410056 0xa44233402b8682)) (q (w 0x2632015c02b0582 0xa4433c87930546 0x10741cd84768683 0x1e2442387928f73) (w 0x146c015480d87f6 0x22604483588057 0x13bc295495b82da 0x128c04f498d8892))))) (q (q (q (q (w 0x1c1c15686e90bd2 0x210c4e9846704b2 0x17a204fc53b0a72 0xab414780ef001e) (w 0x27c233809b028e 0x25aa04fc53b0a72 0xe04296843d0a8e 0x1ea212cc2ab0a5e)) (q (w 0x144c3d444a38a2a 0xa5414b89988a8f 0xac2a346e98522 0x54405581269333) (w 0x27662bb8794824f 0x146c36d49db8576 0x29ae15d897693c3 0x1c4c16185fb0df1))) (q (q (w 0xac160879504b2 0x1f4437c42599332 0x96415587130586 0x1a7212cc9990056) (w 0x9644f045fb924e 0x92c301402b8056 0x281c177425992aa 0x8fa4ccc2030992)) (q (w 0x28dc19a4a0785ba 0x22d40d64a71910e 0x15262a482ec835b 0xf6021803d1025) (w 0x1b62409c51b0da9 0xfb436748b58a36 0x171428d86c70daa 0x10cc29b43ed8b4a)))) (q (q (q (w 0x199c45c869694e7 0x3d44438a71146e 0x28ec32c4a718cae 0x145c3394a3b8a0e) (w 0xec43e68a7114eb 0x19e43e88a719486 0x24e253bca430a26 0xe042968a7989c6)) (q (w 0x1e3418c84410576 0x4ec1734a7b8a2e 0x29ee53b8a7a94fb 0x19c253fc7330f31) (w 0xe7a53bca7714f6 0x29ee23987b706f6 0x22c422a814b0a76 0x224c44386cf10f2))) (q (q (w 0x1b0435f802b05d6 0x2a0628986d88d83 0x288436b82010d82 0x28d4225852b0aee) (w 0x1412360ca770cb6 0xb8c27987b3061a 0x112c22c893b0a6e 0x249c33f8a450c12)) (q (w 0x137430385ab0ac6 0x1b5c100844b0a56 0x26aa186c5771442 0x14dc27e852308f2) (w 0x1b4c47184e308b2 0x230c3dc83390a2e 0x52c43b86e105c6 0x181c015830d05da))))))) (q (q (q (q (q (q (w 0x1b5c100844b0a56 0x1b0441a85771442 0xc3653b865b0762 0xfa61d4845f07d1) (w 0x1b4222fc45510f1 0x29ea186ca77061a 0x1416423845b11ce 0x14dc304c1f305cd)) (q (w 0x116c282813b0d83 0x146c1864505908e 0x1b864dd8a78861b 0xc00683690679) (w 0x23c23643698016 0xb7404f47b39186 0x1ee622080bc813f 0x21c617688711109))) (q (q (w 0xea421b82870a5d 0x14142954877887a 0x26ae28987a491cf 0x22d221ac0df0869) (w 0x21de43b82c70556 0x20400d803d0051 0x4a41d980ff0332 0x15d42e1856d045e)) (q (w 0x16942d385a90f8a 0x1aec025820105da 0xac28d86d90572 0x1d143b580ab02a2) (w 0x123450c40298f42 0x11d41f18759069a 0xa41f583f91256 0x1bdc22d83b101ea)))) (q (q (q (w 0x9fc16384d109ee 0x112421e8133028a 0x239c53e82e70872 0x7cc175887701a6) (w 0x26ac423845b0a6e 0x10d2014c513061a 0xac37b878907e2 0xa618680290a26)) (q (w 0x48407584a111e9 0x1eea01ec3a9086e 0x1cf2040c93f0aba 0xbb42d38a190b86) (w 0x10e428d86d914ca 0x13f426884d70a56 0x116c423853705c6 0x2ac0a8802b0762))) (q (q (w 0x3ae18680291356 0x26341c789d3057d 0xbac27e827f120a 0x4ce29c893b058e) (w 0x4cc27c856b1169 0x14ec22a83b701aa 0x54409283b10a72 0x1e2418680290156)) (q (w 0x1efc50c40eb81d6 0x14da099c3b108b2 0x14ac099819991c2 0xb1e01480eb05c6) (w 0x16fc14081c906c1 0x47408f801b06ea 0x46c09381290766 0x169c0f385750b86))))) (q (q (q (q (w 0x1b6453282ed0b4a 0x10f413f84cf0a36 0x1fc16384390892 0x3ac16e88c301a6) (w 0x26ac05581510056 0x18b4315830d0052 0xafa00dc7450ed6 0x3ae1758a6503c2)) (q (w 0x16fc0e1819503c5 0x1aec030805f06c2 0x47408f86d90572 0x46c09381290a36) (w 0xbb42d385ab0aea 0x10e4267852d01d6 0x134426c808d010e 0x11d423684f309fa))) (q (q (w 0x116c069807f0a6e 0xb8c16e88c30736 0xfc440687590f12 0x1e8400d83eb07f2) (w 0x2ac0a881250056 0x18ac18680291356 0x6e3a2876b0c5a 0xb941ef803d04fd)) (q (w 0x14dc27b884705ba 0x14dc27b89b908b6 0x4cc295403d88b6 0xec4532883480bf) (w 0xca41a789ae80c3 0xeb41cd849108da 0x11e4442850f0eb2 0xae404084f10d36)))) (q (q (q (w 0x146c52486d901aa 0x18417685a90ada 0x230c27b83df04fe 0x14ac02f853b0a6e) (w 0x26ac00d862d0a5e 0xc3409281510052 0x724017405f8056 0x5c14083750b7e)) (q (w 0x46c1d980ff023e 0x170c2b681270252 0x24c0f385c50aea 0xebc2d285a70b52) (w 0x1b64532891905da 0xb8c16e80d30a36 0x133c27b88cf0a6e 0x10e4224843d04fe))) (q (q (w 0xec401e878900be 0x2ac0a881250056 0x18ac18680291356 0x125c3a2876b0c5a) (w 0x11244ef40178036 0x116c42c846d0a6e 0x1e2446183370736 0xfe41f8880d0eb2)) (q (w 0x18b400d801707d6 0x144c3c985130052 0x28bc4a88952802f 0x10d200dc69b034a) (w 0x146c41840298056 0xf63e68016805f 0x64c10180470a91 0x1d3c3c286910966)))))) (q (q (q (q (q (w 0x21c202fc6ed0f0e 0x1a0437a80618406 0xf402f80290dca 0x224c18681510056) (w 0x17e00b8887002e 0x224c4c780291239 0x17c3e68887146e 0x17e00b830d0762)) (q (w 0x1a7a040c51b0d9d 0xbb436b8a470402 0xac1f6851b005e 0x146c35f408782a2) (w 0xcd445c8087011b 0x5c02f8887061a 0x62c11a408781ea 0xbc524890f0ad2))) (q (q (w 0x204046802b01be 0x221c04388930672 0xbe00b830d00be 0xae0a8802b00c1) (w 0x17e01787d1002d 0xbe0178927002d 0x1b1a030c02b11c9 0x221c2d180610a36)) (q (w 0xbc02f8017061a 0x1b42017c0171132 0xac3c8405f8a36 0xbc18687510d26) (w 0x229400b403d807a 0xbc02f403d807a 0xa43c0403d807a 0xf4030c9410dde)))) (q (q (q (w 0x5c3e8830d005e 0x151200bc02f00be 0xbe0ba81b50322 0x25aa01ec43108c5) (w 0x14bc51984e7087a 0x5c44987a880bf 0x21e00b88a08103 0x1d6c37c841d1001)) (q (w 0x290c33d802b0052 0x1e9c3d480870d3a 0x5c040878b07e2 0x5c3ca801713c2) (w 0x145436d40178a26 0xa442bb87928057 0x20600b8341002e 0x1b42043c0df07c9))) (q (q (w 0x2044b4808d8aee 0x1b42049c0170522 0x5c3e680ab941a 0x34c3e68a0e81d7) (w 0x20400b809301d6 0x14bc1c087b88127 0x265414f82910a5a 0xa844ca8671002e)) (q (w 0x8aa049c0170126 0xe0449c87f3025e 0xa4429784410a5a 0x5c148808d002e) (w 0x3ae2308a72811b 0x23406982950179 0x11042bb852d0702 0x23600b82910a5e))))) (q (q (q (q (w 0x1104046829f0179 0x14bc29683810aee 0x242046c0170522 0x7741ce82a900ae) (w 0x5ec42481d103be 0x10bc47a828d06d2 0x5bc229836d0856 0x14bc1c083d11126)) (q (w 0x263a02bc2df0a5a 0x29c450e83f90052 0x15c16e89b7143e 0x24c040808d08ce) (w 0xbac1d880170522 0x1094290402981ea 0xbac07a80570052 0x119c04680930762))) (q (q (w 0xa600b82910102 0x229444380610ce1 0x20423382dd0052 0x2ac04680170522) (w 0x28ec3384029802e 0x34c5078295052e 0x19c202bc08d002e 0x15c01482a1132a)) (q (w 0x124a014c017011a 0x144c014405789da 0x582030c9db0053 0xa8c35e829100be) (w 0xa400b80610cf6 0x1c4a02fc0290f2a 0xa400b805f0dd2 0x19ec14889d880bf)))) (q (q (q (w 0x5c02f86db0542 0xffc47b40178052 0x46438a87be8053 0x162c28c82830f36) (w 0x1e2416188ad0b2e 0x239c14880d30db2 0x1fc415787b50632 0x4944c486f705d6)) (q (w 0x17e3c980170efa 0xc642278a570d1d 0x11cc3db839e80c3 0x26ec37084591276) (w 0x22c40a585190eee 0x34c3bd87731296 0x14ac42288870a0a 0x49417589b30eea))) (q (q (w 0x17c03080170d9a 0xb343684081802e 0xa0c53383d4811b 0x165c2cd858b0ace) (w 0x100c3c080df115a 0xb0c29082cd07d6 0x14ac4de84e31272 0x5c030808c8127)) (q (w 0x46e16687808157 0x2ac28c82cd0f19 0x113c15780d30126 0x1b32040c05f0102) (w 0x24e148829f0fe2 0x1bac055c2cd0ddd 0x17c03080930102 0xb343594061802e)))))))) (q (q (q (q (q (q (q (w 0x17c03080818d5e 0xcd43eb405f802e 0xffc22d89911226 0x1c0c29b40618746) (w 0xce422c893b12ca 0x1844f987bf09c6 0x5c3be87930f6a 0x24e28c879a80c3)) (q (w 0x1a6c53586d900c2 0xb34349406180be 0x184493868f024f 0x23ba02fc01700be) (w 0x100c3c040618822 0xb3433841298eea 0x11443c4412f8cda 0x1bdc17580d311ce))) (q (q (w 0x4ce00b877d088a 0x1efc38a82871275 0x24c222852f0f6a 0x14bc09982ab0db2) (w 0x80400b877d088a 0x1aec33c87a50f26 0x17141ea413380be 0x3e439d856908aa)) (q (w 0x37c1f5816f810e 0x1d0c458417b8152 0x5c097419581a6 0x726099805f025f) (w 0x77600b89a31359 0x1d320b7c0df02dd 0x5bc1fa8943110e 0x1dcc3e686cd0152)))) (q (q (q (w 0x54400b80f50dd6 0x2a40b741df83ba 0x5441f584130da2 0x77408d852103c3) (w 0x7240ef87cd0156 0x268c34740ab8266 0xb84075411b802e 0x242c2978467087e)) (q (w 0x5ec29240eb8556 0x65407582710cfe 0x46c34886990402 0x1a0432b867d02a2) (w 0x3d4055868f0d36 0x2ae02f801705d6 0x66208dc08f02d9 0x254422d87b50036))) (q (q (w 0xbac3c9869b0496 0x6e05580170efa 0x3d400d821b0f25 0xcc200dc0170efa) (w 0x280c11441338822 0x18b407a824b0cd2 0x24a0bdc0170efa 0x1eec49d81958f7e)) (q (w 0x1b6422287b50a5e 0x5c3be817b0f26 0x2ac02f869b0036 0x2ac493868e8037) (w 0x2aa02fc0170036 0x17c093801b124e 0x25b4492401b8036 0x2ae1ff88dc80bf))))) (q (q (q (q (w 0x2641e48133100d 0x24ec0cd8173000a 0x139c13f83a508b2 0x11144c687b509d6) (w 0x1e4c02f82ad133e 0x17e00b877d0036 0x4a204cc4ef13b9 0x87400b867103c2)) (q (w 0x17241e941278826 0x2544d8852c8267 0x10f43ba4095857a 0x14bc273817b81c2) (w 0x249c37541998702 0x544204877302de 0x3d433680b107d6 0x1f343ba80170d9a))) (q (q (w 0x2c600b80950a42 0xae429283c11179 0x236058808d04ca 0x58429784e713a9) (w 0xe9449c4161855a 0x221c27584e71342 0x5be209898d0f6a 0x5bc37781270a41)) (q (w 0x17c04680b1133e 0x23602f89270036 0x14bc273843f00b1 0x1a4202cc3810a5a) (w 0x17cc16183eb010e 0x3d434082710a4a 0x21e00b868f05d6 0x116449d87b311f5)))) (q (q (q (w 0x1ed43f384e70722 0x180c2228413131a 0x1a4c02c82b9133e 0x19fc06980a9010e) (w 0x54402c82b9055a 0x234347899f0cae 0x5c07a801b00be 0x11b409c811a80b3)) (q (w 0x116c1d183e30156 0xb0c456405f87fe 0x2360cb8232810f 0x2ae1d183ff0fed) (w 0x1ae435d89750d49 0x46e35387928163 0x2552093c24b0451 0x5be2f881f7049e))) (q (q (w 0x15820cbc1fb14b5 0x13540e941c98576 0x776171823702fa 0x1a120efc2c310c9) (w 0x78639186a5030e 0x44a0f1c0331425 0x7fc5374235926e 0xa1e22283c68503)) (q (w 0xaf61b2836d09e1 0x7540e881eb0515 0x7ac0e741d188f6 0x1cb43ed41cf850a) (w 0x1dfc00b865483ab 0x93c0d688ca850b 0x11b409e803c835b 0xe9c19386c4807b)))))) (q (q (q (q (q (w 0xfac1e483cf0746 0xb1e4978772827b 0xa32186c90d0e41 0x37c4b341d183a2) (w 0xca625d8a30851b 0x14821a0c3dd0671 0x17021a7c479076a 0x60c0d9436189ce)) (q (w 0xe3e352882106d3 0xe4627a8191093d 0x1dfc3c589a30f51 0x12221cec01700b2) (w 0xdd627081db06ea 0xf1a1d4ca291271 0x24008830f0626 0x1b6a1d9c33d0026))) (q (q (w 0x4821dac79d0a32 0x66c2d980cf02ba 0x267c1da845911f6 0x14bc27882b9055a) (w 0x941b683650f6a 0x111420883a50f56 0xede28887a886cb 0x18bc0308a590f3a)) (q (w 0xf76433872a8783 0x1fec1d943df8a7e 0x22ca1f2c3c70642 0xf7e26483f707be) (w 0xf7c3d488a91215 0xf941d1878b0546 0x1e9c1b283c10d3a 0x54405d80cd0b62)))) (q (q (q (w 0x19ec208844507ba 0xf0606386550196 0xf0435e82b911bd 0x3341b284450b62) (w 0x22bc35043c18176 0x1ad425e85ed01be 0x14fc058867d00c2 0x1ac435d815107ee)) (q (w 0x1db4302838d0c6a 0xae414886a50a0e 0x20aa030c4110a4a 0x74c1d980750732) (w 0x2c6222841109aa 0xf7628684831385 0x20fc1cc80891055 0x11ac4ad408986fa))) (q (q (w 0x14e429b830b0292 0x342088445120a 0x5241de850e8293 0x5f404483b309a2) (w 0x104422287b507ba 0x25d412c81f68113 0x11441fb81510bc6 0x177c2e585f10402)) (q (w 0x5436e8a530b76 0x149403080b10112 0xae4155822100be 0x1ed429788670522) (w 0x32c06680bb0782 0x2842228411018e 0x1454303405f86ca 0x134429c88c300c3))))) (q (q (q (q (w 0x11dc4e5839b0766 0x14ea044c4110262 0xafc3dd884312b2 0xe644ad40b18112) (w 0x13441d9837d107e 0x104429d853908ba 0x143a0a4c7b5088a 0xc841de83b309a6)) (q (w 0x104423583588783 0xf7c1cd846c87bf 0xc011830b00fa 0xf041e383a7019e) (w 0x10440a482e105be 0xb7e51a84450f6a 0xb863c185190d9d 0x1e4482817d06d5))) (q (q (w 0xdae26a84d305ce 0x14fc28f85e70a15 0xb841fb88e90402 0x138c1b588cf095a) (w 0x272c1c9845d0766 0x32405c847708e2 0x2c416f82bf0262 0x14bc3da84dd0822)) (q (w 0x2c60eb821b088a 0x2c605885150c6d 0x2c405cc1950db1 0x2c620885250f6a) (w 0x2c436185150e51 0xeca058c4110a4a 0x326222898d09ce 0x1aec098c5150d3d)))) (q (q (q (w 0x1ed406485250162 0x1eec0a440b18822 0x14bc28e82750112 0x10443da80c9088a) (w 0x104429040898162 0x1ed404480b90163 0x14e426883b28113 0x104417e82f71396)) (q (w 0x11143da852f0112 0x52646887b48173 0x23341a988510675 0xe9c06780030046) (w 0xe641e382ff02d6 0x14bc208837d107e 0x8e41e821b088a 0xb6417d89930615))) (q (q (w 0x2e401183b30292 0x14bc2088089107a 0x174429c4023888a 0x111423b839b100a) (w 0x14e2044c41102d2 0xecc268808905ee 0x1ed429781691396 0x181a044c4450822)) (q (w 0x234442486250a32 0x18b205cc4770736 0x234442486250a22 0x2e408581670a4a) (w 0x4241ac40b989c6 0xecc1be883f0732 0x30404482bf0172 0x1ed429780c90046))))))) (q (q (q (q (q (q (w 0xf2011c4450822 0x20fc1cc83c71236 0xf6222841106fa 0xf41d984e30769) (w 0x17c01184450f6a 0x1e72011c41106ca 0x221c1db403d8a32 0x11141e783250f3a)) (q (w 0x251202fc4110046 0xc440cf8695097a 0x130c25686ad094e 0x144436940898a3a) (w 0xf3c19280b98a2a 0x17d2060c411088a 0xe342ef85bb031a 0x774126813d002a))) (q (q (w 0xf241d388410452 0x5620883cf064e 0x1e40f7817d0c01 0xaec00a80cf85ce) (w 0x22406088670556 0xc9c19283a71082 0x14bc26a8a290192 0x134429c853708ba)) (q (w 0xf3c19083a90f6a 0x5622284110792 0xf241d38841019d 0x104422283cf064e) (w 0x77411440898556 0x219c155808902de 0x14bc19383a71082 0x14e426a8a290192)))) (q (q (q (w 0x1ed4268853708ba 0xf241e783210752 0x22600a84450822 0x1b62060c5190c49) (w 0xf3c19280b10126 0x540448411088a 0x270200ac02300be 0x2402011c3270642)) (q (w 0x8a202fc101012e 0xccc14640898176 0x1e1420387548127 0x2c61fb83fd0f1e) (w 0x14341d380570625 0x147402c864e80af 0x33e2f2851e8193 0x193c00b82b30e49))) (q (q (w 0x93c292878f0842 0x40434187788203 0x93c112824f0f1e 0x39439b82408203) (w 0x15a084c24d001e 0xcc202bc3a5077a 0x26fa085c3cd0c2a 0x26ec29584e30df6)) (q (w 0x4f63d1878f088a 0x193c0a4c24d123d 0x1e141f9879f031a 0xae401484c10d6e) (w 0x14bc19a87550556 0x1e3c3928445002a 0x1e5c3d181c90cea 0x4f608087a1027a))))) (q (q (q (q (w 0x1de408085130f41 0xacc3a08101827a 0xb5410641018202 0x26fa09ec3090606) (w 0x1fe44df416f89ce 0x219c0cac449087a 0x14443d041dd8566 0x225c0ee879704c2)) (q (w 0x7be0ff803a83bb 0x19d20eec1dd0f1d 0x22b444a87850156 0x1c9408086f30586) (w 0x16bc2f287c503ba 0x138c42540ab8bde 0xf3c51485c7138a 0x1054063855513e2))) (q (q (w 0x23bc463421b888a 0x1e7a13ac6270f3e 0x147c13a8411118e 0x86c32780b10156) (w 0x1c94288879713c6 0x144c3bc40ab83ba 0x2ae3c7870d0156 0x5c327890d0f1d)) (q (w 0x1c9405587a10ef2 0x10fc0b740b183ba 0xae4297852d0702 0x11443c2416f8162) (w 0x111452188e70cea 0x193c06481fb0f1e 0x1bcc0b786b70fda 0x1e8c3d0870d0202)))) (q (q (q (w 0x2c40ee87250156 0x26fa058ca350157 0x14b40ca843d0fc6 0xaac058852f0702) (w 0xf22055c78f0156 0x14ba058c3a3080a 0xad404240c9854e 0x5be02889ee8203)) (q (w 0x204a0cac2b512d9 0xb343bc41dd8156 0x1e820eec78f03ba 0x2ac36a81dd0a2a) (w 0x3c0a1828a8157 0x50c2f482888287 0x18ba0a1c5390a76 0xd401988c113a6))) (q (q (w 0x182c03c807700e2 0x86e28b862483bb 0x2c2d882d711a9 0x182c13ac00d0006) (w 0xa2425585de8513 0xa2600680030016 0xa2431682cd0c41 0x95416b823c8513)) (q (w 0x220c53480170c1e 0x8f601a800d0066 0x182c11e85130c59 0x2c2d882890ba6) (w 0x2c2fb800d0006 0x2022144c00d0006 0x1c4310823d0d06 0x18b4305807900ee)))))) (q (q (q (q (q (w 0x5c1668808847b 0x17dc038807900ee 0x18b411e825b14d2 0x2c2d885df0c16) (w 0x18211ec00d0006 0x225212cc60b04b2 0x72412385bb0582 0xd40198a6904f6)) (q (w 0x6bc28e81dd0c16 0x133428f85ef0b5e 0x184c1f985df04b2 0x1884014861d002a) (w 0x34001800b0b62 0x56144823d006e 0xcc00a85ad00c1 0x5611e860b006a))) (q (q (w 0x2c00a85130ba5 0x90c11e800d0006 0x5630580350066 0x52014c7eb0d89) (w 0xcf200ac60b04ea 0x14bc1c084e3087e 0x17da0eec2b30a5a 0x34001800b088a)) (q (w 0x1e403b85131012 0x90e297823d80e2 0x1bf430289850c51 0x177c12182ab0572) (w 0x2c2f785af03ba 0x181c00a800d0006 0x202428886250a2a 0x1c403c80770a26)))) (q (q (q (w 0x2c00185f683bb 0xfcc3094243801a 0x31c058898b0c3a 0x144431285150c0e) (w 0x1e403b85131012 0xa412cc3eb00e2 0xdc019899907d6 0x5431482c30522)) (q (w 0xaac37e82b30bbe 0xc00585150c0e 0x20241218445001a 0x1c403c80770a26) (w 0xa40de86028053 0xc415982b90432 0x1e428a8607006a 0x101c309402980e2))) (q (q (w 0x2c2fb86c507fa 0x202428886250006 0x1c403c80770a26 0x18a201ac00d14d2) (w 0x14c20dec613098e 0xd5c208838b0742 0xc40de832506aa 0x20242888625006e)) (q (w 0x1c403c80770a26 0x111412f8170837b 0x9640f1810f089e 0x147c1f58035018e) (w 0x20240ee8029037a 0xcc28a85130c0e 0x1e403b80710062 0xc623d8a008053))))) (q (q (q (q (w 0x182019c4ab0051 0x18a429f860f10ce 0x112419e40298052 0x2c01485f7087a) (w 0x14aa014c00d0006 0x138c0604035847a 0x183c4338607006a 0xa6014823d0066)) (q (w 0xce01485210c59 0x6bc49787490c4d 0xcfc00a822d006e 0x18b413586030436) (w 0x174c00b860f0052 0x56006800b0006 0x2aa01ac4970669 0x12a4055403788f2))) (q (q (w 0x1c625380aa80c3 0x2aa03bc49709f9 0x12040554079834a 0x5c627b80aa8183) (w 0x2aa0d2c4fb0155 0x69c05541bd866e 0x67e0cf80aa834f 0x2aa0eec85d0155)) (q (w 0x21bc05541e390ae 0x86e45f80aa8433 0x2aa0d1c1a30155 0x136c055423d8d5a) (w 0x96619180aa8487 0x2aa0d5c1ab0155 0x125c37f42758e8e 0xa2624b895c84f7)))) (q (q (q (w 0x2aa145c5430155 0x244c055428d90da 0xb7e23f80aa85ab 0x2aa170c9ff0155) (w 0x1f9405542e7919e 0x6a60d480aa85f7 0x2aa17fc9190155 0x1294055430b8e92)) (q (w 0x12602480aa8623 0x1212191c55d0155 0x29740554327892e 0xcde24b8696866b) (w 0x6b219dc49711c1 0xd3c05541ad892e 0x16e24b805a8157 0x18b2084c4970211))) (q (q (w 0x5429140298052 0x10741b784090b96 0xcc21085f50826 0xa4006800b0006) (w 0x2c001800d0bee 0x2e24885b68007 0xfec2fb82870ba5 0x17d4187831307d6)) (q (w 0x1444005400d8006 0x2e001830f062a 0x165200ac00303ed 0x25f2014c08701be) (w 0x235c3b44033854a 0xb44468852f0702 0xc03e41f78e4e 0xa1e001884c80fb)))))))))) (q (q (q (q (q (q (q (q (q (w 0x1742152c003106d 0xc42443138006 0xd3e00188c2867b 0xd8a109c0030425) (w 0xc18a43538006 0xc3e001830e862b 0x2182105c0030415 0xc10643558006)) (q (w 0xd5e0018a02841b 0x25220adc00302b5 0xc19a43598006 0xd8e00188ee866b) (w 0x15a011c0030045 0xc09e40578006 0x4f606380b08007 0x1c9c32880590f4d))) (q (q (w 0x6bc28e826b04de 0x21943ff897086cb 0x1c443a8436b8326 0x164c2a8891506df) (w 0xe2e05481830066 0x147439087910036 0xabc338841b0c96 0xe863ca81610d66)) (q (w 0xe8416882a70285 0x5863ca82af02c2 0x7fc01985810ea1 0x24c434987110306) (w 0x20f433880a90f22 0x38c1b742af8c96 0x70c2a585f90a82 0x113c29584dd12e6)))) (q (q (q (w 0xbb40aa883b029e 0x153c2a885890b52 0x1d8c405821f0b26 0x60c0fd82990c3e) (w 0x34c15787210036 0x106c28e864b02c2 0x1e5429d82c10d66 0x9c411b806085a3)) (q (w 0x1e3419d8523006e 0x24cc38883390a32 0x2a4338844f0a56 0x14ec0f982d10142) (w 0x6c0d7821d0a6e 0x192c35982af0e42 0xb463ca841b0a3a 0xf542df805d0a89))) (q (q (w 0x70c0e281c70852 0x25cc4e387810d12 0x1374271893303b6 0x14ac05080ad014a) (w 0x161c2c7844f043e 0x15ec2be86710b8a 0x26f43c880e30716 0x1d8c3a885190f1a)) (q (w 0x7ec14c861f0e72 0xb4422a87110306 0x1acc15787210036 0x584069864b0a3a) (w 0x186200dc7950836 0x1f641d5405d8746 0x1d443c0868901fe 0x1763a8804700ba))))) (q (q (q (q (w 0x17429083410479 0x1e34275852b13aa 0x19c4054883b0a32 0x297a02ec455133e) (w 0x282a056c2b5032a 0x15b401a80ff120e 0xbb44ea85a902e2 0xb0427588eb0a56)) (q (w 0x146429b853b0f1a 0x20ec02e81af008e 0x1d44056872100b2 0x19c4054829b0e22) (w 0x584069801b133e 0x14743ca841b0c96 0x9bc2ac81aa8037 0x148c207842304b6))) (q (q (w 0x148a02ec0370a42 0x146c3ba40ad84b6 0x14543c9401b8036 0x6ae0ff836882c3) (w 0xc1a00dc01b02c1 0x68408341618426 0x41e134815b102a 0x51e42781471051)) (q (w 0xa9212dc5130ee9 0x56e0ad816505a6 0x59602882130549 0x8fa0ddc0790375) (w 0x226c368421382f2 0xc9421342698036 0xd5c4ea8359079a 0x1b44286847b08fa)))) (q (q (q (w 0xa8c44f42998036 0x28a406586711076 0x138c4e384c70402 0xcac3a884270d66) (w 0x124440c882d091e 0x46c29f801b0da2 0x192c00b87750532 0x63433842998a3a)) (q (w 0x298c15c82bb0d66 0xa6e00d86d10a62 0x9a439082990f21 0x1c2415486b28533) (w 0x36e16580db05e2 0x7e60fc82c905e5 0x28c021808d0e5d 0x1f142f680fd014e))) (q (q (w 0x147c2f785530bca 0x1bbc06d81f90b3e 0x16bc338883b024e 0x113c1e283bf0f8a) (w 0x147c14d85e50bde 0x1d4432080350962 0x125427183250432 0x6c36887910a7e)) (q (w 0x5c3ba82990746 0x10e13487210c96 0x212046c2a31145 0x20ec04640db8572) (w 0xa6e0e481f98ce2 0x190426380db0d66 0x10c4ea831d0ea2 0x1dd400d86d10532)))))) (q (q (q (q (q (w 0x9a4390864b002e 0x14443c640438f22 0x96a021c04304d3 0x1b441318229018e) (w 0x20ea021c0430036 0x2fc11542998392 0x192c00b8774854b 0x6c36882270392)) (q (w 0xabe126896e844f 0xb2600d89630da1 0x2c4165c61913a9 0x1eb40f689988163) (w 0x1a4c11481e3049a 0x6c36880c70086 0xdc3c8883910c6 0x31c1d180b085a3))) (q (q (w 0x1e42058c01b0da2 0x21943e285a5130a 0x8a412686ef03da 0xa54021869305a2) (w 0x6c36880c70e12 0xb46288878d04b6 0x12a058c0b10f59 0x78c32042998532)) (q (w 0xa643c888391332 0x6c36886ef03da 0x14443c680430d26 0x192c384829504b6) (w 0x13240fc429985a2 0xdc43187910236 0x1e3402186930a3a 0xb44325825b0a22)))) (q (q (q (w 0xb2a08dc299044e 0x1904353831d0746 0x12e43c881f90597 0x192c14c82270236) (w 0x1e34021869305a2 0xa6a08dc25b0a22 0x14443c680f50596 0x6c36887910992)) (q (w 0x7e6021869304b6 0x192c113c0c70455 0x96c08d82ab03f2 0x21a208dc01b0da2) (w 0xc44ea41f9899a 0x6c36880db064a 0x192c00b877504d2 0x89a06dc11b0d66))) (q (q (w 0x46c35982278572 0x96c06d801b0da2 0x6c52786d081b7 0xa5e14b898084d3) (w 0x113421f80bd0a59 0x1b4435982b90a5e 0xa9433842998036 0xae44758839052e)) (q (w 0x46c35982690dde 0x9a6021801b0da2 0x9a438488f904b5 0x6c368811b0d66) (w 0x1dd4058878c84d3 0x1fa428985110a3e 0x133441c82690b52 0x10c34980db0ea2))))) (q (q (q (q (w 0x5c14c87748087 0x10e08d80430c96 0x134c3ca886312ad 0x14bc4ea843f09a2) (w 0x10c39082b30a5a 0x892021c01b0da2 0x36e15980b184be 0x1e4a021c04304b5)) (q (w 0x6c3688043113a 0x192c13388268237 0x2f421f8775002e 0xae429783810a5a) (w 0x1c8400d86d103ae 0x2f602187930236 0x96e3c685170ee9 0xdba134c1af00b1))) (q (q (w 0x34c1608299898a 0x10fc2688a3f0a72 0x14bc1c0852d13aa 0x1a4c05e86b30f1a) (w 0x72441d879504d2 0x1b4412d87ed0c96 0x1e4c08d87210036 0x7b414c429b8086)) (q (w 0x20ec3ca82690d26 0x1b443f6864b0392 0x34c08d87210036 0x15ba14cc0430f26) (w 0x105c3a884c5007e 0x34c14c880107d6 0x72441d829b0556 0x192c1348693030e)))) (q (q (q (w 0x1acc100825b0fda 0x6c3688791017a 0x1e4c08d87210f2a 0x16b201fc78d0086) (w 0x17dc38387e1020a 0x27dc44582af0212 0x1f4c02e82891446 0x6c36882670f2a)) (q (w 0x4160218793007e 0x41437781ed0939 0x1e0434984230ea2 0x27dc3e98a2300ba) (w 0x1b4413382c91116 0x1e4c08d87210036 0x1bba01fc03f0086 0x3ac06988b10fa2))) (q (q (w 0x23ac41d84030252 0x2f435982a304d2 0x1dd40e486710f2a 0x1e4c01f864b002e) (w 0x1c8400d86d10086 0x10c3c985210236 0xfe0d3817c8037 0x5fc0da80410a99)) (q (w 0x10e07288428083 0x2f6107820900f9 0x1dea075c0cd0551 0xe2424c41059296) (w 0x5c3ae411b870a 0x5f6166801a8253 0x7b628a817f8ed6 0x46e08d85d507a5))))))) (q (q (q (q (q (q (w 0xd22104c5c507a5 0xe0c02384bb0b72 0x6a12dc387070a 0x209400d4289908e) (w 0x7b428d875c8533 0xa6e290876a83db 0x6a152c41d0035 0x4a432242c9910e)) (q (w 0xb363da801a8597 0x1d72168c53f0ecd 0x13a412c42d38a26 0xbc621e801a84b3) (w 0x6a179c4450035 0x104c00d43258822 0xd26204801a8683 0x6a1b4c4210035))) (q (q (w 0x119400d436f882a 0xe86225801a8717 0x6a0b1c1630035 0xe6400d43a7888e) (w 0xeae224801a8733 0x6a1dec4430035 0x116400d43bf88b6 0xf4e22e801a8783)) (q (w 0x6a1efc4690035 0x107c00d439b8736 0xfb6205801a87cb 0x6a1f8c3ff0035) (w 0x10ec00d416982d2 0xffe22b801a87f3 0x6a0afc15f0035 0x56400d415d82ba)))) (q (q (q (w 0x5ae0b5801a82b3 0x6a0b3c1670035 0x11b400d440588ee 0x1026238801a880f) (w 0x6a205c4730035 0x11d400d440f88de 0x104617989b28037 0xe42001c2510005)) (q (w 0xfd40494391896a 0x104e179852e8127 0x106e159841585a6 0x1daa20ec1ed0d92) (w 0x7b4364841d113a 0x191420b8128883b 0x7b436488110a42 0x4a620e87190ed6))) (q (q (w 0x1a428881e30c45 0xd741ad806d00d6 0x4a220bc12906be 0x4a620b875d0a26) (w 0x1c6400b805d0c89 0x145c311852304c2 0x1a429782f30eba 0xd741ad806d00d6)) (q (w 0x105e0f686c906be 0x105620b84150ed5 0x1c6400b817f0eb9 0x7b436484150566) (w 0x1d9c26388a282ff 0xa440a8817f07fa 0xacc38c82b90d56 0x1b2420a82bb0cc6))))) (q (q (q (q (w 0xd74094874b03da 0x1a4036806b06b6 0xfcc1ec417f86be 0xc8c43580d50ec2) (w 0x9341c3838500f2 0x186a1ecc1ed0d92 0x147c16083f3111a 0x9341ec868b081a)) (q (w 0x16bc3f489810dce 0x17642f085db0b8a 0x1a4263853f0d1a 0xd741ad806d00d6) (w 0x8040f686c906be 0x1ae1b48a2280d3 0x1aac14880690ed6 0x1c0415987190572))) (q (q (w 0x7b436484150556 0x5fc32281290e96 0x12c43b340698ece 0x14fc2de406d80d2) (w 0x1aac5138767032e 0x104c43382b90e32 0xfdc3ae864505e6 0xe241c2838307de)) (q (w 0x4a603481ed0d92 0x5fe1c383850411 0xe1403681290235 0x1b60348761070e) (w 0x1d7443380170e31 0xda41a0838b0c8a 0xf6a08dc1ed0d92 0x37c02c8193125a)))) (q (q (q (w 0x1b9c38c81298c8a 0x46c40085271446 0xe1c1c2806d0ed6 0x1a43b081ed0d92) (w 0x33e0bf80ce80db 0x33a036c06d0edd 0xc943a584b705a2 0x1402067c06907d6)) (q (w 0x1d9c25882011212 0xae4355852b09ba 0x52c16884130522 0xe0c17980cf0812) (w 0x1a40f686c90712 0xd0416540cf85a6 0x4a4373411b86d2 0x1dbc08d88011446))) (q (q (w 0xe1c1c280cf0ed6 0x33e03481ed0d92 0x7b436485270e31 0x96c3e6868a8237) (w 0x46c1f582a50e96 0x46e03481ed0d92 0x98408d82990c89 0x33c38c81ed0d92)) (q (w 0x1c6208dc76100da 0x7b436480cf0836 0x4a61598412819f 0x1b408d80cf0ed5) (w 0x16bc177406d8ec2 0x80428480cf8bc2 0x14b414882b90d56 0x14dc16081f30676)))))) (q (q (q (q (q (w 0x12c43b783bf0a76 0x1b241c483830a7e 0x107438c806d03da 0xfc4165406980d2) (w 0x107438c806d07da 0xa6c034876680db 0x23c203406980da 0xe8c47f406d8812)) (q (w 0x46e0af807c811f 0x5fe31a80170d49 0xca0cbc4310a1d 0xce0ff81830b02) (w 0x19b2039c07b00e5 0x39417041ed8a36 0x96e03c82fa8413 0x63a14dc0690a99))) (q (q (w 0x1a42a2418f80d2 0x18e03480628597 0x23ca0abc06902ad 0x1a42df42d180d2) (w 0xbe034802e85a7 0x1482020c0690081 0x146c36140698692 0xb840be871c85c3)) (q (w 0xbee488893885c3 0xeca1adc9bd05e6 0xbcc48884070782 0x14fc17a435d937a) (w 0xcd4431435f8406 0x289403d89468707 0x2a401941238246 0xe16208852e8067)))) (q (q (q (w 0xe1e15283490671 0xa8435780950cd9 0x38204ac71d053e 0x1d32150c5370782) (w 0xb1e1528349058e 0x5ee297838102f5 0xe260af816b00f9 0x6621ecc2f10a5d)) (q (w 0x66615c852d0572 0x1baa1edc2b90a59 0xefc1f043ef8fa2 0x82c1898300882b) (w 0x14ea189c15f02d6 0x106e172841787a6 0x47608e811f05a5 0x1dfc13487b10c8d))) (q (q (w 0xb4e035877c823f 0x1f142bf803b031d 0x1bac03f85a50b52 0xb0416e833d05da) (w 0x49415181510286 0x12fc35782010e62 0x191c0cc877b070a 0x1dfc08f868f05a6)) (q (w 0x21ec169403b8556 0x1c1416183ee823f 0x1ddc43d877d0076 0x5440a780628287) (w 0xc6c0a184c502aa 0x76c1ba84890386 0x15f42c385cd03b2 0x185c164874d122a))))) (q (q (q (q (w 0x1c1414a820109be 0x66435781870076 0x1a3c3bb877b097e 0x21ec3bf877d04d2) (w 0x1df410b811f0c8e 0xeac295403b90f6 0xbc41d580e080c7 0x50e3e8877c823f)) (q (w 0xb0c0ef87c70819 0x76e291877c831f 0x1f3434782c70a41 0x99c32381430dd6) (w 0xc2a0edc77d03b6 0x85e2908387054a 0x1df40a187cd03b6 0x137410c41438076))) (q (q (w 0x23d411e80e083b7 0xbc41d741bd837a 0xe6c0b38a15080a 0x191c12681a900a6) (w 0x143c0de877307ee 0xec12c80370286 0x574304405387d6 0x102429d85370556)) (q (w 0xbc41e0817b10ce 0x4ec0b641a986da 0x6a4010853b00da 0xacc15582f10782) (w 0x14c0ee817b01c2 0x1dfc1f5803b04b2 0x1dec26481af0a3e 0x77415040218286)))) (q (q (q (w 0x158c28184f30efe 0xec12c80210bd6 0x13240cc86af03fe 0xec0ed81430ef6) (w 0x774159817a8043 0x1dec01d853f0e3a 0x67c46c40538286 0xaac1d681d30016)) (q (w 0x138c287817b01c2 0x6640d18219006e 0x12441bf88730286 0x843478219006e) (w 0x2e3bf803b00a6 0x21ac07481a71409 0x13a40314021855e 0x5c4074c0e100a7))) (q (q (w 0x1dfc1df81a90a6e 0x8209dc03b07da 0x861f6813b049a 0x1dc409dc4e302f5) (w 0x73a0b6c03b0556 0xb9c16f852d02ee 0x140a0bbc4e30486 0x14ec27982c1019e)) (q (w 0x13a407083c10a6e 0x14fc08f852b09ba 0xa74159871d020a 0x5b40bb870502f6) (w 0x19b401d81990d5e 0x1dec005874d098e 0x8419c877f0286 0x4ec2c840218016)))))))) (q (q (q (q (q (q (q (w 0x63438e80cf8566 0x8432383fd02da 0x19b4005874d098e 0x1dec01d81990d5e) (w 0x104418c400b8286 0x58c03e4021824a 0x2e010800a8277 0x58e29684e3023d)) (q (w 0x14ba067c0cf0075 0x14da0b1c03b02c6 0x16ac1df85630b1a 0x5441fb82f50ee6) (w 0x14fc25886af031a 0x1dec005877f0286 0x66406781050e3a 0x1a3c0c786ea82db))) (q (q (w 0x5b43238263049a 0xaec155866d0e0a 0x14fc00581990d5e 0x50c3bd80cf0e3a) (w 0x47a0b1c1630522 0xec0bbc52b145a 0xcea0b1c16309ba 0x65c29d853705c6)) (q (w 0x212c27184e901c2 0x42415785d308fa 0x1a3c0c786eb0efe 0x14fc00581990d5e) (w 0x50c3bd80cf0e3a 0x58c11282ab0e0a 0x40c46941098076 0x6e403a807b03d6)))) (q (q (q (w 0x125203ac1e503a6 0x236403a8367065e 0xabc2e9819d00aa 0x28ac11282ab024e) (w 0x1dcc1df83e680eb 0x1543a6803507e6 0x147c0c580d507d6 0x1f143f4822f0462)) (q (w 0xb0c2d285a90efe 0x42403a86eb052e 0xaec155866d0e0a 0x2c258803b044a) (w 0x1c7429f8199020a 0x58c0a1877b019e 0x5b426e81768017 0x1c1414a80210cda))) (q (q (w 0x58c0cc86af12c6 0x1c7400586470076 0x8640b800b819e 0xee1df834907c1) (w 0x87a02ac8c507d1 0x151a00ec01f003a 0x289c3bf82630532 0x1d648f877e803f)) (q (w 0x5c081c89b0e55 0x2252082c01f0caa 0x16940e4867b10fe 0x1ea416180870f8a) (w 0x1dfc1f8878b0f9a 0x7c32a86f9020a 0x4244bd87128213 0x1e72084c1050efe))))) (q (q (q (q (w 0x1a1c18e81638a22 0x3fc01c81be82db 0x8bc3c5818b02da 0x16a43e2856d010e) (w 0x54416188950b4a 0xf24050887f0caa 0x1c4c3d486f9003e 0x1dfc453867b12c6)) (q (w 0x1cac08487cd020a 0x2841fb802881ff 0x1dfc1d182290f16 0x1be400f8655020a) (w 0xa417980fe8053 0x1c4c453867b02a2 0x1dfc00f865512c6 0x1cac3e687a9020a))) (q (q (w 0x3fe179877e8053 0x42621f81cd1449 0xea207fc10501fd 0x13a4271878b07e2) (w 0x14443e2879d010e 0x21fc16188950b4a 0x14ac297867b0442 0x19543d4877f0392)) (q (w 0x5b44c1871282db 0x7c395802901fe 0x226c3e681050df2 0x3fe16188ba8053) (w 0x541db85f30cd1 0x5c3bf80cd0176 0x92c00f86550206 0x41601481270052)))) (q (q (q (w 0xd641e683250661 0x5b6002800f0176 0x520bbc3411001 0x49c06680bb05d2) (w 0x1dfc11281050f3a 0x92c08182eb002e 0x7e00f86550052 0x25840f480bd12a5)) (q (w 0xa603c825b0376 0x273401883c50455 0xc627582b90a62 0x2f605d80cd06a5) (w 0x1b5a081c81b0f79 0x4c09141058576 0x10643d540118022 0xdbc17985548027))) (q (q (w 0x5ee29d87a68247 0x6363d382eb0d82 0x101a0cbc3a10a5d 0x4e1b78013073e) (w 0x6660b3815d00f9 0x67e1f883a30829 0x5820d1c89b0dad 0x95c0dc810700a2)) (q (w 0x2de05b877c820f 0x39c11d87df00f9 0x83417c824482c3 0x56c0018257020e) (w 0x41c0d08160820f 0x90417c81c0820f 0x41c12b81650006 0xdbc089400382b6)))))) (q (q (q (q (q (w 0x14412b89ec820f 0x83c0e0411393de 0x1440b3811482b7 0x9e196802682c3) (w 0x20d20b2c66b0db5 0x3944f7816106de 0xa640b2819d0bba 0x2a020b0c2570db6)) (q (w 0x1920b2c2570532 0xe9c0b3800909ca 0x9c1d283b9077a 0x31442a89f1022e) (w 0x13c0b286cd06de 0x2e4004c25702c2 0x9c3ea86d8804f 0x1b5a004c0091066))) (q (q (w 0x95c0ad40278a7e 0x2628a800880cb 0x39c0adc9cf00f9 0x27bc3d440e784ae) (w 0x24073811506d2 0x56a004c25700ca 0x95c004816702ba 0x24d428980748013)) (q (w 0x93414c4065849a 0x24d403287a901cf 0x2841144065849a 0x58629f899882b7) (w 0x93403a87d10a8d 0x144415c86b480eb 0xf04178840a82cb 0x67437189ee8353)))) (q (q (q (w 0x27bc12b804c8373 0x6e2026c5f10f52 0x5be3d4825702de 0x14408680b50011) (w 0x95c02680e513de 0x27ba004c16f0f52 0x1a6c00487a902ce 0x30c06288348013)) (q (w 0xdbc5288834809b 0x13c12b804d022e 0x1ea44f781670d36 0x394083404d8d36) (w 0x95c0ce85f1016e 0x1df43d489ef00a2 0x27bc0288257037e 0x2984503404f8f52))) (q (q (w 0x10e3d482570086 0x2d612b8a2b0be1 0x13e02784870361 0x1efa05bc1130f51) (w 0xafc297852d05e2 0x17c405a80e50166 0x95c027879b016e 0x10c3d489ef00a2)) (q (w 0x2434d804d0006 0x2602c87a88007 0xe0a021c2d70f51 0x24329404d87e2) (w 0x2482001c7290006 0x51c3d440098746 0x1a6c001820d04a2 0x1460b58306809f))))) (q (q (q (q (w 0x1a6c001804313ad 0x14408d83068087 0x68412887a905ae 0x1a6c02780030086) (w 0x18d413486bc8007 0x148c498826f0d4a 0xbcc47e40438d76 0x1461b48520809f)) (q (w 0x202059c6350d76 0x2cc07a86bb02fe 0x14841a080488103 0x6bc1e8833f125e) (w 0x2d62718a3c8093 0x19f43e6851b0d3d 0xd2435880b3125e 0xd0435782a50d52))) (q (q (w 0xbac1ca86bb0f92 0x1ad2059c6bb0102 0x1f241a086af0a2e 0x95418540b78d76) (w 0xe1c1a080b70a46 0x2cc02182c90f92 0x4c4021c6bb0102 0xbcc10d83590103)) (q (w 0x2de28980428167 0x1a7a061c53f0d71 0xd8c0b240c58292 0x3964bb8043064a) (w 0xf740b983ff0335 0x1ac41d1850f0426 0x10c1f583f705e6 0x4364ba86b8820f)))) (q (q (q (w 0xa440668015020e 0x224112822912c6 0x18d4453865902a2 0x1abc072867d0086) (w 0x19642838560802b 0x10c148810c8113 0x19f431a841302a2 0x1a9406280e50112)) (q (w 0x22634f80b70d5e 0xf24072c2210a5d 0xfdc17986b10746 0x18d4021808907d6) (w 0x2dc35780c5002a 0x2ca00ac6a50d3e 0xfc420a408987e2 0x42a044c089006a))) (q (q (w 0x11f40bc84ff0442 0xf32059c00f000e 0x2cc1ab83270916 0x143c1798413059a) (w 0x22604480f50167 0x22604481490c69 0xb54062c5110d69 0x5435e80430112)) (q (w 0x22634f80b70d5e 0x8a406388af06ad 0x25d2083c3a30496 0x54435c85310522) (w 0x72405a86590772 0x18d406283a50086 0xfcc083867d0292 0x10c04483a30d62))))))) (q (q (q (q (q (q (w 0x1a7c05b86af0d4a 0x10c28a80150d52 0x2262888042802b 0x246a05bc5150085) (w 0x25e400a410b87e2 0x4a00ac0b70d3e 0xb3405a83ff00da 0x23f448d83a30656)) (q (w 0x1ac431a83a305e6 0x10c1f583f307fa 0x31c0404013867e 0x4361b783c88103) (w 0x1ad41d280b50a55 0x206040810d0112 0x54350873b1159 0xccc2b383d68113))) (q (q (w 0x22401b810d8b36 0xe941e080130a1e 0x203c1f886b101be 0x5435080810c6a) (w 0x1ae429f86a48113 0x21a428a869f1136 0x4c2089c043096e 0xe94021847d06b2)) (q (w 0xe9404483c30a1e 0x1792044c9c50d7a 0x24bc33e81130126 0x2ec066838d0436) (w 0x5435080810c6a 0xf3408586b10262 0x26f431f40818086 0x2060448081074a)))) (q (q (q (w 0x2261d183f111f9 0x20602180810189 0x260414881970e85 0x30c00a86a104fa) (w 0x289c31a40938086 0x1a841618507112a 0x19f4021853f002a 0x1aa200ac0930406)) (q (w 0x54098409383c6 0x5635c80430826 0x54062c5130d5d 0xd8c35440158086) (w 0x12c428f83eb0026 0x1ad434f86af0d72 0x1fa428885150a26 0x30c02180150b52))) (q (q (w 0x20404940138086 0x138c28986af087e 0x86200ac043016a 0x10c28886b50026) (w 0x10c28886b5002a 0xe8418c40138026 0x1a8c4788412802b 0x4e02185150026)) (q (w 0x1aba040c0c7079d 0x6452640138026 0x24e3e587ae8033 0x4e02185130025) (w 0xf2205ac3251369 0x1a92061c3a307e2 0x2dc34f80130252 0x4c06280428027))))) (q (q (q (q (w 0x10e15b81968027 0x149205bc0030ded 0x145436140c58682 0x6141d2899c8227) (w 0x266a08dc4e309d2 0x138c2748185074a 0x3343fe85de8263 0x14a4098811b0176)) (q (w 0x4ea066c2cd0226 0x28b40c2411382b2 0x13ac29582f10756 0x4c61b285228237) (w 0x104a09dc3f10fad 0x144433941478556 0x59615a801282b3 0xacc12f81690605))) (q (q (w 0xa04306857a82cf 0x27e404985a482df 0x14841a088328127 0xb7a0bcc48702e7) (w 0x1b320bfc2e7046e 0x14ea0cec01702fa 0xf041fc806d069e 0x3f640180fc8343)) (q (w 0x1b0a0d8c8e30599 0x1f2c3ed419d833a 0x24c4024867e8373 0x5e436941bb845a) (w 0xa94363819d0376 0x1afa0bcc3490d9e 0x14840ce81790b42 0x5e4028863682f3)))) (q (q (q (w 0xe7c1e0806c82f3 0x26f4179835d0362 0x100c1d183ca80db 0x1f5c1a68406833b) (w 0x6ee179891b077e 0x1b3c36686c70db6 0xfac1fb83fb07fa 0x18f20dec1790db2)) (q (w 0x16431941bf861a 0x30606083148383 0x8a0e6c0170c99 0xf3c407807102e2) (w 0xe1c2904071866a 0x1dec265874c82e3 0x74e1d287aa839f 0x76e17883ab04fd))) (q (q (w 0x27d20eec5130ef5 0x9c28f41e585e2 0x131c0f186c6804f 0x5e436c80b90dae) (w 0x1b5a0f4c179106a 0x5e436c81e90962 0x9e0bc86d9004e 0x43645680df0219)) (q (w 0x1f340f4c51b02f1 0xb744f2809e83d7 0x13a44fd81eb04e2 0x191c06489830a56) (w 0x24840e8850e813f 0xe044fd842d085e 0x1922064ca1b0556 0x3240f441d180d2)))))) (q (q (q (q (q (w 0x191c42d8523013e 0xbc41d589fa813f 0x1f2c0ea86548193 0x64c25a81ab0af6) (w 0x14bc3fc80c883d3 0xd0428b864683d7 0x18ca107c521041b 0x9ac31c821703d2)) (q (w 0xd04328825505ee 0x18dc15a80130a42 0x83c32681eb0566 0x27c15f41e98a46) (w 0x75c0f4865503d6 0x145c326409f843a 0xec4092809f041f 0xe7c11b87b6813f))) (q (q (w 0x148c01b840b00c2 0x14dc0f980770226 0x13a44fd83c10a76 0x14ac28b864d1222) (w 0x27c31883a1108a 0x195419f83d10672 0x85a04fc1d103d2 0x3b2089c523049e)) (q (w 0xa2401d83e7028a 0x12743248349077e 0xd43e886390586 0xaac319863b0226) (w 0x18dc10781eb0f9a 0x18f432a833f013e 0x190a01dc3b103d2 0x191a01dc03b0592)))) (q (q (q (w 0xa2201dc03b02fa 0xb340a9409f934a 0x4c09b84eb0c6e 0x139c064403b8076) (w 0x83432640c98a5e 0xae4064403b8076 0xec29040c987b6 0xec28a86528077)) (q (w 0x32606480ed8c6e 0x7ac0a9c5110c99 0x194a0e8c03b0ca6 0x10da0f4c03b0a26) (w 0x138c4fd83c1074a 0xa0c326811909d2 0x191c17982cd0a22 0xbbc2d281e703d2))) (q (q (w 0xaac31d82910caa 0x80401d86530a7e 0x3b40e882b30c7a 0xb0432880c90026) (w 0x194c28986468193 0x3b41ad815281db 0x1954064853b0782 0x4a064c03b0ca6)) (q (w 0x37c11940ed8572 0x1e7208cc5d70b3a 0xfc404481538376 0x1ddc08c82f30f06) (w 0x12e428985110fb6 0x14443cc40898326 0x22604480c883a3 0x79e00585190d99))))) (q (q (q (q (w 0xbcc3c3831d0ead 0x12e40dc857a83d3 0xfc403780c28373 0xd417987870746) (w 0x8b40ee81e9067e 0x334042406f8112 0x7fc10180130202 0x1d6a042c1930652)) (q (w 0x40601a874f033e 0x21408080b506b5 0x144c010408585e6 0x3240dc8089010a) (w 0x67c343402180de 0x1be179831d006a 0x199405a89bd05f5 0x20d2037c2f300de))) (q (q (w 0x46424d40858016 0x32401081930972 0x16642af87da8043 0x1b32044c8650972) (w 0x36c01041018016 0xb0c25741198dae 0x14ac3878a7f0eda 0xbcc0638a291306)) (q (w 0x1c9c289877b06de 0x8428a86d70232 0x7a615480128233 0x62041c2050105) (w 0xc120f5c3970aae 0x5a40fa80890582 0x4c102c2b50042 0x20d2106c11903fe)))) (q (q (q (w 0x14b428e80cd0572 0x4c106872309d6 0x144408c820303fe 0xdcc1a281ea841b) (w 0x176404185030a12 0x12e428f87db0f96 0x6e401080f50326 0x642ab8a4a83d7)) (q (w 0x127c04185090686 0x17942f587cb0ac6 0x64c25c820d03d6 0x6e408c802101ea) (w 0x1b0c113871c8033 0x4c28a8513040a 0x640da820303fe 0x840c984b90372))) (q (q (w 0xbc41b040198232 0x20e15c83db0a5e 0x46e28c811b0e45 0x64c25c81b90355) (w 0x816515802083d7 0x83e08a8097022d 0x84e010836f102d 0x5a4361811b071d)) (q (w 0x6d401c8213041e 0x840c982050372 0x46425c820d0a7e 0x144c067411b8032) (w 0x33e010836f0426 0xc1c18182b500e5 0x33c08a80f3028a 0x46c01081af045a))))))))) (q (q (q (q (q (q (q (q (w 0x64c0dc81b50072 0x105a039c20d0972 0x1c72067c0f3028a 0x4541b781458a26) (w 0xe4039872b019e 0x12e411681b9036a 0x83429f80210326 0x1ce08d80190232)) (q (w 0x31c39185190d85 0xdbc2098235019a 0x6d401c85130e3a 0x46c03981690372) (w 0x840c984b9045a 0x6408c820d0a7e 0x514066841280e7 0x1474139808303c2))) (q (q (w 0x46429f81af045a 0x6e40d980730032 0x660c984b9041a 0x64c0f582810da5) (w 0x97c40b40cf8372 0x46e01080730032 0x1b6c47181d300d9 0xad400981eb019e)) (q (w 0x46c17982cd0826 0x8400c825f0426 0x1b6a00cc0730232 0x6404482c10512) (w 0x8406d806d8a2a 0x8444080888043 0x10bc1d080108043 0x260c3b883810ff2)))) (q (q (q (w 0xb0409b82ab129a 0x84389806d0112 0xb04044401182c6 0x4600c80110512) (w 0x1f1443282c10e5a 0x59c36d40198bca 0x219416080191102 0x6628a85e50f8a)) (q (w 0x220406f82890e3d 0x4a010c2c10c7a 0xc1427381f50082 0x219c1c083df1392) (w 0x1cd436782b30b22 0x32406b80df0a2a 0x8b43af823310ea 0x10629e83c1077e))) (q (q (w 0x104c036c5130015 0x10428a86db0566 0x13cc25c80190042 0x77c2f785850022) (w 0xb3c16081930466 0x462f287c510ca 0x6c420483c10db5 0x145428e883505e6)) (q (w 0x860b482b30033 0x8601082b30171 0x10628984130eed 0x2c400c40738a22) (w 0xfac0b4802100e6 0x860de86368033 0x145428f806f0201 0x1dda039c4b90a26))))) (q (q (q (q (w 0x6401080730252 0x144428985150a3e 0x1e0a00cc4b90022 0x144c3bb875302a6) (w 0x1bc00540738a22 0x144c0fc83f700e6 0x147c28a802107d6 0x8606484b90022)) (q (w 0x16944d382970f79 0x63c3e2801311da 0x6bc36180b903be 0x4600c80110a2a) (w 0x63c39180cd0455 0x4406382270026 0x40401080190a22 0xe7a008c5130a2a))) (q (q (w 0xda400d840906f2 0x1b5c08282228033 0x6e09887a50a2a 0x8609885150f49) (w 0x6e00d80bf0dae 0x1e9400d826311d1 0x1454082401b8262 0x1dec2b081310f4a)) (q (w 0x1b5c00d8651002e 0x1c9c09887a50a2a 0x248452a401b8086 0x22ba037c107024e) (w 0x18541bf8a550216 0x143c269806f09e2 0x1b5c179852b020e 0x3d409887a50a2a)))) (q (q (q (w 0x5ec0a0818c80df 0x14ac39983c10336 0x56c07c407385e6 0x21c06f859b0ae2) (w 0x54428a86d707ee 0x4c43d2801b0cee 0xe8c0dd804e8037 0x1cc00d878707e2)) (q (w 0x1c3c03786f50f4e 0x247c36b401b8e4e 0x13e09887a50a2a 0x13c32882b90035) (w 0x4c43d285150dae 0x6e09887a503ba 0x1dec3d3807303a1 0x98c1258651002e))) (q (q (w 0x1c9c28a86d70036 0x194200dc1310f4a 0x104c3bd80170f62 0x4c43d285150dae) (w 0x6e393801b009f 0x68a037c1f300ed 0x14b200dc01b0042 0x6c39382a703ee)) (q (w 0xaac02740218f4e 0x1e9401085150dae 0x4a00dc01b0262 0x84400940218562) (w 0x1ce1568012809f 0x4a044c4eb0025 0x72c00940b189de 0x33e0eb84f0819b)))))) (q (q (q (q (q (w 0x19a06bc4e70025 0x20bc009406783ae 0x416105801281b7 0x4a08cc8ab0025) (w 0x75c10a411b86aa 0x4a64cf8012824f 0x4a098ca1b0025 0x237c00940998132)) (q (w 0x5160ca80128283 0x4a0a9c28b0025 0x3ac009405780ae 0xc6018801281d7) (w 0x4a09bc1370025 0xc4c009415b90fa 0x5a60eb82bc82cf 0x4a0bdc3db0025))) (q (q (w 0x5f414240138106 0x63613388db0107 0x31429283690509 0x63c08c872a831f) (w 0x59c08d4119831a 0x8608c82610042 0x2a08cc1cd0e45 0x104c01d8013002e)) (q (w 0x3b4010852304ce 0x199c19b86308027 0xe941dd81408043 0x46608c87768237) (w 0xea00dc01b0d31 0xf5a01dc52106d2 0x16a408882ed01ee 0x15f42bf85c50b1e)))) (q (q (q (w 0x60c0fd81b70af6 0x24bc3ad40f78526 0xd2a088c6f90d3a 0x27dc3184141862e) (w 0x1474330867b04d2 0x146433941679262 0x63e38881ec831b 0x195c0c783bf0041)) (q (w 0x9c417b853b02ce 0x63e33d8167043a 0x9ec02287f90319 0x9c40c7852f0702) (w 0x63e33d8167043a 0x5be0c984b502dd 0xe8c0ce805513d1 0x1c4401080350806))) (q (q (w 0x195c33b816f0ce6 0x19b4009865d02ce 0x5e41308661002e 0x8633d8631031e) (w 0x59c10b80ab0519 0x15653a80218042 0x2ae010818d02f1 0x104c2088221079d)) (q (w 0x173424483170682 0x137c0c380e30afa 0x199c055801303fe 0x18c402a866d0e22) (w 0x19dc0108673097e 0x175a010c1670cae 0x1561c881911252 0xd1c1b8801d063d))))) (q (q (q (q (w 0x160c2c785651246 0x29407d401d8afa 0x5d40c481810596 0xa6c2da801d122a) (w 0xfd400b8155029e 0x76101804700aa 0x8412a812f0cc1 0x752010c0510c62)) (q (w 0xdac2bd82c10f96 0x2960c981830356 0x19e2010c0210a45 0x19e2055c0210a26) (w 0x3ee33980210a22 0x55a097c5150cb5 0x8c43e18207026a 0x1f142ff82c31302))) (q (q (w 0x1ef42f785af0bca 0x4d601086790a7e 0x19744c087c10f79 0x258c100865f0052) (w 0x14fc11282910a0e 0x3ec33080210cf2 0xd5c11440298cee 0x1974160823f034e)) (q (w 0x19b429f8985081a 0x1ef42f785af0156 0x258c32f80210cf2 0xa432b86610cee) (w 0xa428382248053 0x199c0f181588053 0xb442bc802d008e 0x2bc32e824d0c62)))) (q (q (q (w 0x19b42ff835f1302 0x17bc2c285af0156 0x19e4264853f0f7a 0x19b2016c2030042) (w 0xb414880ab0bfa 0x2be33080290cbe 0x9e406080cd007d 0x3ac06380bb06ae)) (q (w 0x19b40d780af03d2 0x8433b80290156 0x7a40a98356807f 0xbfc4c3852e815f) (w 0x21c283866f0746 0x18c432e80af0cbe 0xfc32b82630496 0x17943e280ab0cda))) (q (q (w 0x8433c80290f7a 0x92c32b403f8cc2 0xa544c2802d0cba 0x19e43de85ef0b5e) (w 0x394014402d8042 0x2bc0848a10815f 0xb432f80ab0cda 0x3c3308677007e)) (q (w 0xaac11580290442 0x19dc01f802d0cbe 0x8aa057c6610052 0x197c15580af06ae) (w 0x198433b803f005a 0x4bc01480ab0cda 0x19e2014c0210cf2 0x19ea016c0210a2a))))))) (q (q (q (q (q (q (w 0x142c02283930352 0x12c426e84e309d2 0x19b201fc0210cf2 0x52c055803f059a) (w 0x14fc100829f0206 0x19843de85eb0ac6 0x19dc01480210cf2 0x844298678807f)) (q (w 0x67c0a480b2815f 0x43409a40b3806a 0x2cc32e82c30126 0xd40cf866f07e6) (w 0xe9405a865f0cce 0x138c02281470522 0x19b416689bd070a 0x19dc2588661015e))) (q (q (w 0x8433c80290156 0xa601f865b0cf6 0xb432d85070455 0x15c287402d8052) (w 0xfe055866d13fa 0xfc23e8357025d 0x2ac33680210cf2 0xa4044802d0052)) (q (w 0xa6010867902b2 0x19e42088867025d 0x8601480ab0042 0x58a014c1050609) (w 0x3d4041402d8ff2 0x2274395403f8f52 0xce40888310808b 0x20c02240578f16)))) (q (q (q (w 0x1952022c7a901ea 0x1163d4804500d6 0x56a041c79d0a22 0xb44b540938756) (w 0x11429782f10756 0x9e4112402d8566 0x5600a80208157 0x24e2057c7f91191)) (q (w 0x13a42718687016a 0x840a882cd011a 0x1cac00b877f0392 0x13240418137005a) (w 0x7c34e86550f4e 0x144c02240b3808a 0x1c4c44089988177 0x1d6c155853f07e6))) (q (q (w 0x262c11587a70f16 0x1141b782f3027a 0x7c03a86f90d3a 0x8415180b3018e) (w 0x2ec3bf80310392 0x7e016872b0106 0x7c1da402b8056 0xc644789ea805b)) (q (w 0xb41c080af0a5d 0x223c1a08284805b 0x1d6a022c7a90ae6 0x7c36d82c90066) (w 0xda432a40758f4e 0x59412a852500ea 0x1ea401680450e56 0x1caa016c6f90056))))) (q (q (q (q (w 0xb601680210086 0x1b6c37c80310945 0x4a40104031803e 0x195428a803e8087) (w 0xb4018801f0db6 0x1b6c25186f90bf6 0x24c43d4402d803e 0xc600b872b0056)) (q (w 0xfe015817d0f51 0x195401e803100ad 0xfc1b482a50efe 0x7c36d852100d2) (w 0xac3d4802d045a 0x24c0f2852e803f 0x82015c165028a 0xaec010402d832e))) (q (q (w 0x1a140e0801e8063 0x99c01ec51d04c2 0x32c010403f8a46 0x15e0bc86d8808b) (w 0xc64155816d0241 0xdbc1d940698826 0xbcc08f407585e6 0x17c06180f08107)) (q (w 0x1e427f405f8272 0x3c077827480f3 0x2be17188888127 0x101c1cc83b301c1) (w 0x2ee1df801e8167 0x101a060c0f50cca 0xef406083c706ee 0x19943b283a307d6)))) (q (q (q (w 0x2ec1f140c181ea 0x2400680970197 0x23c1d180250186 0x19941f580c105e6) (w 0x1e92004c76501ea 0x262006c7590996 0x960bd80ed07b2 0x23e1d2836f122d)) (q (w 0x290204bca171431 0xa8c01640c185e2 0x304296402d8522 0xaac0cb89830702) (w 0x7a060c5150da6 0x19343a980c700e2 0x1c61f5808707e6 0x62c038804d0f05))) (q (q (w 0x1f1404b822f05e6 0x260416185a502c2 0x1b4c060870b0022 0xb43cc853f0a2a) (w 0x102008c51d03f6 0xb600887230566 0x62020c1e70eed 0xebc1df82890f6e)) (q (w 0x125419780050a1e 0xbc4041814b08f6 0x2242d2852b103a 0x77c02980a50f8a) (w 0x73c175805d04fa 0x27dc34782031122 0x10405686eb0ef6 0x4c2002c101003e)))))) (q (q (q (q (q (w 0x73c00280d3014a 0x224402e868f0dd6 0x7c02089f7015a 0x1842002c1010ef6) (w 0x14740a1822d058e 0x24144e940198c8e 0x29b414780770136 0xb744af828900b6)) (q (w 0xf04074804080a7 0xba02dc01f0a76 0x7409980fd0b0a 0x80c02383f50666) (w 0x154c49e402f896a 0x1f403f802f0266 0x14ec22a805b015e 0x1d34199801d07ea))) (q (q (w 0x25424386170592 0x1cc43b9877b096a 0x16400c86eb0836 0x1432382690202) (w 0x14741758041003e 0x2a40c087f4805f 0x3dc03f89a90536 0x36406e82c1069e)) (q (w 0x14c06980fd005e 0xfd413480190dd6 0x74101804700aa 0x185c164874d0666) (w 0x12d404a8041090e 0xbac08080590ef6 0x14740028647003e 0x149200ec7310ee6)))) (q (q (q (w 0xd41a483bf013e 0x9a400c86eb003a 0x1432382eb00b2 0x6600f851d0592) (w 0x5fc29d83c101d1 0x148c1348217046e 0x640b8803700c2 0x191c28e801f0082)) (q (w 0x660428005800a 0x1e9400684b503c5 0x1e6c3df82cc801b 0x7610e8519106a) (w 0xb32017c44d02b5 0x1134295404181ae 0x10602089390162 0xd0406281a104e1))) (q (q (w 0x7c175879b00a7 0x10410e85190112 0x32400f8059035e 0x10628a80410fde) (w 0x15600b801901ea 0x7a02dc53f0f31 0x5f400c405d8782 0x5a400e4061802e)) (q (w 0x5c00c82cd00aa 0x50200ec51500c2 0x10240d483cd07d6 0x160c095812d0aca) (w 0x11c01980e30042 0x60c3d2800d0eb2 0x2d41d2841305e6 0x24e402983c10336))))) (q (q (q (q (w 0xb3400e89bd09c6 0x1640d7805503f6 0x5c00c8515003e 0x3610e82eb01ea) (w 0x160be851b0009 0x20200ec73f01e5 0x6438e404786de 0x9600980248033)) (q (w 0x219a01ec2650079 0x92c4f6405385e2 0x1663e6811280ab 0x122030c1510119) (w 0x87405c4049845a 0x1de00980aa80e3 0x7a040c4010fb9 0xb5c00f40838a6a))) (q (q (w 0x21e0d2801e810b 0x7a044c2e5003d 0xb6400f408d85c6 0x27e16d801e812b) (w 0x7a052c4f9003d 0x14e400f40a987a6 0x2b629d801e8157 0x8200fc537003d)) (q (w 0xadc01040af817e 0x861d08020816b 0x19a05fc1250241 0x4940684067824a) (w 0x1e0d6800f000e 0x612007c5170e45 0x14bc1c087f9132e 0x27448140c18e36)))) (q (q (q (w 0xf9c056880107c2 0x1b7a04ec0bb0692 0x27438f80490fc2 0x1b7a066c1bf061a) (w 0x33438f8049000e 0xc341d880c1013a 0x3c01a8717037e 0x1bc0564007835e)) (q (w 0x1f343424035803e 0x162003c2c9000e 0xb8400780070762 0x1c0be8018800f) (w 0x3e02e8034800f 0x1261d183f10195 0x2b2037c3230de1 0x25403e409d810a))) (q (q (w 0x2ec09d4095813e 0x32e05d801e8183 0x1c8a066c08d0155 0x1142008c6f10022) (w 0x6e00d839d0402 0x462068c0850155 0x27d2022c0af008a 0xbc28784831046)) (q (w 0x36c07683570236 0x8aa009c013012e 0xbe17580450062 0x289c34a897f0021) (w 0x4600982eb018e 0x1fa41fb84c30a3d 0x4c1518a090b52 0x1a5402d802f02a2)))))))) (q (q (q (q (q (q (w 0x1a2022c0110c9a 0xffc0cd8081027e 0xd5c190850f07ba 0xe8c45b8401078e) (w 0x7e43a980450f06 0x1a5450485a90fd2 0xbcc02d80130546 0xbc008864d02a2)) (q (w 0x15402f840e808b 0x42c1ab8351069a 0x30c02480c10176 0xfac00483f70f06) (w 0x114008864d05e6 0xbd410087988013 0x35407c856d0b52 0x54402d82a307c6))) (q (q (w 0x4c05083f10746 0x2401780110c9a 0x12605d82f30186 0xf5406a80df00dd) (w 0x12c417a85a50b8a 0x16c00982a30402 0xbc008864d02a2 0x1243c18009008a)) (q (w 0x1934017801300c2 0x11543cc80090022 0x253c0cd802280ab 0xc8c03c82ff0136) (w 0x3fc378824b020e 0x274425881470e16 0x1e0c02a879900c2 0x54402280090092)))) (q (q (q (w 0xa8c17980110c9a 0x25c02d8013005e 0x39c3cd40098a3a 0x31408c40118012) (w 0x1e6c12782eb0022 0x1ac3cd40118012 0x51c08c40238012 0x1bc422880d305d6)) (q (w 0x804011864d0022 0x4601780130f32 0x46400889a30f05 0x243cd82eb0046) (w 0x2444e87228013 0xc9405e83ce8023 0x2444d87228047 0x244bc8722805f))) (q (q (w 0x44016879a8013 0x1a52004c0090de2 0x260098009005e 0x2e2008c05d0139) (w 0x9b43cd40138012 0xb243a9402d8026 0x2440f86d2805f 0x2d4019802e808b)) (q (w 0x2436980450826 0x1e6c3cc802d0c9a 0xae00986950056 0x4c01589310f35) (w 0x10240ae80be8027 0x3401d879a8057 0x4c39180090da6 0x662004c0090172))))) (q (q (q (q (w 0x1c3944013810e 0xbe018852e805b 0x2200ac01500ad 0x144400a80318a32) (w 0x3402b40158012 0x84064802f0077 0xbe28880088043 0xb600485110059)) (q (w 0x6600485170031 0x15a022c0730825 0x15600480498a32 0x43c08b823901e5) (w 0xb0401c82ed0296 0x7c05581b70152 0x173c26885af0b0a 0xc5c1be848900ea))) (q (q (w 0x48c166813d008e 0x61c15184df05e6 0x1540638025011e 0x5400484bf0406) (w 0xe600c836f005a 0xc402b806b0f49 0xc600485110072 0x16bc148853f0299)) (q (w 0x9c2f784130dae 0x32400681bd00ae 0xe60768076804f 0x1e22023c3f50add) (w 0x34c228804b009a 0x54437b82f3028e 0x32401c817d03f6 0x640188015004e)))) (q (q (q (w 0x3b42094039805a 0xb2c051855a8097 0x70c0e38001023a 0xdd424481ef038a) (w 0x161c2e6857f03b2 0x1f42d385a900fe 0xb0404482ed098a 0x61c0a880cd0156)) (q (w 0x137c25f82a303f6 0x7640e282ca8003 0x1fd42c380a703fa 0xfd4023857d058a) (w 0x61c0a88915098a 0x11e26f82a303f6 0x8c05480830125 0x11c3ac83250166))) (q (q (w 0x426880cf06fa 0xec4004804d0f12 0xbcc0bb862b0e8a 0xb340b4814701a6) (w 0x32c00087888047 0x3ba000c62b0e8a 0x2ec1be8247129e 0x33c03d81f103e6)) (q (w 0x4268833b006a 0x5dc1d880090046 0x51c06982cd05e6 0x12c06481770f4a) (w 0xc400c80270072 0x60178015005a 0x5e400680510c65 0x560008685007e)))))) (q (q (q (q (q (w 0x400a85110d35 0x48c01540018012 0x31200ac2f306de 0x540cd4023807a) (w 0x15c020807500ba 0x12c02280d70162 0x15200ac2cd0086 0x9e00c8001144e)) (q (w 0x15c00d814701a5 0x9c0648021001a 0x6400a8001035e 0xec064400d805a) (w 0x3405b89f70046 0x640168001035e 0xa1a000c0090a22 0x36181830102be))) (q (q (w 0xbdc209826d012d 0xe0449c40158002 0x6617b83d9028a 0x134400f838b0a41) (w 0x14b42978381019e 0x6417b82770037 0x1e2200cc001002a 0x1344065801f08be)) (q (w 0x219c00586f703b6 0x32400c82610b22 0xbdc20982c1002a 0x2b200ac02f0002) (w 0x59418281050152 0x144402a40198002 0x86004800104be 0xa2011c4d1019d)))) (q (q (q (w 0x5ca013c0a907be 0xacc13b80010566 0x5401080ab0866 0x8a010c05d0002) (w 0x8405640238702 0x1c43654015802a 0x14cc05280990162 0x59400c80270712)) (q (w 0x2140688011013a 0x8c29640118002 0x406880110033 0x8e17988348043) (w 0x1e9402b80330eb1 0x101419285110d36 0xb3426880cf06f6 0x2d417e80231066))) (q (q (w 0x92406480110042 0x5412a825301a2 0x122008c0010012 0x24008825d0a22) (w 0xbc02a40118002 0x3600680aa802b 0xe2c43c81150191 0x219c00f801d08aa)) (q (w 0xb0437b87890196 0x104c005809f010a 0x33c269801b0116 0x6406585910702) (w 0x2540b58309009e 0x4008800d002a 0x104c00a800b0a26 0x2c15980548017))))) (q (q (q (q (w 0x600485110002 0x2603e89e70121 0x2005c47b0001 0x13a4000400d891e) (w 0x5627180008023 0x200cc85f0001 0x2714000401b8f7e 0x862488000803b)) (q (w 0x2011c28d0001 0xdc00040278432 0xae49080008053 0x2016c0590001) (w 0xac1874001842e 0x1c00281788057 0xe943e7802a800b 0x9c0118015003a))) (q (q (w 0x9a003c0290032 0x5449c40198036 0x4403140158022 0x7600388348023) (w 0x1dc44c182f10029 0x1024009801e8047 0x72009c2f100ba 0x1642013c00700da)) (q (w 0x6200dc0530036 0x4e01383e50026 0x21c1cf81990815 0x174056801f0f6e) (w 0x4c00c801105e2 0x8c39480170ca6 0x9c3be801d0036 0xcbc0104013800e)))) (q (q (q (w 0x93410482408033 0x1ca400b8653055e 0x9c003877d12f2 0x2200dc013003a) (w 0x640cc807d0736 0x234093801100ce 0xabc51c80650036 0x1ca400b8653004a)) (q (w 0x6bc00e821d12f2 0x4c013877d0006 0xb2001c0070052 0x160018005000e) (w 0x24c429182550001 0x600280070006 0x3a001c00b1271 0x32000c00106da))) (w 0x4400080150006 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2455115 : (runProg 6 (evenMask 217) (s2455115,get4 s2455115 0) p2455115).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h48 h58 h63 h82 h89 h116 h120 h122 h123 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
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
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2455115 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1197,Z2251,Z3898⟩,⟨(R u7 Z335 7),(R (R Z1469 u25 25) u61 61),(R u121 Z2529 121),Z3982⟩,⟨Z573,(R Z1654 u128 128),Z2880,Z4054⟩,⟨Z866,(R u101 Z1939 101),Z3512,(R Z4140 u48 48)⟩⟩,⟨⟨Z61,Z1326,Z2268,(R Z3926 u48 48)⟩,⟨Z440,Z1512,Z2632,Z4000⟩,⟨(R Z646 u69 69),Z1749,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R Z4072 u48 48)⟩,⟨Z948,(R Z2061 u120 120),Z3591,Z4159⟩⟩,⟨⟨Z158,(R (R Z1390 u89 89) u123 123),(R u126 Z2365 126),Z3947⟩,⟨Z479,Z1553,Z2661,Z4018⟩,⟨(R u71 Z745 71),Z1822,(R (R (R Z3285 u48 48) u62 62) u63 63),Z4094⟩,⟨(R (R Z1022 u82 82) u116 116),Z2156,Z3696,(R (R Z1022 u82 82) u116 116)⟩⟩,⟨⟨Z267,Z1433,Z2430,Z3965⟩,⟨Z509,Z1595,Z2772,Z4036⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),Z3390,Z4116⟩,⟨(R Z1125 u82 82),(R Z2217 u123 123),Z3832,(R Z1125 u82 82)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1209,Z2255,Z3905⟩,⟨(R u71 Z365 71),(R (R Z1495 u89 89) u125 125),(R Z2564 u49 49),Z3987⟩,⟨Z583,(R Z1658 u128 128),Z2884,(R Z4058 u48 48)⟩,⟨Z878,(R u37 (R u7 Z1974 7) 37),Z3531,Z4144⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1338 u82 82) u89 89) u122 122),Z2276,(R Z3932 u120 120)⟩,⟨Z452,Z1531,(R (R Z2644 u116 116) u123 123),Z4005⟩,⟨Z678,Z1754,(R u126 Z3204 126),Z4076⟩,⟨Z961,(R u121 Z2102 121),Z3616,(R Z4166 u63 63)⟩⟩,⟨⟨Z163,Z1421,(R u126 Z2369 126),Z3952⟩,⟨Z484,Z1558,Z2665,Z4023⟩,⟨(R u71 Z751 71),Z1843,Z3322,(R Z4102 u63 63)⟩,⟨Z1034,(R Z2166 u122 122),Z3724,Z1034⟩⟩,⟨⟨(R u7 Z306 7),Z1437,Z2465,Z3969⟩,⟨Z529,Z1603,(R u126 Z2796 126),Z4040⟩,⟨Z803,(R u101 Z1898 101),Z3432,(R Z4125 u120 120)⟩,⟨(R u71 Z1165 71),(R Z2222 u123 123),Z3861,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2260,Z3914⟩,⟨Z386,Z1500,(R (R (R Z2591 u82 82) u116 116) u122 122),Z3991⟩,⟨Z595,(R u101 (R u65 Z1698 65) 101),(R u58 (R u57 Z2948 57) 58),Z4062⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z3566,(R (R Z4149 u48 48) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2313 101),Z3939⟩,⟨Z459,Z1537,Z2652,Z4009⟩,⟨Z690,Z1761,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4085⟩,⟨Z986,Z2117,Z3620,Z986⟩⟩,⟨⟨Z184,Z1425,(R u126 Z2375 126),(R Z3956 u120 120)⟩,⟨Z488,Z1583,(R u101 Z2729 101),(R Z4027 u48 48)⟩,⟨Z770,Z1848,Z3335,(R Z4107 u48 48)⟩,⟨(R Z1072 u69 69),Z2170,Z3784,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z319 71),Z1441,(R Z2484 u128 128),(R Z3973 u48 48)⟩,⟨Z544,(R Z1629 u28 28),(R Z2802 u120 120),Z4044⟩,⟨Z808,(R u37 Z1906 37),Z3437,(R Z4131 u63 63)⟩,⟨(R u71 Z1174 71),Z2227,Z3866,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1232 u120 120),Z2264,Z3922⟩,⟨(R u65 Z418 65),Z1505,(R (R Z2615 u49 49) u59 59),(R Z3995 u120 120)⟩,⟨Z599,Z1727,(R u58 (R u57 Z2955 57) 58),Z4068⟩,⟨Z935,Z2048,Z3577,(R Z4154 u120 120)⟩⟩,⟨⟨Z141,Z1373,Z2329,Z3943⟩,⟨Z473,(R u126 Z1544 126),Z2656,(R Z4013 u120 120)⟩,⟨(R u71 Z736 71),Z1813,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4089 u48 48)⟩,⟨(R Z1017 u82 82),Z2148,Z3652,(R Z1017 u82 82)⟩⟩,⟨⟨Z247,Z1429,Z2411,Z3961⟩,⟨Z497,Z1588,(R u101 Z2742 101),Z4031⟩,⟨Z788,(R Z1870 u116 116),Z3372,Z4111⟩,⟨Z1098,(R Z2195 u59 59),Z3826,Z1098⟩⟩,⟨⟨(R u71 Z328 71),Z1445,(R u121 Z2516 121),Z3977⟩,⟨(R Z569 u28 28),Z1634,Z2847,(R Z4049 u63 63)⟩,⟨(R u65 Z853 65),(R u101 Z1933 101),Z3501,Z4135⟩,⟨Z1191,Z2238,Z3892,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1200,Z2252,Z3900⟩,⟨(R u7 Z341 7),(R (R Z1470 u25 25) u61 61),(R u121 Z2532 121),Z3983⟩,⟨Z574,(R Z1655 u128 128),Z2881,Z4055⟩,⟨Z875,(R u37 (R u7 Z1962 7) 37),Z3514,Z4141⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1335 u82 82) u89 89),Z2269,Z3927⟩,⟨Z441,Z1514,Z2633,Z4001⟩,⟨(R Z647 u69 69),Z1750,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z4073⟩,⟨Z950,(R u121 Z2093 121),Z3613,(R Z4161 u63 63)⟩⟩,⟨⟨Z159,(R (R Z1391 u89 89) u123 123),Z2366,Z3948⟩,⟨Z480,Z1554,Z2662,Z4019⟩,⟨(R u71 Z746 71),Z1825,Z3317,(R Z4096 u120 120)⟩,⟨Z1025,Z2158,Z3708,Z1025⟩⟩,⟨⟨(R Z269 u5 5),Z1434,Z2434,Z3966⟩,⟨Z512,Z1597,(R u126 Z2784 126),Z4037⟩,⟨Z799,(R u101 Z1890 101),Z3397,(R Z4118 u48 48)⟩,⟨Z1151,(R Z2219 u123 123),Z3854,Z1151⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1210,Z2256,Z3906⟩,⟨(R u71 Z366 71),(R (R Z1496 u89 89) u125 125),Z2573,Z3988⟩,⟨Z584,(R u37 (R u1 Z1666 1) 37),Z2885,Z4059⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),Z3540,(R Z4146 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1339 u82 82) u89 89) u122 122),(R u101 Z2304 101),Z3933⟩,⟨Z453,(R u126 Z1533 126),(R Z2646 u123 123),Z4006⟩,⟨Z681,Z1755,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128),(R Z4078 u63 63)⟩,⟨Z964,(R u121 Z2106 121),Z3617,Z964⟩⟩,⟨⟨Z164,Z1422,(R u126 Z2371 126),(R Z3953 u48 48)⟩,⟨Z485,Z1559,Z2666,Z4024⟩,⟨Z758,Z1844,Z3328,Z4103⟩,⟨Z1054,(R Z2167 u122 122),Z3763,Z1054⟩⟩,⟨⟨(R u7 Z315 7),Z1438,Z2470,Z3970⟩,⟨Z535,Z1606,(R u126 Z2797 126),Z4041⟩,⟨Z804,(R u101 Z1899 101),Z3433,Z4126⟩,⟨(R u71 Z1169 71),Z2223,Z3862,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1225,Z2261,Z3916⟩,⟨Z387,Z1501,(R (R Z2592 u82 82) u122 122),(R Z3992 u48 48)⟩,⟨Z596,(R u101 (R u65 Z1703 65) 101),(R u58 (R u57 Z2949 57) 58),(R Z4064 u63 63)⟩,⟨Z926,Z2011,Z3568,(R Z4150 u48 48)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2317 101),Z3940⟩,⟨Z467,(R u126 Z1539 126),Z2653,(R Z4010 u48 48)⟩,⟨Z705,Z1773,(R (R u126 (R Z3210 u122 122) 126) u128 128),Z4086⟩,⟨(R Z992 u28 28),(R Z2139 u41 41),Z3632,(R Z992 u28 28)⟩⟩,⟨⟨Z185,Z1426,Z2377,Z3957⟩,⟨Z490,Z1584,(R u101 Z2732 101),Z4028⟩,⟨Z772,Z1866,Z3339,Z4108⟩,⟨(R Z1073 u69 69),(R (R Z2191 u41 41) u59 59),Z3789,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),Z1442,(R Z2485 u128 128),Z3974⟩,⟨Z545,(R Z1631 u28 28),Z2806,Z4045⟩,⟨Z810,(R u37 Z1908 37),Z3439,Z4132⟩,⟨(R u71 Z1175 71),Z2231,Z3868,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1234 u120 120),Z2265,Z3923⟩,⟨(R u65 Z424 65),Z1506,(R (R Z2616 u49 49) u59 59),Z3996⟩,⟨Z602,Z1728,(R u58 (R u57 Z2956 57) 58),Z4069⟩,⟨Z943,Z2055,Z3578,Z4155⟩⟩,⟨⟨Z155,Z1384,Z2356,Z3944⟩,⟨Z476,(R u126 Z1545 126),Z2657,Z4014⟩,⟨(R u71 Z739 71),Z1814,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4090 u48 48)⟩,⟨(R (R Z1018 u82 82) u116 116),Z2150,Z3658,(R (R Z1018 u82 82) u116 116)⟩⟩,⟨⟨Z261,Z1430,Z2414,Z3962⟩,⟨Z499,Z1589,(R Z2748 u125 125),(R Z4033 u63 63)⟩,⟨Z790,(R u37 Z1873 37),Z3382,(R Z4113 u63 63)⟩,⟨Z1102,(R (R Z2196 u41 41) u59 59),Z3828,Z1102⟩⟩,⟨⟨(R u71 Z330 71),Z1446,(R u121 Z2519 121),(R Z3979 u63 63)⟩,⟨(R Z570 u28 28),Z1635,Z2850,Z4050⟩,⟨(R u65 Z856 65),(R u101 Z1934 101),Z3508,(R Z4136 u120 120)⟩,⟨Z1193,Z2239,Z3895,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1201,Z2253,Z3902⟩,⟨Z360,Z1475,Z2537,Z3984⟩,⟨Z576,(R Z1656 u128 128),Z2882,Z4056⟩,⟨Z876,(R u37 (R u7 Z1971 7) 37),Z3515,Z4142⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1336 u82 82) u89 89) u122 122),Z2271,Z3928⟩,⟨Z443,Z1517,(R (R Z2641 u116 116) u123 123),Z4002⟩,⟨Z652,Z1752,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4074⟩,⟨Z952,(R u121 Z2096 121),Z3614,(R Z4162 u120 120)⟩⟩,⟨⟨Z160,(R Z1392 u123 123),(R u126 Z2367 126),Z3949⟩,⟨Z481,Z1555,Z2663,Z4021⟩,⟨(R u71 Z748 71),Z1836,Z3319,Z4097⟩,⟨Z1028,Z2161,Z3716,Z1028⟩⟩,⟨⟨(R Z297 u69 69),Z1435,Z2462,Z3967⟩,⟨Z522,Z1598,Z2786,Z4038⟩,⟨Z801,(R u101 Z1891 101),Z3401,Z4120⟩,⟨(R u71 Z1158 71),(R Z2220 u123 123),Z3858,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1213,Z2257,Z3908⟩,⟨(R u71 Z368 71),(R (R Z1498 u89 89) u125 125),(R (R Z2588 u116 116) u122 122),Z3989⟩,⟨Z593,(R u37 (R u1 Z1672 1) 37),(R u121 Z2942 121),Z4060⟩,⟨Z919,(R u101 (R u71 Z1997 71) 101),Z3563,(R Z4147 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1341,(R u101 Z2307 101),Z3934⟩,⟨Z454,(R u126 Z1535 126),Z2649,Z4007⟩,⟨Z684,Z1758,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),Z4079⟩,⟨Z966,(R u121 Z2109 121),Z3618,Z966⟩⟩,⟨⟨Z179,Z1423,(R u126 Z2372 126),Z3954⟩,⟨Z486,Z1564,Z2667,Z4025⟩,⟨Z759,Z1845,Z3330,Z4105⟩,⟨Z1067,(R Z2168 u122 122),Z3776,Z1067⟩⟩,⟨⟨(R u7 Z316 7),Z1439,(R Z2482 u128 128),Z3971⟩,⟨Z540,(R Z1627 u28 28),Z2798,Z4042⟩,⟨Z805,(R u101 Z1901 101),Z3434,Z4127⟩,⟨(R u71 Z1171 71),Z2225,Z3863,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1230 u120 120),Z2262,Z3920⟩,⟨(R (R Z410 u25 25) u41 41),Z1502,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3993⟩,⟨Z597,(R u101 (R u65 Z1704 65) 101),(R u58 (R u57 Z2950 57) 58),Z4066⟩,⟨Z930,Z2030,Z3572,(R (R Z4152 u48 48) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1366 u28 28) u59 59),(R u101 Z2320 101),Z3941⟩,⟨Z469,(R u126 Z1541 126),Z2654,Z4011⟩,⟨(R u7 Z710 7),Z1788,Z3257,Z4087⟩,⟨(R Z995 u28 28),Z2145,Z3635,(R Z995 u28 28)⟩⟩,⟨⟨Z187,Z1427,Z2382,(R Z3959 u63 63)⟩,⟨Z493,Z1585,(R u101 Z2736 101),Z4029⟩,⟨Z775,(R Z1867 u116 116),Z3351,Z4109⟩,⟨(R Z1074 u69 69),(R (R Z2193 u41 41) u59 59),Z3791,(R Z1074 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),Z1443,(R Z2486 u128 128),Z3975⟩,⟨Z546,(R Z1632 u28 28),Z2813,(R Z4046 u120 120)⟩,⟨(R u1 Z814 1),(R u37 Z1912 37),Z3452,(R Z4133 u48 48)⟩,⟨Z1182,Z2232,Z3875,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,Z2266,Z3924⟩,⟨(R u65 Z428 65),Z1508,(R (R Z2618 u49 49) u59 59),(R Z3998 u63 63)⟩,⟨Z605,Z1734,Z3052,Z4070⟩,⟨Z945,(R Z2058 u120 120),Z3579,(R Z4157 u63 63)⟩⟩,⟨⟨Z156,(R Z1388 u89 89),(R u126 Z2358 126),Z3945⟩,⟨Z477,(R u126 Z1546 126),Z2658,(R Z4016 u63 63)⟩,⟨(R u71 Z740 71),Z1817,(R (R Z3262 u123 123) u128 128),Z4091⟩,⟨(R (R Z1019 u82 82) u116 116),Z2152,Z3663,(R (R Z1019 u82 82) u116 116)⟩⟩,⟨⟨Z263,Z1431,Z2418,Z3963⟩,⟨Z500,Z1592,Z2753,Z4034⟩,⟨Z791,(R u37 Z1879 37),Z3384,Z4114⟩,⟨Z1106,Z2201,Z3829,Z1106⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1447,(R u121 Z2523 121),Z3980⟩,⟨(R Z571 u28 28),Z1644,(R Z2855 u120 120),Z4052⟩,⟨(R (R Z859 u82 82) u89 89),(R u101 Z1936 101),Z3509,Z4137⟩,⟨Z1194,Z2243,Z3896,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1202,Z2254,Z3904⟩,⟨(R u71 Z362 71),Z1476,Z2541,Z3986⟩,⟨Z577,(R Z1657 u128 128),Z2883,Z4057⟩,⟨Z877,(R u37 (R u7 Z1973 7) 37),Z3528,(R Z4143 u120 120)⟩⟩,⟨⟨(R Z87 u82 82),(R (R Z1337 u89 89) u122 122),Z2274,Z3930⟩,⟨Z451,(R u126 Z1530 126),(R (R Z2642 u116 116) u123 123),Z4004⟩,⟨Z675,Z1753,(R (R (R Z3104 u116 116) u122 122) u128 128),(R Z4075 u120 120)⟩,⟨Z958,(R u121 Z2100 121),Z3615,(R (R Z4164 u63 63) u120 120)⟩⟩,⟨⟨Z161,(R (R Z1393 u89 89) u123 123),Z2368,Z3951⟩,⟨Z482,Z1556,Z2664,Z4022⟩,⟨(R u71 Z749 71),Z1842,Z3321,Z4098⟩,⟨Z1032,(R Z2164 u122 122),Z3722,Z1032⟩⟩,⟨⟨(R Z298 u69 69),Z1436,Z2463,Z3968⟩,⟨Z525,Z1600,(R u126 Z2788 126),Z4039⟩,⟨Z802,(R u101 Z1892 101),Z3403,(R Z4124 u120 120)⟩,⟨(R u71 Z1163 71),(R Z2221 u123 123),Z3860,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,Z2259,Z3910⟩,⟨(R u71 Z369 71),(R (R Z1499 u89 89) u125 125),(R (R (R Z2589 u82 82) u116 116) u122 122),Z3990⟩,⟨Z594,(R u101 (R u65 Z1692 65) 101),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),(R Z4061 u120 120)⟩,⟨Z922,(R u101 (R u71 Z1999 71) 101),Z3564,(R Z4148 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2311 101),(R Z3938 u63 63)⟩,⟨Z458,(R u126 Z1536 126),Z2651,Z4008⟩,⟨Z685,Z1760,(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128),Z4080⟩,⟨Z970,Z2112,Z3619,Z970⟩⟩,⟨⟨Z181,Z1424,(R u126 Z2374 126),Z3955⟩,⟨Z487,Z1565,Z2700,Z4026⟩,⟨Z764,Z1846,Z3333,Z4106⟩,⟨(R Z1070 u69 69),(R Z2169 u122 122),Z3783,(R Z1070 u69 69)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1440,Z2483,Z3972⟩,⟨Z541,(R Z1628 u28 28),(R u126 Z2799 126),(R Z4043 u48 48)⟩,⟨Z807,(R u101 (R Z1904 u69 69) 101),Z3436,(R Z4130 u63 63)⟩,⟨(R u71 Z1172 71),Z2226,Z3864,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1231 u120 120),Z2263,Z3921⟩,⟨(R u65 Z415 65),Z1503,Z2594,Z3994⟩,⟨Z598,Z1712,(R u58 (R u57 Z2954 57) 58),Z4067⟩,⟨Z932,(R Z2033 u48 48),Z3574,Z4153⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1372,(R Z2325 u125 125),Z3942⟩,⟨Z470,(R u126 Z1542 126),Z2655,Z4012⟩,⟨(R u7 Z722 7),Z1799,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4088⟩,⟨(R Z996 u28 28),Z2147,Z3645,(R Z996 u28 28)⟩⟩,⟨⟨Z191,Z1428,Z2409,Z3960⟩,⟨Z496,Z1586,(R u101 Z2738 101),(R Z4030 u120 120)⟩,⟨(R Z780 u48 48),(R Z1868 u116 116),Z3359,(R Z4110 u120 120)⟩,⟨Z1076,(R (R Z2194 u41 41) u59 59),Z3792,Z1076⟩⟩,⟨⟨(R u71 Z327 71),Z1444,(R Z2487 u128 128),(R Z3976 u120 120)⟩,⟨Z547,Z1633,Z2843,Z4047⟩,⟨(R u65 Z849 65),(R u101 Z1932 101),Z3469,Z4134⟩,⟨Z1187,Z2233,Z3881,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1309 u25 25) u28 28),Z2267,(R Z3925 u48 48)⟩,⟨(R u65 Z431 65),Z1511,(R Z2619 u59 59),Z3999⟩,⟨Z609,Z1737,(R (R Z3077 u28 28) u59 59),Z4071⟩,⟨Z947,(R Z2060 u120 120),Z3589,(R Z4158 u120 120)⟩⟩,⟨⟨Z157,(R (R Z1389 u89 89) u123 123),(R u126 Z2361 126),Z3946⟩,⟨Z478,Z1547,Z2660,Z4017⟩,⟨(R u71 Z742 71),Z1818,Z3282,Z4092⟩,⟨(R (R Z1020 u82 82) u116 116),Z2154,Z3665,(R (R Z1020 u82 82) u116 116)⟩⟩,⟨⟨Z264,Z1432,Z2420,Z3964⟩,⟨Z503,Z1594,Z2766,Z4035⟩,⟨Z794,(R u37 Z1880 37),Z3385,Z4115⟩,⟨Z1112,Z2203,Z3830,Z1112⟩⟩,⟨⟨Z334,Z1461,(R u121 Z2525 121),Z3981⟩,⟨(R Z572 u28 28),Z1646,(R Z2856 u120 120),Z4053⟩,⟨Z865,(R u101 Z1937 101),Z3510,(R Z4139 u63 63)⟩,⟨Z1195,Z2250,Z3897,Z1195⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455115 ok2455115)
