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
private def s2455115 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 62126769446957) (lf 119311441764553) (lf 10470088732)) (node (lf 1140957193) (lf 1414164371881812010) (lf 15504007331) (lf 100066832859176)) (node (lf 88520954929301) (lf 869299194305118384) (lf 111225898279995991999184976) (lf 12482895930)) (node (lf 29139809902627) (lf 15906611405) (lf 3457321) (lf 15034138710))) (node (node (lf 78582687194285503361908741) (lf 103916265447573) (lf 136904298930329) (lf 1835143)) (node (lf 1220629) (lf 35738221977629) (lf 131407143526599) (lf 100067101294636)) (node (lf 837756402579759250) (lf 117111747322053) (lf 2040024) (lf 15033958464)) (node (lf 100617059377319) (lf 1008921229322190992) (lf 3391803) (lf 136354877866086))) (node (node (lf 22541666230281) (lf 104465954168982) (lf 14832853149) (lf 13087473688)) (node (lf 117108525703317) (lf 1564735) (lf 66527500738633) (lf 102266661453876)) (node (lf 12819095707) (lf 40136939708425) (lf 211114890559600) (lf 15436636262)) (node (lf 101166882300040) (lf 121510599237781) (lf 3342673) (lf 101166882300040))) (node (node (lf 42334217805837) (lf 136902151184565) (lf 8265145767599913156766) (lf 105563585773596)) (node (lf 47832446984211) (lf 140200551866527) (lf 59930162339885) (lf 12214362166)) (node (lf 88521223381137) (lf 12175328519692063703106) (lf 3326223) (lf 14362001487)) (node (lf 1062946280693907596) (lf 999917878962176198) (lf 3539313) (lf 1062946280693907596)))) (node (node (node (lf 1597573) (lf 97318524526761) (lf 136904298930391) (lf 12214255623)) (node (lf 10805715081) (lf 104466222637226) (lf 13134568226422339960868) (lf 109962437656616)) (node (lf 88520954912905) (lf 869298094524989600) (lf 111225898279995991730552880) (lf 15033909306)) (node (lf 29139809902597) (lf 909391) (lf 3457325) (lf 136353804124246))) (node (node (lf 73735) (lf 12349513876) (lf 1794139) (lf 1106032)) (node (lf 29139004497941) (lf 103916399665325) (lf 127008761233574) (lf 109962706092076)) (node (lf 85837127663781805736230924) (lf 125907571875973) (lf 15906611389) (lf 136352327729216)) (node (lf 127005875364007) (lf 14698602707) (lf 3440961) (lf 17047683192))) (node (node (lf 79791760533807327459983364) (lf 106115288719541) (lf 15101305037) (lf 117657945423896)) (node (lf 117108525670533) (lf 35738356211759) (lf 66528037642281) (lf 12080242740)) (node (lf 14966841503) (lf 99135754527527676485877768) (lf 3252619) (lf 2080963)) (node (lf 32438747488291) (lf 990910679573217428) (lf 3539287) (lf 32438747488291))) (node (node (lf 647185) (lf 106115288604825) (lf 123710025212065) (lf 10469629980)) (node (lf 118209782161559) (lf 9371810785588751483038) (lf 15906676941) (lf 13893025846)) (node (lf 123708011454617) (lf 1794243) (lf 3375385) (lf 1695856)) (node (lf 16040468655) (lf 999917328870719638) (lf 3449251) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 123709622493385) (lf 1597575)) (node (lf 7674638256168252833928) (lf 1548349) (lf 15369781444) (lf 117659019165736)) (node (lf 7969822190145161576596) (lf 1630403) (lf 991333) (lf 136351925076026)) (node (lf 56628003282983) (lf 1958095) (lf 3424565) (lf 1835120))) (node (node (lf 1122439) (lf 170428463505430) (lf 14967070931) (lf 85772107743256)) (node (lf 46732801187861) (lf 106115557138605) (lf 66528037642343) (lf 117659287601196)) (node (lf 103914654638229) (lf 8412634141899923931268) (lf 15839494332) (lf 14227767363)) (node (lf 57727112224777) (lf 1744981) (lf 3547567) (lf 57727112224777))) (node (node (lf 92919001391241) (lf 106115288719529) (lf 14832738461) (lf 10201464856)) (node (lf 7822122132367603810436) (lf 140200686117051) (lf 16040960235) (lf 15033860148)) (node (lf 35736342732825) (lf 110514274869385) (lf 3482023) (lf 15034024008)) (node (lf 1053937981860438178) (lf 1761367) (lf 3359079) (lf 1053937981860438178))) (node (node (lf 1187975) (lf 7084382990303170461848) (lf 1013431976714764448) (lf 15033663516)) (node (lf 7896026205551489900678) (lf 11806492703664705601568) (lf 1067481769849749676) (lf 125356540198966)) (node (lf 8265006124671624773776) (lf 5436448837) (lf 3490073) (lf 2080975)) (node (lf 16040452263) (lf 48934106603545) (lf 3187075) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 864788446912544912) (lf 119311307448473) (lf 14228185172)) (node (lf 10403094675) (lf 33539064504365) (lf 1612349146718330950) (lf 11275206696)) (node (lf 1269787) (lf 46734143692805) (lf 827445) (lf 12885549120)) (node (lf 56628540203047) (lf 123709085556937) (lf 3473719) (lf 15301738596))) (node (node (lf 1122313) (lf 105015777091735) (lf 1810525) (lf 100065759117336)) (node (lf 117108525670547) (lf 12685058221) (lf 66527500754985) (lf 11543642156)) (node (lf 10805829783) (lf 7896134315035445444742) (lf 17114710206) (lf 1835075)) (node (lf 828759099802173576) (lf 121510330785989) (lf 3375433) (lf 828759099802173576))) (node (node (lf 1155085) (lf 136901614297257) (lf 140202833862875) (lf 94568469331996)) (node (lf 47830433718291) (lf 140200686117039) (lf 16040943787) (lf 136351522422836)) (node (lf 123705863954589) (lf 972891882211803272) (lf 3178765) (lf 136352864600136)) (node (lf 90673421238059478307651620) (lf 12617996333166656798742) (lf 3375473) (lf 90673421238059478307651620))) (node (node (lf 1433735) (lf 9150449853405433495704) (lf 15504023779) (lf 136349911810076)) (node (lf 10330573015638421454868) (lf 106115691421873) (lf 140203773485231) (lf 17047142454)) (node (lf 15235080355) (lf 14832771277) (lf 3227943) (lf 126458065109076)) (node (lf 62126769446959) (lf 48933972287513) (lf 3342721) (lf 62126769446959))))) (node (node (node (node (lf 1106053) (lf 62126769446953) (lf 136903762043093) (lf 11275395112)) (node (lf 5435957257) (lf 1414164371881811994) (lf 15772442787) (lf 102265856147496)) (node (lf 84122774184073) (lf 869299194305118368) (lf 111225898279995991999184944) (lf 13893058618)) (node (lf 29140078370853) (lf 663631) (lf 3506473) (lf 125358687682646))) (node (node (lf 10000343173) (lf 103366442524820) (lf 136903761928345) (lf 15301640199)) (node (lf 15944596496403) (lf 35738221912093) (lf 131407143526567) (lf 102266124582956)) (node (lf 981871590655615122) (lf 125907840344261) (lf 2039992) (lf 125357211287616)) (node (lf 127005338443943) (lf 14430150867) (lf 3350935) (lf 17047535718))) (node (node (lf 40133852274697) (lf 101167352037526) (lf 123709890928845) (lf 109961363914776)) (node (lf 99516071190661) (lf 35738356244535) (lf 66527500738601) (lf 105565196386356)) (node (lf 14966579355) (lf 44535120453641) (lf 3162371) (lf 1597552)) (node (lf 32438747504683) (lf 119311307415701) (lf 3391829) (lf 32438747504683))) (node (node (lf 9887797112474236461060) (lf 101716973658265) (lf 9371950412022486253726) (lf 10469531676)) (node (lf 47832447049751) (lf 140200551833775) (lf 15906726117) (lf 13087719478)) (node (lf 123705863938193) (lf 1679555) (lf 3490065) (lf 1835087)) (node (lf 91277957943850287122169894) (lf 999917878962176150) (lf 3252619) (lf 91277957943850287122169894)))) (node (node (node (lf 1204359) (lf 106114751783085) (lf 123709622509721) (lf 12214919222)) (node (lf 11879456905) (lf 104466222637210) (lf 130307497681093) (lf 11274936360)) (node (lf 101715631349909) (lf 565315) (lf 111225898279994892218925104) (lf 125356808634426)) (node (lf 1368103) (lf 1712335) (lf 3457327) (lf 17047404630))) (node (node (lf 188423) (lf 12617949332) (lf 14967087323) (lf 16643981319)) (node (lf 46731190542357) (lf 12685107381) (lf 1071983720075411622) (lf 11543371820)) (node (lf 103914654638235) (lf 125908377247941) (lf 1933532) (lf 17047224384)) (node (lf 6715398561535624495238) (lf 14430134419) (lf 3473729) (lf 6715398561535624495238))) (node (node (lf 79791760605864921497911300) (lf 101717107974313) (lf 15101304989) (lf 15033630744)) (node (lf 117110136348821) (lf 35738356211743) (lf 62129453998121) (lf 13893009460)) (node (lf 1318945) (lf 99135754527527676485861384) (lf 3350935) (lf 13422420040)) (node (lf 102815948431523) (lf 972894631594852500) (lf 3514795) (lf 102815948431523))) (node (node (lf 647199) (lf 136902151184553) (lf 123710025113761) (lf 13892812828)) (node (lf 118209782145171) (lf 1581121) (lf 15906676909) (lf 116560447045686)) (node (lf 123708011454609) (lf 1925315) (lf 3408153) (lf 16643981391)) (node (lf 12819226795) (lf 1777753) (lf 3473785) (lf 12819226795)))) (node (node (node (lf 1597603) (lf 106114751733905) (lf 136904298930389) (lf 13422878792)) (node (lf 1204243) (lf 35738222026805) (lf 129757741859012) (lf 15033761832)) (node (lf 7969822186296669536392) (lf 1728707) (lf 991317) (lf 17047175226)) (node (lf 56628540153895) (lf 1712209) (lf 3473717) (lf 16644833400))) (node (node (lf 1237127) (lf 170427993604118) (lf 14967070875) (lf 92369177608216)) (node (lf 86321931657363) (lf 12953559221) (lf 62129454243913) (lf 15033794604)) (node (lf 1302559) (lf 56630687899719) (lf 15839494332) (lf 14228676692)) (node (lf 10920940892388331929636) (lf 12544200349672429617172) (lf 3178821) (lf 10920940892388331929636))) (node (node (lf 110511187435657) (lf 106115288719513) (lf 8265136760400524181660) (lf 136349643374616)) (node (lf 7822230218758660702340) (lf 106115691372719) (lf 15906726115) (lf 125356405981236)) (node (lf 35736342732817) (lf 7969930299079227113608) (lf 3547567) (lf 125357748158536)) (node (lf 1053944579064430763) (lf 1540282755513507910) (lf 3457383) (lf 1053944579064430763))) (node (node (lf 1302673) (lf 9150449853405433594024) (lf 1013431976714698912) (lf 125354795368476)) (node (lf 7896026205551422750854) (lf 11806492703664705503264) (lf 1957999) (lf 126456051843126)) (node (lf 8265006124671490523280) (lf 7315529805) (lf 3522841) (lf 117661971955796)) (node (lf 16040583343) (lf 66526426882121) (lf 3219847) (lf 16040583343)))) (node (node (node (lf 4630618117) (lf 864788446778294416) (lf 136903762026649) (lf 14362001415)) (node (lf 10403111059) (lf 33539064504349) (lf 1612349146718330918) (lf 136350717116456)) (node (lf 32437673631771) (lf 55530236715013) (lf 696373) (lf 13893107776)) (node (lf 88859811120685952352403462) (lf 123709085524113) (lf 3506487) (lf 136354743648356))) (node (node (lf 22541666164741) (lf 105015642742935) (lf 123709890978005) (lf 102264782405656)) (node (lf 117110136283283) (lf 12685058205) (lf 57731273269289) (lf 136350985551916)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 17114579134) (lf 1835203)) (node (lf 101166882300070) (lf 121510330785941) (lf 3490121) (lf 101166882300070))) (node (node (lf 24740957921293) (lf 136901614297241) (lf 140202833862871) (lf 98966515908636)) (node (lf 30238650343447) (lf 140200686117023) (lf 1071986469458690218) (lf 17047126068)) (node (lf 106113677910169) (lf 647245) (lf 3162383) (lf 17047289928)) (node (lf 90673421238059478307602444) (lf 1540282755446259734) (lf 3441009) (lf 90673421238059478307602444))) (node (node (lf 1433759) (lf 9150449853405299277976) (lf 15772459235) (lf 17046929436)) (node (lf 10330573011789929414664) (lf 106115691421857) (lf 140203773452463) (lf 105565599039546)) (node (lf 15235113123) (lf 15906513101) (lf 3375401) (lf 14227996756)) (node (lf 35737416605737) (lf 66526426865689) (lf 10200743943) (lf 35737416605737))))) (node (node (node (node (lf 1204357) (lf 62125695639569) (lf 119311441764505) (lf 11543830572)) (node (lf 82209907429036952849055752) (lf 105016045559979) (lf 8634112179769926238370) (lf 105564391079976)) (node (lf 119307280507029) (lf 869299194305052832) (lf 111225344864161882050265136) (lf 116560715481146)) (node (lf 24741763391493) (lf 647239) (lf 3522857) (lf 126458199326806))) (node (node (lf 13221666949) (lf 12617973941) (lf 8265118743802991411352) (lf 15301927012)) (node (lf 29138736029715) (lf 33538661785629) (lf 130857387704518) (lf 105564659515436)) (node (lf 1286173) (lf 125908377215173) (lf 16711876792) (lf 126456722931776)) (node (lf 127005875314855) (lf 14698586323) (lf 3375425) (lf 16643981424))) (node (node (lf 40134926016521) (lf 855785096552431766) (lf 15101305045) (lf 10201194520)) (node (lf 117108257235077) (lf 35738356244527) (lf 57731139051561) (lf 13087703092)) (node (lf 12819095703) (lf 48933703852041) (lf 3195139) (lf 16643981379)) (node (lf 32438613270563) (lf 121510330671253) (lf 3359063) (lf 32438613270563))) (node (node (lf 918828892453732493) (lf 136901614280873) (lf 123710025212121) (lf 13087506460)) (node (lf 100615582834835) (lf 140200551833759) (lf 130307900350637) (lf 109963377180726)) (node (lf 106113677861009) (lf 1794253) (lf 3358995) (lf 15301640271)) (node (lf 11879702699) (lf 972895731106496662) (lf 3375481) (lf 11879702699)))) (node (node (node (lf 1335431) (lf 106114751783081) (lf 136903762043081) (lf 12483354682)) (node (lf 11879587985) (lf 103366643761306) (lf 129757741859012) (lf 13892911144)) (node (lf 6789122479188201341064) (lf 581699) (lf 1859795) (lf 126456320278586)) (node (lf 30239321546787) (lf 1695943) (lf 3375413) (lf 15302656100))) (node (node (lf 319495) (lf 1499191) (lf 14832853203) (lf 16644104312)) (node (lf 29138736029701) (lf 12685107373) (lf 66527500755045) (lf 13892943916)) (node (lf 103914386186389) (lf 125908377182341) (lf 1933500) (lf 13422362691)) (node (lf 8486285992611741450374) (lf 14698569875) (lf 3506497) (lf 8486285992611741450374))) (node (node (lf 92918464454789) (lf 101717107974297) (lf 14832804045) (lf 125354526933016)) (node (lf 117110136283269) (lf 34638576148527) (lf 66527500509225) (lf 116560312827956)) (node (lf 18144022470681) (lf 114912455614661) (lf 3391749) (lf 116561655005256)) (node (lf 129205167022243) (lf 990909030104334484) (lf 3391845) (lf 129205167022243))) (node (node (lf 647215) (lf 136902151184537) (lf 1013431976714764496) (lf 116558702215196)) (node (lf 6715326495144419672198) (lf 11806208975238779502624) (lf 130307497500845) (lf 117659958689846)) (node (lf 7084274890716363292816) (lf 1925339) (lf 3424537) (lf 16644694136)) (node (lf 16040452267) (lf 48934106603593) (lf 3506553) (lf 16040452267)))) (node (node (node (lf 873787397950718084) (lf 864788446912544936) (lf 123709622493337) (lf 1695879)) (node (lf 1234000593027235859) (lf 35738222026797) (lf 15839568068) (lf 125355600674856)) (node (lf 7969822190145161576584) (lf 1859779) (lf 991285) (lf 13087801408)) (node (lf 56628003266595) (lf 62127843385361) (lf 3359031) (lf 2080992))) (node (node (lf 1368199) (lf 1396149973036613654) (lf 14698569883) (lf 94568200896536)) (node (lf 99516071190675) (lf 12953559213) (lf 62129454243881) (lf 125355869110316)) (node (lf 2214846487) (lf 98531217785703672605851654) (lf 140203773386943) (lf 14362001475)) (node (lf 10920940892388331929608) (lf 119311307530437) (lf 3227973) (lf 10920940892388331929608))) (node (node (lf 110512261243017) (lf 136902151184567) (lf 1826911) (lf 17046896664)) (node (lf 1237015) (lf 106115691372703) (lf 15906726059) (lf 126455917625396)) (node (lf 35736342700049) (lf 936859236700815496) (lf 3178761) (lf 126457259802696)) (node (lf 1053944578930204834) (lf 1540282755513507862) (lf 3506535) (lf 1053944578930204834))) (node (node (lf 1433745) (lf 9150449853405433594008) (lf 1013431976446263456) (lf 126454307012636)) (node (lf 1253401) (lf 11806492703664571285536) (lf 62129856897071) (lf 12214730806)) (node (lf 2617548835) (lf 5167947789) (lf 3391773) (lf 15034122324)) (node (lf 1450033) (lf 48934106505241) (lf 3416479) (lf 1450033)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 136904298930377) (lf 14362402902)) (node (lf 14161207443) (lf 33539064438813) (lf 1612345848116068390) (lf 17047027752)) (node (lf 32437539397651) (lf 97926090784102505085681668) (lf 2039929) (lf 116561118134336)) (node (lf 100616656707747) (lf 1008921229322191048) (lf 3522871) (lf 17047519332))) (node (node (lf 40133852209157) (lf 855785096552431766) (lf 15101305051) (lf 105563317338136)) (node (lf 86321931657349) (lf 12684992669) (lf 66528037642341) (lf 17047060524)) (node (lf 14966595743) (lf 8486466157489704943750) (lf 140203706269886) (lf 15301640259)) (node (lf 96768366002312) (lf 117112149942421) (lf 3195211) (lf 96768366002312))) (node (node (lf 42334217707533) (lf 106115288703145) (lf 140202833862815) (lf 100066027552796)) (node (lf 47830836387863) (lf 140200551866551) (lf 1941613) (lf 102266795671606)) (node (lf 123705863954585) (lf 745551) (lf 3211535) (lf 14227767375)) (node (lf 130304007577771) (lf 122610110881991) (lf 3457393) (lf 130304007577771))) (node (node (lf 927837191354318982) (lf 1531963) (lf 15369789603) (lf 94569274638376)) (node (lf 10330573015638421454856) (lf 106115557171361) (lf 1076488969238724782) (lf 13087752250)) (node (lf 124256223805603) (lf 14832738501) (lf 3408169) (lf 136353669906516)) (node (lf 26941055115281) (lf 66526426767385) (lf 10201653272) (lf 26941055115281))))) (node (node (node (node (lf 1335429) (lf 62126769446929) (lf 123709622509769) (lf 12080701492)) (node (lf 10805715085) (lf 105016045559963) (lf 1876069) (lf 13087604776)) (node (lf 88520954929289) (lf 869299194036617376) (lf 111225898279995991998988336) (lf 117660227125306)) (node (lf 55528357437477) (lf 778319) (lf 3391789) (lf 14362214486))) (node (node (lf 882786900221427845) (lf 103366442524820) (lf 9150593986187843141784) (lf 15436144742)) (node (lf 15944596496389) (lf 12953559227) (lf 130857387704486) (lf 13087637548)) (node (lf 85837127663781805736280084) (lf 117111478853765) (lf 16711876792) (lf 12885819456)) (node (lf 127005875298467) (lf 14295916691) (lf 3408193) (lf 2080880))) (node (node (lf 40134926082057) (lf 104465886920854) (lf 123709890928797) (lf 116558433779736)) (node (lf 117110136316053) (lf 35738356244511) (lf 66528037642313) (lf 109963242962996)) (node (lf 14966579351) (lf 99135754527523827993837576) (lf 3227907) (lf 16644595832)) (node (lf 58827831877675) (lf 990910679573217476) (lf 3490135) (lf 58827831877675))) (node (node (lf 918828892453707908) (lf 136901614280857) (lf 123710025212113) (lf 109961632350236)) (node (lf 100615985504407) (lf 7084410014100092207262) (lf 15906726061) (lf 12214460470)) (node (lf 123705863905425) (lf 1925325) (lf 3391763) (lf 917583)) (node (lf 12819243183) (lf 999917878962077846) (lf 3424633) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 136903762043033) (lf 12886007872)) (node (lf 14027071633) (lf 104466155389082) (lf 15839568098) (lf 116559507521576)) (node (lf 7969714099905612644488) (lf 1614019) (lf 1851602) (lf 12483166266)) (node (lf 30239724216359) (lf 1827023) (lf 3391797) (lf 15436873830))) (node (node (lf 581639) (lf 170428463505446) (lf 14832853147) (lf 2080903)) (node (lf 46731190509573) (lf 12685107357) (lf 57731273498665) (lf 116559775957036)) (node (lf 121506572230805) (lf 7822338331541218279556) (lf 1802428) (lf 13423370312)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3522881) (lf 1384489))) (node (node (lf 92919001325701) (lf 136901614297269) (lf 14832803997) (lf 126454038577176)) (node (lf 6641530511650192507012) (lf 34638576148511) (lf 1925227) (lf 117659824472116)) (node (lf 35736342749209) (lf 119310502125765) (lf 3449251) (lf 117661166649416)) (node (lf 837765199746654370) (lf 990910679573102740) (lf 3539301) (lf 837765199746654370))) (node (node (lf 9961593105864873607174) (lf 136901614182553) (lf 8302034753247350751392) (lf 117658213859356)) (node (lf 7895918115861830975622) (lf 11806492703664705601584) (lf 15906480301) (lf 15033876534)) (node (lf 8265006124671624773784) (lf 1053962173398220994) (lf 3473689) (lf 2080847)) (node (lf 12819226791) (lf 66526426882133) (lf 3539321) (lf 12819226791)))) (node (node (node (lf 872488965) (lf 797232803100295312) (lf 136903762026697) (lf 14227767303)) (node (lf 10134659219) (lf 35738222026781) (lf 1892455) (lf 126455112319016)) (node (lf 7969822190145161560200) (lf 1613893) (lf 827477) (lf 109964048269376)) (node (lf 56628540137507) (lf 12396576851988690042896) (lf 3408183) (lf 126459138850916))) (node (node (lf 1630343) (lf 105015777091751) (lf 999920078253867162) (lf 98966247473176)) (node (lf 117108257235091) (lf 12953559197) (lf 66527500755017) (lf 126455380754476)) (node (lf 4228112407) (lf 127008023060679) (lf 17114710238) (lf 14362894422)) (node (lf 10920940892388331913224) (lf 119311307530389) (lf 3227975) (lf 10920940892388331913224))) (node (node (lf 7379454317793297612932) (lf 101717107875993) (lf 123710025195735) (lf 92369446043676)) (node (lf 30238247673875) (lf 140200686117047) (lf 16040943843) (lf 12080513076)) (node (lf 10625473221738958618640) (lf 972888033719779464) (lf 3326217) (lf 13422690376)) (node (lf 1417261) (lf 1540279456911376406) (lf 3539303) (lf 1417261))) (node (node (lf 1302663) (lf 9150418326558640242840) (lf 1013430876934635680) (lf 10469900316)) (node (lf 18143619768341) (lf 106115691421881) (lf 140203773485287) (lf 136351656640566)) (node (lf 11476983971) (lf 14027432133) (lf 3178785) (lf 125358553464916)) (node (lf 35737416622121) (lf 66526426882073) (lf 3383707) (lf 35737416622121)))) (node (node (node (lf 4630814725) (lf 1387141674136010772) (lf 123709622395033) (lf 1835015)) (node (lf 14161240211) (lf 35738221977645) (lf 13208364209916567142438) (lf 98967589650476)) (node (lf 50031738724379) (lf 97926681115943859833552900) (lf 1693423836756508760) (lf 117660629778496)) (node (lf 127004935774371) (lf 941365585509941392) (lf 3359035) (lf 15435956326))) (node (node (lf 40134925950981) (lf 104465954168998) (lf 14832853205) (lf 10201096216)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 62129454227497) (lf 100067638165556)) (node (lf 10671579287) (lf 1646665) (lf 70926621089857) (lf 15302418532)) (node (lf 101166412513416) (lf 121510599237829) (lf 3244363) (lf 101166412513416))) (node (node (lf 24740957888517) (lf 106115288703129) (lf 140202699612375) (lf 102265050841116)) (node (lf 47832447000599) (lf 140200551866543) (lf 62129722662957) (lf 105565330604086)) (node (lf 123708011454623) (lf 876623) (lf 3244303) (lf 14228774996)) (node (lf 130303739125901) (lf 122610110881943) (lf 3482023) (lf 130303739125901))) (node (node (lf 1187857) (lf 34638576050203) (lf 15772475619) (lf 98967321215016)) (node (lf 10330573015638421438472) (lf 106115557105825) (lf 1144045712696787118) (lf 109963645616186)) (node (lf 24741763391523) (lf 15906480325) (lf 3424553) (lf 17047388244)) (node (lf 62125695672361) (lf 123709622509781) (lf 10469212167) (lf 62125695672361))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b625e84ad0f3d 0x12b43cb84b10f31 0x1eae19283c6895b 0x1eb63c083f30ea1) (w 0x1ebe0cc84f50935 0x1f23d8c2630449 0x163a3d9c16302b2 0x153c2c8458f8bea)) (q (w 0x1646159852c8a9f 0x16fa3dac4450a55 0x41b085470bc6 0x1cc03a82e68b7f) (w 0x10f4224836e8f6f 0x170e2fa85c28f73 0x1eee16b82dd057d 0x1ef621f844d06dd))) (q (q (w 0xfa22d7c5530b5d 0x15242a347bf8752 0x17cc2ae45478002 0x1516000806f0a8a) (w 0x179c2a4c5e90b51 0x16523e1c2f10f83 0x1f1e2d287c58bee 0x7ec0c982ed045e)) (q (w 0x1f2e2fb85d08f93 0x143a3e6c2650a45 0x93c29147cf875a 0x1f4e20d85248fa3) (w 0x152c2b047d584b6 0x32c115454b80de 0x156c2f885548ac3 0xf22025c06f0096)))) (q (q (q (w 0xf822aac0b7074e 0xfdc3a747d78746 0x1f6e0c9849a8fb3 0x523eec3a307c5) (w 0xbd23efc0bb019a 0x26c07647e182a2 0x11e425347e3827e 0x124c1dc850e8fcb)) (q (w 0x179a3f3c7bd08f6 0x154c2ce47e98bd2 0x1fae1d183e48b3b 0xf223f6c2670fa5) (w 0x113c29747ef888a 0x1fce20987ee8fe3 0x14b429784e70f79 0x1fde22383c88feb))) (q (q (w 0x8fc121814501dd 0x15742f985bc8ff3 0x15a21b0c06f06c2 0x3e42aec5950bee) (w 0x16f62fb85d88b2b 0x48a2f9c4030a49 0x120c28741438286 0x1ff623e84908ff7)) (q (w 0x1f223ffc7c50af5 0x93c29247c98586 0x200e13181be9003 0x201620f81690229) (w 0x1bf637e860d0029 0x1f2403c0b70029 0x52404c6190ebe 0xc8c24947338e66))))) (q (q (q (q (w 0x87c2c785a68647 0x2036275852c9017 0xf2a2c3c5f50b0d 0x201e286847d100e) (w 0x1732407c3a50791 0x83403e45cd8bea 0xc944038490841b 0x16262ef8588900f)) (q (w 0x164a408c4230a4d 0xb4c11e48138aa2 0x205e09d807c902b 0x68440a41e783ce) (w 0x20661928490902b 0xbb240dc7c105e9 0x146c3bb481d8586 0x14aa410c519103f))) (q (q (w 0x1084293482389d6 0x209e15c8224904b 0xdf61bf837d0a55 0x5b2414c2e50481) (w 0x20ae2368477027a 0x123a2bac5f50ae9 0xae4115482d89d6 0x20c628b86d2905f)) (q (w 0x1df2419c8210d9a 0x1f241ac6d90a36 0x16f42e848378342 0xb6416d807c8b7b) (w 0x20e629f87908ba3 0x14ba3fac7f50cb1 0x20f6227883b856e 0xf2241fc39908ed)))) (q (q (q (w 0xb7412048418a1a 0x2116157852e9087 0x1f2423c45b0a75 0x2072424c2df05c2) (w 0x11f4247481d8526 0x5bc03981729097 0x5ce0a0812082df 0x213604681e900f9)) (q (w 0x14e2427c2d70a75 0x14fc33b485185b2 0x215606283ca90a7 0xf8242bc4791031) (w 0x123a42cc4570752 0x217623c885b89c6 0x19da42fc32d0921 0x143a430c667098e))) (q (q (w 0x219623c88638746 0xfcc31888070ccd 0xfac432866f07ee 0x144c33685110ce6) (w 0x2182403c6010cca 0x14443398491064a 0x19c2430c5130cda 0xacc2974865888a)) (q (w 0x21a629f866110cf 0x1242435c6770f7a 0x138c435486d88f2 0x2184403851f091e) (w 0x145432d866b0cca 0x19cc23c85130cda 0xe941e648078a22 0x13a41b787bd10c3)))))) (q (q (q (q (q (w 0xcb4066849309c6 0x19ac3328479100e 0x144433985150cb6 0x147a403c5130cda) (w 0xf1c1f5886990d2 0xdbc3de84b1074a 0x199427184e90cee 0x19cc28a865b0cd6)) (q (w 0x19d4289866d0a22 0x1f7c1e647bd900e 0x124c286847d0fce 0x19ac33286010f7a) (w 0x144433985150cb6 0x18c23dec5130cda 0xfac1fe83c9018e 0x144c33685150cb6))) (q (q (w 0x144c432866c8fbf 0xe943ef88688fcf 0x14ac271867706de 0xcac33384b70fce) (w 0x19ac33287bd064a 0x144433985150cb6 0x201c33a85130cda 0x84c13483068f7b)) (q (w 0x17dc2e247df82ca 0x111420983ce8b8b 0x201e21f88608fcf 0x12be25781930365) (w 0x2186015802d0465 0x147a432c193045d 0x3a4121486987fa 0x21be23c848e90d7)))) (q (q (q (w 0x1242438c5490ad9 0x1ee429548738652 0x172c2b847b988f6 0x147c07c85ed0ae3) (w 0x63c166822e8bdb 0x21de14a82ee90eb 0x8fa43cc185036d 0x13bc299487b833a)) (q (w 0x41e08381b890fb 0x1caa43fc53f0f4d 0x96c41248818586 0xfe402380fe9107) (w 0x221e20e8520910b 0x1492444c3170765 0x3a4120488b881e 0x223e2108794911b))) (q (q (w 0x15ba448c4230a41 0x3fc2b7c5810bbe 0x224e1018047036e 0x89244ac15105e1) (w 0xa5c44a48978566 0x15262a4857e912b 0x89244cc3eb0a41 0x17a42bf489b84ba)) (q (w 0x227613085228aff 0x74a44fc81b0a3d 0x1f343d441e583ca 0x228e29f889e9143) (w 0x14822a8c5510b01 0x32c11348a5881a 0x106c29048a78576 0x22a611085248837))))) (q (q (q (q (w 0x15ca451c2011145 0x14843d445538aa6 0x15b62f4856c8ae7 0x1f2455c2b10449) (w 0x8c2105c2110416 0x6743fc48ad81be 0x16064098580915f 0x204e06d80d70a89)) (q (w 0xb0c17687c71159 0x22ce0fd889e9163 0x90c12081ef102d 0x22d621f8436902f) (w 0x22de1d184010791 0x902293c2610a4d 0xaa411548b9849e 0x22b43e382f08553))) (q (q (w 0x22f613282229177 0x16e240ac2511029 0x143a2dcc3d30b8a 0x17a42ed48bf8902) (w 0x178c2da45e78bce 0x17c42a180008b6b 0x150e0e5817c8003 0x1f22f4c4d903a1)) (q (w 0x13ec25348c18c1a 0xb9403e41a38346 0x84c10648c385c6 0xb54169807c841b) (w 0x10b421583e08427 0x12c42638754918b 0x8fc0738836918f 0x10bc14548378482)))) (q (q (q (w 0x232e1bc83a09193 0x201601980311009 0x23361c7838b08e9 0x15da467c4f70a71) (w 0x15de037855b0be2 0x2302468c4d10a71 0xd411e48c18e06 0xd412348d38066)) (q (w 0x10ac29d48d58066 0x236623e817c91af 0x167a046c08d03cd 0x3541f241e78bee) (w 0x130c26487988b3f 0x236e06f83d48987 0x1f246ec45b08e1 0xcc3f148df8736))) (q (q (w 0x17a60f685e88fc7 0xcea02bc03100ad 0xc4419c433b8622 0xcf6188833c8673) (w 0x118a230c38f08c1 0xc542424463871e 0x13fe1c884fe890b 0xeba198c30f0661)) (q (w 0xd40d543af8626 0x13f61c884fc8357 0x3c20d6c0350359 0xcc07640f18066) (w 0x3ce01980f281db 0xe72077c03301dd 0xe2c1d0439d8716 0xe7e1c5839e8743))))))) (q (q (q (q (q (q (w 0x2132197c30f065d 0xe2c465484d8722 0xe5e1c183968717 0x12219ac02f0669) (w 0xc2c18e40498052 0xc7e185831e863b 0x200a016c02d0335 0xe9445a405580aa)) (q (w 0x1ee618a87b88337 0x12a401c3f111b5 0xa543e440298052 0x1f2633287f48097) (w 0x204a3fac4cb1125 0x95c41b48138056 0x862a68020906f 0x1ba2a6c55f00dd))) (q (q (w 0x158c042406f8ab6 0x156e2b38094810b 0x78a04ac5650129 0x17dc04a41e38b16) (w 0x157e2ef85d2812b 0x78a2b1c5df0bb9 0x172c2dd41e38bbe 0x159e2e585c68acb)) (q (w 0x1682042c5cb0109 0x17d4010458b8bea 0x156e2fa855a8043 0x1ba2c2c5b10b09) (w 0x178c2db406f8be2 0x15e62f185788b43 0x522abc5a30aad 0xc3c00a4315862a)))) (q (q (q (w 0xd8e1b18014861f 0x52189c3130029 0xc4400a436b86d6 0xda61b480148623) (w 0x522d1c72f0029 0x1a1c00a45b18d4e 0x16ee3a480148b6f 0x522e3c73f0029)) (q (w 0x1d0400a45cb8cca 0x177639b80148ba7 0x522efc6c50029 0x1b8c00a45e38e2a) (w 0x17d63a380148be3 0x522fbc6410029 0x1d0c00a46418e76 0x46008836e802b))) (q (q (w 0xdba004c00906dd 0x18441b740138026 0xe14186833486df 0xcd61c6833a861b) (w 0xcf219cc38d0671 0xdc188433b871a 0xcf630a836e8623 0x16c21b7c6130b45)) (q (w 0x180c2db438d8c0a 0x16c631785ba8b47 0x172a2dbc6250b8d 0x189c2e945bb8c02) (w 0x172e30e85dc8b8f 0x177a2e9c6190e65 0x183c2f145dd8c0e 0x178e30585f08bbf))))) (q (q (q (q (w 0x17da2f8c62d0be9 0x188432045f58bfa 0x5631480148bef 0xf322fec66b0f91) (w 0x442e94601861e 0xe041bf83cc8c23 0xa3e16e828e8c2b 0x1d4230cc47b0a1d)) (q (w 0x1922320c64b07fa 0x190a332c3f307fa 0x1d6a332c6650fb2 0x192a343c65507fa) (w 0x172a353c78107ee 0x6e2362c5f507ee 0x116421b46e3841e 0x11fc26d4715874a))) (q (q (w 0x187c2a244db89ee 0x1292397c7390ec6 0x63c117473389ee 0x1cee0c381b68e6f) (w 0x22c43b984090ee9 0x1cfe14e815103f6 0x1c72039c073042d 0x6341174217913a)) (q (w 0x1cb43a587371026 0x3fc01d80470082 0x16a43e2856d01f2 0x3fa396c2f10b4a) (w 0x7ec02382f510e2 0x1cb416186a30dfe 0x1d0605581510e5b 0x1d0e14b82a30d45)))) (q (q (q (w 0x1244247837f065d 0x1aea3a4c4790e8f 0xa5432f47c98a42 0x1ea23a1c7430cb2) (w 0x1e4c23887d988b6 0x224e1f885210f12 0x22d638b82610d8d 0x232e36882610e41)) (q (w 0x1b6246dc2610e55 0x2386290872910ce 0x17c2471c18d1025 0x19c2472c0130022) (w 0x1f14456866f0812 0x197c16182ef0b4a 0x7ec3a183eb0e82 0x3e406f878091cf))) (q (q (w 0x54417a85a90ada 0x103433881fb0156 0x1d0c1f588e7083a 0x23a6203879291cf) (w 0x5443a088b10f12 0x7ec47387110cf2 0x1b3a475c3eb0e86 0x148a476c71f113a)) (q (w 0x22d429148cb9196 0x102446548b5808e 0x115429d48ed91da 0x22b440188ef8582) (w 0x1cac2b487c50b8a 0x37c38b804701f6 0x200c47786da91e3 0x1f142e282b3115a)))))) (q (q (q (q (q (w 0x37c07d85690a5e 0xfac47688f1116a 0x227436048b58156 0x227433048ed8df6) (w 0x107446548ef8cb6 0x238a45ac8ef116a 0xe54328418f831e 0x116022805b010a)) (q (w 0xc6401f81850041 0x112010c0af00be 0x842a3854d02a6 0x8bc07180e1031a) (w 0x192c20486490462 0x19142fd863f0c86 0x1f1439b85ad0b4e 0xa740fd82ef0b4a))) (q (q (w 0x107432540218586 0x107437740218042 0x15b407f80470dca 0x7ec0a882f50b52) (w 0xfe14e80ab07d6 0x1aca022c89d0dbd 0xfac3a18741083a 0x102434940858cb2)) (q (w 0x16943e288ad0d22 0x2be31982c3112a 0x14ba070c0130c21 0x54e36680e38572) (w 0x61600980110b75 0x1bf218cc0e30cb5 0x1b021cac0130022 0x38c31b45ad81c6)))) (q (q (q (w 0x17ee13c882681c7 0x184617585210db2 0xae4363840d0d9d 0x15b445688850a5e) (w 0x22542d285a90f8a 0xc6416180ab02a2 0x38e07181530b5a 0x22143c488e90eb1)) (q (w 0x16a43e2856d115a 0x2ac0a888950b4a 0x194c38886790586 0x38e30880e30efa) (w 0x14ba0a9c8eb0a41 0x7ec43b43198576 0x16b63e28864881b 0xe32308c2710a49))) (q (q (w 0x19b231fc0110026 0x1cfe29088e70e7e 0x1cfc35780850a41 0x18c40108520810b) (w 0x8604286350c8e 0x1a8c38281530c75 0x9c429140218042 0x8b429782bb010b)) (q (w 0x38a010c02105d6 0x14ba071c021045a 0x8601080e3057a 0x8b4175821d0109) (w 0xbac2fd40218042 0x38e01086d9045a 0x3543c987d907cd 0x224c39680f9066e))))) (q (q (q (q (w 0x23ac33c81510156 0x21943c487a10632 0x16a43e2856d115a 0x1aec14a840d0b4a) (w 0x194c3be86d901c6 0x146c01087110586 0x14ba010c0210efa 0x146c32340e3856a)) (q (w 0x18f444e863702a7 0x4400485de8bf7 0x22d4470472d8026 0x1c74361852f0576) (w 0x4400485dc8e7f 0x22d429047418026 0x2274366852f056e 0x8b4042473f8e7e))) (q (q (w 0x2431f47d9843a 0x20ec054866c8c7f 0x1abc14c858f043e 0x102446e483b81c6) (w 0x7f402d81da90ef 0x714409823083fb 0x76c0ec805b00be 0x2a410f85930b12)) (q (w 0x22d60ff877a9127 0x20ec2cb87371126 0x1d74357866d0306 0xadc26e851b0e62) (w 0x14bc2958291056a 0x204c04a47378fb2 0x17c13f81c50a8e 0xb342a681db03b2)))) (q (q (q (w 0x16240fe88b5059e 0x2a410f858d0b26 0x1abc15b81830cda 0x1cc43ae871d01c6) (w 0xa4426e851b0c2e 0x1cfc39b852f0a56 0x6da04ac0210bf6 0x2392071c0470996)) (q (w 0xacc41a427f8012 0x8404a87290a5e 0xb360048394812b 0x1c44382851b11d9) (w 0xc32010c021012a 0x11ca04ac54d0b42 0x1f4431b430d8726 0x13cc28143958c72))) (q (q (w 0x168612a85228b1b 0x13fa1cac51b0729 0x13fe25284a903e2 0x6b22fdc24f0449) (w 0x274287473783de 0x1f662e285688e7f 0x4c00480110bc5 0xfc29046e98dd2)) (q (w 0xae415d86a10cba 0x19c201fc6bf0a5e 0x1024290483b82a2 0x22d604b80ee9127) (w 0x232e11f8243028a 0x1d02470c4d109f9 0x13a441846cb8d96 0x14ec26884590d96)))))))) (q (q (q (q (q (q (q (w 0x1b6c36885390a56 0xa4410182ef0582 0x13a427186ca8e83 0x14dc22c883311c7) (w 0x14ac26e850309e6 0x107436384cb0db6 0x16ac2b186d10a42 0xfc29787d10e82)) (q (w 0x1b0201fc3950406 0xfe01f86dd0fa2 0x1f44022c0450d7d 0x16843614395807e) (w 0x8401f8045072a 0x1b5c3e886f4807f 0x61201fc021007e 0x1c6c39640458012))) (q (q (w 0x1a942d086a0830b 0xfe28d803e872b 0xf5238dc8231041 0x102429d877308aa) (w 0x3dc16087750efe 0x16ac10f82f505de 0x15f42a885c50b1e 0xfac0c182930af6)) (q (w 0x1d3420e87748e5b 0x1abc0c1872d01c6 0x14e238dc2030e36 0x1c6c290472d89e6) (w 0x24070471b8d9a 0x191c38d877a81c3 0x168438e471b8e0a 0xfc37587d10e36)))) (q (q (q (w 0x164048403f8042 0x141c0d8839303b6 0x230c27982150a06 0x1ea429d853705c6) (w 0x1e241f880ff0072 0x11e428783a90862 0x161c35d862d0eda 0x15b42d585630b4e)) (q (w 0x1ca410182f50b52 0x14dc22c879280b3 0x12d428187a909e6 0x138c13f80590f42) (w 0x14ac26e876d09d2 0xbd42d585630156 0x80c297829102a2 0x145c3cd40598e52))) (q (q (w 0xaec33c80590363 0x1bdc29782b30572 0x20d43d286530efa 0x22e2010c021007e) (w 0x168a01fc0d50582 0x16600480130022 0x19fa283c51b0d1d 0x19fa283c5070fa2)) (q (w 0x1a1444e85a38a36 0x1a3402c471b8d1e 0x216175808480b3 0x22b434888dd0d25) (w 0x2bc44a85a50f8a 0x14bc04282bb0cae 0x1a0438d82c30d3a 0x1a0c319869b0a0e))))) (q (q (q (q (w 0x13ac29840218042 0x7dc16282ee810b 0xc4c18a850e815f 0xae415d865883ef) (w 0xe0c1c485088a0f 0xacc15d86608d1b 0x6cc00c81b48e37 0x1d0612482248033)) (q (w 0x20860ff82030d49 0x1b5a411c2c10a71 0x101c46e48e58a36 0x23a628a86d691cf) (w 0x4c00480110029 0x23ae27487698ed2 0x82476c4ef0ed1 0x1d7c07048ef8a26))) (q (q (w 0x11c422d877281c3 0x1dd445183eb07ee 0x1c74357866d02a2 0xa4415982b90576) (w 0x23c628a86cc8ebf 0x14bc3bd877f0ebe 0x13243bd475f8c8e 0x1d7e01088ef0ebe)) (q (w 0x6d2477c2cf0461 0x5d40da402d805a 0x5542a64175836e 0x8bc0c7823091e7) (w 0x5fc0c681b2831f 0xee01d887882ff 0x228a0bfc17f0a8e 0x144c347418d82a2)))) (q (q (q (w 0x23d61d4850e90f3 0x863af88790041 0x1d9439e862306c1 0x1cf644484928c47) (w 0x1d323afc8610c11 0x198c1b0476587fa 0x36c47746638bfe 0xc2410885d081b7)) (q (w 0x53409348618606 0x80c3f0411b8236 0x1f861278228829b 0x218243cc5670b35) (w 0x54444248618562 0x7c40d548858156 0x21820d5c4a9094a 0x208c117486184c2))) (q (q (w 0x208e0c9849b09e6 0xf2a444c4f90a71 0x116c3eb48ef8a1a 0xc94477849091ef) (w 0x23e606382a891df 0x12742eb859d10c9 0x15ea24ec4bb0326 0x12be0c384af0b5a)) (q (w 0x151606e80d90a89 0x11c22d6c24d0485 0x237a47dc43b08b2 0x237e238847708ba) (w 0xf2447ec0250661 0x240609c80ec91ff 0x200a481c14501d9 0x14e243cc8ad10f2)))))) (q (q (q (q (q (w 0x1f5a482c1ef03e2 0x158c2d549078806 0x242e222852e9213 0x145436082b30e12) (w 0x243e20a8708921b 0xb34488c4e30a55 0x1c0c48783c9074a 0x243e38484450656)) (q (w 0x5441fe88a30e1d 0x133448789138c76 0x8a2487c3250dfe 0x131c387491584c6) (w 0x245448949178dfe 0x1bfc4878683122e 0x11ec166490f864a 0x1c0c294844d0926))) (q (q (w 0xf3428684909227 0x1a8c48788071226 0x1bec11582910572 0x1444385865f121a) (w 0x8aa486c5150d82 0x1454360890d0576 0x243e23c84a8921b 0xb322a4c5490369)) (q (w 0xb3638184e309d2 0x1c22381c7e70e11 0x1fce48687110fe6 0xbd2489c4790a1d) (w 0x80c07149099212 0x6dc2b780fc922b 0x14822b7c4c5008e 0x1c443f98703076a)))) (q (q (q (w 0x10f41664703921a 0xbb2166c52f0a5a 0x99c41247f38b52 0x115429d8712921b) (w 0x171445688030582 0x37c07c85690f8a 0x224c36e870707e2 0x1bec0a880ab0fa2)) (q (w 0xb3415d865f0566 0x145c38585130e22 0x1c14166c51b0d82 0x243431d48038e06) (w 0x1b0428987111006 0x1c0e38187050a36 0x12722eac5670ba9 0x1c0c384449d8666))) (q (q (w 0x200e3ec83d68e07 0x246629084130e11 0x994360851b0e0a 0x92c457491b8a46) (w 0x226e159889a923b 0x1bfc48b83fd113d 0x1a8c3a183250402 0x54429f882d0922)) (q (w 0x11f4387889b0df6 0x33432f863b0dfa 0x1b0406580c70176 0x144c28a870b0e0a) (w 0x1c0c48d87110a22 0x1c244498706922f 0x246e1fe83f50e22 0x1c2c382847d1031))))) (q (q (q (q (w 0x1c4248fc5110a26 0x246c37f891f1132 0x248620e87089237 0x1c3424084a90672) (w 0x1834119818b0326 0x1c1c06f89170d06 0x248437f460d8a42 0x166c2b880fb008e)) (q (w 0x28406f85210c1a 0x246c48b86830e06 0x11f4287460d8e0e 0x14641db870b1243) (w 0x14843e886c101a6 0x34e003800f0e06 0xede1ea87d901f1 0x3d430680d30db9))) (q (q (w 0x34c449870881a7 0x6363a1818c81a7 0x1c3c0c688670df5 0x1244351865f078a) (w 0x11f441680cb099a 0x1c2c38286c10dfe 0x14442898515123e 0x1c0c48d80d30e22)) (q (w 0x1b02069c9170d06 0x144c28a8705018e 0x2044197460d8e06 0x11f4248848f06fe) (w 0x145c360870b04ce 0x1c4400387050a36 0x1a0e069863b0c1a 0x1a0c306841b0e21)))) (q (q (q (w 0x208a069c0d30c76 0x1492306c7c50f96 0x33437e46838826 0x1c1436086dd8176) (w 0x34c38185130a2a 0x34c36e87028df7 0x30c05a86fc8dff 0x1bf2411c0d30e06)) (q (w 0x146c38280c5016e 0x34c38188230d82 0x1bec48c871081a7 0x1bee360851b0e0a) (w 0x34c31d82cd0e11 0x34e37d86ff0e0a 0x38a166c4130a41 0x7ec25745818b02))) (q (q (w 0x14dc0f984fc895f 0x13f237dc4590a76 0x16f424c46ff85b2 0x1c0e17184fc8b7b) (w 0x14ba388c4170a41 0x16f42844823887e 0x245e21f83c88b7b 0xf1a48cc47f0a1d)) (q (w 0x1564031491b8746 0x25c076406380de 0x1be1f283e1028e 0x1d1a1f2c5950461) (w 0x69c123455988fa 0x247e06382288e8f 0xd22408c2671021 0x1eaa491c4b30666))))))) (q (q (q (q (q (q (w 0x96429149258746 0x1fde06587f6924f 0x24a606f833307ad 0xeac07681450a75) (w 0x24ae22d83e107ce 0x24b62e4859d0465 0x37c1fa833307ae 0x24c61358522925f)) (q (w 0x24ce1d184030791 0x14da49ac0e71051 0x1bfe21588d70dfe 0x24de08b81390225) (w 0xc72428c4fb10a1 0x912000c0010b66 0xe3c29b424581ce 0xcf40fb431d8722))) (q (q (w 0x33a1c7c0110012 0x10da1c8c0110012 0xe3a2d9c3ad0132 0xcc3df49398026) (w 0xda61b485cb0622 0x1db427184e904fd 0x11633580448f7f 0x2c605880a90c8d)) (q (w 0x19ae0dd808b037d 0x1fba49dc4590a75 0xf407f47ef87fe 0x4fc077493d815a) (w 0x25061f88780927f 0x14ea4a1c64b0eea 0x1f42e88307027a 0x251e26a81d0928b)))) (q (q (q (w 0xf241e380bb061d 0x1c7410086ae9293 0x2536155828a9297 0x24fa1d0c37b0741) (w 0x694121409b8136 0xe9c04b83cc927f 0x83c02681c0929f 0x684171823e809b)) (q (w 0x6ec335821892a3 0xcc01a824292a7 0x14dc0a4846092ab 0x51c45a49578a72) (w 0x256e1d7850e92b3 0x14ac29682bb08a5 0x13f41b3836d09a2 0x257629d853703e6))) (q (q (w 0x8fa4afc2dd0a71 0xfa24b0c243028a 0x22ba075c3ab01d6 0xaac11248af801e) (w 0xce601b833892c7 0x129427f84d110dd 0x25543fc44a588f2 0x1fe6271852c89ff)) (q (w 0xf5a4b2c1a5121d 0x99411249678b8a 0x4c00885b092d3 0x64c497496b8ee2) (w 0x25b6273852c925f 0x8a249bc93701e5 0x80c0d9496f8186 0x244b54971896a))))) (q (q (q (q (w 0xdc19a496b8ee2 0xcee01b833a866b 0x18fa13fc76d04fd 0x11fc399463f8d5a) (w 0x1cce27188ea8d5b 0x1db635c84e711d9 0xc8a38ac43b0e29 0xfb4494432388f2)) (q (w 0x22be00688ae87db 0x198a40bc955102d 0x3c48e46638cd2 0x156600385588cd3) (w 0x237a000c30b0001 0xac2a2430b919a 0x1bfe1b686fe8a8b 0x25120c6c1250319))) (q (q (w 0x1d410d48cd863a 0xe8c3f74215842a 0x19a600686688437 0x14aa0c6c1d70319) (w 0x143424647ef887e 0x1316262873a891b 0x14ea2a1c4810a85 0x15fc3f9473b8582)) (q (w 0x15762ae82308fe7 0x151a0abc57702ad 0xba20c0c1890302 0x258411f817d03d6) (w 0x151e26a828885d3 0x14ba02bc02300ad 0xe0429745778896 0x108c19c43818a5a)))) (q (q (q (w 0x13b4009440f881e 0x13bc273801289db 0x13b627284ec91bf 0x23ae34982030f21) (w 0x23b636b82030cfd 0xd622a1c19f0a85 0x16140da491d883a 0x8d63e282349253)) (q (w 0x251634c84c30f49 0x76206bc0d70465 0x22c24b9c1fb0306 0x92c112497582a2) (w 0x25e6159874092ef 0x89a4bdc2ab044d 0x60c10f4227849a 0x25fe126822892fb))) (q (q (w 0x1dc2076c3ab01d9 0x2fc113431d863a 0xeae19983d2844f 0x14b2041c0830a11) (w 0xb0c17747718556 0x89e15d82269303 0x26024c1c2ab0a5d 0x261629f8201052a)) (q (w 0x113c21f844d0089 0x1df42278678930f 0x262e19283ce9313 0x112421e896d04fd) (w 0x145c3c1498d8a5e 0x264620087aa931f 0x264e0058003019d 0xf1c1e4837d11f9)))))) (q (q (q (q (q (w 0xf1c01283c891fb 0xabe15787f0804b 0x19624c6c98d0d75 0x15dc21e804509ce) (w 0x265629783810a5a 0xe3e18e88c9071d 0x23264b5843d0f29 0x265e21e84410ce1)) (q (w 0x14b422084e712d5 0x1af433d852f0702 0x1ece18e87b29333 0x1ee203ec31d00f9) (w 0xc7440b47b9863a 0x20de18e8836902f 0x21222e8c31d0ba1 0xc744614849863a))) (q (q (w 0x23618e808c9187 0x4a109c31d0425 0xc741054013863a 0x4618e80108417) (w 0x2182004c31d0011 0xc7449c4861863a 0xe4618e83909273 0x237a276c31d09d9)) (q (w 0xc7410648df863a 0xc761d18990841b 0xed42874991888e 0x266e245850e876b) (w 0x138c24a499d879a 0x14341dc8492892b 0x267e15e87f08773 0x14824d0c44511f9)))) (q (q (q (w 0x8e41f349a38806 0x269e15e880c934b 0x12a24d4c6af0cda 0x224c3ba49ab846e) (w 0x26be2738058935b 0x14bc273844101c1 0x1dd4225866c9363 0xe9421f87aa9367)) (q (w 0x80c264889e936b 0x112421e827e936f 0x101c22289249373 0x25c09880ce880f) (w 0xf8c012852f08e2 0xe8c1ff84450436 0x10fc13f421b88b6 0x14aa492c52f0702))) (q (q (w 0x26f622689bb89d2 0x4400980090b8d 0x44009830e937f 0xcac4e1c33d1383) (w 0x4c2fb49c5865a 0x172a4e3c0110012 0x272600480110026 0x20fa4ddc4491375)) (q (w 0x25aa4e5c4430822 0x1f24e6c44d087e 0x12f43a949cf8342 0xb7412349d1898e) (w 0x275622689c693a7 0xf2a4ebc251047d 0x114413f43cb80de 0x114437449d98882))))) (q (q (q (q (w 0x139c13f49db8882 0x13dc23f84aa93bb 0x3429f801488ff 0x9fa255c00b0006) (w 0xfec3b249df89ee 0x278626783608ecb 0x14ea4f1c53f0f3d 0x14c03e49e588be)) (q (w 0x6a4073807c93cf 0x2554461823f0482 0x27a630c89c48353 0x6fa4f5c25b0a49) (w 0x230c41b49ed833a 0x69c25449ef92aa 0x27ce221827e93e3 0x19ac4f7c25713dd))) (q (q (w 0x2cc2f8466b84ae 0x2ce0b0810d017a 0x2f635984e7138d 0x16da0b0c2ad0a59) (w 0x27d600480110026 0xbba4fbc26f0a45 0x17d24fcc2c903f2 0x9b429149fb8022)) (q (w 0xd2e1c9834a84db 0x56e0b2815b00f9 0x8fa4fec32d0925 0x21524ffc5f1034e) (w 0x13942494855865a 0x2400989fa9403 0x2ec06681f693f7 0x27c624089f09407)))) (q (q (q (w 0x147a502c0b50ba5 0xe1404a4a078f82 0x28260fd82f4812b 0x282e14f81fb05dd) (w 0x279a506c2a30cb5 0xa7c4b949e78062 0x1cde39b85ac92e7 0x234e46989cf0479)) (q (w 0x6e2300c3130c01 0x196a4e7c2090342 0x19b2507c2970526 0x22440b4a11930e) (w 0x3a607481130222 0x23c2088c29f12f9 0x202c50548178a26 0xeba405c29f0306))) (q (q (w 0xab434f4435886a 0x282e06285f091e3 0x44a509c0310225 0x5f250ac0b501ca) (w 0x21ec23e82e9050a 0x14443bb42e9833a 0x1df250bc51310f7 0x13ac0b04a198362)) (q (w 0x6ac00387489437 0x139c350474988f2 0x44004836e943b 0x10fc4ea4a1f89ce) (w 0x6600c804893ab 0x1a7a024c3390e91 0x1492510c2bb057a 0x5040914a2384ce))))))))) (q (q (q (q (q (q (q (q (w 0xbc2512c289051a 0x11ec42d42f18546 0x23fe47f891a90b7 0x1f0e33c87c30f79) (w 0x245a513c263123d 0x2d41144a29874a 0x20d640b88349457 0x123a228c45110f9)) (q (w 0x155c2e04a2d88f6 0x170627781848aaf 0x3ea517c24b104d 0xbc207dc3d70fb2) (w 0x6d2178c6711076 0x5d40164a31808e 0x23ce0a788f2805b 0x2112519c43d0d95))) (q (q (w 0x139c5194a358896 0x1a7c0b0852f0702 0x28de44980489467 0x10f402282a30c7d) (w 0x14b4297838109c6 0x139c21e80449473 0xa8414f89949477 0x283451949958522)) (q (w 0x2872506c291146a 0x197421e86e90546 0x28d4297852d0702 0x112443e4a1d8522) (w 0x14bc51d852c9467 0x237c50f4a3b9466 0x199c21e82a30d52 0x28d4297852d0702)))) (q (q (q (w 0x28d451c4a1f8522 0x13a431f4a398522 0x289404c822a947b 0x28fe27884d5051a) (w 0x134c2424a4183ae 0x290e15d8576890b 0x20b2522c8870d8d 0x3e2523c4eb0f72)) (q (w 0xe5a524c1510156 0x292e281850906e6 0x209a526c4c90369 0xaac4784a4f849a) (w 0x275622289d491e3 0x2852528c26312dd 0xbc04a4a15849a 0x25615e8450805f))) (q (q (w 0x26da228c29712e9 0x286c51c49758a7e 0x19e411386d8936f 0x27e04f84349473) (w 0x24fa21ac55d1491 0x694123455d8496 0x33405d85f4927f 0x237e46f853094a7)) (q (w 0x1f9c1be89af0f69 0x27c42f847e79452 0xcb406283ce935f 0x2de05b8a0a93e3) (w 0x1e024f9c43b13e5 0x2ec00a4a0b87ea 0x944a44a55819a 0x12cc25a86889293))))) (q (q (q (q (w 0x1a5c26587548967 0x282c3a844b38966 0xfa43f184368d13 0x7ec3f984c487d3) (w 0x19744978674898b 0x139c51f46978cde 0x131614a84c48fc7 0x25a23f9c4d50519)) (q (w 0x9943414a578576 0xf061e0852e94b3 0x13124bdc2ab12f6 0x80434c44c5808e) (w 0x7bc45a88b894b7 0x22d612788cb00f6 0x297628684811291 0x941e383211385))) (q (q (w 0x297e4ea852e9387 0x280a530c19d0be1 0xc9424888ef08fa 0x11ec4f987aa91df) (w 0x14c24f9c4110a1a 0x28bc35d4a638556 0x299610182010d36 0x299e08c84550335)) (q (w 0x1eac1d287bf0925 0xc94222841113e6 0x6640cb881293e7 0x17d2409c22f0462) (w 0x1b82534c00b0006 0xd82535c7451172 0x50a30dc7350c36 0xf7c40041438866)))) (q (q (q (w 0x24aa1efc8b90a76 0x1d8430d48b98812 0x29162658a448c37 0x27e147809f0a1d) (w 0xba536c4d909ae 0xf4c03e834100fe 0x2722017c45508ba 0x4c1c74341887a)) (q (w 0xe04297845f09b2 0xaac144853b0a72 0xa2426a8340871f 0xaac1c0852d0a5e) (w 0xe3a1a0c2c1108e 0xd061a087810582 0xd0438388470e11 0x211c36843418582))) (q (q (w 0xd0616083410d9e 0x1ba21c7c3df0f25 0x1bba1efc52d09a2 0x61c0d94707908e) (w 0xe3c3834a6f897e 0xb041618513108e 0xd0416088470da2 0x1f442898788871f)) (q (w 0xb0c1c786cf0dda 0x3c4ad43418682 0x143c21883ae871f 0x6b4383c00f02f2) (w 0x276a538c90512b7 0xaec18c852d09a2 0xf7e1c083de93b7 0x247434088850dc9)))))) (q (q (q (q (q (w 0x1124295837b0f9a 0x276c32e86e906fa 0x19c10a8090923b 0xebc292800504ca) (w 0x1f4232846908ce 0x135c27c852b0a1e 0xe448e836709a2 0xf441d882eb01fe)) (q (w 0x2ac0a8860b07e2 0xae422e89db0cba 0x145c378446787be 0x134437489bb123b) (w 0x47c4f04a738a56 0x49c374805b00c2 0x29cc21c84490252 0x197405586e70aea))) (q (q (w 0xf7c15c86a113b6 0x16c2b5846680b7 0xf7c15580d3058a 0x29ac09b802b1276) (w 0x19740a8853b01aa 0x1bdc160853913b6 0xae4406402b81be 0x37c01586ee826f)) (q (w 0xe0426c89388057 0x253415582890866 0x1bbc49d805a87bf 0x19740a88a490ad6) (w 0xb0c370860913b6 0xf7c06982c5058e 0xfc4160853b0a72 0x13444ec402b8056)))) (q (q (q (w 0x16e15d83190a5a 0xe0429684d104fd 0xec44dd8a18858f 0x135c1c781ac87bf) (w 0x24ec1ef827f119e 0x92c48285390762 0xe3e3e88241048e 0x1e4c1c780d5076d)) (q (w 0x16c33c81510156 0xfc429d853908aa 0xac16083d10fa2 0x13640f684fc8057) (w 0x1bbc161870880b7 0x14b4268893883db 0x14bc46b84338702 0x92c4ad44678a72))) (q (q (w 0xaa2b5c241048e 0x238c418402b8a26 0x24ec225852b0c13 0x14ec53882468dc3) (w 0x238c3dc848e8dd3 0xb0449d83b11066 0xac36883410056 0xa44233402b8682)) (q (w 0x2632015c02b0582 0xa4433c87930546 0x10741cd84768683 0x1e2442387928f73) (w 0x146c015480d87f6 0x22604483588057 0x13bc295495b82da 0x128c04f498d8892))))) (q (q (q (q (w 0x1c1c15686e90bd2 0x210c4e9846704b2 0x17a204fc53b0a72 0xab414780ef001e) (w 0x27c233809b028e 0x25aa04fc53b0a72 0xe04296843d0a8e 0x1ea212cc2ab0a5e)) (q (w 0x144c3d444a38a2a 0xa5414b89988a8f 0xac2a346e98522 0x54405581269333) (w 0x27662bb8794824f 0x146c36d49db8576 0x29ae15d897693c3 0x1c4c16185fb0df1))) (q (q (w 0xac160879504b2 0x1f4437c42599332 0x96415587130586 0x1a7212cc9990056) (w 0x9644f045fb924e 0x92c301402b8056 0x281c177425992aa 0x8fa4ccc2030992)) (q (w 0x28dc19a4a0785ba 0x22d40d64a71910e 0x15262a482ec835b 0xf6021803d1025) (w 0x1b62409c51b0da9 0xfb436748b58a36 0x171428d86c70daa 0x10cc29b43ed8b4a)))) (q (q (q (w 0x199c45c869694e7 0x3d44438a71146e 0x28ec32c4a718cae 0x145c3394a3b8a0e) (w 0xec43e68a7114eb 0x19e43e88a719486 0x24e253bca430a26 0xe042968a7989c6)) (q (w 0x1e3418c84410576 0x4ec1734a7b8a2e 0x29ee53b8a7a94fb 0x19c253fc7330f31) (w 0xe7a53bca7714f6 0x29ee23987b706f6 0x22c422a814b0a76 0x224c44386cf10f2))) (q (q (w 0x1b0435f802b05d6 0x2a0628986d88d83 0x288436b82010d82 0x28d4225852b0aee) (w 0x1412360ca770cb6 0xb8c27987b3061a 0x112c22c893b0a6e 0x249c33f8a450c12)) (q (w 0x137430385ab0ac6 0x1b5c100844b0a56 0x26aa186c5771442 0x14dc27e852308f2) (w 0x1b4c47184e308b2 0x230c3dc83390a2e 0x52c43b86e105c6 0x181c015830d05da))))))) (q (q (q (q (q (q (w 0x1b5c100844b0a56 0x1b0441a85771442 0xc3653b865b0762 0xfa61d4845f07d1) (w 0x1b4222fc45510f1 0x29ea186ca77061a 0x1416423845b11ce 0x14dc304c1f305cd)) (q (w 0x116c282813b0d83 0x146c1864505908e 0x1b864dd8a78861b 0xc00683690679) (w 0x23c23643698016 0xb7404f47b39186 0x1ee622080bc813f 0x21c617688711109))) (q (q (w 0xea421b82870a5d 0x14142954877887a 0x26ae28987a491cf 0x22d221ac0df0869) (w 0x21de43b82c70556 0x20400d803d0051 0x4a41d980ff0332 0x15d42e1856d045e)) (q (w 0x16942d385a90f8a 0x1aec025820105da 0xac28d86d90572 0x1d143b580ab02a2) (w 0x123450c40298f42 0x11d41f18759069a 0xa41f583f91256 0x1bdc22d83b101ea)))) (q (q (q (w 0x9fc16384d109ee 0x112421e8133028a 0x239c53e82e70872 0x7cc175887701a6) (w 0x26ac423845b0a6e 0x10d2014c513061a 0xac37b878907e2 0xa618680290a26)) (q (w 0x48407584a111e9 0x1eea01ec3a9086e 0x1cf2040c93f0aba 0xbb42d38a190b86) (w 0x10e428d86d914ca 0x13f426884d70a56 0x116c423853705c6 0x2ac0a8802b0762))) (q (q (w 0x3ae18680291356 0x26341c789d3057d 0xbac27e827f120a 0x4ce29c893b058e) (w 0x4cc27c856b1169 0x14ec22a83b701aa 0x54409283b10a72 0x1e2418680290156)) (q (w 0x1efc50c40eb81d6 0x14da099c3b108b2 0x14ac099819991c2 0xb1e01480eb05c6) (w 0x16fc14081c906c1 0x47408f801b06ea 0x46c09381290766 0x169c0f385750b86))))) (q (q (q (q (w 0x1b6453282ed0b4a 0x10f413f84cf0a36 0x1fc16384390892 0x3ac16e88c301a6) (w 0x26ac05581510056 0x18b4315830d0052 0xafa00dc7450ed6 0x3ae1758a6503c2)) (q (w 0x16fc0e1819503c5 0x1aec030805f06c2 0x47408f86d90572 0x46c09381290a36) (w 0xbb42d385ab0aea 0x10e4267852d01d6 0x134426c808d010e 0x11d423684f309fa))) (q (q (w 0x116c069807f0a6e 0xb8c16e88c30736 0xfc440687590f12 0x1e8400d83eb07f2) (w 0x2ac0a881250056 0x18ac18680291356 0x6e3a2876b0c5a 0xb941ef803d04fd)) (q (w 0x14dc27b884705ba 0x14dc27b89b908b6 0x4cc295403d88b6 0xec4532883480bf) (w 0xca41a789ae80c3 0xeb41cd849108da 0x11e4442850f0eb2 0xae404084f10d36)))) (q (q (q (w 0x146c52486d901aa 0x18417685a90ada 0x230c27b83df04fe 0x14ac02f853b0a6e) (w 0x26ac00d862d0a5e 0xc3409281510052 0x724017405f8056 0x5c14083750b7e)) (q (w 0x46c1d980ff023e 0x170c2b681270252 0x24c0f385c50aea 0xebc2d285a70b52) (w 0x1b64532891905da 0xb8c16e80d30a36 0x133c27b88cf0a6e 0x10e4224843d04fe))) (q (q (w 0xec401e878900be 0x2ac0a881250056 0x18ac18680291356 0x125c3a2876b0c5a) (w 0x11244ef40178036 0x116c42c846d0a6e 0x1e2446183370736 0xfe41f8880d0eb2)) (q (w 0x18b400d801707d6 0x144c3c985130052 0x28bc4a88952802f 0x10d200dc69b034a) (w 0x146c41840298056 0xf63e68016805f 0x64c10180470a91 0x1d3c3c286910966)))))) (q (q (q (q (q (w 0x21c202fc6ed0f0e 0x1a0437a80618406 0xf402f80290dca 0x224c18681510056) (w 0x17e00b8887002e 0x224c4c780291239 0x17c3e68887146e 0x17e00b830d0762)) (q (w 0x1a7a040c51b0d9d 0xbb436b8a470402 0xac1f6851b005e 0x146c35f408782a2) (w 0xcd445c8087011b 0x5c02f8887061a 0x62c11a408781ea 0xbc524890f0ad2))) (q (q (w 0x204046802b01be 0x221c04388930672 0xbe00b830d00be 0xae0a8802b00c1) (w 0x17e01787d1002d 0xbe0178927002d 0x1b1a030c02b11c9 0x221c2d180610a36)) (q (w 0xbc02f8017061a 0x1b42017c0171132 0xac3c8405f8a36 0xbc18687510d26) (w 0x229400b403d807a 0xbc02f403d807a 0xa43c0403d807a 0xf4030c9410dde)))) (q (q (q (w 0x5c3e8830d005e 0x151200bc02f00be 0xbe0ba81b50322 0x25aa01ec43108c5) (w 0x14bc51984e7087a 0x5c44987a880bf 0x21e00b88a08103 0x1d6c37c841d1001)) (q (w 0x290c33d802b0052 0x1e9c3d480870d3a 0x5c040878b07e2 0x5c3ca801713c2) (w 0x145436d40178a26 0xa442bb87928057 0x20600b8341002e 0x1b42043c0df07c9))) (q (q (w 0x2044b4808d8aee 0x1b42049c0170522 0x5c3e680ab941a 0x34c3e68a0e81d7) (w 0x20400b809301d6 0x14bc1c087b88127 0x265414f82910a5a 0xa844ca8671002e)) (q (w 0x8aa049c0170126 0xe0449c87f3025e 0xa4429784410a5a 0x5c148808d002e) (w 0x3ae2308a72811b 0x23406982950179 0x11042bb852d0702 0x23600b82910a5e))))) (q (q (q (q (w 0x1104046829f0179 0x14bc29683810aee 0x242046c0170522 0x7741ce82a900ae) (w 0x5ec42481d103be 0x10bc47a828d06d2 0x5bc229836d0856 0x14bc1c083d11126)) (q (w 0x263a02bc2df0a5a 0x29c450e83f90052 0x15c16e89b7143e 0x24c040808d08ce) (w 0xbac1d880170522 0x1094290402981ea 0xbac07a80570052 0x119c04680930762))) (q (q (w 0xa600b82910102 0x229444380610ce1 0x20423382dd0052 0x2ac04680170522) (w 0x28ec3384029802e 0x34c5078295052e 0x19c202bc08d002e 0x15c01482a1132a)) (q (w 0x124a014c017011a 0x144c014405789da 0x582030c9db0053 0xa8c35e829100be) (w 0xa400b80610cf6 0x1c4a02fc0290f2a 0xa400b805f0dd2 0x19ec14889d880bf)))) (q (q (q (w 0x5c02f86db0542 0xffc47b40178052 0x46438a87be8053 0x162c28c82830f36) (w 0x1e2416188ad0b2e 0x239c14880d30db2 0x1fc415787b50632 0x4944c486f705d6)) (q (w 0x17e3c980170efa 0xc642278a570d1d 0x11cc3db839e80c3 0x26ec37084591276) (w 0x22c40a585190eee 0x34c3bd87731296 0x14ac42288870a0a 0x49417589b30eea))) (q (q (w 0x17c03080170d9a 0xb343684081802e 0xa0c53383d4811b 0x165c2cd858b0ace) (w 0x100c3c080df115a 0xb0c29082cd07d6 0x14ac4de84e31272 0x5c030808c8127)) (q (w 0x46e16687808157 0x2ac28c82cd0f19 0x113c15780d30126 0x1b32040c05f0102) (w 0x24e148829f0fe2 0x1bac055c2cd0ddd 0x17c03080930102 0xb343594061802e)))))))) (q (q (q (q (q (q (q (w 0x17c03080818d5e 0xcd43eb405f802e 0xffc22d89911226 0x1c0c29b40618746) (w 0xce422c893b12ca 0x1844f987bf09c6 0x5c3be87930f6a 0x24e28c879a80c3)) (q (w 0x1a6c53586d900c2 0xb34349406180be 0x184493868f024f 0x23ba02fc01700be) (w 0x100c3c040618822 0xb3433841298eea 0x11443c4412f8cda 0x1bdc17580d311ce))) (q (q (w 0x4ce00b877d088a 0x1efc38a82871275 0x24c222852f0f6a 0x14bc09982ab0db2) (w 0x80400b877d088a 0x1aec33c87a50f26 0x17141ea413380be 0x3e439d856908aa)) (q (w 0x37c1f5816f810e 0x1d0c458417b8152 0x5c097419581a6 0x726099805f025f) (w 0x77600b89a31359 0x1d320b7c0df02dd 0x5bc1fa8943110e 0x1dcc3e686cd0152)))) (q (q (q (w 0x54400b80f50dd6 0x2a40b741df83ba 0x5441f584130da2 0x77408d852103c3) (w 0x7240ef87cd0156 0x268c34740ab8266 0xb84075411b802e 0x242c2978467087e)) (q (w 0x5ec29240eb8556 0x65407582710cfe 0x46c34886990402 0x1a0432b867d02a2) (w 0x3d4055868f0d36 0x2ae02f801705d6 0x66208dc08f02d9 0x254422d87b50036))) (q (q (w 0xbac3c9869b0496 0x6e05580170efa 0x3d400d821b0f25 0xcc200dc0170efa) (w 0x280c11441338822 0x18b407a824b0cd2 0x24a0bdc0170efa 0x1eec49d81958f7e)) (q (w 0x1b6422287b50a5e 0x5c3be817b0f26 0x2ac02f869b0036 0x2ac493868e8037) (w 0x2aa02fc0170036 0x17c093801b124e 0x25b4492401b8036 0x2ae1ff88dc80bf))))) (q (q (q (q (w 0x2641e48133100d 0x24ec0cd8173000a 0x139c13f83a508b2 0x11144c687b509d6) (w 0x1e4c02f82ad133e 0x17e00b877d0036 0x4a204cc4ef13b9 0x87400b867103c2)) (q (w 0x17241e941278826 0x2544d8852c8267 0x10f43ba4095857a 0x14bc273817b81c2) (w 0x249c37541998702 0x544204877302de 0x3d433680b107d6 0x1f343ba80170d9a))) (q (q (w 0x2c600b80950a42 0xae429283c11179 0x236058808d04ca 0x58429784e713a9) (w 0xe9449c4161855a 0x221c27584e71342 0x5be209898d0f6a 0x5bc37781270a41)) (q (w 0x17c04680b1133e 0x23602f89270036 0x14bc273843f00b1 0x1a4202cc3810a5a) (w 0x17cc16183eb010e 0x3d434082710a4a 0x21e00b868f05d6 0x116449d87b311f5)))) (q (q (q (w 0x1ed43f384e70722 0x180c2228413131a 0x1a4c02c82b9133e 0x19fc06980a9010e) (w 0x54402c82b9055a 0x234347899f0cae 0x5c07a801b00be 0x11b409c811a80b3)) (q (w 0x116c1d183e30156 0xb0c456405f87fe 0x2360cb8232810f 0x2ae1d183ff0fed) (w 0x1ae435d89750d49 0x46e35387928163 0x2552093c24b0451 0x5be2f881f7049e))) (q (q (w 0x15820cbc1fb14b5 0x13540e941c98576 0x776171823702fa 0x1a120efc2c310c9) (w 0x78639186a5030e 0x44a0f1c0331425 0x7fc5374235926e 0xa1e22283c68503)) (q (w 0xaf61b2836d09e1 0x7540e881eb0515 0x7ac0e741d188f6 0x1cb43ed41cf850a) (w 0x1dfc00b865483ab 0x93c0d688ca850b 0x11b409e803c835b 0xe9c19386c4807b)))))) (q (q (q (q (q (w 0xfac1e483cf0746 0xb1e4978772827b 0xa32186c90d0e41 0x37c4b341d183a2) (w 0xca625d8a30851b 0x14821a0c3dd0671 0x17021a7c479076a 0x60c0d9436189ce)) (q (w 0xe3e352882106d3 0xe4627a8191093d 0x1dfc3c589a30f51 0x12221cec01700b2) (w 0xdd627081db06ea 0xf1a1d4ca291271 0x24008830f0626 0x1b6a1d9c33d0026))) (q (q (w 0x4821dac79d0a32 0x66c2d980cf02ba 0x267c1da845911f6 0x14bc27882b9055a) (w 0x941b683650f6a 0x111420883a50f56 0xede28887a886cb 0x18bc0308a590f3a)) (q (w 0xf76433872a8783 0x1fec1d943df8a7e 0x22ca1f2c3c70642 0xf7e26483f707be) (w 0xf7c3d488a91215 0xf941d1878b0546 0x1e9c1b283c10d3a 0x54405d80cd0b62)))) (q (q (q (w 0x19ec208844507ba 0xf0606386550196 0xf0435e82b911bd 0x3341b284450b62) (w 0x22bc35043c18176 0x1ad425e85ed01be 0x14fc058867d00c2 0x1ac435d815107ee)) (q (w 0x1db4302838d0c6a 0xae414886a50a0e 0x20aa030c4110a4a 0x74c1d980750732) (w 0x2c6222841109aa 0xf7628684831385 0x20fc1cc80891055 0x11ac4ad408986fa))) (q (q (w 0x14e429b830b0292 0x342088445120a 0x5241de850e8293 0x5f404483b309a2) (w 0x104422287b507ba 0x25d412c81f68113 0x11441fb81510bc6 0x177c2e585f10402)) (q (w 0x5436e8a530b76 0x149403080b10112 0xae4155822100be 0x1ed429788670522) (w 0x32c06680bb0782 0x2842228411018e 0x1454303405f86ca 0x134429c88c300c3))))) (q (q (q (q (w 0x11dc4e5839b0766 0x14ea044c4110262 0xafc3dd884312b2 0xe644ad40b18112) (w 0x13441d9837d107e 0x104429d853908ba 0x143a0a4c7b5088a 0xc841de83b309a6)) (q (w 0x104423583588783 0xf7c1cd846c87bf 0xc011830b00fa 0xf041e383a7019e) (w 0x10440a482e105be 0xb7e51a84450f6a 0xb863c185190d9d 0x1e4482817d06d5))) (q (q (w 0xdae26a84d305ce 0x14fc28f85e70a15 0xb841fb88e90402 0x138c1b588cf095a) (w 0x272c1c9845d0766 0x32405c847708e2 0x2c416f82bf0262 0x14bc3da84dd0822)) (q (w 0x2c60eb821b088a 0x2c605885150c6d 0x2c405cc1950db1 0x2c620885250f6a) (w 0x2c436185150e51 0xeca058c4110a4a 0x326222898d09ce 0x1aec098c5150d3d)))) (q (q (q (w 0x1ed406485250162 0x1eec0a440b18822 0x14bc28e82750112 0x10443da80c9088a) (w 0x104429040898162 0x1ed404480b90163 0x14e426883b28113 0x104417e82f71396)) (q (w 0x11143da852f0112 0x52646887b48173 0x23341a988510675 0xe9c06780030046) (w 0xe641e382ff02d6 0x14bc208837d107e 0x8e41e821b088a 0xb6417d89930615))) (q (q (w 0x2e401183b30292 0x14bc2088089107a 0x174429c4023888a 0x111423b839b100a) (w 0x14e2044c41102d2 0xecc268808905ee 0x1ed429781691396 0x181a044c4450822)) (q (w 0x234442486250a32 0x18b205cc4770736 0x234442486250a22 0x2e408581670a4a) (w 0x4241ac40b989c6 0xecc1be883f0732 0x30404482bf0172 0x1ed429780c90046))))))) (q (q (q (q (q (q (w 0xf2011c4450822 0x20fc1cc83c71236 0xf6222841106fa 0xf41d984e30769) (w 0x17c01184450f6a 0x1e72011c41106ca 0x221c1db403d8a32 0x11141e783250f3a)) (q (w 0x251202fc4110046 0xc440cf8695097a 0x130c25686ad094e 0x144436940898a3a) (w 0xf3c19280b98a2a 0x17d2060c411088a 0xe342ef85bb031a 0x774126813d002a))) (q (q (w 0xf241d388410452 0x5620883cf064e 0x1e40f7817d0c01 0xaec00a80cf85ce) (w 0x22406088670556 0xc9c19283a71082 0x14bc26a8a290192 0x134429c853708ba)) (q (w 0xf3c19083a90f6a 0x5622284110792 0xf241d38841019d 0x104422283cf064e) (w 0x77411440898556 0x219c155808902de 0x14bc19383a71082 0x14e426a8a290192)))) (q (q (q (w 0x1ed4268853708ba 0xf241e783210752 0x22600a84450822 0x1b62060c5190c49) (w 0xf3c19280b10126 0x540448411088a 0x270200ac02300be 0x2402011c3270642)) (q (w 0x8a202fc101012e 0xccc14640898176 0x1e1420387548127 0x2c61fb83fd0f1e) (w 0x14341d380570625 0x147402c864e80af 0x33e2f2851e8193 0x193c00b82b30e49))) (q (q (w 0x93c292878f0842 0x40434187788203 0x93c112824f0f1e 0x39439b82408203) (w 0x15a084c24d001e 0xcc202bc3a5077a 0x26fa085c3cd0c2a 0x26ec29584e30df6)) (q (w 0x4f63d1878f088a 0x193c0a4c24d123d 0x1e141f9879f031a 0xae401484c10d6e) (w 0x14bc19a87550556 0x1e3c3928445002a 0x1e5c3d181c90cea 0x4f608087a1027a))))) (q (q (q (q (w 0x1de408085130f41 0xacc3a08101827a 0xb5410641018202 0x26fa09ec3090606) (w 0x1fe44df416f89ce 0x219c0cac449087a 0x14443d041dd8566 0x225c0ee879704c2)) (q (w 0x7be0ff803a83bb 0x19d20eec1dd0f1d 0x22b444a87850156 0x1c9408086f30586) (w 0x16bc2f287c503ba 0x138c42540ab8bde 0xf3c51485c7138a 0x1054063855513e2))) (q (q (w 0x23bc463421b888a 0x1e7a13ac6270f3e 0x147c13a8411118e 0x86c32780b10156) (w 0x1c94288879713c6 0x144c3bc40ab83ba 0x2ae3c7870d0156 0x5c327890d0f1d)) (q (w 0x1c9405587a10ef2 0x10fc0b740b183ba 0xae4297852d0702 0x11443c2416f8162) (w 0x111452188e70cea 0x193c06481fb0f1e 0x1bcc0b786b70fda 0x1e8c3d0870d0202)))) (q (q (q (w 0x2c40ee87250156 0x26fa058ca350157 0x14b40ca843d0fc6 0xaac058852f0702) (w 0xf22055c78f0156 0x14ba058c3a3080a 0xad404240c9854e 0x5be02889ee8203)) (q (w 0x204a0cac2b512d9 0xb343bc41dd8156 0x1e820eec78f03ba 0x2ac36a81dd0a2a) (w 0x3c0a1828a8157 0x50c2f482888287 0x18ba0a1c5390a76 0xd401988c113a6))) (q (q (w 0x182c03c807700e2 0x86e28b862483bb 0x2c2d882d711a9 0x182c13ac00d0006) (w 0xa2425585de8513 0xa2600680030016 0xa2431682cd0c41 0x95416b823c8513)) (q (w 0x220c53480170c1e 0x8f601a800d0066 0x182c11e85130c59 0x2c2d882890ba6) (w 0x2c2fb800d0006 0x2022144c00d0006 0x1c4310823d0d06 0x18b4305807900ee)))))) (q (q (q (q (q (w 0x5c1668808847b 0x17dc038807900ee 0x18b411e825b14d2 0x2c2d885df0c16) (w 0x18211ec00d0006 0x225212cc60b04b2 0x72412385bb0582 0xd40198a6904f6)) (q (w 0x6bc28e81dd0c16 0x133428f85ef0b5e 0x184c1f985df04b2 0x1884014861d002a) (w 0x34001800b0b62 0x56144823d006e 0xcc00a85ad00c1 0x5611e860b006a))) (q (q (w 0x2c00a85130ba5 0x90c11e800d0006 0x5630580350066 0x52014c7eb0d89) (w 0xcf200ac60b04ea 0x14bc1c084e3087e 0x17da0eec2b30a5a 0x34001800b088a)) (q (w 0x1e403b85131012 0x90e297823d80e2 0x1bf430289850c51 0x177c12182ab0572) (w 0x2c2f785af03ba 0x181c00a800d0006 0x202428886250a2a 0x1c403c80770a26)))) (q (q (q (w 0x2c00185f683bb 0xfcc3094243801a 0x31c058898b0c3a 0x144431285150c0e) (w 0x1e403b85131012 0xa412cc3eb00e2 0xdc019899907d6 0x5431482c30522)) (q (w 0xaac37e82b30bbe 0xc00585150c0e 0x20241218445001a 0x1c403c80770a26) (w 0xa40de86028053 0xc415982b90432 0x1e428a8607006a 0x101c309402980e2))) (q (q (w 0x2c2fb86c507fa 0x202428886250006 0x1c403c80770a26 0x18a201ac00d14d2) (w 0x14c20dec613098e 0xd5c208838b0742 0xc40de832506aa 0x20242888625006e)) (q (w 0x1c403c80770a26 0x111412f8170837b 0x9640f1810f089e 0x147c1f58035018e) (w 0x20240ee8029037a 0xcc28a85130c0e 0x1e403b80710062 0xc623d8a008053))))) (q (q (q (w 0x182019c4ab0051 0x18a429f860f10ce 0x112419e40298052 0x2c01485f7087a) (w 0x14aa014c00d0006 0x138c0604035847a 0x183c4338607006a 0xa6014823d0066)) (q (w 0xce01485210c59 0x6bc49787490c4d 0xcfc00a822d006e 0x18b413586030436) (w 0x174c00b860f0052 0x56006800b0006 0x2aa01ac4970669 0x12a4055403788f2))) (q (q (w 0x1c625380aa80c3 0x2aa03bc49709f9 0x12040554079834a 0x5c627b80aa8183) (w 0x2aa0d2c4fb0155 0x69c05541bd866e 0x67e0cf80aa834f 0x2aa0eec85d0155)) (q (w 0x21bc05541e390ae 0x86e45f80aa8433 0x2aa0d1c1a30155 0x136c055423d8d5a) (w 0x96619180aa8487 0x2aa0d5c1ab0155 0x2758e8e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207996898847158477818741964804),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,7822252727406787371033),(11,5704785945),(12,49186790657690541945617043362045624329),(13,9408614162702839119897),(16,66498742336053757865033856),(17,8634058128326315778182),(18,990910679573217413),(20,1106041),(21,17047126137),(22,6004321182859828938082193601011720),(23,27038940069582819687243708848268124998504821096452),(24,129207985799341),(25,1769607),(26,13423403111),(27,15369789542),(29,89464347790447414392070149),(30,17047519285),(31,1121496924676415511),(34,1053962173263609884),(36,69823915655417475727016104),(37,31132238197548901095252000),(38,828757450534559877),(42,905323042246541465),(43,69218862436267559652212868),(44,1148483880039546905),(45,16040902827),(47,100066363891861),(48,124258102853734),(49,1582216129874555527191914881269764),(55,65289927305006456155340949),(56,130857051668582),(57,797232803100295327),(59,131407344418919),(60,100616656707686),(62,95668115996806),(64,136900741070892),(65,911162558709727164254541455369),(66,125908846870701),(67,11437373174605591011353),(68,117110337872019),(70,1396172513024958486),(73,124825391300854247319855129),(74,116559843663956),(76,1117023014346924152),(77,117658147291287),(79,77078208442868198284910744),(85,1884262),(87,96718788228420168709431337),(88,990910129816936596),(89,5030493192607359946244923663122552),(91,9150544416351278243960),(92,15302295673),(94,1067476271620522028),(96,15235047526),(100,14765531323),(103,1855553423341846616),(105,1523770),(107,1396146123604959251),(109,1396148323769114649),(112,1053962173800874068),(113,89464679944432381115793433),(116,7969961814929762885780),(117,1148535567019368629),(118,7933050311282644942999),(119,963857191877664914),(120,963870386419859607),(121,963870386419851410),(125,26599578080256386593357832),(128,125908846911661),(131,55617081717386495095152791),(132,8486326532155280400531),(133,586852495510515058780119662724),(136,11363487112520941248532),(141,1117015867252736089),(147,100617462030484),(148,1121519467080892500),(151,1121482073484525593),(152,98967590215724),(153,1945606721976852550),(155,15369412781),(158,58337607600940520563802246),(161,9408695264887715496092),(164,117110270763161),(166,792320314938127971691268382745),(169,116558433525784),(171,193132549993065123368197554182),(173,869290396399902854),(176,14295720109),(183,1148518521636069513),(184,140203773485158),(185,860289793879400594),(186,10920940892388331905032),(189,1053963823068315732),(191,540417582215828345356596821566431277760518),(192,119988322805682997972582406),(194,1053962173263904832),(198,3772827801924709484113824456089625),(199,6287740115727710018373574700695556),(202,15772164269),(203,92363339210797),(204,1067469672537235540),(205,122060489269402),(207,92919941062758),(209,1148542161538850918),(210,140203772993638),(211,100616522457190),(212,9408879910273145839760),(213,8338820134109770432614),(214,5050889508411620883446860113707157),(216,136354743648341),(222,118210990497894),(228,14295670941),(231,860291444220715170),(232,69219378841526530215264410),(234,108208269550728013725229097),(238,15772459110),(239,11437445232199628939305),(240,8412580083309285474341),(241,125908377215078),(242,1053944579265757355),(243,3383611),(246,1008908583326720063),(247,89464680084042320296747013),(251,89070240841860),(254,742796666782169733297973993489),(261,869292046472691846),(262,869292046204256390),(265,869299743725060230),(266,105564995944616),(267,1121512867595190336),(268,15839567974),(269,14094196838),(275,100617461932185),(282,534854781291855219797137703048),(286,140203504746598),(289,1148547663123529830),(290,7010591510957521100953),(300,1062975419899781222),(310,16711688345),(314,855784545454309478),(319,1117021365079736440),(320,10920981453922304860198),(322,139652205051969),(323,1013428677710069956),(327,1148520721598988442),(340,102816485318804),(343,14295720093),(350,130307430506668),(355,529902413682989954691817087001),(358,16711950549),(372,628942758044547122970399940771),(376,792349330744502442657195597849),(390,1121501872479477824),(391,887298196832829572),(393,950348591616016516),(394,1022406185653944452),(396,14765432989),(398,1031445275377049801),(399,11953940565911115702276),(404,89464311009550906924777497),(407,954875284611965060),(408,1026932878649892996),(412,14362935495),(416,122610110759111),(421,99139628415845147576139784),(423,1121523316177936581),(432,1067472971340554304),(433,923326993851793540),(436,89464347812967062064930854),(439,900808995714924616),(442,7221280614359363798183568682098724),(446,1679557),(448,1679548),(454,774708206148550700),(455,6004068663643959707513209691119654),(456,108203030288100960288235561),(458,1121490869510651948),(459,1513254010118275088),(462,540479238646857753),(463,114912656949392),(468,1053961074356355220),(469,12618036868861905264713),(471,981902380739747986),(473,8634067138275356352716),(474,17047519412),(475,17047683173),(476,1062975420973621459),(485,534855084593347405261384892568),(494,68614657812426118185689251),(500,77077138554231571273400472),(518,96718788228421268221042729),(519,136903761911961),(525,16711852185),(537,16040804540),(552,26296534919090384597655577),(559,8227639716775446634521),(575,1148547113099509926),(578,1067479570826682530),(586,15772459204),(590,3800421132488084480041),(593,17047683125),(594,139653480751302),(599,31133566390147654909009961),(609,125352446599209),(610,2048704128861886609078791503609881),(639,7896035226495579521170),(643,103915995889692),(659,136903694753973),(673,1040434329870999715),(674,1764762774112797123438590556241924),(675,17047683157),(677,15089787958356128956422),(678,14610172612439680614406),(679,3449141),(680,3481897),(681,3547417),(682,990910679572750483),(683,2760969),(684,125908310098083),(685,1878015339741216787),(686,1040432131384615062),(687,3481959),(688,117110606307485),(689,3481969),(690,3514697),(691,3514711),(694,3449113),(695,2048741269480400219812491260272662),(696,3514649),(697,17047421048),(700,3252519),(703,3449129),(704,93393688858179925933588505),(706,3547433),(707,3416365),(708,3481901),(710,111229993524735999197642800),(711,3416373),(712,15839273141),(714,11474271148208413655060),(718,3547447),(719,972895731106496535),(720,16711688375),(726,824258248752439446),(727,3547457),(730,3252549),(731,1026909785281298532),(732,1481735960357691462),(734,316946806270213590855927250992),(735,2150158270771006118228631549427716),(738,3383639),(741,963859390498111574),(742,3416421),(744,1148524020670529670),(745,954852191243370580),(746,2941271),(750,810737003167514676),(751,864780198695960640),(758,316949223900419794599369949204),(760,1116981777828708472),(761,136903627808952),(762,729666712316706840),(763,123156175143044),(765,139654688333864),(766,959370085192269852),(772,8818408463377465000094),(774,15238159079970586419241),(776,75263602129241704745992344),(778,1067470223769706644),(780,15772459218),(781,529870376669163829950157144080),(785,564532698138107373520033136656),(799,1053962173263740972),(800,1008916277895307353),(817,386269332112014665571836854288),(818,963880281621602393),(820,7896030721796641939608),(821,1148518521636176025),(835,1144024266716422233),(836,1008923977697665049),(838,13577380161131920351280),(843,569517102317941753621516615705),(851,1008923974476701785),(864,77077212219597481227763870),(869,1053962173263806516),(881,6789181034780523896968),(895,1148544363649523905),(899,1004420378876240035),(904,16711852233),(909,103915996053532),(918,17114316911),(919,67701543152012896275398660),(921,130307497607280),(925,17114579007),(927,15167840403),(929,837764099160416317),(932,69823915646403679268290728),(943,20805238791),(946,954873080286224409),(948,128657491853424),(950,130306758541356),(952,15839223989),(981,8449599696438547857609),(982,1008923977697927257),(983,13208377720715449131055),(984,103366241099929),(986,15839535317),(987,864796144299327633),(990,206718655995932),(991,1117023015085490296),(992,3088705),(993,614065412315172837822090706972),(994,3383607),(995,2629943),(996,118758799507500),(997,3383655),(998,16711590057),(999,15168397459),(1000,16711606453),(1001,136903493353625),(1002,136903493345433),(1003,999917878962200774),(1004,2810137),(1005,13208364209916567019561),(1006,999917878962200726),(1007,869299193029795985),(1008,136901480063124),(1010,130857387729062),(1012,3449209),(1014,136903493329049),(1015,15839486165),(1018,2292130184724847454198364400459796),(1020,15772459196),(1022,15369535651),(1023,2548009),(1024,136903694672053),(1025,1265559879641776150),(1029,38688024583650032807649300),(1031,990912329042010260),(1032,136902688022681),(1034,869295345141883030),(1035,14228553849),(1036,125909249728713),(1037,13909421528067460169760),(1038,96716463911642534359990304),(1039,125358553464885),(1041,14698586300),(1042,136904298659993),(1043,12349513901),(1044,1148519072331456662),(1046,15369781421),(1047,12148121748),(1049,15302557876),(1050,16644735156),(1051,7010586999660439797894),(1052,123153960345665),(1053,1008892082800304153),(1054,14295769245),(1057,1148520721666203798),(1058,14765482141),(1059,140202833797310),(1060,1148522920890466438),(1061,15839568035),(1062,1076457628526428294),(1063,140202632290487),(1065,702632468490493980),(1066,8449581680390569140357),(1069,1925349),(1071,125909249728645),(1072,77078208348275562740187270),(1073,15168364757),(1074,1396172513494884393),(1075,14765531317),(1076,13872528070709319639065),(1077,968375087236694169),(1078,15504023748),(1081,125909249630341),(1082,1396148323769245737),(1084,3468379745758382317593),(1085,125358553636948),(1086,120960037912749),(1087,139646634762305),(1088,1144019862696714295),(1091,16711950537),(1092,140203504681135),(1093,136903627571353),(1094,968378385838825625),(1095,139654688612505),(1096,16711753881),(1098,96718788228421268220911641),(1101,12953493673),(1102,16711688373),(1103,316949223900419812743660830752),(1105,299615645498785259636723654688),(1107,117110337872029),(1109,106115221594285),(1110,1396163717401862169),(1111,7896035226495780937880),(1112,215421214094099937019488895001),(1115,990910129817329812),(1117,316938946591989954306904424473),(1121,1148522920622030982),(1122,995415928669397190),(1124,139653682012364),(1127,140203505017022),(1128,140203639267518),(1129,57430765657765662059315344),(1131,140202565394622),(1132,125905491247267),(1133,1144051206966386752),(1135,990911777406820515),(1136,131407546204334),(1137,1067479020399394868),(1140,12080586864),(1141,123156577132593),(1142,810740296265924657),(1143,8449581680389965389958),(1144,103916398608428),(1145,119686534126683053747281926),(1146,15168397527),(1148,959369537115234457),(1150,8412706208291128754376),(1151,564567156804174040833103331528),(1153,860287594587676818),(1154,17114194087),(1155,1121518367436087494),(1156,13614273622888107343904),(1160,15772459228),(1161,15504023762),(1162,89464679944441726964629529),(1163,986407079945846932),(1164,15772475602),(1165,990910679707459780),(1167,117110337872025),(1168,15369650339),(1169,812122821726039217393512292360),(1172,15975348768584749072392),(1174,188569935462422),(1175,3800421132487614603289),(1176,16711688361),(1177,1121517267924459668),(1178,1148519072331456665),(1180,15705260236),(1182,84628054328772927114387461),(1187,1067448780742549666),(1188,66498890031626628634001542),(1189,7822284272946888998961),(1190,104466155479194),(1191,990909029164441747),(1193,7084378482304959717542),(1195,1148548761897353430),(1198,9408875428666368753845),(1199,140203705983159),(1200,101167352037535),(1201,12550865077),(1205,139653681987788),(1207,101167217713285),(1208,89464680079549715785760804),(1209,90673421260580225223573545),(1210,36574175403855696256901152),(1211,103366375415977),(1212,12953510069),(1213,977398229678620853),(1214,11363464594522804396052),(1215,100617461899412),(1216,96718788228420168709496880),(1217,14765482165),(1218,96718530190178667668627501),(1219,128657693253660),(1221,8449599696438547783828),(1227,14832853020),(1228,316949224232461206070567075881),(1229,130307497541829),(1230,8744788136213570273428),(1231,14295605405),(1233,16711868629),(1234,67103352950434546077606071),(1235,15369347229),(1236,1031440868537892892),(1241,121510262636572),(1242,1031444725688344777),(1246,15369674957),(1250,1053968221517553861),(1251,128657894621388),(1252,1053962173935091798),(1254,139653682012373),(1255,6789226074075802443912),(1256,1026930674324349033),(1257,1148520721598955670),(1258,15705284821),(1259,869299193969451174),(1266,140202431144126),(1267,905319193217540233),(1268,1031444175731179717),(1269,136903694672025),(1270,828762948092846216),(1271,1148518521636069520),(1272,8449599696438547390597),(1274,1053967671761666148),(1275,16711491737),(1276,96718788444595699669458991),(1277,1053962173263577112),(1278,1062975421309165701),(1279,614088081962222872140983599224),(1281,959366237305086086),(1282,64079746890597291390959700),(1283,1148520721666203814),(1284,96718788228420167769858080),(1285,1008923970248450073),(1288,1053963819309236252),(1290,7969817698090406273160),(1291,15302557817),(1292,136354744402040),(1293,15369461933),(1297,136903694655641),(1298,8043627195683057139858),(1299,117110136447129),(1300,120411020501140),(1301,101167217713299),(1302,15839617253),(1308,9150409303412439416860),(1310,8744810659159844683820),(1311,4807495642617344311239762504941724),(1312,4807495642617344311239762504810541),(1317,7464758668540010178839251081625616),(1318,89464975272481545563455496),(1319,100617462063257),(1320,99517144965253),(1322,959366237305086064),(1326,69823841895464978548695174),(1327,15705219260),(1328,74960153085638142573183096),(1329,129757137559733),(1334,77077839602563417458041015),(1338,125354795245596),(1343,130306758541412),(1344,136351522136116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2455115,get4 s2455115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2455115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257213dc4970dfd 0x150c0554289892e 0xa3643680aa8517 0x2aa16ac9130155) (w 0x27fc05542df88fe 0xb9e46780aa85c3 0x2aa17dc7e50155 0x246405541a98352)) (q (w 0xc2e3a480aa85ff 0x2aa188c4a50155 0x157405540498092 0xc9e24b84848647) (w 0x1a5a19aca5d0155 0x125c4704337892e 0x6b624b81ac8677 0x16a055c34f0155))) (q (q (w 0x125c084405b892e 0xa6014862c8213 0x10242e580150a45 0x17d4209841d06de) (w 0x2c00180330842 0x342fb8029001a 0x16da001c00b0006 0xa1c2e9400b8922)) (q (w 0xc4c1f583fb0bee 0x3600185f5061e 0xc3c18a85110015 0xc0fb400b8006) (w 0x21c06f8594802b 0xce152897c8053 0x14bc1c088d70ed1 0x7de39382d111a2)))) (q (q (q (w 0x213203ec00300f9 0xc41b42878006 0xc4e00185d0854b 0x230a19ec0031091) (w 0xc109434f8006 0xd4e00183628427 0xc3a18ac0030629 0xc105430f8006)) (q (w 0xd5600188608417 0x280a106c0030419 0xc0ad43578006 0xd66001894882b7) (w 0x23ba19ac0030669 0xc01143638006 0x15e00180568047 0x2c2001c0030279))) (q (q (w 0x1643d3413d818e 0x9ac13787270ca2 0x25c21b2c1af0a3a 0xdae0c988650ffe) (w 0x24541b7c7110ea1 0x60c01985930aa2 0x1e4400d838b8152 0x106c325851d0e42)) (q (w 0x58435982af0ce2 0xa9c0a143a18f2a 0xabc0b083a105a2 0x16043a841618f2a) (w 0x1c440c181ff0066 0x2a43c889310d26 0xabe325883d0ce2 0x17e42a080e306dd))))) (q (q (q (q (w 0x13744b981c30a96 0x20ec0a7844f0a56 0x16242d482ed02aa 0x87c2c9854f0aa2) (w 0xa6430f87631016 0x1c8400d818303f6 0x192c0b080d3055e 0xb04359841b0a3a)) (q (w 0x182168c7950a76 0x148c01b8271046e 0xce428c878d0676 0x113c29589330e22) (w 0xb4405080a90ce2 0x87429b853b03e6 0xabc390801b035e 0x106c28e864b0d66))) (q (q (w 0x1742a242d18f2a 0x71c21483d50b7e 0x1e0434481c3038a 0x24cc0ed8973138e) (w 0x2b405284dd09c6 0x113c10f852b0142 0x19c42e285870b1e 0x38c1c5857b0afa)) (q (w 0x14643c689bd0f22 0x187c39c87630ea2 0x1c440c181fb0532 0x1c8400d82d108aa) (w 0x192c28e86b3055e 0x1e5420d816101a6 0x1761d186188037 0x1a2407f87d90755)))) (q (q (q (w 0x11c02e87510f02 0xd0411e405d8ea2 0x14ac4ea805d0a42 0x20ec28c878d09d6) (w 0x11544cf86710152 0xad40ca8a5e80bb 0x3fc4838a0a815b 0x16a40b8856d006a)) (q (w 0x23ac29582ed13aa 0x14ec3c682c109d6 0x6bc02385190a6e 0x1c8402c883b00ba) (w 0xa6c3888751015a 0x6c4cf86710152 0x106c325816101a6 0x6aa00dc51d0f2a))) (q (q (w 0x108c12d826f0ab2 0xdc2908523081e 0x2b612d852280bb 0x6e00d851b0ee9) (w 0xda20b0c5150f25 0x6c0b041ab83fe 0x58610983068037 0x56c40a81a1020d)) (q (w 0x51c414410784d2 0x144c3ba4147909e 0x59416982a484b7 0x84c152415b82b6) (w 0x1e40dd416580a2 0x84e0bc823e8377 0x9a600d889b0da1 0xd641e68325084d)))))) (q (q (q (q (q (w 0x11ec23e835713aa 0xa6600d86d10a1a 0x19c441d82a3113d 0x131c1008a290196) (w 0x109c35984e3138e 0x20b4247832b0ea2 0x6c36884911032 0x1dd414c811b0a7e)) (q (w 0xa6628e864b002e 0xaec359818d0ce1 0x1b442988a630572 0xa643c8429b8036) (w 0x1aca14cc2690e42 0x36c17887090552 0xb2417940db8596 0x23439741f983f2))) (q (q (w 0x3f405380a30086 0x154c2f287c50bda 0x7e42cf851f0bde 0x20ec09386ef01b6) (w 0xefc3e285af0ce2 0x17942f7844f078a 0xd4258851f0536 0xc9410c87510c82)) (q (w 0x1e4429f849509c6 0xa641d1801b0da2 0x1c8432580170eea 0xa8c451404384d2) (w 0x36e15c8084811b 0x7e6338883b0119 0x36c359829b8392 0xc743a88641098e)))) (q (q (q (w 0x1b4414c804313aa 0x192c00b87750036 0x10e3c882690e42 0x10c134c5110f19) (w 0x8a4063825a8087 0x10c00d86d104c6 0xa660e4883a8087 0x1dd2152c0bf0455)) (q (w 0x89c0e4864b002e 0x25ba113c01b0da2 0x258c36842af849a 0x18644ea42c98036) (w 0x2662058c0b10597 0x78c12687ad03da 0x31c02186930452 0x20e4431801b0da2))) (q (q (w 0x2c2168c0370f22 0x6c36880c70746 0x16944c287908163 0x1bbc0f688650f8a) (w 0x1a4c1688229049a 0x31c38482950086 0x1e3412d801b0da2 0x2c43d642d18a22)) (q (w 0xa6614c804a8163 0x20e44cc81e30c81 0x1bbc0f682990f22 0x10c349801b0da2) (w 0xa5412d85110f1a 0xa66168864b0e12 0x1e4408d84c903f1 0x1a4c28e803710c6))))) (q (q (q (q (w 0x96c288878d0086 0xa6411382d10c96 0xc741d182ca8237 0x7e4165c6410d4e) (w 0x89c08d84b90f22 0x1a4c168864b0532 0x96c288878d0086 0x3d4165829a8237)) (q (w 0x1e4426485110f1a 0x1a4c12d801b0da2 0x31c11541f98086 0xaac0fc864b044f) (w 0x6c368825b0236 0x7e626688688237 0x36c192803113a9 0x1dd4134801b0da2))) (q (q (w 0x46c359864b002e 0x89e15c822681b7 0x6c368811b0d66 0x1b4206dc25b01b6) (w 0x2602134c01b149e 0x2f42964297852e 0xae4297844d087e 0xa6600d86d10d66)) (q (w 0x20e414b82a50ce1 0x9a437782b911d6 0x6c368811b0d66 0x23e412d42698086) (w 0x46c35982690e12 0x1e32134c01b0da2 0x144428f87750162 0x9a42d487e90a26)))) (q (q (q (w 0x36c3a884cd1072 0x1dd2021c0430d26 0x10c32580170532 0x218c4ab40438236) (w 0x10fc26884d30f2a 0xacc296852f13aa 0x6c36880430e42 0x2c612f82248087)) (q (w 0x10c12d40db8566 0x10c44e87928087 0x209a08dc01b0da2 0x1dd400b864b04ce) (w 0xe0429680bd087e 0x1b440eb82b90a5e 0x1e4c08d87210036 0x145c3ba40bd8086))) (q (q (w 0x6bc02c425b8f1a 0xa66262836e84d3 0x28fc29c80d30582 0x14b44ea843f09a2) (w 0x1acc3c6852f0702 0x1e541348693017a 0x1fb432581c91076 0x1c8400d86d104b6)) (q (w 0xa6e02187930236 0x9a434981ed0531 0x192c0e4883b0f2a 0x1c8400d86d10fda) (w 0x10c3c980d30236 0x131401f856e8533 0x20041f584170ea2 0xa6c15580d30532))))))) (q (q (q (q (q (q (w 0x1a4c0c381c91076 0x96c3f6864b04d2 0x1e4405e86b30402 0x1c843ca801b0da2) (w 0x1e3402187930236 0x1f8408285ac807f 0xabc08485f70e0e 0xa2451189f71116)) (q (w 0x99c3ca87d300ba 0x1e4c01f801b0da2 0x7b424e41058086 0x108c3a881050dde) (w 0x288c02e87810d26 0xb2444589f70fa6 0x1c8400d86d104ce 0xfc02187930236))) (q (q (w 0x22c43e886ee807f 0x100c09480eb01a6 0xa8c13488eb1076 0x19c43ca80bd0d66) (w 0x192c00b87750392 0x1b440218793007e 0x148408d87210036 0x5f200dc0430f26)) (q (w 0x1042a6403f834e 0x210a020c17f036a 0x82403e404381ca 0x33415440bd841e) (w 0x4164a5877a81d7 0x46e1c283890931 0x6a094c0170eb9 0x5fe3b5817d859a)))) (q (q (q (w 0x17541e941ed8a2a 0x17141e9411b8236 0x12ec2dc83488413 0xe1c1c28383008e) (w 0xa26423801a84b7 0x1d7214cc8250035 0x1daa0f6c1ed0a36 0x107400d429b8a42)) (q (w 0xb26443801a854b 0x6a165c1290c89 0x14fc3b342cd8f6a 0xb4e289875c85a3) (w 0x6a12cc4e904b1 0x111400d42f1887a 0xc96208801a85e7 0x6a1a0c4130035))) (q (q (w 0x108400d43498812 0xdbe20a801a86d3 0x6a1c5c4650035 0x58c00d43a18896) (w 0xe9e223801a82c7 0x6a1ccc3990035 0x110c00d43ab8892 0xefe22d801a877b)) (q (w 0x6a1e0c4590035 0x11a400d43d388ba 0xe6e1cd801a87bf 0x6a1f2c41f0035) (w 0xffc00d43ed8816 0x5a60b4801a87e3 0x6a1fcc43b0035 0x57c00d43ff88ae))))) (q (q (q (q (w 0x5760ae801a82bf 0x6a0acc1590035 0x59c00d416b82d6 0x101623b801a82cf) (w 0x6a203c46d0035 0x11cc00d440988e2 0x103e237801a8817 0x26ca00dc4750035)) (q (w 0x944001441185e6 0xe4625a83908007 0x14ba049c3f50125 0x1056169841385e6) (w 0x7b4364841b8566 0x107444e876a883b 0x4a220ec1ed0d92 0x20442908645082e))) (q (q (w 0x1c643b581ed0d92 0x78c3114129883a 0x1b403580690a22 0x4a41af835d06b6) (w 0x1d742898128882f 0x1743224129882e 0x148c1308719002e 0xbcc3ae85170c46)) (q (w 0x1b403580690a5e 0x1b241af835d06b6 0x10543b5441783da 0x5fc3ae4415882e) (w 0x10541598719002e 0x228a0bfc1ed0d92 0x5fc1fe8767098e 0xae4355829102a2)))) (q (q (q (w 0xaec33182b30e32 0x1d2c0f686c9082a 0x1ac1ad835d0252 0x5fe1af806900da) (w 0x3543b083f307b1 0xe1403c832310d6 0x7b4364824d070e 0xfcc446861a87b3)) (q (w 0x1a2c206851f0582 0x2604373824d07b2 0x176c2e285af0fd2 0x14fc34685d90bc2) (w 0x1b40358069098e 0x1b241af835d06b6 0x288a034c20103da 0x1a43b5806b86d2))) (q (q (w 0x1c6415c86ab0522 0x105415587010566 0x4a43a581ed0d92 0x1a63b3817f0c8a) (w 0x1b603484b10ecd 0x1d9c0cb853f0b79 0xae438c86ab144e 0x1914179841310ce)) (q (w 0xe0c1f783f70eba 0x7b43648389070a 0xe14104412980d2 0x4a408d417f870e) (w 0x1d841c3838500da 0x5c38c406d80d2 0xe2c322875d10ce 0x7b436483690682)))))) (q (q (q (q (q (w 0x64c49683da8237 0x4a632280df00b2 0x149c51186e70e32 0x1b43b5811b1002) (w 0x7b43648387070a 0x33a036c0690ec2 0x1b43b740cf82fe 0x12dc16880ce80db)) (q (w 0x1a41f583250e96 0x8044848500819f 0x14ac26e87670962 0x104c14882b90d56) (w 0x33c204814b05a2 0x1b241c4838305e6 0x33e169806903da 0x46e1b483410595))) (q (q (w 0x200451181290dcd 0x33c3b5876f0236 0x7b43648387070a 0x149c38c40cf80d2) (w 0x1a2a08dc1ed0d92 0xa943a5825b0f9a 0x7b4364811b07d6 0xa64322411b80d2)) (q (w 0x7b436482610236 0x1d8403680cf0e32 0x33c20d87188237 0x104a067c1ed0d92) (w 0x33c3b541298566 0x1b63b0806d0236 0x33e2f085af05dd 0xae435582010a12)))) (q (q (q (w 0x7cc19d852d0522 0xefc29d85370582 0xe0c29f84b10ede 0x1b40f686c90712) (w 0x1a6034841d0e32 0x1b41f683f10595 0x1d9a036c41d0e32 0x1a6036829b00d2)) (q (w 0x1b6204808f080d 0x1f2047c3a311fd 0x5c352411b82be 0x10c4287417f8c6a) (w 0x60c2c08032832f 0x1ec039403383fe 0x7b628d866c80e7 0xbea104c0e505c1))) (q (q (w 0x1a42a6425b80f2 0x63e034818e8537 0x18a165c0690a89 0x1a40ab406380d2) (w 0xb4603488f282af 0xba169c0690b7d 0x1a4020402f80d2 0x1a61a485208083)) (q (w 0x1c72170c51b0d85 0x24e2170c2e102fa 0x26f417982fb9222 0x101c1e083b286b7) (w 0xd764de82f31222 0xd7e101853f05e9 0x251a1c1c33510c5 0x48e0918a2500f6))))) (q (q (q (q (w 0x14ba019c0a90065 0xd2419c43858822 0x2543364387854a 0x1c7414f82a10d5e) (w 0x14dc1e080e0812b 0xd24163874c8543 0xe040bd42c7854a 0x5ac03e417b8a5e)) (q (w 0xbc4297438982be 0x14b415c819887b3 0xae429641998572 0xfbe3e886ea87b7) (w 0xc0220ac3bf07c1 0x57c0b5820b0626 0x105e1e9853a8627 0x47c169441b85ca))) (q (q (w 0x1ec4323411d823a 0x1df208fc77f04d2 0xec0c742d380d6 0x16942d487c50afe) (w 0xcf417686eb00fe 0x5440a182c105ba 0x80439881250546 0x1dec1c284bf0d5e)) (q (w 0x1a3c16986470332 0xee155877f023e 0xfba08fc87b05a5 0x1df401d87050586) (w 0x18a0a1c77710f6 0x13140aa8151029e 0x12240e1831b0286 0x17340ec81db06ea)))) (q (q (q (w 0x1d3448a857d0b0e 0x80426f86170592 0x61c01d8705052a 0x1dec25f81990d5e) (w 0x1df4134868f0eee 0x47c323887b0efe 0xee43d877d042e 0x382031c3ab0a55)) (q (w 0x1df208fc2f10756 0x1f1c20641438fa2 0x1df20c7c2c303be 0xb1c29041db8a46) (w 0x50c37587cd0d1e 0x1df40ed82670c8e 0xe1c152830a83b7 0x1f340ed82178a42))) (q (q (w 0x50e01d877d0286 0x3820edc4dd0431 0x6f60de88f5047a 0x285420282f1075d) (w 0x6a4029839b02ce 0x1dcc1fb8647049a 0xdc0a1850f037a 0x14e1f5803b04b2)) (q (w 0x14dc155815d0c11 0x5ec43384090a76 0x6a61b682f10782 0x14ec036813b02d9) (w 0xbc41e081a90042 0x5ec07082b30556 0xec12c805303ba 0x6bc28f877f07d6)))))))) (q (q (q (q (q (q (q (w 0x860a1877b0992 0x13cc3bf81dd0541 0x842f585630a06 0x1abc0ff803b04b2) (w 0x50c3bd84c90332 0x5ea010c03b03b6 0x14fc38e81dd0566 0x14e0a1877b0076)) (q (w 0x74c005819f11b1 0x5ec07082ab075a 0x86401b84e30a1e 0x21cc0a181990346) (w 0x86401b849106fe 0xec02980210d1e 0x69c502400b8efe 0x86157886b01d2))) (q (q (w 0x384029c4e900c5 0x6a429b817101d3 0xec1f6877f077e 0x4ec12680208277) (w 0x138c0bd402187da 0xec15587710277 0x14b40bb81ce82db 0x138c12182e705be)) (q (w 0xb04067850282ef 0xf0429b853b09e6 0x14ac26e84e901c2 0x1c74082853f023e) (w 0x1c140bd829d0566 0x664357816d02ee 0x1d34263866d0076 0x1dfc0a1877b0016)))) (q (q (q (w 0x8600580210672 0x33e159813b0b21 0xff40b6818d0e3a 0x1d3426380210c8e) (w 0x664357866d0016 0x2e0a1877b0076 0x8609284110631 0x2a09dc16300f9)) (q (w 0x138c08f400b8042 0x33c01d41638a5a 0xec0b1852e819f 0x158c2c6853682c7) (w 0xbd43b985ab077e 0x1abc0c6815107ee 0x1dfc0a1853f0962 0x41438e877b0016))) (q (q (w 0x1baa0b6c199019e 0x98c126868f031e 0x19b4382816d0c8e 0x66435782bb0556) (w 0x33c38e853f0016 0x58c14881430ef6 0x14ac516811e82c7 0x58c26e803b02ef)) (q (w 0x14dc171833a82c7 0x13a407081970a76 0x174c23e884b09c6 0x1bac3bf8109055e) (w 0x664357868f031e 0x33c38e853f0016 0xaac38281430ef6 0x42601d8163044a))))) (q (q (q (q (w 0x1ec0f5810311a5 0x7940e981b900ea 0xd9c197849480eb 0x67402a88d900ea) (w 0xaac09382af0ba6 0xf9a03aca2b044a 0xd41f98773077e 0x3541f580550e9a)) (q (w 0x8bc118851f0316 0x16a43bf87c50fd2 0x1bac14b82c30b4a 0x19b4382810900ea) (w 0xec11282bb0556 0x664082800b0962 0x1dec067871d0a7e 0x5da005c1630286))) (q (q (w 0x84336816d09ba 0x1abc4b18705052a 0x191c01d81630332 0x2e067871d0016) (w 0xd241f04021902e 0x23141f4403b877e 0x7c00e821e80ab 0x98c14c8546803b)) (q (w 0x1dfa00fca270efe 0x226c3954075923e 0x7c32a80170207 0x19ec43f8894820b) (w 0x21c3e285a50392 0x1e2c3e687a90586 0x1be4082877f07e2 0x1c4a084c01f0caa)))) (q (q (q (w 0x4143bf810912f6 0x58e288879c8213 0x6fa0b6c687063a 0x62c0b680ff0072) (w 0x15b4043822f0f16 0x22542d285a90f8a 0x21fc32a81510586 0x1be400f83c90142)) (q (w 0x19ec4b187130f52 0x1f34082877f114e 0xa207fc72b0212 0x8a43c580a107ee) (w 0x1954082877f0746 0x3fa014c6f9003e 0x19ec0a8802905e6 0x19544b18713114e))) (q (q (w 0x1ea4082877f003e 0x1dfa014c72b0f9a 0x73451240ff85e6 0x41407f4109887e) (w 0x1e2c1f883a881ff 0x1e7404384e909c6 0x22542d285110f8a 0x19ec110887f0586)) (q (w 0x1dfc0e4852b0a5e 0x1c4a0b6c6550f52 0xa407f816d1306 0x41437c801f0e56) (w 0x22ea014c89b0f9a 0x17cc33440ff8586 0x33405d8015076e 0x195408180170efe)))))) (q (q (q (q (q (w 0x49c014824b003e 0xc9419841058052 0x3c05d8359079a 0xd04400416d800a) (w 0x2ec174801482ef 0x4143ce8127019a 0xbac00b877f044a 0x1954014824b0206)) (q (w 0x2f44a9401f803e 0x96c0dd896103d2 0xf14115402980f2 0xae429889cd0062) (w 0x3341a9403189d6 0x206c3de40bd8176 0x41615d86d68207 0x4600880130245))) (q (q (w 0x1552009c4190f55 0x1e9a091c36f05e6 0xbac360817b8a76 0xe84297418d8f4e) (w 0x4c1cf8406832f 0x57403e401386de 0xe8c20a419982ce 0x226c36b419f87e2)) (q (w 0x41c02881608347 0x1df2083c2570372 0x1f7c03e40b7816e 0x9120b0c0e70476) (w 0x95c083820d05f2 0x582083c15b0006 0x702083c1070342 0x594001824105f2)))) (q (q (q (w 0xe0ad810704ae 0x27b2083c36f0225 0x44e4f7805104ae 0x4520adc20f0381) (w 0x9a0b0c05102ce 0x19ac36d4027865a 0x5841b7883482cb 0x6742ee80e513de)) (q (w 0x95c36d829902ca 0x95c14c8a8082c3 0x24272806482cb 0xee41de83a702ce) (w 0x27c408b8027074a 0x1b341b780c510aa 0x95c0b0804f02ca 0x1b62013c0b90013))) (q (q (w 0x2441980270faa 0x9e29f86d68013 0x22032c25702b5 0x273c03e40098a2a) (w 0x39e12b80e702b7 0x4541b489ef0f51 0x95c032800901ce 0x59c0ae815a8013)) (q (w 0x1d2004c2570012 0x19612689350a26 0x1ea4073c24d0531 0x196126893500ca) (w 0x26620adc0a10451 0x1f442a341618a7e 0x1ad203ac24d00ea 0x102a0b2c5110572))))) (q (q (q (q (w 0x27ba0d4c3c105e2 0x1320dcc19d0dc6 0x17c43d489ef04ae 0x95c0b781b8809b) (w 0x2d4004416f8f52 0x3944f78051021a 0x5bc3d48257009a 0x1ea40b389ee8013)) (q (w 0x20d2004c69b0012 0x20d2026c0c3018a 0x13408b836f14a2 0x59c34d804f04ae) (w 0x13634d87a913de 0x17c405b80e5020d 0x27bc0288257033a 0x95c0df877d0f52))) (q (q (w 0x13e3d489ef00a2 0x95c0218a61140d 0x28ac2f840438f52 0x121c0d840b584ae) (w 0x44c3d4404f809e 0x14b417887be816f 0x39405982bf0a5e 0x1e6c05b85f1016a)) (q (w 0x27bc0288257009e 0x13400180430f52 0x1ea2001c0090d36 0xb5c3d4400980b2) (w 0x1361f883828087 0x1ca400180090ca5 0x261d189208007 0x83412881470f51)))) (q (q (q (w 0xc1a027c69b0006 0x10c4eb405182d6 0xc1a021c69b0006 0x1ea416b80510236) (w 0xc02181a104a2 0x1af2001c69b009e 0x9bc352863504d2 0x10e35d85231262)) (q (w 0x1482027c2f311f9 0x18d435d805186d2 0x1aec0bf80808167 0x122040c0b301ea) (w 0xcfc49785210682 0x28f2024c1af07a2 0x146c34f40b589c6 0x2cc497867d0f9a))) (q (q (w 0xa9435483490d62 0x1aec3e483410d5e 0x1aec04082eb072a 0x1abc28b86b48167) (w 0x2de35d87c90682 0x2dc29182550615 0xb243e483870682 0x1aec04080b30086)) (q (w 0xd64040c1310087 0x10a059c2f30436 0x14fc35c40b78a26 0x3160a4869e8187) (w 0x10c192836302c9 0xffc0cd40e592ee 0x143c10983dd02e6 0xfdc17986b10746))))))) (q (q (q (q (q (q (w 0x1ae2083c04307d6 0x54083810d92ea 0x8a44b18291019a 0x19640a88089044a) (w 0x19f40218635114e 0x158200ac6af01ca 0x432044c6590a0e 0x104c0a880430522)) (q (w 0x394044867d0c6a 0x2dc35786a5018a 0x88429740898d3e 0x1ac41d183c901cb) (w 0x2241f583f705e6 0x31400a86350086 0x1a9434f80b70d5e 0x2261f880b2802b))) (q (q (w 0x22401a83f10829 0x13fc110810a8113 0x3c003847d02f2 0xc9c24583cc8167) (w 0x104c16680b306ae 0x3d4059c50f05e6 0x52431a40898112 0x144435a40898112)) (q (w 0x10c04482d5018b 0x2dc35780150d7a 0x22bc1ab40898d3e 0xe8c1258229018e) (w 0x14c41488974820f 0x19641dc81510d72 0xe9402181c9016a 0x19f40a48635018a)))) (q (q (q (w 0xe8c35883f3020e 0x1abc35280430112 0x54354869f016e 0x10a00ac0430a2a) (w 0x145402140898a22 0x42e1f8891a816f 0x2dc34f89790029 0xffc0368012802b)) (q (w 0xe8c19582cd016a 0xe8c17988fd1236 0xfcc1fe86b10c6a 0x4e19f804307d6) (w 0xf22040c0c70101 0x2d4295410d86de 0x43404486b5074a 0x1cec45640818102))) (q (q (w 0xf5a044c0150d42 0x4362cd83330ace 0x4c2878089006e 0x1ac406f83a50782) (w 0x20431a880f07e2 0x1a92044c0150d42 0x1a7c44d86b90a7e 0x10c25b88690a2a)) (q (w 0x11f41ac81308227 0xf0c28783a50086 0x271435e83a50112 0x44c04985e48113) (w 0xe3410d892f0cfa 0x20431a80bb019a 0x1ac409880150d42 0x20602183cd0216))))) (q (q (q (q (w 0x2041d289bd0c7d 0xfc447e40818112 0x20406240898746 0x65c3a140818086) (w 0x1a8413e89810522 0x24e02180c3002a 0x141c44a8a270c69 0x14fc00a86a10586)) (q (w 0x24c101867d0086 0x24e0f186a8802b 0x10c20980150261 0x144c35740158d72) (w 0x560218015018b 0xfac00983630d51 0x1abc35c84b10a3e 0x145428986b50d3e))) (q (q (w 0x542d487e90a22 0x4e02180c30086 0x1abc21f80810125 0x10c05a84e30a26) (w 0x1ad40098218802b 0x1ad400a80430a22 0x4e00980430a22 0x104a00ac3a10631)) (q (w 0x145400986a311e2 0x31c1e740138086 0x4e00986ae8103 0x1eba00cc0191499) (w 0x144c00940938f96 0xc944da40138086 0xe8c1f883c8816b 0x4c09486a48187)))) (q (q (q (w 0x10a009c0b70d3e 0x65a009c013018a 0xc37b4043856e 0x3161a08524816f) (w 0x2672089c5150d85 0x138c2748185074a 0x6141d2899a8237 0x177a098c4e309d2)) (q (w 0x46c05d80cd0ffa 0xb3408985290262 0x44e0ac813a819b 0xbc41d58a2d0309) (w 0x148a08dc4eb0a56 0xfc43eb413186ca 0x51e15584128277 0x4a0acc5110ce5))) (q (q (w 0x5a41814165856a 0x15ea0b3c2b304be 0x16920b7c2810c1a 0x20ca049c9f90126) (w 0x121c0b9c5210682 0xb9c11b82de82f3 0x5c0be86cc82ff 0x1b41a7853a833b)) (q (w 0x3f20d0c3c107f2 0x238c16640fd9006 0x6760ce86c28363 0x19fa0dcc7cb0fb5) (w 0x6ee11689310092 0x6740dd81790da5 0xd2436782a50d8e 0x5e42d086be82f3)))))) (q (q (q (q (q (w 0x18da0bcc521033a 0x1b20bcc17900a2 0xd740d8839f0782 0xf2a036c9bd05e6) (w 0x101a0cec4030746 0x246c1df87d7069a 0x1b1c36d81bb85e6 0xfec1fe86cf0d9a)) (q (w 0x5e436c83eb07ee 0x6fe186863c837b 0xc520e0c0590c65 0x5c32640c18182) (w 0x1c40b88022839b 0x1c619a83cf101e 0x1d320b8c3870a41 0x1eaa0e7c77b0996))) (q (q (w 0xeac13f41d3874a 0x144c3bd41db85e2 0x79617889f483bb 0x1b1a013c0270a3d) (w 0x2e436b84c703c6 0x5e441a81790db2 0x7a425886d683d3 0x1b6401381790db2)) (q (w 0x37c086402782f2 0x146c0bc410d915a 0x27a0f5c7cd03d3 0x7ac13882dd13ca) (w 0x260c29584e913f6 0x143a04fc6470192 0x10b4217892103a2 0x286c155838113f6)))) (q (q (q (w 0x74603486488193 0x148c04f80c903d1 0x27ea04fc64710b6 0x1952064c2f10756) (w 0x6ac2bd87cb03aa 0x3220f4c193096a 0x191a0f5c52f0ff2 0x1484106c3410a2e)) (q (w 0x85c0f48632841f 0x95417b826b0c72 0x4c29083410ca2 0x7ac1598637056a) (w 0x7a6291820f0c9a 0x19540f5809f057d 0x27e10e81d703d2 0x27c107c5170c99))) (q (q (w 0x1eda04fc3b1024a 0x102c030839f046e 0x1dc0898523006e 0xf0429d853703e6) (w 0x193448884e913f6 0xe84422852b0a2e 0xf4419c809f0c62 0x7440f48655067e)) (q (w 0x148c1278216813f 0xf9c0a280ec8227 0xd241df82890076 0x18e4161849d0c92) (w 0x18ec08980350fa2 0x7ac3e682ab0c66 0xcfc04f8637041e 0xec40f4863d0caa))))) (q (q (q (q (w 0xec16486428077 0xec0be86468077 0x27e4d282888077 0x13ac31b82cd02a5) (w 0xee01d8013026e 0x32629784e70191 0xee01d820d0c99 0x3261ed82b90191)) (q (w 0x194a01dc03b0a41 0x3b631b803b0a2a 0x144432640c98192 0xec32981eb02a7) (w 0xec289865283a3 0xf041d2843683d3 0x46427484e313f6 0xb3428882830c9a))) (q (q (w 0x79c0f4864705e6 0xa4432a82ef0b4a 0x194c29f82ab0c76 0xacc31e82010076) (w 0x32400980ed03a2 0x191a064c2c10ca2 0x54a076c6530a26 0x14ec1e080ed06b6)) (q (w 0xec32986550192 0x3b615c80128193 0x175c2ce80df0465 0x54e0dd879c8233) (w 0xbcc3c183f10112 0x14443ed87770232 0x2260c984b90a26 0x3220e8c5110f31)))) (q (q (q (w 0x146436640898112 0xc743ab41e78016 0x15ea0f4c2f30f0e 0x30a0dcc4b90372) (w 0x1e1c1d183f100de 0x7a419f803505e6 0x1be044822d03ba 0x4c08080cd0109)) (q (w 0x64c19481ff0406 0x1d3c0cf875a810b 0x2d41ad4101806a 0x21617980850202) (w 0x22404285130041 0x8603780c90372 0xc7401a819f0d0d 0x26f417d406f85e6))) (q (q (w 0xbcc0378665016a 0x216005883480df 0x64c25c81190935 0x1f6a010c0c90042) (w 0x219425c85990abe 0x40600586cc8113 0x46636b80db0041 0x29fc3b682c3095d)) (q (w 0x28a44c1852b0e1e 0x1dec1b782f3018e 0x1b5c08c87270a26 0x4a08cc0210a2a) (w 0x81404141e98552 0xe5c2ab80188107 0x224160830483d7 0xad4010816903ea))))))))) (q (q (q (q (q (q (q (q (w 0x4640ff8013040b 0x33415c8834841b 0x1c8c275852d0a3a 0x80c0ff8013041a) (w 0x7aa106c5110232 0x140c2848373068a 0x1f6c3e585d90106 0x3d40c984b90a3e)) (q (w 0x292a0f5c1b90042 0x14241a180190aae 0x1f2c2b1849f0106 0x8340f585e50bd6) (w 0x8407a81930972 0x1c7200cc1b90232 0x144c10286c3044e 0x80c0ff80130a2a))) (q (q (w 0x12e40dc8019036a 0x6608c80210326 0xf6c29782f106c1 0x46c39140838572) (w 0x6e40d5411b8a32 0x820f5c1930972 0x25c08b42059456 0xdbc40b420f822a)) (q (w 0x46c1c742138042 0x84c10781690d86 0x8140dc81b50072 0x83429f80210326) (w 0x46e00c81190972 0xdbc1098513019d 0xad403940cf8042 0x3cc0a283070606)))) (q (q (q (w 0x6bc11680cf022a 0x6d401c811b0042 0x83425c81930372 0x3cc0a2841680e7) (w 0x516289871c819f 0x1cac067811506de 0x6e40da803900e6 0x840c984b9045a)) (q (w 0x6408c820d0a7e 0x146436140738236 0x8d406680c70e46 0x144c38e836f0826) (w 0x5a40dc81b50072 0x12e4116811b00e6 0x83429f80210326 0x104a039c0190232))) (q (q (w 0x20c0f08145019a 0x6bc116851d04e6 0x1cc00c81190a7e 0x12e410681b90366) (w 0xa0436940198326 0x33e0dc819303d6 0x1cc00c825f102d 0x74c036411b8042)) (q (w 0x7ac06786db11c6 0xb3420982b50026 0x97c109811b05e6 0x1cc08c80210032) (w 0xb0414486da8033 0x1b628a80190112 0x222010c02101b6 0x42010c0211102))))) (q (q (q (q (w 0xe043fc842f0742 0xaac4a689830ee2 0x1b404482c1026e 0x460b180210e26) (w 0x4414482c10111 0xb0439680118032 0x662f287c510ca 0x6444081670db5)) (q (w 0x17943e288650582 0xa2438f40198a2a 0xb0431e888101be 0x7d402080128043) (w 0xf7c4e4830509ce 0xacc2c888670702 0x37c28a87350d9e 0x8cc43a80c901ae))) (q (q (w 0xf041df822d0ebe 0x144c00540418a7a 0x1b6c159841300db 0x6401080410a2a) (w 0x161400884f30972 0x64c11981df0bde 0x1f1443282cf0582 0xf0436d40118bca)) (q (w 0x20d417981b10812 0xacc00cc5150a3a 0xacc05c402182d2 0x104c3bb40218042) (w 0x1ce28880418a26 0x8403980b10031 0x18da00cc3eb02d2 0x1bc0804021837a)))) (q (q (q (w 0x12e428985150a3e 0x1cc094877680e7 0x145428f80190042 0x12e400885110a26) (w 0x1d4c0a987828033 0x1ce28885130eee 0xfdc039806f0015 0x841f5851303f2)) (q (w 0x12e4008851f0a2a 0xa5c3de40218192 0x4c47685a5134e 0x2e40ef818f0f8a) (w 0x4428a81af0d86 0x33411540118032 0x89c009818f0e46 0x642888011018e))) (q (q (w 0x144c28a81010042 0x10241bc839e8023 0x88a00cc3690036 0x1e9428a86d7020a) (w 0x14543d2401b8262 0x2fc36b80218262 0x98c474401b8036 0x6e09887a50036)) (q (w 0x4c43d285150209 0x194400b877b0ac2 0x1e9428a86d70036 0x6e02187270262) (w 0x41c093892114a9 0x295408588ae80df 0x1bc278861506fe 0x14ac083850f09a6)))))) (q (q (q (q (q (w 0x1e9428a86d705e6 0x632037c0f50262 0xf040cd817b0282 0x1ce179852b0e66) (w 0x166c2b8815b01f1 0x1b5c1fb808701be 0x6c33b81510a2a 0x13a00dc1310f4a)) (q (w 0x1e1c1f883a30376 0x1bd43d380730036 0x6e393870f00de 0x1e9428a891f0dad) (w 0xae400d404f8262 0x145436b804f0ca2 0x1e940ee81310f4a 0x1cc0e8401b8262))) (q (q (w 0x194400b877b0f4e 0x1b5c00d82630496 0x4c43d287270a2a 0x5c3d886508037) (w 0x145436b84130ef6 0x6c027c1310f4a 0x7cc03b401b8e4e 0x6c01081a280df)) (q (w 0xa9c0fb852c8037 0x863d3801b0e4e 0x145436b82ab009d 0x6c09887a50042) (w 0x8615880128037 0x4a027c2110025 0x13ac0094073855a 0x2c627780128113)))) (q (q (q (w 0x13c2066c1cb0025 0x139c00940cf83ae 0x19e0eb806681af 0x4a06dc82f0025) (w 0x22ac00941058416 0x46e1aa80128233 0x4a093c1d70429 0x286c0094129933e)) (q (w 0x26604c80128263 0x4a0a0c8df0025 0xa2c0094145832a 0x15e02b801282a7) (w 0x4a075c0eb0025 0x4dc00940318062 0x56e43e8012826f 0xaf20b3c3130025))) (q (q (w 0xf6c009416983ae 0x4e041801282f7 0x236c041c17d0509 0xda4142418d84ce) (w 0x1caa0c7c0c50a4a 0x4660c6818f0232 0x98401081670235 0x73439140218232)) (q (w 0x4c00b800a8233 0x148c13384130076 0x18c2009c0ed0042 0x502010c667066e) (w 0x1dda08dc3a50776 0x6c34c41198232 0x14841b4803a8037 0xbb407b83d68077))))) (q (q (q (q (w 0x17142c785a90222 0x6dc2bd857d0afe 0x3de149818303f6 0x1be434e892f0eb5) (w 0x50618b834a8223 0x19ec13489f70c61 0x59e498851d0cc2 0x7b20c6c5190ce5)) (q (w 0xefc010418f8e22 0x14ec0b38657031e 0x59c10e827105ee 0x1fe40c6418f8cf6) (w 0x14bc1c0827b008a 0x59c10e8271031e 0x12d40b7418f8cf6 0x1544f4416f8326))) (q (q (w 0xd420183a3033a 0x5bc33987110042 0x19740b386570cee 0x198400b866d0026) (w 0x18c40c7817904c2 0x2ac14640218cf6 0x860108167042e 0x6340bc405594ea)) (q (w 0x8841e740ab8042 0xc5c1a084130822 0x38c2be85cd0912 0x4c0ff84df030e) (w 0x19b438886670156 0x19cc25f863100aa 0x59c32b86770042 0x64449485d68043)))) (q (q (q (w 0x7418f40558722 0x1594491834706e2 0x762be85830b1e 0x60416580a501f5) (w 0x7448a81750312 0x5540a7829b0b6a 0x11c02a83f5002e 0x4bc330401d8406)) (q (w 0x144318802104aa 0xb043e581d48043 0x60c0d5836b0af6 0x8429140a58326) (w 0x8428986788043 0x8428886788157 0x145432d40fb8ce6 0x81c09a8156825f))) (q (q (w 0xb0c4c082310f86 0x16bc2f287c50bfe 0x19e429f87bd0bde 0x1f043de41358042) (w 0x197c014865d1302 0xa4428389630402 0x8433c853f044a 0xa633b80fb0cc2)) (q (w 0x8fc0d383570451 0x2614206865d0582 0x16bc055866d0a7e 0x8433c87bd0bde) (w 0x198433b89630cbe 0x892014c0290cae 0x562014c0290a0e 0xb4023866703c6))))))) (q (q (q (q (q (q (w 0x93431882d10af2 0xd7c4c080af0cba 0x16bc055866d0bfe 0x14fc3de85ef0b0a) (w 0x80c01086790992 0x2ac2fe866c805b 0xa432f802d0522 0x33401f40af8cc2)) (q (w 0x2ec1ab82790182 0x2bc0f480eb018e 0xa4055866d035e 0xd5a01fc0210cee) (w 0x14ba057c1e902a6 0x19bc1d182ff130e 0x2bc32f80870a0e 0x98c12586310cba))) (q (q (w 0x2ac336803f0cae 0xa43de85e50f8a 0xfe33080210cf2 0xb432e824b0cad) (w 0x17bc2d78295130a 0xb601086790f7a 0x2842057c0e50051 0x2ac33680af0212)) (q (w 0x19dc01f802d0cbe 0xa4110800f0cc2 0xb432f82ab0456 0x19840148677007e) (w 0x2bc1ab822a815f 0xfc016865f0556 0x2ac33686610cee 0x8433c812f0052)))) (q (q (q (w 0x8428a86788053 0xe4c0d4867a805b 0x138c274850b008a 0x8433c84b109ba) (w 0xfc166866c807f 0xa7c081814b0156 0x17ac2b1853f0402 0x8433c86610f7a)) (q (w 0x19e201fc6770052 0x2ca057c02110a6 0x2ce01a819f0292 0xb0c049810d0269) (w 0x19bc1f980b30cba 0x197c3338035033e 0x51c14883a5016a 0x26f41c284e3008a))) (q (q (w 0x1984057866d059a 0xa405586770962 0x196c33d80210cf2 0x141c1154029807e) (w 0xb6014802d0cb6 0x19b44fe80570a1d 0xd5c097403f8156 0x8433c803f08fa)) (q (w 0xb401480ab0cda 0x19e40ac80290112 0x219c09740298042 0x2ac01086790822) (w 0x41418240218052 0xb63fc81628053 0xfe3d480f50105 0xc42022c89d0e55))))) (q (q (q (q (w 0x15e3c583390222 0x1ea407a80830089 0x1140358654808b 0x1e7428880458f52) (w 0x24e1d5815a8107 0xbc41d5802d12d5 0xb615980450a5e 0x82055c2790449)) (q (w 0x1fe44644015802a 0x1a1c05a8938815f 0xb3404684e909c6 0x1dfc0e4802102a2) (w 0x4dc016872b002e 0x19543d384c90106 0x2ce022801f0d3a 0x266205dc5130089))) (q (q (w 0x14fc1f987131102 0x1e9c3c5875b0556 0xbcc09e898b0456 0x1be434e804506de) (w 0x2cc063801f00ea 0xc40e480210546 0x1cac04180bb0efe 0xae015801f805a)) (q (w 0x27aa016c01f0769 0x2bc2974031911e 0xa12016c02d0702 0x1ea42b9888f0682) (w 0xb24019875a808b 0x1d63d3801f0db6 0x149403a83690ca9 0x114395816504aa)))) (q (q (q (w 0x1be401587a9005a 0x84021872a805b 0xc4251402d805a 0xc600f86db0df2) (w 0xfa021c1290041 0x7c36d86550a2a 0x1be42fd802d0062 0xb600f86db0946)) (q (w 0x1cac01589310f51 0x5f43d44031802e 0xc402b403f8056 0xa943bf8655007a) (w 0x1484034803f06d2 0xb4116801f0db6 0x14ba00fc02b0f52 0x5940a2809303ca))) (q (q (w 0xb60cb80208057 0x7a018c2bb0041 0x147413086850382 0xfe2918267007b) (w 0x1b62022c0cb0041 0x5b4090405782f2 0x1a620983190556 0x1d6179836f0765)) (q (w 0x3c2041c2f3023d 0x17e09c805f0186 0x9d203cc07909fd 0x2222049c00f01de) (w 0xecc07040af85c6 0x7a059c4070732 0x3d433280bb877e 0xf1c1bb84068183)))))) (q (q (q (q (q (w 0xe8c1f583bd0182 0x30607a86650eca 0x25c065c0bb07c5 0x940618009001a) (w 0x304179808f0746 0x1d9407a866507d6 0x1d6426587a48013 0x3b41ec8098801b)) (q (w 0xdbc48b402582f6 0x285c50c408f874a 0x3061788a40812f 0xb614882a30059) (w 0x260c1c080c10a59 0x145436982ab032e 0x31c038801e8183 0x21c1f9864d0ea6))) (q (q (w 0x1343c1407187d6 0x8bc179818b00e2 0x16940b087c5012e 0x1c2c00889810586) (w 0x14fc28a86d30182 0x14740fd802d0f32 0x1c8c15980408023 0x79c3bb402d8022)) (q (w 0xa243db80188083 0x1428783af077e 0x52c23d8495065e 0x14ac40e82f10106) (w 0x2943e280890b4a 0x17413e81df00a6 0x80c44881cf05d6 0x1bac3bd89f70d1e)))) (q (q (q (w 0x40400f8041015a 0x34c0528130800b 0x1a3c37581cf000a 0x27dc056889100ba) (w 0x4043bd801f0082 0x8b41638610800b 0x66323851d0286 0x1dc04d890513a5)) (q (w 0xa2402d8a6d051e 0x102029c2dd12be 0x7c29d83c101d2 0x3f42c2802e80b7) (w 0xfd4199801d0266 0xbe25a8203008e 0xbc09985531279 0x16c057807d00fe))) (q (q (w 0x741fa853b08aa 0x185c164874d0666 0x1dec25a8095090e 0x1bac20d87310ee6) (w 0x9a408080590032 0x10400f80050c8e 0x1fd2017c51d05d6 0x26a414d80a90302)) (q (w 0xb041a780f700fe 0x3f401780d901ba 0x64375805301a6 0x11c02a83f504d2) (w 0x1d34199801d0406 0x10424386170592 0x1643bd84b5012a 0x191c00f82eb0202))))) (q (q (q (q (w 0x1cc43b9851d000a 0xefc04f8524803b 0x1bac00e80350692 0xbac02c82690032) (w 0x147416480050c8e 0xf040744019803e 0x85c11b817f0a76 0xdc030852304d2)) (q (w 0x7c020801902e2 0x1600286470a3a 0x12d40f14019810a 0xb32006c7a5001a) (w 0x146441a879b0f7e 0x11340ad401d843a 0x10606b82cc805f 0x24e4058844d0a55))) (q (q (w 0x68413840418082 0x1e6c029c341018a 0x1464044801f05d6 0x1640d78041043a) (w 0x1043f780c9003e 0x6407a80418a2a 0x14fc3cc4055802e 0x1761e0801e80b7)) (q (w 0x18600b817d0031 0xb3402a81690039 0x145403080170032 0xf341f58140803b) (w 0x4b42b284090352 0x38c01085830256 0x343ac80470066 0x104c17981830f4a)))) (q (q (q (w 0xf040cd80b5074a 0x26f4271893900a6 0x1540fd82cd003a 0x145400f8059035e) (w 0xbac07a80170032 0x146c002400d843a 0x1cfc079400582fa 0x11e1b78080803b)) (q (w 0x9200cc0190e39 0x99401e40258026 0x14e1788866807b 0x44a02ac24b13d9) (w 0x54404640598f9a 0x126116804880c3 0x2aa038c21d0171 0x10043ee40778026))) (q (q (w 0x20e29a801e8103 0x7a042c2d7003d 0xb9400f4087834a 0x236171801e8113) (w 0x7a04ac2d9003d 0x13e400f409f85b6 0x2a61e9801e814b 0x7a055c539003d)) (q (w 0x14dc00f40ad8a76 0x2be05f8020803f 0x8205ac2b70041 0x49409040218742) (w 0x19e0928066817f 0x3c003812501a1 0x145c3914007835a 0x1fe44cb8184801f)))))))) (q (q (q (q (q (q (w 0x30638d852f0702 0x20041f0809d1205 0x2ec1a483e7015a 0x1243f086de813b) (w 0x6fc186809d0e3e 0x12400386de819b 0x30404e80cd0e3e 0x1c5c0df830d0762)) (q (w 0x1e0d7800f006a 0xd600f806f0159 0xb2400387cd0d09 0x1c1d88058800f) (w 0x62003c2e1001e 0xd2003c00702fa 0xfc4065400f80ba 0xc8c37840498746))) (q (q (w 0x27604280ac80df 0x25604f809500f9 0x7a060c0bb0275 0x23405540cb8176) (w 0x1bc40088722819b 0xe7410084508023 0x214055401b8036 0x2bc022811881a3)) (q (w 0x120c41189f4808b 0xd5c08d802f0a1e 0x4c04b80db01da 0x114018822a8027) (w 0x25fc008402f85d6 0xbac0638a270d2a 0x130c28f40118026 0x28242d487e907ee)))) (q (q (q (w 0xbc0a880130546 0x44326869500b6 0x20409f8068808b 0x143c1ee83ff0336) (w 0x10041e383570642 0x1143c183a3116e 0x16a43f481f90ea6 0x4c15186951412)) (q (w 0x19340a882f300b6 0x103a022c02f0022 0xd441a6805500be 0x30405d810b06ae) (w 0xfdc3c180c30092 0x193417983eb0012 0x1e62004c0450022 0x15b42d482f50402))) (q (q (w 0xa8c1f180d501f2 0xfc41d1815100b6 0x4432680130142 0xbcc0618009005e) (w 0x37c03740498176 0x16942e283d501aa 0xa8c10084b105ea 0x19340a8805b0026)) (q (w 0x24022802f0022 0x4c03080490f06 0x24008864d005e 0x8a02ac4550f32) (w 0xbfc04d894f0336 0x92c083832300f2 0x51c38580ff0de2 0x1e6403089d10962))))) (q (q (q (q (w 0x24024878300aa 0x443268151008a 0x4c01782a305e6 0x2628e809700b6) (w 0x4600480e70f35 0xbac00880c50231 0x46004879b049e 0x8e004806b0f35)) (q (w 0x34c17581470231 0x193400886f108a2 0x4c3cc82010046 0x268c3c14011805e) (w 0xbac01181190022 0x1c8a004c0090f36 0xf3a008c009113a 0x1c8a011c325017a))) (q (q (w 0x1c8a017c0091136 0x1e6a004c00912f2 0x243788011005a 0x2401786948013) (w 0x17404e40098026 0x4e00480b88023 0xb6009826d0f35 0x1b4a017c2c90ea5)) (q (w 0xba022c009103e 0x11420980b50066 0xb432680090da6 0x1a54015879b0f32) (w 0x24c43cd402b8026 0x2fa009c0130056 0x1e6a015c40902ba 0x24369800d0076)))) (q (q (q (w 0x2405c80130e46 0x4e04381988013 0x14ba016c0070e51 0x5402b402f8062) (w 0xc628c8008802b 0x560048511002a 0xbc01dc00d00ad 0x22010c0210192)) (q (w 0x1444016402f8a22 0x145c00c402d8012 0x1cc20940198012 0x12628c8056808b) (w 0x8e407940558012 0xbb40a5810f022e 0x6dc05482c10072 0x16bc2c2801f0156))) (q (q (w 0x122403a85cf09a2 0x4f4023831706fa 0x137c1798123059a 0x9404781870546) (w 0x12fc1018055018e 0xdbc01680150012 0x1ac3d240398032 0x144401c803100ae)) (q (w 0x14fc0a640318012 0x104c36b85af0522 0x6f402b80270bde 0x1da013c0c9001a) (w 0xfd42b7403981da 0x12c0268788808f 0xbcc0a380d308a2 0x5f40fd81510dee)))))) (q (q (q (q (q (w 0x5401380c90072 0xe601680190062 0x156a025c0ed0825 0x408e82cb0146) (w 0x7bc0e281c3038e 0x15fc0ec83750912 0x16a403f85870b9a 0xbb4262807d0b4e)) (q (w 0x33405582c10112 0xa8c0fd818702a2 0xb2a000c4df097e 0x29c0fe81d9038a) (w 0x15f416287f50b0e 0x245426283f5008e 0xa8c0fd818702a2 0x20c049404789be))) (q (q (w 0xc9405980230152 0x33c1be80470eb2 0x1343c4800109a2 0x18ac3a283b10012) (w 0x51c06982f302ee 0x1e22011c2cd02d2 0x18ac3a280cb0002 0x91c4a780ee8003)) (q (w 0x7c40f980bb06fa 0xcec01a80cf00f6 0x24011800109a2 0xb3417981770762) (w 0x5dc3d2814701a6 0x9c01c804b0192 0x5401680310032 0x1443194001805e)))) (q (q (q (w 0x1a1401f8179001a 0x144434d40158002 0x60048001002a 0xbcc1b781230055) (w 0x8e01e80c4802b 0x1d402e80150335 0x35c05880570082 0xb34021804b008a)) (q (w 0x45138054802b 0x51c06940278032 0x8400680570036 0x40d780270192) (w 0x360168019002a 0x27dc011803b0191 0x40d7800d016e 0x242888019005a))) (q (q (w 0xc040af82868003 0x9b404b400d8606 0x5600082f70826 0xf640a283811271) (w 0xe2c290401985ee 0xe0406784d1003e 0x9dc00dc52d0a5e 0x400a801905ee)) (q (w 0x7c22f87888033 0x1bdc0ed84d10196 0x9842c888670016 0xb0400a80c90032) (w 0xbc00082f70826 0x41405480ac802b 0x660008165060a 0x412f851100a9))))) (q (q (q (w 0x134406740218012 0x2a41ef80288047 0x41598172804f 0x2ac21982b304ee) (w 0x17400080150042 0x8e1c080228043 0x5600a80210159 0x26405880710d95)) (q (w 0x9c1c48533014a 0x4404e81650032 0x46000808501a2 0x4400cc0230a59) (w 0x20d2010c00101a2 0xcc3ac402385e6 0x144434d87a500ae 0x33c1bd8405064a))) (q (w 0x8c41982cd09a2 0x4401080b505fa 0x94c06882490192 0x4004801504aa) (w 0x97428880488023 0x4600080090022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1867968),(1,136351723749416),(2,16710639669),(3,16711680064),(4,1867876),(5,14228562004),(6,1076466426565853368),(7,15705268327),(8,1867961),(9,131402445299814),(11,5704785945),(12,131406941880365),(13,136904500019245),(14,1017931175745011863),(15,1949918),(18,12147687468),(23,1867897),(27,15369789542),(39,106114751537196),(41,14698422453),(42,15302295672),(44,1121522215525195878),(46,1827035),(49,1933517),(50,100617461948569),(51,918811848412078109),(54,14228562041),(62,11678236816),(66,12953575607),(67,16040452198),(70,12819292335),(74,12953575568),(79,12953575583),(85,1949886),(86,1818814),(100,1245208),(101,1949911),(103,1067481769849749549),(147,105564995911725),(181,12953329809),(188,16711581748),(204,11678261401),(260,5030508054537882609381064693448806),(267,9187509989582472282214),(268,15839567974),(326,15369535590),(343,100617461899397),(376,1810651),(391,108312768168068),(407,954875284611965060),(448,1679548),(453,14967087321),(461,14027399313),(463,114912656949392),(498,14564270233),(516,122060556402848),(517,122060556337312),(521,1745084),(712,15839273141),(952,15839223989),(987,864796144299327633),(991,1117023015085490296),(999,15168397459),(1050,16644735156),(1071,125909249728645),(1075,14765531317),(1084,3468379745758382317593),(1168,15369650339),(1176,16711688361),(1180,15705260236),(1212,12953510069),(1217,14765482165),(1250,1053968221517553861),(1267,905319193217540233),(1308,9150409303412439416860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2455115 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x2aa00ac02f00a9 0x454064400d801a 0x7422a838b10f2 0x1e240658867003e) (w 0x27c04282c10dee 0x6c04584130016 0x16441c080cf09a6 0xc2402780190196)) (q (w 0x3400a809502d6 0x2c28980010022 0x152005c413002a 0x1444000800b0566) (w 0x279c04840018012 0x11ec000400980fa 0x3624780008017 0x2008c4e90001))) (q (q (w 0x217c000401589c6 0x6e3df80008033 0x200ec9c50001 0xa3400040218922) (w 0x9e10c80008047 0x2014c0370001 0x164000402b9242 0x610b8000805b)) (q (w 0x5e2015c02b061d 0xaa002c007000a 0x5400e83a50f9e 0xa400c80270046) (w 0x6600d8026800f 0x5600880151271 0x20d2008c01100c5 0xbc400a401d800e)))) (q (q (q (w 0x7a011c7711306 0xbc402e84090026 0x1c036801c8027 0x14c00d8590804f) (w 0xf9400980188037 0x6642054013804e 0x7c3db8087073e 0x44178805d015a)) (q (w 0x5c32980130032 0x7400d80230e52 0x4e00380270efa 0x90200cc32f0041) (w 0x194c157824d0412 0x1df44bc8729002e 0x4c00e8027000e 0x1f41cd80088037))) (q (q (w 0x4403380190332 0x19400d808d024e 0x194c01282af1472 0x8744bc8729002e) (w 0x1df400181af003a 0x1c0148013004e 0x14003802c8007 0x95400040058006)) (q (w 0x1c00189310a46 0x2c49c4001800a 0x41b6800e8007 0x54001800c8003) (w 0x110002 0x0 0x0 0x0)))))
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
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
