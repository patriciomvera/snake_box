import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2487028 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16913031292) (lf 548883) (lf 548883)) (lf 7449468967) (lf 9224371956933029675162) (lf 3260675)) (node (lf 1695903) (lf 1024061) (lf 130307766132901) (lf 3178821)) (node (lf 972865490711134344) (lf 56630687899719) (lf 139104127590605) (lf 3539313)) (node (lf 55528088969251) (lf 14430134419) (lf 2056315) (lf 139648178307096))) (node (node (node (lf 2483134469) (lf 15302516836) (lf 2483134469) (lf 2483134469)) (lf 1532083) (lf 1826911) (lf 3244303)) (node (lf 1543675923) (lf 34638576148511) (lf 131407277777095) (lf 3375445)) (node (lf 103914654638235) (lf 876623) (lf 1076488969238724782) (lf 3359103)) (node (lf 30239724216359) (lf 990910679573217476) (lf 17114816699) (lf 102265856147496))) (node (node (node (lf 1122439) (lf 138553766936676) (lf 1122439) (lf 1122439)) (lf 34638307581975) (lf 6241853473) (lf 3195163)) (node (lf 30238247673875) (lf 4228325409) (lf 7047028777) (lf 3318163)) (node (lf 10671579287) (lf 5167947789) (lf 974947) (lf 12483354682)) (node (lf 8486285992611741450374) (lf 999917878962176150) (lf 141304224522429) (lf 12214460470))) (node (node (lf 756683911430455428) (lf 3825655833) (lf 15772459235) (lf 3408183)) (node (lf 118209782210711) (lf 1613893) (lf 9224444023324234498218) (lf 3408231)) (node (lf 88521290514576) (lf 5436448841) (lf 137454121795762) (lf 17046683655)) (node (lf 1044931881915941000) (lf 119311441764505) (lf 14093884494345342271550) (lf 126456320278586)))) (node (node (node (node (lf 1335429) (lf 1695816) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 68725718605909) (lf 3416479)) (node (lf 1140957193) (lf 16980091037) (lf 1062977070778040484) (lf 3375433)) (node (lf 118757994471560) (lf 1035941177349128326) (lf 138554371768524) (lf 3473779)) (node (lf 6778298373) (lf 64327672045637) (lf 8389615675) (lf 1278019))) (node (node (node (lf 4630814725) (lf 17046683727) (lf 4630814725) (lf 4630814725)) (lf 12282388643) (lf 8523604055) (lf 3358995)) (node (lf 3422740499) (lf 69823216672815) (lf 1071984270166769830) (lf 3539285)) (node (lf 990879889489084556) (lf 1794253) (lf 7315726417) (lf 3473791)) (node (lf 56628540203047) (lf 120960776315076) (lf 2072701) (lf 11274936360))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 93696104703966975552176150) (lf 1585318752055656480) (lf 3227943)) (node (lf 47832446984211) (lf 1441185969646010400) (lf 15638241449) (lf 3440993)) (node (lf 14966579351) (lf 15906480325) (lf 1007699) (lf 1105992)) (node (lf 10920724715757726105608) (lf 1777753) (lf 1153060609606779068) (lf 125356540198966))) (node (node (lf 86321394720901) (lf 34638576050203) (lf 15772442787) (lf 3522871)) (node (lf 1253401) (lf 46734143692805) (lf 893035) (lf 3539303)) (node (lf 2885984291) (lf 5436416017) (lf 8523800679) (lf 100065759117336)) (node (lf 7181131819) (lf 1794139) (lf 1153061709118554334) (lf 1597512)))) (node (node (node (node (lf 1335443) (lf 15435874376) (lf 1335443) (lf 1335443)) (lf 11879694480) (lf 139103053766869) (lf 3547567)) (node (lf 10035389081661512712200) (lf 4228341807) (lf 61029942616135) (lf 3490121)) (node (lf 1270046982769172498) (lf 57729259970569) (lf 8523735143) (lf 3219847)) (node (lf 11342749829) (lf 102762089264516544363790356) (lf 8255266875) (lf 1695900))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 12617924772) (lf 69825364418591) (lf 3227927)) (node (lf 12013756563) (lf 140200551866543) (lf 57731273498697) (lf 3473751)) (node (lf 990895282853224588) (lf 1794243) (lf 202317522337872) (lf 10201653272)) (node (lf 100616656707747) (lf 103367511405016791359471638) (lf 14020088513050138345532) (lf 125355600674856))) (node (node (lf 40133852274697) (lf 100617327796375) (lf 1859683) (lf 3457321)) (node (lf 84023517546408279781031942) (lf 565315) (lf 7449960491) (lf 3539297)) (node (lf 270367) (lf 1695823) (lf 679987) (lf 14228185172)) (node (lf 10920940896786378424328) (lf 5973401673) (lf 69827243663455) (lf 12482797626))) (node (node (lf 647215) (lf 9224227824150620029098) (lf 59930162274341) (lf 3350935)) (node (lf 31337759285257) (lf 97926681115943859833552900) (lf 7315693645) (lf 3285391)) (node (lf 11208532131) (lf 5839167571) (lf 7986798647) (lf 10201137176)) (node (lf 1053944579064422562) (lf 6241869851) (lf 1148555359906676926) (lf 14228676692)))) (node (node (node (node (lf 1089541) (lf 14228774996) (lf 1089541) (lf 1089541)) (lf 3691405331) (lf 121510330736797) (lf 3178765)) (node (lf 11879456905) (lf 4228309023) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 102814874558611) (lf 99135754527527676485877768) (lf 69826438291503) (lf 3441021)) (node (lf 1026913085091496068) (lf 102762974726248130400518164) (lf 16980599003) (lf 15436316774))) (node (node (node (lf 73735) (lf 126458199326806) (lf 73735) (lf 73735)) (lf 1540260) (lf 1144036915530023070) (lf 3424537)) (node (lf 46730922074117) (lf 860289795624386718) (lf 57731273269289) (lf 3490139)) (node (lf 4228112407) (lf 1679437) (lf 958563) (lf 11275395112)) (node (lf 127005875314855) (lf 122610110881991) (lf 141304224768221) (lf 102266795671606))) (node (node (lf 79791760605864921497911300) (lf 100617260679318) (lf 7181492323) (lf 3391789)) (node (lf 118208171548823) (lf 1614019) (lf 16040943843) (lf 3424613)) (node (lf 270353) (lf 909391) (lf 2056371) (lf 15301927012)) (node (lf 128104447402121) (lf 5973385241) (lf 14093884496544902529118) (lf 13893058618))) (node (node (lf 1433745) (lf 1548349) (lf 107598678058756990325784612) (lf 3473729)) (node (lf 84628054252200188107194376) (lf 125908377182341) (lf 68726792429645) (lf 3441009)) (node (lf 11476983971) (lf 14430150867) (lf 2097384) (lf 117657945423896)) (node (lf 1351139265865875468) (lf 16846135515) (lf 3187075) (lf 15302418532))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 1810525) (lf 3285391)) (node (lf 1695919) (lf 12685107357) (lf 128108474179749) (lf 3227973)) (node (lf 118757994471574) (lf 98531217785703672605851654) (lf 138554371817700) (lf 3359091)) (node (lf 2751766533) (lf 1744981) (lf 8523849851) (lf 11275567144))) (node (node (node (lf 4630618117) (lf 15436734566) (lf 4630618117) (lf 4630618117)) (lf 1466531) (lf 6376087639) (lf 3260687)) (node (lf 1812111379) (lf 69823216705591) (lf 1071984270166999238) (lf 3391829)) (node (lf 121508719730843) (lf 12175328519692063703106) (lf 1144045712696787118) (lf 3383707)) (node (lf 56628003282983) (lf 120960776315090) (lf 16846250171) (lf 11274838056))) (node (node (node (lf 1237127) (lf 139653278580836) (lf 1237127) (lf 1237127)) (lf 93694038668630720082395158) (lf 6241787937) (lf 3244315)) (node (lf 30238650343447) (lf 4094107681) (lf 15638257893) (lf 3342687)) (node (lf 12819095707) (lf 7315628109) (lf 974931) (lf 1105987)) (node (lf 8486322024707295297670) (lf 972895731106496662) (lf 139104127525053) (lf 13893025846))) (node (node (lf 1155085) (lf 31339772715033) (lf 15369789603) (lf 3424567)) (node (lf 6715326495144419672198) (lf 46734412161093) (lf 1941613) (lf 3424615)) (node (lf 88521290481808) (lf 5436448841) (lf 8389566565) (lf 17046757502)) (node (lf 1400875) (lf 14564384921) (lf 141304358985967) (lf 138550948364346)))) (node (node (node (node (lf 1597573) (lf 14227767368) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 6241820749) (lf 3449251)) (node (lf 2214731785) (lf 138551150198940) (lf 1044961022799544484) (lf 3408201)) (node (lf 1269787) (lf 44535120453701) (lf 1957999) (lf 3252619)) (node (lf 11342749859) (lf 51132995510293) (lf 8523833451) (lf 1597596))) (node (node (node (lf 11074084997) (lf 17047347326) (lf 11074084997) (lf 11074084997)) (lf 12282388627) (lf 6376054815) (lf 3227925)) (node (lf 82814444134824463330082835) (lf 69823216672799) (lf 1071983720075411622) (lf 3359063)) (node (lf 990895282853224602) (lf 1925325) (lf 1657385143260479568) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 14020088513050675347548) (lf 13892911144))) (node (node (lf 22541666164741) (lf 93696104730989123407757334) (lf 1585318752055590944) (lf 3260711)) (node (lf 47832447049751) (lf 175926021685280) (lf 128108541542568) (lf 3473761)) (node (lf 14966841503) (lf 13758931085) (lf 1007667) (lf 1695751)) (node (lf 10920940896786378440740) (lf 5973401685) (lf 1139548160517701820) (lf 126456051843126))) (node (node (lf 112159850864772) (lf 94905178124558541550665770) (lf 8634112179769926238370) (lf 3359035)) (node (lf 18143619768341) (lf 55531042086981) (lf 68726792478821) (lf 3162479)) (node (lf 2886000675) (lf 5436416017) (lf 8523800663) (lf 102264782405656)) (node (lf 10994736881380318601250) (lf 6376104027) (lf 1153061709118554302) (lf 1695811)))) (node (node (node (node (lf 1597587) (lf 16912449608) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 121510733455517) (lf 3383707)) (node (lf 9731940489) (lf 4228341791) (lf 61029808136231) (lf 3539273)) (node (lf 1270064574955216914) (lf 99135754527527676485877828) (lf 7449927727) (lf 3375485)) (node (lf 15369314469) (lf 102762974726248130400632852) (lf 8255135803) (lf 14228357204))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 1540274) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 14161240211) (lf 140200551866527) (lf 57731273498665) (lf 3490135)) (node (lf 2214846487) (lf 1925315) (lf 202317388120144) (lf 1277959)) (node (lf 127004935774371) (lf 103367511432038939215052822) (lf 114852565098911132447113276) (lf 126455112319016))) (node (node (lf 40134926016521) (lf 105015642742935) (lf 6913040483) (lf 3506473)) (node (lf 100615582834835) (lf 581699) (lf 7181459499) (lf 3309923)) (node (lf 2214797329) (lf 663631) (lf 111830139851395718072385586) (lf 14362001415)) (node (lf 97318121824421) (lf 5973401625) (lf 69827243663423) (lf 13087752250))) (node (node (lf 9961593105864873607174) (lf 9224227824150620029082) (lf 107598678076773038304280644) (lf 3375425)) (node (lf 84628054252200188107210772) (lf 125908377247941) (lf 893029) (lf 3342703)) (node (lf 11476967587) (lf 6107603027) (lf 7986667575) (lf 10201194520)) (node (lf 1351112876378849292) (lf 6376087579) (lf 17249067261) (lf 14362001475)))) (node (node (node (node (lf 872488965) (lf 14362001487) (lf 872488965) (lf 872488965)) (lf 3959840803) (lf 139103053717661) (lf 3195149)) (node (lf 14027071633) (lf 8523341879) (lf 108203214782563847118569510) (lf 3260747)) (node (lf 120407060603027) (lf 99135754527527676485861384) (lf 110621361574202983892762670) (lf 3473789)) (node (lf 1368103) (lf 121510599237843) (lf 16980598971) (lf 16912711804))) (node (node (node (lf 188423) (lf 138552827412566) (lf 188423) (lf 188423)) (lf 1499191) (lf 6376104017) (lf 3473689)) (node (lf 1243006692703223812) (lf 1144019321196232862) (lf 7047258185) (lf 3539291)) (node (lf 6375596055) (lf 5436448837) (lf 958547) (lf 12214255623)) (node (lf 127005875298467) (lf 122610110881943) (lf 141304224768189) (lf 12214362166))) (node (node (lf 92919001325701) (lf 104465886920854) (lf 6913024035) (lf 3457325)) (node (lf 118209782161559) (lf 1630403) (lf 16846282987) (lf 3457381)) (node (lf 88521357631641) (lf 1695943) (lf 1859795) (lf 15436144742)) (node (lf 1044931881915957412) (lf 48933972287513) (lf 14093884496544902529086) (lf 116560715481146))) (node (node (lf 1302663) (lf 499771) (lf 107598678076771388835266596) (lf 3506497)) (node (lf 119307817394327) (lf 954875284410613892) (lf 8389501029) (lf 3457393)) (node (lf 12013854883) (lf 14698586323) (lf 2097368) (lf 125354526933016)) (node (lf 1433647) (lf 14832853147) (lf 3195139) (lf 15435874371))))) (node (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 6241869909) (lf 3326211)) (node (lf 927837191354318982) (lf 16980091067) (lf 130307497435301) (lf 3227975)) (node (lf 118757524684936) (lf 98531217821735768159698950) (lf 130307833233612) (lf 3391859)) (node (lf 6778331173) (lf 51132995624981) (lf 8389615723) (lf 12215091254))) (node (node (node (lf 2483200005) (lf 16912449615) (lf 2483200005) (lf 2483200005)) (lf 1466515) (lf 8523604059) (lf 3326223)) (node (lf 5570207763) (lf 69823216705583) (lf 1071984270166999206) (lf 3424597)) (node (lf 103914654638221) (lf 1695949) (lf 7449976937) (lf 3408255)) (node (lf 56628540153895) (lf 118761551708356) (lf 16846119099) (lf 13087604776))) (node (node (node (lf 1368199) (lf 138553901154406) (lf 1368199) (lf 1368199)) (lf 93696104730989123407855654) (lf 5973352481) (lf 3277083)) (node (lf 47830836387863) (lf 1441185969646010400) (lf 128108608659625) (lf 3375457)) (node (lf 14966579355) (lf 14027432133) (lf 974899) (lf 1597575)) (node (lf 1384489) (lf 999917878962077846) (lf 1153060609606910172) (lf 116560447045686))) (node (node (lf 1140957189) (lf 3825541145) (lf 15772475619) (lf 3473719)) (node (lf 7895918115861830975622) (lf 55530505183301) (lf 7315742821) (lf 3457383)) (node (lf 88521156264080) (lf 663629) (lf 8389566549) (lf 10470227992)) (node (lf 3959808043) (lf 14564368537) (lf 141304358887615) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 14362001480) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 8389369941) (lf 3482023)) (node (lf 5435957257) (lf 1564735) (lf 1062975421309026468) (lf 3424585)) (node (lf 50029859659795) (lf 40136939708425) (lf 7449960551) (lf 3449251)) (node (lf 125905424130211) (lf 64327672045589) (lf 8523833435) (lf 1278024))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 12550824099) (lf 8523603999) (lf 3277077)) (node (lf 10403111059) (lf 105015911309487) (lf 1908841) (lf 3408215)) (node (lf 8117414157133615939724) (lf 1794255) (lf 202317522370664) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 103367511432038939215151174) (lf 14020088513050675347516) (lf 116559507521576))) (node (node (lf 40133852209157) (lf 93696104730988573316399126) (lf 1585318751787155488) (lf 3408169)) (node (lf 84022336846697872777953286) (lf 175926021652512) (lf 7449976939) (lf 3490145)) (node (lf 1318945) (lf 15906611405) (lf 811091) (lf 1695879)) (node (lf 10920940888539839889416) (lf 48934106603593) (lf 1153060608667254972) (lf 138550679928886))) (node (node (lf 647185) (lf 94905178124558541550665754) (lf 1876069) (lf 3391803)) (node (lf 13745439023113) (lf 55531042021381) (lf 7315742821) (lf 3211631)) (node (lf 3422871587) (lf 663569) (lf 8523800631) (lf 10201096216)) (node (lf 102266259726498) (lf 6241869907) (lf 1153061709118423230) (lf 1695939)))) (node (node (node (node (lf 1597603) (lf 17046683720) (lf 1597603) (lf 1597603)) (lf 3959873587) (lf 139103053766813) (lf 3178761)) (node (lf 10805715085) (lf 8523341883) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 1270064576834289691) (lf 99135164195684672269221896) (lf 8523735087) (lf 3391869)) (node (lf 125905424130181) (lf 102762974708232082422267924) (lf 17114833147) (lf 14362574934))) (node (node (node (lf 882795696314450053) (lf 139652204838996) (lf 882795696314450053) (lf 882795696314450053)) (lf 1458340) (lf 140202699612375) (lf 3375385)) (node (lf 945853788618670227) (lf 140200551833775) (lf 7047274569) (lf 3539287)) (node (lf 2080595991) (lf 1925339) (lf 974965) (lf 1278087)) (node (lf 100617059377319) (lf 122610110882003) (lf 14020088509751603462204) (lf 138549740404776))) (node (node (lf 40134926082057) (lf 104465887019174) (lf 7181475939) (lf 3522857)) (node (lf 118207768879251) (lf 680003) (lf 16040960235) (lf 3375461)) (node (lf 2214797329) (lf 647239) (lf 2056419) (lf 14362402902)) (node (lf 92919941079177) (lf 48934106505241) (lf 69826975227967) (lf 12482838586))) (node (node (lf 1187975) (lf 9224218816401005428890) (lf 107598678076773038304280612) (lf 3408193)) (node (lf 84628054252196339615170568) (lf 117111747289221) (lf 8389501005) (lf 3375473)) (node (lf 12013838499) (lf 5704933395) (lf 17248887001) (lf 13892780056)) (node (lf 1351139265865924644) (lf 104576584825608357357961242) (lf 17249059068) (lf 14362894422)))) (node (node (node (node (lf 2483101701) (lf 14362992726) (lf 2483101701) (lf 2483101701)) (lf 3959840787) (lf 139103053652125) (lf 3162383)) (node (lf 7674638256168252833928) (lf 8523341871) (lf 128108608643271) (lf 3293515)) (node (lf 120409073885339) (lf 647245) (lf 140203773485287) (lf 3506557)) (node (lf 30239321546787) (lf 119311307530437) (lf 17114816747) (lf 17046929534))) (node (node (node (lf 319495) (lf 139652339056726) (lf 319495) (lf 319495)) (lf 31339772698647) (lf 6376103969) (lf 3490073)) (node (lf 1243039678052057092) (lf 1144019320927797406) (lf 7047258153) (lf 3211615)) (node (lf 10805829783) (lf 6241787981) (lf 958515) (lf 12214919222)) (node (lf 127005875364007) (lf 119311441649815) (lf 141304224653533) (lf 13087719478))) (node (node (lf 92919001391241) (lf 855784546461073558) (lf 106993846205060452603936802) (lf 3522861)) (node (lf 100615985488019) (lf 1728707) (lf 16040943787) (lf 3506533)) (node (lf 88521223381137) (lf 1827023) (lf 1859763) (lf 16912449543)) (node (lf 1044928033423917192) (lf 5973286937) (lf 14093884496544902398014) (lf 117660227125306))) (node (node (lf 1433735) (lf 8389107771) (lf 107598678076773038304034852) (lf 3522881)) (node (lf 119307280507017) (lf 1026932878448541828) (lf 7315693645) (lf 3482023)) (node (lf 1351717) (lf 14295916691) (lf 1900760) (lf 126454038577176)) (node (lf 7449468971) (lf 16846151899) (lf 3227907) (lf 15436636262))))) (node (node (node (node (node (lf 1204357) (lf 647240) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 8389369947) (lf 3350935)) (node (lf 1187857) (lf 139100906021021) (lf 1062977070778040516) (lf 3342663)) (node (lf 972865490711134344) (lf 963883583311200390) (lf 138554371817676) (lf 3424627)) (node (lf 55528088969221) (lf 46734814781461) (lf 8389615707) (lf 12483526714))) (node (node (node (lf 4630683653) (lf 16913129596) (lf 4630683653) (lf 4630683653)) (lf 12550856883) (lf 6376087583) (lf 3457297)) (node (lf 1812127763) (lf 69823216705567) (lf 1044962122311188646) (lf 3473749)) (node (lf 121508719763613) (lf 1679555) (lf 7449976913) (lf 3441023)) (node (lf 56628540137507) (lf 120960574963908) (lf 9372081034554964132026) (lf 11274879016))) (node (node (node (lf 1630343) (lf 139653412798566) (lf 1630343) (lf 1630343)) (lf 93696104730989123407855638) (lf 1585318752055656528) (lf 3326235)) (node (lf 47832447000599) (lf 175926021685304) (lf 15638257833) (lf 3408225)) (node (lf 12819095703) (lf 14832738501) (lf 1007715) (lf 589831)) (node (lf 57727112241189) (lf 999917328870719638) (lf 1153060609606910140) (lf 117659958689846))) (node (node (lf 1207006482650996740) (lf 1531963) (lf 15504007331) (lf 3506487)) (node (lf 7896026205551422750854) (lf 55531042054213) (lf 8389501035) (lf 3506535)) (node (lf 2617548835) (lf 663625) (lf 7852564565) (lf 92369177608216)) (node (lf 3959775267) (lf 119311374647448) (lf 141304358756543) (lf 589891)))) (node (node (node (node (lf 1335431) (lf 15301640264) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 8389369933) (lf 3514795)) (node (lf 5436088337) (lf 4228341815) (lf 1892455) (lf 3457353)) (node (lf 50031738707987) (lf 44535120437257) (lf 8523735147) (lf 3187075)) (node (lf 15369281699) (lf 102762974726248130400632900) (lf 8523833403) (lf 1278031))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 69825364451415) (lf 3211543)) (node (lf 14161207443) (lf 140200551866551) (lf 7047274597) (lf 3424599)) (node (lf 990895282651873420) (lf 1925327) (lf 202317522370640) (lf 10200743943)) (node (lf 88859811120685952352403462) (lf 103367511432038939215151126) (lf 14020088513050675216444) (lf 117659019165736))) (node (node (lf 22541666230281) (lf 105015642841255) (lf 1585317652275527712) (lf 3424553)) (node (lf 84023517438318590189256710) (lf 175925887434784) (lf 7315742763) (lf 3514795)) (node (lf 2214846489) (lf 8707854109071898083468) (lf 811059) (lf 14227767303)) (node (lf 10920940896786378440712) (lf 48934106603545) (lf 2089087) (lf 139650191573046))) (node (node (lf 647199) (lf 94905178124557991190806554) (lf 55531981545509) (lf 3522875)) (node (lf 18143619768329) (lf 97926090784102505085681668) (lf 8389501029) (lf 3244399)) (node (lf 6644129827) (lf 1728595) (lf 7986798679) (lf 13087473688)) (node (lf 128654538793122) (lf 8255152219) (lf 1153061708313116862) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 14227767375) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691405347) (lf 139103053717709) (lf 3326217)) (node (lf 10805715081) (lf 4228309039) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 87421711769747) (lf 99135754527523827993837576) (lf 69826438324327) (lf 3416479)) (node (lf 15369281669) (lf 102762974726246480931749908) (lf 16980599019) (lf 15302099044))) (node (node (node (lf 1105927) (lf 125358687682646) (lf 1105927) (lf 1105927)) (lf 12617924772) (lf 1004422578034032798) (lf 3408153)) (node (lf 46730922074131) (lf 140200551833759) (lf 7047274537) (lf 3359067)) (node (lf 6375596059) (lf 1053962173398220994) (lf 1007733) (lf 11274616839)) (node (lf 127005338443943) (lf 119311441748167) (lf 141304224768237) (lf 139649252048936))) (node (node (lf 79790579942186610048679940) (lf 104465887019158) (lf 6778806307) (lf 3195179)) (node (lf 100615985504407) (lf 811075) (lf 15906726115) (lf 3391845)) (node (lf 270361) (lf 778319) (lf 2056403) (lf 15301640199)) (node (lf 128104447402149) (lf 5973385289) (lf 69826438225983) (lf 12482895930))) (node (node (lf 1302673) (lf 9224227823600260169882) (lf 107598382910851810972958756) (lf 3440961)) (node (lf 84628054252200188107210760) (lf 125907840311429) (lf 1024109) (lf 3408241)) (node (lf 15235063971) (lf 6107619411) (lf 17181769944) (lf 116558433779736)) (node (lf 1351139265865924620) (lf 14967087323) (lf 3162371) (lf 15301640259)))) (node (node (node (node (lf 4630585349) (lf 15301640271) (lf 4630585349) (lf 4630585349)) (lf 1499315) (lf 995415378645057692) (lf 3211535)) (node (lf 1204243) (lf 8523341855) (lf 128108608643239) (lf 3342667)) (node (lf 981886983952621714) (lf 745551) (lf 140203773452463) (lf 3539325)) (node (lf 56627600613411) (lf 121510599237829) (lf 17114816731) (lf 100066832859176))) (node (node (node (lf 581639) (lf 126459138850916) (lf 581639) (lf 581639)) (lf 34638307680295) (lf 6241853521) (lf 3522841)) (node (lf 1237015) (lf 4228358201) (lf 57731139051561) (lf 3277151)) (node (lf 12819112095) (lf 7315529805) (lf 1007735) (lf 12482723847)) (node (lf 6715398561535624495238) (lf 999917878962176198) (lf 141304224653501) (lf 12214403126))) (node (node (lf 684626317392527492) (lf 3825655849) (lf 15504023779) (lf 3359031)) (node (lf 118209782145171) (lf 1859779) (lf 15772442795) (lf 3359079)) (node (lf 88521290514584) (lf 1958095) (lf 1728691) (lf 16912539772)) (node (lf 1044931881915957384) (lf 14564384981) (lf 14093884496544365527102) (lf 125356808634426))) (node (node (lf 1433759) (lf 8389107771) (lf 125909316706469) (lf 3547567)) (node (lf 87971199107208) (lf 1630279) (lf 139104127639781) (lf 3506545)) (node (lf 2751766563) (lf 14698602707) (lf 17181769944) (lf 138548666662936)) (node (lf 4228243495) (lf 14967070875) (lf 3252619) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def p2487028 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0xa641d78551048d 0x125a425c0cb0856 0xe62426c1a90a26 0x9121c8c3910a76) (w 0x69412f84970a9e 0x1f6c173838e8733 0xcda427c7d50fbe 0x16b2428c59d0b3e)) (q (w 0x1c2c34c48538b12 0x215600183230bfa 0x215e03b80790571 0x19f242cc7170d45) (w 0x1bf436d485b8c22 0x17f62ff85fc90bb 0x1c4430f45ff8006 0x217e00180730bf6))) (q (q (w 0x11aa430c70d0ced 0x440cc417782ee 0x1c8c32f4863800e 0x914433c67310cb) (w 0x15c412f81a5058a 0x21ae39186de90d3 0x15ea436c28f0fa9 0x1c5c38a486f87ca)) (q (w 0x16bc439c67510e3 0x1c5c33a48758592 0x21e643982c890ef 0x203243ac15710e9) (w 0xde41e3487b87c6 0x1cc303862490fb 0x1852312c6870c0f 0x1cc02c861d0e1e)))) (q (q (q (w 0x1856381855280b3 0xefa343c7230e25 0x21f4406470386f2 0x19ca43ec0bf018e) (w 0x55c166487f8e46 0x220e0d284969103 0x197c30986731101 0x9e427185c69103)) (q (w 0x14e429a8882910b 0x17b414688809107 0x221e25685789103 0x21f4444c5671015) (w 0x15e426184a1101e 0x2222250c1a51022 0x13242bd880f07be 0x203425087a70af2))) (q (q (w 0x22041238245018e 0x14d42f6828d0bd2 0xdec2b044a18a7a 0x220638686ae90fb) (w 0x222e1d788898e4e 0x148c107820d04a9 0x156440485e309b6 0x223e1ef857c911b)) (q (w 0x1fa444684a3060e 0x15542bc87491012 0x22462dd8232911b 0x223440585651026) (w 0x148a446c5590af2 0x129c2548465041e 0x224e10f81b904aa 0x1c9c44ac70d0cc5))))) (q (q (q (q (w 0x31c2ee8247112f 0x1efc44cc2610536 0x203418384291126 0x15f41f283df0ee2) (w 0x12f425787a71022 0x204c40585f3102a 0x20243f485630ace 0x14f429b85350e92)) (q (w 0x16fc11c489b895a 0x8340df489d8912 0xe0418384a70946 0x65c00b82250ac2) (w 0x117c44e8193031e 0x227e3a488090fd2 0x2274450c55d0469 0x12dc3d381931147))) (q (q (w 0x8ec256889f1022 0x172a44fc89b101e 0x117c25248a58836 0x66c0d2850b1022) (w 0x197c39082450bb6 0x229e29e85370a6a 0x5a454c6110e59 0x229a455c18f032e)) (q (w 0x1292453c2cd10fe 0x2032456c45f098a 0x2fc06384210782 0x14d414d82470bba) (w 0x1c8432f853d0a6e 0xb842798476915f 0x16e411883a102fa 0xefc24e85610b76)))) (q (q (q (w 0x14e42108429101a 0x17cc40a85671016 0x127610f857d1136 0x127c2dcc59b0ac1) (w 0xa3414a82550faa 0x1efc10f849d0bba 0x14d42be84cb115e 0x9942f988150a6e)) (q (w 0x184c390880f0f4e 0x19d430486d70ce6 0x16ee10f8256893f 0xa3414d80bf0f7e) (w 0x203421485dd075e 0x1c8424f83c907be 0x14d433986130d56 0x159c405853b0a6e))) (q (q (w 0x127e40785f3102a 0x1efc458c21f0465 0xb3c16682790536 0x20543d38265093e) (w 0x11aa24fc1570be6 0xa14138856109be 0x1f540dc81b10b36 0x1fa4146829504aa)) (q (w 0x1c3439348b3843e 0x125c2ed88b58dc6 0x66c0dc88110a22 0x22de29c85370a6a) (w 0x204440683df0939 0x176c2ee85110852 0x184c30487210dae 0x9e416586730cea)))))) (q (q (q (q (q (w 0x14d410f88b30466 0x20542b3880b0a6e 0x127c40781570be6 0xf7c063880c893b) (w 0x14d432f88af048e 0x127e130829b0a7a 0x127c30986730599 0x12743df829b04c2)) (q (w 0x20542b3880b02ae 0x8e224ec80f0be6 0x170420b82fd0066 0x127e1f283a3074a) (w 0x1fa424f849d0ee1 0x127640785671016 0x14f429b85351131 0x226613282cc893f))) (q (q (w 0x2fc12c88b70f4e 0x182c33986af075e 0x177439087270c26 0x1efc29d85370a6a) (w 0x50413948af893e 0x95c3ea80e5050a 0x1efc457828d052a 0x3a40ab83d3093e)) (q (w 0x22be40684290e92 0x1b54459c7230e41 0x13cc14a84770bba 0x5f41d487d505c2) (w 0x8cc11a85c1050a 0x10a4457877107ca 0xde41be889b101a 0x205424e85570abe)))) (q (q (q (w 0x203c2b3880b0be6 0x127629c85370a6a 0x1e3244dc55f0465 0x226e44d88af8512) (w 0x1f5405a810b04d9 0x8d413c82851156 0x14dc3a487e90466 0x89445548b78a7a)) (q (w 0x170445cc2330472 0xe6245dc3e50746 0x132440887a70a22 0x22ac44f889d0986) (w 0x157410f82250f7e 0x14d43a487e90ab2 0x22dc3718663093a 0x202c1e583af017e))) (q (q (w 0x14ec3a487e91176 0x1c94304866d093a 0x1774393860b0d5e 0x226c29b85350852) (w 0x1844334489f901a 0xf0c06d87be916f 0x198c371889b0732 0x14442ed87270c16)) (q (w 0x132418488110f4e 0xf8c2be84ad0986 0x14d43a488090fd2 0x198e44f849d0a6e) (w 0x198c44dc5f31029 0x88443687be8cc7 0x34c12b486d843e 0x22ac3ea828f0f7e))))) (q (q (q (q (w 0x1fa41198235050a 0x1274436828d0e92 0x1c3437146638cc6 0x19f445485dc8dc7) (w 0x21fe43f87208cfb 0x204428885db059a 0x227e29b85350986 0x1f54454c2850465)) (q (w 0x87c45448bb852a 0x22fe43f85da917b 0x117c40885110596 0x14d4118889d04f2) (w 0x198c3b881570a6e 0x1582460c49d1176 0x203422f8381111a 0x177428884291022))) (q (q (w 0x19cc30987210bb6 0x1e9c132827b058e 0x1f5446081931156 0x1fa410f88bb117a) (w 0x127429b85350e92 0x229a461c6630ee2 0x157446048a78536 0x229c3d38193113a)) (q (w 0x127446187bf04c2 0x2276331877102ae 0x227a453c86d1175 0x13240ab87a704ca) (w 0x229c3318771113a 0x8ca24ec89b093a 0x15d41d24663844a 0x88c00b82f90916)))) (q (q (q (w 0x226e2ae855f044a 0x1bda44ec8b30de9 0x226c11a489f90e2 0x158c40785651016) (w 0x1fa43a4849d1026 0x229e1bc83c29137 0x55c3048675059d 0x16c43b8871504ca)) (q (w 0xe9c1d2840307ca 0x1d24455837d0a6e 0xa042b2880b0fd2 0x226c27b81930f4e) (w 0x12744098563101e 0xbcc42885608c13 0x894404860908fe 0x203c44d88ab06fa))) (q (q (w 0x202c3f487490ac6 0x182624e88130aca 0x176424884930395 0x1aac390864f075a) (w 0x2234309860b1022 0xb3c3df86730cee 0x14dc29a8157093e 0x64c3d3817d0a76)) (q (w 0x22ac33182790792 0x1d242b1880f1136 0xf7c40684290fd2 0x127440985651016) (w 0x1b1a248c609102a 0x1c5638a87218e2e 0x12442be48518892 0x22361f2857c8923))))))) (q (q (q (q (q (q (w 0x22343b882650921 0x64c3d385651016 0x204c2b1880f1136 0x120c1d24491893a) (w 0x1b32460c5751177 0x230e33d86cd8d9e 0x9940ab82cf0892 0x198c40682790852)) (q (w 0xe9420183c907be 0x1dc42b0847f074e 0x182440a888d0922 0x230411281930f4e) (w 0x1fa43a488ab06fa 0x203c2b2880b1136 0x124624e88130ac6 0x16c424ec873059d))) (q (q (w 0x99420184f702ae 0x21bc2418771074e 0x203c24885370af2 0x203c0c987a70ac6) (w 0x89411a837d0ac6 0x15e2241c66304f2 0x22bc40946098986 0x120e33184831137)) (q (w 0x17222bfc8bb0afd 0xe7424548bb8836 0x216c16748c58ab6 0x203c2b1889a918f) (w 0x120c3a487e91156 0x19cc1644483846a 0x31c123865f0c26 0xf7c3b8880d02ae)))) (q (q (q (w 0x120c436857b10de 0x9e4248853d0a6a 0x226e43787708c27 0x184e248861304c2) (w 0x95412c814701c9 0x1efc10f84829157 0x1c4434b44838c26 0x184e03983230c3e)) (q (w 0x18d2464c5130a1a 0x1bd232fc65f0e46 0x12442bd48cb8e46 0xf2421483ae919b) (w 0x199c30786b3119a 0x31c130829b048e 0x183e29e853b0a6a 0x19a41d786110d69))) (q (q (w 0x21b425082470842 0x15ec1e482330ab2 0x14d4130860f102a 0x31c248853d0a76) (w 0x120e24188b10f7e 0x226a250c3df0af5 0x1244250880d0906 0x1d243f488b88907)) (q (w 0x120c4058567101e 0x183e45986c48923 0xb2a334c28f10d1 0x22bc248486990fe) (w 0x120c40585651026 0x124645f82c68907 0x5a325c6f10c95 0x1b623e9c7d30e82))))) (q (q (q (q (w 0xdf405a46d98e1a 0x1d4440c808490db 0x22e60c9880e9137 0x195a3f8c7f1002d) (w 0x21dc36b46578e22 0x1a8e39086a290ef 0x19d432cc7170cb1 0x190638886408e43)) (q (w 0x182c364462f8c5e 0x22fe1bd83a28c17 0x8c2466c2230461 0x1c5c36b48cf8316) (w 0x11f4468c6f70daf 0x1bf432d48d38a66 0x4fc042465b8e36 0x1b6c37e86a691ab))) (q (q (w 0x6c4114825891af 0x236e37e871a91b3 0x196e0fc865b0b59 0xe9246ec5490b5d) (w 0x13ec2d648df86fa 0x9da471c58311c3 0x16542e248e58b42 0x23a60dc81dc91cf)) (q (w 0x23ae1a483470b89 0x772476c2b704ad 0x17cc2bb48ef831a 0x23ce1f2810491e3) (w 0x1b7a47ac1b50109 0x14cc24c86df9196 0x23de206844e9197 0x95a47cc8b30e25)))) (q (q (q (w 0x10a42ee48fb855e 0x106c1bc83a291fb 0x24060c9823491ff 0x1722481c27b0fc5) (w 0xa2411949058be6 0x1a5e34b8322920f 0x14aa484c8d10a65 0x152c2d7490b8a22)) (q (w 0x15b41518246921b 0x1a9638686a4921f 0x21cc16549118e32 0x162414789138b5e) (w 0x15142a585dc922b 0x24662c7826a922f 0x177e2f0853f0bbd 0xb322f0c371075d))) (q (q (w 0x1dc0b2491b8116 0x12dc1cc415f82be 0x5962b6829b0a22 0x14ca1ccc5830b59) (w 0x10a42ef491d86da 0x1a54191491f8a22 0x219438945f98bf2 0x1a1e343866a8d2b)) (q (w 0x122a490c29b058d 0xe9a491c19505f2 0x6540ee492586f6 0x1c8c35549278992) (w 0x14c41d686f50d57 0x24a62b785110852 0x16b2492c4111249 0xb1a495c157093a)))))) (q (q (q (q (q (w 0x1514248492d90ce 0x6940e544918a96 0x158c471492f8966 0x11d42a385ac91c7) (w 0xec01e82489263 0x24d643982c69267 0x24de2c4828f0b5a 0x694122493989ee)) (q (w 0xd9c18c493b8ae2 0xb417d493d8982 0x774244848b0692 0x250610f8258927f) (w 0x24fe4918195127d 0x18f24a1c8610c71 0x50408f463d8d9e 0x8240bc81f0928b))) (q (q (w 0xc8c301869a83e3 0x1a6e13d82c68c07 0x9524a3c18303a1 0x131424449498362) (w 0x128c10685229297 0x15407c494d894e 0xf8c2bd494f87b6 0x254e06d825692a3)) (q (w 0x25561eb82e70721 0x25124abc3e30af9 0x55c0794945815a 0x12ec23e495987b2) (w 0x36c1e1495b85ce 0x16542aa894c92bb 0x114c239494d8b2e 0x2586144879c92bf)))) (q (q (q (w 0x258e2ca85590466 0x18ea4b2c6d70c99 0xc8a4b3c6510dfa 0x37c12c46998d32) (w 0x25ae1b3844e92d3 0xb344b6c8610d19 0x25be1b381570636 0x22462ac88910af1)) (q (w 0xb34430c8610c9d 0x1564119497183a2 0x25d6461844e92e7 0x742327c70d0c9d) (w 0x6e412a497790c2 0x25ee42d82ca92f3 0x24ea306c60d0ca1 0x1ca328c677112a))) (q (q (w 0x184431f461f8c3e 0x18e638686388c23 0x1b6a31fc56311c1 0x236e2d586db91b6) (w 0x1262470c6db08e5 0x1324245497d8602 0x2606277884292ff 0x260e0638573048d)) (q (w 0x14ca4c2c1b11155 0x26262d68987913e 0x22aa4c0c4c91301 0xd9c4c4498b8376) (w 0x257e173895e931b 0xe4a49bc27d126d 0x219c4c1498f8a92 0x219e1478215058a))))) (q (q (q (q (w 0x10341c9499184c2 0x116c42a49938aca 0x143442a445b88b2 0x8d42af83a4932b) (w 0x214e13e8852932f 0x26664c989110b5d 0x96412b820b11a9 0x266e1b4831891ab)) (q (w 0x11d24cec41b0745 0x114c259892f12ca 0x3dc4a182ce925f 0x243629e890c92cb) (w 0x1c4a34fc69f0645 0x1f3a4cfc49910d6 0x1f3a4d0c83d0ae6 0x10e24d1c8470ae2))) (q (q (w 0x26961e183c506fe 0x1124305c60b0d5d 0xeb435586888d5f 0x12d418089a78626) (w 0x1a0e38586829353 0x17de38785f70005 0xeb24d5c5830bb9 0x2124d6c3770846)) (q (w 0x2fc1e049af8e82 0x26ce22f84a29363 0x26d60db851f0949 0x3fa4dbc3670a65) (w 0xdc41d849b98056 0xad415b80849377 0x26fe05f83ae937b 0x23d24e0c0d301fd)))) (q (q (q (w 0x23d612b825501ae 0x270e1af835b0951 0x11e24e2c0d50781 0x9221c3c54d070e) (w 0x10a43ee49c7817e 0xfec13949c98fca 0x1bc431143fb87f2 0x272e2c185ae8c47)) (q (w 0xc2e223830b0759 0x184a4e6c2ff1279 0x26ba217c431085e 0x36c1e244318fb2) (w 0x10c022825c935f 0xfe41fb85ec84bb 0x273e070825687f3 0x44c00185fd0c85))) (q (q (w 0x185639186148bfb 0x19ba335c7230cd5 0x10842f8466f8cfe 0x17ee2fd800293a3) (w 0x1ca4e9c5a10be1 0x31c1d746238c46 0xb6c18449d586e2 0xc1e16d83068613)) (q (w 0x11aa21bc35d086d 0xb7c0bb446b85be 0x148e1af852282ef 0x10e217ec2d905f9) (w 0x1140e1443986ba 0x6fe02281be8387 0x702290c35f0a41 0x10c07141c1808a)))))))) (q (q (q (q (q (q (q (w 0x39e02180e681c7 0x17a072c04301c9 0x104030405f8082 0xbee16c82fa80c3) (w 0x33a4e9c2af13a5 0xec06840cf8076 0xc0e01f830281a3 0x15a182c03f0609)) (q (w 0xb4417740578072 0xbc616882f085df 0x146a219c3570865 0xb5c22e451b86b2) (w 0x6b601e81ac88bb 0x6aa066c03b0199 0xf40d741ab807a 0x243e10a890e835f))) (q (q (w 0x256a426c5711099 0x14ec1c3495b8ace 0x27561e789d4870f 0x19a202cc03900b1) (w 0xa0449c466984f6 0x116e16b845a9273 0x2452425c5731095 0x2c49f491584fa)) (q (w 0x26a62b789a8927f 0xa185c3d10615 0x180400146058c0a 0x180631080728007) (w 0x242039c61d00e5 0x18a405540918c4e 0xc8e34e83228157 0xfd230ec6b907e9)))) (q (q (q (w 0x1adc1fa46218d76 0x1176369845c87eb 0x154a313c7050aa5 0x1c242a946298e0e) (w 0x2ae39180aa8aa7 0x1a3a1fac72307e9 0x1bf4372468f8dfa 0x1ade37e86fa8d3b)) (q (w 0x1a42048c6fd0121 0x1b3c35946918d9e 0x1876367861c8d67 0x189a336c7170cd9) (w 0x1c3434646278e2e 0x18a638686288d1b 0x195232ec67f0cb9 0x1c3c37546558cfe))) (q (q (w 0x1ce38780728cff 0x17ea30dc7110c35 0x1c4434b45fb8e22 0x1a1638586848d2f) (w 0x18c2315c70b0c55 0x1c2c32446318e16 0xe37880028c93 0x185a191c6c10645)) (q (w 0x19c432346178ce2 0x181633886048c8f 0x5a16fc2df002d 0xc9c00b42d985b2) (w 0xb7616e8016864f 0x5a199c333002d 0xcc400b42db85b6 0x19c63f680168663))))) (q (q (q (q (w 0x5a35cc7e9002d 0x201400b46bb8f4a 0x1b3e3fc80168d83 0x5a369c78b002d) (w 0x1fd400b46e58ffa 0x1bc63de80168dd7 0x5a37dc76f002d 0x4c19b40179002)) (q (w 0x2e00583368027 0xcda00ac015066d 0xb4c18143378e8a 0xc1616983048607) (w 0xc12181c3550605 0x1d34338430586aa 0xc261ad83088ce3 0xb6a183c35b060d))) (q (q (w 0x1d3419b42db808e 0x1ae63a486b8866f 0x1b0235dc7390d75 0x1d6436746c18ec6) (w 0x1b4e39a86d28d9f 0x1baa372c75b0dc9 0x1d443f846eb8eaa 0x1bc639e86f08dfb)) (q (w 0x5a37dc7310df5 0x15cc4ea40178ebe 0x19a610a86688e0b 0xe9a383c2d9074d) (w 0xabc47247098abe 0x11842b0470b844e 0x147423284e08e1b 0x1c4630386c28e1f)))) (q (q (q (w 0x9aa38bc51d0945 0x6840f282450a7e 0x15b41224723842a 0x1d161a482fa8e6b) (w 0x117c3a8c48b0912 0x6143cb876f8986 0x1e6426081d102fa 0x19dc432864f1276)) (q (w 0xa3c02a82c70ce6 0x1e0c3c6821504f6 0x1e1a3c5c7870eca 0x9843b347a584f6) (w 0x1e2e3c587bd84be 0x18961aa86250609 0x1fa6299864f0df1 0x1fb633386b30761))) (q (q (w 0x17f23f8c6430225 0x9b42ee81e707e6 0x8542b6858f1232 0x1fe60ab89908feb) (w 0x1ff602a83dd1279 0x200600a80130da5 0x201600a80130fa5 0x19d2472c17d046d)) (q (w 0x9ec163826d0cda 0x196403181f88cdb 0xb1c0858675025a 0x2424eac27b0cda) (w 0x188c027815306da 0x4b408980630c8a 0x163c336810b07e6 0xe2c227406386b2)))))) (q (q (q (q (q (w 0x253c096c31b0123 0xf6402a84c106ce 0x1a3436687d50717 0xb3433b867b0c72) (w 0x44c31780ce93af 0x4ec2148425014e 0x163c48785dd0cda 0x33e2f987810ada)) (q (w 0x22cc2ed80630bb9 0x68434d86730cf2 0x24cc12280c10186 0x15b41478215121e) (w 0x2194339869a8c5f 0x16044b1862f13b3 0x18a317c28f0b92 0x176c2ee80c10186))) (q (q (w 0x15b42c7890f1266 0xa3c13d8723042a 0x55c1c5881480c7 0x55c1c54723906a) (w 0x1b3403187229267 0x19ac45986390d1a 0x19dc33c867b10ca 0x18bc2f9869b0ce6)) (q (w 0x18e3de8289051e 0x29c09a81830fe9 0x138c336890f13aa 0x17242e6858112c6) (w 0x19ac432827b042a 0xa3c34d86731166 0x19cc43288b3019e 0x1db4397869b0512)))) (q (q (q (w 0x1ef410a828f00c6 0x33e0ab89d680c7 0xa6c3f289631209 0x1f6c3b58289019e) (w 0x18e3c587bd00c6 0x55c3c9838b0f19 0x1b3433b868d0c72 0x1d94147869b0cf6)) (q (w 0xe2a067c7870f7a 0x8e20c1c68d0d9a 0x33c1448131005e 0xd94309406380c6) (w 0x4c62e785f4819f 0x18be02a84c112dd 0x20cc0ab838b1025 0x1b3433b868d0c72))) (q (q (w 0x19b6147869b0cf6 0x1dfa391c4f312b5 0x1ef403187e30cda 0xdd406080aa80c7) (w 0x15426081d08157 0x13c0aa80f88cdb 0x109421686128f17 0x201600588048feb)) (q (w 0xc0a4eac68d0df1 0x176a4ebc6010d0a 0x1d924edc5690a22 0x15ac47e49dd8512) (w 0xb8417f831291fb 0x138c28584870946 0x1adc4efc5330a62 0x277a4f0c45f0d1e))))) (q (q (q (q (w 0x65c24449df88be 0x148c1c082dd09aa 0x128c2b081bb037a 0x17cc10f894d094e) (w 0x15824f1c4c308be 0x15f44f183b71122 0x22462878696876f 0x278e10f89dd0465)) (q (w 0x1da24f2c17d0469 0xf9c2bd49e793c6 0x27ae43f89da93d3 0x27b62c78295058e) (w 0x27be271850b0a59 0x27c6202840b0d3d 0x234e279836711a5 0x27ce2ec88890759))) (q (q (w 0x128c253820d0a45 0x27de47e87c693eb 0x1a34366838b0f7d 0xb3433b867b0c72) (w 0x17cc3e78157052a 0xd9c4ef49f984ca 0x194c32786910df2 0x1541ed84c103a2)) (q (w 0x8c21edc4c304ca 0x87c1db49df843e 0x130c22f88090e92 0x12242df89de876f) (w 0x130c1db83db02fa 0x99434d43b788be 0x1a44366893287b7 0x13040e886530c7a)))) (q (q (q (w 0x1e322dfc26500aa 0x16fc4fdc21f120e 0x27fe0c2880e93fb 0x1a3431c82651265) (w 0x24ce33d86cd0cee 0x994167827913bd 0x280449989fe9403 0xedc4fe817d02ae)) (q (w 0x176c43f83da876f 0x15a4288858f052a 0x27f62f98811102a 0xf6a4ffc58f13b5) (w 0xa543ce4a019266 0x5f44ef82891402 0xedc4fe85f30b7e 0x27f61f3857c876f))) (q (q (w 0x15ac214867d07b5 0x203440a858f052a 0x8ca1edc5bf0be6 0xedc1ed45bf84f2) (w 0x117c2618488876f 0x28060c2883687b7 0xeda501c58f11f9 0x7021dbc21f13ca)) (q (w 0xedc4fc4a058416 0x1b3437f43b793ce 0x38421c83be93f3 0xede03183b6940f) (w 0x1be437f86110305 0x60e1b385310e02 0x96410581710381 0x282e36b84749413))))))) (q (q (q (q (q (q (w 0x25641d786ab0c69 0x1e1a506c37107b2 0x28464588a0f8512 0x1ee2509c6cd0891) (w 0x18c1db8a159422 0x55c49982cc876f 0x22cc5014a1784ca 0xa5450cc69b0ce6)) (q (w 0x25ce4b985c89437 0x55c16789330f19 0x25cc13c82650512 0x287e26a8520943b) (w 0x288610f89e503a1 0x23f2511c18508e9 0x279a512c58f052a 0x19545104a1d943a))) (q (q (w 0xedc0318a1c944f 0x287636b868a876f 0x28a614e829f0c01 0x1f543f085110305) (w 0x128a515c4ad0986 0x184a516c2ff0a16 0x281c1e14a2f880a 0xec01c80f4940f)) (q (w 0x200600588009463 0x19c0f485f90c31 0x1e4a519c1f903ea 0x28de4588a358512) (w 0x1f1251cc2890b91 0x18e03183b7146e 0xede2cb84ff0b95 0x177251dc89d0a59)))) (q (q (q (w 0x10141c942a7854e 0x115423a4a3d86e6 0x13044db4a3f89ca 0x290e0c281ca9483) (w 0x55c16789331025 0x14c2522c26504f6 0x24cc16749f993f2 0x204c499c26502ae)) (q (w 0x1dfc5228832948f 0x27ca031c0630fc6 0xa544ff4a458a22 0x5400986ba9493) (w 0x241c3c14a4b8016 0xa243c14a4d843e 0x294614488b0949f 0x44c0d6864b0c89))) (q (q (w 0x30c100816b07e6 0x29242ee85db0182 0x243c122891904da 0x19cc432866b1166) (w 0x15b414782150592 0x192e13d81ad8b1e 0x1292529c6290e4d 0x55c3254a558a16)) (q (w 0x17cc3db87bd0c97 0x1eac5254a578ece 0x1ef432587669497 0x293c2e4464b8f3e) (w 0x1e7c52b864b12c6 0x18c3d087b5149a 0x11f4175869680c7 0x14542ed464b947e))))) (q (q (q (q (w 0xa962c782a5149b 0x14cc29683651121 0x115c1c386149123 0x10b41534a4f8302) (w 0xb5c30a42a78b1e 0xd5c2ec4a5785aa 0x10941fa4a5986b2 0xb1a1fac373080a)) (q (w 0xb441ca4a5b8522 0x102c223439585aa 0xa40e84a5d86ca 0xd5c22640298096) (w 0xb7c2b04a5f86a6 0xcec1c84a6185ba 0xd64298433b867a 0xe407b433d86a6))) (q (q (w 0x10142244a638076 0x295c10a87ba94cb 0x29a614a869a94cf 0x760e5801d039d) (w 0x14cc448836d0c3d 0x66c0be81ca9123 0x29b62c685dc94d7 0x187a0c0c18108e9)) (q (w 0x125a154c2ab0552 0x55c16442ab8336 0x2c009801694df 0x146a538c827002a) (w 0x13c434b4a738dda 0x91a325ca3f0c96 0x29ac25242a18542 0x7440b381ce94d7)))) (q (q (q (w 0x5fc0ce81ca82cf 0x29de089826c94eb 0x17fc4a3c04b128d 0x1d5c3094a7594ea) (w 0x184a53cc81f0fee 0x6021caca31072a 0x894378418188ae 0xd4c1ab84469463)) (q (w 0x18540b7826e94f7 0x9be02a831882df 0x3da09ac13504d9 0x44a0a7c14f0186) (w 0x85449d4a7d8c82 0x2a06266861294ff 0x1bea541c2250df5 0x29343094a858446))) (q (q (w 0x73a526c6970552 0x1e243094a878482 0x66c12a4a898e66 0x85406182a09517) (w 0x2a3622a84728543 0x11220bfc17f03e5 0x288a099c1330276 0x1a941c7413b88aa)) (q (w 0x1a941c844558e32 0x21c42d74a8f8e32 0x2a4e24e85ae9523 0x162413e8a9582ae) (w 0x24ec44b89fe952f 0x21d24ffc2150546 0x264a43ac565081a 0x5f411c4a9987b2)))))) (q (q (q (q (q (w 0x2a7636c847d1537 0x16ac18d868d0e31 0x2a7e2b2840d06ce 0x9942b2840d152d) (w 0xdb41b288c8952f 0x23da464c5330a5a 0x5561ec836d02aa 0xd5419e89d50631)) (q (w 0x87c11a433d86a6 0x103454785aa9543 0x14c2547c56507b2 0x1d142454aa3913a) (w 0x6fc004817107b6 0x117c25384a30a3e 0x2a9635986668e8b 0x26223f6c7ed0491))) (q (q (w 0x11542d74aa789ee 0x2aa62b283730812 0x133c08986470d3d 0x9b4053826b04da) (w 0x11cc2a6838e899f 0x2ab617384bf1557 0x128c0dfc20d037d 0x13ec511420d894e)) (q (w 0x293c0c38604955f 0x150c1ba83870d3e 0xe3c27c84eb0aa2 0x12fc4aa8aad1552) (w 0x1b64352871305ce 0x10342b285af0e32 0xb8c309438787ae 0x13ae1eb8391147a)))) (q (q (q (w 0x2a840cd817d0391 0x3dc05f860584b2 0x28b42ec4955843e 0x15ac35588b3075a) (w 0x16b444f852a945b 0x15ac21485d8947b 0x1a344e684a2949f 0x16b451e87190a16)) (q (w 0x16b24e6c3670982 0x13ec556c85d0e36 0x142c24a4ab1955e 0x2ad644f852c9567) (w 0x12742da4ab78732 0xf6435787049573 0x2af62ad83a49577 0x1acc49d85510759))) (q (q (w 0x126437486e7116e 0x2afe2b881a504be 0x153449d8aa50759 0x15c425c8abf0a9e) (w 0x85c10c85fa957f 0x614279892e842f 0x2b0606d88a6925f 0x199209dc4ed0275)) (q (w 0x28242dd44ed8d3a 0x12540cf89949413 0x1b9a0cfc45b0932 0x10a424a844d0d9a) (w 0x7ba4cac5690602 0x2a94382417982f2 0x4641394aa59306 0x8240bc4ac3845e))))) (q (q (q (q (w 0x8261ef870282f3 0xd9c227897b0da1 0xb2c43985ac958b 0x1adc33c4ac789ee) (w 0xb2c565c5331593 0x25ea567c4f7159b 0x544164497b829a 0x18a438c4ad18532)) (q (w 0x1ee42c487cc8c53 0x16c444f852e95a7 0x2b5e17c82d895ab 0x198c0ba81970fa5) (w 0x201256cc2330472 0x157c1d14adb882e 0x1c242e1848c95bb 0x31c3dc45c38aba))) (q (q (w 0x18e432780f712aa 0x99402a82cf0cee 0x1dac3ea87dd02ae 0x15f41e483e507be) (w 0x63c3e9837d1182 0x2b7e0c987a1032e 0x12e44bbc977059d 0x1f540ab826500aa)) (q (w 0x1f842bf83e50ed6 0xdf40be8adf0c12 0x1e840cb818f0fa6 0x15fe56c82790326) (w 0x126256cc45f094d 0xc044cf4adf90d6 0x1f843d085b1034a 0x12b426184c909c6)))) (q (q (q (w 0x122c24684030fc6 0x1f4c17c87090b86 0x9e42ae82250446 0x14dc29a8239046a) (w 0xf7c3ee87d50a72 0x12362bf8aa10f72 0x265c112822315ad 0x1d0424685c3846a)) (q (w 0xc043f6448d8afe 0x14f429d8535034a 0x13fc28088048aff 0x2acc2f447ed8fb2) (w 0x272434485f310d6 0x12d44d483130842 0x14ec29c853506ce 0xf7c4cfc7dd0602))) (q (q (w 0x10442cc83a30792 0x1f7c17085630fc6 0x267a559c7d5091a 0x158c3f183ab07a2) (w 0x1f5424687df05c2 0x10e42f984a095af 0xf7c1df83c30292 0x1f944e48a4495c3)) (q (w 0xf441808ad70b2a 0xc245598ae10fba 0x14dc29a87410fc2 0x1f7c2b187e30a76) (w 0x262a522c7d5091a 0x15e426381990022 0x272424f87b91542 0xbd42ac859512c6))))))))) (q (q (q (q (q (q (q (q (w 0x158c3f1874111d6 0xf943b5848d0fbe 0xb3a17ac3df0fba 0xd9c25d85331592) (w 0x9e4271826102ae 0x2a842e485c50f72 0xbf440280330b2e 0x158c3f187d905ea)) (q (w 0x29143ea848d0fbe 0x23ae1f2876b073e 0x19544c5c2650cd9 0x224c368817d0f42) (w 0xd9c3dc844d1542 0x1f944e48157093e 0x1f8c3ec85f30aea 0xf2424687df0ac6))) (q (q (w 0xf7c3ee83e50ed6 0x2ace28285c4893f 0xbd447583350b32 0xf7c1cf8307093e) (w 0x1f7c2b187e30e82 0xbd652287d5091a 0x18ba1cfc68f0d95 0x170411c449f87ba)) (q (w 0xbf4019857b0c5f 0x1f8c17a83a3068e 0xbd624687df0ac6 0x15ea475c5f30af5) (w 0x291610f82330b82 0x1f8c1d3841b0f0d 0xbd424687df0ac6 0x6440c587d285eb)))) (q (q (q (w 0x157c507823295af 0x1f7c2b187e305ea 0x259c07b42f5891a 0x12fc02a848d83a2) (w 0x2b86264857892cf 0x14c414b808b1501 0x73c4d6844f0a66 0x1bd41c482e31276)) (q (w 0x22dc32a86b30d9a 0x1ba4373886b133e 0x24a424c80cb12c6 0x1f5c3ee83010afe) (w 0x14e429a873f0fa2 0x15943f1853d0a76 0x1f541eb8367095a 0x130c3f081a504be))) (q (q (w 0xbd43ed85670fbe 0x24ec44b89da8117 0x17cc3f2829b0713 0x97c04583e30af6) (w 0x15943f1853d0a6e 0x159c3ef84c30fc2 0x16ea045c2f50fb6 0x1f4c0698941140a)) (q (w 0x1ee45508197031e 0x1f7c26181c50116 0x22e17a87db0ace 0x142c2bfc5f30bd5) (w 0x60c14687e512c6 0x55c1328a171456 0x12b43ea808b0ed6 0x15943f185670fbe))))) (q (q (q (q (w 0x15fa045c2f50fb6 0x142c28887e512c6 0x55c50b8183051a 0x18a4cfc4b704ca) (w 0x8cc2e0828902be 0x18e0e2821f0af2 0x15943f1899f0fa9 0x28320afc2f50fb6)) (q (w 0x14d40638abb071a 0xee43a24a0d82ae 0x17b42108a0d0fba 0x1f944b185f30aee) (w 0x1f7c132808b038a 0x1ee42b287e30ace 0x1f522bbc2f50fb6 0x283617a87db142e))) (q (q (w 0x2834146829b0aed 0x18c3dc815f0fc2 0xbd43ed85650fc6 0x2afa031c76b0116) (w 0x14dc1c4415f8602 0x278439443898a7a 0x1f741b384c111fa 0x15f41e483e30faa)) (q (w 0x97c14d83890fc2 0x15e42f987e50a6e 0x159c3ef808b00c6 0xbd43ed85650fc6) (w 0x1f6c2b287e3142a 0x228c570406385ea 0x1e84045c1930992 0x159c3f187df00c6)))) (q (q (q (w 0x18e17a87db0aca 0xbd63ec841115b5 0xbd21c4c2231309 0xbd62e385cd0b2e) (w 0x24822bbc5971009 0x213a328c29b0ca2 0xe0c03187d5079a 0x235c1c748a386e2)) (q (w 0x14824c2c47311af 0xf943b54a0d841e 0x171a540c7db1457 0x10743f688050b2e) (w 0x1fb255dc7d9082a 0x2aec2e485cd0b32 0x105420e85769577 0x15de3ec85cd0b8e))) (q (q (w 0x293a2e6c0631445 0x1c9c1d68abf8a92 0x125437386e30d66 0x2b8e36f849495b7) (w 0x2b964c5886f0ed5 0x2262573c05512a9 0x19544aa489982ae 0x15429987010c22)) (q (w 0x9940ab836707ba 0x2bae2bb878695d3 0x14c40e784931279 0x1f841b383dd00aa) (w 0x256a576c4c30faa 0x2aec36b87df030a 0x130429987870dee 0x1f5457584e306ce)))))) (q (q (q (q (q (w 0x1c0432a8ae492b7 0x6143ea83670a66 0x10442e44abb897a 0x2aec3ef87ed0b32) (w 0x256c3ed82f509c6 0x256e279852c85eb 0x14c217aca0f05e9 0x17a2507c3670982)) (q (w 0x230c1664abb8842 0x1084146844d15cb 0x14c2575c5e90bd6 0x131c2bc4aef95c6) (w 0x27244b185e895e3 0x269c494850b0842 0x15bc180837115de 0xf8c3ed87dd05ce))) (q (q (w 0x1f5425a836710de 0x1f7c229857b0792 0x2bc43f085790992 0x14ca579c2f50f42) (w 0x216c35b82cb110a 0xa3422686d10d96 0x258c2f485eb0842 0xd9c28585110fca)) (q (w 0x1f5457887e1096a 0xbd43d0857b0792 0x2216579876b02ae 0x17b42e284d51419) (w 0x28363f289630bd2 0x1e1c27182890aed 0x272425087db12be 0x10842018a0d0b9e)))) (q (q (q (w 0x1b5c366844d089e 0x221429886f70dfe 0x1f7c579876b02ae 0x15e42bd84c90792) (w 0x1f8425a836700c6 0x1f5417a87a115e2 0xbee01982fa85eb 0x23f22bbc87f1131)) (q (w 0x11ea43fc3af0a92 0x15441d748858a9a 0x283606383d31306 0x1f52067c36d019d) (w 0x1f52579c7dd07a2 0x1d041844af587ba 0x1dac56087da95ef 0x10e420883a29583))) (q (q (w 0xe94016810495f3 0xe8c20b82fc95f7 0x11942b04afd874a 0x2bf4019862e95ff) (w 0xde4317c3a50746 0x130c3ea83d70fb6 0x2bf617a83c90afa 0x229c10480d915f1)) (q (w 0x36617a85f306f2 0xf741eb876b0fb6 0x2bcc57e8af70faa 0x153424a4af78792) (w 0x1ca4359869d075a 0x272448f83010e56 0x2bf63f285110fba 0x22dc34e81650f41))))) (q (q (q (q (w 0x1f7c39687290992 0xa6c2a3845313b6 0x2c0e35b85309603 0xc6c205891b0fe9) (w 0x21643478673109e 0x91c330866510ca 0x162c21083c5017e 0x276c2ef854b0a92)) (q (w 0x13243ef82e71546 0x213424b81a50f42 0x18c39f87d10fae 0x144414d856d095a) (w 0x1f6c3ea83671602 0x91c05f83c48cc3 0x276c2ef854b0842 0x1ba437188b70e4e))) (q (q (w 0x113248dc5110ada 0x10840ab85df0c1e 0x198406c82090ed6 0xc241b38afd1236) (w 0x12b457b87410faa 0x144414d856d0afa 0xbd42f987e50fc2 0xf041bc884e81b3)) (q (w 0x91c16680bf087a 0x1524432885b10b2 0x1bdc21089c90a96 0x177c2ed86f50e02) (w 0xa6c2b680630a62 0x19863ea83670fca 0xb343b5814d0205 0x184a48dc85b1132)))) (q (q (q (w 0x14cc0a8815909e2 0x246c3688701089a 0x17442c68247017e 0x1cfc3e887d70a96) (w 0x143c28a829b0ada 0x1a14182893c9603 0x2934582c69900a6 0x1a4c380853309e2)) (q (w 0x8ca526c3670ada 0x2fc13c82470426 0x293442d891b1242 0x177447e842d084a) (w 0x1cfc3e887d71602 0x143c1b3829b0ada 0x1fd453686129237 0xb34278815102b2))) (q (q (w 0x219435b86730a66 0x1454287891b0cca 0x1cfc3e887d70cc2 0x1f7c3f2829b0ada) (w 0x14ca330c7d506ce 0x1ca435b891b89e6 0x1f543d083670cc2 0x123c26184c70fbe)) (q (w 0x15f42568af701b2 0x246a06cc2f50be6 0x12b43ea866186ce 0xc62526c7290d6e) (w 0xf1408382ff0092 0xb343b5814d01b6 0x1be442d868d1132 0x1f541b38a0f0e02))))))) (q (q (q (q (q (q (w 0x1f942ef84211392 0xb941894a6d895a 0x2c0621487f50c4a 0x2c1e18c80490211) (w 0x138c584c2e508e5 0x151c2c685cb0c26 0x2c1c18288fd0b02 0x1b3458084470806)) (q (w 0x1be437f86d70d1a 0x1f9403187d10dee 0x53417a83670be6 0x180434281570ed6) (w 0x54439f87d702b2 0x143c25682791236 0x145428887d506ce 0x3643dc8a4d14da))) (q (q (w 0x17cc3f28af70afa 0x16343094b0b85ea 0xc1427888fd161b 0x1a3435b8b070a66) (w 0x2c2c16386770cf2 0x5643b586010d0a 0x1f5c0a6815102ae 0x1454256873f0fa2)) (q (w 0x14443ea83670a1e 0x3643dc8a4d14da 0x17cc2be87e515ee 0x2c145804b0b85ea) (w 0x13c41f58429085a 0x1b34299844f089a 0x19e433d868d0d6e 0xd9c58582cd0cee)))) (q (q (q (w 0x144428a850f0faa 0x1f443eb8a4d14da 0x12b457b87e50e7e 0x3643dc85f30afa) (w 0x26bc3b543eb85ea 0x216c2ef88990842 0x283c37a87011166 0x1f54288856915fa)) (q (w 0x1f7c26187e10612 0x2bdc3f2874107d6 0xbd42f9857d095a 0x213a1f5c0d90f72) (w 0x1524210843d0412 0x21644ed85df059a 0x1c0437b88b310b6 0x144403185310dea))) (q (q (w 0x11ca4d7c7d506ce 0x13c4172890b11a2 0x1fd2485c36708a6 0x14444ed85df0b16) (w 0x15a44d78afc949b 0x13243f083090faa 0x1d041f587a1098e 0x15f42568af70fca)) (q (w 0x11321f5c2f50be6 0x27e60ac89af93f2 0x113452e81571581 0x1bfc18086cd0fba) (w 0x13243d08a0f15de 0x151c309890b0fbe 0x17642c5858d13f2 0x1cfc3e887d71546))))) (q (q (q (q (w 0xa7414f84ad00c6 0xc242b4851106ce 0x2a322ecc741091e 0x125c27286e10dae) (w 0x114c17380870fea 0x6d43ef80851216 0x267c0cd87a10992 0x3842af876b04aa)) (q (w 0xf141df87db01b6 0x176421089c90412 0x123c28885690612 0x1d0439f87d10fae) (w 0x12b457b80630fb2 0xa3406c87b90afa 0x17cc3f283eb053a 0x4ec58040e185ea))) (q (q (w 0x5f44ef413b86ce 0x14c16781d104f2 0x1b5c346813b02b2 0x1bdc37c885b0caa) (w 0x1f5c2eb8a0f0e02 0xa7c031873f0fa2 0x13c4584413b853a 0x151c2c5858d0c26)) (q (w 0x1dac5838305149e 0x1a14226814d02ae 0x28a436b868d0d9a 0x27e437b86f90dfe) (w 0x1f443eb8a0f1546 0xa7414f80630e7e 0x2a406644e586ce 0x184c1f68627075e)))) (q (q (q (w 0x1f443eb85cd09e2 0x2a636b80630e7e 0x2fc0e78049020d 0x153422b83af035e) (w 0x1dac58383050152 0x1134223814d02ae 0x1aac32a868d0d9a 0x1bd438086f90dfe)) (q (w 0x174c1b3829d053e 0x4ec27285d50a1e 0x131c3d080d90f72 0x3843f084c30fbe) (w 0x1a1457b857d095a 0x1f5c51486490c62 0x17cc3f2873f07d6 0x1f7c1b3891b05ea))) (q (q (w 0x12b407087e10986 0x1bdc48d40a98afa 0x130c3ef83670152 0x15f425680e10fc2) (w 0xc6c23885328153 0x195434686b703a2 0x113436886c90d96 0x4ec054815900a6)) (q (w 0x130c26387df0f42 0x1f941b380e10fc2 0x17cc2be84ad15ee 0xfac06c87b905ea) (w 0x4b407c40a98faa 0x1bfc308868d0d9a 0x1f7a06cc7010df2 0x25bc33c82e713c2)))))) (q (q (q (q (q (w 0x14442eb87e1059a 0x55c02880d90a62 0xe7c18940e186ce 0x102c171844f025b) (w 0x145428786250fea 0xd9c21684290a22 0x6be14e82cc8277 0xfae34686f90a61)) (q (w 0x19e40d786250626 0xd9c21684291606 0x1f5c3e8873f0276 0x115e435868887db) (w 0x3ca272c313092a 0x5b405f8553070a 0x18ec0cd81ab04b6 0x21ac37a853082db))) (q (q (w 0xa6c3dc816d092e 0x29342c58459051a 0x187c20586490d2e 0x1ca40d7844f0c02) (w 0x1f443eb86790d96 0xd9c0ab80630e7e 0xfb44cf8b030ad2 0x4ec1b38425085a)) (q (w 0x1dac0ab857501c2 0x1f541ef87db07c6 0x1f9457b80a91392 0x1f4439f82f50be6) (w 0x11643fa416d8fae 0x216c18681af092a 0x1bd438080d910d6 0x4ec1b385690a62)))) (q (q (q (w 0x17cc3f2815701c2 0x1f5c3e8873f05ea 0x6543e941ab85c6 0x15405881750f42) (w 0xdfc20080d90ac2 0x1fb42de85b70a56 0x117c243848b09c6 0xb9c3ef81ab0fc2)) (q (w 0x38409d816d05c2 0x1f543ed815706ce 0x27241f183df0ed6 0x1cfc3e887d70842) (w 0x15d457b85f30fca 0x912058c2f50152 0x1ee42b6829b122e 0xeb206cc19b0372))) (q (q (w 0xb9c3ed40e186e2 0x1f54183831307be 0x12a422f82ff0fbe 0x1ee209dc741094a) (w 0x5f414d827913be 0x1e840e582cd059e 0x1f8409d819b01b2 0x1a344d7850b0a22)) (q (w 0x2194459885b0caa 0x113436286d10d92 0x5b62c58b0c8277 0x4ec0d5c3670fa9) (w 0x143c5518a4e8277 0x4421bfc3670b16 0x1aac1fa85e1014e 0x163420284470d8a))))) (q (q (q (q (w 0x1a8c1c740a78ad6 0x102c1718a5d0223 0x145455185de87db 0x29c34b43f5853a) (w 0xfd430f864106fe 0x1f6c1b3837107da 0xf8c1f287d50fba 0x5440ab81590ed6)) (q (w 0x1f443eb80b10276 0x17cc3f280630e7e 0xbd4054857515ee 0x138c0c983da814f) (w 0x1ca4058c6b70a5e 0x1f7c14e85150bbe 0x1ee41de825a8277 0x129c146829b060e))) (q (q (w 0x22cc42d80d9059a 0x113436286d110ca 0x1f5c09d861f02b2 0x1f7c22f87410e7e) (w 0xdfe1de84a68277 0xa6c3dc81b904b6 0x24418a4401851a 0x18e434686cd01f2)) (q (w 0x14416686770cf6 0x19e2048c15706ce 0x1fd428a81af0162 0x1f6c0ab84010122) (w 0xf8c1ef83050ed6 0x1a1409d89c90852 0x1f443eb86990d2e 0x117c1b387e50e7e)))) (q (q (q (w 0x14ba048c7e10fbe 0x1dac0ab82cd1592 0x293c3ee83e30802 0x13a429786f51166) (w 0x117c048858b0a1e 0x13043ef87e10f42 0x1f941b384bb096a 0x2a42ba8af70be6)) (q (w 0x2463ea80a705ea 0x1ee4516855d04ad 0x1444146829b0fc2 0xebc52788fd017e) (w 0x10942c686ab1166 0x2a02058c3770ad6 0x11342238157080a 0x1fb417084868277))) (q (q (w 0x1f7c3f0838f08be 0x12ec25a840506e6 0x1f741ef87d50fb6 0x1b1436380b110b2) (w 0xfa421281ab0276 0x2bdc2f987e500c6 0x29c17a80a90aea 0x117c20085dc8163)) (q (w 0x1f843d085430a92 0x12d426083ed0fbe 0x4ee03187d50976 0x1f741b883ed0fa9) (w 0x17cc3f280630276 0xbd4054857515ee 0x4ee36288b3014e 0x1e8422f80d9094d)))))))) (q (q (q (q (q (q (q (w 0x12d426087df0fc2 0xf7c3ea83070976 0x2194459813b0fb6 0x17cc3f287410d8a) (w 0x29c17a80a90aea 0x1f6c0ab8a2a81b3 0x2bdc06c8a5d089a 0xb3206cc3650152)) (q (w 0x117c368840110b6 0x1f7c3f087a1089e 0x12ec25a84c10816 0x1dac3ea87db02ae) (w 0x3644e483e307be 0x2bdc2f987e506ca 0x29c17a80a90aea 0x2a60d5844c814f))) (q (q (w 0xa7c216815115ca 0x2bdc05880a70122 0x24617a85f30fca 0x29e3ee83d115f9) (w 0x2c6039861900cd 0xb9c3ed8a450751 0x1ee40c288d305c2 0x131c3ef87a104be)) (q (w 0x18c2be84ad0986 0x55c22640d98122 0xf941ef876b1392 0xa2454e413b8792) (w 0x4ec3ed82e70f0e 0x14cc37c86ff0d9a 0xd9c2f9806309e6 0xbec243413b85ea)))) (q (q (q (w 0xcac27f82fb87b6 0x6e44a0430588be 0x99413087a10f72 0xc1c1de83e30ed6) (w 0x12ec09d43158e82 0x98411587b88277 0xe743b587d30ac2 0x121c1f282f902e2)) (q (w 0x27d426a830507b6 0x15d42f984a70946 0x1f7a182c45f05ea 0x1f644a683050276) (w 0x24406c8575062a 0x177a06cc7d505ea 0x96414680bf1116 0x1534494413b84aa))) (q (q (w 0x14443ee8301132a 0xc1625a83670fca 0xa6c3b583e315f9 0xf243f2856904c2) (w 0xb041824315896a 0x1f5418a8a14860b 0x3643f080910afa 0xc1218ac2f50be6)) (q (w 0x1f942b480a707a2 0x52c4e740a78fba 0xf141e189a50abe 0x108410487da860b) (w 0x22cc36b85df12be 0x13cc29886f50dee 0x13243ef851100c6 0x1ee412f829b0f42))))) (q (q (q (q (w 0xc241b380a71422 0x1f8418a84ad0faa 0x17cc3f2874101b2 0x1132048c09105ea) (w 0x1c9c43f40a79186 0x36633388950d66 0x22440678343088d 0x1454287858d0c26)) (q (w 0x177c47e815102b2 0x1b2437c8727059a 0x227450742f58cee 0xd9c22643158bbe) (w 0xe7614082c68687 0xb8c013819f0f41 0x264c1c784c90142 0x21644dd89ad109e))) (q (q (w 0x1a2434586ab10d6 0x18c39f87d10fae 0x1f54180856f095a 0x1f8c3ed840d06e2) (w 0x4e4165419f8122 0x110c2a483af1192 0x16b421d83ef087e 0x19dc38c82810b6a)) (q (w 0x18c39f87d10fae 0x2aba1f4c5330ade 0xb8423943ef80c6 0x1dac1f289968803) (w 0xa6c43c44e984c2 0xb844cb44f18732 0x5f4550455382fa 0x16361ed87de8b17)))) (q (q (q (w 0x1e84256826515d9 0x19dc346864f0992 0x41a2dbc6790d6e 0x16ac3f145bd829a) (w 0x12543098091099a 0x10ac21d836106d2 0xecc18c85490a9a 0x21c434789ad0762)) (q (w 0x18dc31d86ab10d6 0x9940ab80f70c6a 0x18c39f87d10fae 0x12e418083d10ade) (w 0x13bc3ef45cd80aa 0x17661eb87d48ba7 0x95c11582290fa5 0xde41e08afb0bce))) (q (q (w 0x17643ed8af301b6 0x2bd43b583c90bea 0x100c1d143c18122 0x40c04b89bc8bb3) (w 0xec405f88f304ae 0xc4c2fa86890d56 0x1f643a083670602 0x157c2b784ad0782)) (q (w 0x2441d482e106de 0x1242de46198806 0xec418c844f017e 0x1c74355868d0d9a) (w 0x16bc2dec7130e32 0x103430c87da8c4f 0x1f8c031836f0c4e 0x15bc25683c10122)))))) (q (q (q (q (q (w 0x18663ea830106ce 0x18de20683710c4d 0x1a3418982e10749 0x1f6c2ec85af0e32) (w 0xd9c18086190c6e 0x2443f180630faa 0x15bc2be84ad0782 0x24427b87e28c33)) (q (w 0x16f62de85b48c6f 0x17c430380871379 0x1084215850b0a26 0xea417089a909ca) (w 0x16f4201840f0d3e 0x1cfc3e887d70c6e 0x1f8c03187d90e82 0x15f425683c10122))) (q (q (w 0xc041b387e50ade 0x192630583ac8b7b 0x184c0a8842b0896 0x1e840298aef0a26) (w 0xb9c17187df0992 0x67c20683130632 0xd9c18085bd0fb6 0x1f8c39f87d10fae)) (q (w 0x15f425683c10122 0x1b5c557419f8ade 0x67c3ea45bd8dee 0x15242c185850b0e) (w 0x1f8c30c85810a8e 0x2443f182810122 0x16f4299419f8fba 0x1f8c27780630a8e)))) (q (q (q (w 0x18c4c445bd8122 0x18661b380910fc6 0x1a262d58715088d 0x13bc2de82810c31) (w 0x1f543ef87a106ce 0x67c3f084c3098e 0x15f425680910fc6 0x24414087e2833f)) (q (w 0x13bc2de89888d2f 0x1f543ef87a106ce 0x1f8c03184c3098e 0x95a2dec4ad0122) (w 0x25741e2855f0bce 0x17d418483c581b6 0x1a5c2de80910e82 0xe3a0cfc57d033e))) (q (q (w 0xc6234fc6cd0616 0x1e82351c4b50602 0x121c0dc84e3139a 0x1a8c3f0845f094e) (w 0x1f8238ac36700c6 0x142c4dd856f1366 0xc4407f8531017e 0x53438a8049061a)) (q (w 0x228c1c7844f05c2 0x1a3435286b70d9a 0x1c6438d871d0d56 0x103403185af0e26) (w 0xc363ea836706e2 0x16d426089e10e35 0x121c0dc84e30f42 0xc46031845f094e))))) (q (q (q (q (w 0xec421580a10199 0xc443f08301075a 0xb8417186990c62 0x22044518993071e) (w 0x18c3e887d70d4a 0xd9c1b8840d0476 0x13dc2da40a18faa 0x161c0508719019b)) (q (w 0xa04186853f0b0a 0x15d407483c100c6 0xf8c3ee8741060e 0x67c1f287db081a) (w 0x1a8a050c0910fc6 0x67e029836b07d6 0x257c47b86cd0db9 0xe82186c4ef06ce))) (q (q (w 0x11cc2da82e10806 0xd0c36386d710e2 0x1f6c38183790842 0x1f7c2778453061a) (w 0x1d0426487d50612 0x12b404887e300c6 0x114c1f743118fc2 0x19d42db86d70fbe)) (q (w 0xc443d08265059e 0x15d40ab85bd0fc2 0x2843b583c1095a 0xe8604887e30502) (w 0x23dc36388710199 0x1f543ed8367081a 0x2443f1806307be 0x1dac1e0857d02ae)))) (q (q (q (w 0x2443f182810142 0x12ec4c440cd8742 0x3c454f43a189de 0x13bc17384bb151e) (w 0x33606687dc81e3 0x3e407b80b701a1 0xfae3a0830681a3 0xfbe2f2820f0575)) (q (w 0xb2a2dbc4c70951 0x12bc0ab847510ee 0x2443f184fb00c6 0xfbc2db87e108a6) (w 0x2a840be81930fbe 0x22ac12a80dd051a 0x2443f182810e82 0x3341d583eb043e))) (q (q (w 0x11d21f5c0a10ed6 0x1be41f445bd895e 0x11d436a86d90d56 0x1f7c27d8453095e) (w 0x334031817d0326 0x6e43f080910fc6 0x2843b582650f42 0x1e841f583e99542)) (q (w 0x18c6050876b04ca 0x87c31883e904b1 0x87c1f5825887d3 0xb244a180f687d7) (w 0xa3405f828102ae 0x2443f1825504b2 0x1dac02a83e90782 0x87c1f587a10142))))))) (q (q (q (q (q (q (w 0x22cc4d543eb8faa 0x1b7642885ae8c63 0x1c561b8840d1331 0x1fb628a850f0c25) (w 0x13bc2c6c17d0b19 0x1f8c29681cb09c6 0x55c16748518122 0x2443f1828110ef)) (q (w 0xfa4050876b10f3 0x139c2c285ac90ff 0x18c14085b49117 0x113a44ec0910fc6) (w 0x227438e86cd02ae 0x1f8c20784f506ca 0x2843b583c10122 0xa041f4849c913b))) (q (q (w 0x1dac0ab80910fc6 0x21443d0449d8142 0x1adc24b87e10372 0x19dc33c886b0c9e) (w 0x14a429382cf0ce6 0x66c1f483c1089e 0x2843b5815707d6 0x16bc2a3853f0b6a)) (q (w 0x1f8c1408063093a 0x3141d7449d8122 0x14a646386d0818b 0x1f8c14083e9093a) (w 0x2843b581570122 0x55c1e080a8893b 0x19ec36680a10ed6 0x144c29840a990fe)))) (q (q (q (w 0x72a461c4b710a3 0x13043ea48c98b16 0x2142464c19b1192 0x6e43f087d5096a) (w 0x1a8a428c8c90f42 0x6e43f087d500a2 0x1e8402789549193 0x10ec42886131192)) (q (w 0x1adc44580a90856 0x21c431c864f0d1a 0x21fc33a86770cf2 0x18c39f87d10fae) (w 0xfac1f480cd0782 0x2843b581570502 0x1f8c24e889d080e 0x151c2d540a18122))) (q (q (w 0x1a9442e871908e6 0x18c206884f0d4e 0x12ec277846d0706 0x261c2da40a985ce) (w 0xf062778532819b 0xfa61408157159d 0x2a840eb8255051a 0x21bc3b583eb86ce)) (q (w 0x12b410f80910fc6 0x127605085790faa 0x15243ee83010761 0x16b405f80df0a7e) (w 0x75c56b827904b2 0xf2410f8aa10466 0x1c6436a86ab0af6 0x12743ed895f0db2))))) (q (q (q (q (w 0x2443f184ef095a 0x15e43ea8ae10fbe 0x18c0508af10fc2 0x1b5620688a2893b) (w 0x18c11982790199 0x10342bc84ad043e 0x1f5443787db06ce 0x13dc04887e30142)) (q (w 0x332427c0910fc6 0x12b4574485186ce 0x1dac31b80a10af2 0x1f5424e87a1109e) (w 0x10ac21186128143 0x127632484468857 0x24f428980530856 0x1ab2324c30106ce))) (q (q (w 0x1444248484f90e2 0x124614d825f0ca2 0xc4c21e88c70d25 0xdbc1d482e11352) (w 0xa041b383d10bb2 0x12e404887e307ca 0x2843dc825f0602 0x10343ed46518806)) (q (w 0x194604887e30ca2 0x2bbc37386910c91 0x12e42a385490932 0x19261b383d10602) (w 0x189c389854d15bd 0x13d427386490b5e 0x1f443eb8367019a 0xf442b980630e7e)))) (q (q (q (w 0x12e418086510502 0x1f8c05087b9034a 0xb8c22d46278122 0x12641c780c905d2) (w 0x21ac35283b1135a 0x15cc38987190d56 0xba61b883d10602 0x184c22dc159059d)) (q (w 0x24ec1c7829705c6 0x216c45b885915a2 0x161c24c86e90dc2 0x16bc48685470b0a) (w 0xf943ed837105d2 0x19441e882810c4e 0x69425c830104be 0x18c39f87d10fae))) (q (q (w 0x1ee42b980910fc6 0x130c2be46278142 0x240b887508c93 0x1924253820d07ca) (w 0x2a2328c4c308be 0xf943ed80a986e2 0x1f7c04887e30792 0x24405487e28dc3)) (q (w 0x17d443740a987a2 0xea436b84008dd3 0x14cc2a384030dee 0xd9c1408619019a) (w 0x18c05487db09de 0x1f7c25f80910fc6 0xeac18386510dc2 0x1f8405081c50e82)))))) (q (q (q (q (q (w 0xde42ec40a98c4e 0x271a200c40d0fb6 0x12430f8107042e 0x74461814d02b2) (w 0x1adc1678ad1039e 0x1c6c432885b0caa 0x6942b887130e3e 0x564309401d84be)) (q (w 0xb1c1678ad1052e 0x4e40298612820f 0x914124884d039e 0x19dc432886b0c9e) (w 0x151c2c381070ce6 0x13d400e890d0b5e 0x97c14080cd09ce 0x18c39f87d10fae))) (q (q (w 0x2443f18401095a 0x130c3f081a50ae2 0x15f41b380a10f72 0x7605487dd07c6) (w 0x18c1b384ef0199 0x7434b87df095a 0x15f404887e30802 0x1dac05487dd07c6)) (q (w 0x2a642c838e803b 0x103c2c2885b020d 0x3344c48701080e 0x1b543ed44e78a66) (w 0x1f8c1f183e50fba 0x131c2be46198122 0x1f84328c3e30c4f 0xdf456b82348d2f)))) (q (q (q (w 0x1f6c1f285d90abe 0x18c31b85b5081a 0x18622ecc0910fc6 0x176230cc57b15c2) (w 0x1b5604887e30502 0x1e8433a884d90e2 0x15f243fc76b003a 0x13242e9489d8992)) (q (w 0x128a451c0910fc6 0x1f841f1845f060e 0x12d43ef850b0afa 0x139c1d0852f095a) (w 0x1d0439f87d10fae 0xa0405087b900c6 0x1d061b380910fc6 0x22341e488f70fb5))) (q (q (w 0x231e04887e30afa 0x11cc23a85530fb5 0x1f843ef845312be 0x12b42ba84c70992) (w 0xb8c215455380c6 0x1d04223838f0b0a 0x5643ee840d06e2 0x231c1e483e30fb6)) (q (w 0xa5c2a9857d111a 0x18641b38637058e 0x1a9436c86b70d9a 0x1f5c38c871b0e3a) (w 0x1ee4031873f0fa2 0x2443f182810142 0x287418945538daa 0x21fc2a9461988e6))))) (q (q (q (q (w 0x154e3b5801d0f42 0x12c403184010199 0xf8c1b380910fc6 0x100604887e30502) (w 0xf9427488df15ad 0x186417082e70fb6 0x10043ee83d10602 0x1ee403188a306ce)) (q (w 0x100625884530142 0x1864173888d0fb5 0x114c03183d10602 0x1f72274c3670962) (w 0x13bc3ef84e912ae 0x2443f187df0802 0x13a642686ac8803 0x26ec11e82e90bb1))) (q (q (w 0x103425a828109d2 0x1f8c031873f0fae 0x2843dc85710122 0x8f63ee830107a2) (w 0x8f43ed83e51139 0x100426489570802 0x15f2174c697047b 0xb8422a44018dc2)) (q (w 0x64c27b848b0b6a 0x1f6c20683710502 0x1004324845f07ca 0x131c17487dd07a2) (w 0x1f8c031823d0fc2 0x743d085530122 0x21c4326401d8ed6 0x7600e87d4847b)))) (q (q (q (w 0x73c327867710f2 0x12b40d287d500aa 0x7405087b904c6 0x193c33b889885d3) (w 0x6144c54401803a 0x1f7c00e87d50802 0x100617487e10986 0x184432a8a8701ed)) (q (w 0xd9c299870108ab 0x15413183dd02ae 0x14cc4ea831a89d3 0x115613184548aa7) (w 0x1f7c27784e90801 0xba43f084c30faa 0x1ee404887e3095a 0x17ea174c01d0142))) (q (q (w 0x3d4200c0b70172 0x59c0a982410c3e 0x184432a8455039e 0x54e14c829704c6) (w 0x2ac1c983f10229 0xbfc3a2411586ea 0x61c01487df062e 0x18344c581150bf6)) (q (w 0x100407a86350c76 0x674120823f0fc2 0x98c0e28063034a 0xa6c3f282990706) (w 0x1540a986a90d26 0x1cfc05087b9003a 0xa632087d70fa2 0x1ee41318157129d)))))))))) (q (q (q (q (q (q (q (q (q (w 0xe2a07ac01d0142 0x2843dc826301d6 0x55c07b40eb803a 0x194c31e80f501d6) (w 0xba41318029039e 0x1540a986d10d26 0x1cfc05087b9003a 0x187a014c7d70fa2)) (q (w 0x54c368802902aa 0x1f443eb82970532 0x1ee404887e30e7e 0xa600e80550142) (w 0x285a075ca3b0bb5 0x15f2014c01d0052 0x31c07b40f585d2 0x19dc3ee863902ae))) (q (q (w 0xa042be82c707be 0x2843dc80910fc6 0x15401487db003a 0x743dc826305d2) (w 0x16343f041158142 0x173427184ef091a 0x1f740ab84e9018e 0x45414b80f507be)) (q (w 0x2443f180290fb6 0x15405087b904c6 0x130400e83dd003a 0x3d61fb84388053) (w 0x82445381490746 0x112208ac37907be 0x1cb20a9c5dd0c1e 0x55c47e80f70c22)))) (q (q (q (w 0x85e10b861e82cf 0x8fe1ec840d0891 0x1262014c0290fa9 0x22dc34e82490a9e) (w 0xba62b886b50d62 0x153412484ed0931 0xc0417483b10aa2 0xba62b880c707aa)) (q (w 0x217a1bac14901c5 0x184a0cec1a1033a 0x237454c438b8a2e 0xec64388859081a) (w 0x161c30186bf0865 0x16bc19f85830b0a 0x8fc0a7844f1572 0x19d443883d9081a))) (q (q (w 0x19ec36686770c72 0x1f6a0a7c157059e 0xa041d5814f111e 0x1f8c05087b9003a) (w 0x1f5c3e880630122 0x139c21f8310847f 0x12b426388a31572 0x53c3ed83df047e)) (q (w 0x1cfc3e887d70756 0xa0405087b900c6 0x740ab80290f42 0x3da0a7c0910fc6) (w 0x53c3ee80c707a6 0x55c16786770c72 0xa0400e80a10f72 0x720a7c0910fc6))))) (q (q (q (q (w 0x6ac273423f90ee 0x1f443eb84ad1146 0x2443f180630e7e 0xa43d080a10f72) (w 0x86405e41ab8afa 0x184c31582971306 0x113c211840f0d32 0x55c44583670686)) (q (w 0x212c028804d01e6 0xf7c3ee87d5018e 0x1f5c1c181ab0792 0x1ee4031873f0fa2) (w 0x1aac432814f0142 0x18e433a88710ce6 0x8fc33d86cd0cee 0x2443f1801d02ae))) (q (q (w 0xa641878058809b 0x91c046838f052e 0x2e4076853f0a92 0xec42d7890d089e) (w 0x1343ed83d9081a 0x216443886cd02ae 0x19cc33a867b10ca 0x1f8c03187d7047e)) (q (w 0x7405087b90122 0xe8a014c14f0052 0xa2026c37907be 0xa604887e30502) (w 0x1c7c02cc85b1241 0x74130802880c7 0x16ca00ec0a10f72 0x21c442c838f0a92)))) (q (q (q (w 0x2462a589828053 0x24ec0d2854f092d 0x42409e81048143 0x17dc34082ee817b) (w 0x3ce211830a81db 0x23320a7c367088d 0x169453841ab831e 0x15344f9423f8b36)) (q (w 0xf442148adb0a8e 0x1772188c3010ad6 0xd8c1b588b3085e 0x158c2d683a10e26) (w 0x12ec075850f0a2a 0xcfe2c1856b09de 0x9dc059803305b9 0x13742b083db090e))) (q (q (w 0x128c0dd85a309aa 0x117c26184a713ea 0x44422340b3844e 0xd8e3c888008223) (w 0xa2a1b5c3071125 0x8cc1b585f3055e 0x131c57889c301be 0x87c12a82590086)) (q (w 0x1554530436b8372 0x23a425381910316 0x15f445580fd060e 0x87c12c8043098e) (w 0x179444943b18372 0xdac1d883bd0b6e 0x270c10f825904aa 0x131c2be8af10372)))))) (q (q (q (q (q (w 0x63416d84a686d7 0x9621d8c45f032a 0x16dc25283bd0aba 0x148a1dec1b9098e) (w 0x157423282550bca 0x10be115896887e3 0xfc657881b907e1 0x2660ed809903b9)) (q (w 0x16ba21cc22905b5 0x85413e893b0d2a 0x12362b2893888ab 0x9b20a0c14101c9) (w 0x191430981130b22 0xb441cb44e98c46 0xf2c3bc42d585aa 0xf4c41643978eee))) (q (q (w 0x125a1cbc39707b2 0x932276c453095e 0xeba126c2150546 0x1b8c3598727157e) (w 0x10a428884ed0dce 0x153e43888e28a2b 0x15461af835d0bd1 0x16f22c6c5650e29)) (q (w 0x10b42ee459188a6 0xaa62b682a90c3e 0x16462b184ef0b21 0x1f3a2dec5f30af1) (w 0xa3448f45cd84c2 0x1b8c05f872704ae 0x14442b584ed0a2a 0x14440cd813a89db)))) (q (q (q (w 0xdc42b7842909da 0x13b614088e28277 0x1e12160c2c10db9 0x294a28ac4031472) (w 0x17662c78a25042a 0x1bc42fbc1910471 0x17ee33182330446 0xb2a308c7850512)) (q (w 0xa0c119462b93d6 0x18de10881e08c6b 0x2ada31ec50b0a5d 0x233a320c56309de) (w 0x17dc37586538446 0x64436046958cc6 0x162400e46978316 0x62c0c88a828d53))) (q (q (w 0x176a35ac2390466 0x1afe2b4829d0a32 0x95412c814707dd 0x50236ac1b9094a) (w 0x13dc1cc40ad815a 0x1b860dc82588283 0x16c62da85370b61 0x16d6491855b074d)) (q (w 0xfc2371c2291291 0x6e425484a70a3e 0x13bc55685908dcf 0x6d415a82548e2b) (w 0x76c04c82108e7f 0xe823a0c1b903b7 0x16041b385630502 0x298435c80170d9e))))) (q (q (q (q (w 0x13bc25d898c8e8b 0x13dc25a89888fa3 0x1f463e8883f06ce 0x16ec385c0ad0e15) (w 0x7423582af09be 0x87c2c085890ac2 0xc0425a88ca8fab 0x20dc41f836709ee)) (q (w 0x1f4429a85390ac6 0x1f7638a88108faf 0x1f5c400c4831172 0x64c0c5817d0faa) (w 0x232a3ebc1b90336 0xc0425a845309e6 0x210441d83670ade 0x9e43eb8813108a))) (q (q (w 0x66c1ef866306fa 0x64c02287450372 0x17cc10f818b0322 0x16ec2f383c68faf) (w 0x1f5c1f380df0702 0x1140dc83090e8a 0x6440c5821f0be6 0x13cc56543e78326)) (q (w 0x55c1658367096a 0x179e40988451082 0x20fc1b384b507d1 0x20041f4c7d10ac6) (w 0x1b9c2f387d50fa3 0x2bc119830704f2 0x10c146874501be 0x64c1f3825904aa)))) (q (q (q (w 0x2a840be818b0322 0xf9e2be85f3043e 0x2b3a373c2610f7d 0x55c25d87458502) (w 0x1f5613087c906ce 0x16423ebc2610f99 0xd9c27784bb1212 0x1b9c13087c90f96)) (q (w 0x282a2c8c19302fa 0x14cc1d086f70a8e 0xd9c2b184ef0976 0x1f5415f87c91003) (w 0x1b9c0be819304c2 0x213611282348fab 0x9841418ad30741 0x9843c282390ac6))) (q (q (w 0xa4363487986ce 0x1f142b2840d11ee 0x1bc417082f909c6 0x894111848b0912) (w 0x1f2411a80298aba 0xd9c0ab828110f2 0x1f5c3ea83c904c2 0x17cc2be83e70dce)) (q (w 0xa0443c87c887cf 0x1f5c373859104c2 0xf9c26384c90be6 0x179c2c487d08fab) (w 0xabc00e823304f2 0x5f40eb8255051a 0x87c26384c90be6 0x11412c45e79542))))))) (q (q (q (q (q (q (w 0x179c3ea47d18086 0xd1c17e43e787ce 0x16c21a3c3a50746 0x1aa42d645e78db6) (w 0x1064209800a8d53 0x248c17c85b508c2 0xd9c20680cc8b6b 0x62c0c882dc8db7)) (q (w 0x1f542af82348fab 0x16241d0487f86fa 0x1d9435a8283003a 0xa043b883670ac6) (w 0x16d454282349147 0x21344c485650eee 0x1dfc3ba828b09ee 0x215c31b48b98326))) (q (q (w 0xee42f8802d0c6f 0x1c5c28e8333060e 0x76c28381b30b3a 0x122c4da83490e82) (w 0x12d43be845f07b6 0xa0c00e85891172 0x1ad444e8765109a 0x228c3bd81930992)) (q (w 0x1dc43bf83670502 0x6ce2f983e70e62 0x158c20685e712bd 0x2b84451877a83b7) (w 0x52c21b43498366 0x24221dcc5eb0bd2 0x159c4af43e786ce 0x1d06571852a8bcf)))) (q (q (q (w 0xca419a84111565 0x17ac2f4814b086e 0x15bc18087410a16 0x179c3bb84a10ef2) (w 0x114c2bc84ad07ce 0x1dc41b385950ef6 0xd243bf877b09e6 0x6cc578877d15c2)) (q (w 0x1a9436c8aaa8693 0x2aea2d9c5b30e32 0xd9c56648578a16 0x9ec27988a382ae) (w 0xa34157801d1173 0x75c55048c7895a 0x1f5c10f88c704aa 0x6cc2bc83491026))) (q (q (w 0x136421b85e8918f 0x158423583351193 0x96415b80e5015e 0x8d40eb818b04aa) (w 0x2bc42bc8ae1043e 0x107c2e248cb8b2a 0x277c19584d70512 0x15840d881d708d6)) (q (w 0xeec21a83b504b2 0x1654578857915c2 0x23362bd83df043e 0x17142e38289083d) (w 0x1484195833509aa 0xf7c46685e9119f 0x15ec10f88cb0e7e 0x23762ca81b315e2))))) (q (q (q (q (w 0x17b42f4820f119d 0x9843e248cf8b2a 0x23a613087c691bf 0x237447bc2610c21) (w 0x233a463c349118e 0x1f2446583df119a 0x2bc42bd834904c2 0x6cc57088c71082)) (q (w 0x232e2fb8670918f 0x1aa2466c2610f95 0x1f72354c2790506 0xabc00e858907d2) (w 0x5f40eb8255051a 0x15e4570821f1542 0x1b9a1f4c56315e2 0xd241f4859110f2))) (q (q (w 0x231c0d985a915e2 0x1f7645883e984f2 0xfa43ee85910471 0x231c0d98af10692) (w 0x151c2a4898487d3 0x237c20680f105ce 0x3c627785630dce 0x87c40784ad07d5)) (q (w 0x231c1f482610f92 0xd240d98ae10af2 0xd2613087c88367 0xfa612c814704a9) (w 0xfae3ba82610f85 0x164639e82610e61 0x1f76258845312f9 0x21e61b48159089d)))) (q (q (q (w 0xf1a1dec3bd0af9 0xaea463c38101be 0x441c441438286 0x233e13087848713) (w 0x17d22a7c54f0e49 0x23760d982610c22 0x17d246fc2210469 0x23dc3eb49098b52)) (q (w 0x23de26a85068faf 0x242e25a85110621 0x23a425080f10fad 0x2b841a483dd1216) (w 0x237457888cd096a 0x3c60d986e70b9a 0x9521a4c55f077d 0xd0a155c86b0556))) (q (q (w 0xab412a45cd8852 0x772156c227036a 0xc1a02fc09900be 0x135417d4307808e) (w 0x117c25189f50656 0x1b9e3e888aa85f7 0x2b623ebc4ff0b8d 0x23360dc88ab898a)) (q (w 0x11d246ec4291549 0x1b02474c4530962 0x246e33186530bee 0x20da48fc6770599) (w 0x1b02494c80f1216 0x24f641580150026 0xba60d284b905d1 0x11562c4828f08a9)))))) (q (q (q (q (q (w 0x250e1b384b50625 0x1a2a05ec0bd01cd 0x64411a40a98152 0x78410281c281cf) (w 0x85a0f0c05b124e 0x24f2102c04f0096 0xc2210bc82b0016 0x168c11f4309808e)) (q (w 0x168e3ec8804847f 0x1c3a345c4650e2d 0xfc312470f8b3a 0x3c607480f08c4b) (w 0x179a126c56d0499 0x98c17445e78962 0x2ae10c80aa85d3 0x2aba10cc5871551))) (q (q (w 0x3c1c447178ac6 0xec626283b08713 0x2a22402c7d111a9 0xb4407648d58f1e) (w 0x16361e5858c81db 0x1fd238ac5630e29 0x158c55847f586ae 0xfb61eb83ec927b)) (q (w 0x2832050c5710141 0xf40ce49498ae6 0x6761ab842a807b 0x33a1d0c5630741) (w 0xd643f640cf86a6 0x76e25881da8857 0x11522ecc56b0bb1 0xe4102445584be)))) (q (q (q (w 0x1fb626088d2840b 0x2a72325c5670c95 0x13040cf48d38ace 0xc3625a830c833f) (w 0x3ca2d9c5650b65 0x98c53a40f386ee 0x60e260818284c7 0xbd216ac2d509d5)) (q (w 0xcac28442f58852 0x144418143778a06 0x111c04786010d0a 0x4e41ac803b0892) (w 0xc2c47e82030bc2 0x1a941c7871d0d9a 0x15ac21483ad0e32 0x293c1e586ab06e2))) (q (q (w 0x160c2d787131166 0x168a01dc40d0aca 0x23e2d0859d0b3e 0xef2055c0b70155) (w 0x99424f4203898e 0xc2e1408ac68607 0x57a1dec1850fd9 0x1594186415f84be)) (q (w 0x6b613081ac861b 0x4ea24fc5650db5 0x87c014413b8796 0x258c20885c48053) (w 0x140e0cd8a5489d7 0x5241a3800701c5 0x92a071c3790e06 0x72284c0f70cbe))))) (q (q (q (q (w 0xa3414785ed0b42 0x194c2fb80168c03 0xcc42d3465f8cc6 0x16c2198ca610666) (w 0x13e627c85a7881e 0x18c653786310ce5 0x28c2342c3811389 0x61432d46db8446)) (q (w 0x1c2232dc56309f6 0xb9c1de470985f2 0x88411943bd8ace 0xa8e15187348fdb) (w 0x4ac097809500d5 0x25648587b680d7 0x16b2095c0531335 0x1722097c5350a7e))) (q (q (w 0x16541a6c5c7069a 0xf8c18347358be6 0x253e277847c929b 0x255e25e84c1101d) (w 0x1e9c3d780950f65 0x257e4858844812b 0x25a64ab84bb0f61 0xe824b7c58311f9)) (q (w 0x1444320497d86ce 0x92c2a28242930b 0x61c176894e8487 0x20ba0c3c4bd0ac6) (w 0x238a125c5650ac6 0xbb6140839d10e6 0xa042b2840d1571 0x261e44783068a8b)))) (q (q (q (w 0xd7441585f30bd1 0x24a441f498d86be 0xf9e25d83e69253 0xe62278c15709e1) (w 0x17c24cac92110e6 0x23e146828f011e 0x265e1ad835f1365 0x87c11184a30385)) (q (w 0xd6c041835f0aba 0x168c4e9882a8387 0xc941af85890b06 0x168e196832f06ba) (w 0x158c20688db0bcd 0xa8e10a82a291b7 0x8da4ccc2210c69 0xcbc13881ef02e6))) (q (q (w 0xd8a4cdc2210106 0xcb419783251332 0x26960698258933f 0xd74192835f011d) (w 0x26a614d8630811f 0x26be16182bf02a5 0xae24dac2811279 0xd7c2f785510b42)) (q (w 0x20ac041808106ba 0x265e2618996938b 0x209a4e3cac90a61 0x4442068363120e) (w 0x21bc40c837105ce 0x87c196832f064a 0xd9c214857b0792 0x242c41189971042)))))))) (q (q (q (q (q (q (q (w 0x273613287749393 0x21bc4e485671031 0x208c4cb8821139a 0x127a4e4c8091216) (w 0x206440489cf89ee 0x209c13d877510de 0x15443ec859504ca 0xd7c4e4882b13a6)) (q (w 0x15462bc84ad06ba 0x154440e83e31399 0x24442d545518af6 0x159417384ef071e) (w 0x154412f87c29223 0xd0c51386d08aa3 0x20ac14d85d70f86 0x55c14681830bde))) (q (q (w 0x1dd42608055142e 0x15ec1e483e31012 0xd741af82091032 0x25da0c1c55106b6) (w 0x9e42f7caa102fa 0x154440480550466 0x55c2bc84ad043e 0x168c55349c98eea)) (q (w 0xa241b388270aca 0x2064458880904f2 0x15e425689c910de 0xfb40298a2e9393) (w 0xb9c2b3831b0222 0x22044cb884b1042 0x208c28788950d1a 0xc541b883f505ea)))) (q (q (q (w 0x206426083671216 0x1d2c1a883e51012 0x10a41e485510fd6 0xc6e14d8183103a) (w 0x19cc43286ab1291 0xc6c3ba89cd9132 0x1f0c4e284290536 0x60c40e85511392)) (q (w 0xcbc19283630af6 0x1b7c4414183865a 0x12dc27b8ab70a5a 0x5f438a431b8a22) (w 0x24dc3f6801c8aa3 0x7236fc56309de 0x22cc40e8a25133e 0x14cc40c86f50412))) (q (q (w 0x13cc4048367077a 0xd6c1ae8821097a 0x220e0c185f31056 0x27fc00e859b1335) (w 0x2043e182bd04be 0x60c2f9882b0106 0x22c444189971046 0x152c221830a9107)) (q (w 0x24ec2d885330a7a 0x19e443288710d6e 0x23c16386730cea 0x13dc25b831b1056) (w 0xa0445887c304be 0x2082047c883104e 0x23c41189970dbe 0x209c45887c304be))))) (q (q (q (q (w 0xd9c273408f9106 0x1d2c1a8825f1012 0x12f404782790fd6 0xc6e4cb88210ac6) (w 0x66c0e6830f1011 0x195436c84ab08fa 0x2a9c38f871908a2 0x1f0c2d185ad127a)) (q (w 0xd6c1af85630636 0x13cc25e808f04f2 0x7364cb8821030a 0xc6e413828906c5) (w 0xcb41978325039a 0x97c49741cd811e 0xd741af89d30f86 0x1f642c4893c8887))) (q (q (w 0x158c4c2882b0886 0x12dc047827908a6 0x2022221c1cd1046 0x23c13c8aa706ce) (w 0x16240e68823096e 0xdf416e46df8fb2 0x23040c781970e97 0x170e1f2888d0b86)) (q (w 0x5f420784071465 0x2a842d88947123a 0x1964438864f0d6e 0x19d433b86790f86) (w 0x9940ab88770cd2 0x206427b85c30eea 0xd443ec86df0aca 0x9e40c187eb0e9a)))) (q (q (q (w 0x73441184b7011e 0xd8a0c1c4431042 0xcbc19281830506 0x23c18d808f065a) (w 0x23e196832f064a 0x16b20c1c3e50751 0xf412441cd89ee 0x6e426389c2807b)) (q (w 0xeb218dc08f0f56 0x28c42f432d8602 0x11444f2847486a3 0x6e44e184ab095a) (w 0x23c3d5835b06be 0x162c38a4443843e 0x110c41146698b46 0x16b438c86d90cd2))) (q (q (w 0x110e2b185a309de 0x1eac22189011041 0x2ada221c21f011e 0x131c25145a389ee) (w 0x8d40be87151046 0xd6c1af85550ab2 0x1eac4cf87d90b12 0x17d45784669811e)) (q (w 0x20ac52488230dbf 0x1c4c45986690be2 0xd7c2b184ef0b5a 0x16a404787ab06ba) (w 0x20422180830572 0x110e4cf87d90b12 0x8940e1893f0ce1 0x132411a855d0446)))))) (q (q (q (q (q (w 0x208404787ab0326 0x23c3d541c38886 0x70e14081c2811f 0x250a221c4ef11b5) (w 0x16544c646698602 0x19c60e188271056 0x1d36338890b1011 0x20415e82851335)) (q (w 0x19c42e788270106 0x2060e18325047e 0xd0c0d7842d0c49 0x1a3c36686730626) (w 0x1994333886500a2 0xf1c05f82430a12 0xb9c25d829b0ab6 0x1f0c1f5819b0946))) (q (q (w 0xc6c2db84c71042 0x23c1af8823132e 0x20641ec81570ce2 0xd6c1ae881d0412) (w 0x77a041c3670eea 0x271c16641af8422 0x1f0c1f5829b0423 0xd9c3ba81570ce2)) (q (w 0x194c465423f9012 0x8fc46387910512 0x20240418511096a 0xd6c1ae8671011e) (w 0x20e0e18827103a 0x8fe2f388d10a55 0xaf61b3851109e6 0x208425684c71046)))) (q (q (q (w 0xf8c44e857d1012 0x207410488190106 0x19c4047835b06ba 0x3621aec74d0107) (w 0x9343ec40d98852 0x66c04180d90102 0x23c1ad835f0b6e 0x208c18d87c30536)) (q (w 0x2232040c67106ba 0x31c040424d898e 0xc6c3e1808307a6 0x172a040c35d1046) (w 0x1f643c882870a0a 0x159c08885d90806 0xf241b382e706e2 0x9342be88091032))) (q (q (w 0x11442aa80810eea 0x131c25188210f86 0xd7441189970636 0xcbc192835f0852) (w 0x70c413808f06b6 0x1f0a040c0830ce2 0x15a42b688230636 0x962040c0810ce2)) (q (w 0x1344194083844e 0x105c1b1408f9076 0x29c20e1c41b0822 0x20cc3cd84190826) (w 0xc9602688368637 0xcbe27984bd1445 0xcba1adc4bd08e9 0x962197c5410a6a))))) (q (q (q (q (w 0x114253435d86fe 0xec449f805e86bf 0xfc41ae436388be 0x80c2638227055a) (w 0x13bc51e42ad8372 0x2174239435d8976 0xd8e262836286ff 0x4c005833714c1)) (q (w 0x20ea1d8c08107f6 0x24421e3c7cd0ae6 0x20404243eb881a 0x11460408892810b) (w 0x23d223ac0811009 0x2044de452b8102 0x5604080148ccf 0x2a009c0810025))) (q (q (w 0x204182400b8102 0x20604085b4860b 0x1321bac375077d 0x10841a145b58806) (w 0xde407183c28ce3 0x55c05382c881c7 0x20dc2b7883e814f 0x1f242b988368e9b)) (q (w 0x1efc2b9880c8eeb 0x1e542b787988f23 0x1f0e20183a88f57 0x1f6642285710f99) (w 0x20ca3f5c4e311cd 0x20f2402c8350be6 0x1f0a404c8470ade 0x100c3f547c385c2)))) (q (q (q (w 0x20664b188ba8fd7 0x2076021804504b5 0x208602180470785 0x1582411c22711f5) (w 0x5416c446388c6 0xbe417983370026 0x4c00a86ea904f 0x8ac21c482b8016)) (q (w 0x217e1c085608873 0x212441c4150b91 0x70c18d4893836a 0x10e4455431b8706) (w 0x167438648ab8372 0x147423284aa9177 0x1e042b4877c88cb 0x15a42b588388957))) (q (q (w 0x13cc30c48099012 0x95410783f09183 0xfc625384a90aba 0x2382254c4c70611) (w 0x16c08248c785ce 0x2346262893e9197 0x236e3c0856d0ed1 0x26842b6856b0f8d)) (q (w 0x15a42b687ca91cf 0xf5c1c748f59346 0x23ee2a1853505ce 0x17c2497cab50b59) (w 0xf44405493d886e 0xf5c4064947905a 0x209a4a3c9470796 0x1e40b0498d8e1a))))))) (q (q (q (q (q (q (w 0x654034803482c3 0x1a60d888ee806b 0x23be3e886670a55 0x209a4cbc1bb094d) (w 0x267e2ce899b8b3e 0x2b622bfc5950afd 0x140c50749a18986 0x130430686b70396)) (q (w 0x268e20988268c1b 0x2c00980150d9d 0x270e0ae8084937b 0x20ea4e2c0130df5) (w 0xd1a4e3c8490ad6 0x272608483a5005a 0x278642485691089 0x2796424856d0f99))) (q (q (w 0x27124f5c5a11585 0x105c4e2c00b002a 0x6e446888aa882f 0x15ac3ca48ab8aba) (w 0x15ac41648d18f3a 0x119c4cb49f3906a 0x265e2fa857a88cf 0x27e611a8191068d)) (q (w 0x11d209ac135099d 0x27fe07d84cf82ba 0x282e25682fb12d1 0x1a7a17dc4c305f5) (w 0x1c9439588590d66 0xec3d6469f86e2 0x131c1f84a0d8f5e 0x21021f8c1b9129a)))) (q (q (q (w 0xec3da8a11877a 0x20cc19f882e942b 0x285440b87ef0e9e 0x202c01d8812867f) (w 0xe1c41b433f867e 0x1ebc406882d1076 0xcfc3a9881b0fe6 0x210a19fc58f052a)) (q (w 0x1edc40a8835077a 0x18219fc2fb067e 0xcfc00e4a1d80ee 0x22c4144828304f2) (w 0xcfe1f2894d07c6 0xaec0cc813f1371 0x25042dd81bd0376 0x87c11982851542))) (q (q (w 0x280c44485e08377 0xef441b45e18852 0x2fc2f087af1373 0xa1400e82950376) (w 0x28520ddc21f0466 0x160c1c34a0384f2 0x1fcc3d7883b106e 0x6ec50187531036)) (q (w 0x87c1e4823304f2 0x25341f282fb07c6 0x1e743c683e50f26 0xec3cd433f867e) (w 0xaec0158a1c9407 0x18250ac635046a 0x1dc09f80ff0056 0xcfe1f8833e80ef))))) (q (q (q (q (w 0x289250ec1510891 0x28943f14a299166 0x28943c34a2b9076 0xd544eb47878f2a) (w 0x28b621480e093af 0x87c12b8a1501fd 0x28be50687b4942b 0xe9a03bc0770469)) (q (w 0xc043c64a318066 0x20b251ec7991477 0xf943c94a4987ca 0x20c5028256949b) (w 0x87c2df4083844e 0x14ec20789ca949f 0x26b41d681510c26 0x1a4435982cb0256))) (q (q (w 0x1c94395885b10e2 0x4ae14a8a250e5a 0x1a4652883e30f29 0x1acc51eca3d1459) (w 0x743488a250e56 0x1a461e48a51117a 0x16ec4a0820b1429 0x63c37580d3142b)) (q (w 0x87c4ff8aa1032e 0xe1c41b879507c6 0x2034458858304f2 0x20ec3a9881b0fe6) (w 0x28b2529c69107c6 0x211440986b30602 0x9e4512803b0e56 0x87c31a88b1003a)))) (q (q (q (w 0x28b45278a02945b 0x1a461e4869114a6 0x87c31a812b0039 0x10a43f7874f102e) (w 0x146451b88330f26 0x12e418883010a2e 0x22c4405883104f2 0xf8c1f286911492)) (q (w 0x28ba095c33f0792 0x289400e88bd149e 0xc041d688810e4e 0x1e9c3d6842906e2) (w 0x1ecc1f183e50f5e 0x4ae19f83c90256 0x114c17388d708f1 0x1a4650289408a33))) (q (q (w 0x26ea46bca510f39 0x162405f85af109e 0x18d44ff801d142a 0x213e2b2821f0792) (w 0x1b0414580d30105 0x1464421818f032e 0x87c550823302fa 0x15943db88470972)) (q (w 0x2124206884f1092 0xdc418088d7149e 0xf9441e8815106a 0xf24095884707c6) (w 0x174424b4083867e 0x145c3fa412b8a8e 0x77a24bc5db0d7e 0x89c12782bb040e)))))) (q (q (q (q (q (w 0x2074449825a83bf 0x7760be81dc840f 0x3fa127c15b1385 0x1c1a02ec05d02ba) (w 0xafc01d425b85ba 0x23e427645199356 0x62c0c886ea8ba3 0x62c0c886fc8d7f)) (q (w 0x4fc0b082ba8e0f 0x56c0ef8206827f 0x58607f805d099e 0x4fc27688bd1075) (w 0x1b6407f81610e32 0x250423c81d503ae 0x114c25882e70b76 0x1afc41b80d30ace))) (q (q (w 0x2924550817d0326 0xf8c41c83e3101a 0x81e2e88a2483bf 0x28b400e882f1066) (w 0x133e10f8a510c6a 0x87c1f1813b1251 0x2a840c984cf0f26 0x1e622e8c3e50792)) (q (w 0x2a842e88193099e 0xcfc0ef83e50792 0xd9c46041df8106 0x1324421845305ce) (w 0x20541e48161095a 0xc5a0b0c3e5106a 0x12c417387dd08ae 0x2d42ad87511086)))) (q (q (q (w 0x7540ec8085022e 0x8ac12c819b036a 0x584024805b0d82 0x20d43b183c900ba) (w 0x236440a830107ca 0x210c17389428093 0xb844a1405d8992 0x94c128852b006a)) (q (w 0x1d8c03486c1124e 0x66c0ee403581a6 0x12c417387dd08f2 0x17401a884308a6) (w 0x1ac436b868f0d3a 0x2fc07e89bb0d5a 0xf9441a83c90092 0x159c3ce88150602))) (q (q (w 0x20d455081931086 0x211c1f1883d07ca 0xd619f808303be 0x1262af843912b9) (w 0x11d202ec42514c9 0x1a60828103012e 0xa14118408381b6 0x283420689ae812f)) (q (w 0x160c3d784290f5a 0x58628585de81fb 0x20a0dac4291071 0x36c18241d9843e) (w 0x4ee09d879683bb 0x77e3cc890b0f19 0x1acc128ca3d0f25 0x251c3ca88fd0e56))))) (q (q (q (q (w 0xa542c7830903ba 0x1e4c0dd878c84a7 0x19240ec894714a2 0x22f400e8a5104a6) (w 0x4ec3cc41bb806a 0x184084413b8f26 0x95415d813f00f2 0xdf416e817107d2)) (q (w 0x8d41d483a30066 0x87c3e88a451152 0xd40dd813f94a2 0x6ee01a857b0bea) (w 0x412129c0410209 0xb641d242bb81a6 0x39c021818b0faa 0xd1a182c105046a))) (q (q (w 0x8d40c581930e96 0xc1218bc05b0082 0xaee10f83170576 0x20e441682bd1019) (w 0x2944256821f0276 0x15ec0ee85f51252 0x2274313857d0612 0x4ee01a81bb0576)) (q (w 0xd42bd8a510be9 0x205201ac13b0f3a 0xc04460413b87ae 0xcc1d241bb86ce) (w 0x159422a41dd868e 0xa543dc433f881a 0x65c37844398536 0x65c0c786ba88ab)))) (q (q (q (w 0x240b8876e88af 0x11e622f820d094e 0xdfe353854706fd 0x138c34f838f11fa) (w 0x10a42e485c70806 0x25ba267c2e706e2 0x14ae214840d0d3e 0x6fa2dcc2210b71)) (q (w 0x6fe25384a302e2 0xe001862d0175 0x7205dc2211151 0xa2411982211432) (w 0x1f2a2e8c3e30f8e 0x18b63df82fb1216 0x174421c82870fd9 0x1a3e140803a8ba3))) (q (q (w 0x1f143e385d10f9a 0x15d426745d187c6 0x1bac0cb89b8899f 0xa2411c882d101a) (w 0x88c00e8a190d5b 0xa2433182330442 0x1ac62e8829b07c6 0x14aa23cc4c308f1)) (q (w 0x65c41b452b8aca 0x88c14086eb070e 0x206c33182330472 0xe7235fc7f30ea6) (w 0x16bc38f874b90b6 0x10342b286bf04f2 0x20b4406883b0b06 0x211423c8a108d7f))))))))) (q (q (q (q (q (q (q (q (w 0x1afc214852b02be 0x1a3c40947638536 0x1d8e14d86bf0ec6 0x20cc4b7874b0e59) (w 0xa6c35886bf0ec6 0x25341f183c90ba2 0x133c0df45d1806a 0x8cc11c855d0ab2)) (q (w 0x1ec450585670512 0x133e3da809505f6 0x1ebc3d3829b0a56 0xd42e8879f0f5a) (w 0x17464a683e30792 0x234c20584050269 0x1c9c34f827b0cde 0x159c25f82e70e5a))) (q (q (w 0x1f242c78a250bc2 0x884316801d0872 0x1eec14482330426 0x10a43df87c50f82) (w 0x159434f8518826b 0x10a409a87cd081a 0x97c3e287c70f7e 0x3f414d84ce826b)) (q (w 0x1e7c3d687af0f4e 0x25341f183c9026a 0xbf207ec0350ba2 0x63c22a40318062) (w 0x3f61f280fc826b 0x1e6423c83bd0f2d 0x1e3414d842902be 0xf243c28a4d0f2a)))) (q (q (q (w 0x14aa0afc94d07c6 0x1e6c3ca878d0536 0x11561e48785149a 0x1e0c07e803502bd) (w 0x15d42e440fd81fa 0x8e42ae8559037e 0x2b941a1415f8466 0x3f61f280fc899f)) (q (w 0x91a046c08d089d 0x91e109855f1362 0x4d228cc67d0d35 0x4d614482390cc6) (w 0x146600e858f0a31 0x424396827b12f5 0xac2c785dd0a57 0x88436d801d0872))) (q (q (w 0x174614482390466 0x54c39282c31521 0xb020a9c5831356 0x54e2c18153057e) (w 0x4d43e483bd0f7d 0x1e1407e8035132e 0x5b209ac0350f8a 0x1a342ee831305c6)) (q (w 0x53c36286c91166 0x1894303836713e2 0x5641fa85110a1e 0x133c1b3831502a2) (w 0x53e12f829b0982 0x1ca445b869d02c9 0xa6c28885df0e5a 0x53e1eb814e82cb))))) (q (q (q (q (w 0x56408884050855 0xd9c173831507da 0x5b612f829b099e 0x97c14d80bb0a31) (w 0x4ac4ed42c1826a 0x199434e81a5096e 0x29a2095c8950e4e 0x241a18ac8650ce6)) (q (w 0x97c210829b048e 0xd2401582da848f 0x8cc11c81090446 0x97c18a824687db) (w 0x88c3564247803a 0x91c14482330cc6 0x3f416080bb0852 0x266400e4247826a))) (q (q (w 0x4ac45a80a08583 0x28628884b713b6 0x91e12380fd132d 0x1ccc1d5814f0f19) (w 0x5b20a7c7890f1e 0x1e3444a88811096 0x1e5c256856705ea 0x5943cc86490afa)) (q (w 0x53c3ca83cb06e2 0x1e3c399825f0536 0x1e4c09a80fd0f12 0x152c49d414f848e) (w 0x1e32050c12b0142 0x1e643248797077a 0x53c12f829b0142 0x3f409a82470f26)))) (q (q (q (w 0x4d61eb896a8257 0x1aec2ee802b0a55 0x8cc00e82230b1e 0x266414482390cc6) (w 0xd43cf829b01fa 0xc4a0a7c12b0f06 0x2a625d82e70152 0x13cc1658ac91121)) (q (w 0x208404281fb04f6 0x115c2af84ad0f62 0x740a6815b02ba 0xfb411c82330afa) (w 0x1ebc34289990512 0x1084212842d0852 0x1e8c3d480fd029e 0xd43cf829b0e6e))) (q (q (w 0x3f44cb812b0f06 0x27d427f83da8257 0x53e261845f037e 0x56e1ce8a690fc5) (w 0x8cc019822305b1 0xe942e082390cc6 0xde4410857b009a 0x7ee09580fd02db)) (q (w 0x1f1c21485d10f09 0x26742af8906848f 0xbd450d879485eb 0x4ac07e80bb003a) (w 0x97c123431383f6 0x3f401a81fb0626 0x3f417a878283f7 0x3f44cb81fb0256)))))) (q (q (q (q (q (w 0xdf422b823481fb 0x14e423e412b8abe 0x52407a41fb88ee 0x13418482090786) (w 0xa6c050816481eb 0x13bc4ca40a184be 0x8e20b2c56304be 0xc4e3c282478512)) (q (w 0x3542be84a90785 0xf9c39140d58702 0xd5c2ef431589e6 0x1c1c11c43e786b2) (w 0x10b450e43ed8cc6 0x118427f848887eb 0x11de210811088c3 0x5f40c983150d9d))) (q (q (w 0x194c2fb82390d72 0x198223ec0fd0cc6 0x14ae3cb85198976 0x1acc35b825105f6) (w 0x1e543c3872b0e52 0x253414482850f1a 0xaf43cb425187c6 0x12b4144878d0f32)) (q (w 0x944313857d113a 0x1e52128c0fd08fa 0xf5c45741df83be 0x15f2128c47d04a2) (w 0xfb407e42bd8952 0x9461288a3504a2 0x1a5223eca3507d9 0x197c1f185d18d1e)))) (q (q (q (w 0x1a94442838e8bbf 0xd42fd46258db2 0x18c4e5462d81fa 0xd22031c40d0aca) (w 0x194c2fb823305b6 0x22cc4d584210d0a 0x103414089cb0e26 0x1b4a1a4c65f0aca)) (q (w 0x198632985f70cc6 0x3f4316829b0691 0xaa40518a7c8693 0x177c1a442a985aa) (w 0x197c2e880fd04a2 0x1c6216ac0fd04a2 0xf8c4cb43498c4a 0x1f3401d87c70ba3))) (q (q (w 0x266450145df806a 0x18b632389f08c4b 0x9b426986658226 0x32c33784051232) (w 0x1764396869f0192 0x28ac2c782150bc2 0x1ffc14d8625003a 0xdc42148813104a)) (q (w 0x17d457040c99076 0x3242b388410197 0x3262ef85d101fa 0x9b40fe84d10551) (w 0xa0c00e82151232 0xa6c2ed827908aa 0x1a943668879132e 0x1094216866b1166))))) (q (q (q (q (w 0x54c38987190e3a 0x272c3a9881b101a 0x10342b2803b00c6 0x17444a380c90b06) (w 0x9e412880350bbe 0x32c41740c985aa 0x25bc392887109da 0x20cc07e85d1105a)) (q (w 0xd43e2829b04a2 0x52457c40c98192 0xaf41bc8209114e 0x1f1c48587be84a3) (w 0x64c4fc42a98f96 0xc141be82bd846a 0x227431742d5862e 0xf9416a855f10de))) (q (q (w 0x1282182c0c901fa 0x88414543178bea 0x9e4140865e88ab 0x32418286e889a7) (w 0x2426481e08193 0x210c18a88148013 0x88c0be86c1032e 0x258433182330472)) (q (w 0xc164b0891a83c3 0x20d41f282f50f39 0x1e720f0c0c903c2 0x16242ecc7e51332) (w 0xa042b2840d0b5e 0x79c05180028bbf 0x162410a826b04da 0x3a44cc87e5051e)))) (q (q (q (w 0x1e7414088030ec2 0xdc44c9838f004e 0x19ac35285d1107a 0x1f3c2ef87130e32) (w 0x20d42b2840d006a 0x4ec06481e11092 0x78437480c9106a 0xd6216842a8007)) (q (w 0x28e2058365089d 0xd62ed80350bb9 0x32608984d10c59 0x172a09dc4c908c1) (w 0x22ac36a41e18a02 0x198c37d446188be 0x1dc2268c197031e 0x130c34d86790c1a))) (q (q (w 0x884050801d0efa 0x277c11b87690aba 0x134600189dd09a2 0xc268808b0ecd) (w 0x1dec18a87708117 0x177e4ee86b489a3 0x22c26845e18ece 0x22f400e408b8006)) (q (w 0x22c14d82950ed2 0xa2435a408b8006 0x18362ae823289a3 0x18962f0825f13cd) (w 0x1fda045c0030116 0xb5e16b82d108f6 0x2c229bc537131d 0xb4401a401b8036))))))) (q (q (q (q (q (q (w 0x298c1c885370676 0x22cc42c863907b2 0x17433986750cee 0xb3219dc3d9089e) (w 0x3e21b6c36d12ea 0x19ec31c86cd011a 0x44c0b7408d8cee 0x1a642ff86470436)) (q (w 0xe344588a6713e2 0x102c05c80b7070a 0x247a0b7c66b080a 0x55c3c5821b8c72) (w 0x1b340ab833a870b 0x149c0fc433b8cf6 0x5bc1b6844f0162 0x19d432c86730172))) (q (q (w 0x28c33b863914c6 0x9ec164867b0d9a 0x29da0b7c3d902ae 0xe5400086450a7a) (w 0x143c2c7842b0c46 0xdb6308879e8003 0x5bc0008385035a 0x19ac15280a30a1e)) (q (w 0xa9c1f3867510b2 0x163c33988b30bb6 0x17433b863914c6 0x9ec164867b0d9a) (w 0x74458815707b2 0x2ec00e40018176 0x22c000816f852a 0xa96078879e8003)))) (q (q (q (w 0x413082651162 0x82c0a140018116 0x1543c64143816a 0xa243c189550417) (w 0xdac4f68798870b 0x193c31c8289070a 0xa5413c82c90cee 0x2321c2c285003a)) (q (w 0x17fc31189f10172 0x44c32186450c8e 0x9b4100816b03d2 0x243c15180c11232) (w 0x1741c28785042a 0x22cc36682a70bb6 0x19cc33d88650cd6 0x9e40ab83d90592))) (q (q (w 0xa1400e82950b1e 0xa2439987890f1e 0xdac3158798811b 0x23413288cf0f06) (w 0x163c144827902ae 0x4142801d052a 0x10740f040018116 0x44e14088748117)) (q (w 0xb9c0b5c3490b55 0x21c433a815a83c3 0x1dfc13c82831396 0x1da4140806282b7) (w 0x10343b2815b1162 0xc000877f0aca 0xd2614188b082b7 0xa543b4801d0eca))))) (q (q (q (q (w 0x56e001815b0536 0xe161508897054d 0x23743828889122d 0xa0454a438d8852) (w 0xf9e42d8876872b 0x10342c185650729 0x221a0adc5cf02b6 0x1adc27b852d0bea)) (q (w 0xafc2eb85af0e36 0x10342c185650b9e 0xafc1408912857f 0x40ab83d902a6) (w 0x10342c185650b9e 0x18d43b242bf82b6 0xe040a185ba872b 0x63c19880df085e))) (q (q (w 0x87c3e88235032e 0x1dec10f83950287 0x173c12f83870ed2 0x1de43b9876d0e5e) (w 0x160c14087710076 0x2b841d0877a8077 0xec3b385f506ce 0x56c15f82810ee2)) (q (w 0x173c00080030b06 0x2b8418a88408077 0x9943da88130bea 0x26643cd415b8efe) (w 0xcc614a87e3057f 0x88401d86350f35 0x204a1c0c5cf0002 0x1dfc1988387942e)))) (q (q (q (w 0x173c000803b0006 0x255402a88128663 0x197a1cac6390c9e 0x149e3cd850f8506) (w 0x854151820109d1 0x2dc42282030f9a 0x21e41b0833b092e 0x20943ff875d089e)) (q (w 0x1774153866b10ca 0xf6433d86cd00ba 0x22cc2ed850b02ae 0xa542c78a6f0ce6) (w 0x14431980d08403 0x211428b84970c06 0x1ffc3ae87cd0406 0x17741ec8157104a))) (q (q (w 0x1992068c5db0a16 0x9ac13680c103d2 0x102c0688215121e 0xa9c02e88130402) (w 0x18e43668a2b144a 0x19ec432866b1166 0x9ec53786730cee 0xe0400e858f052a)) (q (w 0xf640ab88250ffe 0x1ed4001815b0efe 0x173c000803b0662 0xee0be88de8003) (w 0x1a941c882e30069 0x1c7436688790e32 0x160c14a842507ae 0x15944e587131166)))))) (q (q (q (q (q (w 0x5a41a84035881a 0x84c48c826d03fa 0x176c01a8025046a 0xfd401d801d052a) (w 0x1dc41eb887902a6 0x1c7433588b30d9a 0x1dcc14089cb0e26 0x173c001872f0eda)) (q (w 0x160c2b2800102fa 0x2a841524025881a 0x941308265006b 0x1da2012c00102fa) (w 0xc14080631542 0x94000817d0b9e 0xa5446f801c80c7 0x5f401280630226))) (q (q (w 0x72012c5830002 0x25a01dc2950076 0x1b3452f40638442 0xee01d8000812f) (w 0x18c11882830f35 0x94000817d0442 0x346312877e80c7 0x942e7800304ca)) (q (w 0x54e2c580008227 0xc3bf89dd0471 0x94000817d0b9e 0x5a654d800082b7) (w 0x3040e382630fe1 0x85448782a304da 0x21942c787ff0f9a 0xa9c33b864f0cd6)))) (q (q (q (w 0x9e453786731166 0x1b34531805d011a 0x29bc33b867b0c72 0xf640a9816904f2) (w 0x4089815b02ae 0x18c00e803b004a 0x173c00180d080bb 0x98401a40d1804a)) (q (w 0x174000817d01a2 0x3462f0877e806b 0x9b42ed80c10191 0x19ac459890f1232) (w 0x804339840510ca 0x204c11c827914de 0xe3410a83851076 0x20943da8aa10f9a))) (q (q (w 0x344046858f0ffe 0x17401a85cf0006 0x9401d8063003a 0xd0a012c00102fa) (w 0x9411c40358c1e 0x176a000c00102fa 0x219445982a30a06 0x114c2598a22804b)) (q (w 0x1760c984568077 0x1e84031c2830f05 0x14442578640811b 0xdc41e6832c8193) (w 0x44e140814081a3 0x253a0a0c18b002d 0x159417384ef155a 0x1f2c12f87b282a7))))) (q (q (q (q (w 0x25a42c5815282b7 0x54a0b4c7a70f62 0x45c05a41538976 0xa042d140b581ba) (w 0x71e22989b4822f 0x73a100c9990f31 0x26643cb420380aa 0x8c64cc87848427)) (q (w 0x130c22f8a6b07b5 0xf6c4f784a484c7 0xa9e3278a208547 0x2843be43318cee) (w 0xcc4163433b8ed2 0x8d40be81528663 0xa042d641538502 0x135c235435189de))) (q (q (w 0x17c450893e8703 0x1f1a02fc4c90326 0x44a1c2c7af0142 0x1b6a089c281126a) (w 0xd2c018438d843e 0xd2e2b787dc8063 0xbd201fc03f13ad 0x15bc068439187ca)) (q (w 0xa9613282a481a3 0x2d206ac3e301a9 0xf5c18640b58456 0x6e044801a861b) (w 0x24c2044c3df04a1 0x12d411f42518ac6 0xfd62628460847f 0x2732054c5670151)))) (q (q (q (w 0x51c03b440b84c2 0x59e1e9816680ef 0x22050c5690141 0xe400d4009832a) (w 0xe61b9861c8037 0x65627b84c1093d 0xa040ca86df0ecd 0x173c3bf84ab0ee2)) (q (w 0xf8c04141958002 0x2022227c8d106e7 0x17d430444578ba2 0x20ec4da883688c3) (w 0x87c2a0853f06e6 0x115c230895708c2 0x13bc4638350892f 0x11843e489570f7e))) (q (q (w 0x14d424b87cd11ea 0x15ac2e785410a7e 0xd460ca80010ada 0x23d447386510f3d) (w 0xfc61f88626892f 0x115c1f883730f5d 0x6541a88497043e 0x42b6856b0b9e)) (q (w 0x6542b689e6832b 0x294422743518002 0xef43e44373843e 0x239c1f187bf0c92) (w 0x125a227c37311ea 0x6541a8844f06e6 0x656000856d0b9e 0x1e6c3c684c1022d)))))))) (q (q (q (q (q (q (q (w 0xd2400085d50a6a 0x14d4089879a86a3 0x654000835104ca 0x15419843518692) (w 0xcc60ca82650982 0x9ec19881131025 0x9941a8801d052a 0xcc60008535032a)) (q (w 0x20440a980cb107d 0x14fc2e789e10f66 0xcc410f80010ad2 0xa04230816886a3) (w 0xcc41a886df0f6a 0x5a6000853f0b9e 0x8c6000856d0462 0x14d411884390225))) (q (q (w 0x42b682a50f9a 0x285a089c19502d2 0x65405d801d052a 0x5a608989fb0226) (w 0x8c6005801514c1 0x44c0b480bb0871 0xcc450b87be8663 0x5a40ca80010ada)) (q (w 0x1e641b5878282d3 0x44c000856914a2 0x15b41b6419582d2 0x6540b481130002) (w 0x20ec06d877e8227 0x5060c8814082d3 0xaaa0cac1970469 0x14b407586f5051a)))) (q (q (q (w 0x160c08b84f70a72 0x87c25b85110ad2 0x45e25981c681d7 0x18243b8897d0ef5) (w 0x160c2d485cf0bea 0x153c51241c78502 0x1d9411982830ed6 0x71c3be42ab8502)) (q (w 0xddc27040eb81d6 0x15ec1f18a48838f 0x173c07e85f50ad6 0x3ac2d481c50226) (w 0x3ac4f1877e81d7 0xd462b480028663 0xcc42e786e91065 0x762075c11301d6))) (q (q (w 0x4fa0ecc9f307c6 0x3ac07e81d907ca 0xcc40e281130b9e 0xaac480877a81d7) (w 0x76610f83df0ef2 0x1dec06486270ef9 0xa040ec82ab913a 0x242c3bc41d98ece)) (q (w 0x13441b580890efa 0x1d9c3b881d90efe 0x3ac08985cf0eee 0xfc41a8883083b3) (w 0x1ba4198c5cf0f5a 0x76407585cf0b52 0x4fc3da43518226 0xd4419883e50576))))) (q (q (q (q (w 0x76407581130b9e 0x236c247833a81d7 0x164396413f8b9e 0x265c1ef877912de) (w 0xa6c2e785a90502 0x57a02cc76904be 0xc1c3b2841b0512 0x4fc3be81c507be)) (q (w 0x1d9209fc0590efe 0x1643bf813f05ea 0x8d44268a8480b3 0x1dec0c984c90102) (w 0x1c943b2887111c6 0xf7c3bc828112de 0x57e2ef877e827f 0x1d9c3b4829b027e))) (q (q (w 0xaac3b3413f80b2 0x57c09f80590502 0x44c3bb80590ece 0x15b4001405981d6) (w 0x16407585cf0f8a 0x16a44cb413f8226 0x16409f83e50b9e 0x744187853282bf)) (q (w 0x1b5c32786b703f6 0x61433a86770cf2 0x5b44f241d989e6 0x7140af80fd11ce) (w 0x4fc1f280eb0b9e 0x16c1a340fd80b2 0x23d4126879e82bf 0x4fc07e80030ada)))) (q (q (q (w 0x16602c80eb0b9e 0x98a059c35f0165 0x14f44ca84e30a4a 0x142c252819b048a) (w 0x2194459864f0bb6 0x130c49086730cee 0x3ae2c1829b08be 0x1eb207ec03305b1)) (q (w 0x20c209fc82f030a 0x173c36f8281130a 0x20bc25d80011066 0x262a0b6c0011016) (w 0xd9c4b484ef0fd2 0x20cc41787ad027e 0x59a09fc1131016 0x1620b3c29b018e))) (q (q (w 0x5b60b6813f827e 0x15a408986df1061 0x4fe09f85cf02da 0x18c20b6c19b0695) (w 0xfdc1d142638852 0xaae1bc8209140e 0xbb217ac3df01c5 0x8cc141801d052a)) (q (w 0x262c11e839885db 0xbb211ec56309de 0xc5a176c05904ca 0x61411e430f8b9e) (w 0xbb43c6423d80b2 0x5943df42ed843e 0x720b2c23d05da 0x87c1198283040e)))))) (q (q (q (q (q (w 0x1732103c8390f32 0x1c743d786cd02ae 0x13bc2fa839915e2 0x8f61ee85630b9e) (w 0x13b40468a290e25 0xfba176c7af0466 0x51c11985b70506 0x1b844bc836b0372)) (q (w 0x51e10f82ed15e2 0x164064823d040d 0x51c408420782ca 0xc3c18382070192) (w 0x26a20a3c165027e 0x1ebc3cf842904c2 0x1f2a103c5cf11ce 0x13bc2fa8af109e2))) (q (q (w 0x16407885630b9e 0x59402c80c9040e 0x4fc2e78317028e 0x11341cf83188193) (w 0x26b420386ae81e3 0x1ff44b68898828f 0x32614080c882cb 0xa342dd80bf12c9)) (q (w 0x10a40b386310f92 0xf542b5858302ae 0x16402a8265106e 0x24a211ec281101e) (w 0x8f43d885cf0dbe 0xbb617f8164847b 0x173c06483170479 0x9942f740c9827e)))) (q (q (q (w 0x55c40984bf00aa 0x210410f85bf00b2 0x86c07b423d8192 0x59c06c80908437) (w 0x8f43e6829b018e 0x173c4e3826500aa 0x204c02c883b07aa 0x1b7c4af40918192)) (q (w 0x59e41d88130b9e 0xc3c06480910f6a 0x55c04b4091827e 0x25e2c18a590e56) (w 0x20c2064c4191495 0xa042b6849101d6 0x2592075c1130f8a 0xf7413280bf0502))) (q (q (w 0x1f1402a85bb02ae 0xa6c089880b0f5a 0x193c4aa413f851a 0x9941ce86770c72) (w 0x55c1ee826501d6 0x44c40587ad00aa 0x3ae0488059027e 0x3aa09fc5cf0195)) (q (w 0x3ae04885cf0196 0xa8a11ec2610549 0x262c0e7817d0336 0x117c26180550982) (w 0x962b680248547 0xc3e25a84b70f4d 0x2ce22f84c30165 0x9940ab820b12c9))))) (q (q (q (q (w 0x82c05f85ba8417 0xa341e487830502 0x994131420b8692 0x23443c187950502) (w 0xf7c10583490b9e 0x98e22c84948417 0xc441b083690715 0xc0425c814701e2)) (q (w 0x169441340f18852 0x122c0a3c4d50ac2 0x128c0df83db118a 0x3c43e584c308be) (w 0x1f1c110805502ae 0x1e7c3df87bb0e76 0xc1c14d829f053a 0xf7c2e788e7012e))) (q (q (w 0xe1441c40978792 0xf7c10585cf11ce 0x10a4140863081e3 0x173c473823d01e2) (w 0x25e105809707be 0x122c462822d028d 0x128c0df820d0912 0x82c04b84c308be)) (q (w 0x203204bc3df060e 0x18e43278a2515ce 0x29bc33986771166 0x9f4132829502ae) (w 0x55c4348a2481e3 0x9f414a80f10f5e 0x1f1c53f883881e3 0x18c4339842910ca)))) (q (q (q (w 0x239c13e829514de 0x13544fa41478b9e 0x117c25181bf07b6 0x8f410381470986) (w 0x25c00e827d01e2 0x173c1e483df060e 0x25e075809100b2 0x3ae1ee83d31019)) (q (w 0x265a078c37901e9 0x2a8204bc5cf012e 0x4fc04b40f58326 0x242c40940978122) (w 0xa34267413f9076 0x31c28440b38166 0x66c05987cd0536 0x2114261845f094e))) (q (q (w 0x9941ee8157027e 0x10a4183881300aa 0x2ce2e789c71076 0x1cb442d827b14dd) (w 0x2cc00e8a2b052a 0x16413280970122 0x20cc1ef80f08167 0x3c62e789e10002)) (q (w 0x20cc09fc2ed0229 0x81e2e78142828f 0x81c4f28001028d 0x2cc15f801d052a) (w 0x24402c85cf0f6a 0x3c2059c0971026 0x3c6264857d055a 0x279400083171065))))))) (q (q (q (q (q (q (w 0x173c0b380f1028f 0x28ac214803481e3 0x59e1ee81571076 0xfd441989e10001) (w 0x51c2e78ae1062e 0x204c05980f102ce 0x1642e78091012e 0x24614182368003)) (q (w 0x24204bc18512ed 0x5bc00040918442 0x55c21484ce8167 0x8f407587bf0f8e) (w 0x55c0da84ce81e3 0x3ac2e780950142 0x25c42148a008143 0x51e0ab8055099e))) (q (q (w 0x3644a4860b0685 0x51c3d780c70852 0x8f4075815712d2 0x173c45880f111ce) (w 0x10a420540d9850a 0x3c406c87a7101a 0x1e6206cc2851162 0x3c63ca878505d2)) (q (w 0x25544fb80c70f29 0x19dc45986390c9e 0x55c166821b0ce6 0x51e02a82650b1e) (w 0x91c0be815712e1 0x99402a8957028e 0x55c01a416781d6 0x59c3d78429144a)))) (q (q (q (w 0x15dc512403581d6 0xd43d38167901a 0x402c80d9003a 0x28415440358166) (w 0x173c050c8b1029e 0x1efa06cc265060e 0x203421488b10816 0x58206cc28501b2)) (q (w 0x53c04a41619166 0x53e18382851162 0x117c25181610d89 0x173c04a83430986) (w 0x1ebc21487a7060e 0x173c06c814e812b 0x51c14480a081b3 0x3ac13283070b9e))) (q (q (w 0x55c04a40a182ce 0x2843d787a707aa 0x16401a80d9003a 0x202a01ac0b30002) (w 0x247421540958226 0x11c435b842d084a 0x25c4267821105ca 0xf741b383030cf2)) (q (w 0x1d3c3f7889902ae 0x1541328113105e 0x4fa050c957012a 0xf7c47f878d0b9e) (w 0xd405980010142 0x23fc3c140a180b2 0x36608987ad07be 0x2860508001006a))))) (q (q (q (q (w 0xbfc28882fb1061 0xd9c0b281570422 0x173c04a81130982 0x16405082650166) (w 0x45422f8308812b 0xc2209fc3790b72 0xf7c15581478c92 0x1adc15187be829f)) (q (w 0x19dc33c80250c9e 0x117c3d28a6f0ce6 0x53c08a83090986 0x23fc09f801d0b1e) (w 0x16413280b30b9e 0x284000809507be 0xd400080d9006a 0xd613d81ac804b))) (q (q (w 0x11f204ac28907d9 0x28601280010226 0x36649484bb1171 0x173c06c84c708a1) (w 0xd430840d9860e 0xd606c8157038a 0x1cb442d827b0595 0xd44068a2502ae)) (q (w 0x2cc02c80bb003a 0x27d201ac001004a 0x4ec12381df08be 0xc1c01a84c90326) (w 0x22400080250b9e 0x28401280010b9e 0x961b380a68003 0xd643b872103e9)))) (q (q (q (w 0x1dfa02cc21f12a5 0x22843a840898502 0x29e14089028143 0x2ce12088e50391) (w 0xe62c384090071 0x19dc32780b312c9 0x1512059c04f059e 0x6cc3ce40d989ee)) (q (w 0x44e1338283011a 0x13740bc41158fda 0x36413281148277 0x19a08ac00101d2) (w 0x860fb81f50042 0x19e3f987530c25 0x45209fc197046d 0x99443b411582ae))) (q (q (w 0x55c2068a92829f 0x162413e8565047a 0x17b41dd857a82c3 0x64455041658b76) (w 0x9743718a6102cf 0x4d43d3416f843e 0x10342d7871d0d9a 0x15940b7813582ae)) (q (w 0x162413e85bb01be 0x136449e41ad803a 0x15840c9846b066a 0x5bc05780dd109a) (w 0x16ec10f89790dc6 0x55405180b081bb 0x5f432e86cd03f2 0x16bc550871f0e3a)))))) (q (q (q (q (q (w 0x55c20684f70172 0x1ebc3d487370b1a 0x3a41cb856501ba 0x162413e81ad0706) (w 0xa340b08a97003a 0x45400e82930522 0xb9c0a188428163 0x181c36184330432)) (q (w 0x16a41d5881510f2 0x50e20688290ec2 0x53c3db81d713f9 0x216c36681431542) (w 0x16bc36e871f0e3a 0x50e0ab83d9081a 0x9f42b2838301d2 0x87c12a801d0b12))) (q (q (w 0xa3c05880010f9e 0xa3400e82910526 0x55c06c40b1822a 0x4d206cc0e90366) (w 0x36454b827d0aca 0x45400e80b10b02 0x3a40a1825481b3 0x1f9413e85650706)) (q (w 0xa4c14787cf0002 0x160406c87e50522 0x408a80b10ab2 0x206c03340b1851a) (w 0x16542d087e280cf 0x137400a83b081b3 0x17ac1a685c9086a 0x1ed208ac2710bda)))) (q (q (q (w 0x2c42938135948e 0xa142f981148287 0x2c406c828d0286 0xfec41541158442) (w 0x15fc39a85c909ba 0x20ec14282710be6 0x2c406c828d022a 0x2a8208ac01d0442)) (q (w 0x4d42dd80df0282 0x20ec3e680b1051a 0x4d608a828f0162 0x1b420a0c5f302c9) (w 0x1454210844907ce 0x258c0ab85f30bda 0x12f452141438002 0x258c0a0814282ab))) (q (q (w 0x4c11841438002 0xa34147814282c3 0x27a208ac135022a 0x4d408a81438be6) (w 0x4561ec838301d2 0x81443280ab0079 0x259405986730096 0x1ed4139810b10ee)) (q (w 0x2094146850f0506 0x88414c82970ffe 0x55c058828f0fc6 0xa3c06380d90f36) (w 0xf3c1d587cd078e 0x2c415f403d8162 0x6c0f3817e8157 0x187c4ac80a30802))))) (q (q (q (q (w 0x13c32c86390d9a 0x259433a86770cf6 0x1d7406e87b510ee 0xa440ab87ff104a) (w 0x2fc05587e30526 0x28e058828d0b76 0x215420284230c41 0x7cc0f4826903ce)) (q (w 0x2dc05c8aa102fa 0x196431c801b12b2 0x19d433b885b12ca 0x1d741e7837110ee) (w 0x2fc05887ff104a 0xa4c148828d0b76 0x364538833902ae 0x28c2c0859f0b3a))) (q (q (w 0x4541e783ab007a 0xcdc0b0403d8162 0xe0c07481428147 0x135405140ab8756) (w 0xd342e384150167 0x2de14485eb1472 0x2ce1a680b30b8d 0x2e62f585c907f2)) (q (w 0xf608a80ab0079 0x2ae09f81ab002d 0x2aa06cc3bd1025 0x36442040ab8442) (w 0x27ac28787b50156 0xa343e6828f0fc6 0xf413c879b1162 0xa3c3e640ab8162)))) (q (q (q (w 0x45623585608217 0x2da09ac7110865 0x2ac4b182210be6 0x9ec00e8001051a) (w 0xa3c3c24161807a 0x2e62f980b882cb 0xa34000896304f2 0x7201ec03d0156)) (q (w 0xf4110821f02ca 0x142c4e8403d82c2 0x1ed2055c531089a 0x5040a141618366) (w 0x258c11e828d0706 0x2c401e826502c2 0x4d201ec00101d2 0x210a028c34300a2))) (q (q (w 0x1b0409f803509e6 0x2b0c11b817d02e6 0x2124142827103c6 0x1fb43f241358442) (w 0x1f3a09fc7cf051e 0x4d43f2828f1162 0x21244b1828d0512 0x1e74000803d0162)) (q (w 0x8f209ac03d0002 0x21243ce813514a2 0x2c600080b1007a 0x401e88b1027d) (w 0x1f4201ec0b104f2 0x13dc2d840b1843e 0x1034164867510e2 0x1aa209ac03d02ae))))))))))) (q (q (q (q (q (q (q (q (q (w 0x4fe27b82c710e6 0x3e20a0c2af04a9 0x6a435e80510802 0xa841228433034e) (w 0x20943ae88450fb2 0x1f3410a89830ffe 0x17f2028c3d90686 0x304135826d03ce)) (q (w 0x914121853f0186 0x17c3b7819b0032 0x1ffc3ae80e90326 0x1e6c28787e3042a) (w 0x6428c88408033 0x204c4b5840500a2 0x19ac31c86b70d9a 0x19dc33c867b10ca))) (q (q (w 0x143c3f182c90ce6 0xf400083830f6a 0x1e6c1ec81570f9a 0x4d401e8387026a) (w 0x146407a88408033 0x19e435b80519026 0x4d400c87b510ee 0xb141ca86768183)) (q (w 0x64060815707b2 0x1b3a00cc03d026a 0x2b8432985f70cc6 0x292c49986b88183) (w 0x13fc00a800b0026 0x1054144834d0b8e 0x30e00089631472 0x17a433d84211425)))) (q (q (q (w 0xf6426a82c901f3 0x30406189bd02ae 0xa241a685c7007a 0x258c51c84150806) (w 0x3e443b40c18002 0x14140ab83d909aa 0x304236800112c6 0x28e42e3834d0806)) (q (w 0x6400089630512 0x14aa060c0190be6 0x1e32061c78d15c2 0x1adc06187831266) (w 0xf40ab82c90cf2 0x6600c80c10be6 0x55c00e85890615 0x6cc3c183490183))) (q (q (w 0x99401e80e90aca 0x10da061c019047a 0x135c2f48561076a 0xadc2e380a30166) (w 0x2dc144841d082a 0x23ac3c1821f1472 0x30c0b089630366 0x8f4132800101d2)) (q (w 0x159406040b78032 0x6cc0b087830692 0x99411e80b70be6 0x6601e80e90032) (w 0x15e205bc4ef1571 0x10342fa85b11302 0x30600080190b52 0x2122061c2891235))))) (q (q (q (q (w 0x21c406080f9860a 0x55c01e82c90cea 0x205201ec0010032 0x401e87b71266) (w 0x44c458403d8032 0x87c0a985890fca 0x3a41328815047a 0x30600c8001007a)) (q (w 0x212406080cb1085 0x6401e82650f6e 0x9943db83050002 0x660008019007a) (w 0xc5201ec54706b5 0x9ec00e40c182fa 0x6600c82790fda 0x5a065c2810f99))) (q (q (w 0x17940e341138502 0x17e0cd805e826b 0x9120a1c28f0581 0x18fc097882f00be) (w 0x7410a858909ee 0x17e07487ad1332 0x213411a82230dd5 0x13240c9888f0102)) (q (w 0x88c11282d88103 0xbe4413859d0e1a 0xde402683a50826 0x20439c87af07be) (w 0x100c2b183248103 0x13dc0a9c5b10b5a 0x8542c489830102 0x21c402f8999003a)))) (q (q (q (w 0xb24339867510ca 0x640a181570502 0x2644201808e80bf 0x29c40983dd158a) (w 0x17c3da850f003a 0x17e00c814302ae 0x13240c980290469 0x158c1ee83670f92)) (q (w 0x13dc569892b0f7e 0x1e7c3e681571332 0x1eb2014c05f0196 0x17cc51c841b012a) (w 0x64014805f8b2a 0x16241a4801c8053 0x92c040c2811256 0x64419802901ea))) (q (q (w 0x1f9c4a187fa812b 0x92065c2d305a2 0x103c2038a79026e 0x14f42b1848304da) (w 0x16242d881e903ca 0x1adc02880350d52 0x19d433c866b10e2 0x199c16480870ce6)) (q (w 0xf7c0be80dd051a 0x7405382350792 0x2c4119887f057a 0x55c07a8349043e) (w 0x672012c029012a 0xd0c04f885500ca 0x1fdc367840f080e 0x24ac31f85b10906)))))) (q (q (q (q (q (w 0x298c0288a5f02a6 0x18e435b86cd03f2 0x79c0f2865910e2 0x19dc33c867b03d2) (w 0x64443b80350cea 0x8d41e4817d0316 0x740538157057a 0x15642ab85810b42)) (q (w 0xa404a80f5004a 0x13dc2798840804b 0x96014802501ea 0x4ac2b0847f074d) (w 0xe9a01ac21f046a 0x100c0958035133e 0x21dc33a88710b62 0x13dc14080190f5a))) (q (q (w 0x158c27d8080806b 0x943da80350f62 0x9600c805f0052 0x142c4c389b30f31) (w 0x14bc3cb84ad096a 0x1e341b385190a66 0x13dc43b86790d6e 0x643c9879b0502)) (q (w 0x21dc43985b08053 0x94014403589ee 0x132425482f480a3 0x264202fc3df11e2) (w 0x1e5405d801d0f4a 0x1e4c3c2815700be 0x144012801901d2 0x10dc05985e880bf)))) (q (q (q (w 0x172405c84110566 0x17cc2ca82850442 0x9402f878280cb 0x9400c879280bf) (w 0x2322043c4a10103 0xfa41c0817709d6 0x2a8443f81d70ac2 0x2b842e7821f0162)) (q (w 0xe2402885950af2 0x17c01280e906d6 0x943c180870102 0x1442f9802880a3) (w 0x12a40714025804a 0xa61ef888f113a 0x1461d289a30745 0x6e44bc855d094d))) (q (q (w 0x29430a405f898e 0x5c40ba82548103 0x74c0ea809c810f 0x1f4433381710332) (w 0x4a44a2825704b2 0x5c41934095843e 0x2763e8886d04b2 0x1dfc3bd858912f9)) (q (w 0x740d980250ee2 0xcd408a409f838a 0x27a052c43707fa 0x2c413c8289049e) (w 0x87c1a488b10e7e 0x49c5188198813f 0x2bfa058c233046a 0x104c06440b38b3a))))) (q (q (q (q (w 0x27c10f80b08173 0xd3c38780a28163 0x26c0e081ed06ee 0x4f423a407980f2) (w 0xb74019807902c6 0x1b9c1448127024a 0xd244588aa10fa2 0xdf42ab809f043e)) (q (w 0x4fa03cc0b106f6 0x943bf877b0ac6 0x34c0d981c504f2 0xa34091819910da) (w 0x2a8420d8011000e 0xdf41d388b1043e 0x16c42c485d28137 0x21840e440b18b5e))) (q (q (w 0x1540cd8265029e 0x2e4373817d138a 0x2a841f283df0d72 0x2c00a805101ea) (w 0x104c10f88bb0026 0x14645882790832 0x1c6c35b85190d71 0x544de85630162)) (q (w 0x2c6201831b0016 0x2e610f87d105bd 0x70403f82b51279 0xe941ef83e50dce) (w 0x59c10f8aa10066 0x158426c84690172 0x87c058859d0166 0x17c417e809a80ff)))) (q (q (q (w 0x37c2b080a509b2 0x4c436859d0166 0x1fc0038011016a 0x1064209821f00a2) (w 0x22c4091828304f2 0x87c3e88a6080a3 0x1c3c0de81ec80ff 0x4241bb86e70996)) (q (w 0x2a842be802b032e 0x1fe03f8167043e 0x21c0b9818f0269 0x106c03f8aa10af6) (w 0x156c45881270506 0x28c1cd837d06f2 0x106420980510aae 0x63c16e4051843e))) (q (q (w 0x22ec4cd856080ff 0xad4127409b874e 0x44043813d01ca 0x27c0908199013a) (w 0xbf41948345012a 0x1f44028804d0062 0x8d401982330506 0xdf404d4031843e)) (q (w 0xc40c7847f01fa 0x87c3e8823500a2 0xce0cb807e8063 0x4a405688ed023d) (w 0xea414183e500f2 0x664017837b06f2 0xdf4019887f0466 0x1f440288031074e))))))) (q (q (q (q (q (q (w 0x1b9a017c21f046a 0xdf4017817107ca 0xc41d383a906f2 0xbe10f8051046a) (w 0x94a018c28f14fd 0x2f408240518086 0x1fe27d825080f3 0x1c5a04ac3e5068d)) (q (w 0x166c2e4409b897e 0xca419a8504813b 0x2962ca8002813f 0x2272056c3e511d5) (w 0x33c23b40b187c6 0x92414681390be2 0xe3c3508865048a 0x2e600c87808167))) (q (q (w 0x98a05dc001106a 0x13ec0f040bd8a1a 0x104420b40c98aca 0x21c4486824481bb) (w 0xb1c339867510ca 0x38e17b88f681bf 0x16aa03cc02d00f1 0x21f441340e591c2)) (q (w 0x45625c8202820b 0x73a090c21f1411 0xd040fd405380a6 0xaf2091c4fd03f2) (w 0x16544824125844a 0xe9400380788257 0x117c4a54007868e 0x13bc25d847280f3)))) (q (q (q (w 0x61403f41358ac6 0x9203fc8710dae 0x249400541378366 0x16b209cc3b705f2) (w 0x211209fc26d0d0e 0x241c3cc4143848e 0x34c3724161843e 0x2a840908197031e)) (q (w 0x58e07a80190efa 0x1c642a386d90269 0x12ec27785b10b66 0x103440883d705ce) (w 0x9e40b18135907e 0x211a0b0c161108a 0x58e3cc802f0002 0x8cc0b181611061))) (q (q (w 0x1a4412b4161843e 0x4610f801101a6 0x7320b1c9511071 0x13dc299416584fe) (w 0x161c20385aa82df 0x171c144879882e3 0x442385f30b2a 0x5cc27b884482e7)) (q (w 0x24050417589c6 0x12340ad84c90326 0x643be81610f96 0xb1a050c8310fc2) (w 0x28409a415b82b6 0x28641887e104fa 0x4d62018a390f31 0x5f40a1c1430f31))))) (q (q (q (q (w 0xe3c353885d03f6 0x16f4256856705ce 0x20440b183710792 0x17cc2ca813511d6) (w 0x211c00c877d108a 0x12040a141358002 0x16f40b98135107e 0x20c40ba80a1108a)) (q (w 0x1e62050c001108e 0x264441c83df11fe 0x9ec0b087cb02ae 0x17cc437877d0fc2) (w 0x4d600088470142 0x264441c85b50069 0x211413e80a102ae 0x1df413087e1026a))) (q (q (w 0x1a0a1c1610f96 0x56a0b1c3e510fe 0x216c0b087cb051e 0x20fc13e863f0e3e) (w 0x1d6c050886f0b86 0x4d442285890286 0x534225415b8fc2 0xd9c08484210806)) (q (w 0x58c0af83bf0746 0x56c254887f1022 0x20fc31f871d0d9a 0xf94446886f0b86) (w 0x211413e85890286 0x1d6c3f080a1026a 0x21ba050c20102c2 0xf841d141358b86)))) (q (q (q (w 0x17cc001414386f2 0x4e408e806a8007 0x10fc2228ab8823b 0x57e294896a82b7) (w 0x5920b0c5f30771 0xe343e841638b12 0x13920b2c73d000a 0x1d620b9c9a710ae)) (q (w 0x12e425f875b15b2 0x5d62568047008a 0x16044b183eb0ebd 0x1bf20bbc3710796) (w 0x3400283e5077a 0xcfc3e9417f801e 0x59405285a10ebe 0x1400680010d82))) (q (q (w 0x9e43f640a5801e 0xa3415c840d01be 0x2940b085f10ebe 0x1b0412f823b00fa) (w 0x1ec21b86fd0002 0x3400287550ae6 0x14840b281a5001e 0x5fc3ac84790142)) (q (w 0x1f402383e507c6 0xcac19481650476 0x1cc40288749038a 0x10c42d080aa81bf) (w 0xa3414786b70d92 0x3dc10d863b0c72 0x1ec03a836702ae 0x1400686c100fa)))))) (q (q (q (q (q (w 0x5940638001001e 0x5fe3aa80ab87aa 0x97c0238043114e 0x1d2402a84c102ca) (w 0x1ec06f80191136 0x5fa0ccc07500fa 0x1ec00c889b07be 0x1540cc807500fa)) (q (w 0x97c3a484c101be 0x8f401240df82ca 0x436081650476 0x5fe0078005001a) (w 0x1d40228041035d 0x124c059419980fa 0x15242c385850a26 0x186411f854b0b02))) (q (q (w 0xdc20684ef0886 0x114c0b285710e86 0xb9c2b383d706ce 0x23ac1f181608167) (w 0x10c47941618b2a 0xb0c0ed419b8082 0x66c37e80b3061a 0x1d240b0875f09de)) (q (w 0x132405085210eb2 0x1cc40cc84ad098e 0x1ce400086c102fe 0x3c002800d01be) (w 0x2ce195832900fa 0x1034488837f071d 0x37e173856707ae 0x58602380451341)))) (q (q (q (w 0x5fc02a81750155 0x3a40b2823b0b22 0x66e30480a08157 0x2820d3c48f0611) (w 0x128c05041a988be 0x6be25380a0835b 0x2820dac48f0a41 0x131405041c1898e)) (q (w 0x72626180a0838f 0x2820e6c48f0995 0x147405041b98372 0x74e28f80a0839f) (w 0x2820dbc1b70141 0x1a2c05041bd837a 0x76e1ed80a083af 0x2820efc20d0141))) (q (q (w 0x2bc405041e18c92 0x7ce2db80a083db 0x2820fbc3630141 0x119c0504201849a) (w 0x81623280a08407 0x282103c48f0f55 0x123c3a6420b915a 0x86623c80a0841b)) (q (w 0x28210dc2fb0141 0x123c00441bf837e 0x8b646680a08013 0x282118c6270141) (w 0xfc4050423f92f2 0x3c624780f08483 0x32a02fc05f0141 0x123c50f40cb891e))))) (q (q (q (q (w 0x1e603c80a08487 0x42090c48f0241 0x5840504011891e 0x6444d40a18eb2) (w 0x58603a807d00f6 0xa3c2f5850b0421 0x3fc00e82b9029a 0x1ec02080431332)) (q (w 0x1b040b2823b00fa 0x3c00680050002 0x167c1b382458da6 0x11c0228205066e) (w 0x59412f81750166 0x3400086c10d76 0x912022c00f000a 0x97c0ba8367014a))) (q (q (w 0x594007800d000a 0x1aec0b28573008a 0x116007800d000a 0x1ae402289510dd5) (w 0x1d403e807b1136 0x3400281610df6 0x1adc0b74045801e 0x534140815e814b)) (q (w 0x17cc00b840d01fe 0x400c86c10df6 0x11435c83d704be 0x1d402080431136) (w 0x1aec0b2807d00f6 0x116002800f001a 0x3c002800d0225 0xf9408040b38b52)))) (q (q (q (w 0x10c0a681570df6 0x3c002800d0082 0x8240ce86ea8083 0x57c20783430842) (w 0x340238743006e 0x19ec366800f000a 0xde02080b3059e 0x3fe1e888a70dd5)) (q (w 0x14c37d803707ca 0x2840d281151186 0x283c29984cd09de 0x19dc33c864f0d6e) (w 0x97c0598041059e 0x1140b280470086 0x341b386bb02ea 0x3fa01bc00f000a))) (q (q (w 0x3402380430792 0x229a029c00f000a 0x10e023804307be 0x5c00180ab0df5) (w 0x10c3758573006e 0x3c0068005008a 0x1b34338400382ca 0x283c10886ff0c02)) (q (w 0x1b044b18aeb0a16 0x59412f80010082 0x11402986bb02ea 0x1400683670006) (w 0xdc00b4003801e 0x14007800d0006 0x3c002800d0d72 0xde0bf86fa8007)))))))) (q (q (q (q (q (q (q (w 0x10600181c10331 0x1b02021c1990005 0xb9c0bb837102e6 0x1bac44d890b0602) (w 0xf241f183e50aea 0x1f403d807500a2 0x114c25681650ae2 0xd9c02084c90d9e)) (q (w 0x3400180430d72 0x71401b800f000a 0x34002800f0006 0x15242a680e48007) (w 0x12ec17384ef01be 0xf0a002c40d0aca 0x96c37e400d86ea 0x272007c0030032))) (q (q (w 0xbc3694037850a 0x436080190dfa 0x361ef800c8083 0xd9c36786b70781) (w 0x77c0e4863b0982 0x55c02a82e901ee 0x940e282df0d72 0x3437580c70d82)) (q (w 0x3a400c86fd0002 0xc37882db05ba 0x10400686eb07a6 0x1bf407482dd05b6) (w 0x1aea006c0030032 0x1b0400682650366 0x3a006c0e90002 0x6437e83330386)))) (q (q (q (w 0x36001800d002e 0x3e0d481c90915 0x1061f183c50af5 0xb72021c0030109) (w 0xc16c40458006 0x1460018a60808f 0x96a029c0030b85 0xc43f40758006)) (q (w 0x1f600180fc80f7 0x4d2019c0030065 0xde42b040038006 0x1044194811c810b) (w 0x28610f8194813b 0x2062055c1c5026d 0x5ec08240b38512 0x6bc0ef85e30916))) (q (q (w 0x7240d681bf03ae 0xcc46240df8352 0x34c09040e586fa 0x1e407181ac81ef) (w 0x24264897f060e 0x253410c40e38162 0x1f41d240fd83c2 0x8cc11c855f0446)) (q (w 0x6b207fc66307ca 0x89c0a04101929a 0xf8c0a38040820b 0x44e11589a48083) (w 0x45610d894d03c1 0xf208ec3d50d45 0xd6424a403d8dae 0xeb42a6812186aa))))) (q (q (q (q (w 0x1d0209ac6ab10d6 0x132440f84ef08a6 0xd641aa8353095a 0x10341b8849c826f) (w 0xf941f188171036 0xd5c1aa83530792 0x51e0ab8a5e8283 0x6ba0b0c6ab0d8a)) (q (w 0x1f040dc82590aba 0x5841d980bf018e 0x261c447881b01d6 0x3ae0e0835706aa) (w 0x3ae0758019102d 0x51a0b2c3550ff9 0x2aa0a3c68d0d92 0xa040a740ab81d2))) (q (q (w 0x5d62b7832c82e7 0xd209bc1370381 0x12ec0ec40358502 0x4fe2c4813e82ef) (w 0x1bc036841b11a9 0xc8418f831d00e2 0x2a42a6861882f7 0x159c173835506a6)) (q (w 0x6561e4857a82ff 0x6540bf819b14f1 0x138c0bd88170982 0x100c0f685c70f52) (w 0x1bc036812b0be6 0xc8418f831d00e2 0x44148595100e 0x5ec14488d482f7)))) (q (q (q (w 0x1c4037831d063e 0x4d20bdc32100da 0x4d62b7835706aa 0x5fe0bd84b5100d) (w 0x6562de80011051 0xf4409a86f5141d 0xd6426487a9100e 0x6540bf881b02f6)) (q (w 0x1bd428c8806832b 0x207c229812110d6 0x5ec2b7817f032a 0xf2413741219036) (w 0x254447588070ee6 0x17cc090835506a6 0x5ee25b817a82ff 0x20a429889d502fd))) (q (q (w 0x5ec1ac83530002 0x25443b9417b8f52 0x441485f30156 0xd72090c17b0242) (w 0x484412835906a6 0x5ee403853f0a6a 0x1f04414802f11a9 0x1bc03685710ad2)) (q (w 0xc8418f831d00e2 0x3942f1856082ff 0x20a410f857d0af2 0x15cc2b581ad0f82) (w 0x724447881b060e 0x5ec53c817f0352 0xc74038806f00da 0x1f020bdc321063e)))))) (q (q (q (q (q (w 0x6662b981959162 0x69602a84c10679 0x19c1ef82310f52 0x1dcc1ee817f0332) (w 0x1b40bd827901fe 0xc7c18e807100de 0x201a033c8070642 0x4dc2be417b834a)) (q (w 0x20943b9817b0f52 0x5ee1ef80670242 0x100c170812d14f5 0x22340a183a5095a) (w 0x201c1aa835302f6 0x2352096c3df06f2 0xd1c0168109024e 0x3fc0018143074a))) (q (q (w 0xf7c09683dd0ee6 0x1c4037806d06f2 0x201c190831f063a 0x1c0ee8aa0825b) (w 0x1f0c24e400787ca 0x12b4003836f134e 0xd4c1f2888d0006 0xf44033835706aa)) (q (w 0x1e403812d1036 0x297c07581350d89 0xc6402a80ef0f52 0x5841d9814706a6) (w 0x206c1e880070ee6 0xd540338807025a 0x12c440f40ef86ae 0x31c3e080eb01ea)))) (q (q (q (w 0xd541e881610766 0x3ae40d877306ae 0x3bc07581650f51 0xf440038773028e) (w 0x201c033812d1036 0x1dcc0a0857c800f 0x205c09088250032 0x18342434067800e)) (q (w 0x29e4271827905c2 0x23ec34485af0222 0x21c4033853f0a86 0xf5c53d86c710b2) (w 0x1b41ab8353081a 0xc7c18e807100de 0x1c40b85650642 0x19e4038121104a))) (q (q (w 0x72413c85710329 0xb9c4388a790b5e 0xf5c53d81110d8e 0x1b41ab8353081a) (w 0xc7c18e807100de 0x1c40b85650642 0x19c4038121104a 0x283a036c5430a7e)) (q (w 0x29ec3d486cb0d6e 0x1b420683d7026e 0x20941ac880700ce 0x1e00388170242) (w 0x258a033c1931099 0x10bc183406d8002 0x1a62037c22d0372 0x1c0394071800e))))) (q (q (q (q (w 0x3ae003861e80e7 0x17e2077c0070c0d 0x1c1914111800e 0x4b60038a328243) (w 0x184a09ac0070c95 0x1c2734137800e 0x50e00389f08283 0x41a00dc0070035)) (q (w 0x1c42a4107800e 0xdc41e68392800f 0x5860d1819c828f 0xbbc038c68300e1) (w 0xedc045801282cb 0x87c2b0417b80da 0x20d41de87b682ff 0x1e742fa83910186))) (q (q (w 0x1b02061c843102a 0x2840c7819301ee 0xc08a821f046a 0x1c22e808081ef) (w 0x12b415340078242 0xcd420f40818af2 0x6564cc87928243 0x2aea0ccc24b02c5)) (q (w 0x100c282844709aa 0x28d409585c7069a 0x1b340cc883312c6 0xd9c37b86ff10e2) (w 0x15ec1e4880b0a32 0x6543ed8001106a 0x4341364199905e 0x444039828d0b26)))) (q (q (q (w 0x142c10e86810afe 0x7a40f280ed05de 0x48c0fd895b03ce 0x196436b86b703ea) (w 0x5dc027804b0cd6 0x25c33986750cf2 0x9ec279815710ee 0x12e13284bd030a)) (q (w 0x13e03682850b8d 0x4437e818f1541 0x15e40e48ae10142 0x9e443b40738332) (w 0x63c0cb86fd0cc6 0x15404086771542 0x1eb4039877704ca 0x1ce0cc880b15c2))) (q (q (w 0x97c14789d90061 0x2060ca87da8063 0x2b843d6819b0062 0x1ce03987c50332) (w 0x25e07c890915c1 0x2122076c5a90dd1 0x3b648d80ed12c2 0xf2425784530375)) (q (w 0x25442bd81ed107a 0x205417385670186 0x25c42180ed106a 0x216436b8aaa812f) (w 0x2e604b80b881db 0x3e604b81570f01 0x1762086c4fb0b61 0x246c41e827910ce))))))) (q (q (q (q (q (q (w 0x2e441a87cf0052 0x25c3c0823d01f2 0x7ca07ccaa10173 0x17c0f681b907de) (w 0x1c6436c88e9016a 0xc1c3ce89990d52 0x158c40a812507be 0x1a5c421837d09f6)) (q (w 0x246c07c817d0326 0x25c3c08019106a 0x235c42440978172 0x85a04bc0b9012e) (w 0xa1c04e808b076e 0x87c302409d80da 0x2fc063864f0f9e 0x99416789650cee))) (q (q (w 0x210a05ac0970f6e 0x274063817d12ce 0x1f9442487cf0122 0x9e413d82811162) (w 0x1e74026883d016a 0x99402a83dd02ae 0x217a048c0970f6e 0x30c3c0409d844a)) (q (w 0x17041de88350122 0x262c3c0409188da 0x20d438080ff0caa 0x2441de8519030a) (w 0xdc418080a88123 0x24404b87b68153 0x83c12140919092 0x2e61fb8436816b)))) (q (q (q (w 0x17c44e9859d03e1 0x31e000883c817f 0x3e60b380670dd5 0x63447784c90131) (w 0x31c07c82290362 0x20ec002882c8133 0x20dc06385bd111a 0xaea063c80d0132)) (q (w 0x3e62f3882d1492 0x3e436c86f90a31 0x70404c883709e6 0x12204cc0c7101a) (w 0x20c04c80db1196 0x12604c83e30132 0x87c06b80770b75 0x1a610f806880ef))) (q (q (w 0x20e07b80c310dd 0x205404cc0c11541 0x3dc4218083106a 0x30638588228107) (w 0x2e2063c7eb0c31 0x4f402140b98296 0xce019823681af 0x36e1ff8145086d)) (q (w 0xe9c0bd80150089 0x106c09c83b7124a 0x3de3f4866c808b 0x46c11b822300e9) (w 0x1140358827090a 0x106c1db808b0272 0x1f5a022c06d114a 0x564075406b8b2e))))) (q (q (q (q (w 0x1c4178407582a2 0x31c054407185a2 0xc04257845305ce 0x2a61e5838e8117) (w 0x6b2063c45902c1 0x283a075c1a90392 0x1b1437a844710ae 0x1fac4db40f986ce)) (q (w 0x3e62ca86f501f2 0x1be03781b903ed 0x57a012c0250ecd 0x4461ee826502ae) (w 0x13dc0b7889f0b61 0x202c20688128237 0x4e600c877a824b 0x54005801305b5))) (q (q (w 0x516260878c827b 0x15f20a5c4c10ee1 0x4421415f929a 0x126c063849482c3) (w 0x25cc03580dc818f 0x2bbc2a6817480d7 0x15fc2f6850b0842 0x166444140dd8602)) (q (w 0x5d610781b482cf 0xfe40cd80b50bd1 0x171c20f809f07ee 0x213204fc12b0e6a) (w 0xa943b440b590c6 0x1efc433880c82f7 0x3437d418d847a 0x2de2b180b6832b)))) (q (q (q (w 0x6662ba85e30359 0x3c63c680f10ec9 0x6520bdc7bd02f5 0x19d2005c0130016) (w 0x9940a7892b007a 0x132407187508027 0x38e09c882e807b 0x20e00080830f9d)) (q (w 0x4e63e280190ed1 0x202a005c0150015 0x20ca00ac7710032 0x3220a7c77f0032) (w 0x12ec3d340c987ae 0xebc099803e8347 0x3aa01fc19d01c2 0x1c6c25a86b70c7a))) (q (q (w 0xa0427b85b1019a 0x4ce2b2840d01c3 0x1e4c3cd819d86ce 0x22342de878d060e) (w 0x1e7405587650162 0x1e52058c4c90002 0x1e6c2f989510116 0x159c1b3800507ae)) (q (w 0x2ac3b287930f1a 0x2c43cb80010f3a 0xb5422a86608117 0x1d9404580ad07ca) (w 0x22e000879d0156 0x1e4c3cd80050f19 0x22c0e082010b7a 0x43ce80ab0eca)))))) (q (q (q (q (q (w 0x1fa045c0b10f2e 0x61400940ad8502 0x4e140856309de 0xa0403f86f7136d) (w 0x1e0c25e84f70f1a 0x69c0ce407f8116 0x1e5c02987930f1a 0x26dc3c6405380fe)) (q (w 0x2c60b986790d6e 0x12dc27b80530eca 0x1e72029c08b0f06 0x216c0b9419d8002) (w 0x2c20d2c9b70e02 0x22c3c184f7096e 0x1d940998a4c8163 0x69c3c683670162))) (q (q (w 0x1fc3cb80530af6 0x14c484819a80a7 0x26da058c07f0f2e 0x1c6c3c681450d6e) (w 0x22c3c1840d0b62 0x5fa099c28109ee 0x3944c380df0332 0x66c05881330f26)) (q (w 0x14c0d481c903c2 0x14e045807f0f2e 0x14c3cd85f30339 0x194025801c80ff) (w 0x21bc3b280010f3a 0x22c3c187890e66 0x66c3cb80530f36 0x12e03f84a10706)))) (q (q (q (w 0x1e5c04583bd0f05 0x1e4c03f878d0336 0x4842e2404b8096 0x31c12181b50672) (w 0x17a4285820f033e 0x28ec06880dd0842 0x1d944a88795040e 0x3e400c86ab10d6)) (q (w 0x12dc03f87890e66 0x165404587830096 0x14c3cd88eb0792 0x1a4a032c38306ce) (w 0x15408e8265144e 0x12843b2879501e2 0xd9c0328793149a 0x1e0c02584b700fe))) (q (q (w 0x14c3cd88eb0116 0x422025c19d0f1a 0xa04086405380b6 0x196111846280b7) (w 0x26da022c2890089 0x13dc0d2407f9592 0x205426080451092 0x2052022c0970f6e)) (q (w 0x4c42480b30122 0x2ec02580451086 0x11607480970f6e 0x74045c9990095) (w 0x20c00181150062 0x1143c080970f6e 0x21bc18a88348107 0x1143c088150186))))) (q (q (q (q (w 0x1edc0418843030a 0xf443344045812e 0x24627b8a408107 0x11204bc4f50b4d) (w 0x103406440b18002 0x17602e82348167 0x12a05dc40d0b61 0x57c07040c38512)) (q (w 0x644db8767095a 0xd9c20684f70aca 0x1adc063c0050f62 0x13dc20685b10e36) (w 0x1e9c13c80c30f6a 0x5ec00189c88193 0x16c438f885b073a 0x1e7c2018127051e))) (q (q (w 0x99c145802f0746 0x16a4000804504f2 0x1eb41bc83df09ee 0x24f2046c08d0192) (w 0x4ec05f83350292 0xabc08280c102f2 0xbc14585a11046 0x3243d6802502f6)) (q (w 0x2342d48001008a 0x26241b387a6805f 0x158c031801d0b12 0x223400184ad0f62) (w 0x1eb413c84f7005e 0x30c3da402f8192 0x17cc058402f805e 0x13dc3da806d0b8e)))) (q (q (q (w 0x22c40bd406389c6 0xbc07f80b1004a 0x5f418a87b0804b 0x292c11c87a709fe) (w 0x1cd404f85c702ce 0x114017806d0be6 0x23601287ad0002 0x1c6c35b80c70f4d)) (q (w 0x1ed4140840d0b62 0x1eb40178063011a 0x6f406b4025804a 0x12a031c25504ae) (w 0x714187408d8826 0x2c625e877a813f 0x2fe05686750739 0x3060c281e703e9))) (q (q (w 0x16b2063c12b02c1 0xa0440040c98c52 0xe842c4808081a3 0x2014140880b06ce) (w 0x206000882f00e6 0x3d402e855d0079 0x1ddc0e280670326 0x402285a90156)) (q (w 0x244405403d8102 0x17601e87ad0dee 0x4dc30d81e90041 0x54422d8a5b00ea) (w 0x1fbc3a782c1059e 0x16c420380970cb2 0x21c402584f70502 0x244380885b00ba))))))))) (q (q (q (q (q (q (q (w 0x8601e87ad1016 0x34c07583ef0b75 0xc1c0c786fd0022 0x28402080771542) (w 0x97c03987c51332 0x216c0b987770042 0x12c40580910e02 0x4022803d0f5a)) (q (w 0x201403940218102 0x146a010c0010042 0x12a01ec6810cfe 0x144c06740418506) (w 0x12d44db405d8a1a 0xd9c27b881280cf 0xc1a039c5310a5a 0x126024822d0756))) (q (q (w 0xca03ac21f047d 0x12f44ad40338abe 0x2ae16881648103 0x1ba067c07b0579) (w 0x158c0b540498092 0x35e2d0804480df 0x11206ec59d0089 0x17cc02240df8b3e)) (q (w 0x3ae2f1804481c3 0x112078c2af0089 0x74c02240f98bca 0x43621a8044820b) (w 0x11208ac2b50089 0x73c02241218562 0x4ce2f580448257 0x11209bc5ed0089)))) (q (q (q (w 0x17c4022413b8bd2 0x5162e78522808b 0x12a08cc1190095 0x57402541498836) (w 0x49e093804a82bb 0x1a025c1290095 0x5b412a400794ae 0x4ec0ba81368253)) (q (w 0x2a61b880a8826f 0x57e0f5865714e5 0x58606b80f10089 0x17c09880f903e5) (w 0x22fa02fc1ed0372 0x4f40d6408d811a 0x4f62aa80df01ba 0x820b2c1a902fd))) (q (q (w 0x30c2e441678032 0x228a0b6c55902d7 0x204c14784f30976 0x29c3f187cd1082) (w 0x63403f887682eb 0x15e40ab84ad00ff 0x29c11e801d009a 0x87c0b6817509ee)) (q (w 0x8940ca87090442 0x88c00c802101d2 0x29c0ab818c82db 0x64010804d0976) (w 0x1fe441b4179803a 0x21043e4804d04fa 0x7400c802102f2 0x55c27b807e82f3))))) (q (q (q (q (w 0x64010804d02ea 0x740bc80a7047a 0x1c240b6800101c2 0x65400c80210442) (w 0x87c0748223044a 0x640a4802080ff 0xd4420416d80fe 0x94088818c82eb)) (q (w 0x87c2ae897f07be 0x65c0ab807f0806 0x8940ca82f9074a 0x842af822301d2) (w 0x884053801d0032 0x146440940e982da 0xd443b86790d6e 0x8f40748175047a))) (q (q (w 0x29c03f8403043e 0x1f8a03fc16d0442 0x57423a40e98216 0x49c56e40fb81f6) (w 0x42e0c8823900a6 0x88c11286cf07ca 0x14a093c07f0ef6 0x12b425a850b0202)) (q (w 0xc2c0668ad5029a 0x13dc206880f06ce 0x162409380210496 0x64411c80c31082) (w 0x1b3c03f877b0aba 0x1f241478223044a 0x8843ef827b043e 0x30c07085c68203)))) (q (q (q (w 0x5bc4db884109c6 0x203c4ab86b706ce 0x97c00082c70cf2 0xa3c13d81010f62) (w 0x87c11087c90fbe 0x26fc08141018ab2 0x1aac43883e502a6 0x14ec1258441087a)) (q (w 0x1bd437b814d0a6a 0x2443a28aa70236 0x1ec440784f706ce 0x30c420858904f6) (w 0x84c00e81010466 0x92c20181828207 0x203c1b38aa70236 0xa3c3e4808700fa))) (q (q (w 0x2d411a8103051a 0x30c420858904f6 0x84c00e81010466 0x18a03ec7b112ae) (w 0x10e0ae8043022a 0x18e42080c30465 0x1a40ea80fb1381 0x62c36780d30226)) (q (w 0x1b3a043c23501ce 0x1a069c1910316 0x79c0f4802705c6 0x9ac0548147096a) (w 0x1a243ba883707e6 0x4fc33586a51312 0x1c641eb836701aa 0x162410a828f0e26)))))) (q (q (q (q (q (w 0x58c40780d30f92 0x21c27b840d0fbe 0x841258213046a 0x1f403182810eae) (w 0x39c04a40078202 0x40403e800700f6 0x20dc4968982800f 0x1f7c10a828f0052)) (q (w 0x18c11982810082 0x8f43e480e30202 0x1262013c0070ef6 0x14e4146886b1516) (w 0x26dc4c488a30dea 0x17c10684b50602 0xf7c1b38837060e 0x162427b880f019e))) (q (q (w 0x9e402080c30fbe 0x40401388b100c6 0x9e00380e30ef6 0x19e435b8091101d) (w 0x1ec4003877b02e6 0x5240634027804e 0x38c01388410186 0xd9c07b4007800e)) (q (w 0x1c4ab81a2804f 0x72c0d0801a80bf 0x374005406383a2 0x1354282400b81be) (w 0x7e203ec5c7069a 0x74432e81ff0036 0x1c7c0a8836502aa 0x16c05b811b0c9a)))) (q (q (q (w 0xa0420680ad017e 0x204c0c284f3097a 0x1c0108025077a 0x97c18a87be8037) (w 0x1c00d8025030a 0x142c040401b8042 0x9dc02c80da810f 0x87c06b80f102c2)) (q (w 0x43c213803880b3 0x1bcc2ff813501de 0x20428d86ef0dda 0x1d1c01cc187123a) (w 0x1c6c35b871d00be 0x159c06082d70076 0x7940f487190db2 0x16c38f865d03ea))) (q (q (w 0x2cc14084fb081a 0x17e00381850b12 0x1adc38e84bd0071 0x159c060803b0e36) (w 0x7940f487190db2 0x16c38f865d03ea 0x61414084fb081a 0x16402f801c8073)) (q (w 0x1c7c32e81f503c6 0x13ec04381850502 0x103402d871b0d6e 0x7f40af4059800e) (w 0x20401c8181147e 0xb5c02c872f0162 0x1b6435b81f50076 0x1c7c38c871b0cba))))) (q (q (q (q (w 0x103427d828100b6 0x6c0c280210ace 0x1c01080d9000e 0x8c055401b804a) (w 0x1b5c0fc809b08f6 0x151c08386750cb2 0x222c2d6817109f2 0xa0427d81850ac6)) (q (w 0xee02080fe8073 0x24dc02cc0d10f7d 0x61427d803b003a 0x16201dc0070ac6) (w 0x6c01d825f030a 0x18c0fc403b800e 0xd9432e86550532 0x12f40a0871f017e))) (q (q (w 0x61427d82810072 0x1da4397876d0ac6 0x6c1c1803b02f6 0x21e40964039800e) (w 0x24ba01dc0f307a2 0x8c28c82ef007a 0x7944ab812303f6 0x1b6435b81f503d2)) (q (w 0x1c7c38c871b0cba 0x162442981170cb6 0xe0c27d8041003a 0xa0445880070ac6) (w 0xe400d8aa102fa 0x1a6c0bb88128073 0x1f3412f801d01d2 0xea01ec0ff0082)))) (q (q (q (w 0x48c02580230806 0x24c0fc832f03f6 0x1b5c366802b00c2 0x1bfc08486ab0cba) (w 0x10c37a87010dee 0x47c40981cd0a32 0x1ffc0468041003a 0x3fc13c83e5030a)) (q (w 0x13cc44684ad016a 0xf45508077043e 0xf40348169000e 0x1dfc00d800707ca) (w 0x1a00dc0250072 0x204a009c01b0026 0x12f42798265004e 0x4c00d8007030a))) (q (q (w 0x254405c4013804a 0x258c0b581330276 0x30c4b1807d002a 0x1c01083bd01c2) (w 0x3840b5401b8026 0x4c4b1801b0292 0x1fb40534013804a 0x198c35c401b84f2)) (q (w 0x5f40c8818b062a 0x1c011c0210472 0xbac01f40278026 0x7a4037879106e2) (w 0xf241f1887b03ca 0x1aac366823104d6 0x1c7438a81590cd6 0x2ec2c489150e26))))))) (q (q (q (q (q (q (w 0x204c09287470fce 0x159c11d84f3062a 0x322015c215051e 0x1e441b880a908de) (w 0x53402983e310f6 0x1c6448a86b90d4a 0x2ec20680050b12 0x213410a85670476)) (q (w 0x185c02b403982fa 0xb2c546814302b2 0x1bdc42d86d701da 0x14641b385530e02) (w 0x204c1eb84bb05ce 0x8d411180390ffe 0x13cc015817d0312 0x6c00c80070ace))) (q (q (w 0x10400e828f038a 0x9e0108013004e 0x1dfc015c0050029 0x1c0108019004e) (w 0x25408582d4804f 0xe6009807b07ca 0x1fc119403b804e 0x14643b8403d8d6a)) (q (w 0x24e438d823d0d6e 0x8ec279856310a6 0x1dfc3fc883a807f 0xf4020801d007e) (w 0xec11d802909a6 0x9e0038013004e 0x902014c8b10bf5 0x16243df8aa10aa2)))) (q (q (q (w 0x2644094005800a 0x10400e80050f9a 0xe400d80210052 0x160098027000e) (w 0x6e010802b029d 0x5f4146871500e9 0x1efc0ab8aa10596 0x216c35b85190ee2)) (q (w 0x214c2c4871f0e36 0x1d2014c4f30ac6 0xa34435883b0252 0x33c45186f507be) (w 0x204c03f84bb0a32 0x74014877f0f9a 0x6c269803d0082 0x1c2798027000a))) (q (q (w 0x137c0f740058026 0x158413982750242 0x8a00dc0d70232 0xf4061800701fe) (w 0x1600280130186 0x4da003c223008d 0x4002401387ee 0x141a011c46d000b)) (q (w 0x122c0d682f30256 0x6a40e3819300f2 0x2c0424027800a 0x9c245830705e6) (w 0x140d481c70326 0x122c1128006804f 0x71c4918193004e 0x12003c0050352))))) (q (q (q (q (w 0x132400240278326 0xae17c80048053 0x1201cc4850009 0x1404002403b85e6) (w 0xfe17b8004807b 0x12021c18f0009 0x1204002404b832e 0x15e245800480a7)) (q (w 0x1202cc4ff0009 0x24002405b95c2 0x17e4c680048013 0x12030c0f50009) (w 0x724002400f801e 0x1a60ed800480c7 0x12001c0030009 0x1e4002406f8352))) (q (q (w 0x1de105800480eb 0x1203cc0fd0009 0x394002407b8142 0x8e011807080fb) (w 0x12019c0330009 0x12400240718336 0x1ae03580048093 0x12032c0650009)) (q (w 0x59400240818356 0x163a88004810b 0x6b40de84db0289 0x15a043c06f035e) (w 0x11a015c02b0096 0xc1c1bc809d00ca 0x141c26a800b035a 0xac00780690076)))) (q (q (q (w 0x18c446800100de 0x2c4c381be8017 0x22340378001000e 0x21c075400780c6) (w 0x6e117801a8017 0xae01e80590145 0x1f40d6800b0109 0x1c2bc857d130e)) (q (w 0x15e2003c06300de 0x1c005c00101c2 0x6dc03b400780c6 0xae036802a8077) (w 0xea01ec02700e9 0x4f4022403b820a 0xfc01680410c6e 0x108400780050472))) (q (q (w 0x111c013803b0a16 0x1adc36680250a5e 0x33438d871d0296 0x13dc1eb83670b62) (w 0x641408565081a 0x4010814f002a 0xb6003806300de 0x14095803f0a0d)) (q (w 0x9c01e81ad001e 0x4c42be8079129a 0x1c037802d00e2 0x52c4e7400f80c6) (w 0x940a780150112 0x3c01080190092 0x2bc12b4007800e 0x3ac07c808500a2)))))) (q (q (q (q (q (w 0x1ec4a68203035a 0x15f42bc8001000e 0x18c037800f043e 0xca003c0630016) (w 0xcd4009400b86fa 0xe41d3400f800e 0x52411b85cb0016 0x8d2009c0c300da)) (q (w 0x15240624019804e 0x17402685ad101a 0x100c20384830876 0x2440b78073025e) (w 0x298c06584f7006a 0x21c431c868d0d6e 0x19d433b86790d56 0x55c14081730ce6))) (q (q (w 0x9404f82650026 0xb6003807f0032 0x100c346811d011d 0x55c16781110cee) (w 0x1c1b3805504ca 0x6c025800c8067 0x29c11b80810016 0xb4409803304f2)) (q (w 0xe0c0098019004a 0x292005c00100fe 0x5cc27b867902b6 0x2af2006c2650502) (w 0x204c036856100be 0x1c0c1bc810d001a 0x69c04f8483101a 0xf741e98019004a)))) (q (q (q (w 0x403f800b0792 0x7c011400b800e 0xc043518083017a 0x100c203804d0ef2) (w 0x1a3404b85b1025e 0x1bdc37c886b10e2 0xa0427b89b70dea 0x1dc425a83670706)) (q (w 0x1daa006c0070016 0x1da4142802f0062 0x3844f1806b00b6 0x16c2009c0070002) (w 0x1bdc3bc88710b6a 0x13dc00689b707a2 0x12d4009877f0112 0x2e003800b0ee2))) (q (q (w 0x1c6c35b80670029 0x8414084f70176 0xaa006c0070016 0x8840278037001e) (w 0x4e43b38031003a 0x1b407089e300b6 0x1c00581670002 0x3c006814e801f)) (q (w 0xe001800b8016 0x3e2b2800d8042 0x2a006c40d0019 0x1a004c0070012) (w 0x440034013861e 0xc4003400b8016 0x15740018004800f 0x9c01480190012))))) (q (q (w 0x2b4c0078aa68007 0x14c2bc40058f9a 0x38406185c70626 0x1efc1b3800500da) (w 0xc0128013000e 0x4045801d04f6 0x3c00688508003 0x4c00b86b909ee)) (w 0x18400580430186 0x455088b100f6 0x45801d04f6 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2487028 : (runProg 6 (evenMask 217) (s2487028,get4 s2487028 0) p2487028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h32 h48 h56 h74 h90 h92 h100 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u56 (R u32 (R u22 Z1197 22) 32) 56)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u56 (R u48 (R u32 Z3284 32) 48) 56)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2487028 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4100,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1148 7),Z2325,Z3323⟩,⟨(R u71 Z331 71),(R u32 (R u22 Z1515 22) 32),Z2580,Z3632⟩,⟨(R Z594 u74 74),Z1773,Z2796,Z3832⟩,⟨Z868,(R u121 Z2106 121),Z3105,Z3959⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4121,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u121 (R u90 Z1268 90) 121),Z2382,Z3385⟩,⟨(R u1 Z389 1),Z1565,Z2626,Z3707⟩,⟨Z681,(R u37 Z1880 37),(R Z2855 u120 120),Z3880⟩,⟨Z922,(R Z2164 u122 122),(R u121 Z3144 121),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4156,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1358,(R u48 Z2448 48),Z3443⟩,⟨Z496,(R u32 Z1612 32),(R u56 Z2666 56),Z3756⟩,⟨(R u71 Z742 71),(R u37 Z1912 37),(R u57 Z2920 57),Z3908⟩,⟨Z966,(R Z2219 u123 123),Z3200,Z4039⟩⟩,⟨⟨(R Z190 u100 100),(R u32 Z1400 32),(R u121 Z2519 121),Z3574⟩,⟨Z538,Z1712,Z2748,Z3786⟩,⟨(R (R Z808 u96 96) u112 112),(R u48 Z2022 48),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3937⟩,⟨(R Z1022 u92 92),Z2253,(R Z3236 u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4104 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1167 71),Z2335,Z3331⟩,⟨(R u7 Z335 7),(R u90 Z1545 90),(R Z2589 u122 122),Z3652⟩,⟨(R (R Z598 u74 74) u92 92),(R Z1814 u100 100),(R (R Z2805 u86 86) u120 120),Z3839⟩,⟨(R u22 Z883 22),Z2134,(R u57 Z3112 57),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4130,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1276 121),(R u48 Z2388 48),Z3401⟩,⟨(R u1 Z401 1),Z1571,(R Z2645 u123 123),Z3715⟩,⟨(R Z700 u74 74),(R u101 Z1891 101),(R u56 Z2871 56),Z3884⟩,⟨Z935,(R (R Z2169 u74 74) u122 122),Z3158,Z3988⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,Z1365,(R (R u48 Z2458 48) u64 64),Z3501⟩,⟨Z509,(R (R u32 Z1629 32) u64 64),(R u124 Z2688 124),Z3760⟩,⟨(R u71 Z749 71),(R u101 Z1937 101),(R u57 Z2924 57),(R Z3916 u100 100)⟩,⟨(R Z991 u24 24),Z2223,(R Z3207 u122 122),Z4044⟩⟩,⟨⟨Z284,Z1461,(R u121 Z2532 121),Z3579⟩,⟨Z546,Z1727,(R u56 (R u22 Z2757 22) 56),Z3792⟩,⟨(R u1 Z817 1),(R u48 Z2029 48),(R u57 Z3010 57),Z3943⟩,⟨(R u22 Z1032 22),Z2276,(R Z3258 u123 123),(R Z4080 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4109 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1232 u86 86) u96 96) u120 120),Z2361,Z3339⟩,⟨(R Z360 u24 24),(R u32 Z1555 32),Z2600,Z3658⟩,⟨(R (R Z620 u5 5) u14 14),Z1834,(R u56 Z2811 56),Z3868⟩,⟨(R u90 Z904 90),Z2139,(R u57 Z3123 57),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4135,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2401,Z3425⟩,⟨(R u65 Z430 65),Z1594,Z2650,Z3721⟩,⟨(R Z704 u74 74),(R u101 Z1898 101),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3896⟩,⟨Z945,Z2194,(R Z3182 u64 64),Z3993⟩⟩,⟨⟨Z159,Z1381,Z2488,Z3512⟩,⟨Z519,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37),Z3764⟩,⟨(R u48 (R u32 Z768 32) 48),Z1958,(R u57 Z2928 57),Z3922⟩,⟨(R Z996 u24 24),(R u48 Z2228 48),Z3225,Z4051⟩⟩,⟨⟨(R u7 Z316 7),Z1495,Z2560,Z3613⟩,⟨Z560,Z1737,(R u56 Z2765 56),Z3823⟩,⟨(R u65 Z840 65),(R u57 Z2067 57),(R u57 Z3014 57),(R Z3948 u100 100)⟩,⟨(R Z1075 u69 69),(R u37 Z2285 37),(R Z3263 u123 123),Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,Z4115,Z35,Z35⟩,(R u57 Z1251 57),Z2373,Z3372⟩,⟨(R u71 Z366 71),(R u32 Z1559 32),Z2618,Z3665⟩,⟨Z631,Z1843,Z2824,Z3876⟩,⟨(R Z913 u86 86),Z2143,(R u121 Z3137 121),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4142,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R u90 (R Z1340 u74 74) 90) u92 92) u122 122),(R Z2432 u112 112),Z3434⟩,⟨Z455,(R Z1600 u96 96),Z2657,Z3739⟩,⟨(R u7 Z722 7),Z1905,(R u57 Z2916 57),Z3900⟩,⟨Z952,Z2201,Z3187,Z4034⟩⟩,⟨⟨Z164,(R (R Z1391 u92 92) u123 123),(R u57 Z2499 57),Z3528⟩,⟨Z526,(R u101 (R u65 Z1692 65) 101),(R u101 Z2738 101),Z3778⟩,⟨(R u48 (R u32 Z778 32) 48),(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z3928⟩,⟨Z1006,(R u48 Z2236 48),(R Z3232 u64 64),Z4055⟩⟩,⟨⟨(R u71 Z321 71),Z1500,Z2565,Z3617⟩,⟨Z572,Z1758,Z2770,Z3828⟩,⟨(R u65 Z849 65),(R u121 Z2093 121),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z3952⟩,⟨(R (R u22 Z1102 22) u24 24),(R u101 Z2310 101),Z3318,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4101,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1149 7),Z2329,Z3324⟩,⟨(R u71 Z332 71),(R u90 Z1532 90),Z2583,Z3635⟩,⟨(R (R Z595 u74 74) u92 92),Z1788,(R (R Z2801 u86 86) u120 120),Z3833⟩,⟨(R u22 Z876 22),Z2117,(R u57 Z3106 57),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4123,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u121 (R u90 Z1270 90) 121),(R u48 Z2383 48),Z3386⟩,⟨(R u1 Z392 1),Z1566,(R Z2641 u123 123),Z3708⟩,⟨Z688,(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120),Z3881⟩,⟨Z924,(R (R Z2166 u74 74) u122 122),(R u121 Z3149 121),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4157,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1362,(R u48 Z2450 48),Z3445⟩,⟨Z499,(R u32 Z1618 32),(R u124 Z2675 124),Z3757⟩,⟨(R u71 Z745 71),(R u37 Z1913 37),(R u57 Z2921 57),Z3913⟩,⟨Z969,(R Z2220 u123 123),Z3204,Z4040⟩⟩,⟨⟨Z247,Z1402,(R u121 Z2523 121),Z3575⟩,⟨Z540,Z1723,Z2753,Z3787⟩,⟨(R (R Z809 u96 96) u112 112),(R u56 Z2023 56),(R u57 Z2951 57),Z3938⟩,⟨Z1023,(R u124 Z2259 124),Z3239,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4105 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1172 71),(R u48 Z2340 48),Z3333⟩,⟨(R u7 Z339 7),(R (R Z1550 u86 86) u96 96),(R Z2591 u122 122),Z3653⟩,⟨Z599,Z1819,Z2806,Z3854⟩,⟨(R u90 Z892 90),Z2135,(R u57 Z3116 57),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1277 121),(R u48 Z2389 48),Z3415⟩,⟨Z410,Z1572,(R Z2646 u123 123),Z3716⟩,⟨(R Z701 u74 74),(R u101 Z1892 101),(R (R u56 Z2880 56) u64 64),Z3885⟩,⟨Z938,Z2170,(R Z3179 u64 64),Z3989⟩⟩,⟨⟨Z155,Z1366,(R (R u48 Z2459 48) u64 64),Z3503⟩,⟨Z512,(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R Z2696 u100 100) u120 120),Z3761⟩,⟨(R u71 Z751 71),(R u101 Z1938 101),(R u57 Z2925 57),Z3918⟩,⟨(R Z992 u24 24),(R u48 Z2224 48),(R Z3209 u122 122),Z4045⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z1469,Z2537,Z3589⟩,⟨Z547,Z1729,Z2758,Z3818⟩,⟨(R u1 Z823 1),(R u56 Z2030 56),(R u57 Z3011 57),Z3944⟩,⟨(R Z1049 u5 5),(R u37 Z2278 37),(R Z3259 u123 123),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4112 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1235,Z2362,Z3341⟩,⟨(R u71 Z361 71),(R u32 Z1556 32),Z2613,Z3660⟩,⟨(R (R Z621 u5 5) u14 14),Z1839,(R u56 Z2813 56),Z3873⟩,⟨(R u90 Z905 90),Z2140,(R u57 Z3124 57),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4138,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u90 (R Z1337 u74 74) 90) u92 92) u122 122),Z2408,Z3427⟩,⟨(R u65 Z431 65),Z1595,Z2651,Z3722⟩,⟨(R u7 Z710 7),(R u101 Z1899 101),(R (R u56 (R Z2885 u24 24) 56) u64 64),(R Z3897 u14 14)⟩,⟨Z947,Z2195,Z3183,Z3994⟩⟩,⟨⟨Z160,Z1384,(R u57 Z2490 57),Z3514⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),(R u37 Z2719 37),Z3773⟩,⟨(R u32 Z775 32),(R u37 (R u7 Z1962 7) 37),(R u57 Z2929 57),Z3923⟩,⟨Z997,(R u48 Z2230 48),Z3226,Z4052⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1496,Z2562,Z3614⟩,⟨Z569,Z1755,(R u56 (R u22 Z2766 22) 56),Z3825⟩,⟨(R u65 Z843 65),(R u57 Z2070 57),(R u57 Z3015 57),Z3949⟩,⟨(R (R u22 Z1097 22) u24 24),(R u37 Z2291 37),(R u124 Z3291 124),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1253 57),Z2374,Z3373⟩,⟨(R u71 Z369 71),(R u32 Z1560 32),Z2619,Z3666⟩,⟨Z632,Z1844,Z2832,Z3877⟩,⟨Z917,Z2144,(R u121 Z3138 121),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4145,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1341,(R u48 Z2437 48),Z3436⟩,⟨(R (R Z461 u14 14) u26 26),(R Z1603 u96 96),(R u56 Z2659 56),Z3741⟩,⟨(R u7 Z723 7),(R u37 Z1906 37),(R u57 Z2917 57),Z3905⟩,⟨Z958,Z2203,Z3188,Z4036⟩⟩,⟨⟨Z181,(R (R Z1392 u92 92) u123 123),(R u57 Z2503 57),Z3531⟩,⟨Z529,(R u101 (R u65 Z1698 65) 101),(R u101 Z2740 101),Z3780⟩,⟨Z785,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z3930⟩,⟨(R Z1018 u92 92),Z2238,(R Z3233 u64 64),Z4056⟩⟩,⟨⟨(R u71 Z327 71),(R u32 (R u22 Z1502 22) 32),Z2566,Z3618⟩,⟨Z579,(R Z1760 u100 100),(R u22 Z2771 22),Z3829⟩,⟨(R u65 Z851 65),(R u121 Z2096 121),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z3954⟩,⟨Z1129,(R u101 Z2311 101),Z3319,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4102,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1161 71),(R u48 Z2330 48),Z3327⟩,⟨(R u71 (R Z333 u69 69) 71),(R u90 Z1533 90),Z2586,Z3645⟩,⟨(R (R Z596 u74 74) u92 92),Z1791,(R (R Z2802 u86 86) u120 120),Z3835⟩,⟨(R u22 Z877 22),Z2124,(R u57 Z3110 57),(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4128,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 (R u90 Z1271 90) 121),(R u48 Z2385 48),Z3390⟩,⟨(R u1 Z396 1),Z1568,(R Z2642 u123 123),Z3710⟩,⟨Z692,(R u101 Z1889 101),(R u56 Z2860 56),Z3882⟩,⟨Z926,(R (R Z2167 u74 74) u122 122),(R u121 Z3150 121),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4160,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1363,(R u48 Z2453 48),Z3446⟩,⟨Z500,(R u32 (R Z1627 u24 24) 32),Z2677,Z3758⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),(R u57 Z2922 57),Z3914⟩,⟨Z970,(R Z2221 u123 123),(R Z3205 u122 122),Z4041⟩⟩,⟨⟨(R u22 Z259 22),(R u32 Z1411 32),(R u121 Z2525 121),Z3577⟩,⟨Z541,Z1724,(R u56 Z2754 56),Z3789⟩,⟨(R (R Z810 u96 96) u112 112),(R u56 (R u48 Z2025 48) 56),(R u57 Z2952 57),(R Z3939 u14 14)⟩,⟨(R u22 Z1025 22),(R u124 Z2265 124),Z3246,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4106 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1174 71),(R u48 Z2341 48),Z3335⟩,⟨(R u7 Z341 7),Z1553,(R Z2592 u122 122),Z3654⟩,⟨Z612,Z1822,(R u56 Z2807 56),Z3861⟩,⟨Z894,Z2136,(R u57 Z3117 57),(R (R Z3968 u14 14) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1279 121),(R u48 Z2392 48),Z3417⟩,⟨(R u65 Z424 65),Z1590,Z2647,Z3718⟩,⟨Z702,(R u101 Z1895 101),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3886⟩,⟨Z940,Z2191,(R Z3180 u64 64),Z3990⟩⟩,⟨⟨Z156,Z1367,(R (R u48 Z2460 48) u64 64),Z3509⟩,⟨Z514,(R (R u32 (R Z1631 u24 24) 32) u64 64),(R u37 Z2703 37),Z3762⟩,⟨Z758,(R u101 Z1939 101),(R u57 Z2926 57),Z3920⟩,⟨(R Z993 u24 24),Z2225,(R Z3210 u122 122),Z4048⟩⟩,⟨⟨(R u7 Z306 7),Z1470,Z2541,Z3591⟩,⟨Z548,Z1732,(R u22 Z2760 22),Z3820⟩,⟨(R u1 Z825 1),(R u56 (R u48 Z2031 48) 56),(R u57 Z3012 57),Z3946⟩,⟨(R (R Z1070 u69 69) u86 86),(R u37 Z2281 37),(R Z3260 u123 123),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4113 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1248 57),Z2365,Z3351⟩,⟨(R u71 Z362 71),(R u32 Z1557 32),Z2615,Z3661⟩,⟨(R (R Z623 u5 5) u14 14),Z1840,(R u56 Z2815 56),Z3874⟩,⟨Z906,Z2141,(R u121 Z3132 121),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4139,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R (R u90 (R Z1338 u74 74) 90) u92 92) u122 122),Z2420,Z3432⟩,⟨(R Z436 u74 74),Z1597,(R u56 Z2653 56),Z3724⟩,⟨(R u7 Z716 7),(R u101 Z1901 101),(R u57 Z2914 57),(R Z3898 u14 14)⟩,⟨Z948,Z2197,(R Z3184 u64 64),Z3997⟩⟩,⟨⟨Z161,(R (R Z1389 u92 92) u123 123),(R u57 Z2493 57),Z3515⟩,⟨Z523,(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z3775⟩,⟨(R u48 Z776 48),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z3924⟩,⟨Z999,Z2232,Z3229,(R Z4053 u100 100)⟩⟩,⟨⟨(R u71 Z319 71),Z1498,Z2563,Z3615⟩,⟨Z570,Z1756,(R u56 Z2767 56),Z3826⟩,⟨(R u65 Z845 65),(R u57 Z2074 57),(R u124 Z3095 124),Z3950⟩,⟨(R (R u22 Z1098 22) u24 24),Z2299,(R (R (R Z3314 u96 96) u112 112) u120 120),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4117,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1254 57),Z2375,Z3382⟩,⟨Z386,(R u32 Z1562 32),Z2623,Z3668⟩,⟨Z635,(R u37 Z1873 37),Z2843,Z3878⟩,⟨Z919,Z2145,(R u121 Z3142 121),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4146,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1349,(R u48 Z2439 48),Z3437⟩,⟨(R (R Z465 u14 14) u26 26),(R Z1604 u96 96),(R u56 Z2660 56),Z3752⟩,⟨(R u71 Z736 71),(R u37 Z1907 37),(R u57 Z2918 57),Z3906⟩,⟨Z961,Z2205,Z3198,Z4037⟩⟩,⟨⟨Z184,(R Z1393 u123 123),Z2511,Z3534⟩,⟨Z531,(R u101 (R u65 Z1703 65) 101),(R u101 Z2742 101),Z3782⟩,⟨Z795,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z3935⟩,⟨(R Z1020 u92 92),(R u48 Z2241 48),(R Z3234 u64 64),Z4057⟩⟩,⟨⟨(R u71 Z328 71),(R u32 Z1504 32),Z2567,Z3619⟩,⟨Z581,(R Z1761 u100 100),(R u22 Z2772 22),Z3830⟩,⟨Z864,(R u121 Z2100 121),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z3955⟩,⟨(R u7 Z1145 7),(R u101 Z2316 101),Z3321,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4103 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1163 71),(R u48 Z2332 48),Z3328⟩,⟨Z334,Z1536,(R Z2588 u122 122),Z3651⟩,⟨(R Z597 u92 92),(R Z1813 u100 100),(R (R Z2803 u86 86) u120 120),Z3837⟩,⟨Z880,Z2126,(R u57 Z3111 57),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4129,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1274 121),(R u48 Z2386 48),Z3395⟩,⟨(R u1 Z398 1),Z1569,(R Z2644 u123 123),Z3712⟩,⟨Z694,(R u101 Z1890 101),(R u56 Z2862 56),Z3883⟩,⟨Z932,(R (R Z2168 u74 74) u122 122),Z3155,(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4161,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1364,(R (R u48 Z2456 48) u64 64),Z3449⟩,⟨Z503,(R (R u32 (R Z1628 u24 24) 32) u64 64),(R u124 Z2682 124),Z3759⟩,⟨(R u71 Z748 71),(R u101 Z1936 101),(R u57 Z2923 57),(R Z3915 u100 100)⟩,⟨Z974,(R Z2222 u123 123),(R Z3206 u122 122),Z4042⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1447,(R u121 Z2529 121),Z3578⟩,⟨Z545,Z1726,(R u56 Z2755 56),Z3791⟩,⟨(R u1 Z814 1),(R u56 (R u48 Z2028 48) 56),(R u57 Z2954 57),Z3940⟩,⟨(R u22 Z1028 22),(R (R Z2271 u100 100) u112 112),Z3247,(R Z4079 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4108 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1175 71),(R u48 Z2343 48),Z3337⟩,⟨(R u7 Z343 7),(R u32 Z1554 32),Z2594,Z3656⟩,⟨Z618,Z1831,(R u56 Z2808 56),Z3866⟩,⟨(R u90 Z899 90),Z2138,(R u57 Z3118 57),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1280 121),Z2394,Z3424⟩,⟨(R u65 Z428 65),Z1592,(R u56 Z2648 56),Z3719⟩,⟨(R Z703 u74 74),(R u101 Z1896 101),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3895⟩,⟨Z943,Z2193,(R Z3181 u64 64),Z3991⟩⟩,⟨⟨Z158,Z1378,(R (R u48 Z2461 48) u64 64),Z3510⟩,⟨Z515,(R (R u32 (R Z1632 u24 24) 32) u64 64),(R u37 Z2710 37),Z3763⟩,⟨(R u48 Z765 48),Z1957,(R u57 Z2927 57),Z3921⟩,⟨(R Z995 u24 24),Z2227,Z3211,Z4049⟩⟩,⟨⟨(R u7 Z315 7),Z1473,Z2551,Z3596⟩,⟨Z551,Z1734,(R u56 Z2764 56),Z3821⟩,⟨(R u1 Z830 1),Z2064,(R u57 Z3013 57),Z3947⟩,⟨(R (R Z1072 u69 69) u86 86),(R u37 Z2284 37),(R Z3262 u123 123),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4114,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1250 57),Z2372,Z3359⟩,⟨(R u71 Z365 71),(R u32 Z1558 32),Z2616,Z3663⟩,⟨Z626,Z1842,Z2817,Z3875⟩,⟨(R u90 Z910 90),Z2142,(R u121 Z3136 121),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R (R u90 (R Z1339 u74 74) 90) u122 122),(R Z2430 u112 112),Z3433⟩,⟨Z444,Z1598,(R u56 Z2654 56),Z3733⟩,⟨(R u7 Z720 7),(R u101 (R Z1904 u69 69) 101),(R u57 Z2915 57),Z3899⟩,⟨Z950,Z2198,Z3186,Z3998⟩⟩,⟨⟨Z162,(R (R Z1390 u92 92) u123 123),(R u57 Z2497 57),Z3519⟩,⟨Z525,(R u37 (R u1 Z1678 1) 37),(R u101 Z2732 101),Z3776⟩,⟨(R u48 (R u32 Z777 32) 48),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z3927⟩,⟨Z1000,(R u48 Z2234 48),Z3231,Z4054⟩⟩,⟨⟨(R u71 Z320 71),Z1499,Z2564,Z3616⟩,⟨Z571,Z1757,(R u56 (R u22 Z2768 22) 56),Z3827⟩,⟨(R u65 Z847 65),(R u57 Z2076 57),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3951⟩,⟨(R (R u22 Z1100 22) u24 24),(R u101 Z2304 101),Z3317,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 (R u90 Z1265 90) 121),(R Z2377 u112 112),Z3384⟩,⟨Z387,(R u32 Z1563 32),Z2624,Z3670⟩,⟨(R Z651 u69 69),(R u37 Z1879 37),Z2850,Z3879⟩,⟨Z921,Z2154,(R u121 Z3143 121),Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1352,(R u48 Z2446 48),Z3439⟩,⟨Z493,(R u32 Z1607 32),Z2663,Z3754⟩,⟨(R u71 Z739 71),(R u37 Z1908 37),(R u57 Z2919 57),Z3907⟩,⟨Z964,(R Z2217 u123 123),Z3199,(R Z4038 u100 100)⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1399 32),(R u121 Z2516 121),Z3572⟩,⟨Z535,(R u101 (R u65 Z1704 65) 101),(R u101 Z2745 101),Z3784⟩,⟨(R (R Z807 u96 96) u112 112),(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),Z3936⟩,⟨(R Z1021 u92 92),(R u124 Z2252 124),(R Z3235 u64 64),Z4059⟩⟩,⟨⟨(R u71 Z330 71),(R u22 Z1509 22),Z2577,Z3620⟩,⟨(R (R Z593 u74 74) u92 92),Z1765,Z2784,Z3831⟩,⟨(R u22 Z865 22),(R u121 Z2102 121),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z3958⟩,⟨(R u7 Z1146 7),(R u101 Z2317 101),Z3322,Z4099⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487028 ok2487028)
