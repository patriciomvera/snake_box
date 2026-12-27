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
private def s2487028 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 16913031292) (lf 548883) (lf 548883)) (lf 7449468967) (lf 9224371956933029675162) (lf 3260675)) (node (lf 1695903) (lf 1024061) (lf 130307766132901) (lf 3178821)) (node (lf 972865490711134344) (lf 56630687899719) (lf 139104127590605) (lf 3539313)) (node (lf 55528088969251) (lf 14430134419) (lf 2056315) (lf 139648178307096))) (node (node (node (lf 2483134469) (lf 15302516836) (lf 2483134469) (lf 2483134469)) (lf 1532083) (lf 1826911) (lf 3244303)) (node (lf 1543675923) (lf 34638576148511) (lf 131407277777095) (lf 3375445)) (node (lf 103914654638235) (lf 876623) (lf 1076488969238724782) (lf 3359103)) (node (lf 30239724216359) (lf 990910679573217476) (lf 17114816699) (lf 102265856147496))) (node (node (node (lf 1122439) (lf 138553766936676) (lf 1122439) (lf 1122439)) (lf 34638307581975) (lf 6241853473) (lf 3195163)) (node (lf 30238247673875) (lf 4228325409) (lf 7047028777) (lf 3318163)) (node (lf 10671579287) (lf 5167947789) (lf 974947) (lf 12483354682)) (node (lf 8486285992611741450374) (lf 999917878962176150) (lf 141304224522429) (lf 12214460470))) (node (node (lf 756683911430455428) (lf 3825655833) (lf 15772459235) (lf 3408183)) (node (lf 118209782210711) (lf 1613893) (lf 9224444023324234498218) (lf 3408231)) (node (lf 88521290514576) (lf 5436448841) (lf 137454121795762) (lf 17046683655)) (node (lf 1044931881915941000) (lf 119311441764505) (lf 14093884494345342271550) (lf 126456320278586)))) (node (node (node (node (lf 1335429) (lf 1695816) (lf 1335429) (lf 1335429)) (lf 11745452199) (lf 68725718605909) (lf 3416479)) (node (lf 1140957193) (lf 16980091037) (lf 1062977070778040484) (lf 3375433)) (node (lf 118757994471560) (lf 1035941177349128326) (lf 138554371768524) (lf 3473779)) (node (lf 6778298373) (lf 64327672045637) (lf 8389615675) (lf 1278019))) (node (node (node (lf 4630814725) (lf 17046683727) (lf 4630814725) (lf 4630814725)) (lf 12282388643) (lf 8523604055) (lf 3358995)) (node (lf 3422740499) (lf 69823216672815) (lf 1071984270166769830) (lf 3539285)) (node (lf 990879889489084556) (lf 1794253) (lf 7315726417) (lf 3473791)) (node (lf 56628540203047) (lf 120960776315076) (lf 2072701) (lf 11274936360))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 93696104703966975552176150) (lf 1585318752055656480) (lf 3227943)) (node (lf 47832446984211) (lf 1441185969646010400) (lf 15638241449) (lf 3440993)) (node (lf 14966579351) (lf 15906480325) (lf 1007699) (lf 1105992)) (node (lf 10920724715757726105608) (lf 1777753) (lf 1153060609606779068) (lf 125356540198966))) (node (node (lf 86321394720901) (lf 34638576050203) (lf 15772442787) (lf 3522871)) (node (lf 1253401) (lf 46734143692805) (lf 893035) (lf 3539303)) (node (lf 2885984291) (lf 5436416017) (lf 8523800679) (lf 100065759117336)) (node (lf 7181131819) (lf 1794139) (lf 1153061709118554334) (lf 1597512)))) (node (node (node (node (lf 1335443) (lf 15435874376) (lf 1335443) (lf 1335443)) (lf 11879694480) (lf 139103053766869) (lf 3547567)) (node (lf 10035389081661512712200) (lf 4228341807) (lf 61029942616135) (lf 3490121)) (node (lf 1270046982769172498) (lf 57729259970569) (lf 8523735143) (lf 3219847)) (node (lf 11342749829) (lf 102762089264516544363790356) (lf 8255266875) (lf 1695900))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 12617924772) (lf 69825364418591) (lf 3227927)) (node (lf 12013756563) (lf 140200551866543) (lf 57731273498697) (lf 3473751)) (node (lf 990895282853224588) (lf 1794243) (lf 202317522337872) (lf 10201653272)) (node (lf 100616656707747) (lf 103367511405016791359471638) (lf 14020088513050138345532) (lf 125355600674856))) (node (node (lf 40133852274697) (lf 100617327796375) (lf 1859683) (lf 3457321)) (node (lf 84023517546408279781031942) (lf 565315) (lf 7449960491) (lf 3539297)) (node (lf 270367) (lf 1695823) (lf 679987) (lf 14228185172)) (node (lf 10920940896786378424328) (lf 5973401673) (lf 69827243663455) (lf 12482797626))) (node (node (lf 647215) (lf 9224227824150620029098) (lf 59930162274341) (lf 3350935)) (node (lf 31337759285257) (lf 97926681115943859833552900) (lf 7315693645) (lf 3285391)) (node (lf 11208532131) (lf 5839167571) (lf 7986798647) (lf 10201137176)) (node (lf 1053944579064422562) (lf 6241869851) (lf 1148555359906676926) (lf 14228676692)))) (node (node (node (node (lf 1089541) (lf 14228774996) (lf 1089541) (lf 1089541)) (lf 3691405331) (lf 121510330736797) (lf 3178765)) (node (lf 11879456905) (lf 4228309023) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 102814874558611) (lf 99135754527527676485877768) (lf 69826438291503) (lf 3441021)) (node (lf 1026913085091496068) (lf 102762974726248130400518164) (lf 16980599003) (lf 15436316774))) (node (node (node (lf 73735) (lf 126458199326806) (lf 73735) (lf 73735)) (lf 1540260) (lf 1144036915530023070) (lf 3424537)) (node (lf 46730922074117) (lf 860289795624386718) (lf 57731273269289) (lf 3490139)) (node (lf 4228112407) (lf 1679437) (lf 958563) (lf 11275395112)) (node (lf 127005875314855) (lf 122610110881991) (lf 141304224768221) (lf 102266795671606))) (node (node (lf 79791760605864921497911300) (lf 100617260679318) (lf 7181492323) (lf 3391789)) (node (lf 118208171548823) (lf 1614019) (lf 16040943843) (lf 3424613)) (node (lf 270353) (lf 909391) (lf 2056371) (lf 15301927012)) (node (lf 128104447402121) (lf 5973385241) (lf 14093884496544902529118) (lf 13893058618))) (node (node (lf 1433745) (lf 1548349) (lf 107598678058756990325784612) (lf 3473729)) (node (lf 84628054252200188107194376) (lf 125908377182341) (lf 68726792429645) (lf 3441009)) (node (lf 11476983971) (lf 14430150867) (lf 2097384) (lf 117657945423896)) (node (lf 1351139265865875468) (lf 16846135515) (lf 3187075) (lf 15302418532))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 1810525) (lf 3285391)) (node (lf 1695919) (lf 12685107357) (lf 128108474179749) (lf 3227973)) (node (lf 118757994471574) (lf 98531217785703672605851654) (lf 138554371817700) (lf 3359091)) (node (lf 2751766533) (lf 1744981) (lf 8523849851) (lf 11275567144))) (node (node (node (lf 4630618117) (lf 15436734566) (lf 4630618117) (lf 4630618117)) (lf 1466531) (lf 6376087639) (lf 3260687)) (node (lf 1812111379) (lf 69823216705591) (lf 1071984270166999238) (lf 3391829)) (node (lf 121508719730843) (lf 12175328519692063703106) (lf 1144045712696787118) (lf 3383707)) (node (lf 56628003282983) (lf 120960776315090) (lf 16846250171) (lf 11274838056))) (node (node (node (lf 1237127) (lf 139653278580836) (lf 1237127) (lf 1237127)) (lf 93694038668630720082395158) (lf 6241787937) (lf 3244315)) (node (lf 30238650343447) (lf 4094107681) (lf 15638257893) (lf 3342687)) (node (lf 12819095707) (lf 7315628109) (lf 974931) (lf 1105987)) (node (lf 8486322024707295297670) (lf 972895731106496662) (lf 139104127525053) (lf 13893025846))) (node (node (lf 1155085) (lf 31339772715033) (lf 15369789603) (lf 3424567)) (node (lf 6715326495144419672198) (lf 46734412161093) (lf 1941613) (lf 3424615)) (node (lf 88521290481808) (lf 5436448841) (lf 8389566565) (lf 17046757502)) (node (lf 1400875) (lf 14564384921) (lf 141304358985967) (lf 138550948364346)))) (node (node (node (node (lf 1597573) (lf 14227767368) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 6241820749) (lf 3449251)) (node (lf 2214731785) (lf 138551150198940) (lf 1044961022799544484) (lf 3408201)) (node (lf 1269787) (lf 44535120453701) (lf 1957999) (lf 3252619)) (node (lf 11342749859) (lf 51132995510293) (lf 8523833451) (lf 1597596))) (node (node (node (lf 11074084997) (lf 17047347326) (lf 11074084997) (lf 11074084997)) (lf 12282388627) (lf 6376054815) (lf 3227925)) (node (lf 82814444134824463330082835) (lf 69823216672799) (lf 1071983720075411622) (lf 3359063)) (node (lf 990895282853224602) (lf 1925325) (lf 1657385143260479568) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 1761367) (lf 14020088513050675347548) (lf 13892911144))) (node (node (lf 22541666164741) (lf 93696104730989123407757334) (lf 1585318752055590944) (lf 3260711)) (node (lf 47832447049751) (lf 175926021685280) (lf 128108541542568) (lf 3473761)) (node (lf 14966841503) (lf 13758931085) (lf 1007667) (lf 1695751)) (node (lf 10920940896786378440740) (lf 5973401685) (lf 1139548160517701820) (lf 126456051843126))) (node (node (lf 112159850864772) (lf 94905178124558541550665770) (lf 8634112179769926238370) (lf 3359035)) (node (lf 18143619768341) (lf 55531042086981) (lf 68726792478821) (lf 3162479)) (node (lf 2886000675) (lf 5436416017) (lf 8523800663) (lf 102264782405656)) (node (lf 10994736881380318601250) (lf 6376104027) (lf 1153061709118554302) (lf 1695811)))) (node (node (node (node (lf 1597587) (lf 16912449608) (lf 1597587) (lf 1597587)) (lf 1466419) (lf 121510733455517) (lf 3383707)) (node (lf 9731940489) (lf 4228341791) (lf 61029808136231) (lf 3539273)) (node (lf 1270064574955216914) (lf 99135754527527676485877828) (lf 7449927727) (lf 3375485)) (node (lf 15369314469) (lf 102762974726248130400632852) (lf 8255135803) (lf 14228357204))) (node (node (node (lf 13221798021) (lf 138552693194836) (lf 13221798021) (lf 13221798021)) (lf 1540274) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 14161240211) (lf 140200551866527) (lf 57731273498665) (lf 3490135)) (node (lf 2214846487) (lf 1925315) (lf 202317388120144) (lf 1277959)) (node (lf 127004935774371) (lf 103367511432038939215052822) (lf 114852565098911132447113276) (lf 126455112319016))) (node (node (lf 40134926016521) (lf 105015642742935) (lf 6913040483) (lf 3506473)) (node (lf 100615582834835) (lf 581699) (lf 7181459499) (lf 3309923)) (node (lf 2214797329) (lf 663631) (lf 111830139851395718072385586) (lf 14362001415)) (node (lf 97318121824421) (lf 5973401625) (lf 69827243663423) (lf 13087752250))) (node (node (lf 9961593105864873607174) (lf 9224227824150620029082) (lf 107598678076773038304280644) (lf 3375425)) (node (lf 84628054252200188107210772) (lf 125908377247941) (lf 893029) (lf 3342703)) (node (lf 11476967587) (lf 6107603027) (lf 7986667575) (lf 10201194520)) (node (lf 1351112876378849292) (lf 6376087579) (lf 17249067261) (lf 14362001475)))) (node (node (node (node (lf 872488965) (lf 14362001487) (lf 872488965) (lf 872488965)) (lf 3959840803) (lf 139103053717661) (lf 3195149)) (node (lf 14027071633) (lf 8523341879) (lf 108203214782563847118569510) (lf 3260747)) (node (lf 120407060603027) (lf 99135754527527676485861384) (lf 110621361574202983892762670) (lf 3473789)) (node (lf 1368103) (lf 121510599237843) (lf 16980598971) (lf 16912711804))) (node (node (node (lf 188423) (lf 138552827412566) (lf 188423) (lf 188423)) (lf 1499191) (lf 6376104017) (lf 3473689)) (node (lf 1243006692703223812) (lf 1144019321196232862) (lf 7047258185) (lf 3539291)) (node (lf 6375596055) (lf 5436448837) (lf 958547) (lf 12214255623)) (node (lf 127005875298467) (lf 122610110881943) (lf 141304224768189) (lf 12214362166))) (node (node (lf 92919001325701) (lf 104465886920854) (lf 6913024035) (lf 3457325)) (node (lf 118209782161559) (lf 1630403) (lf 16846282987) (lf 3457381)) (node (lf 88521357631641) (lf 1695943) (lf 1859795) (lf 15436144742)) (node (lf 1044931881915957412) (lf 48933972287513) (lf 14093884496544902529086) (lf 116560715481146))) (node (node (lf 1302663) (lf 499771) (lf 107598678076771388835266596) (lf 3506497)) (node (lf 119307817394327) (lf 954875284410613892) (lf 8389501029) (lf 3457393)) (node (lf 12013854883) (lf 14698586323) (lf 2097368) (lf 125354526933016)) (node (lf 1433647) (lf 14832853147) (lf 3195139) (lf 15435874371))))) (node (node (node (node (node (lf 1106053) (lf 17047249022) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 6241869909) (lf 3326211)) (node (lf 927837191354318982) (lf 16980091067) (lf 130307497435301) (lf 3227975)) (node (lf 118757524684936) (lf 98531217821735768159698950) (lf 130307833233612) (lf 3391859)) (node (lf 6778331173) (lf 51132995624981) (lf 8389615723) (lf 12215091254))) (node (node (node (lf 2483200005) (lf 16912449615) (lf 2483200005) (lf 2483200005)) (lf 1466515) (lf 8523604059) (lf 3326223)) (node (lf 5570207763) (lf 69823216705583) (lf 1071984270166999206) (lf 3424597)) (node (lf 103914654638221) (lf 1695949) (lf 7449976937) (lf 3408255)) (node (lf 56628540153895) (lf 118761551708356) (lf 16846119099) (lf 13087604776))) (node (node (node (lf 1368199) (lf 138553901154406) (lf 1368199) (lf 1368199)) (lf 93696104730989123407855654) (lf 5973352481) (lf 3277083)) (node (lf 47830836387863) (lf 1441185969646010400) (lf 128108608659625) (lf 3375457)) (node (lf 14966579355) (lf 14027432133) (lf 974899) (lf 1597575)) (node (lf 1384489) (lf 999917878962077846) (lf 1153060609606910172) (lf 116560447045686))) (node (node (lf 1140957189) (lf 3825541145) (lf 15772475619) (lf 3473719)) (node (lf 7895918115861830975622) (lf 55530505183301) (lf 7315742821) (lf 3457383)) (node (lf 88521156264080) (lf 663629) (lf 8389566549) (lf 10470227992)) (node (lf 3959808043) (lf 14564368537) (lf 141304358887615) (lf 139650460008506)))) (node (node (node (node (lf 1204359) (lf 14362001480) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 8389369941) (lf 3482023)) (node (lf 5435957257) (lf 1564735) (lf 1062975421309026468) (lf 3424585)) (node (lf 50029859659795) (lf 40136939708425) (lf 7449960551) (lf 3449251)) (node (lf 125905424130211) (lf 64327672045589) (lf 8523833435) (lf 1278024))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 12550824099) (lf 8523603999) (lf 3277077)) (node (lf 10403111059) (lf 105015911309487) (lf 1908841) (lf 3408215)) (node (lf 8117414157133615939724) (lf 1794255) (lf 202317522370664) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 103367511432038939215151174) (lf 14020088513050675347516) (lf 116559507521576))) (node (node (lf 40133852209157) (lf 93696104730988573316399126) (lf 1585318751787155488) (lf 3408169)) (node (lf 84022336846697872777953286) (lf 175926021652512) (lf 7449976939) (lf 3490145)) (node (lf 1318945) (lf 15906611405) (lf 811091) (lf 1695879)) (node (lf 10920940888539839889416) (lf 48934106603593) (lf 1153060608667254972) (lf 138550679928886))) (node (node (lf 647185) (lf 94905178124558541550665754) (lf 1876069) (lf 3391803)) (node (lf 13745439023113) (lf 55531042021381) (lf 7315742821) (lf 3211631)) (node (lf 3422871587) (lf 663569) (lf 8523800631) (lf 10201096216)) (node (lf 102266259726498) (lf 6241869907) (lf 1153061709118423230) (lf 1695939)))) (node (node (node (node (lf 1597603) (lf 17046683720) (lf 1597603) (lf 1597603)) (lf 3959873587) (lf 139103053766813) (lf 3178761)) (node (lf 10805715085) (lf 8523341883) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 1270064576834289691) (lf 99135164195684672269221896) (lf 8523735087) (lf 3391869)) (node (lf 125905424130181) (lf 102762974708232082422267924) (lf 17114833147) (lf 14362574934))) (node (node (node (lf 882795696314450053) (lf 139652204838996) (lf 882795696314450053) (lf 882795696314450053)) (lf 1458340) (lf 140202699612375) (lf 3375385)) (node (lf 945853788618670227) (lf 140200551833775) (lf 7047274569) (lf 3539287)) (node (lf 2080595991) (lf 1925339) (lf 974965) (lf 1278087)) (node (lf 100617059377319) (lf 122610110882003) (lf 14020088509751603462204) (lf 138549740404776))) (node (node (lf 40134926082057) (lf 104465887019174) (lf 7181475939) (lf 3522857)) (node (lf 118207768879251) (lf 680003) (lf 16040960235) (lf 3375461)) (node (lf 2214797329) (lf 647239) (lf 2056419) (lf 14362402902)) (node (lf 92919941079177) (lf 48934106505241) (lf 69826975227967) (lf 12482838586))) (node (node (lf 1187975) (lf 9224218816401005428890) (lf 107598678076773038304280612) (lf 3408193)) (node (lf 84628054252196339615170568) (lf 117111747289221) (lf 8389501005) (lf 3375473)) (node (lf 12013838499) (lf 5704933395) (lf 17248887001) (lf 13892780056)) (node (lf 1351139265865924644) (lf 104576584825608357357961242) (lf 17249059068) (lf 14362894422)))) (node (node (node (node (lf 2483101701) (lf 14362992726) (lf 2483101701) (lf 2483101701)) (lf 3959840787) (lf 139103053652125) (lf 3162383)) (node (lf 7674638256168252833928) (lf 8523341871) (lf 128108608643271) (lf 3293515)) (node (lf 120409073885339) (lf 647245) (lf 140203773485287) (lf 3506557)) (node (lf 30239321546787) (lf 119311307530437) (lf 17114816747) (lf 17046929534))) (node (node (node (lf 319495) (lf 139652339056726) (lf 319495) (lf 319495)) (lf 31339772698647) (lf 6376103969) (lf 3490073)) (node (lf 1243039678052057092) (lf 1144019320927797406) (lf 7047258153) (lf 3211615)) (node (lf 10805829783) (lf 6241787981) (lf 958515) (lf 12214919222)) (node (lf 127005875364007) (lf 119311441649815) (lf 141304224653533) (lf 13087719478))) (node (node (lf 92919001391241) (lf 855784546461073558) (lf 106993846205060452603936802) (lf 3522861)) (node (lf 100615985488019) (lf 1728707) (lf 16040943787) (lf 3506533)) (node (lf 88521223381137) (lf 1827023) (lf 1859763) (lf 16912449543)) (node (lf 1044928033423917192) (lf 5973286937) (lf 14093884496544902398014) (lf 117660227125306))) (node (node (lf 1433735) (lf 8389107771) (lf 107598678076773038304034852) (lf 3522881)) (node (lf 119307280507017) (lf 1026932878448541828) (lf 7315693645) (lf 3482023)) (node (lf 1351717) (lf 14295916691) (lf 1900760) (lf 126454038577176)) (node (lf 7449468971) (lf 16846151899) (lf 3227907) (lf 15436636262))))) (node (node (node (node (node (lf 1204357) (lf 647240) (lf 1204357) (lf 1204357)) (lf 12819243183) (lf 8389369947) (lf 3350935)) (node (lf 1187857) (lf 139100906021021) (lf 1062977070778040516) (lf 3342663)) (node (lf 972865490711134344) (lf 963883583311200390) (lf 138554371817676) (lf 3424627)) (node (lf 55528088969221) (lf 46734814781461) (lf 8389615707) (lf 12483526714))) (node (node (node (lf 4630683653) (lf 16913129596) (lf 4630683653) (lf 4630683653)) (lf 12550856883) (lf 6376087583) (lf 3457297)) (node (lf 1812127763) (lf 69823216705567) (lf 1044962122311188646) (lf 3473749)) (node (lf 121508719763613) (lf 1679555) (lf 7449976913) (lf 3441023)) (node (lf 56628540137507) (lf 120960574963908) (lf 9372081034554964132026) (lf 11274879016))) (node (node (node (lf 1630343) (lf 139653412798566) (lf 1630343) (lf 1630343)) (lf 93696104730989123407855638) (lf 1585318752055656528) (lf 3326235)) (node (lf 47832447000599) (lf 175926021685304) (lf 15638257833) (lf 3408225)) (node (lf 12819095703) (lf 14832738501) (lf 1007715) (lf 589831)) (node (lf 57727112241189) (lf 999917328870719638) (lf 1153060609606910140) (lf 117659958689846))) (node (node (lf 1207006482650996740) (lf 1531963) (lf 15504007331) (lf 3506487)) (node (lf 7896026205551422750854) (lf 55531042054213) (lf 8389501035) (lf 3506535)) (node (lf 2617548835) (lf 663625) (lf 7852564565) (lf 92369177608216)) (node (lf 3959775267) (lf 119311374647448) (lf 141304358756543) (lf 589891)))) (node (node (node (node (lf 1335431) (lf 15301640264) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 8389369933) (lf 3514795)) (node (lf 5436088337) (lf 4228341815) (lf 1892455) (lf 3457353)) (node (lf 50031738707987) (lf 44535120437257) (lf 8523735147) (lf 3187075)) (node (lf 15369281699) (lf 102762974726248130400632900) (lf 8523833403) (lf 1278031))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 12550824083) (lf 69825364451415) (lf 3211543)) (node (lf 14161207443) (lf 140200551866551) (lf 7047274597) (lf 3424599)) (node (lf 990895282651873420) (lf 1925327) (lf 202317522370640) (lf 10200743943)) (node (lf 88859811120685952352403462) (lf 103367511432038939215151126) (lf 14020088513050675216444) (lf 117659019165736))) (node (node (lf 22541666230281) (lf 105015642841255) (lf 1585317652275527712) (lf 3424553)) (node (lf 84023517438318590189256710) (lf 175925887434784) (lf 7315742763) (lf 3514795)) (node (lf 2214846489) (lf 8707854109071898083468) (lf 811059) (lf 14227767303)) (node (lf 10920940896786378440712) (lf 48934106603545) (lf 2089087) (lf 139650191573046))) (node (node (lf 647199) (lf 94905178124557991190806554) (lf 55531981545509) (lf 3522875)) (node (lf 18143619768329) (lf 97926090784102505085681668) (lf 8389501029) (lf 3244399)) (node (lf 6644129827) (lf 1728595) (lf 7986798679) (lf 13087473688)) (node (lf 128654538793122) (lf 8255152219) (lf 1153061708313116862) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 14227767375) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691405347) (lf 139103053717709) (lf 3326217)) (node (lf 10805715081) (lf 4228309039) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 87421711769747) (lf 99135754527523827993837576) (lf 69826438324327) (lf 3416479)) (node (lf 15369281669) (lf 102762974726246480931749908) (lf 16980599019) (lf 15302099044))) (node (node (node (lf 1105927) (lf 125358687682646) (lf 1105927) (lf 1105927)) (lf 12617924772) (lf 1004422578034032798) (lf 3408153)) (node (lf 46730922074131) (lf 140200551833759) (lf 7047274537) (lf 3359067)) (node (lf 6375596059) (lf 1053962173398220994) (lf 1007733) (lf 11274616839)) (node (lf 127005338443943) (lf 119311441748167) (lf 141304224768237) (lf 139649252048936))) (node (node (lf 79790579942186610048679940) (lf 104465887019158) (lf 6778806307) (lf 3195179)) (node (lf 100615985504407) (lf 811075) (lf 15906726115) (lf 3391845)) (node (lf 270361) (lf 778319) (lf 2056403) (lf 15301640199)) (node (lf 128104447402149) (lf 5973385289) (lf 69826438225983) (lf 12482895930))) (node (node (lf 1302673) (lf 9224227823600260169882) (lf 107598382910851810972958756) (lf 3440961)) (node (lf 84628054252200188107210760) (lf 125907840311429) (lf 1024109) (lf 3408241)) (node (lf 15235063971) (lf 6107619411) (lf 17181769944) (lf 116558433779736)) (node (lf 1351139265865924620) (lf 14967087323) (lf 3162371) (lf 15301640259)))) (node (node (node (node (lf 4630585349) (lf 15301640271) (lf 4630585349) (lf 4630585349)) (lf 1499315) (lf 995415378645057692) (lf 3211535)) (node (lf 1204243) (lf 8523341855) (lf 128108608643239) (lf 3342667)) (node (lf 981886983952621714) (lf 745551) (lf 140203773452463) (lf 3539325)) (node (lf 56627600613411) (lf 121510599237829) (lf 17114816731) (lf 100066832859176))) (node (node (node (lf 581639) (lf 126459138850916) (lf 581639) (lf 581639)) (lf 34638307680295) (lf 6241853521) (lf 3522841)) (node (lf 1237015) (lf 4228358201) (lf 57731139051561) (lf 3277151)) (node (lf 12819112095) (lf 7315529805) (lf 1007735) (lf 12482723847)) (node (lf 6715398561535624495238) (lf 999917878962176198) (lf 141304224653501) (lf 12214403126))) (node (node (lf 684626317392527492) (lf 3825655849) (lf 15504023779) (lf 3359031)) (node (lf 118209782145171) (lf 1859779) (lf 15772442795) (lf 3359079)) (node (lf 88521290514584) (lf 1958095) (lf 1728691) (lf 16912539772)) (node (lf 1044931881915957384) (lf 14564384981) (lf 14093884496544365527102) (lf 125356808634426))) (node (node (lf 1433759) (lf 8389107771) (lf 125909316706469) (lf 3547567)) (node (lf 87971199107208) (lf 1630279) (lf 139104127639781) (lf 3506545)) (node (lf 2751766563) (lf 14698602707) (lf 17181769944) (lf 138548666662936)) (node (lf 4228243495) (lf 14967070875) (lf 3252619) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa641d78551048d 0x125a425c0cb0856 0xe62426c1a90a26 0x9121c8c3910a76) (w 0x69412f84970a9e 0x1f6c173838e8733 0xcda427c7d50fbe 0x16b2428c59d0b3e)) (q (w 0x1c2c34c48538b12 0x215600183230bfa 0x215e03b80790571 0x19f242cc7170d45) (w 0x1bf436d485b8c22 0x17f62ff85fc90bb 0x1c4430f45ff8006 0x217e00180730bf6))) (q (q (w 0x11aa430c70d0ced 0x440cc417782ee 0x1c8c32f4863800e 0x914433c67310cb) (w 0x15c412f81a5058a 0x21ae39186de90d3 0x15ea436c28f0fa9 0x1c5c38a486f87ca)) (q (w 0x16bc439c67510e3 0x1c5c33a48758592 0x21e643982c890ef 0x203243ac15710e9) (w 0xde41e3487b87c6 0x1cc303862490fb 0x1852312c6870c0f 0x1cc02c861d0e1e)))) (q (q (q (w 0x1856381855280b3 0xefa343c7230e25 0x21f4406470386f2 0x19ca43ec0bf018e) (w 0x55c166487f8e46 0x220e0d284969103 0x197c30986731101 0x9e427185c69103)) (q (w 0x14e429a8882910b 0x17b414688809107 0x221e25685789103 0x21f4444c5671015) (w 0x15e426184a1101e 0x2222250c1a51022 0x13242bd880f07be 0x203425087a70af2))) (q (q (w 0x22041238245018e 0x14d42f6828d0bd2 0xdec2b044a18a7a 0x220638686ae90fb) (w 0x222e1d788898e4e 0x148c107820d04a9 0x156440485e309b6 0x223e1ef857c911b)) (q (w 0x1fa444684a3060e 0x15542bc87491012 0x22462dd8232911b 0x223440585651026) (w 0x148a446c5590af2 0x129c2548465041e 0x224e10f81b904aa 0x1c9c44ac70d0cc5))))) (q (q (q (q (w 0x31c2ee8247112f 0x1efc44cc2610536 0x203418384291126 0x15f41f283df0ee2) (w 0x12f425787a71022 0x204c40585f3102a 0x20243f485630ace 0x14f429b85350e92)) (q (w 0x16fc11c489b895a 0x8340df489d8912 0xe0418384a70946 0x65c00b82250ac2) (w 0x117c44e8193031e 0x227e3a488090fd2 0x2274450c55d0469 0x12dc3d381931147))) (q (q (w 0x8ec256889f1022 0x172a44fc89b101e 0x117c25248a58836 0x66c0d2850b1022) (w 0x197c39082450bb6 0x229e29e85370a6a 0x5a454c6110e59 0x229a455c18f032e)) (q (w 0x1292453c2cd10fe 0x2032456c45f098a 0x2fc06384210782 0x14d414d82470bba) (w 0x1c8432f853d0a6e 0xb842798476915f 0x16e411883a102fa 0xefc24e85610b76)))) (q (q (q (w 0x14e42108429101a 0x17cc40a85671016 0x127610f857d1136 0x127c2dcc59b0ac1) (w 0xa3414a82550faa 0x1efc10f849d0bba 0x14d42be84cb115e 0x9942f988150a6e)) (q (w 0x184c390880f0f4e 0x19d430486d70ce6 0x16ee10f8256893f 0xa3414d80bf0f7e) (w 0x203421485dd075e 0x1c8424f83c907be 0x14d433986130d56 0x159c405853b0a6e))) (q (q (w 0x127e40785f3102a 0x1efc458c21f0465 0xb3c16682790536 0x20543d38265093e) (w 0x11aa24fc1570be6 0xa14138856109be 0x1f540dc81b10b36 0x1fa4146829504aa)) (q (w 0x1c3439348b3843e 0x125c2ed88b58dc6 0x66c0dc88110a22 0x22de29c85370a6a) (w 0x204440683df0939 0x176c2ee85110852 0x184c30487210dae 0x9e416586730cea)))))) (q (q (q (q (q (w 0x14d410f88b30466 0x20542b3880b0a6e 0x127c40781570be6 0xf7c063880c893b) (w 0x14d432f88af048e 0x127e130829b0a7a 0x127c30986730599 0x12743df829b04c2)) (q (w 0x20542b3880b02ae 0x8e224ec80f0be6 0x170420b82fd0066 0x127e1f283a3074a) (w 0x1fa424f849d0ee1 0x127640785671016 0x14f429b85351131 0x226613282cc893f))) (q (q (w 0x2fc12c88b70f4e 0x182c33986af075e 0x177439087270c26 0x1efc29d85370a6a) (w 0x50413948af893e 0x95c3ea80e5050a 0x1efc457828d052a 0x3a40ab83d3093e)) (q (w 0x22be40684290e92 0x1b54459c7230e41 0x13cc14a84770bba 0x5f41d487d505c2) (w 0x8cc11a85c1050a 0x10a4457877107ca 0xde41be889b101a 0x205424e85570abe)))) (q (q (q (w 0x203c2b3880b0be6 0x127629c85370a6a 0x1e3244dc55f0465 0x226e44d88af8512) (w 0x1f5405a810b04d9 0x8d413c82851156 0x14dc3a487e90466 0x89445548b78a7a)) (q (w 0x170445cc2330472 0xe6245dc3e50746 0x132440887a70a22 0x22ac44f889d0986) (w 0x157410f82250f7e 0x14d43a487e90ab2 0x22dc3718663093a 0x202c1e583af017e))) (q (q (w 0x14ec3a487e91176 0x1c94304866d093a 0x1774393860b0d5e 0x226c29b85350852) (w 0x1844334489f901a 0xf0c06d87be916f 0x198c371889b0732 0x14442ed87270c16)) (q (w 0x132418488110f4e 0xf8c2be84ad0986 0x14d43a488090fd2 0x198e44f849d0a6e) (w 0x198c44dc5f31029 0x88443687be8cc7 0x34c12b486d843e 0x22ac3ea828f0f7e))))) (q (q (q (q (w 0x1fa41198235050a 0x1274436828d0e92 0x1c3437146638cc6 0x19f445485dc8dc7) (w 0x21fe43f87208cfb 0x204428885db059a 0x227e29b85350986 0x1f54454c2850465)) (q (w 0x87c45448bb852a 0x22fe43f85da917b 0x117c40885110596 0x14d4118889d04f2) (w 0x198c3b881570a6e 0x1582460c49d1176 0x203422f8381111a 0x177428884291022))) (q (q (w 0x19cc30987210bb6 0x1e9c132827b058e 0x1f5446081931156 0x1fa410f88bb117a) (w 0x127429b85350e92 0x229a461c6630ee2 0x157446048a78536 0x229c3d38193113a)) (q (w 0x127446187bf04c2 0x2276331877102ae 0x227a453c86d1175 0x13240ab87a704ca) (w 0x229c3318771113a 0x8ca24ec89b093a 0x15d41d24663844a 0x88c00b82f90916)))) (q (q (q (w 0x226e2ae855f044a 0x1bda44ec8b30de9 0x226c11a489f90e2 0x158c40785651016) (w 0x1fa43a4849d1026 0x229e1bc83c29137 0x55c3048675059d 0x16c43b8871504ca)) (q (w 0xe9c1d2840307ca 0x1d24455837d0a6e 0xa042b2880b0fd2 0x226c27b81930f4e) (w 0x12744098563101e 0xbcc42885608c13 0x894404860908fe 0x203c44d88ab06fa))) (q (q (w 0x202c3f487490ac6 0x182624e88130aca 0x176424884930395 0x1aac390864f075a) (w 0x2234309860b1022 0xb3c3df86730cee 0x14dc29a8157093e 0x64c3d3817d0a76)) (q (w 0x22ac33182790792 0x1d242b1880f1136 0xf7c40684290fd2 0x127440985651016) (w 0x1b1a248c609102a 0x1c5638a87218e2e 0x12442be48518892 0x22361f2857c8923))))))) (q (q (q (q (q (q (w 0x22343b882650921 0x64c3d385651016 0x204c2b1880f1136 0x120c1d24491893a) (w 0x1b32460c5751177 0x230e33d86cd8d9e 0x9940ab82cf0892 0x198c40682790852)) (q (w 0xe9420183c907be 0x1dc42b0847f074e 0x182440a888d0922 0x230411281930f4e) (w 0x1fa43a488ab06fa 0x203c2b2880b1136 0x124624e88130ac6 0x16c424ec873059d))) (q (q (w 0x99420184f702ae 0x21bc2418771074e 0x203c24885370af2 0x203c0c987a70ac6) (w 0x89411a837d0ac6 0x15e2241c66304f2 0x22bc40946098986 0x120e33184831137)) (q (w 0x17222bfc8bb0afd 0xe7424548bb8836 0x216c16748c58ab6 0x203c2b1889a918f) (w 0x120c3a487e91156 0x19cc1644483846a 0x31c123865f0c26 0xf7c3b8880d02ae)))) (q (q (q (w 0x120c436857b10de 0x9e4248853d0a6a 0x226e43787708c27 0x184e248861304c2) (w 0x95412c814701c9 0x1efc10f84829157 0x1c4434b44838c26 0x184e03983230c3e)) (q (w 0x18d2464c5130a1a 0x1bd232fc65f0e46 0x12442bd48cb8e46 0xf2421483ae919b) (w 0x199c30786b3119a 0x31c130829b048e 0x183e29e853b0a6a 0x19a41d786110d69))) (q (q (w 0x21b425082470842 0x15ec1e482330ab2 0x14d4130860f102a 0x31c248853d0a76) (w 0x120e24188b10f7e 0x226a250c3df0af5 0x1244250880d0906 0x1d243f488b88907)) (q (w 0x120c4058567101e 0x183e45986c48923 0xb2a334c28f10d1 0x22bc248486990fe) (w 0x120c40585651026 0x124645f82c68907 0x5a325c6f10c95 0x1b623e9c7d30e82))))) (q (q (q (q (w 0xdf405a46d98e1a 0x1d4440c808490db 0x22e60c9880e9137 0x195a3f8c7f1002d) (w 0x21dc36b46578e22 0x1a8e39086a290ef 0x19d432cc7170cb1 0x190638886408e43)) (q (w 0x182c364462f8c5e 0x22fe1bd83a28c17 0x8c2466c2230461 0x1c5c36b48cf8316) (w 0x11f4468c6f70daf 0x1bf432d48d38a66 0x4fc042465b8e36 0x1b6c37e86a691ab))) (q (q (w 0x6c4114825891af 0x236e37e871a91b3 0x196e0fc865b0b59 0xe9246ec5490b5d) (w 0x13ec2d648df86fa 0x9da471c58311c3 0x16542e248e58b42 0x23a60dc81dc91cf)) (q (w 0x23ae1a483470b89 0x772476c2b704ad 0x17cc2bb48ef831a 0x23ce1f2810491e3) (w 0x1b7a47ac1b50109 0x14cc24c86df9196 0x23de206844e9197 0x95a47cc8b30e25)))) (q (q (q (w 0x10a42ee48fb855e 0x106c1bc83a291fb 0x24060c9823491ff 0x1722481c27b0fc5) (w 0xa2411949058be6 0x1a5e34b8322920f 0x14aa484c8d10a65 0x152c2d7490b8a22)) (q (w 0x15b41518246921b 0x1a9638686a4921f 0x21cc16549118e32 0x162414789138b5e) (w 0x15142a585dc922b 0x24662c7826a922f 0x177e2f0853f0bbd 0xb322f0c371075d))) (q (q (w 0x1dc0b2491b8116 0x12dc1cc415f82be 0x5962b6829b0a22 0x14ca1ccc5830b59) (w 0x10a42ef491d86da 0x1a54191491f8a22 0x219438945f98bf2 0x1a1e343866a8d2b)) (q (w 0x122a490c29b058d 0xe9a491c19505f2 0x6540ee492586f6 0x1c8c35549278992) (w 0x14c41d686f50d57 0x24a62b785110852 0x16b2492c4111249 0xb1a495c157093a)))))) (q (q (q (q (q (w 0x1514248492d90ce 0x6940e544918a96 0x158c471492f8966 0x11d42a385ac91c7) (w 0xec01e82489263 0x24d643982c69267 0x24de2c4828f0b5a 0x694122493989ee)) (q (w 0xd9c18c493b8ae2 0xb417d493d8982 0x774244848b0692 0x250610f8258927f) (w 0x24fe4918195127d 0x18f24a1c8610c71 0x50408f463d8d9e 0x8240bc81f0928b))) (q (q (w 0xc8c301869a83e3 0x1a6e13d82c68c07 0x9524a3c18303a1 0x131424449498362) (w 0x128c10685229297 0x15407c494d894e 0xf8c2bd494f87b6 0x254e06d825692a3)) (q (w 0x25561eb82e70721 0x25124abc3e30af9 0x55c0794945815a 0x12ec23e495987b2) (w 0x36c1e1495b85ce 0x16542aa894c92bb 0x114c239494d8b2e 0x2586144879c92bf)))) (q (q (q (w 0x258e2ca85590466 0x18ea4b2c6d70c99 0xc8a4b3c6510dfa 0x37c12c46998d32) (w 0x25ae1b3844e92d3 0xb344b6c8610d19 0x25be1b381570636 0x22462ac88910af1)) (q (w 0xb34430c8610c9d 0x1564119497183a2 0x25d6461844e92e7 0x742327c70d0c9d) (w 0x6e412a497790c2 0x25ee42d82ca92f3 0x24ea306c60d0ca1 0x1ca328c677112a))) (q (q (w 0x184431f461f8c3e 0x18e638686388c23 0x1b6a31fc56311c1 0x236e2d586db91b6) (w 0x1262470c6db08e5 0x1324245497d8602 0x2606277884292ff 0x260e0638573048d)) (q (w 0x14ca4c2c1b11155 0x26262d68987913e 0x22aa4c0c4c91301 0xd9c4c4498b8376) (w 0x257e173895e931b 0xe4a49bc27d126d 0x219c4c1498f8a92 0x219e1478215058a))))) (q (q (q (q (w 0x10341c9499184c2 0x116c42a49938aca 0x143442a445b88b2 0x8d42af83a4932b) (w 0x214e13e8852932f 0x26664c989110b5d 0x96412b820b11a9 0x266e1b4831891ab)) (q (w 0x11d24cec41b0745 0x114c259892f12ca 0x3dc4a182ce925f 0x243629e890c92cb) (w 0x1c4a34fc69f0645 0x1f3a4cfc49910d6 0x1f3a4d0c83d0ae6 0x10e24d1c8470ae2))) (q (q (w 0x26961e183c506fe 0x1124305c60b0d5d 0xeb435586888d5f 0x12d418089a78626) (w 0x1a0e38586829353 0x17de38785f70005 0xeb24d5c5830bb9 0x2124d6c3770846)) (q (w 0x2fc1e049af8e82 0x26ce22f84a29363 0x26d60db851f0949 0x3fa4dbc3670a65) (w 0xdc41d849b98056 0xad415b80849377 0x26fe05f83ae937b 0x23d24e0c0d301fd)))) (q (q (q (w 0x23d612b825501ae 0x270e1af835b0951 0x11e24e2c0d50781 0x9221c3c54d070e) (w 0x10a43ee49c7817e 0xfec13949c98fca 0x1bc431143fb87f2 0x272e2c185ae8c47)) (q (w 0xc2e223830b0759 0x184a4e6c2ff1279 0x26ba217c431085e 0x36c1e244318fb2) (w 0x10c022825c935f 0xfe41fb85ec84bb 0x273e070825687f3 0x44c00185fd0c85))) (q (q (w 0x185639186148bfb 0x19ba335c7230cd5 0x10842f8466f8cfe 0x17ee2fd800293a3) (w 0x1ca4e9c5a10be1 0x31c1d746238c46 0xb6c18449d586e2 0xc1e16d83068613)) (q (w 0x11aa21bc35d086d 0xb7c0bb446b85be 0x148e1af852282ef 0x10e217ec2d905f9) (w 0x1140e1443986ba 0x6fe02281be8387 0x702290c35f0a41 0x10c07141c1808a)))))))) (q (q (q (q (q (q (q (w 0x39e02180e681c7 0x17a072c04301c9 0x104030405f8082 0xbee16c82fa80c3) (w 0x33a4e9c2af13a5 0xec06840cf8076 0xc0e01f830281a3 0x15a182c03f0609)) (q (w 0xb4417740578072 0xbc616882f085df 0x146a219c3570865 0xb5c22e451b86b2) (w 0x6b601e81ac88bb 0x6aa066c03b0199 0xf40d741ab807a 0x243e10a890e835f))) (q (q (w 0x256a426c5711099 0x14ec1c3495b8ace 0x27561e789d4870f 0x19a202cc03900b1) (w 0xa0449c466984f6 0x116e16b845a9273 0x2452425c5731095 0x2c49f491584fa)) (q (w 0x26a62b789a8927f 0xa185c3d10615 0x180400146058c0a 0x180631080728007) (w 0x242039c61d00e5 0x18a405540918c4e 0xc8e34e83228157 0xfd230ec6b907e9)))) (q (q (q (w 0x1adc1fa46218d76 0x1176369845c87eb 0x154a313c7050aa5 0x1c242a946298e0e) (w 0x2ae39180aa8aa7 0x1a3a1fac72307e9 0x1bf4372468f8dfa 0x1ade37e86fa8d3b)) (q (w 0x1a42048c6fd0121 0x1b3c35946918d9e 0x1876367861c8d67 0x189a336c7170cd9) (w 0x1c3434646278e2e 0x18a638686288d1b 0x195232ec67f0cb9 0x1c3c37546558cfe))) (q (q (w 0x1ce38780728cff 0x17ea30dc7110c35 0x1c4434b45fb8e22 0x1a1638586848d2f) (w 0x18c2315c70b0c55 0x1c2c32446318e16 0xe37880028c93 0x185a191c6c10645)) (q (w 0x19c432346178ce2 0x181633886048c8f 0x5a16fc2df002d 0xc9c00b42d985b2) (w 0xb7616e8016864f 0x5a199c333002d 0xcc400b42db85b6 0x19c63f680168663))))) (q (q (q (q (w 0x5a35cc7e9002d 0x201400b46bb8f4a 0x1b3e3fc80168d83 0x5a369c78b002d) (w 0x1fd400b46e58ffa 0x1bc63de80168dd7 0x5a37dc76f002d 0x4c19b40179002)) (q (w 0x2e00583368027 0xcda00ac015066d 0xb4c18143378e8a 0xc1616983048607) (w 0xc12181c3550605 0x1d34338430586aa 0xc261ad83088ce3 0xb6a183c35b060d))) (q (q (w 0x1d3419b42db808e 0x1ae63a486b8866f 0x1b0235dc7390d75 0x1d6436746c18ec6) (w 0x1b4e39a86d28d9f 0x1baa372c75b0dc9 0x1d443f846eb8eaa 0x1bc639e86f08dfb)) (q (w 0x5a37dc7310df5 0x15cc4ea40178ebe 0x19a610a86688e0b 0xe9a383c2d9074d) (w 0xabc47247098abe 0x11842b0470b844e 0x147423284e08e1b 0x1c4630386c28e1f)))) (q (q (q (w 0x9aa38bc51d0945 0x6840f282450a7e 0x15b41224723842a 0x1d161a482fa8e6b) (w 0x117c3a8c48b0912 0x6143cb876f8986 0x1e6426081d102fa 0x19dc432864f1276)) (q (w 0xa3c02a82c70ce6 0x1e0c3c6821504f6 0x1e1a3c5c7870eca 0x9843b347a584f6) (w 0x1e2e3c587bd84be 0x18961aa86250609 0x1fa6299864f0df1 0x1fb633386b30761))) (q (q (w 0x17f23f8c6430225 0x9b42ee81e707e6 0x8542b6858f1232 0x1fe60ab89908feb) (w 0x1ff602a83dd1279 0x200600a80130da5 0x201600a80130fa5 0x19d2472c17d046d)) (q (w 0x9ec163826d0cda 0x196403181f88cdb 0xb1c0858675025a 0x2424eac27b0cda) (w 0x188c027815306da 0x4b408980630c8a 0x163c336810b07e6 0xe2c227406386b2)))))) (q (q (q (q (q (w 0x253c096c31b0123 0xf6402a84c106ce 0x1a3436687d50717 0xb3433b867b0c72) (w 0x44c31780ce93af 0x4ec2148425014e 0x163c48785dd0cda 0x33e2f987810ada)) (q (w 0x22cc2ed80630bb9 0x68434d86730cf2 0x24cc12280c10186 0x15b41478215121e) (w 0x2194339869a8c5f 0x16044b1862f13b3 0x18a317c28f0b92 0x176c2ee80c10186))) (q (q (w 0x15b42c7890f1266 0xa3c13d8723042a 0x55c1c5881480c7 0x55c1c54723906a) (w 0x1b3403187229267 0x19ac45986390d1a 0x19dc33c867b10ca 0x18bc2f9869b0ce6)) (q (w 0x18e3de8289051e 0x29c09a81830fe9 0x138c336890f13aa 0x17242e6858112c6) (w 0x19ac432827b042a 0xa3c34d86731166 0x19cc43288b3019e 0x1db4397869b0512)))) (q (q (q (w 0x1ef410a828f00c6 0x33e0ab89d680c7 0xa6c3f289631209 0x1f6c3b58289019e) (w 0x18e3c587bd00c6 0x55c3c9838b0f19 0x1b3433b868d0c72 0x1d94147869b0cf6)) (q (w 0xe2a067c7870f7a 0x8e20c1c68d0d9a 0x33c1448131005e 0xd94309406380c6) (w 0x4c62e785f4819f 0x18be02a84c112dd 0x20cc0ab838b1025 0x1b3433b868d0c72))) (q (q (w 0x19b6147869b0cf6 0x1dfa391c4f312b5 0x1ef403187e30cda 0xdd406080aa80c7) (w 0x15426081d08157 0x13c0aa80f88cdb 0x109421686128f17 0x201600588048feb)) (q (w 0xc0a4eac68d0df1 0x176a4ebc6010d0a 0x1d924edc5690a22 0x15ac47e49dd8512) (w 0xb8417f831291fb 0x138c28584870946 0x1adc4efc5330a62 0x277a4f0c45f0d1e))))) (q (q (q (q (w 0x65c24449df88be 0x148c1c082dd09aa 0x128c2b081bb037a 0x17cc10f894d094e) (w 0x15824f1c4c308be 0x15f44f183b71122 0x22462878696876f 0x278e10f89dd0465)) (q (w 0x1da24f2c17d0469 0xf9c2bd49e793c6 0x27ae43f89da93d3 0x27b62c78295058e) (w 0x27be271850b0a59 0x27c6202840b0d3d 0x234e279836711a5 0x27ce2ec88890759))) (q (q (w 0x128c253820d0a45 0x27de47e87c693eb 0x1a34366838b0f7d 0xb3433b867b0c72) (w 0x17cc3e78157052a 0xd9c4ef49f984ca 0x194c32786910df2 0x1541ed84c103a2)) (q (w 0x8c21edc4c304ca 0x87c1db49df843e 0x130c22f88090e92 0x12242df89de876f) (w 0x130c1db83db02fa 0x99434d43b788be 0x1a44366893287b7 0x13040e886530c7a)))) (q (q (q (w 0x1e322dfc26500aa 0x16fc4fdc21f120e 0x27fe0c2880e93fb 0x1a3431c82651265) (w 0x24ce33d86cd0cee 0x994167827913bd 0x280449989fe9403 0xedc4fe817d02ae)) (q (w 0x176c43f83da876f 0x15a4288858f052a 0x27f62f98811102a 0xf6a4ffc58f13b5) (w 0xa543ce4a019266 0x5f44ef82891402 0xedc4fe85f30b7e 0x27f61f3857c876f))) (q (q (w 0x15ac214867d07b5 0x203440a858f052a 0x8ca1edc5bf0be6 0xedc1ed45bf84f2) (w 0x117c2618488876f 0x28060c2883687b7 0xeda501c58f11f9 0x7021dbc21f13ca)) (q (w 0xedc4fc4a058416 0x1b3437f43b793ce 0x38421c83be93f3 0xede03183b6940f) (w 0x1be437f86110305 0x60e1b385310e02 0x96410581710381 0x282e36b84749413))))))) (q (q (q (q (q (q (w 0x25641d786ab0c69 0x1e1a506c37107b2 0x28464588a0f8512 0x1ee2509c6cd0891) (w 0x18c1db8a159422 0x55c49982cc876f 0x22cc5014a1784ca 0xa5450cc69b0ce6)) (q (w 0x25ce4b985c89437 0x55c16789330f19 0x25cc13c82650512 0x287e26a8520943b) (w 0x288610f89e503a1 0x23f2511c18508e9 0x279a512c58f052a 0x19545104a1d943a))) (q (q (w 0xedc0318a1c944f 0x287636b868a876f 0x28a614e829f0c01 0x1f543f085110305) (w 0x128a515c4ad0986 0x184a516c2ff0a16 0x281c1e14a2f880a 0xec01c80f4940f)) (q (w 0x200600588009463 0x19c0f485f90c31 0x1e4a519c1f903ea 0x28de4588a358512) (w 0x1f1251cc2890b91 0x18e03183b7146e 0xede2cb84ff0b95 0x177251dc89d0a59)))) (q (q (q (w 0x10141c942a7854e 0x115423a4a3d86e6 0x13044db4a3f89ca 0x290e0c281ca9483) (w 0x55c16789331025 0x14c2522c26504f6 0x24cc16749f993f2 0x204c499c26502ae)) (q (w 0x1dfc5228832948f 0x27ca031c0630fc6 0xa544ff4a458a22 0x5400986ba9493) (w 0x241c3c14a4b8016 0xa243c14a4d843e 0x294614488b0949f 0x44c0d6864b0c89))) (q (q (w 0x30c100816b07e6 0x29242ee85db0182 0x243c122891904da 0x19cc432866b1166) (w 0x15b414782150592 0x192e13d81ad8b1e 0x1292529c6290e4d 0x55c3254a558a16)) (q (w 0x17cc3db87bd0c97 0x1eac5254a578ece 0x1ef432587669497 0x293c2e4464b8f3e) (w 0x1e7c52b864b12c6 0x18c3d087b5149a 0x11f4175869680c7 0x14542ed464b947e))))) (q (q (q (q (w 0xa962c782a5149b 0x14cc29683651121 0x115c1c386149123 0x10b41534a4f8302) (w 0xb5c30a42a78b1e 0xd5c2ec4a5785aa 0x10941fa4a5986b2 0xb1a1fac373080a)) (q (w 0xb441ca4a5b8522 0x102c223439585aa 0xa40e84a5d86ca 0xd5c22640298096) (w 0xb7c2b04a5f86a6 0xcec1c84a6185ba 0xd64298433b867a 0xe407b433d86a6))) (q (q (w 0x10142244a638076 0x295c10a87ba94cb 0x29a614a869a94cf 0x760e5801d039d) (w 0x14cc448836d0c3d 0x66c0be81ca9123 0x29b62c685dc94d7 0x187a0c0c18108e9)) (q (w 0x125a154c2ab0552 0x55c16442ab8336 0x2c009801694df 0x146a538c827002a) (w 0x13c434b4a738dda 0x91a325ca3f0c96 0x29ac25242a18542 0x7440b381ce94d7)))) (q (q (q (w 0x5fc0ce81ca82cf 0x29de089826c94eb 0x17fc4a3c04b128d 0x1d5c3094a7594ea) (w 0x184a53cc81f0fee 0x6021caca31072a 0x894378418188ae 0xd4c1ab84469463)) (q (w 0x18540b7826e94f7 0x9be02a831882df 0x3da09ac13504d9 0x44a0a7c14f0186) (w 0x85449d4a7d8c82 0x2a06266861294ff 0x1bea541c2250df5 0x29343094a858446))) (q (q (w 0x73a526c6970552 0x1e243094a878482 0x66c12a4a898e66 0x85406182a09517) (w 0x2a3622a84728543 0x11220bfc17f03e5 0x288a099c1330276 0x1a941c7413b88aa)) (q (w 0x1a941c844558e32 0x21c42d74a8f8e32 0x2a4e24e85ae9523 0x162413e8a9582ae) (w 0x24ec44b89fe952f 0x21d24ffc2150546 0x264a43ac565081a 0x5f411c4a9987b2)))))) (q (q (q (q (q (w 0x2a7636c847d1537 0x16ac18d868d0e31 0x2a7e2b2840d06ce 0x9942b2840d152d) (w 0xdb41b288c8952f 0x23da464c5330a5a 0x5561ec836d02aa 0xd5419e89d50631)) (q (w 0x87c11a433d86a6 0x103454785aa9543 0x14c2547c56507b2 0x1d142454aa3913a) (w 0x6fc004817107b6 0x117c25384a30a3e 0x2a9635986668e8b 0x26223f6c7ed0491))) (q (q (w 0x11542d74aa789ee 0x2aa62b283730812 0x133c08986470d3d 0x9b4053826b04da) (w 0x11cc2a6838e899f 0x2ab617384bf1557 0x128c0dfc20d037d 0x13ec511420d894e)) (q (w 0x293c0c38604955f 0x150c1ba83870d3e 0xe3c27c84eb0aa2 0x12fc4aa8aad1552) (w 0x1b64352871305ce 0x10342b285af0e32 0xb8c309438787ae 0x13ae1eb8391147a)))) (q (q (q (w 0x2a840cd817d0391 0x3dc05f860584b2 0x28b42ec4955843e 0x15ac35588b3075a) (w 0x16b444f852a945b 0x15ac21485d8947b 0x1a344e684a2949f 0x16b451e87190a16)) (q (w 0x16b24e6c3670982 0x13ec556c85d0e36 0x142c24a4ab1955e 0x2ad644f852c9567) (w 0x12742da4ab78732 0xf6435787049573 0x2af62ad83a49577 0x1acc49d85510759))) (q (q (w 0x126437486e7116e 0x2afe2b881a504be 0x153449d8aa50759 0x15c425c8abf0a9e) (w 0x85c10c85fa957f 0x614279892e842f 0x2b0606d88a6925f 0x199209dc4ed0275)) (q (w 0x28242dd44ed8d3a 0x12540cf89949413 0x1b9a0cfc45b0932 0x10a424a844d0d9a) (w 0x7ba4cac5690602 0x2a94382417982f2 0x4641394aa59306 0x8240bc4ac3845e))))) (q (q (q (q (w 0x8261ef870282f3 0xd9c227897b0da1 0xb2c43985ac958b 0x1adc33c4ac789ee) (w 0xb2c565c5331593 0x25ea567c4f7159b 0x544164497b829a 0x18a438c4ad18532)) (q (w 0x1ee42c487cc8c53 0x16c444f852e95a7 0x2b5e17c82d895ab 0x198c0ba81970fa5) (w 0x201256cc2330472 0x157c1d14adb882e 0x1c242e1848c95bb 0x31c3dc45c38aba))) (q (q (w 0x18e432780f712aa 0x99402a82cf0cee 0x1dac3ea87dd02ae 0x15f41e483e507be) (w 0x63c3e9837d1182 0x2b7e0c987a1032e 0x12e44bbc977059d 0x1f540ab826500aa)) (q (w 0x1f842bf83e50ed6 0xdf40be8adf0c12 0x1e840cb818f0fa6 0x15fe56c82790326) (w 0x126256cc45f094d 0xc044cf4adf90d6 0x1f843d085b1034a 0x12b426184c909c6)))) (q (q (q (w 0x122c24684030fc6 0x1f4c17c87090b86 0x9e42ae82250446 0x14dc29a8239046a) (w 0xf7c3ee87d50a72 0x12362bf8aa10f72 0x265c112822315ad 0x1d0424685c3846a)) (q (w 0xc043f6448d8afe 0x14f429d8535034a 0x13fc28088048aff 0x2acc2f447ed8fb2) (w 0x272434485f310d6 0x12d44d483130842 0x14ec29c853506ce 0xf7c4cfc7dd0602))) (q (q (w 0x10442cc83a30792 0x1f7c17085630fc6 0x267a559c7d5091a 0x158c3f183ab07a2) (w 0x1f5424687df05c2 0x10e42f984a095af 0xf7c1df83c30292 0x1f944e48a4495c3)) (q (w 0xf441808ad70b2a 0xc245598ae10fba 0x14dc29a87410fc2 0x1f7c2b187e30a76) (w 0x262a522c7d5091a 0x15e426381990022 0x272424f87b91542 0xbd42ac859512c6))))))))) (q (q (q (q (q (q (q (q (w 0x158c3f1874111d6 0xf943b5848d0fbe 0xb3a17ac3df0fba 0xd9c25d85331592) (w 0x9e4271826102ae 0x2a842e485c50f72 0xbf440280330b2e 0x158c3f187d905ea)) (q (w 0x29143ea848d0fbe 0x23ae1f2876b073e 0x19544c5c2650cd9 0x224c368817d0f42) (w 0xd9c3dc844d1542 0x1f944e48157093e 0x1f8c3ec85f30aea 0xf2424687df0ac6))) (q (q (w 0xf7c3ee83e50ed6 0x2ace28285c4893f 0xbd447583350b32 0xf7c1cf8307093e) (w 0x1f7c2b187e30e82 0xbd652287d5091a 0x18ba1cfc68f0d95 0x170411c449f87ba)) (q (w 0xbf4019857b0c5f 0x1f8c17a83a3068e 0xbd624687df0ac6 0x15ea475c5f30af5) (w 0x291610f82330b82 0x1f8c1d3841b0f0d 0xbd424687df0ac6 0x6440c587d285eb)))) (q (q (q (w 0x157c507823295af 0x1f7c2b187e305ea 0x259c07b42f5891a 0x12fc02a848d83a2) (w 0x2b86264857892cf 0x14c414b808b1501 0x73c4d6844f0a66 0x1bd41c482e31276)) (q (w 0x22dc32a86b30d9a 0x1ba4373886b133e 0x24a424c80cb12c6 0x1f5c3ee83010afe) (w 0x14e429a873f0fa2 0x15943f1853d0a76 0x1f541eb8367095a 0x130c3f081a504be))) (q (q (w 0xbd43ed85670fbe 0x24ec44b89da8117 0x17cc3f2829b0713 0x97c04583e30af6) (w 0x15943f1853d0a6e 0x159c3ef84c30fc2 0x16ea045c2f50fb6 0x1f4c0698941140a)) (q (w 0x1ee45508197031e 0x1f7c26181c50116 0x22e17a87db0ace 0x142c2bfc5f30bd5) (w 0x60c14687e512c6 0x55c1328a171456 0x12b43ea808b0ed6 0x15943f185670fbe))))) (q (q (q (q (w 0x15fa045c2f50fb6 0x142c28887e512c6 0x55c50b8183051a 0x18a4cfc4b704ca) (w 0x8cc2e0828902be 0x18e0e2821f0af2 0x15943f1899f0fa9 0x28320afc2f50fb6)) (q (w 0x14d40638abb071a 0xee43a24a0d82ae 0x17b42108a0d0fba 0x1f944b185f30aee) (w 0x1f7c132808b038a 0x1ee42b287e30ace 0x1f522bbc2f50fb6 0x283617a87db142e))) (q (q (w 0x2834146829b0aed 0x18c3dc815f0fc2 0xbd43ed85650fc6 0x2afa031c76b0116) (w 0x14dc1c4415f8602 0x278439443898a7a 0x1f741b384c111fa 0x15f41e483e30faa)) (q (w 0x97c14d83890fc2 0x15e42f987e50a6e 0x159c3ef808b00c6 0xbd43ed85650fc6) (w 0x1f6c2b287e3142a 0x228c570406385ea 0x1e84045c1930992 0x159c3f187df00c6)))) (q (q (q (w 0x18e17a87db0aca 0xbd63ec841115b5 0xbd21c4c2231309 0xbd62e385cd0b2e) (w 0x24822bbc5971009 0x213a328c29b0ca2 0xe0c03187d5079a 0x235c1c748a386e2)) (q (w 0x14824c2c47311af 0xf943b54a0d841e 0x171a540c7db1457 0x10743f688050b2e) (w 0x1fb255dc7d9082a 0x2aec2e485cd0b32 0x105420e85769577 0x15de3ec85cd0b8e))) (q (q (w 0x293a2e6c0631445 0x1c9c1d68abf8a92 0x125437386e30d66 0x2b8e36f849495b7) (w 0x2b964c5886f0ed5 0x2262573c05512a9 0x19544aa489982ae 0x15429987010c22)) (q (w 0x9940ab836707ba 0x2bae2bb878695d3 0x14c40e784931279 0x1f841b383dd00aa) (w 0x256a576c4c30faa 0x2aec36b87df030a 0x130429987870dee 0x1f5457584e306ce)))))) (q (q (q (q (q (w 0x1c0432a8ae492b7 0x6143ea83670a66 0x10442e44abb897a 0x2aec3ef87ed0b32) (w 0x256c3ed82f509c6 0x256e279852c85eb 0x14c217aca0f05e9 0x17a2507c3670982)) (q (w 0x230c1664abb8842 0x1084146844d15cb 0x14c2575c5e90bd6 0x131c2bc4aef95c6) (w 0x27244b185e895e3 0x269c494850b0842 0x15bc180837115de 0xf8c3ed87dd05ce))) (q (q (w 0x1f5425a836710de 0x1f7c229857b0792 0x2bc43f085790992 0x14ca579c2f50f42) (w 0x216c35b82cb110a 0xa3422686d10d96 0x258c2f485eb0842 0xd9c28585110fca)) (q (w 0x1f5457887e1096a 0xbd43d0857b0792 0x2216579876b02ae 0x17b42e284d51419) (w 0x28363f289630bd2 0x1e1c27182890aed 0x272425087db12be 0x10842018a0d0b9e)))) (q (q (q (w 0x1b5c366844d089e 0x221429886f70dfe 0x1f7c579876b02ae 0x15e42bd84c90792) (w 0x1f8425a836700c6 0x1f5417a87a115e2 0xbee01982fa85eb 0x23f22bbc87f1131)) (q (w 0x11ea43fc3af0a92 0x15441d748858a9a 0x283606383d31306 0x1f52067c36d019d) (w 0x1f52579c7dd07a2 0x1d041844af587ba 0x1dac56087da95ef 0x10e420883a29583))) (q (q (w 0xe94016810495f3 0xe8c20b82fc95f7 0x11942b04afd874a 0x2bf4019862e95ff) (w 0xde4317c3a50746 0x130c3ea83d70fb6 0x2bf617a83c90afa 0x229c10480d915f1)) (q (w 0x36617a85f306f2 0xf741eb876b0fb6 0x2bcc57e8af70faa 0x153424a4af78792) (w 0x1ca4359869d075a 0x272448f83010e56 0x2bf63f285110fba 0x22dc34e81650f41))))) (q (q (q (q (w 0x1f7c39687290992 0xa6c2a3845313b6 0x2c0e35b85309603 0xc6c205891b0fe9) (w 0x21643478673109e 0x91c330866510ca 0x162c21083c5017e 0x276c2ef854b0a92)) (q (w 0x13243ef82e71546 0x213424b81a50f42 0x18c39f87d10fae 0x144414d856d095a) (w 0x1f6c3ea83671602 0x91c05f83c48cc3 0x276c2ef854b0842 0x1ba437188b70e4e))) (q (q (w 0x113248dc5110ada 0x10840ab85df0c1e 0x198406c82090ed6 0xc241b38afd1236) (w 0x12b457b87410faa 0x144414d856d0afa 0xbd42f987e50fc2 0xf041bc884e81b3)) (q (w 0x91c16680bf087a 0x1524432885b10b2 0x1bdc21089c90a96 0x177c2ed86f50e02) (w 0xa6c2b680630a62 0x19863ea83670fca 0xb343b5814d0205 0x184a48dc85b1132)))) (q (q (q (w 0x14cc0a8815909e2 0x246c3688701089a 0x17442c68247017e 0x1cfc3e887d70a96) (w 0x143c28a829b0ada 0x1a14182893c9603 0x2934582c69900a6 0x1a4c380853309e2)) (q (w 0x8ca526c3670ada 0x2fc13c82470426 0x293442d891b1242 0x177447e842d084a) (w 0x1cfc3e887d71602 0x143c1b3829b0ada 0x1fd453686129237 0xb34278815102b2))) (q (q (w 0x219435b86730a66 0x1454287891b0cca 0x1cfc3e887d70cc2 0x1f7c3f2829b0ada) (w 0x14ca330c7d506ce 0x1ca435b891b89e6 0x1f543d083670cc2 0x123c26184c70fbe)) (q (w 0x15f42568af701b2 0x246a06cc2f50be6 0x12b43ea866186ce 0xc62526c7290d6e) (w 0xf1408382ff0092 0xb343b5814d01b6 0x1be442d868d1132 0x1f541b38a0f0e02))))))) (q (q (q (q (q (q (w 0x1f942ef84211392 0xb941894a6d895a 0x2c0621487f50c4a 0x2c1e18c80490211) (w 0x138c584c2e508e5 0x151c2c685cb0c26 0x2c1c18288fd0b02 0x1b3458084470806)) (q (w 0x1be437f86d70d1a 0x1f9403187d10dee 0x53417a83670be6 0x180434281570ed6) (w 0x54439f87d702b2 0x143c25682791236 0x145428887d506ce 0x3643dc8a4d14da))) (q (q (w 0x17cc3f28af70afa 0x16343094b0b85ea 0xc1427888fd161b 0x1a3435b8b070a66) (w 0x2c2c16386770cf2 0x5643b586010d0a 0x1f5c0a6815102ae 0x1454256873f0fa2)) (q (w 0x14443ea83670a1e 0x3643dc8a4d14da 0x17cc2be87e515ee 0x2c145804b0b85ea) (w 0x13c41f58429085a 0x1b34299844f089a 0x19e433d868d0d6e 0xd9c58582cd0cee)))) (q (q (q (w 0x144428a850f0faa 0x1f443eb8a4d14da 0x12b457b87e50e7e 0x3643dc85f30afa) (w 0x26bc3b543eb85ea 0x216c2ef88990842 0x283c37a87011166 0x1f54288856915fa)) (q (w 0x1f7c26187e10612 0x2bdc3f2874107d6 0xbd42f9857d095a 0x213a1f5c0d90f72) (w 0x1524210843d0412 0x21644ed85df059a 0x1c0437b88b310b6 0x144403185310dea))) (q (q (w 0x11ca4d7c7d506ce 0x13c4172890b11a2 0x1fd2485c36708a6 0x14444ed85df0b16) (w 0x15a44d78afc949b 0x13243f083090faa 0x1d041f587a1098e 0x15f42568af70fca)) (q (w 0x11321f5c2f50be6 0x27e60ac89af93f2 0x113452e81571581 0x1bfc18086cd0fba) (w 0x13243d08a0f15de 0x151c309890b0fbe 0x17642c5858d13f2 0x1cfc3e887d71546))))) (q (q (q (q (w 0xa7414f84ad00c6 0xc242b4851106ce 0x2a322ecc741091e 0x125c27286e10dae) (w 0x114c17380870fea 0x6d43ef80851216 0x267c0cd87a10992 0x3842af876b04aa)) (q (w 0xf141df87db01b6 0x176421089c90412 0x123c28885690612 0x1d0439f87d10fae) (w 0x12b457b80630fb2 0xa3406c87b90afa 0x17cc3f283eb053a 0x4ec58040e185ea))) (q (q (w 0x5f44ef413b86ce 0x14c16781d104f2 0x1b5c346813b02b2 0x1bdc37c885b0caa) (w 0x1f5c2eb8a0f0e02 0xa7c031873f0fa2 0x13c4584413b853a 0x151c2c5858d0c26)) (q (w 0x1dac5838305149e 0x1a14226814d02ae 0x28a436b868d0d9a 0x27e437b86f90dfe) (w 0x1f443eb8a0f1546 0xa7414f80630e7e 0x2a406644e586ce 0x184c1f68627075e)))) (q (q (q (w 0x1f443eb85cd09e2 0x2a636b80630e7e 0x2fc0e78049020d 0x153422b83af035e) (w 0x1dac58383050152 0x1134223814d02ae 0x1aac32a868d0d9a 0x1bd438086f90dfe)) (q (w 0x174c1b3829d053e 0x4ec27285d50a1e 0x131c3d080d90f72 0x3843f084c30fbe) (w 0x1a1457b857d095a 0x1f5c51486490c62 0x17cc3f2873f07d6 0x1f7c1b3891b05ea))) (q (q (w 0x12b407087e10986 0x1bdc48d40a98afa 0x130c3ef83670152 0x15f425680e10fc2) (w 0xc6c23885328153 0x195434686b703a2 0x113436886c90d96 0x4ec054815900a6)) (q (w 0x130c26387df0f42 0x1f941b380e10fc2 0x17cc2be84ad15ee 0xfac06c87b905ea) (w 0x4b407c40a98faa 0x1bfc308868d0d9a 0x1f7a06cc7010df2 0x25bc33c82e713c2)))))) (q (q (q (q (q (w 0x14442eb87e1059a 0x55c02880d90a62 0xe7c18940e186ce 0x102c171844f025b) (w 0x145428786250fea 0xd9c21684290a22 0x6be14e82cc8277 0xfae34686f90a61)) (q (w 0x19e40d786250626 0xd9c21684291606 0x1f5c3e8873f0276 0x115e435868887db) (w 0x3ca272c313092a 0x5b405f8553070a 0x18ec0cd81ab04b6 0x21ac37a853082db))) (q (q (w 0xa6c3dc816d092e 0x29342c58459051a 0x187c20586490d2e 0x1ca40d7844f0c02) (w 0x1f443eb86790d96 0xd9c0ab80630e7e 0xfb44cf8b030ad2 0x4ec1b38425085a)) (q (w 0x1dac0ab857501c2 0x1f541ef87db07c6 0x1f9457b80a91392 0x1f4439f82f50be6) (w 0x11643fa416d8fae 0x216c18681af092a 0x1bd438080d910d6 0x4ec1b385690a62)))) (q (q (q (w 0x17cc3f2815701c2 0x1f5c3e8873f05ea 0x6543e941ab85c6 0x15405881750f42) (w 0xdfc20080d90ac2 0x1fb42de85b70a56 0x117c243848b09c6 0xb9c3ef81ab0fc2)) (q (w 0x38409d816d05c2 0x1f543ed815706ce 0x27241f183df0ed6 0x1cfc3e887d70842) (w 0x15d457b85f30fca 0x912058c2f50152 0x1ee42b6829b122e 0xeb206cc19b0372))) (q (q (w 0xb9c3ed40e186e2 0x1f54183831307be 0x12a422f82ff0fbe 0x1ee209dc741094a) (w 0x5f414d827913be 0x1e840e582cd059e 0x1f8409d819b01b2 0x1a344d7850b0a22)) (q (w 0x2194459885b0caa 0x113436286d10d92 0x5b62c58b0c8277 0x4ec0d5c3670fa9) (w 0x143c5518a4e8277 0x4421bfc3670b16 0x1aac1fa85e1014e 0x163420284470d8a))))) (q (q (q (q (w 0x1a8c1c740a78ad6 0x102c1718a5d0223 0x145455185de87db 0x29c34b43f5853a) (w 0xfd430f864106fe 0x1f6c1b3837107da 0xf8c1f287d50fba 0x5440ab81590ed6)) (q (w 0x1f443eb80b10276 0x17cc3f280630e7e 0xbd4054857515ee 0x138c0c983da814f) (w 0x1ca4058c6b70a5e 0x1f7c14e85150bbe 0x1ee41de825a8277 0x129c146829b060e))) (q (q (w 0x22cc42d80d9059a 0x113436286d110ca 0x1f5c09d861f02b2 0x1f7c22f87410e7e) (w 0xdfe1de84a68277 0xa6c3dc81b904b6 0x24418a4401851a 0x18e434686cd01f2)) (q (w 0x14416686770cf6 0x19e2048c15706ce 0x1fd428a81af0162 0x1f6c0ab84010122) (w 0xf8c1ef83050ed6 0x1a1409d89c90852 0x1f443eb86990d2e 0x117c1b387e50e7e)))) (q (q (q (w 0x14ba048c7e10fbe 0x1dac0ab82cd1592 0x293c3ee83e30802 0x13a429786f51166) (w 0x117c048858b0a1e 0x13043ef87e10f42 0x1f941b384bb096a 0x2a42ba8af70be6)) (q (w 0x2463ea80a705ea 0x1ee4516855d04ad 0x1444146829b0fc2 0xebc52788fd017e) (w 0x10942c686ab1166 0x2a02058c3770ad6 0x11342238157080a 0x1fb417084868277))) (q (q (w 0x1f7c3f0838f08be 0x12ec25a840506e6 0x1f741ef87d50fb6 0x1b1436380b110b2) (w 0xfa421281ab0276 0x2bdc2f987e500c6 0x29c17a80a90aea 0x117c20085dc8163)) (q (w 0x1f843d085430a92 0x12d426083ed0fbe 0x4ee03187d50976 0x1f741b883ed0fa9) (w 0x17cc3f280630276 0xbd4054857515ee 0x4ee36288b3014e 0x1e8422f80d9094d)))))))) (q (q (q (q (q (q (q (w 0x12d426087df0fc2 0xf7c3ea83070976 0x2194459813b0fb6 0x17cc3f287410d8a) (w 0x29c17a80a90aea 0x1f6c0ab8a2a81b3 0x2bdc06c8a5d089a 0xb3206cc3650152)) (q (w 0x117c368840110b6 0x1f7c3f087a1089e 0x12ec25a84c10816 0x1dac3ea87db02ae) (w 0x3644e483e307be 0x2bdc2f987e506ca 0x29c17a80a90aea 0x2a60d5844c814f))) (q (q (w 0xa7c216815115ca 0x2bdc05880a70122 0x24617a85f30fca 0x29e3ee83d115f9) (w 0x2c6039861900cd 0xb9c3ed8a450751 0x1ee40c288d305c2 0x131c3ef87a104be)) (q (w 0x18c2be84ad0986 0x55c22640d98122 0xf941ef876b1392 0xa2454e413b8792) (w 0x4ec3ed82e70f0e 0x14cc37c86ff0d9a 0xd9c2f9806309e6 0xbec243413b85ea)))) (q (q (q (w 0xcac27f82fb87b6 0x6e44a0430588be 0x99413087a10f72 0xc1c1de83e30ed6) (w 0x12ec09d43158e82 0x98411587b88277 0xe743b587d30ac2 0x121c1f282f902e2)) (q (w 0x27d426a830507b6 0x15d42f984a70946 0x1f7a182c45f05ea 0x1f644a683050276) (w 0x24406c8575062a 0x177a06cc7d505ea 0x96414680bf1116 0x1534494413b84aa))) (q (q (w 0x14443ee8301132a 0xc1625a83670fca 0xa6c3b583e315f9 0xf243f2856904c2) (w 0xb041824315896a 0x1f5418a8a14860b 0x3643f080910afa 0xc1218ac2f50be6)) (q (w 0x1f942b480a707a2 0x52c4e740a78fba 0xf141e189a50abe 0x108410487da860b) (w 0x22cc36b85df12be 0x13cc29886f50dee 0x13243ef851100c6 0x1ee412f829b0f42))))) (q (q (q (q (w 0xc241b380a71422 0x1f8418a84ad0faa 0x17cc3f2874101b2 0x1132048c09105ea) (w 0x1c9c43f40a79186 0x36633388950d66 0x22440678343088d 0x1454287858d0c26)) (q (w 0x177c47e815102b2 0x1b2437c8727059a 0x227450742f58cee 0xd9c22643158bbe) (w 0xe7614082c68687 0xb8c013819f0f41 0x264c1c784c90142 0x21644dd89ad109e))) (q (q (w 0x1a2434586ab10d6 0x18c39f87d10fae 0x1f54180856f095a 0x1f8c3ed840d06e2) (w 0x4e4165419f8122 0x110c2a483af1192 0x16b421d83ef087e 0x19dc38c82810b6a)) (q (w 0x18c39f87d10fae 0x2aba1f4c5330ade 0xb8423943ef80c6 0x1dac1f289968803) (w 0xa6c43c44e984c2 0xb844cb44f18732 0x5f4550455382fa 0x16361ed87de8b17)))) (q (q (q (w 0x1e84256826515d9 0x19dc346864f0992 0x41a2dbc6790d6e 0x16ac3f145bd829a) (w 0x12543098091099a 0x10ac21d836106d2 0xecc18c85490a9a 0x21c434789ad0762)) (q (w 0x18dc31d86ab10d6 0x9940ab80f70c6a 0x18c39f87d10fae 0x12e418083d10ade) (w 0x13bc3ef45cd80aa 0x17661eb87d48ba7 0x95c11582290fa5 0xde41e08afb0bce))) (q (q (w 0x17643ed8af301b6 0x2bd43b583c90bea 0x100c1d143c18122 0x40c04b89bc8bb3) (w 0xec405f88f304ae 0xc4c2fa86890d56 0x1f643a083670602 0x157c2b784ad0782)) (q (w 0x2441d482e106de 0x1242de46198806 0xec418c844f017e 0x1c74355868d0d9a) (w 0x16bc2dec7130e32 0x103430c87da8c4f 0x1f8c031836f0c4e 0x15bc25683c10122)))))) (q (q (q (q (q (w 0x18663ea830106ce 0x18de20683710c4d 0x1a3418982e10749 0x1f6c2ec85af0e32) (w 0xd9c18086190c6e 0x2443f180630faa 0x15bc2be84ad0782 0x24427b87e28c33)) (q (w 0x16f62de85b48c6f 0x17c430380871379 0x1084215850b0a26 0xea417089a909ca) (w 0x16f4201840f0d3e 0x1cfc3e887d70c6e 0x1f8c03187d90e82 0x15f425683c10122))) (q (q (w 0xc041b387e50ade 0x192630583ac8b7b 0x184c0a8842b0896 0x1e840298aef0a26) (w 0xb9c17187df0992 0x67c20683130632 0xd9c18085bd0fb6 0x1f8c39f87d10fae)) (q (w 0x15f425683c10122 0x1b5c557419f8ade 0x67c3ea45bd8dee 0x15242c185850b0e) (w 0x1f8c30c85810a8e 0x2443f182810122 0x16f4299419f8fba 0x1f8c27780630a8e)))) (q (q (q (w 0x18c4c445bd8122 0x18661b380910fc6 0x1a262d58715088d 0x13bc2de82810c31) (w 0x1f543ef87a106ce 0x67c3f084c3098e 0x15f425680910fc6 0x24414087e2833f)) (q (w 0x13bc2de89888d2f 0x1f543ef87a106ce 0x1f8c03184c3098e 0x95a2dec4ad0122) (w 0x25741e2855f0bce 0x17d418483c581b6 0x1a5c2de80910e82 0xe3a0cfc57d033e))) (q (q (w 0xc6234fc6cd0616 0x1e82351c4b50602 0x121c0dc84e3139a 0x1a8c3f0845f094e) (w 0x1f8238ac36700c6 0x142c4dd856f1366 0xc4407f8531017e 0x53438a8049061a)) (q (w 0x228c1c7844f05c2 0x1a3435286b70d9a 0x1c6438d871d0d56 0x103403185af0e26) (w 0xc363ea836706e2 0x16d426089e10e35 0x121c0dc84e30f42 0xc46031845f094e))))) (q (q (q (q (w 0xec421580a10199 0xc443f08301075a 0xb8417186990c62 0x22044518993071e) (w 0x18c3e887d70d4a 0xd9c1b8840d0476 0x13dc2da40a18faa 0x161c0508719019b)) (q (w 0xa04186853f0b0a 0x15d407483c100c6 0xf8c3ee8741060e 0x67c1f287db081a) (w 0x1a8a050c0910fc6 0x67e029836b07d6 0x257c47b86cd0db9 0xe82186c4ef06ce))) (q (q (w 0x11cc2da82e10806 0xd0c36386d710e2 0x1f6c38183790842 0x1f7c2778453061a) (w 0x1d0426487d50612 0x12b404887e300c6 0x114c1f743118fc2 0x19d42db86d70fbe)) (q (w 0xc443d08265059e 0x15d40ab85bd0fc2 0x2843b583c1095a 0xe8604887e30502) (w 0x23dc36388710199 0x1f543ed8367081a 0x2443f1806307be 0x1dac1e0857d02ae)))) (q (q (q (w 0x2443f182810142 0x12ec4c440cd8742 0x3c454f43a189de 0x13bc17384bb151e) (w 0x33606687dc81e3 0x3e407b80b701a1 0xfae3a0830681a3 0xfbe2f2820f0575)) (q (w 0xb2a2dbc4c70951 0x12bc0ab847510ee 0x2443f184fb00c6 0xfbc2db87e108a6) (w 0x2a840be81930fbe 0x22ac12a80dd051a 0x2443f182810e82 0x3341d583eb043e))) (q (q (w 0x11d21f5c0a10ed6 0x1be41f445bd895e 0x11d436a86d90d56 0x1f7c27d8453095e) (w 0x334031817d0326 0x6e43f080910fc6 0x2843b582650f42 0x1e841f583e99542)) (q (w 0x18c6050876b04ca 0x87c31883e904b1 0x87c1f5825887d3 0xb244a180f687d7) (w 0xa3405f828102ae 0x2443f1825504b2 0x1dac02a83e90782 0x87c1f587a10142))))))) (q (q (q (w 0x22cc4d543eb8faa 0x1b7642885ae8c63 0x1c561b8840d1331 0x1fb628a850f0c25) (w 0x13bc2c6c17d0b19 0x1f8c29681cb09c6 0x55c16748518122 0x2443f1828110ef)) (q (w 0xfa4050876b10f3 0x139c2c285ac90ff 0x18c14085b49117 0x113a44ec0910fc6) (w 0x227438e86cd02ae 0x1f8c20784f506ca 0x2843b583c10122 0xa041f4849c913b))) (q (q (w 0x1dac0ab80910fc6 0x21443d0449d8142 0x1adc24b87e10372 0x19dc33c886b0c9e) (w 0x14a429382cf0ce6 0x66c1f483c1089e 0x2843b5815707d6 0x16bc2a3853f0b6a)) (w 0x1f8c1408063093a 0x49d8122 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,1134996176338190460),(14,10920940896786378440709),(20,89464347885029053880803333),(43,9740061028098951421956),(44,193140408490553001469529890820),(47,83572548509828),(48,92368641532036),(49,12483207226),(57,14351918195407746891782),(69,16980418729),(72,16980066362),(80,1157527371097776186),(83,1445707163338670112),(84,12987345549105167810592),(85,1022564164152757960321387364371),(88,193141617416327572405648146436),(102,1157527371097227322),(103,262470492148165804433898455046),(104,381162443409369601405406995692665411149832),(108,770037092184134283608329797654),(112,103367511432038939215175750),(113,819742003801809042),(114,963857191877664914),(115,963870386419851410),(120,309521885785481981305291218969),(136,106691983639995675218427972),(150,106691540900119108827791428),(152,17249042559),(153,1585317652275126295),(154,777463219196383572383053897751),(157,30409701083523881381456113894865690706),(167,84628054252212832893607944),(170,1585335794015608849),(175,2089320948503085798945776640385065),(178,13209264942486424838185),(179,10920940896786378416136),(182,2576170576490284032236265043787782),(183,562198644826971060146155781478788217724954),(187,1053968771944571045),(188,15704875175),(191,11068316683295869132812),(192,107598678076773038303813667),(193,272378243850368926928848814105),(207,272378244514519284621381017617),(213,12482912314),(214,314454906042748841778112364569),(215,1441221703505403936),(223,1076460377775333538),(224,1035923583082487970),(225,1035927981531652258),(248,128655344099495),(260,122060220833990),(262,70126220951332925597876386),(267,14499438109751106387972),(302,104465887019143),(311,812120101089506725772310945817),(336,93696104717478324525588505),(338,1720444884563222575),(339,1720444884563222559),(340,118479416146543790589607942),(341,108205022599515166275854434),(364,887298196832829572),(365,109412279795844),(366,950348591616016516),(367,1022406185653944452),(375,11953868503918762827780),(376,11953940565911115702276),(378,571695480031213062264689180312374000156678),(381,71335183686970745711919308),(382,125358017388676),(385,179227241021511),(386,76774759507355977991512214),(387,14362927238),(388,15436669062),(389,7140254967139039270233881480601669),(390,2535588433981444805388672298459168),(392,38718430866299598279559405712540385312),(394,4685968442363182825513),(401,14942340130748496445506),(403,923326993851793540),(408,986377388634980484),(409,1058434982672908420),(411,128657491853447),(413,12544182333624384331796),(414,468422745060352008),(417,1585318751787098144),(447,70126220951343373172916375),(451,20771662138200536505248207840521560070),(452,64684283618911595967692934),(453,7140220353779102846999901006725145),(456,12544200349672429617172),(458,2084403467049405538270549240874693975910806444111651045392),(460,14020097521899197530172),(462,175930249560120),(463,2892105),(464,37783433390984234321649724),(475,1139539913710731452),(480,1157527371097251898),(482,77682892722613246647263385),(493,129757876101284),(500,1157527371096997945),(501,1157527371097882682),(502,35062317153073605418524745),(503,1157556508693053598),(506,572014333589585967),(508,1153061707172241598),(509,8154447273364238590130),(512,107601666485343975495213154),(535,21103644603738431038246131263311314950),(536,837765198806908986),(537,12913288357382577635358),(539,122610177982622),(540,139652943790238),(554,115154464377298079441371204),(555,2941257),(557,255045572327589054522597621764),(558,14905446649199623692322),(565,1053968771944571042),(577,958536),(582,2109588493153162220784929458012168),(584,4685968424770124316723),(590,12987665355262621614138),(591,2693530913624874623001),(592,17181630677),(615,28683330126454147512456834814838543505086860214295),(626,19608344260406572436250161416688418884),(628,64382531855915592234508343),(629,31058203380798213208597903829741945830108456681478),(630,2941239),(632,314474553190480593835566489632),(653,13503584176538450182190),(656,131407344877742),(657,139654017663150),(681,118761550553125),(699,210560637804569),(703,1148557009979556030),(709,1499173),(710,8707903636566123692069),(731,1071983718196125862),(732,1139534964633067698),(733,12752183446),(734,107598678076772488548466724),(735,1458237),(737,1031443076219175046),(742,3772783228224133549677834009780246),(745,1026922978011357242),(748,118761551708253),(751,1720444884026638398),(752,103367511432038939215175702),(763,14351864145614343290884),(764,14352044320389790793794),(765,14499438098204019703812),(766,222849155601905810708910620676),(767,14647012050793696116740),(768,14610172612439680614406),(769,14794766178158820032578),(770,89467262961536737426612232),(771,15089787958356128956422),(772,17181761765),(773,2892119),(774,3481897),(775,3137889),(776,3547417),(777,2150158270771006118235229424582662),(778,124826092412252981700476978),(779,3350793),(780,56219552104080181014528058),(781,3219725),(782,129661795582611912733114394),(783,14462598659850004201478),(784,130568489947322884614144026),(785,14794640053176776130566),(786,30830781559934586322026502),(787,1324190646919731974969954754011086613254099310898504581180),(788,115154685855335948302827570),(789,3252501),(791,9482765989951257092306),(792,15237582630764162039870),(795,12483141690),(796,3449113),(798,3514649),(799,1711436586065633340),(800,3219739),(803,3350811),(804,106692057435979169445593158),(805,65305546117986417163236324783140913188),(807,3449129),(808,38387195072290428123758633),(810,3547433),(811,3219755),(812,3416365),(813,37783433390988081269866508),(814,3547437),(815,2547993),(816,202317119660105),(817,1540243),(820,463903200903503904),(821,3383611),(822,10920801285197929938969),(823,3547451),(824,113810326306948),(830,11843381719552337100862),(831,3187055),(833,3252549),(834,3252551),(835,3121467),(836,309521886338974380458202824784),(838,3449161),(839,3481929),(840,3514697),(842,3121463),(843,12482748474),(844,14610298737421724516418),(845,175926021677112),(846,3481959),(847,4783975407857349940100087227034307765941715017),(849,99135717634043377827258376),(850,3449173),(853,3383639),(855,1544786355409322016),(857,3514711),(859,3481969),(860,89070240825416),(861,756693807639068712),(864,1144003375592931454),(870,3514721),(871,1026909785281298532),(873,89070912028804),(875,3416421),(876,3449189),(877,3121509),(878,309521886338911328963639345184),(879,3023207),(881,3449191),(882,1035916984536039526),(885,963859390498111574),(888,819744202422255670),(893,729666712316706840),(894,954852191243370580),(897,999917878962200774),(898,12617996332616766644249),(899,66498779337624996866474116),(900,120960574849203),(901,1148520721598988442),(902,1126029114828538034),(903,9408965507256858501290),(904,12949965645805820968966),(906,309521886338884304616894726164),(907,9408897951063156211910),(912,2629933),(913,1603336998385950756),(922,93696436772382450179784742),(930,631419546256508791620688593064),(936,8560320698774942154884),(951,1040457422232387716),(965,84628054252205135909519377),(978,12483526717),(990,92369177747511),(1001,837758600931737658),(1012,163284725334096),(1014,2576140869556192473976841217114118),(1016,1783474932475453458),(1018,2576128491666956894692379767996422),(1020,391846156889939993),(1022,1477220814649892889),(1024,1053962173398220956),(1026,8634058124478226317370),(1061,103374594954741094082338847),(1062,13208337187768711438383),(1063,6896583829979413228386325866627130),(1065,1711436585663037499),(1066,2150158270771006118228631549427716),(1067,105015844192401),(1068,3416405),(1069,3547457),(1070,3481957),(1071,1582191371073917402547305542893572),(1072,2629929),(1073,125355601207443),(1074,3383607),(1075,26296350451650197727739929),(1076,210560637960224),(1077,3383655),(1078,959364587500781715),(1079,17181614233),(1080,3416445),(1081,3121473),(1082,37783433251351204054106137),(1083,175925887434777),(1084,1441254139232714777),(1085,119307279974472),(1086,1126024166355148978),(1087,1441293180486475834),(1088,3449175),(1089,108203177889075699699343401),(1090,107598678076771387828633636),(1091,2097257),(1092,3137879),(1093,1711436585663029308),(1094,15571001497),(1095,15571017941),(1096,61147063939552277793436336136187527174),(1097,76775349875223930735091881),(1098,3449143),(1099,3137847),(1100,175926021529625),(1101,954858789118541908),(1102,1157527371097153594),(1103,3121521),(1104,1859748),(1105,102767107220261205470519354),(1106,9335178530960543547549),(1107,972895731307823254),(1108,16980074674),(1109,64684283659445641881469062),(1110,1071983720276500646),(1111,16980090952),(1112,1540279),(1113,3383679),(1114,3137895),(1115,3547447),(1116,92919806328904),(1117,9445872513898264363165),(1118,16980074679),(1119,120960977666261),(1120,9482675918508264145061),(1122,8560320693827207323812),(1123,238048294404128),(1125,292186494105866031838555324454),(1126,12617810083),(1127,103366039773347),(1128,3023205),(1129,4280113054992099213348),(1130,62266432020213634618753158),(1131,107900909459610304393134148),(1132,100616656674966),(1133,13171538285660035973212),(1134,14020088509750529646652),(1135,118761551593619),(1136,115154464449364470646194244),(1137,1711437685778587708),(1138,12617924645),(1139,1153061709319864540),(1140,8560329682331811217544),(1141,17114833112),(1142,1148518522240098454),(1143,8560320667435773747336),(1144,140204712984792),(1145,117108257243272),(1146,510088726914318432774606946438),(1147,12987070826229162180640),(1148,3137917),(1149,1148520721599053974),(1150,1720444884831887422),(1151,1139529467410686109),(1152,15369388201),(1153,138550948364349),(1154,1148557009979408572),(1155,16980000925),(1156,196270074167376),(1158,1711436584052031539),(1159,11437553315291949621270),(1160,3121493),(1161,37783433390979285311258656),(1162,4612208486565657632800),(1163,1720444882952634419),(1164,94905362591999278646181930),(1166,202317388120081),(1167,1720444883556819006),(1168,1441221703773913143),(1169,8560320698775009304709),(1170,139102919499972),(1171,1031417234541576325),(1173,37783433390988081270030361),(1174,170978219360312),(1175,4280108551391330885673),(1176,7708197100478817945883887129821220),(1177,382846104527773721),(1178,209461126332472),(1179,4612208495361750663223),(1180,563013729055604791),(1181,93695551328666912121307177),(1182,12101460469257546833928),(1183,8560320698772056490117),(1184,12282282134),(1186,119859250946199),(1187,10920940896786378334213),(1188,855784546461098147),(1189,8707903660214080315556),(1191,693272114366956623696335413268),(1192,17181630617),(1193,968378385771675801),(1194,6004286544414497384992708782923784),(1195,15571017881),(1196,10330559518033678876692),(1197,202317522337893),(1198,7969961829224420925593),(1199,881448370804924730888380129353),(1200,139654956818558),(1201,16980598910),(1202,26598581893029859986423816),(1203,2048741269480695367717670613098518),(1204,968374537145335955),(1205,1585317652275470368),(1206,2695489),(1208,31434358958469620064059400),(1209,140754468700348),(1210,1445706063827042336),(1211,31434285171493325225852936),(1212,1040435979809603753),(1213,238055072448572),(1214,886400735277397600363541504038),(1215,1031448572636504228),(1216,9371995421074818834541),(1217,93694961032856553415655449),(1218,19275996696640531701791573239889805380),(1219,209464213700688),(1220,37783433390988084223017020),(1221,1333105624627839001),(1222,37783433390988084222959676),(1223,102763233088753752615854100),(1224,3210003717242388480025),(1225,12544348968460132958228),(1229,99135754527523827993419784),(1230,1139529467276443805),(1232,1144031965311123575),(1233,1144040761404145783),(1235,19608222541185615862841066156418711620),(1236,255044061096568095640633548868),(1237,14093884498194169839678),(1238,12618104421207048380486),(1240,999917878962176023),(1241,1071984270167023814),(1242,9408884439714182324393),(1243,202317388120137),(1244,743181909715239045),(1245,103367511405016791560798230),(1246,9408767324130752200838),(1247,103368729025237493704482898),(1248,824246703007883400),(1249,127558852665510),(1250,8191327264458147045523),(1251,93697322468299567371010086),(1253,14020097521899197399100),(1256,1148555359906414687),(1257,1148548761762881719),(1258,3023177),(1259,252563344724350988826827685894),(1260,170978219352120),(1261,1720444884832018494),(1262,139100905734168),(1263,12617965732),(1265,139100503080984),(1266,1458213),(1267,139098421903384),(1268,140751851389080),(1269,1445725307562418238),(1270,572013781551898680),(1271,202326180470888),(1272,15053020596840490975298),(1273,2576168112700718162342902378414150),(1274,9371999959316109738182),(1275,115460311799385593230114870),(1277,16980041800),(1278,127557711855768),(1279,4685936897923196837929),(1280,1026938368556343333),(1281,1720444882482872379),(1282,1035932928931324066),(1283,76774833298840821064843447),(1284,8486326530506013057174),(1285,126034796825896133218549796),(1286,6937351642940008279125071646613529),(1287,202317522083881),(1289,1932095923363184672),(1291,382846104661991449),(1292,572004985593094200),(1293,69824827318328),(1294,2924873),(1295,131407546204334),(1296,10921296707546226434056),(1297,107598678076773038304280617),(1298,210015244443707),(1299,15975704583742643576840),(1303,17614157418716658457524364714881187846),(1304,819753549344833590),(1305,408356786708679258467138400935672149049348),(1306,139102449541204),(1307,139102449492052),(1308,1153060609606779037),(1309,210563859578984),(1310,309521886338983395354844201020),(1311,13134604256868827963428),(1312,202317387866153),(1313,10920940921526396723238),(1314,139103053742263),(1315,9297717506236679004185),(1316,210015244574779),(1317,1053962173263708200),(1319,1720444884832075863),(1320,16980041885),(1321,115759148765143262890180658),(1322,1044962122310926447),(1323,15237560108917600051250),(1324,1720444884832141391),(1325,1441184870067273775),(1327,193519952715808),(1328,9224173766658688598148),(1329,10330573028833030774791),(1330,12986931216290182504480),(1331,124828306039557326075617339),(1332,175930383753272),(1333,6004182572265815237814016784400425),(1335,1441185969646010393),(1336,1135035763589218428),(1337,14462814868371346866222),(1338,65968943141580608600962709089834647558),(1339,52177918776150750486774610029258719250),(1340,564532698138107373520033136656),(1341,193520221225039),(1342,1769964133593341970),(1343,93695551328668561455898665),(1345,806233403942797336),(1346,806227905982005272),(1347,732891937652797088204681568264),(1348,386269332112023689264839770128),(1349,104465887019047),(1350,107598678076774687773073476),(1352,15385147574505182036028),(1353,37783433390979285177008160),(1354,37783433390979285177008153),(1355,562996686625251353),(1356,12544348966810663723028),(1357,1540133),(1358,127246379012688372812259396),(1360,1499300),(1362,232759024658453856363122933785),(1363,4612235521360581492796),(1364,37783433278387097147310140),(1365,59157542118928731860879056489618776132),(1366,13171538285660035973180),(1367,107599010154195162095173673),(1368,309521886338956369908386463785),(1369,77380587633866129220010188),(1370,209464347951208),(1371,38388006981260940847939644),(1372,37783211994021603643424800),(1373,1153061709118554207),(1374,124809067012292),(1375,1720444884026581075),(1377,9224227824150619857043),(1378,3394597266466101755936),(1379,4612235521357762756640),(1380,3023169),(1381,176478864867408),(1382,3984965138267136032800),(1383,4612154436773260787744),(1384,1441184869865938975),(1385,1135009372893569078),(1386,37783433363966485653487676),(1387,837762450497617978),(1388,1044962122512515238),(1389,21103888029797014894022287324554649670),(1390,120960776315059),(1391,124825944775242850415198246),(1392,17181745321),(1393,111527760786504077349240902),(1394,194067963510816),(1395,6004286544414497461562149389467673),(1396,6751994776916955832345),(1397,633902378359559075308209897504),(1399,35667370430758769427873862),(1400,17181761705),(1404,76776124602451728082288798),(1407,1126029114962755762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2487028,get4 s2487028 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2487028 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b42062c0c5075d 0xfa424e8529918e 0x55c04887e30502 0x2a224ec0a10ed6) (w 0x2843b581570782 0x2a643f867b0d9a 0x12dc428c5130a61 0x23262c581ca9187)) (q (w 0x66c46484c10fa9 0x1f5425a88509193 0x23243d081b90fc2 0x1f5402886a290a3) (w 0x2552464c1b90fc2 0x184c46487a1009e 0x2a4215843b10a2 0x193c34686b71116))) (q (q (w 0x19dc33c88710c72 0x1f443eb887f0cea 0x3341e080630e7e 0x55c14083eb07d2) (w 0x227420380a10ed6 0x28604887e3093a 0x1c6423985470b55 0x213c35386a510ba)) (q (w 0x11b41c18063081a 0x2a617384bb09de 0x14ca066c9870b69 0x55c56743c189de) (w 0x95414683e98502 0xfae1b38aa103ae 0x2443f1886f0ed6 0x15e43ea84ad043e)))) (q (q (q (w 0xc041d8449d8142 0x37c29f85490fba 0x9e412c85ad017e 0x2a8411981d715ae) (w 0x1aac2bd83c9043e 0x257c36c87190daa 0x13bc256849d0fb6 0x2b843ef80910fc6)) (q (w 0x2bc43f085790faa 0x228a24ec0630142 0x9e406646d5881a 0x12b410f80630466) (w 0x1f6c1b3840d0af2 0x1f8c05087d510de 0x2443f184f70122 0x21461b380cc909f))) (q (q (w 0x2842bc84ad15d1 0x1e84427876b0c6e 0x184a050c7d5093a 0x111a215c42b0846) (w 0x14c215849d8c92 0xc041b3893d0a26 0x213e43886ac8c93 0x97c32885110921)) (q (w 0x231c34944918536 0xb844d48313087a 0xf442ec836f0752 0x1f8c1f2828106ce) (w 0x97c18084b90122 0x194620180a10f72 0x1f8c328840d0fb5 0x1a4432446518122))))) (q (q (q (q (w 0x152424c8aef0dce 0xf4418084b90a8e 0x153456f464986ce 0x19242d786270e26) (w 0xd9c06684f509ce 0x18c39f87d10fae 0x194414083d10ae6 0x1ee40d284b90602)) (q (w 0x189e04887e30142 0x32417482e308b5 0xec44d68499071e 0x1c64355886b0d4a) (w 0xf4418085730e26 0x56416742e986e2 0xa5c171861308b7 0x2164568893b071e))) (q (q (w 0x1ba4370885b116e 0x151c2c285870932 0xdc417485af121a 0xa0431383e50fb6) (w 0xc0412f865107a2 0x1f443eb81a50972 0x2443f180630e7e 0x189e05087b90ae6)) (q (w 0x1d42324c4c30af9 0x8341f2800902e2 0x130c22f8649094e 0x2a61b880a88ca3) (w 0x1f8c1e483e50fb6 0x1f8a370c7df0122 0x2a61e880910152 0x1002374c5f510dd)))) (q (q (q (w 0x100c37b83a90dae 0x186406685330a8e 0x1f6c27783670502 0x2443f180630152) (w 0x194437087df097e 0x7143a083ab060e 0x2a631387e10142 0x10343ed83790bb1)) (q (w 0x41c10b89c68803 0x5340ac80490c3e 0x2b440e7801d1186 0x216c32a86b7059e) (w 0x1c4c38f871b10ca 0x7612f81a50ae2 0x2b4414b81590c25 0x184a083c2c7059e))) (q (q (w 0x21340e7813900a6 0x21ac32782450492 0x41c339867710ca 0x24342d785470b0e) (w 0x33427384f5003a 0x1f443eb825f0502 0x100425680630e7e 0x6942b880910fc6)) (q (w 0x2843dc84c30fc2 0x1f741f1857d06ce 0x13bc066401d8152 0x1f7c256806306ce) (w 0x1f8c200801d0d2e 0x1f741f1857d0122 0xe3a00ec76b0152 0x216c08340a990b2)))))) (q (q (q (q (q (w 0x1c04203840f0b0a 0x139e29980cd1312 0xf943ee86d50fb5 0x186604887e307c6) (w 0xf8c313c4c70af9 0x8d234bc7e10ca3 0x17642af837d15ae 0x16d420687db07ca)) (q (w 0x2443f180630c6e 0x15ec57086188bb3 0x1f8c14085d88c33 0x213643886d58122) (w 0x1dac00e87a10cea 0x2276264857c90ff 0x2443f184c90ba5 0x117c18384a29147))) (q (q (w 0x142c2be87e107c6 0x14bc25684b50fbe 0x1f443eb84e70742 0x1ee403187410e7e) (w 0x2443f182810142 0x23dc3ed474186ce 0x1f8c2be888d0792 0x154c3ed48c78122)) (q (w 0x114c4af847308ea 0x131c26487e10fbe 0x154e03184ad0aea 0xe3c2c282e30855) (w 0x10341b88741088e 0xf8c3ed81590fba 0x15f444688c70792 0x18dc16382970aa6)))) (q (q (q (w 0x1adc366861906ce 0x1c6c38e86a50db2 0x1cfc3e887d70e32 0xa0405087b900c6) (w 0x154e36a80910fc6 0x18662398a1d0625 0x743d0887f0aa5 0x100406645538ed6)) (q (w 0x2443f184b100c6 0x1f8c14083e306ce 0x237c56b44018122 0xb9c3ed83e509d2) (w 0xf44180861905c2 0x228c1b384010fba 0x114c05087b900c6 0x22343ed44018962))) (q (q (w 0xf44180861905ce 0xd9c258845300c6 0x13a44ab87dc89d3 0x1f7c20084ef0fbe) (w 0x1ab2200c0910fc6 0xba42ec44e9909a 0xa0427489bb047a 0x1cfc3eb840d096a)) (q (w 0x15c404887e300c6 0xc041e880a10f72 0xf9444e423d8fba 0x255c200823d0fb6) (w 0x1a5c11ec4010992 0x1006370857c85d3 0x122c2da82e108a9 0xdc4140819309ee))))) (q (q (q (q (w 0x117c1f287db081a 0x1f741e884010c92 0x8f43f084c705d2 0x154c04887e300c6) (w 0x763b5801d0f42 0x1f5211ec8710c99 0x19dc43c801d803a 0x1f5402a81cf0c9e)) (q (w 0x1ee413184ad034a 0x2262174c01d0142 0x100600e864f0cee 0x1f5420081851315) (w 0x1f8426187df003a 0x2a1c07b440185d2 0x1c0422ac6110caa 0xf740ab83670a66))) (q (q (w 0xc6a274c05504c6 0x11522a9c53313aa 0x13a4200445584c6 0x130c3ea87df09de) (w 0x1f8c25682e90fc2 0x7405087b90122 0x2dc05c85fa85d3 0x90430f80f50803)) (q (w 0x11540e7816702a6 0xa5c13186110caa 0xfc408a41538532 0x4561ba80ab0726) (w 0x1f7c18b82ff0e89 0x4542fd81870052 0x18d431d860d1316 0x8fc3f0840101ea)))) (q (q (q (w 0x18c0d2819d0482 0xa641c18263038a 0x1aa4349829b0fca 0x1ee400e805502a6) (w 0x1f5c3e8873f0142 0x55c4a740298c82 0x7405087b904c6 0x98c075838a81eb)) (q (w 0x3ae00e80a10f72 0x3d4075815701ed 0xa40e786530c7a 0x1b4434982e904c6) (w 0x1ee400e805502a6 0x1f5c3e8873f0142 0xa40aa861e8053 0xa5c14c81530da2))) (q (q (w 0x1f8c39f87d10fae 0x15405087b90122 0x28ec2ed4029803a 0x740148a1681d7) (w 0x3d6174857c8053 0x18e40ab80c701ed 0xb1c1ef86770fba 0x2443f182810afa)) (q (w 0x1f6c00e80a10f72 0x98c17480550052 0x456050801d0f72 0x13bc246858d0fc1) (w 0x13a406385cd09c6 0x3d41ef87dd02ae 0xa43ed8115052e 0x1ee413180910fc6))))))) (q (q (q (q (q (q (w 0xf7400e80550142 0x10e2014c4c1003a 0x5241d180f587ee 0xde41ef8209114e) (w 0x17743078448822b 0x3dc308872c82a7 0x187a0b3c15711fa 0x10342244217842e)) (q (w 0xa43ea423f87b2 0x9242a784988053 0x1ad435888b70d3a 0x13b424c42e98ae2) (w 0xec42a8854d0492 0x31c1ea830105d2 0x52407142e98ae2 0x6840ce885e86eb))) (q (q (w 0xe2e28b8612833b 0x216420688dd1531 0x1afc21943b190e2 0x160c2c285870c06) (w 0x113c55c85af067e 0xf64206823f029e 0x19dc31c867510e2 0x55c167867b0d9a)) (q (w 0x53c44787da829f 0x1ee400e82810756 0x18c04887e30142 0xc4211fc7d70fa2) (w 0x228c55c84e7087e 0xf7c11f84ad098e 0x1f5c1d5814f0fb6 0x1ee4031873f0fa2)))) (q (q (q (w 0xa43d082810142 0x2443f1801d02ae 0x31c1e980f6829f 0x19dc31c814f0fba) (w 0x2843dc8157059e 0x2443f18281003a 0x8fe43b801c829f 0x12b445181ab09cd)) (q (w 0x18c39f87d10fae 0x2843dc80910fc6 0x6ae2be80290f42 0xa5c4c182190179) (w 0x103c34c86130c56 0xd9c1a1844f0846 0x13407981571116 0x1f54063884b00a2))) (q (q (w 0x6ac1e483df0fba 0x1cfc3e887d70706 0x53c05087b900c6 0x21c433986ab10ca) (w 0x1b3433b86390cea 0x740ab823f0cf6 0x162026c0910fc6 0xe3c14b8299061e)) (q (w 0x14fc2a48247011a 0x243422780b901da 0xf6420683b10b5e 0x1b340ab804d0fb6) (w 0x19ec432885910e2 0x1f5c11f86730cea 0x1ee404887e300c6 0x53c014801d0142))))) (q (q (q (q (w 0xde41ef83a28053 0x1f8c1408028809b 0x216c49040298122 0xa2031c71f00b3) (w 0x2843dc801d04c2 0xe3c2a485b2803b 0x260a014c87110b2 0x153c24b40918a96)) (q (w 0x412050c93b034a 0xbba05ec109027a 0xc2a076c5f70d02 0xd9c22340f38846) (w 0x6ae0c788cc829f 0x8fe2cd85a514e1 0x2b6c2a3854d13e5 0xc042b583d10852))) (q (q (w 0x22cc21785dc8623 0xe84389836306d6 0x143c28a85630b5a 0x15ac27784bb01d6) (w 0xcc16e433f8b06 0xf6c24382770166 0x168c26a84dd0ac2 0x129c4fa84a30376)) (q (w 0x2ce113845f0986 0x2002088c111088d 0xc1c44943638f22 0x17cc157828a86d7) (w 0x270c06f823306d6 0x96402184c715e2 0xdae0dc821f04aa 0x6440c5855514c1)))) (q (q (q (w 0x3f418388e9094e 0x10c263857d1156 0xec60dc821f04b2 0xef42db85e51125) (w 0x96412a836b0762 0x2bc40dc89c3043e 0x129a1b5c4c70afa 0x117c0ca818d05b6)) (q (w 0xef42ae82588763 0x6e426385b7094a 0x9542f28522877b 0x25a21f8c55d08ca) (w 0x6e41f8442f8456 0x2640ee43f195e2 0x8a416d409983b6 0x24ec34a85ae8873))) (q (q (w 0x24e222ac21504fa 0x504072448d8aca 0x44c2c8826c8283 0x13a631186450c26) (w 0xb5616a82d1072d 0xe5e3bb83cb0ef1 0xe5c1ec83d31059 0x114c2578496872f)) (q (w 0x854151824c89db 0x1c9c55f83ae849b 0x13b437386e30d66 0x238a28ac4290a22) (w 0xd742f4454f90e2 0x159438a455186be 0x164622985bc8b1b 0xaa430f842d0bb9)))))) (q (q (q (q (q (w 0x13bc2c842a98ada 0x17cc2bc45918ac6 0x173613087ce8b7b 0x1c9c12b828d123d) (w 0x13b428a86e3017e 0x4ea276c5110ad6 0x10a427685110336 0x238a09dc3710ade)) (q (w 0xb0436e44ed8502 0x100c51c87848583 0x289410a8a528a2b 0x64411c45d98b1e) (w 0x8cc11186f10bef 0x1e1414485fb8cc6 0x18ae4f582ca8c23 0x78231ac2830465))) (q (q (w 0x142c29746378422 0x158c2778ab68c7b 0x194e11188ce8c83 0x1a5633185f70dd6) (w 0x1a5e0c581910d81 0x2a0a354c5890039 0x8e4119818b0322 0xa7428c85da8d6b)) (q (w 0x51c1f746bf8ad2 0x6e4252825504b2 0x2b605681408dab 0x9620a0c4f70731) (w 0x14dc2d846e18372 0x156c1d345b18b6a 0x8a44a445b59246 0x129c28f83f08dc7)))) (q (q (q (w 0x1642373c1b90952 0x95238ac4ef155a 0x84239fc1b5056a 0x6e40edc1db0132) (w 0x158c14083a08e83 0x5c367858106ce 0x26323a2ca610d72 0x26223e8c4ef0976)) (q (w 0x20fc1b384f7096a 0x2b438547d18fa2 0xabc26f85bb0e17 0x16242b0801d08d6) (w 0x232a3eac21f0b02 0xd9c27b8301096a 0x14e42b18837107e 0x20423ebc7d10a6a))) (q (q (w 0x120c45c87dd8e2a 0x5f43ea87d71003 0x6e40cd81930316 0x114c27988ca8faf) (w 0xd9c2b78301096a 0x204c42288411076 0x198c1be82790fae 0x1d140dc819b07be)) (q (w 0x62c0c88193008a 0xf1a3ebc5f3043e 0x37c1c085bb0bce 0xc243a287d707ce) (w 0x87c2f980450372 0xf9e0c981910316 0xd9c25a84f31595 0x211442081570596))))) (q (q (q (q (w 0x12d41f445e79026 0x1f442b1883f06ce 0x1f543e8c80107d3 0xc1c13c86e70bce) (w 0x1d1406f80af0466 0x96412a8043051a 0x62c0c8819307ce 0x17cc10f8aa102fa)) (q (w 0x9843df43e78afa 0x1d161408ace8dcf 0x1f241b381570976 0x9843e647d584c2) (w 0x12ec48485908faf 0x1f243e5836709de 0x64c0be86e704c2 0x1bdc2a38a0a8b23))) (q (q (w 0x13bc25d85330742 0x1f24400c3670ac6 0x64c13087d5057e 0x8d23eac6e702fa) (w 0x2b4c1d0484d844a 0x8e42b182610506 0x21e61b382610f0a 0x103447b80290d8d)) (q (w 0xbe427187c50aca 0x122c24486f105c2 0xa62ae82250446 0xa0443c87c9046a) (w 0xf24130836702ae 0xf9c37387d70faa 0x1f221f3c5f30afa 0x1644130828110f2)))) (q (q (q (w 0x13242f987d70dce 0x1f423eac3e7098e 0x8cc13c85e70b12 0x95414682af003a) (w 0x13242f9817d03ae 0x179e550821f098e 0x1f46021804504b1 0xf9e1f385e70fa9)) (q (w 0xe941d1834705f9 0x179e36d85b0868f 0x2a354c6a90b59 0x16d423084190826) (w 0x3322dac92305f2 0xb7236dc367081a 0x8d23eac18b0322 0x21fe1be87d50abe))) (q (q (w 0xa0c00e85890741 0xd9c2b187650d6a 0x8d2451c2810ee2 0x15943bb85b5150a) (w 0xa2c27b884d1312 0x22e60c9877f0eea 0xb431bc8570c6d 0xccc18383b90be2)) (q (w 0x6cc2ce87170a3a 0xd243a081db0a0e 0x117c1ed848b136a 0x162445c84b50efa) (w 0x1d944268283003a 0x64c26486b5113a 0xd9c14088a30ef6 0xf9c39887710efe)))))))) (q (q (q (q (q (q (q (w 0x179c4af41b38be6 0x1dea0edc563081a 0xd260d98ae11146 0x17ac2f4814b086d) (w 0xf9e1b389088773 0x14aa2f3c56712bd 0x1044559474195c6 0x52c21b8329066a)) (q (w 0x1d0428585eb0bd2 0x12843bc856f0602 0x12b41f385e70eee 0x16543bd84530af2) (w 0x1dec279877106ce 0x1df457083490efe 0x2aaa1a4c1b315e2 0x16cc38c86a50db2))) (q (q (w 0x215e2858aba8b67 0x228e0ab83671599 0x7445cc27b09e6 0x231e256828d055e) (w 0x231c12a81d71541 0xd2440987d7043e 0x17a2463c1b30af2 0xcd4464c4d9086e)) (q (w 0x394057856108d6 0x62c12a8259056e 0x2b8410f823503ae 0x232e2ca8af10af2) (w 0x135c144841f0b89 0x75c23589df0656 0xed412c85610362 0x15e457083bb086a)))) (q (q (q (w 0xf7c10f859515e2 0xa2420f48cd8af6 0xcd426a85c50b8e 0x17a4467c5210656) (w 0x232c39f83df119a 0x6cc578857b043e 0x83c46748dd8b2a 0x233e2ca85ed0bd2)) (q (w 0x1f1a46fc2610f89 0x98430848e984c2 0xd2446388dd11ef 0xf7c46688ce918f) (w 0xd2413087c91196 0x231c4208af10af6 0x19c2463c1b315c2 0x9843e548cb8bee))) (q (q (w 0x9e414186a8919b 0x16241f487dc8d53 0x95414682af003a 0x87c550817d03ae) (w 0x158c578857915c2 0x164443c86e687d3 0x16a4578834907d2 0xfa613c88c70366)) (q (w 0x164411c47dd9162 0x2bc41a483e90fba 0x26121f4c8c70366 0x3c417385470a92) (w 0x158c37388df081a 0x12b41f540f189de 0x9843e4821f101e 0x2b842bc88c707d2))))) (q (q (q (q (w 0x1f220d9c3490366 0x51c12a434984c2 0x9843e143e984b2 0x98439843eb8eea) (w 0x114c4be45918e7a 0x56422747dd8962 0xef42be487986d2 0xe0406f83c6877b)) (q (w 0x50e0a182ba918f 0x1e121c4c0110711 0x153c39248cf84c2 0x98430885f48a9f) (w 0x88411a48dd8366 0x24262d485f491bf 0x141a3ebc8f70fad 0x144418848f789aa))) (q (q (w 0x3c43eb490b896a 0xf7448588e90942 0x233425a8ae10692 0x1b9c2e688dd15e2) (w 0x157c1df40f18366 0x21ac15582548693 0x173621483428557 0x89c0da82ad04a9)) (q (w 0x26402f81dc855b 0xc1e023830680bf 0x27d419584d505f5 0x22aa17dc45f0946) (w 0x13fc2e346e78fa2 0x22ae2628ad88faf 0x10a455248cd8372 0x114c258847491bb)))) (q (q (q (w 0x194c2fb86c091d3 0x19dc166491b8cc6 0x203c4858836923f 0x5400986c09253) (w 0x12e4174493d9056 0xa3c22a42e9834a 0x12d418944558b12 0x2f4073494386ce)) (q (w 0x2a6054868a817b 0x70a073c1910469 0x16c49381e1040a 0x13c025821683c3) (w 0x20ac005893c840b 0xc260238308842f 0x201211fc5a3047d 0x119438b45a38fb2))) (q (q (w 0x1c3e2ce870e8d17 0x3c2312c03f0c49 0x15b412640f181d2 0x179e25885e6849b) (w 0x2aa174c26305d1 0x161c55440ab8432 0x1c5e2b18aae8433 0xec21c4c00f0711)) (q (w 0x1f4446a43b1898a 0x23563c78a88900b 0x1632076c2d101d9 0x158c38a458d8796) (w 0x1fd61ab87f48e2b 0xfb249ec5631561 0x15c405043ed87ae 0x25262b98a0c8143)))))) (q (q (q (q (q (w 0x10aa01ec03d0339 0x158c1d0419d86ae 0x33e1a980ce8743 0x76a215c3590fd9) (w 0x15ac2ec41db8962 0x115612f84548bb3 0x234a102c0390409 0x159c32547ed8982)) (q (w 0x234e2b38a9c8c97 0xc320cfc4c1033d 0x15942d9430d896a 0x3ce1bb80f28b67) (w 0x60a131c26314e9 0xb5427541838982 0xbd621482f485ab 0xdde281832b0a11))) (q (q (w 0x180434285110605 0xec2248447011e 0x80c2f0813906b2 0x1c74366830b11fa) (w 0xeb438c86a5071e 0x1aac1b8856b0852 0x1c4c4598a4f0796 0x10342b285830b5e)) (q (w 0x16742cf85a28077 0x2dc055408f8b42 0x80e26383bc8157 0x2b1a181c265093d) (w 0x6143f6430b8502 0x57e12f815e877b 0x6b2186c5650619 0x159436d41ad84c2)))) (q (q (q (w 0x4ee1e5813a893f 0x1712014c21f0051 0x2952275c9630822 0x1c07145038336) (w 0xde43818149068e 0x3dc32f824a81c7 0x17b42d0801c8a13 0x5a300c28d051e)) (q (w 0x197e33186530bee 0x298419983310b4d 0x169e20785b08663 0x18c433944f989f2) (w 0xe044e2463194de 0x1b6e1118a308d0b 0x158c27d81850cb5 0x1c2617c87088cb7))) (q (q (w 0xef62b382e70779 0x1cd23f6c2210465 0x25403542a38546 0x1eda035c12b025e) (w 0x14c4cd40959216 0x14d429f85ac8257 0x171c1a685c8825f 0x1cd62f98595069b)) (q (w 0x11f24a6c3e3060d 0x1304407494f89de 0x2543d94957897a 0x211204ac7a70f5e) (w 0x12ec3d8495f9216 0x160c47e496992ae 0x25f61b383a092df 0x90a4c2c5110c81))))) (q (q (q (q (w 0x253a121c24b0a8a 0x12f42b1818705da 0x15942b1882e830f 0xe7443988e28497) (w 0x103455c42ed8502 0xc1a2a2c2810aca 0x17cc2f44987911e 0x26361af835d1056)) (q (w 0xf9a494c929107d 0x55c27843e78976 0x2484439839889e3 0xa3c04785f0932b) (w 0xd7c4d9408f851a 0x128c0e1499786b6 0xd7c2ae821f0446 0x20aa0e1c35b0106))) (q (q (w 0x16242c185a313a6 0xcbc1ae832506be 0x236c2f345a3865a 0xa8a46dc563081a) (w 0x88431a42a3842a 0x7bc0b982369333 0x884041832f04e2 0xc944cc83629337)) (q (w 0x9624cfc32d065e 0xd7c04749a581a6 0x18c2047c35d064a 0xafc0a949a98536) (w 0xa0449e49af8586 0x15442d082b8936b 0x2041ae835f0bde 0x265a4e2c82b0106)))) (q (q (q (w 0x2b2429849978986 0xd8c4838826938f 0xdc41738111081a 0xcbc192886f1032) (w 0x15ec1e4821f065a 0x265c41083670852 0x1dd24e4c90b1046 0x159c40c49cd84ca)) (q (w 0x20844e6886f1392 0x20244858823132e 0x273e27b849e9393 0x1dd443788191012) (w 0x1654132882704f6 0x20ac4e985510fb2 0x12b41ae835f1392 0xf8c4e645518af2))) (q (q (w 0x15462bd8551103a 0x13bc1c789110b55 0x1f0a488c56505ce 0x1b422a8c55104be) (w 0x175c3e18343144e 0x60c2f7882b0536 0x15450b8157051a 0xf8c40487750982)) (q (w 0x82440c857b0792 0x15441ad835d06be 0x2a840be89768307 0x15411982790bdf) (w 0x12b410f85511012 0x27263ba81570af2 0x209c2b285a3154d 0x202413c828906ce))))))) (q (q (q (q (q (q (w 0x272443788191162 0x28ba4e4c579095a 0xc6c08883ed00a6 0x212c41082e70ace) (w 0x22543468881132e 0xfd417a88230a1e 0xd9c485831506e2 0xf9440488190982)) (q (w 0x15443f5874b06a2 0x60c40e84290792 0x1aac4a4431b8536 0x273644c867310ca) (w 0x10a414d831b0eea 0x15444e487c3138a 0xd8c2bd8183103a 0x60e196832f064a))) (q (q (w 0x2adc29686df1105 0xc6e28884b709ee 0x722a8c17d0e29 0x158c27789370fda) (w 0x28944cf801c8dbf 0x1bd410488b3103a 0xd9c1de85331032 0x208425e84f31012)) (q (w 0x17cc415835b06ba 0x166c4cd48838306 0xaf412f89ff003a 0x20ac04180810f86) (w 0x265c41181830be6 0xc2a441c8b11106 0x14cc29e854b0886 0x21c435b893b0b62)))) (q (q (q (w 0x19cc33a867910ca 0xc6c415808f058e 0x1f0c12f84f7096e 0x220c41382811162) (w 0x265c36f8820811f 0x1f0c12f808f1046 0x23e44188271162 0x97c404836709cd)) (q (w 0x9e43f5874b06a2 0x20842b184bd011e 0xc3c404431b932e 0x12ac23e819b039a) (w 0x1c6422886550db2 0x16b449e8aa70e3e 0x158c18d87c30b46 0x23c13c835b06be))) (q (q (w 0x20840c284f3097a 0xa241b141cd932e 0xc940e6831b904e 0x736047832d065e) (w 0x274c3e1825f125d 0x24f2221c35d06be 0x20ac22187d90b12 0x9e42298563130a)) (q (w 0x73441184b7011e 0x2a9c1b388088887 0x208c25b808f04f2 0x1b7e3ec8589039a) (w 0x65c3a5c37d05b9 0x22342e188c1031e 0x101c51945c387ca 0x251c48e817d081e))))) (q (q (q (q (w 0x193c35b8aa10b62 0x19e43e1865910e2 0x21dc33486750cee 0x170c3ba826502ae) (w 0x1b7c2b2881909ee 0x1fac3a683510fb2 0x12dc04782790306 0x110c41081cd1046)) (q (w 0x60c14183628307 0x23c196832f064a 0xcbc192808f0636 0xf941d4408f865a) (w 0x73627b85ac8307 0x270a01ec03d0491 0x23c3d581b9098e 0xcb618083ac8637))) (q (q (w 0x11d21a8c0a310bd 0x12ac256845113ca 0xd6c1af81b91386 0x110e10f808f0f56) (w 0x19a62d1858b0e29 0x1b6433484431045 0x168c27785ad0e32 0x240441044438ac6)) (q (w 0x87c04787ab0886 0x168e27b8ab68887 0x1c5441184c70945 0x15542ac823502fa) (w 0x1f642c4835b06be 0x19a604787ab133e 0x208c36fc5f515e1 0x19a42f8882b1492)))) (q (q (q (w 0x13bc2d687131166 0x1eac1ae835f0ac6 0x20c15c85a9011e 0x1f642c480810886) (w 0x24fc3384443933e 0x157411182250386 0x1eac0c984c9046a 0x70e2218821011e)) (q (w 0x70a047c08f0f55 0x13bc46d41c38502 0x19a618089428887 0x209c41585951319) (w 0x242c40446718386 0xa144cd474d8ce2 0x209c0418081057a 0xc9411f86710b9e))) (q (q (w 0x10b431240818386 0x19cc1898343035e 0x2194028868f0d9a 0x90c28486650cce) (w 0xa6c2ad83c7017e 0x66c25182e70976 0x131c41087c307d6 0x208c4cb831b0b6e)) (q (w 0x55c338808f06be 0x2074104881907b2 0xd9c3ba835b06ba 0x6be10881de8107) (w 0xa6c108c9c70599 0x55c33887c307d6 0x8fe40483670eea 0x1e4414486531195)))))) (q (q (q (q (q (w 0x144425a823f118e 0x19c404788090106 0x209c40e835b06ba 0x234429540838386) (w 0x1444279823f8bce 0x131c41182bd86ce 0x15f44048821095a 0x206404183e3113a)) (q (w 0xd6c1ae881d0412 0x1d34041c671011e 0x36621480d886bb 0x364040824d0fb1) (w 0xd7c2db819b0106 0x1f0c14d808f06b6 0x19c41ae88230636 0x936263888c8103))) (q (q (w 0x20c1e980c70101 0xd74411831b0f86 0xa1c28285ca8103 0x176420187d90f22) (w 0xb9c1b885670222 0x202440c83c906ce 0x2043ba824d0afa 0x20843e184510aaa)) (q (w 0x265c18d84c70946 0xd7c214835d1046 0x23c1ad832f064a 0x20c33881c3104e) (w 0x208c18d87c28103 0x20433885690ada 0x20e11382588103 0x23e41d804d1065)))) (q (q (q (w 0x106c208841706c5 0x10642098a708387 0x20da18dc8330f36 0x12f45114325809a) (w 0x12f423a432f89e6 0x150429a832e86b7 0xd761bf8258865f 0x17a1afc045094d)) (q (w 0xd8e22f83b1127e 0x89c15683f106b9 0xab60dc8203098e 0xd7625d84ef1479) (w 0xd8a1bfc85d08e5 0xcdc5304363898a 0x2041fd80130016 0x1f342b9883a8763))) (q (q (w 0xfae2068910878f 0x224a042c0810109 0x20440244518102 0x14ae04088f488eb) (w 0x52333c0811379 0x20400940158102 0x2e040800a8027 0x16d2182c0810609)) (q (w 0xdd41df40818102 0x16d6201804c86eb 0xf0a338c4210685 0xb22071c37901c6) (w 0x20fa053c157014e 0x20da3a6c8370ade 0x20323bac7c90ae6 0x1e623c8c7bf0ae6))))) (q (q (q (q (w 0xea23d5c7950ade 0x15c43e647c38806 0x138c47347d9908a 0x20d42f988328fd7) (w 0x211c2b7883c900b 0x1f0e17087c29013 0x22ea3f5c4030fd5 0x11412d481992c6)) (q (w 0x11c1e1481d8086 0x89c47d48218086 0x118e23185609047 0xcdc009801505b1) (w 0x1baa413c2f905e6 0x20ae0058013002a 0x158221cc22b0871 0x10542e4485f8702))) (q (q (w 0x224e0da80849107 0xc6e1c181c30635 0x22ae0dc84391155 0x12aa45dc59d0e19) (w 0x1df2232c51d08ca 0x20e2255c7810ad2 0x202640485690ad6 0xfc2460c4f30c31)) (q (w 0x12a42ae8255041e 0x131c18443f1894e 0x231e17388e08953 0x24fa465c05b0209) (w 0x15b43b448d1898a 0x15ac3e348db8f02 0x1f2a473c9a10ada 0x23d64d185690ada)))) (q (q (q (w 0x14d417383d7071d 0x2ad42d648fb8a86 0x24f621b85f0925f 0x251e41683d11015) (w 0x251c1e583d71019 0x26363868826928f 0xd20b0c07902c1 0x23ba01ac19500d2)) (q (w 0x199c29540698362 0x6ec25348ef8fa2 0x266e2cf8826932f 0x16542bf499f8b3a) (w 0x26862618ad88aff 0x1adc0e58503141d 0x209a306c4c10c1a 0x5436749a38826))) (q (q (w 0x2124dec00b0026 0x4c37d49c382ba 0x21242b5883a938b 0xe940168346938f) (w 0x15a442249c98212 0x15b43e649e19092 0x168456149e59092 0x2c00a89c493d7)) (q (w 0x22aa20bc417138b 0x22ae2ae81b911a2 0x23463ce856b0f29 0x27ce41a856b1059) (w 0x15ea233c467132d 0x6441a349978bea 0x4d426749f9846a 0x133e0ae8474826b))))))))) (q (q (q (q (q (q (q (q (w 0xbec4b449ff81f6 0x130c17d4a0b895a 0x2164359869e85f7 0x1a7e1b887250e56) (w 0x28363d7803b0f59 0x6e44a684c707e1 0x28461de884087e3 0x20ba50ac03b0f6a)) (q (w 0x1fbc3a78833067e 0x204a19fca15102e 0xcfe19f880b0076 0x20b441d8387106d) (w 0x206c3f987af101a 0x163c14a833f0ea6 0x20d41de8842867f 0xbec19f87b7102a))) (q (q (w 0x287603b8060867f 0xa0c13c833f0039 0x25341f188b10512 0x4fc4dc433f87ca) (w 0x6f40dd82bb0332 0xa1455089410b76 0x17820ddc21f0466 0x17862148a031112)) (q (w 0x1ebc4dcc3bd106d 0xa540dd80bf0bc2 0x87c1198285003a 0x280e13c8a148377) (w 0x20ec41b8583070d 0x1d4c40d87f30f5e 0x8cc13c81bb1406 0xbec1f1821f0792)))) (q (q (q (w 0xf943c9894d07ca 0xcfe19f879d0f1a 0x2872501c03b0f35 0x18d411a82bb0056) (w 0x3fc0158060942b 0xcfa03bc077027e 0x544224433f87e2 0x28a64598a24943b)) (q (w 0x28ae41d8a250fc5 0x1e1e3ca8a250f0d 0x3824ebc35513ad 0x285407f4a2d8852) (w 0x1ed250ac21f04ae 0x1dc11a4a2f941a 0x28c601983a680ef 0x1e6451dc3010f19))) (q (q (w 0x29261f2882c947b 0x95a526c3e50f25 0x20e1138083140a 0x272a527c21f0b7d) (w 0x544309853b081e 0xb2c09589ad075a 0x216c43886910d66 0x289439687250e56)) (q (w 0xf8c3ca412b852a 0x28f4516469194a2 0x289439586b3147b 0x294445e801d0d22) (w 0x82c50a46918792 0x34c50ac5bb1282 0x2a840cb818f0dd6 0x1e541f1821f13fe))))) (q (q (q (q (w 0x160c13c8387106e 0x206c3f9880d1162 0x1a441f1883b0ea6 0x1acc1808a2c94a7) (w 0xec39588451026 0x22c400e8279144a 0x280a516c21f0c6a 0x1a445298a2d149e)) (q (w 0x4ac00e46918792 0x1d3c40b821f0c6a 0x20cc3c984290fde 0xc0428b8519146e) (w 0x20c413c84b90622 0x1a4452488b11016 0xcfc1e483e307ca 0x22f45278a2e8257))) (q (q (w 0x22043938a25003a 0x10a41b88301075a 0xf943d787a70f5a 0xf2409587b307c6) (w 0x235c23c412b867e 0x250228cc45305ce 0x29443ce4691940a 0x16bc42789ba91af)) (q (w 0x7450a8589017e 0x87c1e4863513fe 0x34c041484f8aca 0x63c0cb86c10516) (w 0x8cc0be85191086 0x211c25c821f1542 0x213c42485650f6e 0x235c5278849081a)))) (q (q (q (w 0x205441a83710602 0x211c1f183e5107a 0x20e19f83c90256 0x4ae2a385d1092d) (w 0x176c35f85170fe9 0xaec10381de892f 0x96a0efc227049e 0x772103c81d1126)) (q (w 0x56c4e141dd82fa 0x1740ae80fe849f 0x96e16e870680bb 0x14664d582bf0075) (w 0x1baa2e8c8f909d9 0x1bf235fc18b0322 0xaea383c18b0322 0x81a09fc13f02c2))) (q (q (w 0x174267815b03be 0x22f441d416181fe 0x58438c813f09da 0x7540eb86d901fe) (w 0xb9c2dd894108f2 0x34c2b384530962 0x5f40c986bf106e 0xf8c4068a491542)) (q (w 0x28920efc3e31072 0x20bc41982078ba2 0x294431a8a2d003a 0x4ec49444cf843e) (w 0x133c3c9821f07c6 0xf941e48aa10326 0x64c26787988ba3 0xf941e48aa10ba2)))))) (q (q (q (q (q (w 0x77e041833f03be 0x114c17383671181 0x58425684c91086 0xf9441a88150792) (w 0x1f7422b831682c3 0x1d4442184b105ce 0x21408b80b50ab6 0x66c0da81d503b2)) (q (w 0x16c360822b04b2 0xf2402e81610092 0xc041f288350ec6 0x250a024c8d9102a) (w 0x176264884305ce 0x14ac01a82e11285 0x1b04493825304a2 0xd6069876300d2))) (q (q (w 0x1f7423c819b03b9 0x210c22984b105ce 0x1a3c34e805d006a 0x26ec35686b10dae) (w 0xf2402480bf01fa 0x205418083e5106a 0x64c42185670f3a 0x20f41f288351542)) (q (w 0x20c0ef884707c6 0x10e44ae4035867e 0x109453240498abe 0x40c04b847480bb) (w 0x20e06d8069820a 0x26ba04bc2850461 0x10a43d68a0d081a 0x177a07ec5830f5e)))) (q (q (q (w 0x10a441c41618a16 0x76610f8082836b 0x1e5a0eec0db0609 0x242c3c6413b8276) (w 0x28f43c941df8f32 0x23f439586b304a3 0xc240ee89470f2a 0x1e32129c2950b1e)) (q (w 0x251c52887930376 0x2944129864903b2 0x6ee01a88bd003a 0x4ee3c9813b0f31) (w 0x4fc03c80610211 0x5c41f482550576 0xe8c019837d05ba 0x291445482350752))) (q (q (w 0x4fe528821f0fa2 0x15ec2fa80350376 0x10408241bb806a 0xaee069810484a7) (w 0x62c3ea82d90749 0x41411a80e70086 0x64c3a58346860b 0x16c02082350316)) (q (w 0xc5c15d8304862f 0xaf440642bb843e 0x87c09d8839105a 0x17d44948a51095a) (w 0x15f4184857b03ba 0x6ec15d889d0c4e 0x29442fa413b806a 0x4ec3ce80350af6))))) (q (q (q (q (w 0x4ee1eb8814806b 0x6ee1b383011181 0x7761a380330749 0xcfe206856508a9) (w 0x10e614d82950f71 0x1aea22ac1970de1 0x1dba22bc197031e 0x834253800902e2)) (q (w 0x151c1bf447988be 0xe3c47e837f8d4e 0x171c20184e30d3e 0xb9c1b884290b92) (w 0x103434f896e899f 0x8842dc452b8852 0x128c0b881be8b73 0x18b405d41bf894e))) (q (q (w 0x88445440038006 0x88450c801c8177 0xf8c3e382890466 0xbec48587ca8ba3) (w 0xa1c3f6462d8f7e 0xea2e8c5d10872 0x17443e6868f8502 0x17461f187c50f8e)) (q (w 0x26e2267c575099d 0x20b440686eb032e 0x2864356c2890472 0x8cc1108223003a) (w 0xa6c1f182890cc6 0x130c23c46b18ba2 0x14ae2b2852a88f3 0x1bac1c38197106d)))) (q (q (q (w 0x8cc11c82230502 0x1fcc3a9881b0cc6 0x1d2e42d839c8d7f 0x1afc13c85af0e3e) (w 0x20ec2c1840d0aca 0x284235fc82d101a 0x14ac0af884508f2 0x1d8e14d86bf0852)) (q (w 0x1afc3b1868f1025 0x1d2c39647638536 0x1afc3b1883312de 0xf242e8829b0d62) (w 0x174601a894d07c6 0x15742ac84cf037d 0x159c14482330472 0x25417d87b11416))) (q (q (w 0xa6c29584cf8f6a 0x1e7c3d687af0f4e 0xf8c1e480350ba2 0x101409a45d1929a) (w 0x9ec33788d30816 0xb9c39687270d3e 0x28942f08567097e 0x7421c87c90b1e)) (q (w 0x8cc10982210c5a 0x1f143e087bb0512 0x146209ac4290f7e 0x1f3420685650d3e) (w 0x1f1c3df8429026a 0x133a09ac25f0f8a 0x1ebc3d380fd0536 0xf2409a879f0f5a))))))) (q (q (q (q (q (q (w 0xd42e8894d07c6 0xc601882fc81fb 0x3f209ac18f08a9 0xef43cb40fd87ca) (w 0x10a40af879908f2 0x29343ca878d0536 0x25341f183c90f0a 0x1e3414d852a82bf)) (q (w 0x1e14526879b0f2a 0xd40af44558792 0x3f607e878301fa 0x15640df85750b91) (w 0x57e11982390aba 0x3f2267cae50685 0x23422740fd87ca 0x157c4d88246811b))) (q (q (w 0x19f434d42478426 0x8e433181348a33 0x163c28c41358512 0x9ec4bd4519803a) (w 0x1774295c1090e5a 0x7421c802b0b1e 0x8e411982210db6 0xb0c54845d18512)) (q (w 0x160c4d581530e4a 0x54c15f82c082a7 0xef43df41538b06 0xd44cb81350f92) (w 0xd43e2878501fa 0xc4c171816c826b 0x1b24459868d0bba 0xd9c4f8814f0d8a)))) (q (q (q (w 0x144428786250c0e 0xc540a8815907ea 0xa6c26084cf06ce 0x1a740b2414f84be) (w 0x177c3968729116e 0x53a0b2c29b0a22 0x1014215414f87ae 0xc541f681590222)) (q (w 0xa6c267836705ce 0x2ec28c416d84be 0xb0609a825f0536 0x69425b812b13b5) (w 0x225439386650d3a 0x21943398a688257 0xa6c1238906862b 0xb6a123c25f0842))) (q (q (w 0x42411183490056 0x91a1f6c2330472 0x91e00e825f062a 0x8cc33182230d59) (w 0x2ec21482470512 0x91e09a80fd0582 0x282160c9990039 0x12dc4ed812b116a)) (q (w 0x3f44cb40a18a22 0x53c3c64247848e 0x1e243c787330756 0x2204425816c829f) (w 0x159c17a878d112a 0x19242be8797095a 0xf2c1b881650f32 0x97c14d814f0f2a))))) (q (q (q (q (w 0x3f43c4878f0e66 0x53e1238793026a 0x4ac050854b1275 0x1e5c1de878c8143) (w 0xa6c05087990c92 0x91c3c9814f04be 0x25aa095c0fd026a 0xac295413587ae)) (q (w 0x88c2c786bb0bba 0x8e43318233003a 0xa6c07e89990512 0x4ac3c180350f3e) (w 0xb9c0548312829f 0x2b2444840a98976 0x7ec13d84f30596 0x12b43d88821010a))) (q (q (w 0x56c0ae84570abe 0x8cc2be801d029a 0x266414483ed0472 0x10b421487af0d0a) (w 0x3f40a78421084a 0xa6c39b87a30f52 0x4ac3c180350f3e 0xf6a095c0fd132e)) (q (w 0x117c0df89f509fe 0x29a43f1414f8986 0x88c16c415b873a 0x8e433182330066) (w 0x15ec02683a50b82 0x3f40b6c3791042 0x17443c241fb8256 0x241a123c7c70852)))) (q (q (q (w 0x1e5217ac99d0abe 0x2ec00e82f51436 0xc4e0fd812b01fa 0x7ec189825f048d) (w 0x1e0a0fdc0fd006a 0x7ec09580fd05ea 0x8d207ec0fd132e 0x4ae2af837d08ae)) (q (w 0x7ee23b853908f9 0x8241e1814901e9 0x59207ac04d0612 0x28612f829b0142) (w 0x158c12f84ef1329 0x91e144823882cb 0x12a41e143138f0a 0x3561c080d50afa))) (q (q (w 0xc5627983e70e45 0xf9e1ac83570bbd 0xfb633187070471 0x12221fac42d1439) (w 0x442230c46109fe 0xc5436744778842 0x8e435c817d0326 0x3f433186530bee)) (q (w 0x146625d866088fb 0x94417d852b8f2e 0x1cac39486b30d6e 0xa143c687950f0e) (w 0x9461f1894d0512 0x1e343cc82bd0f2d 0x15f444e84ad0512 0x3f423e82510c4e)))))) (q (q (q (q (q (w 0x77e0ef879484a3 0x11f412883d7115d 0xaf6254857c84a3 0x28d412883ed01f9) (w 0x28d41f6425184a2 0x1746347869488fb 0xe3a2efc65f07c6 0x189636c86a5110a)) (q (w 0x18b607e80350bf5 0x10342b280631395 0x8cc16d834880c7 0x108434286530bee) (w 0x272c38988b31356 0x197c2b2840d0502 0x17dc33186d28693 0xa6c1a446618ca6))) (q (q (w 0x29f21a4c0fd0c5a 0xaa616a82a90146 0x3f412885df0691 0x3f4128865f0ba2) (w 0xd26312871885ab 0x1f1c2e8c3e3132d 0x177e01a87cd0076 0x27c2312c9991405)) (q (w 0x1996089862d8c8e 0x101448c826d09a6 0x1a7c06480cb0cde 0x8542f085d90e5a) (w 0x189400e8a2b0b1e 0x204c41287ff0536 0x32641d83710852 0x2104065c5f515c1)))) (q (q (q (w 0x174407e80c90ace 0x134415440c98bbe 0x85448c826d03fa 0x9e422a8283003a) (w 0x21e44cb829b0bb6 0x19ac45986a50d9a 0x1c6438e8425085a 0x206c40681530e26)) (q (w 0xec03189cb0ea6 0x3242c1840d0aca 0xd42ef85d1128e 0x32616a827904a2) (w 0x21c427680cb105d 0x1744416896f0e4a 0xa6c128883301fa 0x32606480350f8a))) (q (q (w 0x824453814915f1 0x1efa128c2bd06f2 0xaa63e587c71216 0xaf611a819313f1) (w 0xb5618b830506fa 0x157c437889d0c5d 0x32407e83e505aa 0xc5e2fa84a0860b)) (q (w 0x197a22ac2210515 0x1ba2269c2790502 0x782064c0c9060a 0x2052004c0090992) (w 0x1b040cb8843062a 0x8cc11c822302fa 0x246a0f0c9610cc6 0xbd43ce430592c2))))) (q (q (q (q (w 0x3240f0883507ca 0x1f944cc879c83c3 0x10342d785890bb3 0xa2efc2810aca) (w 0x9ac13681e70146 0x1f941478589042a 0x200c3b080e91332 0xe3c013879d0502)) (q (w 0x174441e83711326 0x1c4c38c866b0d4a 0x103401a87cf0bbe 0x78442488350aca) (w 0x32441a813b0192 0x10aa001c1e10dd2 0xd942274035885a 0xd42ee40a38816))) (q (q (w 0x134431640358bb6 0x132423040c98226 0x78628085ca8277 0x118622f88ab0da9) (w 0x65c0c786630df5 0x19e4306877089a3 0x743be84c30d36 0x1da42ae82210142)) (q (w 0x277426889df046e 0x22c3b344d18006 0x1dc2045c00309a2 0x1ad2268c77b062a) (w 0x17863b385df93ba 0x22e001808b09a1 0xa543b488bd0039 0x22e001808b0536)))) (q (q (q (w 0x8ca268c2890d69 0x97c4f3460d8aba 0xc04586258bc2 0xb4423d87f68117) (w 0x14dc4c742d785ae 0x6e00d80b08a6f 0x14dc19d82d10069 0x18e41ec8a630722)) (q (w 0x19d433b88b310b2 0xf64227805d0ce6 0xdb44ba82cc8677 0x1b3404680f886db) (w 0x23633b867b0c72 0x191c10d811302dd 0x299c4f886990bfe 0x2dc1c2838d1162))) (q (q (w 0x19ac202840b0172 0x86e31c891e82df 0xcea1c2c1570f16 0xcee33d86cd02ae) (w 0x113c058852703f1 0x19cc05c816f06da 0x18e453186750cb2 0x19ec36680a30cee)) (q (w 0xf640ab827b0592 0x191429e8a7682df 0x10ac31183950002 0x1e7a000c50f0b1e) (w 0xe140d6836d8c22 0x28c287816f0002 0x19d442c866b054a 0x22cc2ed82a707ce)))))))) (q (q (q (q (q (q (w 0x18e4531858f0ce6 0x19ec366805d0cee 0x55c1ec827b0592 0x605d801d1162) (w 0x5be14a80bb0039 0x1e7a000c08b0002 0x99445882a581e2 0x6045800104c2)) (q (w 0x50e05a820b0285 0x2554105c0550f19 0x1e621c2c2890f06 0xa241c2836b13da) (w 0xb2433b864f0c72 0xa1400e829504f2 0x27c405c808c870b 0x191432385ff0c46))) (q (q (w 0x5ac0f481130c86 0x30448c826d0402 0x1e1410a890f0546 0xa9c2ed805d070a) (w 0x219433588b30d9a 0xf6416486730cf6 0xa542c7827902ae 0x1e243c78285003a)) (q (w 0x1e62046c2890e66 0x233c3c1836b0c56 0x9e40ab808d04ca 0x7414a858f0512) (w 0x60458001050a 0x21d2045c41d03c1 0xd242d541138502 0x56a0f0c2e702d7)))) (q (q (q (w 0xa0c4e588710cea 0x18a0adc77f04f2 0x56c45887690502 0x1dfc2b2840d0eca) (w 0x22c20adc0030002 0x743b283498506 0x56c14d82950ed2 0x225c153415b8006)) (q (w 0x222448b43858542 0xe3621488dd0e0a 0x21da1cac2811529 0x15941ca43e790b6) (w 0x173c0ad840d0b06 0x14b42fa888682b7 0x16bc38d86b709ee 0x15942e782bf0bae))) (q (q (w 0x244a15fc40d0b06 0xf640a982bf0502 0x15942e7800102ae 0xafe0ad840d0b06) (w 0x16ea1cac6350ec9 0x37c21783810286 0x8d40cb818f0662 0xe540a1c21f0fa2)) (q (w 0xe1c3b4877b043e 0x1db439785cf04be 0x1dc401d87790ee6 0x1dea01dc5830502) (w 0x17d41b38ae10742 0xa043b8803b0ece 0xc2c1815b057e 0x210201dc5cf0002))))) (q (q (q (q (w 0x204c2fa8ae1062a 0x56e3bf82650f6a 0x1f8c15fc9990f35 0x18d43cd4331852a) (w 0x173c00082210076 0xe1e50b88128703 0xec001877f0662 0x204a198c5cf0002)) (q (w 0x18e4327895500aa 0x143e141865e872b 0x80427445278f36 0x80c3e682150546) (w 0xcec24b80b7108a 0x1d74227887906c2 0x19ac43288250ffe 0x1b3402e85dd054e))) (q (q (w 0x142c0ab83d90cf6 0x29bc33988b30bb6 0x342100c2950b1e 0x125c30180510c66) (w 0x1f3410188450a2e 0x55c41287ff0eba 0x176c28585dd07b2 0x3040f4866481a3)) (q (w 0x854487826b04da 0x204c100840b01a2 0x28ac51282a700ba 0x19ac45986390d9a) (w 0x19cc33b867b10ca 0x163c14a827b14de 0x20943ff8381003a 0x56c3bf83d902ae)))) (q (q (q (w 0xec19887b50006 0x237a000c5cf0002 0xb8c01a403b82fa 0x21e438c86a50722) (w 0x10941eb871d0d9a 0x1c4c4598583052a 0xd620685651396 0x9b40fe816906a1)) (q (w 0x9411a82131232 0x7414a85db006a 0x21e40a983f50076 0x22cc366877107ae) (w 0x272c389871d0cd6 0x1cbc3b687730502 0x40be85cf0006 0x9620685830aca))) (q (q (w 0x99401acaa10549 0x40be802504c2 0x18c5508768804b 0x5f42e780030502) (w 0x72031c0250002 0x18c089829511be 0x160c000817d004a 0xa5401d801c804b)) (q (w 0x18e11080968077 0x204bc6cd14bd 0xa0c3cd403b8076 0x5f411080630462) (w 0x1dfa031c0250002 0xc13280d18c4a 0x2089c0250b9e 0x277411c41538b16)))))) (q (q (q (q (q (w 0x5f42e780030efe 0x20adc0250002 0x98c3f841699536 0xa8c13680c1038e) (w 0x1ffc3e68215121e 0x193c33588650b1e 0x19cc45982a70cee 0x174046827914de)) (q (w 0x19ec31c86cd14c6 0x5a413c8a6f0cee 0x56c0ab83d902a6 0xec01280010226) (w 0x34202ec063003a 0x34601285cf0006 0x5f406882610069 0x1dfa01ac05d0002))) (q (q (w 0x30406440d18bc2 0x243c48c826d0bb6 0x1014432866b1166 0x9e453782010ce6) (w 0xe1441d88130472 0x2a843e6838d042a 0x163c3ff88250f6a 0x173c00180d1011a)) (q (w 0x18c00e805d006a 0x40be80250076 0xd63078342804b 0x40be80250471) (w 0xa8c28185da8003 0x288a012c8651166 0x115a01dc4530966 0xa0c3c1405d8326)))) (q (q (q (w 0x1902046c7a100c7 0xcb2064c511095e 0x502068c371079a 0x62c00b41138502) (w 0x13bc556894e8283 0x1eca0a9c56505ce 0x54a0adc7cb04be 0x1e9c3d889690b16)) (q (w 0x54e25d815282d3 0x2d606e81170169 0x26d208bc2810b45 0x26643cc41c788a6) (w 0x80e02a81ce8403 0x1e12109c9990f2d 0x29ac1ed42319332 0x1292131c4c308be))) (q (q (w 0x2882151c3db13de 0xcc633b82a78c9e 0xcee3b480a10ef9 0x54a198c331058d) (w 0x54e140823502fa 0xd4627782810b59 0x24fa1c0c4d708d5 0x13240c9805f1142)) (q (w 0x1ebc05087c680bf 0xa0449a8112870b 0xe3610f86da8227 0x1f72018c34b0061) (w 0xfc4eb434b8ade 0xe461f282f4807f 0xa92068c56f01a1 0xf8c06a42a584ca))))) (q (q (q (q (w 0x2d611580b481ab 0x6a186c3d70619 0xf7c128401b8112 0x9462b189308113) (w 0x118211fc4b5047d 0x159c05443f5898a 0x102e13089cc8153 0x59a03bc14700ed)) (q (w 0x15a4050416787a6 0x260ca80088143 0x187200dc0390035 0x130424f403986e6) (w 0x1b7c3b3419589ee 0x12ac3b88281032a 0x65600085cf0efe 0x23441b9c3e30105))) (q (q (w 0x115e2e88808889f 0x20da230c5f50c11 0x14fc1b9883b136a 0x255c230821f0a82) (w 0xd4224bc45708c2 0x255c3df84ef118e 0x1f3447a84610f92 0x150429f8535092e)) (q (w 0x42b6856b0b9e 0x19443cf4351832a 0x189a24bc8f511ce 0xdcc3d743f187e2) (w 0x125c10f845707e2 0x15ac2e7819506a2 0x279a0cac0010ada 0xd4600081950ada)))) (q (w 0xdce10f8a51089d 0x1efc32483bd0f91 0xdcc47a88e707c6 0x113c1b98496889f) (w 0x15b42e7819506a2 0x130408b41958002 0x175429a879b0f1a 0x1a8c3490002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8523792469),(1,17046904950),(4,8486533698287962366085),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1134996176338190460),(13,2878034374361151021065),(14,1523770),(18,562185022451064309930998231475404944113719),(20,38552256992793901181590206057812508704),(24,15302434957),(26,1724930340235583520),(28,129661795582611912733138970),(29,13134604257418516668457),(30,28317910073432023093210896719680852574400040534020),(31,3763460089245669244944),(36,7969961814379738636420),(38,14765711573),(43,9740061028098951421956),(44,1950128461666779191),(46,125905155538984),(47,125905424138392),(48,92368641532036),(49,103916399558696),(52,972878136772599958),(53,8117486230120816656516),(57,14351918195407746891782),(59,860285396638228633),(64,8560320691625230835845),(65,972895729294393497),(66,95668115996806),(68,1144053408003170473),(69,9335178527111715979421),(70,103915123589160),(71,1135028060698624084),(72,93696289311023149789667353),(74,1144040763551973416),(75,235851150385184),(76,1044928033423917201),(80,69825901027369),(81,1585315453050920992),(83,28413003748222817563770905),(84,250091696476507760027194957894),(85,15237393441090730926099),(86,117658147291287),(88,193141617416327572405648146436),(89,628943363872556527434943881350),(90,945856537733341331),(93,2072763),(94,65289890285392778077814920),(98,846786653651262990050518097945),(100,572025879065829436),(101,139654890037417),(102,37783211994028202860871740),(103,32039854998548797636984838),(104,12618036868861838139465),(106,118208842637459),(108,93998668479505280939835414),(112,103367511432038939215175750),(113,68916741679864736646611096),(114,963857191877664914),(115,11946762373),(117,38387896309803697845370942),(118,207996898847158477818741964804),(120,100066899992601),(121,871613155168330746918211231813),(122,9371981936120433385682),(126,1144006674597535862),(131,53171269989667405922270525338964910086),(136,287230502265566440626716278852),(137,572025879937925176),(138,139652406878406),(139,572025879938318440),(149,1031441426817548328),(150,106691540900119108827791428),(151,1711436585864364092),(152,17249042559),(153,1585317652275126295),(154,1585317652074143776),(157,1139539913710313636),(159,76776124570924879409643673),(160,9297920212206147895420),(161,9372081022459060895927),(167,76776124638487670919970984),(169,6567603907271009673289),(170,1585335794015608849),(173,1035927981128466489),(175,626467483462029946349407355048),(176,1720506457818644542),(178,4686036000205011607593),(179,314473645425997558804568522760),(180,564555972469049800434488148008),(181,20771662175345689855908208085115109412),(182,139102718189781),(183,16979583039),(187,1053968771944571045),(188,15704875175),(191,11068316683295869132812),(192,107598678076773038303813667),(193,120960574849177),(195,13134644785965663854597),(202,8523522072),(206,262472003526792244405626601478),(207,33249260465046087335747601),(213,15369470115),(214,38385608647795938712354841),(215,8560072969456268214408),(217,140199075184697),(218,1035945570563047519),(221,2353017036685331667055798578126916),(223,70126220951332925597876389),(224,1035923583082487970),(225,139103926198485),(227,4612235514763444789289),(230,1711436586065756220),(236,118761685704857),(237,37782916823603375633932348),(238,1026939476592181413),(239,126458199769215),(240,20771662175345689855908208085115150372),(248,128655344099495),(253,13134568226422339960868),(256,15436570726),(257,89464347903043452390391833),(258,1582191373794627758048966672064521),(259,572025878931497019),(260,122060220833990),(261,85764658634761),(262,70126220951332925597876386),(264,4058752114561974206496),(265,15302352996),(267,1144042962843959422),(268,4612095894377695051836),(269,154485544910880),(280,12550848566),(286,3121449),(287,33249445000048516228841545),(289,11437260579666835849238),(291,16979886237),(293,125358553669749),(294,127007888580761),(295,783714856385847430),(296,940942028867007175288410308644),(297,118757524684935),(301,8117526748223073468548),(302,104465887019143),(305,732932443051115853382068666409),(311,812120101089506725772310945817),(336,93696104717478324525588505),(337,911193995135004741442324430952),(338,100059383775257),(339,15532982725973614338056),(340,1035945574254239798),(341,8377105638837992149339437940924514),(342,8523373161383003087017),(349,972894629782691993),(350,972894631594705065),(351,16912965756),(352,1286202),(362,972894629447147673),(363,13135108664975163940900),(364,887298196832829572),(365,109412279795844),(366,950348591616016516),(367,1022406185653944452),(372,3800421132487614603289),(374,572025878931292216),(375,11953868503918762827780),(376,11953940565911115702276),(378,139102718173341),(381,1144041314314780870),(382,125358017388676),(385,328800160354476057),(386,139654956654718),(387,1753287),(388,1884359),(389,563017031415742496),(390,4612149944720049119264),(392,4685968447862754435145),(393,139100436070454),(394,55531042054180),(395,139654889922773),(397,128657693253756),(401,14942340130748496445506),(402,1026941675614535766),(403,923326993851793540),(406,846786653983331405525146026057),(407,195721056526377),(408,55312193449392782333779976),(409,1058434982672908420),(411,128657491853447),(413,69519949927300978090254360),(414,468422745060352008),(415,4612149935922211119145),(417,1585318751787098144),(419,1026939476592181380),(420,12550856861),(421,13208332683068834390054),(422,1153060609606656188),(424,76169226542233761880727593),(429,107598678076771388835045412),(430,309521886338983391504942833724),(431,1044962122311188615),(433,8523427179288354554002),(437,127005875314844),(438,139100435169320),(442,534855084482612888824553070738),(443,16913375460),(447,103065464543666207076425796),(448,1067479570826682530),(450,64684246720900055429865558),(451,9297717506236813221913),(452,963870936913961112),(453,172881887523589297107181947861687311925254),(454,12013568054),(456,139102516387993),(458,8539518420230084516387462947536921),(459,117661972496473),(460,14020097521899197530172),(462,175930249560120),(463,2892105),(464,4612235513112633614396),(472,5071181823651981825033096855437474),(475,1139539913710731452),(476,9445881521099197071574),(478,55531042054185),(480,1657393389329227856),(482,77682892722613246647263385),(483,1135024766056366199),(493,129757876101284),(499,238048294404121),(500,100617260679327),(501,37783433323423093421129801),(502,116560850395220),(503,1157556508693053598),(504,127005875314841),(506,9482666911307197243561),(508,1153061707172241598),(509,8154447273364238590130),(512,118780098020886115820675078),(517,3468379733113528721433),(523,76473192162267170082062360),(533,314470320990737138909272211462),(535,118209782268051),(536,837765198806908986),(537,12913288357382577635358),(539,122610177982622),(540,102266796236863),(545,4612235514213554626633),(552,9371990951564884238505),(554,138551150141596),(557,175925887434769),(558,14905446649199623692322),(560,139654890053861),(561,1126025815018324131),(562,1148547113099509926),(563,1044962120432017571),(565,1053968771944571042),(570,824256599149428880),(571,552156319764645699915589746756),(572,8523427202930002280616),(574,139102449377364),(577,958536),(582,562996686625374263),(584,572013781551865897),(590,292182262422707962825824403526),(592,17181630677),(596,15637995689),(615,3468384242760939929632),(616,1139503624994619416),(617,16912818237),(626,19608344260406572436250161416688418884),(627,170160459457165865915790555440387025461254),(629,9445872506202085826686),(630,208915733127269),(632,314474553190480593835566489625),(636,1711436584656150588),(644,19607897943394122334503222880940245000),(647,1135009921777246332),(650,9445872513896183210038),(652,24696889417),(653,13503584176538450182190),(656,131407344877742),(657,139654017663150),(659,138551015841916),(660,194067829293088),(661,202325441609801),(674,563009332753924128),(679,1724948484660699196),(680,6087988561354695680060),(681,32644834448723071877021704),(699,210560637804569),(703,140204713033918),(710,4612235505416387657748),(712,100065759780921),(723,1711436585125912636),(728,1711436585126035516),(729,20771662155537440301522509057554415676),(730,14430150749),(731,1071983718196125862),(732,139103389237435),(733,12752183446),(734,17114833128),(735,1458237),(737,1157551012611039366),(742,12987079833428551082016),(745,1026922978011357242),(748,17046683706),(751,139099563556888),(755,13134568225872584286281),(759,55312193440383383049076744),(763,12617851013),(764,14352044320389790793794),(765,103366308208694),(766,222849155601905810708910620676),(767,14647012050793696116740),(768,1153061707238072375),(770,89467262961536737426612232),(771,15089787958356128956422),(772,17181761765),(773,2892119),(774,1859772),(776,139100436111414),(777,2150158270771006118235229424582662),(778,124826092412252981700476978),(779,3350793),(780,19275996696640531701773554442528407620),(781,3219725),(783,14462598659850004201478),(784,130568489947322884614144026),(787,15503917225),(788,115154685855335948302827570),(792,314474553264204520835401580569),(795,574461911299311592317274849416),(796,3449113),(798,202326179414096),(799,1711436586065633340),(804,15504023768),(805,7971868418978875625020946746196004),(807,3449129),(809,12617851043),(810,3547433),(811,3219755),(812,3416365),(813,4612235513111291174924),(814,3547437),(816,12617851036),(817,1540243),(819,1148522920622030982),(820,12101528031499435712580),(821,3383611),(822,10920801285197929938969),(824,1585389670287089696),(831,3187055),(833,3252549),(835,3121467),(836,309521886338974380458202824784),(837,1148547113166889158),(838,3449161),(840,8486362562051811066006),(843,1144007225158811774),(844,14610298737421724516418),(845,175926021677112),(849,99135717634043377827258376),(850,3449173),(852,14020376762668884590700),(853,3383639),(855,1544786355409322016),(858,103365435654168),(859,3481969),(860,89070240825416),(861,756693807639068712),(864,1144003375592931454),(870,3514721),(871,1026909785281298532),(873,89070912028804),(875,3416421),(876,3449189),(878,309521886338911328963639345184),(879,139654890053801),(880,1040432131183288470),(881,104465886945443),(882,1035916984536039526),(883,7896030720147173081234),(884,139654889906329),(885,963859390498111574),(888,819744202422255670),(893,729666712316706840),(894,954852191243370580),(897,999917878962200774),(900,1031445275242553477),(901,77076917049169904617586839),(902,1126029114828538034),(903,1148547663124029610),(904,12949965645805820968966),(906,4612235514213554421796),(907,13134644787616005505065),(912,2629933),(922,140204712763580),(927,1148518522240229545),(928,292187098716354298092433571910),(930,563007133395173408),(934,1035953272983052388),(936,8560320698774942154884),(951,1040457422232387716),(954,1026938374999433316),(968,117659958960200),(978,12483526717),(981,126458199769207),(990,92369177747511),(993,118761550749765),(1000,12282380423),(1001,837758600931737658),(1003,9445872513899741094076),(1004,1135033562149388407),(1012,163284725334096),(1013,1153061709318824029),(1014,1540283),(1020,391846156889939993),(1022,1477220814649892889),(1024,563005483657953316),(1026,1157541660923494484),(1036,9445872493555621273726),(1041,140200283398294),(1043,1053968221517553861),(1045,1053962173935091798),(1062,1343635),(1064,37783211994028202860814396),(1065,1711436585663037499),(1066,2150158270771006118228631549427716),(1067,1153061709117513823),(1068,3416405),(1069,3547457),(1070,3481957),(1071,1126024166086426771),(1072,2629929),(1073,125355601207443),(1074,3383607),(1075,26296350451650197727739929),(1076,210560637960224),(1077,3383655),(1078,959364587500781715),(1079,17181614233),(1080,3416445),(1081,3121473),(1083,175925887434777),(1084,1585317652275470353),(1085,119307279974472),(1086,1126024166355148978),(1087,117112149713030),(1089,9445872513898667016349),(1093,1711436585663029308),(1094,15571001497),(1095,15571017941),(1100,175926021529625),(1101,954858789118541908),(1102,15369699497),(1103,3121521),(1104,1859748),(1105,3984965134418845335577),(1106,9335178530960543547549),(1107,972895731307823254),(1110,1071983720276500646),(1112,1540279),(1113,3383679),(1116,3837377671030286802969),(1117,1148547112965390514),(1119,120960977666261),(1121,1657381293090267177),(1122,8560320693827207323812),(1124,633902378359545640934648234142),(1125,972870438513459333),(1126,1040457421293019305),(1128,139652339302519),(1130,47152018080079915230937104),(1131,139654956769406),(1133,1144014371111755800),(1136,115154464449364470646194244),(1137,1711437685778587708),(1138,12617924645),(1139,139652339515511),(1140,107598678076772488548261924),(1141,17114833112),(1142,1148518522240098454),(1143,9408663734191557648528),(1144,140204712984792),(1145,117108257243272),(1146,139653413257335),(1147,138554506059980),(1149,12544321954009664102473),(1151,1139529467410686109),(1152,15369388201),(1153,138550948364349),(1154,1148557009979408572),(1155,16980000925),(1156,17249058941),(1157,69825901289545),(1158,1711436584052031539),(1160,309521885785499997353873653833),(1162,4612208486565657632800),(1165,139650594578558),(1166,202317388120081),(1168,1441221703773913143),(1169,8560320698775009304709),(1170,139102919499972),(1172,1035953272983117924),(1173,37783433390988081270030361),(1174,170978219360312),(1175,37783433390989184003276860),(1177,382846104527773721),(1179,4612208495361750663223),(1180,563013729055604791),(1182,77078245444446037107785886),(1185,12101528031498496163908),(1186,119859250946199),(1188,846844682090599974905636642841),(1189,8707903660214080315556),(1190,14564253849),(1192,17181630617),(1193,968378385771675801),(1194,6004286544414497384992708782923784),(1195,15301681193),(1196,10330559518033678876692),(1197,202317522337893),(1199,9298194910891219804233),(1200,139654956818558),(1201,16980598910),(1202,26598581893029859986423816),(1203,2048741269480695367717670613098518),(1204,125355600715849),(1205,1585317652275470368),(1206,2695489),(1207,1720444885033214014),(1208,31434358958469620064059400),(1209,140754468700348),(1211,31434285171493325225852936),(1212,1040435979809603753),(1214,563017030409199676),(1215,1031448572636504228),(1216,9371995421074818834541),(1217,93694961032856553415655449),(1218,4686036001857165107260),(1219,15571001543),(1220,37783433390988084223017020),(1221,1333105624627839001),(1222,75566313316601913243377842),(1224,3210003717242388480025),(1226,38388006981259838114693175),(1227,17047716056),(1228,1532061),(1229,9408970009756571443397),(1231,1148555909058437317),(1232,127008962560166),(1233,8634107672321068671133),(1234,824256599484997779),(1235,19608222541185615862841066156418711620),(1236,314474553264204519735621509145),(1238,12618104421207048380486),(1241,1071984270167023814),(1243,202317388120137),(1246,1053967671761666148),(1247,103368729025237493704482898),(1248,824246703007883400),(1250,1053962173263577112),(1251,1144052858179518583),(1252,8412688192243150094489),(1255,563007133730807868),(1256,1148555359906414687),(1257,1148548761762881719),(1258,3023177),(1260,170978219352120),(1264,1144052859253260407),(1265,139100503080984),(1266,1144052856032034935),(1268,140751851389080),(1269,9408695264887715373203),(1272,15053020596840490975298),(1273,1144031967324332116),(1274,9371999959316109738182),(1275,115460311799385593230114870),(1277,16980041800),(1278,127557711855768),(1280,1026938368556343333),(1283,76774833298840821064843447),(1284,8486326530506013057174),(1287,202317522083881),(1289,1932095923363184672),(1291,382846104661991449),(1295,131407546204334),(1298,210015244443707),(1299,15975704583742643576840),(1300,227057674674235),(1301,14094447497080422260860),(1304,990909030104080517),(1305,408356786708679258467138400935672149049348),(1306,139102449541204),(1308,1153060609606779037),(1309,85768819892295),(1311,13134604256868827963428),(1312,202317387866153),(1313,10920940921526396723238),(1315,9297717506236679004185),(1316,977398777151930452),(1317,1053962173263708200),(1318,119307481849940),(1320,16980041885),(1323,15237560108917600051250),(1324,1720444884832141391),(1325,1441184870067273775),(1327,193519952715808),(1328,9224173766658688598148),(1329,10330573028833030774791),(1335,1441185969646010393),(1336,1135035763589218428),(1337,14462814868371346866222),(1340,564532698138107373520033136656),(1341,193520221225039),(1343,93695551328668561455898665),(1346,806227905982005272),(1349,104465887019047),(1350,107598678076774687773073476),(1353,37783433390979285177008160),(1355,562996686625251353),(1360,1499300),(1363,4612235521360581492796),(1365,59157542118928731860879056489618776132),(1372,37783211994021603643424800),(1373,1153061709118554207),(1374,124809067012292),(1377,9224227824150619857043),(1378,3394597266466101755936),(1380,3023169),(1385,1135009372893569078),(1386,37783433363966485653487676),(1388,1044962122512515238),(1390,120960776315059),(1392,17181745321),(1395,6004286544414497461562149389467673),(1397,633902378359559075308209897504),(1399,35667370430758769427873862),(1400,17181761705),(1407,1126029114962755762)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2487028 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99429a81130f35 0xd240ca800106a2 0x130402a833086a3 0x204a198c19504ca) (w 0xa5413d83310226 0x6541328351003a 0x20fa198c0010a6a 0x1ecc40881530196)) (q (w 0x15a429f85cf13c2 0xd46198821f0002 0x1ed4140846102d1 0x173c19883510dbe) (w 0x8c40b4c0010a7e 0x44a118c0010ada 0x1f3429a82310872 0x5a4000856d054a))) (q (q (w 0xa5450b4113832a 0x44c0ca80bb003a 0x29820b4c11313f6 0x10e2118c00b002a) (w 0xcc608981690176 0x15b41988a170f7d 0x5a60b481950002 0x29443cc836b0f05)) (q (w 0x5a408980010ad2 0x42b6836c832b 0x44e0ca81690226 0x5a641d80db0efd) (w 0x8d20a0c1910281 0xa341554195832e 0x14e429680eb0dea 0x15a42c1811709ee)))) (q (q (q (w 0x3ae10f84b70a22 0x1dea08bc4b3038d 0x17d4304877112fa 0xa042c185a90b9e) (w 0x1dac2a78a24838f 0xa043b282330506 0x3ac0e3877c8557 0x71e1bb84e081d7)) (q (w 0x15ac2bd83e31491 0x44c2e780fd0bea 0x3ae07585a9038a 0xcc607589e30efd) (w 0x20ca1a8c5690005 0x3ac19885cf0dd2 0xf8c0ec40eb8226 0xf9409f41d993e6))) (q (q (w 0x173c07580fd03b2 0x3ae19881c50226 0x1de415589010ef5 0x1df20ecc21f07be) (w 0x22743bd80c90c4e 0x1d9c14081d90557 0x1df4485877883b3 0x1dfc268836b0112)) (q (w 0x1ddc3b3877103b2 0x76607581130b9e 0x1eb41f883511061 0x16a437483318b9e) (w 0x44c0ec80eb0b9e 0xaec09f87b486a3 0x173c1a8833107ca 0x3ae0ec80eb0226))))) (q (q (q (q (w 0x173c46d848f0675 0x25bc02c872c827f 0xa044cb83df0ef2 0x97c14d85cf0b52) (w 0xa240af40598ed2 0xf7c18387650836 0x1dfc09f877d038a 0xbd43b2413f80b2)) (q (w 0x16602c877f027e 0x20411a884d1509 0x238c3bd81930992 0x25bc392876510e2) (w 0x4fe1ef87790502 0x4fc0afc5df0efd 0x1643b387690536 0xa041558766827f))) (q (q (w 0x1d9c0af813f00b2 0x3ac089877700b2 0x1f142b6800280b3 0x44c02c80eb0b9e) (w 0x173c2d48996827f 0x57e02c813f07ca 0x7ec0e8830f0a65 0x19e436b864f0d6e)) (q (w 0x13cc0c286750cee 0x239c0b689e483b3 0x173c0e2815f01fa 0x16409f83e501d6) (w 0x57e02d834681fb 0x15b447a824d0f3d 0x173c09f80fd0006 0x2ca02cc05901d6)))) (q (q (q (w 0x149413140b386be 0x91429e899509c6 0x176c28584a50336 0x19dc43288b30c9e) (w 0x117c26189210ce6 0xb62075c5830536 0x6143d640fd8066 0x2614418413f905e)) (q (w 0x20cc2e786df0502 0x202c41784bb0002 0x1fa44c5416d8002 0x4fc1b3896909de) (w 0x202c419882f0f5a 0x31c0b3413f8226 0x4fc02c41678536 0x20c20b6c16d027f))) (q (q (w 0x5b42b481130dbe 0xd2a09fc13f0b9e 0x10a4318416d8336 0x281c1fb83a284c7) (w 0x38a155c3790412 0xa5417642f587be 0xbb61198283003a 0x13bc4c5823d0731)) (q (w 0x994176423d8ac6 0x173c18b42ed80b2 0x1640c2823c861f 0x87c176878c847b) (w 0xbb40b287be85db 0x81c00e4165847a 0x1e6410f82330506 0x55c2e642079072)))))) (q (q (q (q (q (w 0x2bc438e87af0d9a 0x173c27785f50732 0x1c4a11ec3dd0ac6 0x8cc276808d1452) (w 0xa0c1f742ed8f5e 0x6e40a382330b6e 0x2bc4370897906d6 0x81a0a3c21f05da)) (q (w 0x59402c80c9047a 0x3240a38810840f 0x4fc1878307040e 0x9844d4414782ca) (w 0x239c3d7879f0852 0x13c43e542078b9e 0x173c27785f515e2 0x81c02c80f10ac6))) (q (q (w 0x51c0b280590192 0x32609f85cf062e 0x3c6226839f0631 0x51e4d684070d5d) (w 0x5963fe896d1131 0x2592064c2810191 0x1f2414685bb017e 0x55c21481670c62)) (q (w 0x20dc1ea856b0b06 0x203c02c805504ca 0x1b7c494423d8502 0x8f611e87b10b9e) (w 0x8f2176c2ff02c9 0x4fc2e780c9062e 0x15413285ee8193 0x1640ab8813097e)))) (q (q (q (w 0x324420821f0b7e 0x86e10d80f6847b 0x31c0b380d90121 0x15411e87cd0536) (w 0xf542e789c704ca 0x32440980591076 0x173c36f895e8123 0x1ed40b3c83b1026)) (q (w 0x4fc18780c90122 0x1cac0ab80968123 0x292a04bc58314b2 0x3ac41840c98832) (w 0x1f14140856d0922 0xa044b240eb8226 0x55c1ee8265017e 0x1eb43e280550b76))) (q (q (w 0xa3414d81131016 0x18e43278954827f 0x3ac132839d0cee 0x1540ab83dd04ca) (w 0x4fc089880b0f5a 0x32a075c09100b2 0x32c075413f8b9e 0xa92075c0910b9e)) (q (w 0x66c151423d84c2 0x13044c581cf02fa 0xa8e22f84c300aa 0x1e9a012c56d0049) (w 0x2ca187c4b5096e 0x2592059c45f0986 0x82e13281570416 0xa0410580bf0b75))))) (q (q (q (q (w 0xd2414683c90f06 0xa0413282628417 0x173c46887830f2a 0x82e1ef820b0692) (w 0xe2a131c4590929 0x3c4188836106d2 0x10a418084b9028e 0x15842d2882681e3)) (q (w 0x2314245814789aa 0x117c25181bf07b6 0x55c07887cb0986 0x1cec3e3822100aa) (w 0xa743cf87bf0f76 0x25c183829b053e 0xf241ef85cf11ce 0x239c1c28838812f))) (q (q (w 0x3c61ef820b0b9e 0x3c421482810c61 0xf7c2e788e7047a 0x51a04bc20b012e) (w 0x122424588c5045a 0x117c25181bf041a 0xc1c10580970986 0x2b9c406409787be)) (q (w 0x22cc31c864f144a 0x55c53786730cee 0x3c613e8265052a 0x1ebc0ab88691449) (w 0x3c613e829501e2 0x21943e38a7f1071 0x29bc31886730852 0x173c473827d052a)))) (q (q (q (w 0xf6c26a89f4828f 0x130c22f84a3037e 0x3c411e8207028e 0xc1c04b801d04fa) (w 0x1642e783c907be 0x203204bc0eb0122 0x3d2075c3dd07a6 0x25c4cb40f186f2)) (q (w 0x64c55040978b9e 0x24409f809681eb 0x20ec4858812812f 0x2cc14684ce827f) (w 0xa6c06385088167 0x129c0cd80b30f9a 0x4fc42284c308be 0x15413283dd02ae))) (q (q (w 0x20ec21483071026 0x29ba059c5cf138e 0xa54396885b04f6 0x244059801d1456) (w 0x2ce02c8265012e 0x441983df01e1 0x452078c5cf13c2 0x51e419813f85da)) (q (w 0x51a103c5cf0285 0xa5410389e50002 0x1ed405982bf003a 0x204c04880590b9e) (w 0xab407840b3812e 0x20ca078c4c90afa 0x51e4f28001062e 0x3c62e7816701e2))))))) (q (q (q (q (q (q (w 0x20ec51584290069 0x20b3c3dd02ae 0xc5c1fa883313c2 0x59c0a385cf15c2) (w 0x25c40980b301e2 0x602c85cf0122 0x25da048c283046d 0x8840484097830a)) (q (w 0x2ce0b780008123 0x1f1c0ab8429099d 0x3c611e80eb0f7e 0x2840ab81b5099d) (w 0x28607585cf012a 0x133c4b884291401 0xd0a0a3c15700aa 0x10a406c89490c16))) (q (q (w 0x25a40a387af018e 0x239c11e80eb02ae 0xa142e788b101e2 0x2034214840a81b3) (w 0x22c407880d90f4e 0xba43cc40d9850a 0x1e52078c7950f0a 0x193c4aa89f7018e)) (q (w 0x19cc33b88b30c72 0x163c0ab82cd0436 0x25c20a3c05504ca 0x51c123817d02ae) (w 0x3ac132805512ae 0x28940ab803482cf 0x3ac0b387af0852 0x20342bb8a24806b)))) (q (q (q (w 0x7401a87a702cf 0x2cc000805901b2 0x53c05082a8806b 0xc1c2e780a19162) (w 0x102c3df40d984ca 0x36440684291162 0x22cc0b040d9850a 0x22c40a7809482c3)) (q (w 0x1b120a7c307050a 0x130c22f84a302c2 0xc1c2e780950686 0x2563d784290f4e) (w 0x3662e780d9029d 0x173c0a382890141 0x59c0758265060e 0xf540ab80948143))) (q (q (w 0x7405087af0f4e 0x402c803501b2 0x44c40540358166 0x109448e842a812b) (w 0xb9423886b7085a 0x19e44b884cf0422 0x55c1ee83670606 0x20bc3a787ef1132)) (q (w 0x25402a82650226 0x173c09f40a192ae 0x2841ef88ff0f1a 0x16401a80b30002) (w 0xf7c47f87828143 0xd406cc1130f5a 0x20c2050c0a10002 0x84417f851105f6))))) (q (q (q (q (w 0x13041b3816502ae 0x2cc2e780950226 0x25602c80a104ca 0x16e408a845f0611) (w 0x1924184413f86f2 0x53e1ef82ab028f 0x193c35b82a30f7d 0x19cc33b8679004a)) (q (w 0x130c22f87a514de 0x163c0a781150612 0x173c47f813f003a 0xf7c02c82650166) (w 0xd40508001012a 0x9601a800101b2 0xfb201ac27b0359 0x44c23e40958512))) (q (q (w 0x22e2050c0250002 0x114206cc9290976 0xc1c2e780d9098e 0x71401a861081b3) (w 0xb2a01ac0d902ae 0x55c396885b04f6 0x7401a880d144a 0x9405980590176)) (q (w 0x117c4fa40358002 0x64c09d824703be 0x173c18380350992 0x173c0448001004a) (w 0x605080250002 0x7d2012c367014d 0x254a01ac8770e42 0xa043bf4059843e)))) (q (q (q (w 0x28645087508113 0x722053c2811205 0xe2059c24111ca 0x259201cc5870812) (w 0xb3c33b864f0166 0x13dc2a240b3809e 0x2340d9879c81b3 0x1fb4089c2670506)) (q (w 0x4ee26e8178822b 0x3a406c82650229 0x8403341158002 0x184a010c1f703ea) (w 0x8da033c7f30ea6 0x55c08a413f832e 0x53e1328876822b 0x8f40ab840d1525))) (q (q (w 0x5862c4827d0aca 0x16ec2f683bb0af5 0x59e0c88aa082cb 0x87c12e86e314c2) (w 0x1b3409a87a682df 0x55c20685af0e3a 0x37c2b2816f026b 0x742c4827d0b76)) (q (w 0xcd426c893c835b 0x21342b0819308d6 0x1b8c0b780af01ba 0x3762dd821f12f2) (w 0x7e40aa80a30161 0x1c740be865d0d9a 0x2e42d78aa10e3e 0x16340ab840d09ee)))))) (q (q (q (q (q (w 0x3743d787a90e6e 0xe0c07483970aca 0x742c4827d035a 0xa441468161152e) (w 0x2c608a801d0526 0x86417381431085 0x21e430386c30866 0x1d842d483ab102a)) (q (w 0x27f20a1c40d1052 0x2a840a787b703ae 0x1c7442d86cd0286 0x10342d786dd0e3e) (w 0x3a40a1c15707b2 0x162413e85650706 0x1f3c10f8255003a 0xa4c14780b10002))) (q (q (w 0x454146801d0522 0x6cc0ab80d88163 0x159409a40d981d2 0x160406c8a9704fa) (w 0x36608a801d0162 0xe0c074814304a9 0x43f2827d0aca 0xa44149828f0f9e)) (q (w 0x15642c080d90fca 0xa3400081150162 0x19e40d80668163 0x3662ca85a10fc5) (w 0x10d426e80150761 0x17b42f5834d0b92 0x291c3da411584e2 0x50e0588527026b)))) (q (q (q (w 0x50c14285f30229 0x88405880d9051a 0x13741fd882a822b 0x17cc2bf87350b92) (w 0x45441d828504e2 0x88405880d9051a 0x5045504115803a 0xa3409a85bb01be)) (q (w 0x2c441d87cd0162 0x59209ac115051e 0xf9c36841418be6 0x17b428a84210892) (w 0x44b181570be6 0x55625e8a428287 0x44b181410285 0x58600982308287))) (q (q (w 0x454146828f0285 0x17cc4f44115826a 0x3a409a81150287 0xf208ac3d90706) (w 0x12c10288650156 0x21dc4b280b30ce6 0xa0c3da82730216 0x1ffc412828d0a1e)) (q (w 0x1f8c1108299052e 0x1e6c0ab80b1051e 0xf1c14780c701b2 0x2c41e783ab0f9a) (w 0x2ae05882be807b 0x100400d81e702fd 0x1b3430f89590146 0x19ec02786590c72))))) (q (q (q (q (w 0x21dc4b286750cee 0x20943ae80dd0f6a 0xa4c14881570ffe 0x16ec05f80ab0fc6) (w 0x1882051c0b1051a 0x79c42a84050846 0x5f40f981e904d2 0x256405b80b91542)) (q (w 0x259432c86390036 0x21dc33a867710b6 0x20943ae83cf06e2 0x16ec05f80b10ffe) (w 0x55c1498291051a 0x167406c8a710672 0xf405185810b3e 0x2c408a83cf0756))) (q (q (w 0x28e19b8160807b 0xeac1c180e90285 0x2ce26a80a28157 0x28e41a685c7082a) (w 0x171a05bc2890bd6 0xfe4059c34d0166 0xf205cc5eb0b92 0x5a01ec1150156)) (q (w 0x204a055c13f0356 0x88405540d9877a 0x2ac06c88408157 0x1f8c4f5850f0f6a) (w 0x22c414687cd051e 0x2c401e82790f36 0x42e14787cc8157 0x10ca08ac46b0ac1)))) (q (q (q (w 0x17cc05b41358e22 0xa3405589630442 0xf413d801d0002 0x596147878482c3) (w 0x9e405cc5f30171 0x2ac146800112c6 0x59400e403d807a 0x58401e8221043e)) (q (w 0x113428589d0807b 0x6cc3da40ab8a62 0xe0c0a0814282c3 0x5844b1823d051a) (w 0x3a4058803d04ca 0x14409a403d8002 0x13cc42140518686 0x5cc360813f006a))) (q (q (w 0x78c561823702fa 0x884424828504e2 0xa3c3f687e4826b 0x22c43e7413f8f9e) (w 0xa2409a87e5051e 0x2c44248963051a 0x43ce8001007a 0x294411e4135807a)) (q (w 0xf4424879d026a 0x4fa058c0010162 0x9e4000803d1162 0x87c3e8403d8162) (w 0x21c427b85b08163 0x55c20682c90cea 0x21cc3544135807a 0x95209fc4f7058e)))))))) (q (q (q (q (q (q (q (w 0x100407c4141855e 0x69c0d486bd00a2 0x1f6415082450866 0x1ffc412875d108a) (w 0xd0c3e682151306 0x79c2fe405187b2 0x30c060826b04da 0x6412282430a7e)) (q (w 0x64c02f876f0336 0x8543ff875d01d2 0x663cd850f0fc6 0x14400c85191081) (w 0x1b34409896b080a 0x219433586390d6e 0x19cc33b86790cf6 0x1ed428787e30592))) (q (q (w 0x1f3401e80010706 0x4d43cd83d902ae 0x6609a803d070e 0x204c28c80f51081) (w 0x21dc33c86b700a3 0x30609a80190f6a 0xf6416283950ced 0x4d400c80c102ae)) (q (w 0x198c3674019807a 0x30657086530bee 0x4c52589330d71 0x171c27f80150016) (w 0x28e420a8289069a 0x284a061c00112c6 0x3e62f4867b0842 0x55c1ec84d50592)))) (q (q (q (w 0xf406080c3137a 0x100c144834d0b8e 0x44b18a39082a 0x135407c88768183) (w 0x258c282815707b2 0x100c060846d0002 0xa2451c85c7069a 0x17cc00c800112c6)) (q (w 0x2b8429540c18032 0x24cc3c640c38f1a 0x19e435b80c30f06 0x17cc01e81570592) (w 0xc2a00cc0190182 0x3060ab801d0b12 0x15940d987830692 0x8f4132803d01d2))) (q (q (w 0xed421b40c38032 0x2cc26b85e90ac2 0x105415b85c70146 0x28e405b8289083a) (w 0x6cc4758783043e 0x3a4061816112c6 0x6411e82650002 0xd242b280c0816f)) (q (w 0x17cc0d981610f06 0x64132823d016e 0x2ae200cc03d01d2 0x26042bc40b789de) (w 0x16a420685f50b62 0x246a060c0010032 0xc1442440c38512 0x19d443880c101f3))))) (q (q (q (q (w 0x640ab803d0592 0x24cc40a403d8002 0x64000803d0f6e 0x1f9408988b0807b) (w 0x8f410f81530b12 0xf40748265102a 0x210a060c0190002 0x1edc42480c10196)) (q (w 0x400c803d04ca 0xf413287b7060a 0xd6a00cc0010032 0x5f418a403d8a8e) (w 0x1fb413d801c8183 0x1f3200cc01904f2 0xa0400b40cb8502 0x4d62f281c68227))) (q (q (w 0xb0202fc19b00bd 0x17c1224143851e 0x13dc31f812f105e 0x266400e82150b12) (w 0x1baa02fc0e90f5a 0x20442682350446 0x2062648193111e 0x1c34111822505b1)) (q (w 0x104c17c88270b3a 0xf7c1bc804d074a 0x20604087390f5e 0x16b420185630649) (w 0x20427b81538b62 0x7410a85891306 0x2194438805f1332 0xa0416486730cea)))) (q (q (q (w 0x17e00c814302ae 0x2b144c88403011d 0x74053881307ba 0x55c02f87b50a1e) (w 0x8d202fc0190286 0x1f2426481930052 0x1efc2b183dd06ce 0x266427b8ad31256)) (q (w 0x32c3cf87cd02ae 0x2543d6402980be 0x16542f98a390836 0xa600c802900bf) (w 0x24ac2c483490039 0x3d412580818502 0x25600c88330052 0xb443f389430ff5))) (q (q (w 0x4dc01240cb85a6 0x9b4207840714f2 0x79429e85630906 0x1aa42c485b103d2) (w 0x21c435b8051006a 0x19cc33a86790cd6 0xa3433382c9010e 0xf241ef817d01ba)) (q (w 0xaf400e80a7046a 0x87c058823310fe 0x2540ab80f50692 0x1940ce40258052) (w 0x101c1a1809f10aa 0x120c3fb86cf081e 0x54c495863f0b62 0x7e4531805114be)))))) (q (q (q (q (q (w 0x21c431c86b70d9a 0x7a40f381e50cb2 0x19d433b86790cf6 0x62c0c88877006a) (w 0xaf411a83c902fa 0x168400e80a702ae 0x942ac85570b02 0x96014809501ea)) (q (w 0x3d427b84f31081 0xe9a012c029004a 0x8d4095856108fe 0x267c1d34035843e) (w 0x16c4201812b006a 0x1eb443b867510e2 0xd627b82810032 0x1ec42b184fb0101))) (q (q (w 0xa401287b5006a 0x1e62012c01900be 0x12d428589871366 0x14cc2978797095a) (w 0x1adc3c683670a32 0xa0427b88770cf2 0xa600c87930f36 0x13dc43b88730b61)) (q (w 0x1460128028806b 0x23c426484a905e9 0x1e944c8405f87be 0x17c3ca80bb003a) (w 0x3a43c9878502ae 0x17e02880250032 0xacc21b80b30bd1 0x8842e480b90822)))) (q (q (q (w 0x1962f98595050a 0x17e012805f0f05 0x20601280190f25 0x13ac46440878942) (w 0x15841f4838102ee 0x2c4550887f03ae 0x15e457085cf043e 0xdac1c480510b2a)) (q (w 0x20402f802501d2 0x1460128783010e 0x9402885f30051 0x227425480e2804b) (w 0xe8a014c3df111e 0x129a028c3a51346 0x131c0dc89790aba 0x206052861480bf))) (q (q (w 0x21e0b8817504a9 0x6640e981d50139 0x9643e8866702e2 0x87c094894504ae) (w 0x9640b88326812b 0x25f204ec7d110da 0x1dc43bf877b0b12 0x71400e81b3004a)) (q (w 0xff419a8114813f 0x93c04f40a5886e 0x1cfc05882790512 0x27e10f83491162) (w 0x8d40938a310331 0x167457f40b18466 0x2e620980c88167 0x2c604f821f0161))))) (q (q (q (q (w 0xddc1a7870f0145 0x1e404d81c103da 0x58c09e847480f3 0x49416e803300f2) (w 0x1f443738289024e 0x87c1a488b11542 0xdec1be8557013e 0x158c09f40798162)) (q (w 0x9e4012877f0ef6 0x21b406981b3038a 0x1c14681230332 0x87c550841b0022) (w 0x26e1be83a71162 0x16bc2d885890ba5 0x53c43081c88163 0x271402a819b04ca))) (q (q (w 0x1ae405c86e702fa 0x3d455083e507be 0x4c005801500a2 0x1064209821f1176) (w 0x1ae2028c8b104f2 0x2c438d86b70a32 0x2c00a89bd0ac6 0xb7a058c4030636)) (q (w 0x24f205cc21f0fa2 0x1b9c0e0807f056a 0xcc1d283df07ca 0x2e40b3821f1542) (w 0x2cc2b084d908d2 0x1fe10f80b10b3a 0x13642f882fd0135 0x2cc06f8561014a)))) (q (q (q (w 0x2d4009886d0b3a 0x14403f80070022 0x9e420c8413043e 0x14645881230506) (w 0x1fe10f87d114c1 0x132c38781bd03d9 0x65c08483770dce 0x87c550857d0056)) (q (w 0x4d203fc07f02ce 0x15ec0438173031e 0xa0c20d807f1542 0xde42ad88b1024e) (w 0x155c051839b06fa 0x87c20c841300a2 0x1fe0c782dc80a3 0xe9c45d899b0ac1))) (q (q (w 0x39415a824e8137 0x2740088087027a 0x25404f81210332 0xc417e8329068a) (w 0xa0c3e88051009a 0x87c11a80330466 0x3f41be809a8063 0x144018818f08fe)) (q (w 0xc610f87d1046a 0x47a019c19700fd 0x1e409480ad11da 0xde41d4828307ca) (w 0x8cc0cc802f06f6 0xe9c1be803310fe 0x8d43e880510062 0xf94373402f843e))))))) (q (q (q (q (q (q (w 0xde41be802f02e2 0x8d401883a70752 0x29fa017c21f00a2 0x10c1294031851e) (w 0x1e605e810480a3 0xd1a03fc4fb04a1 0x12fc38b409587ca 0x2762cd85c88137)) (q (w 0x27e19483350a09 0x23aa052c5950005 0xf8c44e40ad87ca 0x17c406784768163) (w 0x914124828d0272 0x2ce1c786a110ca 0x20d405cc0190f01 0x143413140bb8002))) (q (q (w 0x159427d81e0817b 0x37620884168193 0x2194438890d0489 0x37e16386730cea) (w 0x1e2071c2f711ed 0x23842d54079805a 0x41643e882681cb 0x282208ac4b90405)) (q (w 0x14c0e74121843e 0x7e41a081fa80a7 0x89415e412389fa 0x4ae2ca8904824b) (w 0xd1c1d2800700f1 0x1e622f894a800f 0x158c27784bb08e5 0x1b5c0c2807e826b)))) (q (q (q (w 0x6cc012407f90e2 0xbe4492800a826f 0x1a1c2d64139876e 0x91c422413f84da) (w 0x87c48387988287 0x63c06986e482c3 0x1df45508121032e 0x4d20b1c0f50032)) (q (w 0x16cc38c85470db2 0xb9c25d84ef0b62 0x20fc206881107ae 0x211413c8163026b) (w 0x4423416182c2 0x20c20b1c799005e 0x87c119816302c2 0x34c348825682c3))) (q (q (w 0x20e2008c21f0022 0x9fc0e6416392a2 0x5be27b853282cb 0x5c62c384070b55) (w 0x16542e382890f31 0x5ce00088470be6 0x138c0b984f71089 0x64c00480a082eb)) (q (w 0x1f2c246815b0992 0x1f8400c877d02c2 0x56c16340a19062 0x9f4050813482b7) (w 0x1e62050c8310fc2 0x1e6209ac4031472 0x7ec0be81438286 0xb9c1c786a710ba))))) (q (q (q (q (w 0xf242de84ad0ace 0x23ac408816306e2 0x21142f98595026a 0x442380190efa) (w 0x20fc2408142826b 0x21142de8173026a 0x211c41881750142 0x23fc3cc40a18002)) (q (w 0x55c4c8883907be 0x1f8413d81610f96 0x2842f9886f0efa 0xd209ac001108e) (w 0x55c4c888390b6a 0x4d4422827d0142 0x1f2c3be82610fc2 0x21fc003414382c2))) (q (q (w 0xa3c0ad416387ca 0x1c7c42d81610f96 0x170c41f827d0c7e 0x50c3ad80a110de) (w 0x1f8409a88450b12 0x100c0a6844a82b7 0xe8c1b381090842 0x20440b1815f077e)) (q (w 0x1b340ad84a910fe 0x170c41f863f0e3a 0x50c1f2888d10de 0x4d4422827d0b12) (w 0x5843ad87e10142 0x170c43740a18402 0xde41f083a2826b 0xe2f980028287)))) (q (q (q (w 0x47609c811d00d5 0x56e21f84451571 0xee20afc52912d5 0x16240b241618be6) (w 0x141c687d082c7 0x215c27241658e7a 0x2b643ac4173934e 0x11425c84bf0eb6)) (q (w 0x1d7a0bac4ad008e 0xf2c2c0896307d6 0xef437e417786e2 0x3c006800507ca) (w 0x1d7c19f87d282ff 0x1b040b280a50b42 0x3c002800d0002 0x37c13c87ec814b))) (q (q (w 0x1d7c14682b9081a 0x1f405281610be2 0x4360825f0476 0x15cc03d84370dfa) (w 0x3c00680050eaa 0x2842908165034a 0xf8c0bf875908f2 0x8ec03e804707ca)) (q (w 0x714195832902ca 0x37e39880510e92 0x1b2421885a10155 0x18e4146828f0d6e) (w 0x55c07b821b0c76 0x1f403d807506ce 0x3c002800d0d82 0xf540b280c70002)))))) (q (q (q (q (q (w 0x229c0bfc7550157 0x59412f80470086 0x226c3a480550982 0x1f403d80df0032) (w 0xf7c0bf419980ea 0x1f403d80191136 0x37c02a819900ea 0x59412f87490982)) (q (w 0x8ec11e802481bf 0x3400086c102ca 0x6ba0bfc00f000a 0x1f403a80450082) (w 0x144c24980b28333 0x16042a485870b0a 0x110c30c823f0a96 0x1d0c01b840d09de))) (q (q (w 0xd9c22981650ae2 0x2ce173856707ae 0x165447583e302c1 0x10402188f282c3) (w 0xc3416181da8337 0x13bc0cd86fd0166 0x1d643a481610ebe 0x131c26480a10a42)) (q (w 0x5fc3988199095a 0x37c39c80010d82 0x1f40078005001a 0xe3a059c32b0652) (w 0xf5c206891106fe 0x268206fc2e70ace 0x2aa0b0c047008a 0x16440bf805502ea)))) (q (q (q (w 0x2ae07481650476 0xc220cdc6090141 0x117c05041a7891e 0x6b625180a08353) (w 0x14820d7c4a70141 0x131c05041b5891e 0x71e26280a08383 0x132a0e4c4c30141)) (q (w 0x6e405041cd891e 0x73e28e80a08373 0x2820e9c51f0141 0x6f405041b7836e) (w 0x75e34580a0837b 0x2820edc3db0141 0x192405041df841a 0x7b657880a083c3))) (q (q (w 0x2820f9c5b70141 0x93405041f786c6 0x80e23380a08403 0x1eaa102c4650141) (w 0x22b40504207891e 0x836247874c8417 0x28210cc4790141 0x6fc050421b85f6)) (q (w 0x262478008837f 0x282116c8cd0141 0x25e405042318c4e 0x9061f880a0847f) (w 0x282078c48f01e1 0x123c065405f80be 0x90e2478a1e8197 0x48203cc0790141))))) (q (q (q (q (w 0x123c0084121891e 0x1d640b080a08023 0x1ec00c889a8143 0x8420b0c07500fa) (w 0x53414785eb0a16 0x266407f801d0572 0x1f403d80410086 0x436081650476)) (q (w 0x1b4c007800d000a 0xcdc2cf8367048b 0x2cc0238045040a 0x1aec0b2825f02ea) (w 0x1400680010d82 0x2941224045801e 0x1412f817506ce 0x1140b2800f001a))) (q (q (w 0x1435d81650ae6 0x1baa022c00f001a 0x226c35c804512a2 0x1bec03a807d00f6) (w 0x3c006800502c2 0x29635b816e808b 0x3fc0a6828102bd 0x1bec2f98017081a)) (q (w 0x97c00080190d82 0x226c02286b907ae 0x1ec03a80410086 0x3435d816500fa) (w 0x44a022c005001e 0x16a40078005001a 0x1bec1f281008167 0x104021814d02ae)))) (q (q (q (w 0x1060078005001a 0x1084104819d0dd5 0xdc0af840f0686 0x1400680470e86) (w 0xb3c33d86cd001e 0x1baa01bc0410166 0xf9407fc3d1114e 0x230c02986fb006e)) (q (w 0x13bc05081a5022a 0x1adc5078533099a 0xb3c33b86790c9e 0x10c12f80b30082) (w 0x5d40228165008e 0x1400683670d76 0xf2407f4037801e 0x1400680470086))) (q (q (w 0xf7c4534053801e 0x1bea021c0470086 0xdc00b80030156 0x11402186eb0ae6) (w 0x594007800d000a 0x180436686708007 0x142c50782110dfe 0x104360896315d6)) (q (w 0x5d40b2825f0002 0xc02280530d76 0x3c002800d06ce 0xc01b80168007) (w 0x1ae4002800f001a 0xe0078005001a 0x66201bc17f0df5 0xa020c0030382))))))))) (q (q (q (q (q (q (q (q (w 0x5cc36040438332 0xc04173817706e2 0x15d4375889b1216 0x1441e483e307ca) (w 0x15c403e807b00ea 0x1b3c22984ad02ca 0x1ae41b380410992 0x1400680030086)) (q (w 0xc0e28037001e 0xe0068005001e 0x37c2a4854d01c9 0x159425d82e709de) (w 0xdd41e14005881a 0x6412d86fc801b 0xa1404e400f8006 0x1bf401786d2806f))) (q (q (w 0x10600086c10032 0xf02006c3df0019 0x13041b386cf0d6e 0x3dc0ef81c90c76) (w 0x1ae40ab805505d2 0x1b0401281c505be 0x400686eb018e 0xb7407480190dfa)) (q (w 0xf4c00186f105b6 0xb6c020800d0dd6 0x6437e80e905ba 0x6cc35d400d8006) (w 0x4360800d04ca 0x70c007400d81d2 0x5c00c86fd0666 0x122a006c003001a)))) (q (q (q (w 0x15ea007c1a90392 0x212020c3e3078a 0xc16e40438006 0x11e00182d8808b) (w 0x170a028c00314c1 0xc12d40538006 0x1ee001887e80eb 0xca03ec00301f9)) (q (w 0xc09a40338006 0x2161bc85608007 0x27620883290239 0x4da050c21f0329) (w 0xa2440c40ab838a 0x122c0bd81048167 0x75c0d781df0bc6 0x6a40e481ad037e))) (q (q (w 0xdf401988c481bf 0x3de069812081cb 0xc1c03c80e30359 0x2c400484c912fe) (w 0x7844a6821881c7 0x88c03e83a481fb 0xf9411982390abe 0x25340d640ff8cc6)) (q (w 0x41611381408203 0x1061f181470081 0x782089c22b1349 0x1a8a08ac21b129a) (w 0x1b5c01e411d87aa 0xd541ac8494807b 0x21ac1d6854d0243 0x114c3a041358d56))))) (q (q (q (q (w 0x12b4264881f09de 0x4de1ac835506a6 0x206c20683710939 0xf241f283e3102e) (w 0x5061ab835506a6 0x1b140a3c15714bd 0x15740d741618d56 0x31c3e081b904b2)) (q (w 0x3ac0b083b3017e 0xd544c3888f1036 0x205a075c1c106ae 0x1ff2075c0eb0032) (w 0x1b240a3416586aa 0x3a405541478d1a 0x5ce140814e8157 0x7020bac56f0659))) (q (q (w 0xa0401a4137826e 0x5de25d81d8806b 0x235209fc589027d 0x1c4037806d0836) (w 0x5ee190831f063a 0xd4c054854d0c31 0x5fe2b382e706aa 0x29e20cac3c90af5)) (q (w 0x13040ca817f0336 0x1ea4271817b102e 0x17cc20181ed0b8e 0x1c4037806d0256) (w 0x201c190831f063a 0x5ee00088290b2a 0xc7c0bd828911a9 0x1b4038806f063a)))) (q (q (q (w 0xd5409a417b8642 0x201a09ac56f06ae 0x20a20bfc17b096a 0x283a0cac5bd0002) (w 0x201c1e881350dea 0x5ec1ac84c90f52 0x6560ca817f1036 0x21ac37a8519100d)) (q (w 0x65440f84530242 0x206c0bd856f02fe 0x1dcc1e4826e8243 0xd4c4a888eb100e) (w 0x5fe2f9812106aa 0x5fa0bdc4b702f5 0x4414853113aa 0x1ea40bd835906a6))) (q (q (w 0x2ac4a8877282f7 0x48400088290be6 0xd4c1ae412182f6 0x14d4090882506b2) (w 0x23520bdc8070a7e 0x15a43e08829005e 0x1c4037806d0ae2 0x5fe190831f063a)) (q (w 0x15e407285e30ac1 0x1f04414821f0afa 0xc1c2b9856b035a 0x6a40e4888f1036) (w 0x1b40bd8a7902fe 0xc7c18e807100de 0x22c43e0417b8642 0xcf20ccc573032b)))))) (q (q (q (q (q (w 0x1ea40d2c0550982 0x66403383df0462 0x3fc3b983dd02fe 0x1bc036817b04f2) (w 0xc8418f831d00e2 0x6944034067900e 0x1ea409b857c82f7 0x484412877302f6)) (q (w 0x29ea0bdc3df00ce 0x12b420182e1025a 0x5ec4468143074a 0xde4403835506a6) (w 0x49c46a412d87be 0xe941a3802d0212 0x1dcc07f80030286 0xde41ef812d07ba))) (q (q (w 0xc74038806f00da 0x4b64038321063e 0xf9400381dd1541 0x269c3e1849c800f) (w 0xc256800706de 0xd541a983e5111a 0x206c1e8806706ae 0x1b12003c807025a)) (q (w 0x1ea452f80eb026a 0xd4c18c805501de 0x1dcc0b083b3028e 0x4b440d83d1000e) (w 0xd5c1aa8067100e 0x3d4258881e81df 0xecc06387c101d6 0xd5c1aa83d102c2)))) (q (q (q (w 0x1ea2075c81b0ee6 0x51c07780eb02ca 0x206c1e880070ee6 0x1e4038067025a) (w 0x643b981410af9 0x1c40b8121104a 0xb84306848680cf 0x44453c84e304f2)) (q (w 0x150c47d86890b5e 0x216443880670a7e 0x10341eb8a7b0d8e 0x1bc036835706a6) (w 0xc8418f831d00e2 0x209400388170aca 0x652033c8070242 0x16bc0e482790ae2))) (q (q (w 0x1b1c173887114f2 0x10341eb8a7b0222 0x1bc036835706a6 0xc8418f831d00e2) (w 0x209400388170aca 0x14fc03388070242 0x1adc507406d8a86 0x4dc53d87a90d96)) (q (w 0x19c036840d07ae 0x4844128359100e 0x2132003c007102e 0x44b140678326) (w 0x6e4217830680db 0x1c34c406f845a 0x1ce003807280e3 0x181a075c0070c3d))))) (q (q (q (q (w 0x1c2fc40ef800e 0x48600383228223 0x192a096c0071465 0x1c3094135800e) (w 0x50600384e6826f 0x6a0a1c00713e1 0x1c083401b800e 0x1e0038854820f)) (q (w 0x51e1b883cd0725 0x1c20b0c1a30339 0x59617780718d06 0x1b41db808b0025) (w 0x5fe10f856082f7 0x30c41a83bd0f6d 0x20543ce85f50722 0x3dc36040c39086))) (q (q (w 0x8d4050818f0326 0x3de0018115043e 0x484003845d0101 0x15e425682a6800f) (w 0x48619a841e8103 0x58a0cac9990f25 0x135455d41998496 0xd342018505088e)) (q (w 0x258c51a812b0b8e 0x21c436681991066 0x14641b386f70dfe 0x20d42bd83c91016) (w 0x20bc0ca87db0002 0x164c086826c8333 0x15fc0888073051a 0xbbc285821d0d02)))) (q (q (q (w 0x79c0f481e501da 0x7d409181fb12b6 0x19ac32c86d70d6e 0x19e40bb804f0096) (w 0x21dc04b86730cea 0x61413d84f302ae 0x171a025c265097a 0x2a82027c06d050a)) (q (w 0x28400886fd031e 0x6642bc81c915c2 0x198c13c887680e7 0x2a840c781970dfa) (w 0x99402a80810cee 0x2b843d680730eee 0xc2039c1991016 0xc612f828f13b2))) (q (q (w 0xc4040c1950fb5 0x66457087ad0336 0x2b82039c0730f8a 0x1ba204bc0f91212) (w 0x258442440ed8b52 0x6ea076c91b01da 0x20f41e484af08a6 0x30c4a8857b03da)) (q (w 0x20d440a82e70ace 0x25e04b884301da 0x3b642c86d71555 0x1e0205cc0970171) (w 0x16c207cc09702ae 0x219c2ec410d89f6 0xa448d883d04f2 0x3e405c88350f9e))))))) (q (q (q (q (q (q (w 0x2e604b8781047a 0xfbc0f940f99542 0x2d402f81ed0372 0x1aa438c86d911d2) (w 0xf7c183879d1332 0x13ec2b18815024a 0x64c34b884306fa 0x20d448d80f902fa)) (q (w 0x2e404b87810032 0x25c46b8848812f 0xedc10b40978172 0x1b4143809d0116) (w 0x1f3c10f8604813b 0x19dc05f80c70c9e 0x1edc13282cf12ca 0x259c42140b5812e))) (q (q (w 0x24404e80c702fa 0x22c43f288490f9e 0x2d413c827b0502 0x55c3ce804d107a) (w 0x1edc132805507ba 0x89442f4091812e 0x2440618780813b 0x11b42e083bd106a)) (q (w 0x19544c587808123 0x61441a870101fe 0x24604883bd0a32 0x2a61b883010151) (w 0x212404880970f6d 0x2d610782428123 0x7c205cc3f7086d 0x2fe2f889d30b3a)))) (q (q (q (w 0x1baa063c0011079 0x26207cc16700ce 0x6c40c688ef0992 0x26606380f90452) (w 0x223441d80051059 0x26441b80c70b7a 0x292415d40c7901a 0x146207cc5e7105a)) (q (w 0x13cc07c86d90df2 0x20340e08099106e 0x232c0244099818e 0x264041809901b6) (w 0x16ea024c09907c6 0x1de10f80d700ee 0x21ba034c21f00d1 0x2a82041c0f70186))) (q (q (w 0x20d440a80998182 0x20e07b88430106 0x1862060c70b1045 0x52c05c40c78fd6) (w 0x35e09e80428173 0x10da019c033046d 0x11206dc3ff028a 0x24941d3817b002a)) (q (w 0x11620d8139076e 0x1d207bc7e90cd9 0x121408d82370446 0x4e4022806b104e) (w 0x229420d83b70116 0x165c3eb404580da 0x5440ac80ea80d7 0xb4403882f080eb))))) (q (q (q (q (w 0xb9c06380a880e3 0x22e18084af08a6 0x582054c3cb071d 0x7240d640c788b2) (w 0x215c50740eb8352 0xd9c36286f5088e 0x3e43f589b681f3 0x7da07cc5950dea)) (q (w 0x1d9a037c06f0372 0x55c0af4025804a 0x16c2088c3dd04ca 0x46e27b816f113e) (w 0x496405840d1025 0xb6a09cc0190ef5 0x4f600a800b0026 0x1dc20a2c4c10f19))) (q (q (w 0x25342be414b8982 0x586000884282bf 0x31e24d80c70929 0x1ae4b9806b01b9) (w 0x1084577854d02e9 0xc042bf85ed0a16 0x59e2cc888281bb 0x17a20bac20f0369)) (q (w 0xfdc1fc819b016a 0x1cd42e3841f013e 0x218c426409f8256 0x5ee1528768816b) (w 0x8f43df88671019 0x65600686fa831b 0x6b205bc563016d 0x1d920ccc5750bc6)))) (q (q (q (w 0x5ea078c78d01e2 0x2c0ca417b8f7a 0xf433a400b8026 0x4e132814f1256) (w 0xf626480e30ea1 0x1f3a071c139105d 0x1da2041c0010106 0x2a09cc7c50032)) (q (w 0x64405400b802a 0x6441940158ee2 0xf5c064414f8efe 0x68e25d87a68193) (w 0x3841d78133007d 0x18f4075403f833a 0x33438d84b50d6e 0x38614084f70b62))) (q (q (w 0xd9c099c565081a 0xc1c3c9879b033b 0x2c444685bd0f1a 0x43ce80ab0eca) (w 0x22c3ca40b18992 0xf5c3cd85f312a2 0x1e342b38367000a 0x1e7405587650f26)) (q (w 0x22e05887970002 0xf9416a84550cc1 0x2ac3b2808b015a 0x1e32045c0010f3a) (w 0x16f43c9879b000a 0x1d9404581c10402 0x1e5c000879d0156 0xa0403f408b8162)))))) (q (q (q (q (q (w 0x13bc0c28012815b 0x26da009c2810ac6 0x1e34140807f0dee 0x22c3c184bd09ee) (w 0x1e340d3819c80ff 0x1fc3cb80530f26 0x1adc4db878c80a7 0x1d94058c1730cf2)) (q (w 0x1e0c25b84f700a6 0x43ce40538116 0x1c0442d8172833b 0x12dc05841a5936e) (w 0x2c6045878309ee 0x2c43b281331499 0x15ec0d3878d06ce 0x14e03f879700a6))) (q (q (w 0x1e5c02989090335 0x1adc4db40b180fe 0x16c438d878d028a 0x13dc0458783081a) (w 0x6640bf41338502 0x1e4c072898701be 0x7840cd80b10266 0x1e5c02981a90392)) (q (w 0x672029c08b00fe 0x1fe029879b0be6 0x1e74032804b0039 0x1ccc43787650002) (w 0x1e6c04587830f12 0xe0c0cd879700a6 0x1e0a025c07f0942 0x66c3cb808b077a)))) (q (q (q (w 0x12c3c9807f0f1a 0xce409085c48097 0x67c0638243036a 0x10842f4850b041e) (w 0x81c51d80d101ba 0x21ac3b289510f2a 0x1ccc07c80190d56 0x12c25b807f0f12)) (q (w 0xf242ca808b0f06 0xd9c029879b11d6 0x289c34940658706 0x3c402a811d04ca) (w 0x293425087650f2a 0x1fc1b380650f26 0x22c3c1804b096e 0x1e34029879b11d6))) (q (q (w 0x16c084404b833a 0x16e140810c80a7 0x112032c22308c5 0x2b244db40458512) (w 0x212427b81a480ff 0x1edc40a84c1008a 0x24440a4045812e 0x210c00988490166)) (q (w 0x1edc05d804b008a 0x12a022c0e9012e 0xc400e808b9332 0x1edc0418003022a) (w 0x20e0228781012e 0x30c43783151069 0x6140228781102a 0x25c3db80831086))))) (q (q (q (q (w 0x20e1e88668808b 0x169a048c4f71481 0x4022409789ea 0x2ce20680c88163) (w 0x16c202ec05d0469 0xa2402540bb881a 0x12b40af80e08187 0x159400c89b70ece)) (q (w 0x1ec41b3840d09ee 0x1c6c35b80c7800a 0x1ed427b840d0b62 0x3263d382790186) (w 0xe740bd80031391 0xa3c2d8871f10b6 0xe8c3cf8403024e 0x9e4133828b005e))) (q (q (w 0x13dc2d48001008a 0x3243d6837907be 0x52449e408d811a 0x5e409d80bf066a) (w 0x208c15781050182 0x5ec017828b0b42 0x11406487ad004a 0xbe04685a90002)) (q (w 0x16244c483670f4d 0x1ec42b18063003a 0xbc4468003095a 0x3243d6827909ee) (w 0xbc06187b4805f 0x171c2f980b0805f 0x138c27b87b500da 0x94458817a80c7)))) (q (q (q (w 0x9601780ff0162 0x13fc0be83150f61 0x59c52582390f4e 0x17cc39a809f0b8e) (w 0x4022802f00da 0x1e9a046c0250f5a 0x16c438d86b7018e 0x2343da8281081a)) (q (w 0x943d6802f00c6 0x95c0de80d6804b 0x104c025406384aa 0x27e0e2830e811b) (w 0xe72058c4bd0ef5 0x7d205fc0ad0cea 0x582060c18503ce 0x18a42d640c78256))) (q (q (w 0x34614088008193 0xd9c1d085890101 0x1cc40282811016 0xf2040c001105e) (w 0x64c07a805d0aba 0x2ac3bb81c500ce 0x20400080450b52 0x1bdc048880a807b)) (q (w 0x8202ec03d0f5a 0x1d409b861b03d2 0xb3c0a8845b14b6 0x19643f7874f0582) (w 0xa042d88407012e 0x174438804b09ee 0x202c048870110b6 0x16ea010c03d0f5a)))))))) (q (q (q (q (q (q (w 0x4406980eb07de 0x2a84183818f0dfa 0x2664050804100ee 0x8412f80730f8a) (w 0x1c0442d81730eee 0x1eb4025880b0122 0x2040008045007a 0x8440280728043)) (q (w 0x19fc28d40218002 0xa0c025403d8d02 0x143428980ce8083 0x19e25a89b680bb) (w 0x14b41b384f71025 0xeac18340738a62 0x8fa024c049045a 0x157c0194075843e))) (q (q (w 0x20625e895a8067 0xaf2055c2d102c9 0x12403740cf80f6 0x1be2b1816a8093) (w 0x11206bc5a10089 0x167c02240dd8b3a 0x3862f9804481bf 0x112075c5e30089)) (q (w 0x179402240f1855e 0x4160e9804481f3 0x112086c4350089 0xac40224115856a) (w 0x4ae0e780448243 0x112099c5eb0089 0x17a402241378bda 0x1162f880448277)))) (q (q (q (w 0x12a0a2c5cf0a45 0x106c02541198232 0x5760ae804a8293 0x12a093c1270095) (w 0x295c003404b8252 0x4a60b68254800f 0x4de09d8175026d 0x29ca054c3710151)) (q (w 0x1120afc1eb0cae 0x7ca0b0c0d701e2 0x6e402f813101f2 0x23445f405f83da) (w 0x37409e81ac811b 0x5fa09ec55501be 0x6401041658352 0x5ae06185c882cf))) (q (q (w 0x12ec451416d8ab2 0x2104409828f09e6 0x5d605387e30f9a 0x1fe0c6807f10ed) (w 0x1342bc8157095a 0x13dc053823d003a 0x88410f816d02ea 0x3a411281950e12)) (q (w 0x5b611180190042 0x12ec05381570319 0x7400c8021009a 0x9f43fc883682f3) (w 0x5e442087c9009a 0x5e600e80190042 0x5d40ab84f700fd 0x8f400c8021009a))))) (q (q (q (q (w 0x38400e8179014e 0x884384816d0002 0x8940ca80190042 0x1fe10f80e90446) (w 0x1fc00c81490041 0x5d601a884082db 0xf7c01281110319 0x100c10f855d12fe)) (q (w 0xe940cb815700fe 0x3a4112819505f2 0x64010855f0446 0x5b411080a7003a) (w 0x1adc28c881281d3 0x8f401a88770cf2 0x87c11e80e902ea 0x884053807f0806))) (q (q (w 0x42c3f1407f82da 0x3ec0ae847481d3 0x14c0938adc81f7 0xf94085c1910472) (w 0x1dec11182250d9e 0x404029412780fe 0x53425684b50a16 0xd9c18580cd15aa)) (q (w 0x92c27b840d101e 0x21042c481270042 0x15740c882390186 0x894367807f0ef6) (w 0x87c3e4828f0446 0x40611087df04f6 0x138c06180e10b8d 0xd9c0b789b71082)))) (q (q (q (w 0x19e440789570d6e 0x1ec412f8001058e 0x1f7c147827b0202 0x156410f82210f92) (w 0x54c4df81028203 0x10f4355887107ca 0x14d429d824b0882 0x46c37a86f7029a)) (q (w 0xd9c0488745154e 0x9ec3d8880f09ee 0x8cc06188410b12 0x40e109801d0202) (w 0x46c12584030305 0x1f44078367154e 0xa3414787c9010e 0x9ec05a82350206))) (q (q (w 0x8cc06188410b12 0x255c109801d0202 0x454031407d8f62 0x8ca021c15d0086) (w 0x2702031c8410186 0x44c03481d501f6 0x39c0c586cf01a6 0x62c3674087846a)) (q (w 0xb8c00340d38322 0x12d40f381e9004e 0xfcc13580a9028e 0x26243448775106e) (w 0x35409f866b0d4a 0x1c4c38c83d706ce 0x1f242c48215051e 0x1f7c0b1880f01a6)))))) (q (q (q (q (w 0x8d404384f7081a 0x1d5c010824b0426 0x40403e80630502 0x1ec0738094800f) (w 0x1e080807d000e 0xa441b892d1305 0x1043ef8215051e 0x40403182330502)) (q (w 0x1dec11e87c901c6 0x2a2c24c4027800e 0x1bd429c828d10d6 0xc044db89891146) (w 0xc1c02f820d096a 0x33c1ef8367106e 0x1f7c2c484f7101e 0x18c13c80410186))) (q (q (w 0x1dec08080271162 0x203a013c00701c6 0x5cc33c86b70122 0x9c3d880070ef6) (w 0x30c0a480c6804f 0x1c07180271082 0x9e1b380f6800f 0x17e00389570345)) (q (w 0x7440e581a10035 0x37c06e800a80c7 0xd3426a85048017 0x6c0fc407d8b8e) (w 0x5540e8865d03fe 0x193438f815106ca 0x2fc02d80b70236 0x12f4140840d015a)))) (q (w 0xef4409818509e6 0x6e0038021004a 0x61412f83150f7d 0x84003801b004a) (w 0x21e28580808037 0x58413b805901b5 0x16610f80d701e2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,15369674905),(2,68726255427657),(3,1867876),(4,8449428533810157363303),(5,138002400739454),(6,89070240825369),(7,125907236061286),(8,824251101054394471),(9,68726255067161),(10,14228324424),(11,1134996176338190460),(12,696345),(13,1135032464651501736),(14,1523770),(16,1736788),(18,1376296),(19,32644834381155881179185177),(20,968391030088212632),(23,12684951592),(24,56628808704041),(25,125908242890898),(26,68725651210265),(27,140754468700347),(28,15827869416879370706970),(29,13134604257418516668457),(30,11990951162494266949678),(31,17678415029056564073714208831874271833172036732771605804089350),(32,1548475),(33,55314924013425937037115494),(34,1126030763626053758),(35,108312768168068),(36,125906363687014),(37,120957017735308),(38,14765711573),(39,140754468831419),(40,1125997774250328196),(41,972870438983245957),(43,9740061028098951421956),(44,8781492452832788553854),(45,208915598712924),(46,33551491928953644879429638),(47,15302197353),(48,92368641532036),(49,6003850757180722660320297097609229),(50,137454323122339),(51,202317388111945),(52,118759537975446),(53,77380587539278989488226328),(54,2072827),(55,2535603290470768222057908778074148),(56,32040223973972566092587012),(57,202327051845736),(58,104465886945382),(59,100616589533337),(60,1062975417483559014),(61,14295916713),(62,9445872513900009521340),(63,1466393),(64,202317522313257),(65,1477237308465422404),(66,1126024166086713522),(67,202326179356713),(68,138548666146840),(69,187),(70,14698610901),(71,1135028060698624084),(72,202318528716841),(74,1026937827122946180),(75,208915598516284),(76,100612092633161),(77,13134644785966536532009),(78,137454121836691),(79,7047274537),(80,15369429125),(81,1126028564334477490),(82,233654610362448),(83,16912957501),(84,12544308438262644121668),(85,32039855012065095822385156),(88,1026904284970950680),(89,4612235513112969158692),(90,15302197395),(92,122610379309247),(93,1711436585125978172),(94,13208400240362920927302),(95,4612154448318132846633),(96,90673421422713661039124515),(97,2072765),(98,846786653651262990050518097945),(100,2535603293493636245479784396062770),(101,180326819889219),(102,37783211994028202860871740),(103,118761551446185),(104,68726255329316),(107,16845856894),(108,1134975282596978729),(112,17249050750),(114,1044961022195704019),(116,1135009372893577279),(117,141304090452094),(118,8458052039456695282286245492465732),(119,1841997538375368710),(121,871613155168330746918211231813),(122,15369429161),(124,141303284752510),(126,8449563648946810855526),(127,14295728281),(130,131403384602726),(131,6490633543660498179980323822428166),(133,7969952804980789551237),(134,122610245099646),(136,414371301919367193),(139,563017030543646761),(140,12550627475),(142,99135717629535929439035400),(144,105015911243902),(145,107605466460576114031427620),(146,138552692940872),(148,886422498857074000056566865993),(149,131407411134566),(150,49848240565023718711480144645125701636),(151,1711436585864364092),(152,17249042559),(153,1153058959533785214),(154,973128469113632278444939690020),(155,9445858994303892701287),(156,116560447602742),(157,1153058959534047358),(158,9261337509270549151846),(160,20771540461079817616619605292824846342),(161,1837526928325255234),(162,131407344418943),(164,16980353237),(165,83569930477592),(167,138552693424252),(173,37783211994019955785302072),(175,311994441502579277911518699554),(178,1126025815018365030),(179,1736729),(180,9297983254902872915992),(181,140754468946140),(183,202318528970832),(184,1711436585663037531),(185,175930249388057),(187,1445711010622537769),(189,100066833662009),(192,107598678076773038303813667),(195,13134644785965663854597),(205,17181745254),(211,1630311),(212,15369789542),(213,15369470115),(214,1071984269831225446),(215,1044959371652808806),(219,96218610196582),(222,100617059360870),(223,70126036357782601903415398),(227,128108473950310),(228,15638241382),(230,128108406833255),(237,129757741351014),(253,13134568226422339960868),(257,1044943977483362406),(261,1071982616738316390),(280,14496899174),(286,12214280217),(288,100616656592998),(362,972894629447147673),(363,13135108664975163940900),(375,11953868503918762827780),(387,1753287),(391,11275149415),(393,139100436070454),(394,55531042054180),(407,195721056526377),(478,55531042054185),(577,958536),(617,16912818237),(636,1711436584656150588),(652,24696889417),(653,13503584176538450182190),(680,6087988561354695680060),(681,32644834448723071877021704),(728,1711436585126035516),(730,14430150749),(765,103366308208694),(767,14647012050793696116740),(779,3350793),(795,574461911299311592317274849416),(796,3449113),(810,3547433),(812,3416365),(813,4612235513111291174924),(814,3547437),(817,1540243),(821,3383611),(838,3449161),(845,175926021677112),(849,99135717634043377827258376),(850,3449173),(853,3383639),(858,103365435654168),(859,3481969),(860,89070240825416),(870,3514721),(875,3416421),(876,3449189),(897,999917878962200774),(906,4612235514213554421796),(936,8560320698774942154884),(968,117659958960200),(1014,1540283),(1020,391846156889939993),(1062,1343635),(1064,37783211994028202860814396),(1065,1711436585663037499),(1069,3547457),(1077,3383655),(1080,3416445),(1084,1585317652275470353),(1085,119307279974472),(1093,1711436585663029308),(1094,15571001497),(1105,3984965134418845335577),(1112,1540279),(1162,4612208486565657632800),(1166,202317388120081),(1169,8560320698775009304709),(1175,37783433390989184003276860),(1179,4612208495361750663223),(1180,563013729055604791),(1190,14564253849),(1192,17181630617),(1195,15301681193),(1201,16980598910),(1219,15571001543),(1222,75566313316601913243377842),(1243,202317388120137),(1255,563007133730807868),(1265,139100503080984),(1311,13134604256868827963428),(1329,10330573028833030774791),(1350,107598678076774687773073476),(1360,1499300),(1363,4612235521360581492796),(1374,124809067012292),(1385,1135009372893569078),(1392,17181745321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2487028 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3bc08784270071 0x1bb437985ff026a 0x2474040851b0dde 0x17c3a38039830e) (w 0xec38d86b70e3a 0x1b642b380c105ae 0x7d40f281e90e32 0x103402d871f0cba)) (q (w 0x1624059828109f6 0xe202fc007030a 0x1c6c35b871d097a 0x1b642b380c10076) (w 0x7d40f281e90e32 0x103402d871f0cba 0xe60c2828109f6 0x78c02c805f0039))) (q (q (w 0xa0438f865d03ea 0x1adc27d8087030a 0x1c206805b0e36 0x28fc0fe815e80b3) (w 0x2c404080390302 0xec16b80590e5e 0x197436c86b703ea 0x16c38f87190e36)) (q (w 0x159c20684fb0502 0x1c00d81850042 0x94003802101b2 0x11ec01180aa8037) (w 0x196436b81f90136 0x13e42a381070cea 0x158c44585ad02e2 0xe614084fb030a)))) (q (q (q (w 0x1efa01dc04101fd 0x7449b805981a2 0x158c0c284fb0076 0x61402c403b800e) (w 0x1c00d803b04be 0xa6403181f88077 0x2fc1b2865d0caa 0xe425e81410e3e)) (q (w 0x158c0c284fb0502 0x5ec3b4872f0eda 0x1c00d83830076 0xf4443c812c8073) (w 0xf4497403b81e6 0x7ec011851905de 0x7a40f289570246 0x197436c86b703ea))) (q (q (w 0x196c38f87190e36 0x742c48853022e 0x158c1c184fb0082 0x5f414088b1000e) (w 0xe601c801b1542 0x3a434d81771025 0x1043e6825f003a 0x100c01d403d81fe)) (q (w 0x7ec091804b0046 0x18404981f9065e 0x197436b86cd0056 0x1bdc37f81090d56) (w 0x146402186f50e02 0x7408f8813039a 0x6143ff808d0082 0x2d407f827907ca))))) (q (q (q (q (w 0x87c279888d095a 0x1c01e8aa100ee 0xf9401e806902d2 0xe43bf801b000e) (w 0x4c003401b804a 0x9c40940138036 0x61425e84f304ca 0x94009801b000e)) (q (w 0x4ec4a880b88027 0x544b1816b0266 0x384061896300fa 0x4c0038021077a) (w 0x524070816a8037 0x9400989630036 0x9e43f680a68027 0xc5433186b88037))) (q (q (w 0x8e40be81910316 0x4c00380238042 0xdc4175803e804f 0x7940f4806f0f22) (w 0x9ac1e483e310f6 0x19ac35586cd0462 0x1c4c38e871502b2 0x1f9c05d8589122a)) (q (w 0xc5440981250e8e 0xa3c2b3823b09e6 0x11bc064402b842a 0x21ec3c883710152) (w 0x1a940a6805307c6 0x162438c89150d72 0x8ec05d840d000a 0x5f442682150ace)))) (q (q (q (w 0x56430b80568073 0x3b41658a8d0286 0x1c0437b885b0dae 0xb9c28c83670aa6) (w 0x1ffc40983d70976 0x62411a82230072 0x159c279802b02fa 0x71400d8019000e)) (q (w 0x9c020801d051e 0x52013c0210026 0x9c3bf802b800a 0x9e00380210032) (w 0xf9404a810b05a9 0x9c01cc01300f6 0x1ad403f82328077 0x1adc28c8770807b))) (q (q (w 0x214c49c871b047a 0xfe11d84f30ac6 0xfc3bf87f91075 0x134c01e8041003a) (w 0x9c01d823b0052 0x17ea013c0070026 0x154412040299162 0x142c487bf1542)) (q (w 0x1f3404c8812800b 0xa4020801d000a 0x1c01c801b0042 0x53a002c013004e) (w 0x1d200dc0210056 0xb2c0be828d0e2a 0x1dc43df81571542 0x1c6c42d86b70a32)))))) (q (q (q (q (q (w 0x158c42985890e3e 0x4a403a402989e6 0xf7c146886b1076 0x146406788a30dea) (w 0x1f34409807f0976 0x10400e80290efe 0x1400d84d3007a 0x4c00384f3004e)) (q (w 0x48426f81ee800b 0x4642b0827304ea 0x3fc011401b81ae 0x30c01e80c3000e) (w 0x11a002c0050026 0xfdc09b40078446 0x1600080048027 0x4ac283402388da))) (q (q (w 0x1e424581ad05e6 0x140d481c70326 0xbcc0058084804f 0x64c013848b060e) (w 0x9e00281a9038e 0x9c2458225000d 0x6a40e389230326 0x64c0024007800a)) (q (w 0xa62648004804f 0x12015c2f90009 0xbcc0024039890a 0xf628080048077) (w 0x1201fc2f70009 0x65c0024043831e 0x14e24080048097 0x1202bc48b0009)))) (q (q (q (w 0x2b84002405989fe 0x26004800480b7 0x1202fc98d0009 0x3c002406181ea) (w 0x18e0e48004801f 0x12034c1db0009 0x6a400240038006 0x1d603c800480df)) (q (w 0x1203bc20b0009 0x284002407981fa 0x1f6072800480f7 0x12011c02300e1) (w 0x66c00240338066 0x126024800480e3 0x12035c06b0009 0x6ac002406580ca))) (q (q (w 0x2160b280048103 0x512002c7510009 0x6bc0d681bd09b6 0x12c02b408780de) (w 0x194023402b8056 0x6b41838379013a 0xec28384d50016 0x1bc015800f00d2)) (q (w 0x2e031888d0002 0x1c0058987037d 0x18c446806f0002 0x2e04380ea800f) (w 0x28a00dc22f0035 0x212015c03d00b2 0x261c03e81ad0016 0x1bc00385790afa))))) (q (q (q (q (w 0x3842bc400780c6 0x18c003800b8002 0xee0db8076800f 0x1d2015c06d0055) (w 0x41401d403d804e 0x18dc09e80448077 0x8e401f802d0082 0x142c210800f000a)) (q (w 0x14bc22380270076 0x52c35b86cd004a 0x16c4066871b0e3a 0x103427b83d706ce) (w 0x5400c82810aca 0x1bc0008021029e 0x141a016c00700c6 0x3c002812b007e))) (q (q (w 0x2534013803d035a 0x1c4098857d00f2 0x18c003806f005a 0x2240a589ce801f) (w 0x124012814f002a 0x1c00780210032 0x1440578256800f 0x6b407580f9010a)) (q (w 0x1c03d894d0406 0x87c2be85790002 0x2c031806f001e 0xdf4019400780c6) (w 0x1c19a80128017 0x2c01c83a6801f 0x1b40a482370b96 0x9c11a40138186)))) (q (q (q (w 0x20342a480c48033 0x10ec02e804d0b5a 0x4bc20184070906 0xd4048816f00e6) (w 0x1adc53180cb09ee 0x1aac43886390d1a 0x19cc33a86770cf2 0x4c0ab828102e6)) (q (w 0x64012809f04ca 0x23a016c00700fe 0x19dc201868d023a 0x9940ab82cf0222) (w 0xce003836700aa 0x2c00d804b0019 0x9e405382370102 0x9401688130066))) (q (q (w 0x1fc1c180130032 0x56c052400b8002 0xa040b984f70cf2 0x17c55e400d84ca) (w 0x34409806d0ac2 0x20343818379021a 0x940d3809f0906 0xf241ee83d30032)) (q (w 0x1c000807f0016 0x2f400f80228017 0x1de418086a30106 0x4bc2018407009a) (w 0x21c434680970b62 0x1bd437b86f910d6 0xe0c14084f7136e 0x2c3b884b506ce))))))) (q (q (q (q (w 0xc43b5400d800e 0x16c3b48285005e 0x407089e300d6 0x16d42d84013800e) (w 0xf4437b877910e2 0x22427b800d136e 0x1dc425a80130efe 0x52005c0070016)) (q (w 0x2ec38d86b700ce 0x2c010828109ee 0x3c015400d800e 0x74110804f006e) (w 0x16c09c87670062 0x403680e113c6 0x3e003800b02ce 0x2c007800d029d))) (q (q (w 0x84001c0030017 0x32007c565001b 0x24005400d881a 0xc3c0034009800e) (w 0x2c00880068027 0x1e01880068017 0x242ae80030009 0xe01380290032)) (q (w 0x1f34569800f154d 0xc4c0298578800b 0x1b407080c30b8e 0x1c3df8367000a) (w 0x9ec00180250026 0x6000808b003a 0x13dc007800d10a1 0x30c00980170d72)))) (w 0x1ec030800b0086 0x9ec0008aa11162 0x8b003a 0x0)))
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
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
