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
private def s2486845 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 105015642742935) (lf 9076843046387410583718) (lf 1523770)) (node (lf 47832447049751) (lf 125907571875973) (lf 974931) (lf 47832447049751)) (node (lf 270367) (lf 14698569875) (lf 9445881521099734106302) (lf 270367)) (node (lf 8560118005452542083208) (lf 761933) (lf 3539273) (lf 8560118005452542083208))) (node (node (lf 1122313) (lf 101717040758936) (lf 128108474212521) (lf 1122313)) (node (lf 31338296188951) (lf 57729796874311) (lf 1859795) (lf 31338296188951)) (node (lf 1351717) (lf 120960574963908) (lf 3178761) (lf 1351717)) (node (lf 4228259887) (lf 139652943790238) (lf 3539287) (lf 4228259887))) (node (node (lf 1207006482650996740) (lf 8523341871) (lf 15906726117) (lf 1207006482650996740)) (node (lf 10671579283) (lf 1794253) (lf 17114783927) (lf 10671579283)) (node (lf 1368103) (lf 5973401685) (lf 3522841) (lf 1368103)) (node (lf 11879702697) (lf 15772442787) (lf 3539301) (lf 11879702697))) (node (node (lf 14027071633) (lf 175926021652512) (lf 16040927409) (lf 14027071633)) (node (lf 120958896832652) (lf 15906480269) (lf 208915397509228) (lf 120958896832652)) (node (lf 1035927981531652258) (lf 119311240331416) (lf 3359035) (lf 1035927981531652258)) (node (lf 12617973938) (lf 1062977070778040484) (lf 3391869) (lf 12617973938)))) (node (node (node (lf 10872832132) (lf 9076626847213796245654) (lf 57731273498697) (lf 1753174)) (node (lf 118207768879251) (lf 1026932878649892996) (lf 1007667) (lf 118207768879251)) (node (lf 10805829785) (lf 102762974726248130400632900) (lf 9408965512754617893054) (lf 10805829785)) (node (lf 3959808043) (lf 121510666338508) (lf 3260747) (lf 3959808043))) (node (node (lf 40134926082057) (lf 138001528627387) (lf 15906726115) (lf 40134926082057)) (node (lf 119307817394327) (lf 99135754527527676485877768) (lf 958565) (lf 119307817394327)) (node (lf 2751766533) (lf 103366625961301253300994070) (lf 3162383) (lf 2751766533)) (node (lf 7449468967) (lf 1585318751787155488) (lf 3375457) (lf 7449468967))) (node (node (lf 1433759) (lf 69823216672799) (lf 69826438291503) (lf 1433759)) (node (lf 14698373275) (lf 5436448837) (lf 2056315) (lf 14698373275)) (node (lf 56628540153895) (lf 5973401625) (lf 3359011) (lf 56628540153895)) (node (lf 3691405347) (lf 57731139018789) (lf 3457383) (lf 3691405347))) (node (node (lf 1812127763) (lf 1613893) (lf 17248886961) (lf 1812127763)) (node (lf 6375596055) (lf 1513254010118275088) (lf 208914994790492) (lf 6375596055)) (node (lf 57727112241161) (lf 16846135515) (lf 3375425) (lf 57727112241161)) (node (lf 1499191) (lf 1892455) (lf 3506557) (lf 1499191)))) (node (node (node (lf 2483200005) (lf 3825655849) (lf 15638257893) (lf 2483200005)) (node (lf 100615985488019) (lf 179226167279687) (lf 111830139851395718072385586) (lf 100615985488019)) (node (lf 2617548835) (lf 102762974726248130400518164) (lf 3227907) (lf 2617548835)) (node (lf 128655344124075) (lf 8523604055) (lf 3342673) (lf 128655344124075))) (node (node (lf 110511187370117) (lf 9224227823600260169882) (lf 1941613) (lf 110511187370117)) (node (lf 828750302635278472) (lf 119310502109321) (lf 8523800679) (lf 828750302635278472)) (node (lf 11342749859) (lf 119311441649815) (lf 3326223) (lf 11342749859)) (node (lf 16040452267) (lf 7181475939) (lf 3490145) (lf 16040452267))) (node (node (lf 5436088337) (lf 140200551866551) (lf 17114718443) (lf 5436088337)) (node (lf 12684845197) (lf 7315628109) (lf 1007675) (lf 12684845197)) (node (lf 127004935774371) (lf 5973286937) (lf 3522857) (lf 127004935774371)) (node (lf 1466531) (lf 107598678058756990325784612) (lf 3482023) (lf 1466531))) (node (node (lf 46730922074131) (lf 55531042086981) (lf 1153051262549885104) (lf 46730922074131)) (node (lf 12819112095) (lf 6107603027) (lf 14093884496544902529118) (lf 12819112095)) (node (lf 89464347826474012186542088) (lf 14698569883) (lf 3522881) (lf 89464347826474012186542088)) (node (lf 93696104730989123407855654) (lf 108203214782563847118798886) (lf 3408255) (lf 93696104730989123407855654)))) (node (node (node (lf 11074117765) (lf 12416639145) (lf 15638257833) (lf 11074117765)) (node (lf 963857191877664914) (lf 15436792007) (lf 2023603) (lf 963857191877664914)) (node (lf 11476967587) (lf 121510599237829) (lf 3326211) (lf 11476967587)) (node (lf 7315267621) (lf 140202699612375) (lf 3359063) (lf 7315267621))) (node (node (lf 110512261243017) (lf 8523341883) (lf 7315693645) (lf 110512261243017)) (node (lf 972878685320454280) (lf 8560262138234951729288) (lf 7986798647) (lf 972878685320454280)) (node (lf 15369314469) (lf 9076770979996205891734) (lf 3211543) (lf 15369314469)) (node (lf 3288719401) (lf 15772459235) (lf 3391845) (lf 3288719401))) (node (node (lf 10805715081) (lf 140200551833759) (lf 140203773452463) (lf 10805715081)) (node (lf 103364831690892) (lf 14832738501) (lf 17114816699) (lf 103364831690892)) (node (lf 127005875298467) (lf 119311307448473) (lf 3359031) (lf 127005875298467)) (node (lf 12282388627) (lf 125909316706469) (lf 3449251) (lf 12282388627))) (node (node (lf 1237015) (lf 117111747322053) (lf 958547) (lf 1237015)) (node (lf 14966579355) (lf 14430150867) (lf 14093884494345342271550) (lf 14966579355)) (node (lf 92919941079177) (lf 761947) (lf 3375433) (lf 92919941079177)) (node (lf 93696104730988573316399126) (lf 131407143297191) (lf 1245208) (lf 93696104730988573316399126))))) (node (node (node (node (lf 1204357) (lf 7010591510958326464662) (lf 9076870068535266164902) (lf 1638472)) (node (lf 10256777031044749778962) (lf 125908377247941) (lf 974899) (lf 10256777031044749778962)) (node (lf 2214797329) (lf 981902380739747986) (lf 9445881521099733975230) (lf 2214797329)) (node (lf 8560118009301034123400) (lf 6241820749) (lf 3162443) (lf 8560118009301034123400))) (node (node (lf 22541666164741) (lf 1531963) (lf 15638012073) (lf 22541666164741)) (node (lf 31338296188949) (lf 57729259970569) (lf 1859763) (lf 31338296188949)) (node (lf 2751766563) (lf 120960776315076) (lf 3326217) (lf 2751766563)) (node (lf 7449485359) (lf 6376071201) (lf 3211615) (lf 7449485359))) (node (node (lf 148437157003280) (lf 8523341855) (lf 15906676941) (lf 148437157003280)) (node (lf 14698143899) (lf 1925325) (lf 16577781975) (lf 14698143899)) (node (lf 30239321546787) (lf 48934106603593) (lf 3195163) (lf 30239321546787)) (node (lf 11879653521) (lf 1053968771944571042) (lf 3359079) (lf 11879653521))) (node (node (lf 7674638256168252833928) (lf 175926021586976) (lf 17248936145) (lf 7674638256168252833928)) (node (lf 2214846487) (lf 1712209) (lf 208915397509212) (lf 2214846487)) (node (lf 1384489) (lf 6376104027) (lf 3522875) (lf 1384489)) (node (lf 12349489316) (lf 1044961022799544484) (lf 3416479) (lf 12349489316)))) (node (node (node (lf 1089541) (lf 9076653869361651826838) (lf 57731273498665) (lf 1867876)) (node (lf 100615985504407) (lf 1026937276964839556) (lf 811091) (lf 100615985504407)) (node (lf 10805780625) (lf 102762089264516544363790356) (lf 2105598) (lf 10805780625)) (node (lf 3959775267) (lf 1826911) (lf 3342667) (lf 3959775267))) (node (node (lf 9740205152083120300036) (lf 9224227824150620029098) (lf 16040943843) (lf 9740205152083120300036)) (node (lf 119307280507017) (lf 119310502125765) (lf 958549) (lf 119307280507017)) (node (lf 6778331173) (lf 103367511432038939215151126) (lf 3211535) (lf 6778331173)) (node (lf 7449600047) (lf 1585317652275527712) (lf 3408225) (lf 7449600047))) (node (node (lf 11678236816) (lf 96114251522628260181950494) (lf 1648378493627318318) (lf 11678236816)) (node (lf 981886983952621714) (lf 7315529805) (lf 1040507) (lf 981886983952621714)) (node (lf 10847144907794660253730) (lf 48934106505241) (lf 3227943) (lf 10847144907794660253730)) (node (lf 3691405331) (lf 107598678076773038304280644) (lf 3506535) (lf 3691405331))) (node (node (lf 10403111059) (lf 46734412161093) (lf 1153052362330144944) (lf 10403111059)) (node (lf 6375858207) (lf 14027399313) (lf 2089087) (lf 6375858207)) (node (lf 26940786647049) (lf 14832853147) (lf 3408193) (lf 26940786647049)) (node (lf 30239992635415) (lf 61029942616103) (lf 3539325) (lf 30239992635415)))) (node (node (node (lf 4630683653) (lf 3825655833) (lf 128108608659657) (lf 4630683653)) (node (lf 118209782145171) (lf 127008023060679) (lf 2056439) (lf 118209782145171)) (node (lf 2886000675) (lf 121510599237843) (lf 3252619) (lf 2886000675)) (node (lf 3288686629) (lf 6376054815) (lf 3391829) (lf 3288686629))) (node (node (lf 92919001391241) (lf 1548475) (lf 7315742821) (lf 92919001391241)) (node (lf 972878685320454294) (lf 128107668906121) (lf 8523800663) (lf 972878685320454294)) (node (lf 125905424130211) (lf 9076798002144061571270) (lf 3195157) (lf 125905424130211)) (node (lf 12819226791) (lf 6778806307) (lf 3514795) (lf 12819226791))) (node (node (lf 5436219409) (lf 140200551866543) (lf 17114718439) (lf 5436219409)) (node (lf 14832607387) (lf 100344827939109294114897932) (lf 8523833403) (lf 14832607387)) (node (lf 100617059377319) (lf 119311441764553) (lf 3391789) (lf 100617059377319)) (node (lf 1466515) (lf 107598678076771388835266596) (lf 3359091) (lf 1466515))) (node (node (lf 46730922074117) (lf 55531042021381) (lf 974965) (lf 46730922074117)) (node (lf 14966595743) (lf 5704933395) (lf 14093884496544902529086) (lf 14966595743)) (node (lf 89464347826477860678582280) (lf 9224371956933029675162) (lf 3547567) (lf 89464347826477860678582280)) (node (lf 93696104730989123407855638) (lf 108203214755541699262988326) (lf 3441023) (lf 93696104730989123407855638)))) (node (node (node (lf 13221601413) (lf 12416639129) (lf 128108608430249) (lf 13221601413)) (node (lf 963870386419859607) (lf 1646665) (lf 2056419) (lf 963870386419859607)) (node (lf 12013838499) (lf 990910679573217476) (lf 3350935) (lf 12013838499)) (node (lf 1351106279309082636) (lf 140202699612319) (lf 3408215) (lf 1351106279309082636))) (node (node (lf 756688309946753156) (lf 4228309039) (lf 893029) (lf 756688309946753156)) (node (lf 1269787) (lf 8560262142083443769480) (lf 7986667575) (lf 1269787)) (node (lf 125905424130181) (lf 9076798002144061472918) (lf 3227927) (lf 125905424130181)) (node (lf 401449) (lf 15369789603) (lf 3424613) (lf 401449))) (node (node (lf 11879456905) (lf 1144019321196232862) (lf 16040960209) (lf 11879456905)) (node (lf 120957017735308) (lf 15906480325) (lf 16846250171) (lf 120957017735308)) (node (lf 127005875364007) (lf 119311374647496) (lf 3424567) (lf 127005875364007)) (node (lf 12550824083) (lf 128108474179749) (lf 3187075) (lf 12550824083))) (node (node (lf 47830433718291) (lf 125907840344261) (lf 958515) (lf 47830433718291)) (node (lf 12819095703) (lf 14698586323) (lf 141304358985919) (lf 12819095703)) (node (lf 128104447402149) (lf 6241869909) (lf 3424585) (lf 128104447402149)) (node (lf 105015777091735) (lf 9076870068535266394310) (lf 1376296) (lf 105015777091735))))) (node (node (node (node (lf 1335429) (lf 9076653869361651925158) (lf 9076870067985174806694) (lf 125358553464916)) (node (lf 10256777044239291965458) (lf 125908377182341) (lf 1007715) (lf 10256777044239291965458)) (node (lf 270361) (lf 1744981) (lf 9445881521099197104318) (lf 270361)) (node (lf 8560118009301034107016) (lf 14832853205) (lf 3195211) (lf 8560118009301034107016))) (node (node (lf 40134925950981) (lf 11585104751532957909034) (lf 1049465172316979368) (lf 40134925950981)) (node (lf 84628054252200188107210760) (lf 99135754527527676485877828) (lf 1728691) (lf 84628054252200188107210760)) (node (lf 55528088969251) (lf 1761367) (lf 3178765) (lf 55528088969251)) (node (lf 3154468903) (lf 1585318752055656528) (lf 3277151) (lf 3154468903))) (node (node (lf 1302673) (lf 69823216705567) (lf 1957999) (lf 1302673)) (node (lf 12550627475) (lf 1925339) (lf 16577781943) (lf 12550627475)) (node (lf 30239724216359) (lf 48934106603545) (lf 3244315) (lf 30239724216359)) (node (lf 1466419) (lf 1876069) (lf 3408231) (lf 1466419))) (node (node (lf 1543675923) (lf 1441185969377509408) (lf 17248936113) (lf 1543675923)) (node (lf 2080595991) (lf 5436448841) (lf 208915397443676) (lf 2080595991)) (node (lf 57727649128487) (lf 6376087579) (lf 3277119) (lf 57727649128487)) (node (lf 12617924772) (lf 1062975421309026468) (lf 3441021) (lf 12617924772)))) (node (node (node (lf 872488965) (lf 9076653868811560468630) (lf 57731273269289) (lf 1884262)) (node (lf 118208171548823) (lf 1630279) (lf 811059) (lf 118208171548823)) (node (lf 88521290481808) (lf 102762974726248130400632852) (lf 3187075) (lf 88521290481808)) (node (lf 7181131819) (lf 6376087639) (lf 3490125) (lf 7181131819))) (node (node (lf 92918464454789) (lf 9224227824150620029082) (lf 16040943787) (lf 92918464454789)) (node (lf 119309428007063) (lf 119311039013061) (lf 7852564565) (lf 119309428007063)) (node (lf 55528088969221) (lf 103367511405016791359471638) (lf 3244303) (lf 55528088969221)) (node (lf 11879702699) (lf 1859683) (lf 3440993) (lf 11879702699))) (node (node (lf 1187857) (lf 105015911309487) (lf 1648386740300103726) (lf 1187857)) (node (lf 12684894363) (lf 7315497029) (lf 1007723) (lf 12684894363)) (node (lf 10847144912193109426215) (lf 5973385289) (lf 3326247) (lf 10847144912193109426215)) (node (lf 1499315) (lf 107598678076773038304280612) (lf 3211631) (lf 1499315))) (node (node (lf 14161240211) (lf 55530505183301) (lf 1071986469257216176) (lf 14161240211)) (node (lf 10805829787) (lf 1728595) (lf 69826975096895) (lf 10805829787)) (node (lf 89462576903014139050622984) (lf 16846151899) (lf 3440961) (lf 89462576903014139050622984)) (node (lf 34638307581975) (lf 61029808136231) (lf 3359103) (lf 34638307581975)))) (node (node (node (lf 11074084997) (lf 31339772715033) (lf 128108608659625) (lf 11074084997)) (node (lf 118209782210711) (lf 14362935495) (lf 2023651) (lf 118209782210711)) (node (lf 87650737709102135901454371) (lf 119311307530437) (lf 3260675) (lf 87650737709102135901454371)) (node (lf 7315267627) (lf 8523603999) (lf 3424597) (lf 7315267627))) (node (node (lf 110511187435657) (lf 1564735) (lf 7315742821) (lf 110511187435657)) (node (lf 972878684850667656) (lf 8560262142083443769540) (lf 8523800631) (lf 972878684850667656)) (node (lf 15369281699) (lf 8191327264458147414166) (lf 3227925) (lf 15369281699)) (node (lf 1450033) (lf 6913024035) (lf 3539297) (lf 1450033))) (node (node (lf 10805715085) (lf 140200551866527) (lf 17114718383) (lf 10805715085)) (node (lf 14832607393) (lf 14027432133) (lf 17114816747) (lf 14832607393)) (node (lf 127005338443943) (lf 119311441764505) (lf 3457325) (lf 127005338443943)) (node (lf 12550856883) (lf 107598678076773038304034852) (lf 3424627) (lf 12550856883))) (node (node (lf 1243006692703223812) (lf 11953868503918762827780) (lf 1007733) (lf 1243006692703223812)) (node (lf 10671579287) (lf 6107619411) (lf 14093884496544902398014) (lf 10671579287)) (node (lf 89464347826477860678565896) (lf 1810525) (lf 3227973) (lf 89464347826477860678565896)) (node (lf 93696104703966975552176150) (lf 108203214782563297027211302) (lf 3506559) (lf 93696104703966975552176150)))) (node (node (node (lf 13221798021) (lf 101717107875993) (lf 15638241481) (lf 13221798021)) (node (lf 1253401) (lf 44535120453701) (lf 2056403) (lf 1253401)) (node (lf 15235063971) (lf 120960776315090) (lf 3449251) (lf 15235063971)) (node (lf 1351139265060618276) (lf 140202699579551) (lf 3424599) (lf 1351139265060618276))) (node (node (lf 900812294115631236) (lf 4228309023) (lf 7315693645) (lf 900812294115631236)) (node (lf 50031738707987) (lf 8560262142083443753096) (lf 17114783975) (lf 50031738707987)) (node (lf 15369281669) (lf 9076798001593970114710) (lf 3277079) (lf 15369281669)) (node (lf 401425) (lf 15772475619) (lf 3457381) (lf 401425))) (node (node (lf 14026940553) (lf 4228325409) (lf 16040960177) (lf 14026940553)) (node (lf 120958896832666) (lf 13758931085) (lf 16846119099) (lf 120958896832666)) (node (lf 819750800968704162) (lf 119311374647448) (lf 3506487) (lf 819750800968704162)) (node (lf 12685090995) (lf 130307497435301) (lf 3219847) (lf 12685090995))) (node (node (lf 47830836387863) (lf 125908377215173) (lf 1007735) (lf 47830836387863)) (node (lf 14966579351) (lf 14295916691) (lf 141304358887615) (lf 14966579351)) (node (lf 6789194545579406164104) (lf 6241820749) (lf 3457353) (lf 6789194545579406164104)) (node (lf 101717107859607) (lf 9076870068535266394278) (lf 102266795671606) (lf 101717107859607))))) (node (node (node (node (lf 1335443) (lf 9076653869361651925142) (lf 1908841) (lf 1736788)) (node (lf 100615582834835) (lf 954875284611965060) (lf 1007699) (lf 100615582834835)) (node (lf 270353) (lf 46734814781461) (lf 9445881518900173848766) (lf 270353)) (node (lf 1400875) (lf 14832804045) (lf 3244363) (lf 1400875))) (node (node (lf 40134926016521) (lf 11585104751532957909018) (lf 7315742763) (lf 40134926016521)) (node (lf 84628054252200188107194376) (lf 99135754527523827993837576) (lf 1126035161941164210) (lf 84628054252200188107194376)) (node (lf 6778298403) (lf 103367511432038939215151174) (lf 3326221) (lf 6778298403)) (node (lf 4228243499) (lf 1585318752055656480) (lf 3342687) (lf 4228243499))) (node (node (lf 1433745) (lf 69823216672815) (lf 69826438324327) (lf 1433745)) (node (lf 14698111123) (lf 15705260236) (lf 16577650871) (lf 14698111123)) (node (lf 56628003282983) (lf 5973401673) (lf 3326235) (lf 56628003282983)) (node (lf 3959873587) (lf 59930430971973) (lf 3424615) (lf 3959873587))) (node (node (lf 1812111379) (lf 175925618933792) (lf 17248919761) (lf 1812111379)) (node (lf 4228112407) (lf 5436416017) (lf 1711434936395595868) (lf 4228112407)) (node (lf 57728185999399) (lf 14967087323) (lf 3350935) (lf 57728185999399)) (node (lf 12617973924) (lf 1062977070777794724) (lf 3473789) (lf 12617973924)))) (node (node (node (lf 4630618117) (lf 1515577) (lf 57731139051561) (lf 2080894)) (node (lf 118209782161559) (lf 56630687899719) (lf 679987) (lf 118209782161559)) (node (lf 1335331) (lf 102762974708232082422267924) (lf 3195139) (lf 1335331)) (node (lf 128654538793122) (lf 8523604059) (lf 3178833) (lf 128654538793122))) (node (node (lf 92919001325701) (lf 9224218816401005428890) (lf 15772442795) (lf 92919001325701)) (node (lf 119309428072601) (lf 128107668906181) (lf 2023543) (lf 119309428072601)) (node (lf 6778298373) (lf 103367511432038939215052822) (lf 3260687) (lf 6778298373)) (node (lf 11879702695) (lf 6913040483) (lf 3473761) (lf 11879702695))) (node (node (lf 1140957193) (lf 105015911309471) (lf 16040943847) (lf 1140957193)) (node (lf 14832378011) (lf 5167947789) (lf 1007707) (lf 14832378011)) (node (lf 100616656707747) (lf 5973385241) (lf 3424553) (lf 100616656707747)) (node (lf 1532083) (lf 107598382910851810972958756) (lf 3285391) (lf 1532083))) (node (node (lf 945853788618670227) (lf 55531042054213) (lf 1153052362061512880) (lf 945853788618670227)) (node (lf 10805829783) (lf 5839167571) (lf 69826438225983) (lf 10805829783)) (node (lf 89464347826477860678582308) (lf 14967070875) (lf 3506497) (lf 89464347826477860678582308)) (node (lf 93694038668630720082395158) (lf 108203214782563847118798918) (lf 3383707) (lf 93694038668630720082395158)))) (node (node (node (lf 13221568645) (lf 3825541145) (lf 15638257865) (lf 13221568645)) (node (lf 819742003801809042) (lf 15436677319) (lf 2023635) (lf 819742003801809042)) (node (lf 11208532131) (lf 121510330785989) (lf 3285391) (lf 11208532131)) (node (lf 2885984269) (lf 12913288357382577635358) (lf 3473749) (lf 2885984269))) (node (node (lf 110512261177481) (lf 4228341815) (lf 893035) (lf 110512261177481)) (node (lf 7969822190145161576584) (lf 8560226109437932765320) (lf 7986798679) (lf 7969822190145161576584)) (node (lf 11342749829) (lf 9076798002144061571222) (lf 3277077) (lf 11342749829)) (node (lf 401455) (lf 15504023779) (lf 3375461) (lf 401455))) (node (node (lf 11879456909) (lf 140200551833775) (lf 140203773485287) (lf 11879456909)) (node (lf 14832607373) (lf 15906513101) (lf 17114816731) (lf 14832607373)) (node (lf 127005875314855) (lf 119311441666201) (lf 3522861) (lf 127005875314855)) (node (lf 12282388643) (lf 130307497681093) (lf 3252619) (lf 12282388643))) (node (node (lf 1243039678052057092) (lf 11953940561512800755716) (lf 958563) (lf 1243039678052057092)) (node (lf 12819095707) (lf 5839151123) (lf 14093884496544365527102) (lf 12819095707)) (node (lf 97318121824421) (lf 6241869909) (lf 3227975) (lf 97318121824421)) (node (lf 93696104730989123407757334) (lf 131407277777063) (lf 3539327) (lf 93696104730989123407757334)))) (node (node (node (lf 882795696314450053) (lf 12416524441) (lf 15638241449) (lf 882795696314450053)) (node (lf 31337759301653) (lf 40136939708425) (lf 2056371) (lf 31337759301653)) (node (lf 8338730055520019054755) (lf 118761551708356) (lf 3547567) (lf 8338730055520019054755)) (node (lf 1351139265060569100) (lf 122610177982622) (lf 3490135) (lf 1351139265060569100))) (node (node (lf 1155085) (lf 8523341879) (lf 893005) (lf 1155085)) (node (lf 1270064574955216914) (lf 181426532859980) (lf 17114783959) (lf 1270064574955216914)) (node (lf 1026913085091496068) (lf 1777753) (lf 3424537) (lf 1026913085091496068)) (node (lf 3288670225) (lf 15504007331) (lf 3506533) (lf 3288670225))) (node (node (lf 11879587985) (lf 175926021652528) (lf 17248936169) (lf 11879587985)) (node (lf 120958896783500) (lf 15906611405) (lf 1711434936395595868) (lf 120958896783500)) (node (lf 1035923583082487970) (lf 119311374549144) (lf 3522871) (lf 1035923583082487970)) (node (lf 12685090981) (lf 1062977070778040516) (lf 3375485) (lf 12685090981))) (node (node (lf 47832447000599) (lf 117111478853765) (lf 974947) (lf 47832447000599)) (node (lf 1318945) (lf 14430134419) (lf 140204578824383) (lf 1318945)) (node (lf 8560118009301034123428) (lf 761941) (lf 3490121) (lf 8560118009301034123428)) (node (lf 100617327796375) (lf 8781695141208057757862) (lf 1490998) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4218dc27d0635 0x1382185c30b08f2 0x175c2c3431189a2 0x184600082bf0a22) (w 0x7ca2c9c5e30b25 0x147c2b8461380f2 0x16f62e885bc8ae3 0x4288c5130a21)) (q (w 0x143c2ee852a8a27 0x15b230ac0010086 0x17bc2ac46178bb2 0x170a30cc5690ab3) (w 0x186e2db85c38bde 0x15ac30ec5e30bc1 0x188613084e30c3f 0x1882311c61f04c1))) (q (q (w 0xcc0c14621820a 0x146c29846258386 0x176c290451b8086 0x1486021802b0a52) (w 0x177a298c5d30921 0x138c2e986278bde 0x17bc2b445d38922 0x17cc2ec859c8c53)) (q (w 0x156e2ec855a8c57 0x25e07a806b012d 0x18b61db841507f9 0x157a317c5ef0bd9) (w 0x17642e3455f8a3e 0x17b631485ec8b8f 0xce2314c1d303c1 0x178c2d5433985f2)))) (q (q (q (w 0x16c22f0c3a70bc2 0x187c13345b18b66 0x128418a83e28c63 0x82407d80988c67) (w 0x17742c24635840a 0x18de02182bf0a56 0x60231cc62f0b51 0x18ee210821f0272)) (q (w 0x17ea31ec3570c11 0x17642dd463f843e 0x190617e806e8b77 0x154a321c3590c0d) (w 0x17742a145538bc6 0xc7a322c5390a87 0x14742d646478942 0xae416a828a8a3b))) (q (q (w 0xbec18e45ad8576 0x16e62f185b88c93 0x15562f385d10aa9 0x80a2f1c0f10095) (w 0x82a325c14f03ae 0x75c104420b8932 0x9f41f1464d829e 0x67c2aa84e08c9f)) (q (w 0xfe61fc85088aab 0x138a328c48709c5 0x186c1f9465389a2 0x132c21d84e08c37) (w 0x130412c82068cab 0x19660a9804a8caf 0x13d232dc62f0bbd 0x954025465d8722))))) (q (q (q (q (w 0x161415f465f84a6 0x198e1dd83e08cc3 0xf7a332c0c50c81 0x1224271466784fa) (w 0x16562ec85948cd3 0x8dc271861f04c5 0x122427a466b89a2 0x134c112466d8906)) (q (w 0x13e423e84f68cdf 0x13e6177832a89ef 0xe8607c836f0741 0xa52338c4cb09c1) (w 0xafa20dc2990836 0xf7a286c50d0b06 0x12a2c1c4410772 0x15642ef46738382))) (q (q (w 0x189e31385608ceb 0xfea33bc23f04bd 0xf8a33cc44f077a 0xf8a33dc13b050a) (w 0x19f61db827d0826 0x92c29785cf0ac9 0x17bc2cc424b8086 0x41431884e08acb)) (q (w 0x52420681708b33 0x1956254865482e3 0x19fe1e6848509c1 0x8dc270861f04bd) (w 0x5240f8468189a2 0x23c10446838972 0xb6c00b82868d0b 0x1a1e0c083e107c6)))) (q (q (q (w 0xf8a344c6170a7d 0x3d406542818502 0xafc28b85888d17 0x162609481748a2f) (w 0xf82346c14f0409 0x23c103468f882a 0xd34137830a8d23 0x1a2e035868a8d27)) (q (w 0xafa34ac3af0795 0x24c10445878b0e 0x185e30b854e8d2f 0xf9234cc41107c1) (w 0x17642a7469b85ba 0x1a7630b81748a9f 0x14a234fc1570409 0x1a86021858f0bb6))) (q (q (w 0x1502295c52b0085 0x176429f451f8a3e 0x150614783f28a7f 0x1a8e03f84bb03e5) (w 0x1a8a34ac26f0d29 0xdfc18646a58c32 0x129418f46a78956 0x6cc2f146a983c6)) (q (w 0xaa22f1c209040e 0x1a2413346ab85ce 0x11ec33446ad814a 0x162e2c582be8cd3) (w 0xc8419182f906bd 0xe9c28e859c8d5f 0x12f422983fa8a3b 0x15d62eb85748b3b)))))) (q (q (q (q (q (w 0x137a358c4cb09e9 0xe3419346b38bca 0x31406e46b585ea 0x10b6216818e8d6f) (w 0xf7a2cec3b70b39 0xbbc19646b9883a 0xc2235ec28d0d77 0x1b0627186bf890e)) (q (w 0x141628384930a09 0x12a05bc08f016d 0x2c2283c25704b2 0x22c32c46c3810e) (w 0xc32362c207040a 0xc1c1e846c785de 0xdac11643078916 0x173c297436986d2))) (q (q (w 0x130c149833a8a5f 0x1b2e26584e28d93 0xcd619a84970675 0xc9a19dc4c30c59) (w 0xc2214ec3a5053a 0x2541034497860e 0x17742e646cd898e 0xafe15f844b0b0a)) (q (w 0x2fc00085110a89 0x14462f785308897 0x81a1fcc3f90419 0xeec08f45318126) (w 0x15862f785608a8b 0xfea2b1c5730ac5 0x143c00045858822 0x130426c85088a1f)))) (q (q (q (w 0x14be29780428d9f 0x1b3a216c1b10859 0xe431d46cf84a2 0xc1e23c83068c77) (w 0xa72362c21d0d89 0x1464000429d868e 0x628a80008a33 0x10a28ac52d0085)) (q (w 0x152408a40438a52 0xb4e2c682d2822b 0x452248c5d50921 0x17442be41158bde) (w 0x14b62e885c88a53 0x167a2a4c5b30afd 0x16cc169457d8b66 0x15ee2ec857a85a7))) (q (q (w 0x155a248c5d90921 0x15cc2a845578ae6 0x10e2ed80428aa3 0x143a299c5dd0a65) (w 0x1774330450f8bba 0x15de2eb85768ae7 0x14ea29ac5d70a69 0x175c2a5453b8bae)) (q (w 0x62e780008a97 0x149a291c5670a45 0x159c2a345278ace 0x15362b3854c8a8f) (w 0x100a28cc5670a31 0xc821ffc3ff092a 0x127418f4403894a 0x15fe0ed86408acf))))) (q (q (q (q (w 0x75412884d90455 0xb7c16d83208b1b 0x16ce1dc84a68b3f 0xcd419b84c3052d) (w 0xb1c26d822c866b 0x76c1b48387018a 0xf8416d828686d3 0x6ec12f428787c6)) (q (w 0x173e09081e48b93 0xc32199c4a10665 0xe5431b45d185e6 0x47425345d5871e) (w 0x175e259865c823b 0x175617382e50ba9 0x1766278862b064d 0x57a2edc4d30bad))) (q (q (w 0x185c0b745dd8366 0x197609583cc8bdf 0x198626982390bad 0x1b46174850d0b1d) (w 0x1b4e12082430a29 0x1b560a080790419 0x1040c6850d0a49 0x19ba286c19f033a)) (q (w 0x12cc30446d7832a 0x9ee13d86b88db3 0xc32122c24509e9 0x144235cc2f106ee) (w 0x49609283b3060e 0x91626983950489 0x7940f381cd0441 0x14461bb83a68767)))) (q (q (q (w 0x14aa36dc2390b91 0x982123c249048e 0xe2c27a4249820a 0x1b5636a81728dbb) (w 0x5ca36fc1c7044d 0x292088c1750222 0x50c0b741758daa 0x8c2c446d58246)) (q (w 0x162636a85130047 0x99a36ac0e5044d 0x2fa081c1bf0206 0x71c34145438a86) (w 0xefc0ac83fc8dc3 0x97a371c417098a 0x5ba372c1b90482 0xe9a373c1a90346))) (q (q (w 0x1972071c0e301d2 0xb2417440e98762 0x4141bf83ab0612 0x16660dd85988763) (w 0x1ba62f285950611 0x129a375c61d09c5 0x1882180c30103a6 0x1a9a310c4ab06fe)) (q (w 0xd1436346ed869e 0x1bbe0e880088d8f 0x1ba427146f183a6 0xbc625582f106f6) (w 0x109c05f85470b15 0x89c0348225044e 0xf2c2458308884f 0x151e137840f0797))))))) (q (q (q (q (q (q (w 0x1462374c43b0cb9 0xc1c2c58125025a 0x10cc247848105e6 0x151c17883090872) (w 0x177c137840f0d26 0x138c2f285bb0b2a 0x4961a6837f0956 0xc2c35c826b0c6d)) (q (w 0xe44278412d869a 0x179c270426b8966 0x1ba421d83078b7a 0x120631884e88617) (w 0x13c613e864707c5 0x14660e481cb0a1d 0x1ee03e807b0c29 0x1f60eb81d90011))) (q (q (w 0xce6263808f0671 0x151e0e6821b0411 0x19ca074c43501d1 0x31411645bd8386) (w 0x3fc05c45e783b6 0x8f408082608ce7 0x1bd614280088de7 0x99a37bc4a50639)) (q (w 0xe2c19a469d8d3a 0x74437a46f980f2 0x1aa60f186a903a6 0x166a294c5290b5d) (w 0x121c13545af8b26 0x171c2be85f3064e 0xe7a2e3c3ef0b96 0x121c2eb46f581e6)))) (q (q (q (w 0x159431786fb8656 0x1bf61a482490ad2 0xcaa37fc48b07a5 0x1fc1a486a3091e) (w 0x1c061de84a68657 0x102381c2ef064d 0x1bea292c0430a4a 0x15742ad857d0be6)) (q (w 0x13140ac820c8ab7 0x8fc311455d83ae 0xa7418445f38ce2 0x1a2405246fb8b62) (w 0x18bc358468984c2 0x17862f084e28e0b 0x18da296c52d0b2d 0x99a2cbc393071a))) (q (q (w 0x18da0dfc1bf020e 0x99c379823b020e 0xde42c3470784be 0x1c2627184e105a2) (w 0x1c2e03880730a1d 0x18e627a8639074d 0xe9a386c1b302b9 0x414387c34f06fe)) (q (w 0x1c4e2b2832e8e23 0x50e0a281430c29 0x1bb230ac4470c6d 0x18742c9837f0ca2) (w 0x16962d283968ca3 0x99a290c29f0a41 0x10dc27046ed820a 0x12341f84715899a))))) (q (q (q (q (w 0xdca246c6830292 0x10442ce40c38186 0x113c1de83fc8b3b 0x2e407780b48e2f) (w 0x1c6e1c6829c8e33 0x138238ec14102f9 0x1a6a38fc4cd0866 0xd4405342e185c2)) (q (w 0x122c2ec40a78052 0xd1c1c885c7090a 0x80a245c28f0966 0x4cc00442038416) (w 0x76434b420b8276 0x5fc02d81808b8f 0x1a5e1bf84e28bb3 0x71c341867509c5))) (q (q (w 0x3d607a80988ceb 0x29e0828217014d 0x131c30783910c11 0xdc0c2469b8982) (w 0x14ac1ca84f48e43 0x13e2123c4b5048e 0xb6c14544f58b5e 0x13e404f86c68517)) (q (w 0x16a42d585650b26 0xd24255837f074e 0xb6e12e85e0813f 0x28c05084f50d4d) (w 0x78204fc2ef013e 0xe4404f40a18466 0x4c409b8008813f 0x27e259809e8147)))) (q (q (q (w 0x3d227ac13b0309 0x55c104406b80d6 0x27e1a4809e81eb 0x11d6274847509c9) (w 0x139633d84a10641 0x60a274c1d70d19 0x8122d7c17f002a 0xa22346c15304ae)) (q (w 0xb6618f831d05b2 0x1c8e1c38385058d 0x19ec14284e50772 0x164c30e86c089cb) (w 0x28c25281e28d83 0x12b434a472585fa 0x16542dd83ca8d2b 0xcf21e5c4e70bca))) (q (q (w 0x3ec10247278742 0x12b41e847298412 0xebc2a0472b84de 0x41c1d545418812) (w 0x24c19e472d85ce 0x3dc12d472f85fe 0x1cc613483e281ef 0x612399c4a909c1)) (q (w 0x9341024735805a 0xf7a126c1d502a6 0x1cbc00447378842 0xb601b802d052e) (w 0x181a39cc49507c1 0xd342fc86090672 0xce619f8351068e 0xf361d784090799)))))) (q (q (q (q (q (w 0x1cee30382f90c11 0x19d626882370ce9 0x78a39ec27d063d 0x8405a473f826e) (w 0x152419682a700f2 0xf442db85bf0aca 0x12b41d7840904de 0x861a1828f05de)) (q (w 0x9bc1f9852d061d 0x12b4177828f0686 0x131c397430f875e 0xfce26385c68687) (w 0x1a6213dc44304f5 0x1304346452d876e 0x171e20486948b7f 0x40a346c4a90e3d))) (q (q (w 0x133c1784103842e 0x1a5625486e885e3 0x1b02328c4ab0ca1 0x12a418546998956) (w 0x123625c848c8617 0x19d2195c4bb0655 0x12dc01046758422 0x1b061c886fc8043)) (q (w 0x1c6a1e5c4ab0795 0x131c01642f585ea 0x85610a8588805b 0xb24021858f05d1) (w 0x39c1d383a500a2 0xa742eb81ab09f2 0x165418485e90b62 0xbbc25983910bca)))) (q (q (q (w 0x18bc13583410aca 0x12ac26584e30bbe 0x135c163404386fe 0x12cc360405189aa) (w 0xa761a783b08357 0x11d21d2c7230639 0x15a21d8c4390702 0x212259c2490e0a)) (q (w 0x8b227cc52f0a7a 0xf82064c4dd0192 0x11041f245898882 0x10ec13783ca8b1f) (w 0x1b0609a81e48797 0x12a421d812b0aa9 0x11bc16b846a8aab 0x11ae142840285af))) (q (q (w 0x1aaa2e8c0710ba1 0x132c2eb46ab804e 0x7dc24181ee8baf 0x12ac254860483df) (w 0x97c30f865483ef 0x12ac1bf84808907 0x6dc0de852a8c0b 0x6f431b46e98ae6)) (q (w 0x7d603281f48dfb 0xebc147861b0b8d 0x186e0af820c8b8f 0xf6c00e82af0511) (w 0x1bb21edc321063a 0xccc20247058376 0x1a4626386908667 0x1c6e0e6821b03c1))))) (q (q (q (q (w 0x78a38fc0870411 0x22397c1cd0436 0x14dc03b474185fa 0xe442ad40018002) (w 0x2fc322808480ef 0xd4c18d40bf80d2 0x136c26e82c68637 0x13761db8283094e)) (q (w 0x32a29bc3a1066d 0x156e06c80e106d6 0xff218dc2f90635 0x9ec163464588a6) (w 0x1d0e1dd84a684f7 0x129a3a2c283058d 0x154086474785fe 0x1d2606e80df01de))) (q (q (w 0x14223a5c74507c5 0x8323a6c4d508a2 0xc823a7c25103aa 0x16ca155c31d0556) (w 0x8d4284475189aa 0x182425b860c8ea7 0x2fe07280be8eab 0x1012072c0eb0495)) (q (w 0xffa125c457077a 0x106c1fe475788a6 0x14c4004441b880a 0x1874365453180fa) (w 0x1d6e1ba831c8eb3 0x12a3aec10b0171 0xd43ae475f806a 0x56c045804a8ebb)))) (q (q (q (w 0x1d862838205040e 0x1b32362c5070d89 0x1d123b1c04b0a0e 0x42c058476589ae) (w 0x11f423986968ecf 0x1da6085804a8d2f 0x2e404680330095 0x22405a408d8166)) (q (w 0x110c22082c68ed7 0x15e02b80da8883 0x1db626b83990a11 0xc7a32bc08b0cad) (w 0x314037476f850a 0x1b6636c860e8ee3 0x1dce00a801d056d 0xbfc049853700dd))) (q (q (w 0x13b42f0453783b2 0xd3c1bf862109db 0x1dd6082847d08e6 0x1dde0f1813705b1) (w 0xd0a213c6d5084d 0xbfc049806f0742 0xe8608585e28687 0x21c33246d5815e)) (q (w 0x2a41d0466583aa 0x164c2be86fa8743 0x1bee17785f10bea 0xafc37286170dcd) (w 0x11401e461789e6 0x2840f1825b002a 0x151c10380b102b6 0x7341d0835b011e)))))))) (q (q (q (q (q (q (q (w 0x1b9618284c50436 0x21c32080f7040d 0x4f4200800902b6 0x182c1db8411026a) (w 0x19842f8861d0caa 0x78c30482950c02 0x1b9430383550142 0x183c10d81cd098a)) (q (w 0x1b9602186428803 0x183c20086e78c7a 0x2c400a803c8803 0x78a01ec04501e2) (w 0x1de604380f18146 0x86c20081570a8e 0xe9a200c4c5039a 0x125c349477b8202))) (q (q (w 0x125e13785b90b26 0x1b522c9c3910e05 0xf40f140a98152 0x1b5600e8320807b) (w 0x143e28783950a55 0x6cc0af811703c5 0x131c0478547040e 0x86c0e684010c12)) (q (w 0xd54303477d8086 0x1b2a3bfc77d0c12 0x40431b84790702 0x98c35586b5064e) (w 0x15c430e85490afa 0x6ec2fb85f10bea 0x8cc30082390cc2 0x1c6c22384490722)))) (q (q (q (w 0x180c206848b051e 0x1df43bf860d0c86 0x15262fd8401067e 0x183a2eec5dd0a8d) (w 0xbc00445498a92 0xd0c0a786ab8162 0x131c10e82090742 0x19641014343811e)) (q (w 0x196608487688743 0x1aaa3b4c0330ecd 0x1da432583a10212 0x180411a8665043a) (w 0xe861c886610d62 0x19521a1c1cd0685 0x4e430583a10cb6 0xd6c0e6821d03c6))) (q (q (w 0x1b9c14b83430c12 0xe8609c81e28687 0x1de42a484010685 0xd0e0e68549043a) (w 0xbde17b80650659 0x221a1c3430c1d 0xe3c2884401822e 0x2cc02c85e28a23)) (q (w 0x131c0478549816a 0x192e02186088bc7 0xd0c30381cd0bc6 0x102c34a465b8436) (w 0x86c0504665875e 0x21c00446ab83aa 0x3fc09e81350166 0x6ec32a82630c16))))) (q (q (q (q (w 0xc0e1b883028dcf 0xdc610d81cd0bc5 0x17c42b8861d0dcd 0x180411c85db0bee) (w 0xdc430481e30d56 0xd0c2fd81cd0436 0x1aae26986dc8bb7 0x2d215dc2eb0575)) (q (w 0x108c15d46dd810e 0x1b740e680f08577 0x1b9e1a185db043a 0xb623bcc3410c0d) (w 0x78c09881390e82 0x196c3bec039005e 0x176c10e83430dce 0x1b740784343839a))) (q (q (w 0x176e0e6821d0efa 0xc7a32dc3430c1d 0x17f236ec2d9003a 0x12940e7833d0d56) (w 0x1b9e17f87708d57 0x2417f872700dd 0x1c9e0f2813d026a 0x156431786830d55)) (q (w 0x4d400446ab838a 0x143a3bfc13d0ee3 0x19b42248025004e 0x12340b881c90396) (w 0x170c31785510d06 0xf442db85c10ab2 0x17fc0fb826f075e 0x9620686070c16)))) (q (q (q (w 0x1722013c23f0bfd 0x12ac33a41718ae2 0x1126119860106fe 0x123630385ff0e4e) (w 0x143e11f82390bf9 0x1aac2dbc5690b91 0x12342e0c1cf0a1e 0x4f4004448d841e)) (q (w 0x1b9c11581e50232 0x126411a850f0466 0x17bc12f45fd8926 0x11240f281bb0242) (w 0x17f430385ff0292 0x83c206848d0932 0x92224c65b0bf6 0x12362ff823f0b9e))) (q (q (w 0x143c012812b0c15 0x1704246450f8466 0x126424645c18a1e 0x11242fd850f0b82) (w 0xd6c14b865b041e 0x180a224c0ad0536 0x1834224848d8c7a 0xc94372835a8893)) (q (w 0x132436f44498892 0x129c30085610176 0xbfc373856900de 0x4d40dd800904be) (w 0x12662ff81e5027a 0x15ac30e84ab09c5 0x180426985c906fe 0xedc24c450f8466)))))) (q (q (q (q (q (w 0x121430b44998986 0x3a41e8837d06ee 0x15ac31785b9092e 0x6ec095825f0ad2) (w 0x7dc074c40f04de 0x180c28784990c16 0xcfc31e86070c12 0xfa432d80ad041e)) (q (w 0xdd439640ad8892 0x2ec03480dd0286 0x7c40f98227048a 0x15642b0862f0b62) (w 0x134c2e485690ade 0x1bc430086030016 0x7740e7863d0bfe 0x83c19f80ad038a))) (q (q (w 0x196c013865b015e 0x11140a083fe80d3 0x19b427b828d03e2 0x15642b2862f0b26) (w 0x104c0dd825f0ad2 0x1722056c5ff0722 0x6ec24140af8bda 0x190c32d80ad0c16)) (q (w 0xd6c224820f067e 0x196c0138069064a 0x2b62a5814a80d3 0x17ea0a1c53500e9) (w 0x1bec2eb406980d2 0x180a0e2c39106fe 0x91630681dd881a 0x3a20edc1db0dcd)))) (q (q (q (w 0x4f40fb860b004a 0x78409086070de2 0x143c0f3833f0c06 0x2bc33040258c0e) (w 0x18f40f081cf0c02 0x196c303850f004a 0x17ec32d802700d2 0x9e10885fe804b)) (q (w 0x196c01280698bf6 0x3a60b885ea804b 0x182200dc01b0511 0x2bc2eb417186aa) (w 0x17fc11f8171015f 0x9432d85fb004e 0x5c635f84f2804b 0xcca0fbc65b0bfd))) (q (q (w 0x19b4279838b088a 0x7bc0f981410912 0xa4c36480790986 0x7920f7c62f0ab2) (w 0x7415c43338efe 0x3a436543778b5a 0xdfc255837d847e 0x7dc32d80270c0e)) (q (w 0x1bac2f841f78bf6 0x132c16d84cb0d62 0x2860e780a085b7 0xbce17782f30105) (w 0xbe42ff875b06f9 0x7cc37c86b086fb 0x16dc1e8c5590c5e 0x12a4305831f04fa))))) (q (q (q (q (w 0xdf423d85ff047e 0xbe4012865b004e 0x1722012c5fb03ee 0x175c2fb8571047e) (w 0x9c2ff8609047e 0x9632d80250bf6 0x7de1e7847707a9 0xcd21bec6690d05)) (q (w 0xbfc04480b50072 0x4c0b84335843e 0x14cc29780750352 0x19404185390a7a) (w 0x14f40d4852e80eb 0xc3424382f309e6 0x74c051407580ea 0xeaa041c1e703c2))) (q (q (w 0x5c6083826500a6 0x7ca132c3950ef5 0x28a03ac1f100ea 0x612179c21f0ed6) (w 0x20a1e7c1b50846 0xcd405143d5843e 0x984131820f079e 0x15c4358838b0746)) (q (w 0x1b2c2ef85eb0c5e 0xdfc2558039047e 0x9219ac6090c06 0x1bfc18443a387aa) (w 0xc22224c5bb0b2a 0x123c28c86a70026 0x5c40d180750a56 0x17ac2b885590cee)))) (q (q (q (w 0x132c2ef862f09e6 0x9942f28595047e 0x12ac36585e90b62 0x19c2a1401386fe) (w 0x179203ac12d048e 0x63403a412d8892 0x71c33782270312 0x180c39682330c02)) (q (w 0x132c2f285950ac2 0xe3c2f485b104ca 0x177c317823f0d62 0x17fc255837f0d96) (w 0x5c6021863d00eb 0xbcc1e7867304c5 0x10c04e8013041e 0xdfc36585eb0ae2))) (q (q (w 0x182411f80390956 0x10c0b880750bfe 0xd3419a85fe8027 0x196c009833f0682) (w 0x4e30383a3004a 0xbc3be80890ddd 0x1d610f80b90166 0xbf40f181390eed)) (q (w 0x354041408981e2 0xd5417c831d00ea 0x1b5c3384075843e 0x158c30e81c704be) (w 0x17dc2f886010ae2 0x87c30485d70142 0xa3c0564083847e 0xcbc38481a50226))))))) (q (q (q (q (q (q (w 0x109c38a866f03f2 0x15f43008671038e 0x2842af85630c3a 0x17c42fa838106f2) (w 0xe442eb82db0bee 0x58c04186090c06 0x132c19f823f043e 0x2b620a860c8107)) (q (w 0x1bc4193867b051e 0x17d40f1857d0946 0x182c1c885d70272 0x11e425486090c06) (w 0x87c19f83590106 0x1d642f84083847e 0x182439285d70eb6 0x1aa2059c23f043e))) (q (q (w 0x2cc254860b0272 0x1d410f85ff0106 0x4e00980250cb6 0x17ca03ac1d303c5) (w 0x1c4c2b440838876 0x20637980810726 0x2ce37986e90e0d 0x19b2009c0130c1d)) (q (w 0x1c5437e4171872a 0x91e26385368347 0x99616482cb0891 0x782006c00d0a49) (w 0x3da164c1cd0432 0xbfc1f9806f0366 0x4c405185310126 0x3de0e681e3026e)))) (q (q (q (w 0x6ce39485bd02f9 0x17e4165c4cb0c41 0x10e413286b285b7 0x4b426f42658956) (w 0xba4219812d84de 0x14441d582650c6e 0x1644255837f0996 0x18c436542658a36)) (q (w 0x4140dd837f0956 0xba600985f90bf6 0x614179c41f0c15 0xb40da80a304ca) (w 0x99c0498157009a 0x81c10284e90096 0x1b342b885b1049a 0xe2c34d81cd0432))) (q (q (w 0x192c30085eb0bd2 0x12ac36585e10bfe 0xd3c08284cb06fe 0x8e412182410bf2) (w 0xba416d8235047e 0x4c2fc402d8026 0x994179846e85b7 0x6d40db81bd05c6)) (q (w 0x13cc13183ab088a 0x17a431785710b62 0x1b2c1ca85df0bd6 0x132c1bf84ab0c72) (w 0xd3c08282170bf6 0xa42132c50b05b6 0xed41fa83f10542 0x2c36985130aee))))) (q (q (q (q (w 0x17441d5804d0c1a 0x12c0a081570a62 0x9342e185950b62 0x17a4366820509d2) (w 0x13bc34d85df0bca 0x17840e686cb0c12 0x132c1bf84ab013e 0x85c2ff86010bf6)) (q (w 0x8e412e85f9069e 0x83c1328235047e 0xcda005c013005a 0x19b2016c2ff0126) (w 0x13ac005409f8c56 0x18040e781e28017 0x13ac16d424d8472 0x73409081e284bb))) (q (q (w 0x2c12e82130bfe 0x132c126862084cb 0x2c090826504ba 0x5ac27c80a4849b) (w 0x165408186ed0ba2 0x17ac2f285710a3e 0xdfc25580430d96 0x8642fd834f020a)) (q (w 0x90411f820f0bfe 0x974126800b0486 0x934107825d0c42 0x85c2fc400b8996) (w 0x5ae09a86628207 0x1972126c4c50d3d 0x17ea12ec3af0816 0x102418742658146)))) (q (q (q (w 0xa861bd84e28523 0x2216dc40d0bf5 0x14c2174c3bf0e7e 0x992179c4c709d2) (w 0x1c84025430f8bce 0x1ba193c4230b7a 0x5fa048c0910182 0x108c2de832702a6)) (q (w 0xcbe1d7830a8183 0x1a12089c1130295 0x254025414b898e 0xcd6262860c812b) (w 0x92a00dc2dd0035 0x13043a7424b897a 0xdee25f876c85bb 0x1502016c4c70059))) (q (q (w 0xdc15d438f896e 0x2460ec80908577 0x1d82148c4b70521 0x10242e34395898a) (w 0xed610f80888747 0x1122006c04f0019 0x12a433f404f895a 0xf3e26083f8877f)) (q (w 0x20201ec0fb0079 0x12d40f740818976 0xa76255829c83df 0xe8a1f8c4c10d89) (w 0x87c17443a3896e 0xedc3a3877e85d3 0x24c0ed43f58986 0x1b6036830283b7)))))) (q (q (q (q (q (w 0xc0e314826503cd 0x3d610c84c501e9 0xfd2126c2190499 0x78c0f0825b0452) (w 0x494305403d807a 0x180c2fd815b007a 0x86c07a8547040e 0x23c1b88357039a)) (q (w 0x17e436c860d0bfe 0x12bc23e84b1096a 0x78a01ec4eb0016 0x102c1974125827a) (w 0x1b641aa83708453 0x13ac2fc8607004a 0xd0a012c163007a 0x17ec2ed83550db2))) (q (q (w 0x13ac01285f90c0e 0x12d40094025807a 0x13ac01285f90bfe 0x9600e80088027) (w 0x166201ec3b90b11 0x96e10b84a90876 0x6aa041c4a90105 0xcbe11f81ab80fe)) (q (w 0xaa61d485290551 0xd0e35a83790a39 0x122c17282e70c29 0xa3c20683430552) (w 0x110c1ef42a98722 0xd0e11981e485cf 0x8640b182330605 0x25413285d886e3)))) (q (q (q (w 0x3d40ab84190126 0x5fa04ac21902c6 0x25404981c104ca 0x183407a81570832) (w 0x2c25886d9039a 0x2560b184eb041e 0x21621381710109 0x132c009825b0bf5)) (q (w 0xea61b881718c16 0x181c10781cd0111 0xd7c1c881c50966 0x27427586090db2) (w 0x180c1a8860b0952 0x180411c81710026 0x25431040898752 0x3da04ac4cb0026))) (q (q (w 0xea404484c70432 0x20a044c17109d6 0x224041c5ff0426 0x226009860b020a) (w 0x85c30387750015 0x161207bc0130bf6 0x183419a8445076e 0x1b6414a82a904d6)) (q (w 0x132c30184eb0c12 0xdd426e86ae82e3 0x13e40ba872d048a 0x5c419284c705f2) (w 0x153c2d880a700ca 0x15b42b7862f0a7e 0xd4437686ad0ad2 0x7a404e81bb020a))))) (q (q (q (q (w 0x180c0098029042e 0x904121823503aa 0x3de2fd80f70112 0x181c00982170595) (w 0x10dc2c541718bf6 0x85c0574175887e 0xcca057c0130c12 0x75405781db0466)) (q (w 0x2be2fd80f70112 0x2bc300823902e1 0x15a4317866081ef 0x17ec30482170db6) (w 0x5c605786010026 0x1a24032853b0109 0x414053870906f2 0xb441ba831d067e))) (q (q (w 0x132c38a86710d96 0xbe419282390052 0x18742b4862f0ac2 0x1b6c2b6853f0ad6) (w 0x1a22042c013042e 0xd9405f8351020a 0x11cc23d86b1044e 0x15a42b0862f010a)) (q (w 0x85c0f484cb0db6 0x180c00985fb0052 0xc9405786010472 0x1802042c0f702e2) (w 0x78a057c23906e2 0x4e410c80bf839a 0xd0a042c089010a 0x6ac30440f7839e)))) (q (q (q (w 0x17fc11f80130426 0x12d40054171810a 0x130c20883fc8357 0x7c43068141076e) (w 0x4c10980890d06 0x13cc222855902e2 0x8fc26584b50c5e 0x5b20e2c0850bfe)) (q (w 0xb6c09482bf028a 0xd8c2c382150a26 0x19a4338871505a2 0x71423d81c90396) (w 0x18742a786b109e6 0x15a42b5856d0c5e 0x84c26581bb0b92 0x2142ff84b5047e))) (q (q (w 0x180c00985fb0052 0x7261248012838b 0x1d1419e809706e5 0x1ce401e849b052e) (w 0x107c1f0852d07ce 0x19c4365843106ea 0x15ac30e8139013a 0x15a431786b10716)) (q (w 0x6ac303873b0392 0x84c0b88325038a 0x8fc25a80890026 0x1cc204bc0850bfe) (w 0x17541528495083e 0x111c1f683eb067a 0x6a419d860d052e 0x7c403c833f0282))))))))) (q (q (q (q (q (q (q (q (w 0x25c23d81f307a2 0x1ac4279838b088a 0x15b42ac862f0af6 0x132c09c81c90ad2) (w 0x12d411f80130426 0xc940e281ab0e76 0x180c04285ff02e2 0x27c19540858112)) (q (w 0x8fc03f80770d46 0xec00a84f080ef 0x9f415c82b500ba 0xd241c8807680bb) (w 0x1e433481f280ef 0x15ac19b85590c3a 0x12cc124838b0ad2 0x132c2764089847e))) (q (q (w 0xdfc1a781050956 0x17ea04bc00b0026 0x25c3ba8095042e 0x4c00584b50bfe) (w 0x136c13d400b8c0e 0xecc3bf85e70936 0x13c204ac2330192 0x180204bc4210272)) (q (w 0x17ec31783710cc2 0x4c32a825b0bbe 0x2141a986090996 0x84c03b409f8016) (w 0x182436c809f0bfe 0x21400984eb06a6 0x2bc2fd40778016 0x27e00984cb04b6)))) (q (q (q (w 0x182405f824704c9 0x18bc10c809f0bae 0x195412d85df0bf6 0x1dc00984cb09d6) (w 0x182c00981050106 0xbf41b4832080ef 0x180407b82330efe 0x1dc13e82350472)) (q (w 0x17ea041c00b010a 0x12cc10782170742 0x182436c83910106 0x4c04284eb06a6) (w 0x20e0e6800b00ee 0x8d411c80950c01 0x1dc0418097013a 0x4c042800b039a))) (q (q (w 0x175c39d831e812b 0x25412485690c5e 0x20c04b85fb042e 0x1dc13e83050026) (w 0x17ea041c00b010a 0x125421886830e6e 0x183404484750cd2 0x156430e81ef06ea)) (q (w 0x15ac1c583530636 0x12cc304873b0ad2 0x8fc25a832f0492 0x9f404185ff0426) (w 0x4c005830500ee 0x86c348400b810a 0x8640604013839a 0x20e01b806280ef))))) (q (q (q (q (w 0x21625584cf0541 0x1a6426682cd0a2d 0x21425584e308ea 0x45430840898c3a) (w 0x11d204ac0850cd2 0x1a3431b83830872 0x16ac3874097810a 0x12fc304409f8ca2)) (q (w 0x43c216860f0a12 0x169c1cb86b90e16 0x1c3c28d852b0716 0x17942f485950b62) (w 0x2be1a784ab046a 0x68c05fc43f08e9 0x8aa060c4ab010a 0x8cc0e78235015e))) (q (q (w 0x32626c860e815f 0x1cc29040af815e 0x1b1c1968309014a 0xbbc1a2807f0976) (w 0x159428f8595015e 0x3042ef85eb0bca 0x12ac005823d06fe 0x2be0dd81a1037a)) (q (w 0x17a42d880e50e1d 0x6540a6809481cb 0x1134151829f07de 0x148c2a685cd0056) (w 0x1a6405281750ae6 0x1c403985c30a3e 0x27c2d485b50b56 0x66407380eb0e22)))) (q (q (q (w 0x11d40608485087e 0x21438a869709c6 0x2c1bf834f01ca 0x6840de82230956) (w 0x1692015c0af0376 0xdfc387808901d6 0x15bc2d8800b069e 0x99c2b5861d010a)) (q (w 0x173c0cd40718056 0x61c13b872d0082 0x161c293822b0aea 0x10ec0ba80730992) (w 0x19442718699087e 0x1c41a2837f0c0a 0x154c0e782350466 0x1c54042856f0b62))) (q (q (w 0xac133856b0c3a 0x84c2ff402b8956 0xac10780a08083 0x1c61c180be8057) (w 0xaa039c13d03c9 0x16f4041402b820a 0x1d8c09b87348107 0x2260e6821905e6)) (q (w 0x180a04ac2170e09 0xc241478269056a 0x1d5403c82ef065a 0x81c304835d0532) (w 0x73418282190112 0x17ea044c60d0982 0x114c22a8089012a 0x1654231845f08ca)))))) (q (q (q (q (q (w 0x140c28485650ae2 0xe2c2ef85eb0bca 0xd3c1bf85e109c6 0x1344255809d020a) (w 0x8d42ff84c10c02 0x183c0158601046e 0x8dc2ff40898016 0x3c2015c02b0c02)) (q (w 0x86410380930432 0x180a04fc49f0926 0xddc2e1860b071e 0x177c0bd81790272) (w 0x18241bf84e303c6 0x12ac182860d06ba 0x81404f82990282 0x124c04e824d0432))) (q (q (w 0x127c11a802b0992 0x15c404a402b8112 0x17ec1bf84e30bd6 0xac04484c90956) (w 0x226086855a8057 0x7ca04fc3c3094d 0x1a5c334839701c6 0x15cc2d1837f0e22)) (q (w 0x12ac03880850e2a 0x15bc2ac861d0b62 0xac00585690ad6 0xd3c2ff802b0492) (w 0x216268862080e3 0x188413084890d49 0x1c42ff802b020a 0x17ec10c830280e3)))) (q (q (q (w 0x46421686ce8143 0x163438881e50716 0x13442b786010b62 0xac082862104c2) (w 0x1802038c071039a 0x2160158233010a 0x1c2052c62309c1 0x11441634071810a)) (q (w 0xde01b82b6810b 0xd8406680d10105 0xbfc049802d00de 0xb62df8763008a) (w 0xe4c13786a10539 0x182421d804f05de 0x99409c802d0c16 0x6dc17181e30242))) (q (q (w 0x16c413183ab037a 0x17942f485710b2a 0x1784271838b0bd6 0x13441a7810506fe) (w 0x73411984ab0c02 0xc1404e85fb0606 0x10410b820f0056 0xfdc15b402b80e2)) (q (w 0x13041068509079e 0x13e30f8474805b 0x4440b9814700f5 0x2c015860e80e3) (w 0x1ee1ce85088057 0x15606f805501b9 0xb1a057c39b0185 0x127426b83e10b3e))))) (q (q (q (q (w 0xdd402740bf8936 0x8d43a4843b04c2 0xc3c06286410c16 0x73c07b80a30272) (w 0x13e2fd84d90466 0x183432084b90c25 0x129c1dd83b70012 0xf427280bf0de2)) (q (w 0x1cec3038139083e 0x158411380bb0056 0x1a8c30484bf09a2 0x41413085690ab2) (w 0x1cca05fc237038e 0x187405f860b0876 0x8dc26882610ad6 0x41404e804f0c02))) (q (q (w 0x17fc01586070bf6 0x9a418383d2809f 0x182c25481210642 0x9841cf8752817f) (w 0x41421580930ae2 0x139c16386410bd6 0xdd41c3838501a6 0x130425383ad017e)) (q (w 0x12a4048802b0c0e 0xfcc20d40c18c16 0x1834126815709fe 0xb1c1c380bf075e) (w 0x30424d84d709aa 0x28c09c860b0876 0x18040f1872509a2 0xb241b881cd0432)))) (q (q (q (w 0x13c01586070982 0x4cc0bf404f8bf6 0x3063a282e6817f 0x30e08b811b0409) (w 0x37e09c841f0309 0x38e17e82fb0195 0x7340f1821b06bd 0xa241ec84a681cb)) (q (w 0x18a073c2c109ae 0x45c09f817702f2 0x77c10382090a0e 0x73406d80e10d16) (w 0xb1404f40eb8982 0xdca04fc39f06da 0x1d3416340f189ae 0x55c04f80f1021f))) (q (q (w 0xabc13c81830402 0x4341af805f00b2 0x2432080910126 0x4dc098831d0642) (w 0x33406a86590e4a 0x86416485bf03c6 0x4fa088c4c1039a 0x78c06a81158daa)) (q (w 0x10ac284411983c2 0xb1c0fd84d5094e 0x46e26081cd0c82 0x24048809f01e2) (w 0x9e413f84c1039a 0xc8410d831d06be 0x53608d8008828f 0x2432081fd0ead))))))) (q (q (q (q (q (q (w 0xaac13f82af028e 0x35418e832106be 0x44408c821b019a 0x135438040cd839a) (w 0x1540638008828f 0x14416380af021a 0x51c190801d04f2 0x44408c821b0e46)) (q (w 0x13040a380cd03ca 0xd7c1d24055839a 0x86c260814700aa 0x1560e681110232) (w 0x3340f281110229 0x24400440af839a 0x45404f814c822b 0x44408c84c1003a))) (q (q (w 0x1540e680cd03ca 0x5361c38385019e 0x12412c80ef0c35 0x134418540498982) (w 0xeb4050860b0c02 0x101c26a82dd094e 0x46c15b82c70132 0x33c1c28387029a)) (q (w 0x27c0668299015e 0x57c03080590982 0x86c024810d008e 0x44402a81cd0232) (w 0x1541af86dc80ab 0x46410d80cd03ca 0xd4c02ac111039a 0x134412d40a1863e)))) (q (q (q (w 0x17e430580af8c02 0x262067c265019b 0x3342fd411981de 0x5363bf867c819b) (w 0x46407a82510199 0x5340e684c10152 0x1bd41e740cd8532 0x1574050849d05f6)) (q (w 0x46414c814d019a 0x33626081cd0152 0x1574016849d0141 0xb60308059039a) (w 0x1274284845f0a05 0x45c0f280d50642 0x834088802d02be 0xb602381cd0982))) (q (q (w 0xe7c17d83670641 0x16403082b7005a 0x7340548119021a 0x3c2016c0cd0982) (w 0x792023c2fb070a 0xc8402a80d5022e 0xe1c0424055839a 0xadc002803a80b3)) (q (w 0x114c231845f0092 0x16419180cd008a 0x15424e85090a06 0x3b4079820d008e) (w 0x13040e680ef0212 0x16428440478222 0x159c17d839f0093 0x11c016831f0646))))) (q (q (q (q (w 0x1344114402d8982 0x794164813e808f 0x734003800300ab 0x46c09f81e280b3) (w 0x16406b80d30106 0x2841a9839f05d6 0x73418f80070006 0xbf41908387070a)) (q (w 0x1904043835e8107 0xd7a042c1cd01a6 0x152042c0850e36 0x214049864101a6) (w 0x141c190831f0106 0x734001800705fa 0x184236405584b2 0x10bc2c6855b00be))) (q (q (w 0x129c21284290856 0xb1c00c84d5028e 0x7941c383850982 0x472030c2c9039a) (w 0x114030408380a2 0xbe418f83530006 0x1860e681e5003a 0x184283807b0111)) (q (w 0x129c215842f0b1a 0xc38d84c105f2 0x13540e681e50032 0xe1c38385058e) (w 0x33a024c3850091 0x94438d81e500b2 0x13041c2839f0092 0xbf43bf4061839a)))) (q (q (q (w 0xb1c03085b300f7 0x7340f283870982 0xe1c0284061870a 0x83400c840080a3) (w 0x3e407e80d90c82 0x18412c804901e6 0x7340f284c100a2 0x16cc00180088093)) (q (w 0x20c1c28051058e 0xe1c0f2804905f2 0x162001c1cd0982 0xc16384d50b66) (w 0x13040e6804905f2 0xaea001c387070a 0x16fc049804b0532 0x454004813f0c82))) (q (q (w 0x77c04186dd003a 0x34c1c384c1039a 0xe7a024c31f0006 0x244320811b0126) (w 0x34c1c38385039a 0x86439f40518006 0x1d441634059839a 0xe1c1c284c1039a)) (q (w 0x1834023860a80c3 0xf0400480590bf6 0xb1c26a8147094e 0x11e30084c1039a) (w 0x142402a83190091 0x78c253809f0856 0x14426a81470126 0x1c04882c70c82)))))) (q (q (q (q (q (w 0x13040e68061008e 0x34c1198387070a 0x2e406740478006 0x1260f18015027a) (w 0x17e412d858f0c15 0x12410d81df00a3 0x2402c85fb09a2 0x17ea024c601039a)) (q (w 0x86410d81df00a2 0xa54125860c80a3 0x141c305875d0452 0x45c09a80cf04ca) (w 0x134402881e30186 0xe1416380490c02 0xc5c18984c1039a 0x11c25082f905fa))) (q (q (w 0xe1c001823301aa 0x11e34580da8007 0x3dc2f380730ee1 0x734119825109b2) (w 0xb1c170801e8093 0xf8c1af858f0566 0xa1409e8323050a 0xbe417e82fb0012)) (q (w 0x14610d80030942 0x31c320809301c9 0xa14004874501ce 0xc8418e875104fa) (w 0xc26081cd00a2 0x1d443b284a680a3 0x6c40c840558642 0xa5408f824b080a)))) (q (q (q (w 0xeec260867d02b2 0xb1c22183e480b3 0xc02a82fb0e8a 0x163a030c1cd0982) (w 0x3dc057407384fa 0x15ac2dc83d2810b 0x10ec12d8095090a 0x17ec044c4a90256)) (q (w 0x182c10d85f90432 0x964065409384d2 0x2408b82dd041a 0x374070806b0032) (w 0x94401640a18982 0x77c05086af019e 0xbf417d82f90436 0x73400180930642))) (q (q (w 0x8642fd860b010a 0x182016c21b0bf2 0xeec10d86af00e6 0xb402881350006) (w 0x134283820c80c3 0x5cc03c80710282 0x15942a8832d0046 0xa3c15385790b02)) (q (w 0x180c12280290696 0x1d54030826904fa 0xbe439d80590c1a 0x4d40dd805505da) (w 0xb402480510776 0xc26081cd060a 0x17e410c85fb041e 0x196406740238436))))) (q (q (q (q (w 0x4fc00380c304ae 0xb0416a80eb0222 0x1304001801b0512 0x78c00e81e10466) (w 0x26200dc1cd0046 0x82417c83150eba 0x45c04182590a0e 0x8c0f180070186)) (q (w 0xb613c84c1039a 0x8240c1806b00ad 0x3c4100810e8093 0x27c03180d10c82) (w 0xab4024815702ee 0x12c1a983590562 0x1c94048831d07b6 0x4fc01285bf0222))) (q (q (w 0xc00d8279005a 0x78c00e81e10982 0x15200dc1cd0046 0x4d41ec802505fa) (w 0x8c0f180030036 0x2c200dc4c1039a 0x33c00ec0a9008e 0x8cc09f80150032)) (q (w 0xc8c39282fb03c2 0x6c19082fd0efe 0x8c0f184c10006 0x6ec2aa4015839a) (w 0x180430585fb09a2 0x18d4055801d007e 0x1dfc00a81170412 0xbe417e82fb0e4a)))) (q (q (q (w 0x8cc00d83210646 0xc01181e103c6 0x1b82001c1cd0982 0x10ec1df4015846e) (w 0x6e20786948033 0x4b200ec4bd0c89 0x183a011c4ab0876 0xb3c0fb4025809e)) (q (w 0xb1a016c43d033e 0xedc347404784f2 0x16e409580188093 0x189c27040198c3a) (w 0xd341e5404f844e 0x21c2ee820680a3 0x1e10d81cd000e 0x156267837909bd))) (q (q (w 0x199a02bc1d30c81 0xd642784059883a 0x18e0a780be80c3 0x2da035c02f09e9) (w 0xdfc329407186ae 0x20e208860c80e7 0x1832042c3e90531 0xef43064093876e)) (q (w 0x27e229860c8133 0x1832050c3fb0c19 0xffc30640ab87fa 0x2de1f48160815f) (w 0x183205fc4170c19 0x106430640cb8826 0x33e261860c819b 0x1832068c4bd0c19)))))))) (q (q (q (q (q (q (q (w 0x113c30640d382ae 0x37622b860c81b3 0x1832070c4590c19 0x54430640e58526) (w 0x3ae0aa860c81cf 0x1832076c15b0c19 0x1b8c30640f18cfa 0x3d62ce860c81e7)) (q (w 0x183207ec7170c19 0xfa43aa41098c5a 0x43e1ca860c821b 0x1832088c2e90c19) (w 0x19e4306411587ea 0x7600e860c822f 0x183208cc14d0c19 0xfa400340498092))) (q (q (w 0x108c1758036800f 0xbe406784a6806f 0x17e02f804a8237 0x178a08ec0cd015d) (w 0x734092411f86aa 0x130400341258436 0xbf43bf8632825b 0x13c43198320826b)) (q (w 0x24c00e414784fa 0xd541da414d8106 0x556210828082a3 0x1c7a0abc41d0c9d) (w 0x14c2cb415983b2 0x302029c3ab074e 0x134402740c18582 0x1d609c8074809f)))) (q (q (q (w 0x56e13a85750b0d 0x57e0e68335094d 0x11b20b0c03d0e95 0x1a1a0b8c47109fa) (w 0x24c09c80ad0c76 0x5d60e6865682e7 0x8dc00a86190b91 0x6bc02f40158422)) (q (w 0x1ac0b980b90e32 0x4e41f18017043e 0x97a00bc093015a 0x6fc28a81b90476) (w 0x8cc35b405f8de6 0x1d610f807482ef 0x21c3b480910095 0x6040e080b68123))) (q (q (w 0x14017806b024a 0x1842002c139043e 0x2de21e8435024e 0x11d2093c1390079) (w 0xd543b741798876 0x5fe0e9874682f7 0x60e01c83590171 0x552008c011016d)) (q (w 0x10840a340b78276 0xebc204872a828f 0x93c01e819082ab 0x6b42de808b0406) (w 0x53c099854500c6 0x24201ec21d03ae 0x8740a582ff02a6 0xf740b8406383b2))))) (q (q (q (q (w 0x141c24f85008123 0x70c0d9846108d2 0x4ce0c0817d0982 0x141a0a5c0130c11) (w 0x23c005860f0ece 0xbc0a58609043a 0x131c10e864d0012 0x18240318609011e)) (q (w 0xbac2de809080c7 0x7a047c037064e 0x1c7200fc2850276 0x8601082910242) (w 0x5d4048c00b0c1d 0x7342a4413b8436 0x82c0c2414b8436 0x81c01981c3010e))) (q (q (w 0x183c260821d07e2 0x2d20a7c41f0016 0x7fc33d802f06b6 0xc9410e84a300fa) (w 0x70c06f40b580c6 0x87405a83f10066 0x2d620f800b0c1e 0x82c004802f0265)) (q (w 0x183c260821d02b2 0xf620f803d0016 0x2de25180b700f9 0xfc40a78045011d) (w 0x2c307821d016e 0x2d401e8153083e 0x22c2de403d807a 0x141c03e82030b5e)))) (q (q (q (w 0x183c10e862507e2 0x9940d9407d8016 0x13040ac83f10066 0x17ec10e800b0c1e) (w 0xc307408b839a 0xbdc008408f8016 0xd6c01083a302aa 0x12c04780330c0e)) (q (w 0x15f435a81750b7a 0xe3c2e285cb0b72 0xa3c045814102a6 0x183c10e829b0672) (w 0xf4305810d0016 0x17ec0318325010a 0xa2c0b882068023 0x4dc1758037010e))) (q (q (w 0x23c2de804b04ca 0x8740ba81cd00ee 0xf4005860f0982 0x54c0318325010a) (w 0x44301842300fa 0x33403e40118bf6 0x462fd801101a6 0xac30780030c0d)) (q (w 0xe00885f90016 0x8615e83530109 0x7d2019c0ef0095 0x133c2c340378396) (w 0x87c0c1403d899a 0xdbc07c839e80c7 0x1f600185fe80ef 0xdf2045c3410611)))))) (q (q (q (q (q (w 0x15a42b585590c3a 0x136432f8508811f 0x18740df8096816b 0x2de2d0859b0ae2) (w 0x1342b5861d012d 0xe2c0f680b504be 0x180405b87030d76 0x51404085d309a2)) (q (w 0xeb4068816502ce 0x12b425d828d003a 0x394304834105de 0x504203809f015e) (w 0xdfc0a4840f0c06 0x7ac35d40978c16 0xd040408097016e 0x12ec1468167028a))) (q (q (w 0x27c05780e50c12 0x101c305840f0c06 0x11a040c1490282 0x190c1558647070a) (w 0x34407e80810c0e 0x27c057801d0942 0x103c3018141080e 0x1ab2023c1490c16)) (q (w 0x1fc2fc8349020a 0x39430480470bf2 0x103c301809f015e 0x59c20381410c16) (w 0x5340a4816902ca 0x2ba023c1490282 0x3f406c80cf052a 0x11e023809080ff)))) (q (q (q (w 0x20609e80cb0501 0x44204bc1d10d81 0xd3401140af8946 0x2d610d86c28047) (w 0x1d0a05bc02f0171 0xdfc01140cb83a2 0x33e3bf81e28047 0x34e17c83530e79)) (q (w 0x18639e807b00c1 0x81410380ed0065 0x1ee07680aa8067 0x366301840f0c15) (w 0x50a010c021056d 0x11c25d805f006e 0x180201bc5ff004e 0xe2c1c686cf0a1a))) (q (q (w 0x15942ab828d0652 0x177c2f582b70376 0x9c423a809f05d6 0x101c1e382730792) (w 0x18f4177833f0122 0x134134864306fe 0x1dfc1f14047806a 0x1e4023860b0126)) (q (w 0x43c01a80b50162 0x101c0e6821b0152 0x11e134809101a2 0x5dc18082df0711) (w 0x1a0407f860109b2 0x1dfc0dd84310c0a 0x182c04983e307be 0x12ac04880d1080e))))) (q (q (q (q (w 0x165401b830c80bf 0x17ac2f285590ae2 0xf1c13984750bbe 0x11c2ff802700be) (w 0xd6419f809d04d2 0xdfc255863d05de 0x12ac03940378c86 0x12ec0e38490808f)) (q (w 0x199401b865c80bf 0xc242dd843b0022 0xbbc19f837f0b2a 0xde32184ab0c7a) (w 0x21c08780350ecd 0x183c397877f025a 0x190c01b80430c16 0x440b1821b039a))) (q (q (w 0x12ac177805f0bfe 0x4630084d10c86 0x6ec00c856b04bd 0x17fc01386808033) (w 0x180c06c8050806b 0xde1bf84d1078a 0x182021c2c30181 0x1412028c3050c86)) (q (w 0xec010845b08ce 0x34404d804501f6 0x4f418080570982 0x34c02c81570efe) (w 0xc841b5836709ae 0xea010c27d05f6 0x1dcc15b86d1009a 0x10fc171838d07ce)))) (q (q (q (w 0xeac1d38431086e 0x15bc30e85b108ea 0x58c08280950ad6 0x214190833f06ea) (w 0x34c13e873d0c12 0x128404982db03ba 0xee2fc840702c6 0x8602c80210881)) (q (w 0x58426a817f0efd 0x1c32022c043058e 0x135c1bd80cb02be 0x3d414a82f9008a) (w 0x7600e80d1013e 0x58c01d802103ba 0x72010c091080e 0x101c0b181dd0126))) (q (q (w 0x101c01080510122 0x860d28112803b 0x20201dc41f024d 0x87c05b40458126) (w 0x960058024809b 0x1202bc21f02e5 0x12941994005883e 0xce19a803280b3)) (q (w 0x183a02fc4c10c1d 0x13543074061897e 0x20626b860e80e7 0x183a048c0d10c1d) (w 0x94430740a989f6 0x30627f860e816f 0x183a04fc09f0c1d 0xe6430740cb81c2))))))) (q (q (q (q (q (w 0x37e12b860e81a3 0x183a070c2550c1d 0x37430740e584a6 0x3be284860e81bb) (w 0x8b207ac0310171 0xbbc045406d80da 0x1b603684a68117 0x3be06480b701dd)) (q (w 0x57207cc3850c91 0x47207dc0e5016e 0x1cc16340fd813e 0x1042fc410d8102) (w 0x44601585f8821f 0x792089c02b0c0d 0x9208ec1d10262 0x17fc30582370032))) (q (q (w 0x10401240198082 0x734300801901b2 0x181c201827f08d6 0x7440e980090056) (w 0x10ec0524019839e 0x9611b84d10952 0x4f41f283850881 0xac30384a3050a)) (q (w 0x640e881d30012 0x182c01285fe8033 0x73402081050032 0x1bda00cc1cf0c02) (w 0x4dc0f3804d01aa 0x37c0614025843e 0x3d405c813f0ebe 0x12c06f80328083)))) (q (q (q (w 0x3b43af404d8216 0x30e10d8159016a 0x2ba06fc2350b91 0x1be25084a300de) (w 0x3240e782330455 0x8d40c38601015f 0x15c42ab825f033a 0x10ec0bc86810bd6)) (q (w 0xdfc25681bb0256 0x17ec30586070bfe 0x9c400640ed80d2 0x18240a0808b02da) (w 0x8d40d38013040a 0x165412f819f033a 0x4042b885570aa2 0x18142f585e50436))) (q (q (w 0xdfc21d81790bf2 0x4ac0dd81cd095a 0x3b402f86070c16 0x3d60768003001b) (w 0x3bc118801300ed 0x73402f80c9016e 0x11fc35e80a08027 0x182419f8011075a)) (q (w 0x2c403880b900f2 0x2fc07980090062 0x4c30080370186 0x177c2b2805f0276) (w 0x17ac2ab819d030e 0x97404f812b0376 0x10ec25685e50b76 0x17e4305837f02f2))))) (q (q (q (w 0x3d4076820f0c0e 0x32009c0ed0006 0x42c2fc4031804e 0x98c33282350066) (w 0x17ac2f285710b76 0x3fc303837f02f2 0x6ec0e6820f0026 0x17ec3058031001a)) (q (w 0xf4c007815a801b 0x154c2dc819f0036 0xec424280b30ad6 0x12a438a84e100aa) (w 0x4e21d812b0376 0x67411a8187015d 0x17ac2b885570b92 0x4ac18285ff0026))) (q (w 0x1802009c1bb0876 0x6ec21d8013006a 0x34013860b0952 0xd1c396850c8027) (w 0x18c60905ea 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,378321061806227460),(1,1499176),(2,1031417233669136487),(3,9076622335366153789543),(5,127),(6,1026937274548338712),(8,127247449306693500534538327),(9,8412535045111169753112),(10,56628808704041),(11,69218973121233402782064742),(12,1466393),(13,1603336999258365993),(14,125908376428585),(15,8449568145397733458053),(16,1324114368425951271),(17,549494685581254692),(18,7969952804980789551237),(19,12214280233),(21,696345),(22,107605466460576114031329316),(24,263428914029225676674198959478484109400236304399368196),(29,15772459177),(30,26576117836),(32,2743302032831131648427883511452231387002904702),(33,1044961022799683789),(34,125907571351654),(35,25502064699),(36,1062975417483559014),(38,455617249381033367099914829926),(39,4280131047949192282138),(40,1044961021927170201),(41,7139670651582257359796107278139424),(43,8449563641799851057254),(44,125908242890898),(46,574473397201542202150809305240),(47,16577388670),(48,16577650814),(49,959377232891216025),(52,12215189561),(53,70126146975193350909665413),(54,5071211535724450982639746474795186),(55,8375583002473826271334),(57,16846250110),(58,125905424031891),(61,74357719601438150637248614),(62,442408),(63,1058473469204021350),(64,16846119038),(65,15638241382),(66,14362927207),(68,55529900941337),(69,12544308438262644121668),(70,65289927187899670831825049),(71,97020097467718429774897193),(72,16576921702),(73,15369789542),(74,21475172377),(75,15369470115),(76,15772442726),(79,16040050790),(80,9076870068534930620518),(81,11342749842),(82,4501528030919694680096),(83,1261048030589820948),(84,141304090058878),(85,9076870068534930358374),(86,128108473950310),(90,824246703007883400),(95,15638012006),(96,138004749869182),(97,609127254603071724156160729190),(100,16845856894),(101,131403384602726),(102,15637749862),(103,125906430869650),(104,122610245099646),(105,125908511531209),(108,125357748199465),(110,131407411134566),(111,175934678695977),(112,105015911112830),(113,959382731590189211),(114,105015911243902),(115,92919941062758),(116,209461126299689),(117,96218610196582),(120,1031441426146426982),(123,1532068),(124,14698610901),(125,7047498501657552240766),(126,891805646093008998),(129,10201014313),(132,9076870066881837711462),(134,16845996158),(135,12215058489),(136,1245269),(137,1736729),(138,9224403479378890367078),(139,1108014716520284262),(140,1031441426146279526),(141,9224389968582357172326),(142,12617851043),(143,7933059319583089246361),(146,125906363555973),(154,1044961022195704019),(157,12282224793),(163,8449599694788474773668),(165,1108004267871117462),(168,7933059328378846650521),(181,129757943210147),(188,25502195804),(189,8449577176790941769861),(251,13134568226422339960868),(276,67077122334761),(301,67076987625497),(323,70126147164364328548991108),(361,129661279064764051601522700),(363,1153052362061488304),(364,8412688192243150422148),(365,92366024007753),(376,50033685340228),(389,549496335922642985),(392,208914994790459),(410,16577388646),(486,107598678076772488548261924),(490,12617851033),(544,15906676954),(549,3320567072149536391172),(565,1031445275242553477),(576,4280131064441665355808),(582,119307279974472),(649,218255339962372),(650,217706389553168),(671,3449113),(677,3252519),(679,3449129),(681,3416365),(682,549494683097964556),(683,3547437),(684,3383607),(688,3383611),(690,3383639),(696,3547457),(698,3252549),(703,959369535303106707),(705,129208187396292),(714,3449173),(728,3514721),(732,3416421),(733,3449189),(740,175926021652521),(795,3911115109377417396240),(799,12416393256),(812,11678261401),(821,4280058988705618460704),(841,12544240884268099248148),(846,31434137561511938530476040),(854,26598434283048473291046920),(855,990909029433245848),(887,12013682820),(888,1466500),(909,12617965721),(913,15705284821),(914,117112149835945),(919,12282265753),(928,117112149655684),(930,1053968221517553861),(949,7969961814927749570696),(956,14227808343),(959,15369281682)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2486845,get4 s2486845 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2486845 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xce19080e301b5 0xd602f83590081 0xcc30183750061 0x7dc23f8269001e) (w 0xd406c830b005a 0x15942ab85bb0b62 0x17942f4804d007e 0x8a42aa85df0bd6)) (q (w 0x8cc30084d10622 0x182c25481bb0876 0x86c08f871b0276 0x343978121039a) (w 0x362fd85f90026 0x6c2ba800f04e9 0x154c2dc803d033e 0x1214240856b0702))) (q (q (w 0x4ac21d80950112 0x182c254825b0376 0x3410b81050056 0x404335400d8bf6) (w 0x19c09781930896 0x9bc349802305e2 0x13c2f28595069a 0x8940c5843b0952)) (q (w 0x15840e384d1046e 0x3e1bf81790bbe 0x12ec1d7802103f1 0x123400880790a96) (w 0x40405c80b10a2a 0x8dc31f80ff020e 0x14a008c601038e 0x4e3bc808b04e2)))) (q (q (q (w 0x4c304848d0ed5 0x19ac0da81850146 0x180c01c84230022 0x8940c4818d001e) (w 0x180411b81c709a2 0x16542d883d50466 0x17942f485590ac2 0x181c1bf81790bbe)) (q (w 0x58c03e863f0952 0x3ac1aa808c801f 0xb1c08b807f052a 0xfc06d8387070a) (w 0xf340cf8091019a 0xb9413682d28023 0x144c05e86370702 0x1454008812f032e))) (q (q (w 0x98c07f81070202 0x13c05d85e90c7e 0x16ec2f585570ae2 0x62c0c681890bca) (w 0xc442ef8561044a 0x71c26884a90876 0xf541198601046e 0xb62008c16300fa)) (q (w 0x4e1aa8151004a 0x504037807903f1 0xa5425d80fd0142 0x33404f80130c12) (w 0x440c983cd0122 0x2ec31f87250c06 0x17942dd8559009e 0xc442ef8561044a))))) (q (q (q (q (w 0x71c26884a90876 0xf541198601046e 0x340b1807d0c16 0xd6406a831c8023) (w 0xf54392801100c6 0x340b1863f001e 0x10bc0c7400f8c16 0x129c116822f01ca)) (q (w 0x292008c0c9018a 0x26a009c23709a2 0x44116806101c2 0x28c3a080c50afe) (w 0x8cc0f2811d026e 0x41400986010192 0x17e408786070032 0x12a421d800f0222))) (q (q (w 0x58c305807d0006 0xe1c1904003801a 0x26406e80aa801b 0x1841af400f8122) (w 0x2c0014011894e 0x603280008007 0x24c056809f0141 0x46a009c0030122)) (q (w 0x3c414a8283021a 0x2b409c801307c6 0x32009c0030126 0x204039810d0e8a) (w 0x78c3bf82fd094e 0x6400982210006 0x274049800b0122 0xbf408c400d8006)))) (q (q (q (w 0x28408d84a7052a 0x20c04f8043021a 0x4e00180910126 0x74414a817b0011) (w 0x14405084a503a6 0x24c041809f0026 0x17e400580030122 0x9f4001400d801a)) (q (w 0x8609c80028037 0xa011c41f0005 0xa14001402587ce 0xc61418002805b) (w 0xa019c3d70005 0x1d140014035883a 0xe61438002806f 0xa01ec16b0005))) (q (q (w 0x454001403f8efe 0x10e02e80028083 0xa026c0830005 0x124001404f8126) (w 0x14608480028093 0xa029c1250005 0x1ac00140558b06 0x18609a800280bb)) (q (w 0xa02bc0570005 0x51c001406380ea 0xee01d800280cb 0xa002c0050005) (w 0x7c0014017802e 0x16602c8002803f 0xa022c0450005 0x34c00140678882)))))) (q (q (q (q (q (w 0x1be067800280d7 0xa038c0970005 0x11ac001401d803a 0x73400580128007) (w 0x3441b9400d801a 0x3e4004835f018e 0x4e3a08081070a 0x122028c0eb00a1)) (q (w 0x32c02840498042 0xcc405040518122 0x13c32c80b108ba 0x5c017805d06b6) (w 0x18c0738009008a 0x124006821f00ae 0x3c0c74009819a 0x1b411780e501f6))) (q (q (w 0x1c402c82ff018a 0x2440288008801f 0x34119800e8013 0x24402780c9094e) (w 0x8dc0748046801f 0x73c026800e802f 0x17ec03480170c02 0x2c01585f90012)) (q (w 0x262ff800d0c0e 0xcd402780cb00f5 0x1cbc061803e801f 0x4ec00483350cb2) (w 0x2c007802b0bf2 0x240068607017e 0x30405482d6802f 0xd6c02d8041021a)))) (q (q (q (w 0x1964103814b016a 0xe4025803f010e 0x86c029813b001e 0x2c01585f9009a) (w 0x73419a804f002e 0x2600686070012 0x19419082fd0145 0x92006c7230036)) (q (w 0xda007c067006e 0xf4012802d0026 0x1c8c19040138016 0xbec00880f8802f) (w 0xec00982c70066 0xc408680210046 0x18400b40118016 0x154042800d0086))) (q (q (w 0x2400d806b006a 0x3c1c286ae801b 0x8401d80230022 0x4053400f801a) (w 0x1ab429f81230252 0x254014856d0d3a 0x17ec16d81bb0206 0xc140068603001e)) (q (w 0x60048019020a 0xd44301806b0c11 0x62fc80010692 0x600081130bf1) (w 0x1410f86ef00dd 0x16004800100c6 0xbc00180d7003d 0xf5401081e30de2))))) (q (q (q (w 0xe00085fb0c7e 0x153c116856d01bd 0x48401f816f018a 0x73c11980f70192) (w 0x2c0a480150c02 0x2400181bb003a 0x17c003803e801b 0x24000800b0e5e)) (q (w 0x17fc013800c800f 0x181c0018163000e 0xf54000400386fe 0x3e00a8008801b) (w 0x2004c08f0011 0x242e440018e36 0xfc062822d046a 0x7942fd80690bfe))) (q (w 0x324119800d0002 0x17ea000c00b039e 0x1c2ff4005800a 0x18040028163001e) (w 0x30002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h32 h48 h56 h60 h74 h90 h122 h124 h126
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u78 := (R (R (R Z3977 u14 14) u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u62 := (R (R (R Z4165 u60 60) u124 124) u126 126)
  have u30 := (R u62 (R u32 (R u22 Z1515 22) 32) 62)
  have u64 := (R u62 (R u48 (R u32 Z3280 32) 48) 62)
  have good : Claims4 f s2486845 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1384,Z2644,(R (R Z4062 u60 60) u124 124)⟩,⟨Z512,Z1754,(R u57 Z2921 57),Z512⟩,⟨(R u48 (R u32 Z768 32) 48),(R u121 Z2109 121),Z3259,(R u48 (R u32 Z768 32) 48)⟩,⟨Z1020,(R u62 (R u48 Z2343 48) 62),Z3660,Z1020⟩⟩,⟨⟨Z141,(R (R Z1445 u96 96) u124 124),Z2689,Z141⟩,⟨Z552,Z1824,(R u121 Z2942 121),Z552⟩,⟨Z864,(R (R Z2168 u74 74) u122 122),Z3351,Z864⟩,⟨(R u7 Z1137 7),(R (R Z2432 u103 103) u112 112),Z3724,(R u7 Z1137 7)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u32 Z1562 32),(R u120 Z2780 120),(R (R Z269 u5 5) u14 14)⟩,⟨(R u78 Z626 78),(R u101 Z1891 101),(R u121 Z3038 121),(R u78 Z626 78)⟩,⟨Z917,(R u48 Z2224 48),Z3439,Z917⟩,⟨(R u120 Z1215 120),(R u121 Z2532 121),Z3783,(R u120 Z1215 120)⟩⟩,⟨⟨(R u71 Z369 71),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R u120 Z2892 120),(R u71 Z369 71)⟩,⟨(R u78 (R Z704 u74 74) 78),(R u101 Z1941 101),(R (R u62 (R Z3180 u30 30) 62) u64 64),(R u78 (R Z704 u74 74) 78)⟩,⟨(R Z969 u67 67),(R (R Z2275 u112 112) u124 124),Z3589,(R Z969 u67 67)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R Z2589 u122 122),Z3874,(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1391,Z2650,(R (R Z4144 u60 60) u124 124)⟩,⟨Z523,(R Z1761 u97 97),(R u57 Z2925 57),Z523⟩,⟨(R u78 Z785 78),Z2138,Z3263,(R u78 Z785 78)⟩,⟨(R u22 Z1025 22),(R (R Z2376 u112 112) u126 126),Z3666,(R u22 Z1025 22)⟩⟩,⟨⟨Z161,Z1477,(R u101 Z2732 101),Z161⟩,⟨Z579,Z1843,(R u62 (R u57 Z2951 57) 62),Z579⟩,⟨(R u22 Z876 22),Z2192,Z3382,(R u22 Z876 22)⟩,⟨(R u7 Z1148 7),(R (R u48 Z2460 48) u64 64),Z3758,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1572,Z2824,(R u71 Z330 71)⟩,⟨(R u78 Z635 78),(R u37 Z1906 37),Z3105,(R u78 Z635 78)⟩,⟨Z926,(R u48 Z2230 48),Z3477,Z926⟩,⟨(R u57 Z1250 57),Z2557,Z3789,(R u57 Z1250 57)⟩⟩,⟨⟨(R u1 Z398 1),Z1712,(R u120 Z2903 120),(R u1 Z398 1)⟩,⟨(R u7 Z723 7),(R (R Z2034 u39 39) u56 56),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R u7 Z723 7)⟩,⟨Z980,(R u101 Z2310 101),Z3614,Z980⟩,⟨Z1341,Z2594,Z3878,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1399 32),(R u120 Z2674 120),(R u1 Z43 1)⟩,⟨Z531,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2929 57),Z531⟩,⟨(R u1 Z814 1),Z2143,Z3321,(R u1 Z814 1)⟩,⟨(R (R Z1073 u69 69) u86 86),(R u48 Z2388 48),Z3696,(R (R Z1073 u69 69) u86 86)⟩⟩,⟨⟨Z182,Z1499,Z2753,Z182⟩,⟨(R Z593 u74 74),Z1859,(R u57 Z3010 57),(R Z593 u74 74)⟩,⟨(R u90 Z892 90),Z2205,Z3390,(R u90 Z892 90)⟩,⟨(R u71 Z1171 71),(R u57 Z2493 57),Z3762,(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 Z343 7),Z1592,(R u120 Z2834 120),(R u7 Z343 7)⟩,⟨(R u78 Z686 78),(R u37 Z1913 37),(R u62 (R u57 Z3112 57) 62),(R u78 Z686 78)⟩,⟨Z947,(R u48 Z2241 48),Z3515,Z947⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2565,Z3830,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨Z444,Z1729,(R u120 Z2911 120),Z444⟩,⟨(R u71 Z739 71),(R u57 Z2070 57),(R Z3232 u64 64),(R u71 Z739 71)⟩,⟨Z994,(R u101 Z2320 101),Z3619,Z994⟩,⟨Z1363,Z2616,Z3882,Z1363⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u90 Z1422 90),(R u120 Z2680 120),(R u65 Z67 65)⟩,⟨(R Z541 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2938 121),(R Z541 u67 67)⟩,⟨(R u65 Z843 65),Z2154,Z3327,(R u65 Z843 65)⟩,⟨(R u22 Z1089 22),Z2420,Z3716,(R u22 Z1089 22)⟩⟩,⟨⟨Z187,(R u32 Z1557 32),(R u62 Z2770 62),Z187⟩,⟨(R Z598 u74 74),Z1868,(R u57 Z3014 57),(R Z598 u74 74)⟩,⟨(R u90 Z905 90),Z2220,Z3424,(R u90 Z905 90)⟩,⟨(R u32 Z1187 32),(R u121 Z2519 121),Z3776,(R u32 Z1187 32)⟩⟩,⟨⟨(R u71 Z365 71),Z1598,Z2850,(R u71 Z365 71)⟩,⟨(R u78 (R Z699 u74 74) 78),(R u101 Z1936 101),(R u121 Z3144 121),(R u78 (R Z699 u74 74) 78)⟩,⟨Z958,Z2264,Z3572,Z958⟩,⟨(R u121 Z1277 121),Z2577,Z3861,(R u121 Z1277 121)⟩⟩,⟨⟨Z493,Z1749,(R u57 Z2917 57),Z493⟩,⟨(R u71 Z746 71),(R u121 Z2093 121),(R Z3236 u64 64),(R u71 Z746 71)⟩,⟨Z999,(R u62 (R u48 Z2332 48) 62),Z3652,Z999⟩,⟨Z1367,Z2639,(R (R Z3957 u60 60) u124 124),Z1367⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1388,Z2645,(R (R Z4111 u60 60) u124 124)⟩,⟨(R Z515 u3 3),Z1755,(R u57 Z2922 57),(R Z515 u3 3)⟩,⟨(R u32 Z775 32),(R Z2112 u97 97),Z3260,(R u32 Z775 32)⟩,⟨Z1021,(R u62 Z2346 62),Z3661,Z1021⟩⟩,⟨⟨Z155,Z1447,(R u120 Z2692 120),Z155⟩,⟨Z558,Z1834,(R u121 Z2943 121),Z558⟩,⟨(R u22 Z865 22),(R (R Z2169 u74 74) u122 122),Z3359,(R u22 Z865 22)⟩,⟨(R u7 Z1139 7),(R u48 Z2442 48),Z3752,(R u7 Z1139 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u32 Z1563 32),(R u120 Z2791 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u78 Z629 78),(R u101 Z1892 101),(R u121 Z3039 121),(R u78 Z629 78)⟩,⟨Z919,Z2225,Z3443,Z919⟩,⟨(R u120 Z1227 120),(R Z2537 u97 97),Z3784,(R u120 Z1227 120)⟩⟩,⟨⟨Z386,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u120 Z2893 120),Z386⟩,⟨(R u7 Z710 7),Z2011,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R u7 Z710 7)⟩,⟨Z970,(R u37 Z2278 37),Z3596,Z970⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R Z2591 u122 122),Z3875,(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1392,Z2651,(R (R Z4155 u60 60) u124 124)⟩,⟨Z525,(R Z1763 u97 97),(R u57 Z2926 57),Z525⟩,⟨(R u78 Z795 78),Z2139,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R u78 Z795 78)⟩,⟨(R u22 Z1028 22),Z2382,Z3670,(R u22 Z1028 22)⟩⟩,⟨⟨(R Z164 u3 3),Z1495,(R u101 Z2738 101),(R Z164 u3 3)⟩,⟨Z581,Z1846,(R u62 (R u57 Z2952 57) 62),Z581⟩,⟨(R u22 Z877 22),Z2193,Z3384,(R u22 Z877 22)⟩,⟨(R u7 Z1149 7),(R (R u48 Z2461 48) u64 64),Z3759,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1579,(R (R Z2829 u39 39) u56 56),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z651 u69 69),(R u37 Z1908 37),(R u62 (R u57 Z3106 57) 62),(R Z651 u69 69)⟩,⟨(R Z940 u3 3),Z2232,Z3501,(R Z940 u3 3)⟩,⟨(R u57 Z1251 57),Z2562,Z3791,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z424 65),Z1723,(R u120 Z2907 120),(R u65 Z424 65)⟩,⟨(R u7 Z725 7),(R u120 Z2056 120),Z3211,(R u7 Z725 7)⟩,⟨Z982,(R u101 Z2311 101),Z3615,Z982⟩,⟨Z1355,Z2601,Z3879,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1400 32),Z2676,(R u1 Z44 1)⟩,⟨Z535,Z1799,(R u121 Z2935 121),Z535⟩,⟨(R u1 Z823 1),Z2144,Z3322,(R u1 Z823 1)⟩,⟨(R u22 Z1077 22),(R u48 Z2389 48),Z3708,(R u22 Z1077 22)⟩⟩,⟨⟨Z184,(R u90 (R u78 Z1532 78) 90),(R u62 Z2758 62),Z184⟩,⟨(R Z595 u74 74),Z1864,(R u57 Z3011 57),(R Z595 u74 74)⟩,⟨Z894,Z2217,Z3413,Z894⟩,⟨(R u71 Z1172 71),(R u57 Z2497 57),Z3763,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1594,(R u120 Z2837 120),(R u7 Z344 7)⟩,⟨(R u78 Z688 78),Z1931,(R u57 Z3118 57),(R u78 Z688 78)⟩,⟨Z948,Z2251,Z3528,Z948⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2566,Z3833,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨Z455,Z1732,(R u57 Z2914 57),Z455⟩,⟨(R u71 Z740 71),(R u57 Z2074 57),(R Z3233 u64 64),(R u71 Z740 71)⟩,⟨Z995,Z2325,Z3620,Z995⟩,⟨Z1364,Z2618,Z3883,Z1364⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u90 Z1423 90),Z2683,(R u65 Z68 65)⟩,⟨(R Z544 u67 67),Z1818,(R u121 Z2939 121),(R Z544 u67 67)⟩,⟨(R u65 Z845 65),(R Z2164 u122 122),Z3328,(R u65 Z845 65)⟩,⟨(R (R u22 Z1097 22) u30 30),Z2424,Z3718,(R (R u22 Z1097 22) u30 30)⟩⟩,⟨⟨(R Z188 u67 67),(R u32 Z1558 32),(R u62 (R u22 Z2771 22) 62),(R Z188 u67 67)⟩,⟨Z599,Z1869,(R u57 Z3015 57),Z599⟩,⟨Z906,Z2221,Z3425,Z906⟩,⟨(R u32 (R u22 Z1193 22) 32),(R u121 Z2523 121),Z3778,(R u32 (R u22 Z1193 22) 32)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1603 u96 96),(R u120 Z2888 120),(R u71 Z366 71)⟩,⟨(R u78 (R Z700 u74 74) 78),(R u101 Z1937 101),(R u121 Z3149 121),(R u78 (R Z700 u74 74) 78)⟩,⟨Z961,(R (R Z2270 u112 112) u124 124),Z3575,Z961⟩,⟨(R u121 Z1280 121),Z2583,Z3866,(R u121 Z1280 121)⟩⟩,⟨⟨Z497,Z1750,(R u57 Z2918 57),Z497⟩,⟨(R u71 Z748 71),(R u121 Z2096 121),Z3241,(R u71 Z748 71)⟩,⟨Z1000,(R u62 Z2335 62),Z3654,Z1000⟩,⟨Z1373,Z2641,(R (R Z3996 u60 60) u124 124),Z1373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1389,Z2646,Z4134⟩,⟨(R Z519 u3 3),Z1758,(R u57 Z2923 57),(R Z519 u3 3)⟩,⟨(R u48 (R u32 Z777 32) 48),Z2117,Z3261,(R u48 (R u32 Z777 32) 48)⟩,⟨Z1022,(R u78 Z2362 78),Z3663,Z1022⟩⟩,⟨⟨Z157,(R Z1469 u30 30),(R Z2697 u124 124),Z157⟩,⟨Z571,Z1839,(R u121 Z2944 121),Z571⟩,⟨Z868,Z2170,Z3372,Z868⟩,⟨(R u7 Z1141 7),(R (R u48 Z2456 48) u64 64),Z3754,(R u7 Z1141 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1569,Z2806,(R u71 Z320 71)⟩,⟨(R u78 Z631 78),(R u101 Z1901 101),(R u121 Z3040 121),(R u78 Z631 78)⟩,⟨Z922,Z2227,Z3445,Z922⟩,⟨Z1235,Z2541,Z3786,Z1235⟩⟩,⟨⟨(R u1 Z389 1),(R (R u32 Z1631 32) u64 64),(R u120 Z2894 120),(R u1 Z389 1)⟩,⟨(R u7 Z716 7),(R u48 Z2022 48),(R (R u62 (R Z3182 u30 30) 62) u64 64),(R u7 Z716 7)⟩,⟨Z977,(R u37 Z2291 37),Z3610,Z977⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),(R Z2592 u122 122),Z3876,(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1393,Z2657,(R (R Z4159 u60 60) u124 124)⟩,⟨Z526,Z1765,(R u57 Z2927 57),Z526⟩,⟨(R (R Z809 u96 96) u112 112),Z2140,Z3318,(R (R Z809 u96 96) u112 112)⟩,⟨(R u22 Z1032 22),(R u48 Z2383 48),Z3677,(R u22 Z1032 22)⟩⟩,⟨⟨Z179,Z1496,(R u101 Z2742 101),Z179⟩,⟨Z582,Z1855,(R u57 Z2954 57),Z582⟩,⟨Z880,Z2194,Z3385,Z880⟩,⟨(R u71 Z1158 71),Z2488,Z3760,(R u71 Z1158 71)⟩⟩,⟨⟨Z334,Z1590,(R (R Z2830 u39 39) u56 56),Z334⟩,⟨(R u78 Z681 78),(R u37 Z1911 37),(R u62 (R u57 Z3110 57) 62),(R u78 Z681 78)⟩,⟨(R Z942 u3 3),(R u48 Z2234 48),Z3506,(R Z942 u3 3)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2563,Z3820,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z1724,(R u120 Z2908 120),(R u65 Z431 65)⟩,⟨(R u71 Z733 71),Z2064,Z3230,(R u71 Z733 71)⟩,⟨Z991,(R u101 Z2316 101),Z3616,Z991⟩,⟨Z1358,Z2613,Z3880,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1402,Z2677,(R u65 Z64 65)⟩,⟨Z538,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2936 121),Z538⟩,⟨Z833,Z2145,Z3323,Z833⟩,⟨(R u22 Z1080 22),(R u48 Z2392 48),Z3710,(R u22 Z1080 22)⟩⟩,⟨⟨Z185,Z1553,(R u22 Z2760 22),Z185⟩,⟨(R Z596 u74 74),Z1865,(R u57 Z3012 57),(R Z596 u74 74)⟩,⟨(R u90 Z899 90),Z2218,Z3415,(R u90 Z899 90)⟩,⟨Z1182,(R u57 Z2503 57),Z3764,Z1182⟩⟩,⟨⟨(R u71 Z362 71),Z1595,(R u120 Z2841 120),(R u71 Z362 71)⟩,⟨(R u78 Z694 78),(R u101 Z1932 101),(R u121 Z3142 121),(R u78 Z694 78)⟩,⟨Z950,Z2253,Z3531,Z950⟩,⟨(R u121 Z1274 121),Z2567,Z3837,(R u121 Z1274 121)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z1734 u33 33),(R u57 Z2915 57),(R (R Z461 u14 14) u26 26)⟩,⟨(R u71 Z742 71),(R u57 Z2076 57),(R Z3234 u64 64),(R u71 Z742 71)⟩,⟨Z996,Z2329,Z3635,Z996⟩,⟨Z1365,Z2620,Z3885,Z1365⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1428,(R u120 Z2685 120),(R u65 Z71 65)⟩,⟨Z546,Z1819,(R u121 Z2940 121),Z546⟩,⟨(R u65 Z847 65),(R (R Z2166 u74 74) u122 122),Z3333,(R u65 Z847 65)⟩,⟨(R (R u22 Z1098 22) u30 30),Z2427,Z3719,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R Z190 u67 67),(R u32 Z1559 32),(R u22 Z2772 22),(R Z190 u67 67)⟩,⟨Z618,Z1870,(R u121 Z3036 121),Z618⟩,⟨(R u90 Z910 90),Z2222,Z3427,(R u90 Z910 90)⟩,⟨(R u32 (R u22 Z1196 22) 32),(R u121 Z2525 121),Z3780,(R u32 (R u22 Z1196 22) 32)⟩⟩,⟨⟨(R u71 Z367 71),(R u32 Z1612 32),(R u120 Z2889 120),(R u71 Z367 71)⟩,⟨(R u78 (R Z701 u74 74) 78),(R u101 Z1938 101),(R u121 Z3150 121),(R u78 (R Z701 u74 74) 78)⟩,⟨(R Z964 u67 67),(R (R Z2272 u112 112) u124 124),Z3578,(R Z964 u67 67)⟩,⟨(R u90 Z1315 90),Z2586,Z3868,(R u90 Z1315 90)⟩⟩,⟨⟨Z500,Z1752,(R u57 Z2919 57),Z500⟩,⟨(R u71 Z749 71),(R u121 Z2100 121),Z3246,(R u71 Z749 71)⟩,⟨Z1017,(R u48 Z2340 48),Z3656,Z1017⟩,⟨Z1375,Z2642,Z4034,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1390,Z2647,(R (R Z4137 u60 60) u124 124)⟩,⟨Z522,(R Z1760 u97 97),(R u57 Z2924 57),Z522⟩,⟨(R u48 (R u32 Z778 32) 48),Z2126,Z3262,(R u48 (R u32 Z778 32) 48)⟩,⟨Z1023,(R u78 Z2373 78),Z3665,Z1023⟩⟩,⟨⟨Z160,(R Z1470 u30 30),(R u37 Z2710 37),Z160⟩,⟨Z572,Z1842,(R (R u121 Z2945 121) u122 122),Z572⟩,⟨(R u22 Z871 22),Z2191,Z3380,(R u22 Z871 22)⟩,⟨(R u7 Z1143 7),(R (R u48 Z2458 48) u64 64),Z3757,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1571,Z2817,(R u71 Z321 71)⟩,⟨(R u78 Z632 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3041 121),(R u78 Z632 78)⟩,⟨Z924,(R u48 Z2228 48),Z3449,Z924⟩,⟨(R u57 Z1248 57),Z2553,Z3787,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u120 Z2899 120),(R u1 Z392 1)⟩,⟨(R u7 Z722 7),(R u48 Z2029 48),(R u62 (R Z3183 u30 30) 62),(R u7 Z722 7)⟩,⟨Z979,(R u101 Z2304 101),Z3613,Z979⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),(R Z2593 u122 122),Z3877,(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1394,Z2663,(R (R Z4166 u60 60) u124 124)⟩,⟨Z529,Z1773,(R u57 Z2928 57),Z529⟩,⟨Z811,Z2141,Z3319,Z811⟩,⟨(R (R Z1072 u69 69) u86 86),(R u48 Z2385 48),Z3689,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨Z181,Z1498,(R u101 Z2745 101),Z181⟩,⟨Z591,Z1858,Z2999,Z591⟩,⟨(R u22 Z883 22),Z2195,Z3386,(R u22 Z883 22)⟩,⟨(R u71 Z1161 71),(R u57 Z2490 57),Z3761,(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z335 7),Z1591,(R u120 Z2833 120),(R u7 Z335 7)⟩,⟨(R u78 Z682 78),(R u37 Z1912 37),(R u62 (R u57 Z3111 57) 62),(R u78 Z682 78)⟩,⟨Z945,(R u48 Z2236 48),Z3510,Z945⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2564,Z3823,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R Z436 u74 74),Z1726,(R u120 Z2910 120),(R Z436 u74 74)⟩,⟨(R u71 Z736 71),(R u57 Z2067 57),Z3231,(R u71 Z736 71)⟩,⟨Z992,(R u101 Z2317 101),Z3618,Z992⟩,⟨Z1362,Z2615,Z3881,Z1362⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1411 32),(R u120 Z2679 120),(R u65 Z65 65)⟩,⟨(R Z540 u67 67),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2937 121),(R Z540 u67 67)⟩,⟨(R u65 Z840 65),Z2148,Z3324,(R u65 Z840 65)⟩,⟨(R u22 Z1082 22),(R Z2408 u39 39),Z3712,(R u22 Z1082 22)⟩⟩,⟨⟨Z186,(R u32 Z1554 32),(R u62 (R u22 Z2762 22) 62),Z186⟩,⟨Z597,Z1867,(R u57 Z3013 57),Z597⟩,⟨(R u90 Z904 90),Z2219,Z3417,(R u90 Z904 90)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R u121 Z2516 121),Z3775,(R u32 (R u22 Z1184 22) 32)⟩⟩,⟨⟨(R u71 Z363 71),Z1597,Z2843,(R u71 Z363 71)⟩,⟨(R u78 Z698 78),(R u101 Z1934 101),(R u121 Z3143 121),(R u78 Z698 78)⟩,⟨Z952,Z2258,Z3534,Z952⟩,⟨(R u121 Z1276 121),Z2573,Z3854,(R u121 Z1276 121)⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z1735 u33 33),(R u57 Z2916 57),(R (R Z465 u14 14) u26 26)⟩,⟨(R u71 Z745 71),(R u57 Z2080 57),(R Z3235 u64 64),(R u71 Z745 71)⟩,⟨Z997,(R u48 Z2330 48),Z3645,Z997⟩,⟨Z1366,Z2627,Z3886,Z1366⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R u90 Z1434 90),(R u120 Z2686 120),(R Z87 u74 74)⟩,⟨Z549,Z1822,(R u121 Z2941 121),Z549⟩,⟨Z859,(R (R Z2167 u74 74) u122 122),Z3339,Z859⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z2430 u103 103) u112 112),Z3722,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨Z247,(R u32 Z1560 32),(R u62 (R u22 Z2773 22) 62),Z247⟩,⟨(R (R Z621 u5 5) u14 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3037 121),(R (R Z621 u5 5) u14 14)⟩,⟨(R Z913 u86 86),Z2223,Z3434,(R Z913 u86 86)⟩,⟨(R u32 Z1199 32),(R u121 Z2529 121),Z3782,(R u32 Z1199 32)⟩⟩,⟨⟨(R u71 Z368 71),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R u120 Z2890 120),(R u71 Z368 71)⟩,⟨(R u78 (R Z703 u74 74) 78),(R u101 Z1939 101),(R (R u62 Z3179 62) u64 64),(R u78 (R Z703 u74 74) 78)⟩,⟨(R Z966 u67 67),(R (R Z2274 u112 112) u124 124),Z3579,(R Z966 u67 67)⟩,⟨(R u90 Z1325 90),(R Z2588 u122 122),Z3873,(R u90 Z1325 90)⟩⟩,⟨⟨Z503,Z1753,(R u57 Z2920 57),Z503⟩,⟨Z758,(R u121 Z2106 121),Z3252,Z758⟩,⟨Z1018,(R u62 (R u48 Z2341 48) 62),Z3658,Z1018⟩,⟨Z1381,Z2643,(R (R Z4047 u60 60) u124 124),Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
