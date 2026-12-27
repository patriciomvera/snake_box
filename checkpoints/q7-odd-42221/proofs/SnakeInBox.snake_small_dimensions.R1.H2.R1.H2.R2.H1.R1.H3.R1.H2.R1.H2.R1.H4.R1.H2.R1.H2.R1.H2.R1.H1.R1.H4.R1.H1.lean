import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2487440 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201194520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727112241161) (lf 117112149942421) (lf 7986798647)) (node (node (lf 1433745) (lf 14228676692) (lf 1433745) (lf 1433745)) (lf 34638441930775) (lf 68725718605853) (lf 9445881521099733975230)) (node (lf 47832447049751) (lf 1441185969646010400) (lf 130307766132963) (lf 3506487)) (node (lf 14966841503) (lf 1794255) (lf 7315742821) (lf 3457383))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (lf 7181000739) (lf 122610110881991) (lf 17248755897)) (node (node (lf 14026940553) (lf 126457259802696) (lf 14026940553) (lf 14026940553)) (lf 12416524441) (lf 139103053717661) (lf 3449251)) (node (lf 84628054252196339615170568) (lf 55531042086981) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 88521290481808) (lf 15906480325) (lf 138554371768524) (lf 3252619))) (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 48933972287513) (lf 16980598971)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 6376005665) (lf 3195157)) (node (lf 50031738707987) (lf 8412670172895966150788) (lf 7047274537) (lf 3424597)) (node (lf 2751766563) (lf 5436416017) (lf 974965) (lf 11274616839))) (node (node (node (lf 110512261243017) (lf 13087752250) (lf 110512261243017) (lf 110512261243017)) (lf 12685090995) (lf 8255135771) (lf 139105067049149)) (node (lf 117108525703317) (lf 1564735) (lf 106993846205060452603936802) (lf 3162407)) (node (lf 121508719763613) (lf 119310502125765) (lf 1925227) (lf 3375457)) (node (lf 30239321546787) (lf 1744981) (lf 2056439) (lf 14362402902)))) (node (node (node (node (lf 1597573) (lf 125354526933016) (lf 1597573) (lf 1597573)) (lf 10920940896786378440712) (lf 121510330671253) (lf 2023639)) (node (node (lf 1695903) (lf 15302418532) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 8389369933) (lf 17249067261)) (node (lf 1253401) (lf 565315) (lf 130307766132901) (lf 3350935)) (node (lf 2214846489) (lf 1925339) (lf 893029) (lf 3285391))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 129205167055019) (lf 9076770979996205891734) (lf 140753998905528)) (node (node (lf 1812111379) (lf 14228774996) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 1135028616763637916) (lf 3383707)) (node (lf 119309428007061) (lf 97926681115943859833552900) (lf 131407277777095) (lf 3424585)) (node (lf 2886000675) (lf 1695823) (lf 7449927727) (lf 3375485))) (node (node (node (lf 1122313) (lf 548918) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 14564384969) (lf 16846250171)) (node (node (lf 15944596496389) (lf 126458199326806) (lf 15944596496389) (lf 15944596496389)) (lf 4094124061) (lf 5973352481) (lf 3408153)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 57731139051561) (lf 3359063)) (node (lf 6778331173) (lf 1728595) (lf 958515) (lf 12482723847))) (node (node (node (lf 1155085) (lf 116560715481146) (lf 1155085) (lf 1155085)) (lf 12685041813) (lf 14832853147) (lf 139104127525053)) (node (lf 10537312389) (lf 4228309039) (lf 15772475619) (lf 3457321)) (node (lf 8117414155484147122316) (lf 7969930299079227113608) (lf 16040960235) (lf 3490145)) (node (lf 30239724199971) (lf 64327672045589) (lf 2056419) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 990909030104334484) (lf 17249001705)) (node (node (lf 1140957193) (lf 16913031292) (lf 1140957193) (lf 1140957193)) (lf 93696104730989123407855638) (lf 68725718556701) (lf 3195139)) (node (lf 48929945346069) (lf 1614019) (lf 1062977070778040484) (lf 3473729)) (node (lf 2214830105) (lf 7315529805) (lf 8389501029) (lf 3457393))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 1351139265865924620) (lf 5973401685) (lf 8389615723)) (node (node (lf 10134659219) (lf 15435874383) (lf 10134659219) (lf 10134659219)) (lf 105016045559979) (lf 6376054815) (lf 3178765)) (node (lf 7969822186296669536392) (lf 117111478853765) (lf 9076843046387410583718) (lf 3162443)) (node (lf 12013838499) (lf 909391) (lf 1144045712696787118) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 1695798) (lf 40133852274697) (lf 40133852274697)) (lf 3691405347) (lf 14564368537) (lf 14020088513050675347516)) (node (node (lf 10182728842672787832836) (lf 138553766936676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1024061) (lf 1585318752055590944) (lf 3522841)) (node (lf 981871590655615122) (lf 8486466157489704943750) (lf 128108608659625) (lf 3490135)) (node (lf 125905424130211) (lf 6107619411) (lf 974899) (lf 13422362631))) (node (node (node (lf 112710479093893) (lf 138550948364346) (lf 112710479093893) (lf 112710479093893)) (lf 12416491669) (lf 14698569883) (lf 1139548160517701820)) (node (lf 7822122132367603810436) (lf 140200551866543) (lf 1876069) (lf 3195179)) (node (lf 4228112407) (lf 647245) (lf 16040943843) (lf 3375461)) (node (lf 127004935774371) (lf 102762974708232082422267924) (lf 1859763) (lf 2080903)))) (node (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (lf 3154468899) (lf 103367511432038939215151126) (lf 16577798329)) (node (node (lf 10805715085) (lf 13893173320) (lf 10805715085) (lf 10805715085)) (lf 3825655849) (lf 121510733455517) (lf 3285391)) (node (lf 31337759285257) (lf 1613893) (lf 1892455) (lf 3178821)) (node (lf 270361) (lf 5167947789) (lf 139104127590605) (lf 3359091))) (node (node (node (lf 73735) (lf 13892911144) (lf 73735) (lf 73735)) (lf 7449468967) (lf 5973401625) (lf 8255135803)) (node (node (lf 10403111059) (lf 2080847) (lf 10403111059) (lf 10403111059)) (lf 9224227824150620029082) (lf 1004422578034032798) (lf 3244303)) (node (lf 32437673631771) (lf 125907840311429) (lf 7047274597) (lf 3293515)) (node (lf 15235080355) (lf 1958095) (lf 202317522370664) (lf 10200743943))) (node (node (node (lf 79791760533807327459983364) (lf 15435874358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1466531) (lf 6376104027) (lf 14020088509751603462204)) (node (node (lf 10537312403) (lf 17047715964) (lf 10537312403) (lf 10537312403)) (lf 16980091067) (lf 6913040483) (lf 3440925)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877828) (lf 15638241449) (lf 3244383)) (node (lf 125905424130181) (lf 14698602707) (lf 811091) (lf 1695879))) (node (node (node (lf 647215) (lf 1695811) (lf 647215) (lf 647215)) (lf 101167016476820) (lf 8389369947) (lf 141304358887647)) (node (lf 30238650343447) (lf 4228358177) (lf 107598382910851810972958756) (lf 3359031)) (node (lf 10671579287) (lf 1695949) (lf 1941613) (lf 3506533)) (node (lf 1035923583015338118) (lf 119311307530437) (lf 8389566549) (lf 102264782405656))))) (node (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 10920724715757726105608) (lf 121510599237829) (lf 7986667575)) (node (node (lf 1695889) (lf 14362001475) (lf 1695889) (lf 1695889)) (lf 31339772698647) (lf 6241820749) (lf 9445881521099197104318)) (node (lf 118207768879251) (lf 175926021685280) (lf 128108474425509) (lf 3522871)) (node (lf 1318945) (lf 1925327) (lf 8389501035) (lf 3506535))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 7181131819) (lf 9076798002144061571270) (lf 15638143161)) (node (node (lf 14027071633) (lf 138551887888456) (lf 14027071633) (lf 14027071633)) (lf 1515689) (lf 139103053652125) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 55531042021381) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 88521156264080) (lf 15906611405) (lf 1957999) (lf 3449251))) (node (node (node (lf 1237127) (lf 138549740404776) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 5973286937) (lf 17114816747)) (node (node (lf 15944596496403) (lf 138552693194836) (lf 15944596496403) (lf 15944596496403)) (lf 499771) (lf 6241853521) (lf 3227925)) (node (lf 10404368998033204142098) (lf 1630279) (lf 57731273269289) (lf 3473749)) (node (lf 55528088969251) (lf 5436416017) (lf 1007733) (lf 11275395112))) (node (node (node (lf 6198790635083801870468) (lf 109963645616186) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12416606373) (lf 14967087323) (lf 141304224653533)) (node (lf 10268876933) (lf 4228341815) (lf 15504023779) (lf 3375401)) (node (lf 8117288054694580748428) (lf 128107668906183) (lf 7449976939) (lf 3408225)) (node (lf 30239724216359) (lf 46734814781461) (lf 2023651) (lf 15301640199)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 10920940896786378424328) (lf 990910679573217476) (lf 17114783975)) (node (node (lf 1695919) (lf 15435874371) (lf 1695919) (lf 1695919)) (lf 65425170161687) (lf 6241755165) (lf 17249059068)) (node (lf 18143619768341) (lf 581699) (lf 128108474179749) (lf 3375425)) (node (lf 270367) (lf 1053962173398220994) (lf 8389501005) (lf 3375473))) (node (node (node (lf 13221568645) (lf 17046929436) (lf 13221568645) (lf 13221568645)) (lf 129205167022243) (lf 9076798002144061472918) (lf 135255501242552)) (node (node (lf 5570207763) (lf 14362001487) (lf 5570207763) (lf 5570207763)) (lf 94902964506261946789871642) (lf 1135028616360984732) (lf 3178761)) (node (lf 6789122479188201341064) (lf 117111747322053) (lf 9076870068535266394310) (lf 3457353)) (node (lf 87650737709102135901454371) (lf 663631) (lf 140203773485287) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 1597494) (lf 22541666164741) (lf 22541666164741)) (lf 11879694480) (lf 14564384921) (lf 16846119099)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (lf 8389107771) (lf 1585318752055656528) (lf 3424537)) (node (lf 102814874558611) (lf 127008023060679) (lf 7047028777) (lf 3408215)) (node (lf 55528088969221) (lf 5839167571) (lf 1007735) (lf 12483354682))) (node (node (node (lf 1946296333) (lf 117660227125306) (lf 1946296333) (lf 1946296333)) (lf 12013838485) (lf 14967070931) (lf 1153060609606910172)) (node (lf 117108525670533) (lf 4228309023) (lf 15504007331) (lf 3506473)) (node (lf 8117414157133615890572) (lf 8560262138234951729288) (lf 15906726115) (lf 3514795)) (node (lf 56628540137507) (lf 102762974726248130400632900) (lf 2056403) (lf 16912449543)))) (node (node (node (node (lf 1597603) (lf 10469425180) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 990910679573102740) (lf 17249001689)) (node (node (lf 2214731785) (lf 2080835) (lf 2214731785) (lf 2214731785)) (lf 93696104703966975552176150) (lf 68725718491165) (lf 3227907)) (node (lf 18143619768329) (lf 1630403) (lf 1044961022799544484) (lf 3506497)) (node (lf 270365) (lf 5436448781) (lf 7315693645) (lf 3482023))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (lf 1351139265865875468) (lf 48934106603593) (lf 8389615707)) (node (node (lf 10403094675) (lf 15436734566) (lf 10403094675) (lf 10403094675)) (lf 138001394393243) (lf 12913148743045081579550) (lf 3195149)) (node (lf 7969822190145161576584) (lf 125907571875973) (lf 9076870068535266164902) (lf 3195211)) (node (lf 15235063971) (lf 1712335) (lf 7449976913) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 14227767350) (lf 40134926016521) (lf 40134926016521)) (lf 3691405331) (lf 14564270233) (lf 14020088513050675216444)) (node (node (lf 10182981046450943836164) (lf 17047519332) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8389107741) (lf 1585318751787155488) (lf 3195163)) (node (lf 981886983952629915) (lf 1646665) (lf 15638257865) (lf 3539287)) (node (lf 15369281699) (lf 14430150867) (lf 1007715) (lf 13422878792))) (node (node (node (lf 112159850864772) (lf 17047175226) (lf 112159850864772) (lf 112159850864772)) (lf 12684927125) (lf 9224371956933029675162) (lf 1153060608667254972)) (node (lf 1237015) (lf 140200551866527) (lf 55531981545509) (lf 3309867)) (node (lf 6375596055) (lf 745551) (lf 16040943787) (lf 3391845)) (node (lf 127005338443943) (lf 102762974726246480931749908) (lf 1728691) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 3959808043) (lf 103367511405016791359471638) (lf 16577667257)) (node (node (lf 11879456909) (lf 116561655005256) (lf 11879456909) (lf 11879456909)) (lf 3825655833) (lf 139103053766813) (lf 3326211)) (node (lf 31338296188937) (lf 46734412161093) (lf 61029808136231) (lf 3195205)) (node (lf 270353) (lf 14027432133) (lf 138554371817700) (lf 3391859))) (node (node (node (lf 188423) (lf 116559507521576) (lf 188423) (lf 188423)) (lf 11879702695) (lf 48934106505241) (lf 17114833147)) (node (node (lf 12013723795) (lf 2080975) (lf 12013723795) (lf 12013723795)) (lf 9224227824150619963546) (lf 1144036915530023070) (lf 3326223)) (node (lf 32437539397651) (lf 125908377182341) (lf 57731273498697) (lf 3342667)) (node (lf 15235113123) (lf 1712209) (lf 202317522370640) (lf 10201653272))) (node (node (node (lf 79791760605864921497911300) (lf 16912449590) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466515) (lf 6241869851) (lf 141304224768237)) (node (lf 117108525670547) (lf 139100906021021) (lf 7181475939) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 99135754527523827993837576) (lf 128108474212521) (lf 3277151)) (node (lf 15369281669) (lf 14430134419) (lf 811059) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 1597519) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366039732372) (lf 6241869853) (lf 141304358887615)) (node (lf 47830836387863) (lf 4094107681) (lf 107598678058756990325784612) (lf 3408183)) (node (lf 12819095707) (lf 1679555) (lf 7315742821) (lf 3539301)) (node (lf 1384489) (lf 119311307530389) (lf 7852564565) (lf 10201096216))))) (node (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 10920940896786378440740) (lf 121510599237781) (lf 2089207)) (node (node (lf 1302663) (lf 14362894422) (lf 1302663) (lf 1302663)) (lf 34638307680295) (lf 8389369941) (lf 9445881518900173848766)) (node (lf 711652314142883974) (lf 175926021652512) (lf 130307497681061) (lf 3359035)) (node (lf 18144022470681) (lf 1794243) (lf 8389501029) (lf 3539303))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 32438747488291) (lf 8191327264458147414166) (lf 140753999036632)) (node (node (lf 14027202705) (lf 17047289928) (lf 14027202705) (lf 14027202705)) (lf 1515673) (lf 995415378645057692) (lf 3514795)) (node (lf 84628054252200188107194376) (lf 97926090784102505085681668) (lf 108203214782563297027211302) (lf 3375433)) (node (lf 1335331) (lf 15906480269) (lf 7449960551) (lf 3187075))) (node (node (node (lf 1368199) (lf 17047027752) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 14564384981) (lf 17114816731)) (node (node (lf 46730922074131) (lf 17047388244) (lf 46730922074131) (lf 46730922074131)) (lf 4094124061) (lf 6241853473) (lf 3277077)) (node (lf 10404369013426501156891) (lf 56630687899719) (lf 7047258185) (lf 3490133)) (node (lf 6778298403) (lf 663569) (lf 958563) (lf 442375))) (node (node (node (lf 7379382255801213173892) (lf 12482895930) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416606357) (lf 14832853203) (lf 141304224653501)) (node (lf 117108257235077) (lf 4228341807) (lf 15772459235) (lf 3408169)) (node (lf 8117414157133615939732) (lf 128106595131529) (lf 7449960491) (lf 3440993)) (node (lf 56628003282983) (lf 64327672045637) (lf 2023635) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 990910679573217428) (lf 17114783959)) (node (node (lf 927837191354318982) (lf 15436636262) (lf 927837191354318982) (lf 927837191354318982)) (lf 93694038668630720082395158) (lf 8389369885) (lf 3162371)) (node (lf 13745439023113) (lf 680003) (lf 130307497435301) (lf 3408193)) (node (lf 18143888220177) (lf 1679437) (lf 1024109) (lf 3408241))) (node (node (node (lf 11074117765) (lf 11274731560) (lf 11074117765) (lf 11074117765)) (lf 128654538793122) (lf 9076798001593970114710) (lf 140753059381432)) (node (node (lf 1812127763) (lf 15301640271) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550665770) (lf 1826911) (lf 3211529)) (node (lf 7969714099905612644488) (lf 125907840344261) (lf 9076870068535266394278) (lf 3490121)) (node (lf 11208532131) (lf 647239) (lf 140203773452463) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 13422362678) (lf 40133852209157) (lf 40133852209157)) (lf 1466419) (lf 14564368585) (lf 2072701)) (node (node (lf 46730922074117) (lf 17047404630) (lf 46730922074117) (lf 46730922074117)) (lf 68723570860061) (lf 12986931216839938277408) (lf 3473689)) (node (lf 120407060603027) (lf 7896134315035445444742) (lf 15638257893) (lf 3424599)) (node (lf 6778298373) (lf 6107603027) (lf 974947) (lf 1105987))) (node (node (node (lf 1946263557) (lf 125356808634426) (lf 1946263557) (lf 1946263557)) (lf 12685090981) (lf 16846151899) (lf 1153060609606910140)) (node (lf 14295474325) (lf 34638576148527) (lf 15772442787) (lf 3522857)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 16846266603) (lf 3539297)) (node (lf 56628540203047) (lf 102762089264516544363790356) (lf 2056371) (lf 16912539772)))) (node (node (node (node (lf 873787397950718084) (lf 102265050841116) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 1761367) (lf 17249001657)) (node (node (lf 5435957257) (lf 2080963) (lf 5435957257) (lf 5435957257)) (lf 93696104730989123407757334) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 31337759301641) (lf 1728707) (lf 1062975421309026468) (lf 3522881)) (node (lf 2214797329) (lf 6241755205) (lf 8389501005) (lf 3506545))) (node (node (node (lf 7231862348606289805445) (lf 109962437656616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468971) (lf 48934106603545) (lf 8389615675)) (node (node (lf 12013707411) (lf 16912449615) (lf 12013707411) (lf 12013707411)) (lf 7010609527555859234970) (lf 140202699612375) (lf 3162383)) (node (lf 7969822190145161560200) (lf 125908377247941) (lf 9076870067985174806694) (lf 3244363)) (node (lf 11476983971) (lf 1695943) (lf 7315726417) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 14362001462) (lf 40134926082057) (lf 40134926082057)) (lf 3959840787) (lf 977398781112287384) (lf 14020088513050138345532)) (node (node (lf 10268876947) (lf 138553901154406) (lf 10268876947) (lf 10268876947)) (lf 8389107741) (lf 1585317652275527712) (lf 3244315)) (node (lf 1286173) (lf 57729796874309) (lf 15638257833) (lf 3244381)) (node (lf 11342749829) (lf 14698586323) (lf 1007699) (lf 1695751))) (node (node (node (lf 647185) (lf 13422362691) (lf 647185) (lf 647185)) (lf 103366442500260) (lf 1810525) (lf 141304358985967)) (node (lf 30238247673875) (lf 105015844126878) (lf 107598678076773038304280644) (lf 3391789)) (node (lf 10805829783) (lf 876623) (lf 15772442795) (lf 3424613)) (node (lf 783718705347707014) (lf 102762974726248130400518164) (lf 1126035161941164210) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 10469629980) (lf 4630585349) (lf 4630585349)) (lf 7181033515) (lf 103367511432038939215052822) (lf 17248887001)) (node (node (lf 10805715081) (lf 117661166649416) (lf 10805715081) (lf 10805715081)) (lf 31339772715033) (lf 139103053717709) (lf 3350935)) (node (lf 84626873552489231146975240) (lf 55531042054213) (lf 108203214782563847118798918) (lf 3227973)) (node (lf 88521290514584) (lf 14832771277) (lf 130307833233612) (lf 3424627))) (node (node (node (lf 319495) (lf 117659019165736) (lf 319495) (lf 319495)) (lf 12819243183) (lf 5973385289) (lf 16980599019)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 9224218816401005428890) (lf 6376104017) (lf 3490065)) (node (lf 50031738724379) (lf 7822338331541218279556) (lf 57731273498665) (lf 3375445)) (node (lf 8338730055520019054755) (lf 663629) (lf 202317522337872) (lf 10469212167))) (node (node (node (lf 92919001325701) (lf 2080822) (lf 92919001325701) (lf 92919001325701)) (lf 12550824099) (lf 6376087635) (lf 141304224768189)) (node (lf 14295408787) (lf 16980091037) (lf 7181492323) (lf 3391779)) (node (lf 121506572230805) (lf 99135754527527676485877768) (lf 15638012073) (lf 3318163)) (node (lf 1026913085091496068) (lf 14698569875) (lf 679987) (lf 14228185172))) (node (node (node (lf 1187975) (lf 1695939) (lf 1187975) (lf 1187975)) (lf 103366442385556) (lf 68725718605909) (lf 9445881521099734106334)) (node (lf 47832447000599) (lf 1441185969646010400) (lf 107598678076771388835266596) (lf 3424567)) (node (lf 14966579355) (lf 1794253) (lf 8389501035) (lf 3359079)) (node (lf 22542605918217) (lf 121510330785989) (lf 2023543) (lf 13087473688))))) (node (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 89464347826474012186542088) (lf 119311307415701) (lf 2023655)) (node (node (lf 1433735) (lf 15301640259) (lf 1433735) (lf 1433735)) (lf 30239992635415) (lf 6241820701) (lf 9408965512754617893054)) (node (lf 963857191810515078) (lf 175925887434784) (lf 125909316706469) (lf 3391803)) (node (lf 2214846489) (lf 1925315) (lf 7315693645) (lf 3359083))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318601250) (lf 9076798002144061571222) (lf 140753999036600)) (node (node (lf 1204243) (lf 14227767375) (lf 1204243) (lf 1204243)) (lf 12416524441) (lf 1135028616763703452) (lf 3547567)) (node (lf 119307280490633) (lf 97926681079912863791333380) (lf 128108608643271) (lf 3408201)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 7449960495) (lf 3219847))) (node (node (node (lf 1630343) (lf 12482723894) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 119311441764505) (lf 17114816699)) (node (node (lf 46731190509587) (lf 125358687682646) (lf 46731190509587) (lf 46731190509587)) (lf 8389107771) (lf 6241787937) (lf 3375385)) (node (lf 10404369013426501148690) (lf 98530627489893313900199942) (lf 7047258153) (lf 3539285)) (node (lf 2751766533) (lf 114912791199888) (lf 958547) (lf 1105974))) (node (node (node (lf 7379454313395251101828) (lf 13893058618) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685041829) (lf 16846135515) (lf 141304224522429)) (node (lf 14295441557) (lf 4228341791) (lf 15369789603) (lf 3424553)) (node (lf 8117414157133615939724) (lf 8560262142083443769540) (lf 109412288176133265261609002) (lf 3473761)) (node (lf 56628540153895) (lf 51132995510293) (lf 2023603) (lf 15435874311)))) (node (node (node (node (lf 1335443) (lf 17046896664) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 972894631594852500) (lf 16577781975)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 93696104730989123407855654) (lf 51132995575837) (lf 3187075)) (node (lf 31337759301653) (lf 811075) (lf 1062977070778040516) (lf 3440961)) (node (lf 2214830105) (lf 5436448837) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 11074183301) (lf 102265856147496) (lf 11074183301) (lf 11074183301)) (lf 1351139265865924644) (lf 1777753) (lf 2056315)) (node (node (lf 82814444134824463330082835) (lf 15302516836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 94905178124558541550665754) (lf 6376087639) (lf 3326217)) (node (lf 7969822190145161576596) (lf 125908377215173) (lf 8781695141208057757862) (lf 3539273)) (node (lf 11476967587) (lf 778319) (lf 1076488969238724782) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 647222) (lf 22541666230281) (lf 22541666230281)) (lf 3959873587) (lf 119311307448473) (lf 14020088513050675347548)) (node (node (lf 46731190509573) (lf 126459138850916) (lf 46731190509573) (lf 46731190509573)) (lf 499741) (lf 1585318752055656480) (lf 3490073)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 128108608659657) (lf 3473751)) (node (lf 11342749859) (lf 5704933395) (lf 974931) (lf 1597575))) (node (node (node (lf 9887797112474236461060) (lf 126456320278586) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12685090965) (lf 14967070875) (lf 1153060609606779068)) (node (lf 14295408773) (lf 34638576148511) (lf 8634112179769926238370) (lf 3162411)) (node (lf 4228128799) (lf 8560262142083443753096) (lf 15906726059) (lf 3309923)) (node (lf 88859811120685952352403462) (lf 102762974726248130400632852) (lf 1859795) (lf 2080775)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 103367511432038939215151174) (lf 16577798361)) (node (node (lf 10035389081661512712200) (lf 13422420040) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1515577) (lf 139103053766869) (lf 3260675)) (node (lf 31338296188949) (lf 1859779) (lf 1062977070777794724) (lf 3547567)) (node (lf 2214797329) (lf 7315497029) (lf 139104127639781) (lf 3539313))) (node (node (node (lf 1105927) (lf 11274936360) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 5973401673) (lf 8255266875)) (node (node (lf 14161191059) (lf 16913129596) (lf 14161191059) (lf 14161191059)) (lf 9224227824150620029098) (lf 140202699579551) (lf 3211535)) (node (lf 1269787) (lf 117111747289221) (lf 1908841) (lf 3260747)) (node (lf 12013854883) (lf 1827023) (lf 1657385143260479568) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 15301640246) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532083) (lf 1794139) (lf 114852565098911132447113276)) (node (node (lf 117108257235091) (lf 17047535718) (lf 117108257235091) (lf 117108257235091)) (lf 12685107357) (lf 1859683) (lf 3391773)) (node (lf 15944730714125) (lf 44535120437257) (lf 15638241481) (lf 3211615)) (node (lf 15369314469) (lf 14295916691) (lf 1007667) (lf 1105999))) (node (node (node (lf 647199) (lf 13423370312) (lf 647199) (lf 647199)) (lf 103366442500244) (lf 6241869909) (lf 141304358985951)) (node (lf 47830433718291) (lf 4228358201) (lf 107598678076773038304280612) (lf 3522861)) (node (lf 12819112095) (lf 12175328519692063703106) (lf 9224444023324234498218) (lf 3457381)) (node (lf 1035920284480454790) (lf 121510599237843) (lf 8389566565) (lf 10200989720)))) (node (node (node (node (lf 2483134469) (lf 13892812828) (lf 2483134469) (lf 2483134469)) (lf 3959775267) (lf 119311441748167) (lf 17248886969)) (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (lf 3825541145) (lf 121510330736797) (lf 3416479)) (node (lf 84628054252200188107210772) (lf 46734143692805) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 88521290514576) (lf 14832738501) (lf 138554371817676) (lf 3539315))) (node (node (node (lf 581639) (lf 125355600674856) (lf 581639) (lf 581639)) (lf 11745452199) (lf 5973385241) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 125358553464916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227823600260169882) (lf 6376103969) (lf 3358995)) (node (lf 50029859659795) (lf 8412634141899923931268) (lf 7047274569) (lf 3391829)) (node (lf 1351717) (lf 663625) (lf 202317388120144) (lf 10470088732))) (node (node (node (lf 110512261111941) (lf 12482797626) (lf 110512261111941) (lf 110512261111941)) (lf 12550824083) (lf 6376087579) (lf 139105067180221)) (node (lf 10537345173) (lf 138551150198940) (lf 6913024035) (lf 3424547)) (node (lf 121508719730843) (lf 99135754527527676485861384) (lf 1049465172316979368) (lf 3342687)) (node (lf 1368103) (lf 8043744303020015894674) (lf 111830139851395718072385586) (lf 14362001415))) (node (node (node (lf 1302673) (lf 14227767363) (lf 1302673) (lf 1302673)) (lf 34638441930803) (lf 51133398294557) (lf 9445881521099734106302)) (node (lf 47832446984211) (lf 175926021685304) (lf 107598678076773038304034852) (lf 3473719)) (node (lf 14966579351) (lf 1925325) (lf 893035) (lf 3408231)) (node (lf 57728185999399) (lf 121510330785941) (lf 7986798679) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def p2487440 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0x133a46dc32f0815 0x135246ec47b095e 0xa4246fc3bd0916 0x12c417584190bba) (w 0x16a428f48e18202 0x128c1c548e383da 0x171c1fa48e58936 0x10e420d43ed87da)) (q (w 0x521fac60301fa 0x9d413b81d501aa 0xc741f548e78542 0x23a6431886d10d2) (w 0x23ae0e781d50029 0x23b632186450715 0x1942477c6f90521 0x1e8439a48f18c6a))) (q (q (w 0x23ce00083770d26 0x23d603f808105e9 0x1c3447bc7ad0e7d 0x125c24e838a91f3) (w 0x1c56353871491f7 0x1dda47ec3d90859 0x1a5434948ff8f26 0x1ada34ac0010d27)) (q (w 0x403d86910f4e 0x1b409d81391203 0x1c3a481c15b02b2 0x6cc27749058f46) (w 0x1400781dc920f 0x242e3db86f89213 0xbf4147890d8e16 0x243e300829903ce)))) (q (q (q (w 0x1dc4488c7b70ef9 0x245615186269227 0x206a48bc2e310c5 0x1144314491991ca) (w 0x24763d687aa9237 0xc04329891f8e1a 0x248e3d6870c9243 0x1d12490c1991241)) (q (w 0x112c44e49258d4a 0x23e647c83ee924f 0x10b2494c31907e1 0x1234267492b87a6) (w 0x1ec34e86ba925b 0x9ea35dc7230d3b 0x1e94355492f81da 0x24c603d805b0d6a))) (q (q (w 0x194a499c7990bbd 0x1edc3d449358922 0x177c3298799126f 0x24ee3d686c89273) (w 0x227249ec3d30845 0x24ae07980fd1256 0x147a49fc1990609 0x1c2c49f494183ce)) (q (w 0x19b249fc6f90d52 0x25024a1c2c10af2 0x24fa4a0c5c50b82 0x246249fc68105c2) (w 0x984092866f0196 0x107c35085f50d96 0xc1445185310e1e 0x6642fc85ab09c6))))) (q (q (q (q (w 0x80444d88a1113e 0x10bc22285410a8e 0x24543138625106a 0x77c44c88770a6e) (w 0x15e413185109233 0x1e4420f85b90bea 0x1c4427186a30a62 0x6642fd8305113e)) (q (w 0x189c31284451136 0x25162fd889a883f 0x1534294889f1256 0x168c0f388a1083e) (w 0x107e07e889d03be 0x18a444f84451289 0x20d415189150ab2 0x3f444e8919083e))) (q (q (w 0x19f449f8291051e 0x17242e0868105c2 0x14a61ea85f4883f 0xe2c48cc3350a1d) (w 0x1e8c37e492b8cb6 0x25162508670927f 0x17a431e863f1255 0x74c0ed80149257)) (q (w 0x25260c78306928f 0x2e60bc80b90209 0x14b20bcc6891149 0x17d24a5c4e30aa2) (w 0x374475494d8c82 0x22724a7c27504ee 0xa7c182495181fa 0x9d405b894692a7)))) (q (q (q (w 0x251a4aac5f304ee 0x255e13b827d04b6 0x25662438193099d 0x1c0a4adc5590a21) (w 0x245c426495d8d4e 0x197413a491784ae 0x2586332827492bf 0x258e12d80dd04ed)) (q (w 0x3bc289861d081d 0x96c12c80150676 0xe2a4b2c5f10be6 0x102c2b683a308ce) (w 0x123432a456d8bea 0xc1c386869f0f56 0x20d42e1818f053e 0x228c2fb889f0ab2))) (q (q (w 0x24743c6496782f2 0x25ae33b85f492d3 0x9d4160858d12cd 0x3b440d80e70ffe) (w 0x226c3e9896504f2 0x17dc44f88770bf2 0x22924b3c1791146 0x101c315896d8c0a)) (q (w 0x5427389670a26 0x259413c80dd01de 0x17dc44f85f91136 0x21dc3e981791146) (w 0x9ec076881a92cf 0x25aa4b7c2c105a6 0x22841e9842709c6 0x3cc07e81e7113a)))))) (q (q (q (q (q (w 0x17242e08291051e 0x1be442686150c42 0x20d4183870b0d52 0x25944b782970546) (w 0x21dc3e985f7113e 0x22940cc85f91136 0x228c4b382a50ffe 0x15a4295496b82f2)) (q (w 0xf4c1ea834d0716 0x144428985f50742 0x1f4c44c887709c6 0x25ce1e9842892e3) (w 0xa4c07980fd113a 0x25c41a788a103ce 0x25ac17188630c8e 0xc1c38586a90df2))) (q (q (w 0x21344b788a50332 0xa9415187ff106a 0xa5c30f86210c2a 0x226443b896512ce) (w 0x227c2e485c10fa6 0x228c2fc889b0bee 0x1c34183496582f2 0x1eac14f81990d3e)) (q (w 0x11d422886550ffe 0x3742e18411081e 0x21dc3e9894707ae 0x20d416885f91136) (w 0x227c4b2858d03ae 0x259e0bc88a30bee 0x141c19a88ed0be9 0xf5c12d889912ce)))) (q (q (q (w 0x17dc44f8965128e 0x17e444d88770fa6 0x1d8a0bcc1791146 0x259e3d589658f5a) (w 0xa944b5c4510c55 0x25de285840e92eb 0x1dac3b449798c3a 0x133c4bdc7130ed3)) (q (w 0x25b40bc88a492fb 0x25fe48f830682f3 0x11d42c681990caa 0x142c3ff8411053e) (w 0x5e42e186271236 0x20d44b685f7113e 0xf5c2fb889f03ae 0xb0412d80dd04f2))) (q (q (w 0x1534313498192c6 0x19842fa49838c0e 0x189c28585030822 0x14342f0866a930b) (w 0x22924c3c411130a 0xe8433589898c76 0x21dc2088987067e 0x96c13c800502f2)) (q (w 0xf5c4c088a312c6 0x1ac481498781ba 0x8cc10f821b02ae 0x1b5c37a82af055a) (w 0x1c34354869f0e0a 0x17242e183030e16 0xb8433f88a482af 0x227c2b8858902ae))))) (q (q (q (q (w 0x21d43e889850bea 0x6fc1608179112e 0xb64431825b04f2 0xf5c16e881b0326) (w 0x226447d847501ba 0x261c4b1866110ee 0x55e4b689811146 0x260609b80f3017d)) (q (w 0x1a024c2c9770c59 0xb8c25688630c8e 0xa4420c88a505c2 0x1c2c35486f90e92) (w 0x17242e385c1060e 0x19ba4c3c0fd02f2 0x206c320898b8942 0xb0c16788a310c6))) (q (q (w 0x18924c6c17905a2 0x261c44e497792ee 0x25dc4c3c42f088a 0x26340cc896d02f2) (w 0x1ffc14b83d701ba 0x55c136884d054a 0xa8c007800503ba 0x2604157497782ae)) (q (w 0x1be438289818522 0xb8c17e870b0d52 0xb6440d88630326 0x17242e185c105ba) (w 0x55c426829707ae 0x96c4bb827b0582 0xb8c4c0498f81ba 0x1be42e485c30b82)))) (q (q (q (w 0xacc05f49818e0a 0x3cc303854d12e2 0x170448782911142 0x260443186f90b92) (w 0x2272159c3d70582 0x14dc07e8625088a 0x22840f389410526 0x19fc2fa85a309c6)) (q (w 0xb8445286050c8e 0x1df44c088630566 0x5e42e485c10df2 0xc1a159c2c107ae) (w 0xb0415986a90e16 0x228c0cc85f7113e 0x21344bb827b131e 0xa9415187ff106a))) (q (q (w 0x96c06e8157052e 0x1bf448282fc82af 0x2274159c0fd0522 0x1bf62e485c107a6) (w 0x25c62f783f90a25 0x1ffc160861b130d 0xc642074977854a 0x162444e84f907a6)) (q (w 0xa4444f80fd0392 0x1be43b985370a9a 0x181c354869f0c4a 0xbf4450870b0e1a) (w 0x17242e285c1121e 0x1c54183498182f2 0x22844a08785130f 0x17dc29b889f0a9a))))))) (q (q (q (q (q (q (w 0x19fc45186250b46 0x229416c86050c8e 0x260417082e310c6 0xa8c3ff883512ee) (w 0xb040bc8279054a 0x1ffc4a8829092ef 0x18a448d86f9088a 0x228438586070d52)) (q (w 0x218c171890f05fa 0x227c2fb88a305b2 0x23ac4a3826d106a 0x17043e9887712ee) (w 0xb040ab81790b92 0xb740c9881a92a3 0x251c44f85f71146 0x25de0ab87d310ee))) (q (q (w 0x9e415281990ffd 0xaca4a8c95112ee 0x11143ff889d0332 0x98448b86291236) (w 0x17242e089510bce 0x9e2159c2c102f2 0x23ac48d89518bce 0xa6414d88350ffe)) (q (w 0x1f4c43b82b3052e 0xace426815702f2 0x1cca4bbc3890951 0x1ec1bb86b70f4e) (w 0x26462d485a5131f 0x133c2dc83c50962 0x1e3446e84d511be 0x19543d5869f0ec6)))) (q (q (q (w 0x139c45085150af2 0x17dc246889f1306 0x170c44b88750fa2 0x1eae29b82c102f2) (w 0x139c2fa865f0a29 0x1be43db86c691bf 0xa444cac11f1327 0xb8c07e829b132f)) (q (w 0x228c16c8863109a 0x101c44e81910f56 0x189c314842f088a 0x3040bc85c90b82) (w 0x39c3ff827304de 0x3bc00a80ed1036 0x21dc0ab87d30566 0x1eae3db878a8567))) (q (q (w 0x218a159c96d0565 0xa442fa82e30c8e 0x1aa413a86f90366 0x47c00a86c704b2) (w 0x21dc06080ef07f6 0xa6c2e485c10fa6 0x1a9c3a94999885e 0xa4425687030832)) (q (w 0x9dc2f68917083e 0x18a421781991332 0x170414d88a50c0a 0x3f40bc85c90b8e) (w 0x1c0e0ab82b3109a 0x5e420289890cdd 0x182422286289333 0x39c2f382769337))))) (q (q (q (q (w 0x227438187ff1236 0x1c0e15981791336 0x251c1cf8033067d 0x21dc13d840d081e) (w 0x23b4452499d8fa6 0x227c27383350bea 0x267e44c88770bee 0x18f431f83a10715)) (q (w 0x267c451866f0ce6 0x5e444c88770816 0x26860be8150933f 0x218c45282b9083e) (w 0x25bc37e82e105c6 0x17ac1ea866f1146 0xa5c1598179133e 0x994138896d109a))) (q (q (w 0x55c3e980ef002a 0x3b440d818f10ee 0x1bf638182a50ffe 0x15b6273856d0a29) (w 0x23ec31e84ed0be9 0x15b444f85f71146 0x226437e83ff0812 0x1c0c132827112da)) (q (w 0x55c3e980ef002a 0x139c28943ff90ee 0x228c2fb889f0813 0xffc31184071332) (w 0x21dc13880ef002a 0x1c0c15981570fa6 0x13b648586e287ff 0x79c29e82050526)))) (q (q (q (w 0x6b444f85311142 0x9ec0df89470366 0x17043e9887704b2 0x14c4450456d8b92) (w 0x23ea37ec1df03ce 0x17a4337866d0ad6 0x229431d841e92df 0x1a943a88419095a)) (q (w 0x25bc37e82930e02 0x171c2e0889910ee 0x1a9607e81790b92 0xcec13d85f10a25) (w 0x228c2fb889f128e 0x3f42b680150d4a 0x188c222889d069a 0x1f4c44c8877085e))) (q (q (w 0x1ffc14b82b302ae 0x21341518835054a 0x15b61ff896d0e06 0xb8417182b710c5) (w 0x206c4c6818f1302 0x19b447d84a10ade 0x227c2fb88a30cde 0x9ec4ce89470bd6)) (q (w 0x5e43e9889910ee 0x1ffc14b82b302ae 0x21341518835054a 0x55e2b683ff0e06) (w 0x245c0cc898d1301 0x21341ff856d02ae 0xa9415187ff106a 0x55e1598703052e)))))) (q (q (q (q (q (w 0x22841618199121d 0x1ffc41a854d05c6 0xa8c312884d10c6 0x9f42f38257054a) (w 0x227c0bc85c904f6 0xace0ab889b0bf6 0x19b4284896d0c49 0x227c2fc88a302f2)) (q (w 0x228c15989890bf6 0xace0ab889b0bf2 0x14541ffc39f0ce5 0x18a41c582710b32) (w 0x17842f4863d0c7e 0x99428085f48adb 0x11944b686290c4a 0x19bc2cb83a30716))) (q (q (w 0x17e4451856d0cda 0x227c15988771132 0x5e40ab889b0bf6 0x251c06a845484cb) (w 0x182430d827704ea 0x227c3e988770bce 0x9940ab889b0bf6 0x3cc4ca82928567)) (q (w 0x64414e842d0a03 0x79c07187ff08aa 0x96c12c884d002a 0xe2c13a881b08c6) (w 0x165c1d1850911ca 0x170444c866f0cda 0x17e445181790b92 0x17ec44f8955085e)))) (q (q (q (w 0x30443b87d31136 0x226c2fc88a31312 0x22842ac883512ae 0x21dc4c18627069e) (w 0x227c0bc87d31132 0x9940ab889b0bf6 0x107c452456d8566 0x165c1d1838b08c6)) (q (w 0x226443b866f0cda 0xe7c287441f82f2 0x18fc1c585990ce6 0x213420f85e90c7a) (w 0xa5c15286230ffe 0x21dc13282b30ada 0x17e445181791132 0x55c44d85fb113e))) (q (q (w 0x3f41ec889c84cb 0x197c148838b0bea 0x144437c83a10b2e 0x1c2c27186a90a26) (w 0xb8c48782fd1142 0x1ffc41a884d031e 0xa8c130826d0c46 0x226443b8297054a)) (q (w 0x17ec44f85c90b82 0x218c16e881b0582 0x17e4451826505b2 0x243a159c1571136) (w 0x64c426841f85c6 0xb7440d82c10b92 0x228c13282d910c6 0x20d44c188a10bf2))))) (q (q (q (q (w 0x5e415986270ab2 0x55c44d85fb113e 0x1664018833c8567 0x75c28882790a26) (w 0x2284426841f106a 0x179c303861b0c2e 0x21dc0c982b30bc6 0xb042fd889f0b92)) (q (w 0xb6443182dd1036 0x226c2fc88a304ca 0x156431642b382ae 0x1534312456d8546) (w 0x1c2c17f46a58c0e 0xa3c37ec6f90d52 0x1704171829903ce 0xb6443182c10b92))) (q (q (w 0x228c132856d106a 0xacc35288a10bf2 0x55c44d85fb113e 0x8420abc84d02f2) (w 0x5e62ad82a103ae 0x99643087cb0029 0x2fa159c7a30ee9 0x22a4046470387ae)) (q (w 0x17ec2ef49178fba 0x220400a49558796 0x248e49186d69103 0x1bc24abc5f10a21) (w 0x155c31546f18f4e 0x25964b2873e92db 0x35413b496f89aa 0x1eb437a498184b6)))) (q (q (q (w 0x1b4a4c6c70d1313 0x3544a346d38f4e 0xfc24cac27504ee 0x18f447d49998796) (w 0x1d924cec66d0ce6 0xe6c1a0499f8d42 0x10321cdc36d06d6 0x96413a49a387aa)) (q (w 0x269e0e78274934b 0x1dca473c2a111ce 0x26ae3c689a98f5a 0x1b6a4d6c5bf09fe) (w 0xed41b646db8d4e 0x259426649af8766 0x26ce3b587b29363 0x26d63bb87930e85))) (q (q (w 0xc4c1b549b787de 0xcac1e349b98622 0x144a4ddc36d06d6 0x1e4c3d849bd865e) (w 0x26ee4dd839a937f 0x2706303860906a1 0x13ea4e1c5d50ca5 0xb8415f49139226)) (q (w 0x271e1eb840e938b 0x27261a5860f0851 0xdac1b6832d078d 0x18ec33549cb935e) (w 0xe841cf866a939b 0x1b5e3d686d6939f 0x18b24e8c4e30a1d 0x38409849d388a6)))))))) (q (q (q (q (q (q (q (w 0x1814344862493ab 0x275622889d493af 0x13523bec7ab0ef9 0x6b410a47ab890a) (w 0x18fc1c549d98426 0x36447549db8c7a 0xa8c4eec27704ea 0x27862f7840c93bf)) (q (w 0x2362096c0e10259 0x10324f1c6410c8e 0xae24f2c4a107a6 0x2324f1c2e113c6) (w 0x9e24f3c2f105e6 0xb0c43849e983ae 0x27b6344866e93d7 0xdda4eec2dd13b9))) (q (q (w 0x26ac2df47338e66 0x27c6273851093df 0x194a4f9c32f0a1d 0x5d40cf49f58bae) (w 0x1d063d1874093ef 0x247c18149f98f5e 0x18d4171865313f7 0x27fe2f0862a93fb)) (q (w 0x12ea500c3cb0831 0x68a501c17d08de 0x14c20cec19d00fe 0x68e1a589c90bde) (w 0xdda502c3c50b7d 0x102a503c68f0e62 0x103a504c8fb0656 0x242c3d440e581ca)))) (q (q (q (w 0x24de49b87049417 0x28360ec833b0a25 0x18f431f83350715 0x153c2894a0f8816) (w 0x1042508c4e3065e 0x17ac5074a1387aa 0x28560ec8210941f 0x11a40a84a178ab2)) (q (w 0x1edc3a44a198166 0x284e24b8a128e93 0x286e0cc897f0ca1 0x287629e81e70409) (w 0x287e27b85d30ca1 0x288601d803d0525 0xb8c328891f05fd 0x3f44664a238c6a))) (q (q (w 0x18944078609144b 0x79c4228559054e 0x235c14b8291051e 0x16345114a278d4a) (w 0x18040f3828e9453 0x181c2a981a29457 0xd2c2a78530945b 0xd72517c4e30c1e)) (q (w 0xcf2518c54b077e 0x144428983a10056 0x28ce50681d90422 0xbfc51ac2e310b9) (w 0x168c1a18534946f 0x1b2a51cc5bd06b2 0x28f617e8a3b920a 0x1b3a51fc3330a25))))) (q (q (q (q (w 0x3cc4e446cf8ed6 0x28ac08f8a4191ae 0x1aa435086f90d96 0x10fc182870b0e1e) (w 0x188442e824f05c6 0xa5c32088730bd6 0x18f445d88e50ce6 0x1a6439b4a43912a)) (q (w 0xb0c17f469986ee 0x29160e3820a8e6f 0x37c523c199101d 0x292e19a85149493) (w 0x276c31e85eb1411 0x282631d88951176 0x1442526c50f11a5 0xc745264a4f8aa2))) (q (q (w 0x16c2526c5e90632 0xd0c298852b048e 0x17a42f08a4d06b2 0x293631d88bb0c7a) (w 0x29462f4855b0a21 0x1104529c0550249 0x295e2ab862494ab 0x18a2529c19114a5)) (q (w 0xc741f64a598896 0x17641f84a5b887a 0x162427b4a5d89f6 0x136446b4a5f89b2) (w 0x298e2438a5a94c3 0x47a532c44b0c55 0x13fa533c43f0332 0x13da534c31d0a8a)))) (q (q (q (w 0x298629b855314c2 0x1574535c4530c55 0xfac25e841694db 0x1cf43a58a6f86b2) (w 0x1e6c354869f0e4a 0xc7426c89550f32 0x1e662ff83450796 0x203c4ef80551089)) (q (w 0x121c225835f1056 0xfb41e588cd077e 0x1a8c393874307e2 0x13fc3b987770d3e) (w 0x17ec3f888950af2 0x13fa4aac42f063a 0x14dc18e85fb0b12 0x29c626c84f493bf))) (q (q (w 0x21142aa88d70b12 0x17ec31d89df0392 0x20aa4efc537063a 0x11d4339848705ba) (w 0xfaa539c42f07da 0x112c46684870796 0xb7441580cb101e 0x1d0c53980c104ee)) (q (w 0x17b44ef87770d46 0x10bc18e85fb0c76 0x25524efc5e10c52 0x9dc13a80c1037e) (w 0x178431489df0cbe 0x197e29b863b0bda 0x13fc4efc9a90dc9 0x29ce2bc81c90416)))))) (q (q (q (q (q (w 0x49449dc93b0e7d 0x11d40cc8a5b14eb 0x49253bc4410ce6 0xb74415818f147a) (w 0x1542208a770582 0x239416e867294f3 0x29cc53c80cb1056 0x203c42282e300aa)) (q (w 0xa5c15282a310ba 0x1904439863d0cbe 0xc742fd88951176 0x1b3232fc63b0a6e) (w 0x494539c6e90f26 0x29e614f80550416 0x2174466824f0f31 0x2c446b834f0852))) (q (q (w 0x17ac2f088eb0aaa 0x22ec3f888950c5e 0x10f429b85fb06a6 0x23ae0cc8a788f33) (w 0x121c4b7c96f14b5 0x203c06f882b0326 0x10f43cc884511d6 0x9d406081bf077e)) (q (w 0x197430e861f04ee 0x18ec43985ed0cbe 0x297232fc5370c82 0x1cfe2fd873f0ee6) (w 0xdda3ccc18f0601 0xb143cc47358e6a 0x121c4ee882a8f33 0x1d0c14f83ed108a)))) (q (q (q (w 0x1ddc22586a3101e 0x13641a284fb119a 0x1c9c526835911ae 0x6fc1df873f0d3e) (w 0x18ac32d865d04ea 0x17b42f082970c4e 0xc742fd87f1112a 0x135252ec63b0cbe)) (q (w 0x63c2438a7b877e 0x2774473882b101e 0x1fc444a85ed0546 0x146c46b48e78c76) (w 0x8142de8a4d06b2 0x197c18e865b077e 0x15453b4a4d8c76 0x18941528955101e))) (q (q (w 0x239c4228a4d0c4e 0x18ec32f85ed0bc2 0x1d8c39386e514ba 0xc7439f869f0f1a) (w 0x203c02a820a91cf 0x189c48a82a5108a 0x1a7c37288e70cba 0x197c18e85e10e7e)) (q (w 0x1ca239fca5d0c76 0x6641af8305120a 0x72439f48e7877e 0xa8c4af891492ab) (w 0x1cfc0df8955108a 0x18ec32f85ed0bc2 0x255632e82768e7f 0x17b42f082a3122a))))) (q (q (q (q (w 0x17844aa862692bf 0x241437349558bda 0x6641058305120b 0x20ac16e827b037e) (w 0x203c17180550196 0x255414b82a510ba 0x17b4060895f108a 0x18ec32f864110e6)) (q (w 0x197c21e873e8cbf 0x9b41ff465f8a8a 0x1784288850f0c4e 0x8221ffc5990bd2) (w 0x154513873f89da 0x93c17181e70c02 0xa94311885d101e 0x15644228537052e))) (q (q (w 0x28aa513c54d11ae 0x93c17181e70e7e 0x14dc02a885d0e7f 0x1904439854d11ae) (w 0x276c1ff8559108a 0x197c46988951176 0x25ec26a4a4d8c76 0x64c243830714bb)) (q (w 0x265416082dd1056 0x17b4526880f077e 0x289c314842f0fe2 0xffc2f0864110e6) (w 0x234c44a88bb13b6 0x2652513c63b0cbe 0xa6442e49958bda 0xffc2ac8845144e)))) (q (q (q (w 0x234c44a88bb13b6 0x294a1ffc63b0cbe 0x23ac4074a278196 0x17b413b89950182) (w 0x29362a587f1112a 0x82a53bc7a30dcd 0x15417f8a7d920a 0xa9442e880f05c6)) (q (w 0x152c0df82c3149a 0x144430f8274949b 0x211253fc5ed0bd2 0x10f453f81d7149a) (w 0x234c2cc864110e6 0x225445d89db0cbe 0x29361ff865d0c76 0x75c407829f1089))) (q (q (w 0x293414b8275132a 0x197c46983ff0cba 0x18ec3f888950bda 0x16640eb8a5087ff) (w 0x1d1c38a83028cbf 0x64c1e583ef146a 0x112416288cd090e 0x18ac060882b085e)) (q (w 0xa8c2ae895f13ba 0x178432f88d30bf6 0x190443987f10bda 0x229444a88bb13b6) (w 0xc1a32fc63b07fe 0x77247cc48711f2 0x197c007802f09e2 0x27762ab850e92bf))))))) (q (q (q (q (q (q (w 0x257c4698599065a 0x225445d89db0bd2 0x257e31d83ff114a 0x121c21889b714c1) (w 0x17ec22989ff0b12 0x257c4a380f111a6 0x1fc40608271005e 0xffc45283e1112a)) (q (w 0x23341e5882b037e 0x10d44cb40f18c76 0x180c07e818f0196 0x2174407824f05c6) (w 0x9dc4afc297054a 0x20ac2f688cd01e2 0x3c631d864110e6 0x235c4cbc24f083d))) (q (q (w 0x14dc5028902936f 0x1e3436c830305ca 0x1dd434f86a10e1a 0x6942c48a610ee6) (w 0x35446980150bf6 0x26544ff80c1005e 0x22e42f682a504ee 0x1fc444987ef112a)) (q (w 0xb140df83ff114a 0x64c243864110e6 0x1b9c50e47758c76 0x1a8c37449958d42) (w 0x28ac5208a668dd3 0x1aa435086f90d96 0xb8c3cc870b0e1e 0xa7c065885d049e)))) (q (q (q (w 0x3c42248775101e 0x21141ff88a50bd6 0x1904439882b0cbe 0x178431340f18c76) (w 0x1a7c3b98a608eeb 0x234c38685fb0b12 0x18a24ffc557060e 0x178414f880f08a6)) (q (w 0x29360c989fe9483 0x29040c989ff0ee9 0xb14078865d04da 0x229432088731056) (w 0x18ec32f884507fe 0x50405740f1837e 0x40f7837701ea 0x1a3c34686e10e62))) (q (q (w 0x176c26c806f0d62 0x88c04880210bb2 0x13fc10582050436 0x1b9c117823309ee) (w 0x1a8435f86f50ee6 0x1c3438786a90d3e 0x5062c485470e16 0x37c407829f05fd)) (q (w 0x211416e85ed04ee 0x28d40a0863b0cbe 0x69414f85fb0586 0x251c00a880f11a6) (w 0x30406c80df01d2 0x1fbc45c85ed04ee 0x190443987f11126 0x225445d89db071a))))) (q (q (q (q (w 0x6fc31d865f108a 0x7be07882dd02aa 0x168c530852d11ad 0x162427b85b909b2) (w 0x17a42f085fb0a8e 0x197c42283ff114a 0x1a7c3b981bf0c76 0x1c4435187910e1a)) (q (w 0x19cc30f850e8d1f 0x1a3c4698599065a 0xffc45289db0bd2 0x225431e88bb11ca) (w 0x7bc07882dd0c76 0x14ac1a588cc81e3 0x93c14782470c06 0x14dc42e81f703ea))) (q (q (w 0x3c40ef81ad040a 0x21cc3f885e90bc2 0x21141ff88a50c82 0xa5c0df863b0cbe) (w 0x1c2c35486f903de 0x28d438786a10dce 0x3c631d864110e6 0x18ec3208a3710e5)) (q (w 0xb0c07881ef052e 0x3c631d864110e6 0x9ec31d8a490609 0x21720f7c5ed01e2) (w 0x154c31241f7936e 0x265c22488d70d1f 0x17844af885d119a 0x155c0e488d28d3f)))) (q (q (q (w 0x1dd45208a4d0dc3 0x197441581930d3e 0x190443982c105ba 0x197c42283ff114a) (w 0x24fc515465d8c76 0xc1c46b869f8e1e 0x28b446b46f58aa6 0xa4451581df01e6)) (q (w 0x23e437c85cf051e 0x234c38585fb0d52 0x189432d8a7f0602 0x2334224843f0dea) (w 0x1784162895f031e 0x197c42283ff114a 0x203c13d80c1052e 0x2174171824f054a))) (q (q (w 0x17b4078865d04ea 0x1bd6320863b10e6 0x1aa430180fd11dd 0x7bc521870b119a) (w 0xffc452865b1492 0x30414b865f108a 0xb8c12782a5101e 0x1904439827510ba)) (q (w 0x197413d86f51056 0x7be31d85ed01e2 0xb0c0e4814105fd 0x19cc2cc88d30bf6) (w 0x3a400a81a503de 0x1bd441588e501b2 0x30442e880f05c6 0x9d413d8297054a)))))) (q (q (q (q (q (w 0x197c42280f10cba 0x1fbc45c863d0bda 0x190443987f11126 0x225445d89db071a) (w 0x3b441540f18c76 0x26741d08411031e 0x231447d89db0bd6 0x22ec31e889501e2)) (q (w 0x63c41541418c76 0x50631d814105ba 0x17ac20581290821 0xe8416e899c8253) (w 0x276c31e88fb0252 0x225445d80f1118a 0x64c41541298c76 0x18ec0a0880f0252))) (q (q (w 0x7be07682768253 0x203c2f081291235 0x18ec07888c50282 0x39c228840c8253) (w 0x231447d85eb0283 0x22ec31e889501e2 0xa9c48d43ff8c76 0x19762f089148cb7)) (q (w 0x152446985991231 0x1134452865d108a 0x17a42f085370c4a 0x231444a88bb13b6) (w 0x82a32fc63b01e2 0xa7c52981c914e6 0x1aa602a82dd1056 0x1aa446982730a29)))) (q (q (q (w 0x10bc22680c1114a 0x17ac2f4840b0822 0xffc407863d11f6 0x3c4462899d0cbe) (w 0x1aa631d88951176 0x1a843878a3505f9 0xa7c0e4820b0dce 0xcd445288d300aa)) (q (w 0x267416086a90656 0x22ec4ed864110e6 0x4a407888c5112a 0x197c31d83ff101e) (w 0x30453c88a48d43 0x10440e4842f089a 0x16641d088d30816 0x23ec4ed85eb0d42))) (q (q (w 0x18f444a80f1118a 0xffc40781291176 0x1ea1ffc65f0c76 0x28d418146a18d6e) (w 0x16fc3c886a30e22 0xa8c4a782c10b12 0x156445288d3077e 0xffc422865d0aba)) (q (w 0x1fc444a85ed0cbe 0x3c4462864110e6 0x1b42094c1290c76 0x187450743ff8d4e) (w 0x3c446288fb1256 0x18ec45d863d112a 0x1e8c365465d8252 0x17dc2c286508cbf))))) (q (q (q (q (w 0x1a9e2218a528d47 0x193c354c9bf0eed 0x1b2e35484f48d6f 0x234a368c5590a25) (w 0x180c14846e78b0a 0x25a42df46f581fa 0x1b9a3b9c6510e63 0x27e41f746e78ab2)) (q (w 0x1dde3a486e28eeb 0x288a472c31d14e1 0x3d448048ef858e 0x17541f748fb81f2) (w 0x24ae48686f49233 0x24fe171824f05fa 0x12141f749478536 0x137c479494f8bf2))) (q (q (w 0x1841b5495f89ba 0x9d24cbc4530aba 0x13d24cec5e705ae 0x10cc18e83f1136a) (w 0x1d9426a49b78796 0x9e42f9840e937f 0x23c616388f093b7 0x27fe20785f304f5)) (q (w 0xa4a507c4a10819 0x7da37cc7b70df2 0x277c27b41f78c0e 0x288e26c853d143a) (w 0x28d60918a3b060d 0x18aa51bc68b0c51 0x17244fa4a418546 0x290e1e9840e93eb)))) (q (q (q (w 0x194a39dc73b06ed 0x293631a8a49891a 0x1b8a528c31d11a5 0x1ea2529c5211222) (w 0x2172530c5211222 0x9f2538c8cd0c06 0x267c3a64a7f8546 0x1c924cfc4cf0e9b)) (q (w 0x2a061ac84170e92 0x17d2541c53f068a 0xdba542c60b09d6 0x2a1e229855d00c2) (w 0x238ec7a10e39 0x105a346c7a50d1a 0x8b21e8c3d1095e 0x12b42134a898ae6))) (q (q (w 0x21844764a8b81e6 0x1f2c04648618c8e 0x23b602f8a14811b 0x129e255837d094d) (w 0x14b2255c4e30a55 0x16fa50ac1f30b5a 0xf2c20d4a8d877e 0x2a462e783ee951f)) (q (w 0x2a4e32985d507d5 0x1d163a289b30cb1 0x1a0e34285e10d05 0x1a161cf839d06cd) (w 0x108a4d9c0f30831 0xfba54ac46508c6 0xf8c27d4a978796 0x3cc14943e38bb2))))))))) (q (q (q (q (q (q (q (q (w 0xd0618883409533 0x2a6e23384690571 0xad615d85ed0569 0xaee307834b0855) (w 0x109621285e50855 0x19fa215c5a30b79 0xf8c1f54a9d8b56 0x236433808c87c7)) (q (w 0x1a023bac7750ca5 0x1b52233c46708c6 0x50e0a180010d26 0xada05fc3dd017d) (w 0x1edc49946938c92 0x1c163db87048dab 0x2499c4ad0d0d 0x3f420c46918d22))) (q (q (w 0xd2c2954a9f8796 0x24643294aa18c1e 0x2a9626c851e9547 0x280a05cc0430171) (w 0x57450c4a03876e 0x2a261218a889433 0xd321a7c313069d 0xc4c1a8434d8626)) (q (w 0x12e61db84b886a3 0x241a277c31709dd 0xee42d84907862e 0xcfe188833e8b63) (w 0x12ea1efc31507bd 0x1140fc44bb876e 0x7d602281f483f3 0x4122d7c3b90b5d)))) (q (q (q (w 0x10c08341058086 0xf1e1d983c6820f 0x18a032c04100c9 0x10403340638082) (w 0xcf6188833c80cf 0xd1a4e0c3131381 0xfc1a44347807e 0x15e01c80568693)) (q (w 0x16a02cc03900b1 0xc24192405b8072 0xca61848328864b 0xc9a259c3af0965) (w 0xc3c27043278612 0x5e6030817889c3 0x28b2051c0a313ed 0x182c50a49f78892))) (q (q (w 0x238e30088e2942b 0x29a20d1c60f0345 0x10d454f4a2d8bf6 0x24c601c893094d3) (w 0x107a1cdc9b90735 0xb44514441f8586 0x1cfe14c873e9453 0x289a4dbc5fb136d)) (q (w 0xc3c4af4a27887a 0x238630188e092bf 0x28ca4fec2c713f9 0x152c53c4a338012) (w 0x23ee01d88fa94f3 0x2a0a0fbc60503ed 0x152c4754a838bfe 0x26e64dc89ba91d7))))) (q (q (q (q (w 0x2481c2c91205 0x1a5c000469b8d36 0x1a5e35c807a8003 0x25a03dc6b500f5) (w 0x1afc05740978d7a 0x1ad636e81aa815f 0xdda0d5c6df0355 0x1dbc27043778e72)) (q (w 0x159e3c3856689c3 0x177a35cc79b0bbd 0x1e7c2ef46bd8f3a 0x2be3db80ae8bbf) (w 0x1caa2b3c7b70acd 0x1e4c3c046bf8f26 0x1b7e3c987908dbb 0x1d42395c76b0e59))) (q (q (w 0x1dac04b472d8ed6 0x1c1e3d68706812f 0x1ae235ac7ad0d69 0x1e8c39446b98f5a) (w 0x6ae3d181aa8e53 0x1bda35ec7a30d79 0x1c5c37646f78e2e 0x1bbe3d286ee8ddb)) (q (w 0x1aca03dc7a500f5 0x1e9c36046b38f4e 0x1c5e3d3871a8d83 0x1cca348c7a70d21) (w 0x1e84390471b8f4e 0x1b0e3d086c28e43 0xdda000c7890001 0x1c2435743778eba)))) (q (q (q (w 0x1a6e384869a8d5f 0x5218bc3170029 0xdec00a43118622 0xc5618a801486f7) (w 0x521c3c3870029 0xe1400a43138626 0x1c2643d8014870b 0x52399c87d0029)) (q (w 0x20cc00a473990ee 0x1d7644a80148ea3 0x523b5c8890029 0x223400a476f9032) (w 0x1e1e44280148f03 0x523c4c84b0029 0x224400a47918ffa 0x46008838a802b))) (q (q (w 0xe2a004c0090715 0x1f3c1c540138026 0xd1e18583468717 0xd1a1a4c30b0691) (w 0xeb41a44347875a 0x1cce3ec87328693 0xd321a7c3b5069d 0xed41a8434d876a)) (q (w 0x1e4e1da89c086a3 0x1c22189c0470625 0x1f641c547098fae 0x1ce63e987388717) (w 0x1d723a8c7c30ea1 0x1f943b5475d8fe2 0x1dbe3df876e8ed7 0x1e1a3c0c7e90f01)))))) (q (q (q (q (q (w 0x1f7444047878fc2 0x1e263e387888f37 0x523c8c7bb0f21 0x180c53440158fda) (w 0x107e127841e8f3b 0x23aa0fbc2c303ed 0x272c4dc479f8886 0x1e8e18884108f43)) (q (w 0x14be29785e30a65 0x103a3d2c5f30821 0x97415e47a78bd6 0x1ede27285f48f5b) (w 0x1094213860f069d 0x1f7634e875e8f9f 0x14aa3fec5eb0819 0x25a40cc60b0b56))) (q (q (w 0xab204bc06b0786 0x86c419c28f0b96 0x23ea425c24f03c6 0x49409180970192) (w 0xa74453887f00aa 0x189434488c490ef 0x80a43dc89b0aa6 0x21dc43ec1e10382)) (q (w 0x181c43d829d00aa 0x197c53b88c11096 0x1c4c487890b0e0a 0x1e640c7870b0e1e) (w 0xb2414e824f05c6 0x2206410883b100a 0x221607981df13ed 0x2304303844310f5)))) (q (q (q (w 0x93c171818f121e 0x2014440887b8592 0x23ea440c8211076 0x48c064809710fa) (w 0x112444d80550d4e 0x197c53b88bd1096 0x1c4c4a3890b0e0a 0x1e640c7870b0e1e)) (q (w 0xa74453887f05c6 0x220404bc42f0592 0x20ec46188531042 0x29ea440c869100a) (w 0x1da4444c4870326 0x1ffc17182ff0e26 0x173435a488d8ff2 0x70410f828f0d6b))) (q (q (w 0x212c12788fb03c2 0x13c43a889710c6 0x47c092804b00aa 0x1c3c48587050cbe) (w 0x2246180870b0e1a 0x1541838a3b0249 0x224644882e310c6 0x223444ac0cb031e)) (q (w 0xfbc247873a91d7 0x11842e185d50c6e 0x23ec10d82ab055a 0x3d4065824f0d36) (w 0xd3c29386248557 0x211421485f50d12 0x1d4412d83db01e2 0x14430482ab034a))))) (q (q (q (q (w 0x49441e80f3009a 0x23dc32f86f5023e 0x1c34387890b0e0a 0x1e64065818f0e16) (w 0x1fd4421824f05c6 0x20dc3e08831106a 0x69616788eb105e 0x1444230c3a10679)) (q (w 0x153427185278a26 0x6fc0e488250c6f 0x28ac413854b0416 0x1c2c387890b14ee) (w 0xb0c171805505fe 0x1fcc408881b049e 0x23ea0d2c1a5102a 0x13541f683ab0612))) (q (q (w 0x2322475c0cb090e 0x6aa487c6070c12 0x70410f828f0b9a 0x93c42588eb03c2) (w 0x23dc38587051216 0x47c38987690e1a 0x197c092804f0096 0x63c06583070e1e)) (q (w 0x17042e788f88357 0x23e60c780cb051e 0x72410e8581045d 0x123c23f83270e6a) (w 0x17242ee83ef07e2 0x1a340f1871911f2 0x32c1a988fb0d2a 0x11fe432885f01ea)))) (q (q (q (w 0x11fc12881e111f1 0x2624385890b0356 0x12c01c870d11ee 0x197c08f8125009e) (w 0x32c0c783070e1e 0x189429b820488ff 0x23ec30486890382 0x217c432886b10e6)) (q (w 0xb8c174828910e2 0x13c0258a7708fe 0x197c08f80fd024a 0x32c0c783070e1e) (w 0x123e344880e88ff 0x181c47cc5530c4a 0x1c2c4858a2b1016 0x1fe412782e305fe))) (q (q (w 0x56a4dcc47f101a 0x270603589bb890e 0x20ca4ddc06d1375 0xaac498821f03d2) (w 0x49407c89c11376 0x1b5c47b865f023e 0x1c34387890b0e0a 0x1e64065818f0e16)) (q (w 0x20c43fa824f05c6 0x26e441788370f82 0x1a2441541e986a6 0x243c2a986251067) (w 0x242c37a8a2b104e 0x93c17182ff0e16 0x20543f988111052 0x20520d2c1a503d2))))))) (q (q (q (q (q (q (w 0x1fd20f4c2cf0586 0x1ffa4dcc2990536 0x202c303843d11f2 0xbfc385890b1456) (w 0x20343fc824f05c6 0x10fc3fa48f9887e 0x6944ddc9b911f2 0x297a0d2c1e91372)) (q (w 0x215c42c81c90bf6 0x189452b85370aa6 0x272e344885c9383 0x272c4e0c1f71381) (w 0x32c0928055109a 0x1c3c32f870d1352 0x10fc14f818f060e 0x20b43fb88471026))) (q (q (w 0x22040f481a510b6 0x7840e08206834b 0x23ac17682aa94bf 0xc2426a83ab0076) (w 0xaae065848707da 0xbb62df8a770f1d 0x23ae1df865f137d 0x26fe380872d0835)) (q (w 0x212c534c1e111f5 0x93c4858705051e 0xdba54fc04f0096 0xfb426a83190776) (w 0x12ca553c73d0ec2 0x1d6426a84d308ee 0x3e447d86950782 0x314066887d0783)))) (q (q (q (w 0x66444881230eb3 0x29dc3b486f51096 0x1c4c48587050cbe 0x15417f870b0e1e) (w 0x205c40d824f05c6 0x225440a87bd103a 0x21f60f4829d085e 0x7840e0821f0d69)) (q (w 0x93c17182ab153e 0x3f443588831156 0x49408f804b009e 0x1c1447b865f0ed2) (w 0x1c2c386870f0e26 0xa74065818f060e 0x1ad60cc89468557 0x112415588151046))) (q (q (w 0xaae0f4842f10fa 0x1a0243ec5c11521 0x29a2548c2e1095a 0xaac4404a6983c6) (w 0x10bc44487fe953f 0xb2417f87130ed2 0x33c34a488985c6 0x7841e286971206)) (q (w 0x1354148828f01fe 0x121c0c988e10c06 0x10bc4448449100e 0x1d2440087b90ff6) (w 0x1c4c3b4870d0dae 0x1c2c48587051096 0xb8c12782c905fe 0x1fe43f988899372))))) (q (q (q (q (w 0x2a7e0d28881153e 0x1ec34682250559 0xc9c340871905c2 0x17ec0fb80f110ba) (w 0x12b41c985c30b92 0x133c0ad83ed07de 0x272c07b80fb09aa 0x112442a84870796)) (q (w 0x12c02a804f109a 0x197c3b48125023e 0x1c4c38286d711ee 0xc1c385870d0e1e) (w 0x2124217829f031e 0xb24065884f0f8a 0x1fdc423881301ef 0x6944408a9f10b6))) (q (q (w 0x13541ab83ec844b 0x20f42248835090e 0x197c3b486f5024a 0x1c3c389890b11ee) (w 0x63c3cc870b0e1a 0x93c21789b905c6 0x20441c9c7f50196 0x694112882f105a)) (q (w 0x110c51841a59102 0x21f4147422580aa 0xfb41d5830914d2 0x12c027848709aa) (w 0x10fc0658125023e 0x1c4c3b4870d11ee 0x197c127870b1216 0x63c17187990e1e)))) (q (q (q (w 0xf242e083f09093 0x29a44e48319051e 0x12c02780f306d6 0xd2c092811f0092) (w 0x4c008876e90fb 0x4c0088264953f 0x232c22488a29553 0x10fc4758a269557)) (q (w 0x6aa475c191090e 0x1eec17181ab887e 0x6940f487cb0f7e 0x19ba3dfc9b91102) (w 0x2ab616e88818252 0x1c32557c90b1455 0xb0c17f82af0e0e 0x262403482328e0f))) (q (q (w 0xbfc09b870d02ce 0x16fa0b3c2c30e0e 0x19c41df854b0af2 0xb7446280f1114a) (w 0xb8c39b87110dbe 0x2e450184248e0f 0x154c43e80c102ca 0x224c0cc843f0696)) (q (w 0x231446688b911ae 0x197c37a8a2b0e0e 0x1c34387890b11ee 0x93c17187370e16) (w 0xf9c26a470785ba 0x152c1df8a5506be 0x21aa1f3c43f00aa 0x1bd41478291110a)))))) (q (q (q (q (q (w 0x1a24383887290fb 0x59a383c9b9155a 0x18bc2bc88090392 0x123c33786730d4a) (w 0x1c2c4858a2b1016 0x93c17182dd05fe 0x1c1c0b3c7f90586 0xf9c45247079372)) (q (w 0x231446684490332 0x2ac60cc83e6910b 0x1ca43b486f51109 0x1c3c389890b0cbe) (w 0x220434487370e16 0x26e416e82e3049e 0x123c44047078e0e 0x21ca247c70705ba))) (q (q (w 0x123c55687078d12 0x21ec43b448f8f7e 0x22523dfc8211136 0x197c38987bf087e) (w 0x7a4485884b0e1e 0xb8c39b870b0e0a 0x10fc1e04877831e 0x1efc40e88171036)) (q (w 0xa440f080f510ee 0x1c3c32f8a21051e 0x93c37a87130ed2 0x1c140f4890b1096) (w 0x66417187370e16 0x1efc1f3881a8783 0x172c156821f10ee 0x1ca432f81990782)))) (q (q (q (w 0x93c38987690e1e 0x1c140f4890b1096 0xf0617187370e16 0x154c46081ab104d) (w 0x243c0f486250782 0x1c2c4858a2b0dea 0x6ae171824f0e6e 0x6ac15580971041)) (q (w 0x6ae303868e812f 0x1c2c4858a2b1016 0x222439b88f9111a 0x26e404b88050fe6) (w 0x93c0f4848f002e 0x2124462409785c6 0x1a2440786891056 0x224204bc9b9012e))) (q (q (w 0x32c47c83c188fe 0x21a43fc818f0556 0x26e40f48097102a 0xd2c4428424812f) (w 0x59445280b91406 0xb74074819907ce 0x1a2446288cd11ae 0x1da437a8a2b155a)) (q (w 0x1c4c485865f0e52 0x26e439b870b0e1e 0xf9a23fc2e3049e 0x9f23dfc7290ed2) (w 0x22040b58621005a 0x11fc0b382dd01d2 0x1c1c33741679372 0x5ac016827b0bda))))) (q (q (q (q (w 0x25c0b382dd01d2 0xef44c7402d891e 0x96c06c8276812f 0x11fe2f7852a82cf) (w 0x123e02a854b11cd 0x154c424c4490c49 0x10a433c847e90ef 0x28bc1cd447f884a)) (q (w 0xa3409181df0092 0xd2c46c847f01e6 0x243c46a88cb0aa6 0x21ee12786f51456) (w 0x10fc43d83e71145 0x1ca432f88c30332 0x242c38987690e1e 0x21ee17187370e16))) (q (q (w 0x228c442c5891459 0x189446885530392 0xf1c1b648898d4a 0x58c03f804900e2) (w 0x3cc05c81050246 0x228c2a9834b08fe 0x23640cc843f07ce 0x222443d800501d2)) (q (w 0x197c38689a91186 0x1c4c3b4870f0e52 0x28ac48788d51196 0x1cdc385890b0dea) (w 0x1c640682e3049e 0x66409187590249 0x10bc22488a300aa 0x223c3f588c300e2)))) (q (q (q (w 0x1c3c53b865f116a 0xb0c42587130ed2 0x242c37a88cb0e0a 0xb8c12787370e16) (w 0x10fc1e04071901a 0x20a4155818f0196 0x203443882c300e2 0xb64dc802d1186)) (q (w 0x2ba038c06b0465 0x23ea03fc3cf01ea 0xa74092811f009e 0x1542a5820a815f) (w 0xaae0048aa882c7 0x295a1e0c1b30be9 0x136429047598892 0x21ee394878e9097))) (q (q (w 0x222634b87210691 0x14ac18c834306b1 0x16f42bc85a30a1e 0x138c35f86df0b7e) (w 0x11dc241873a911b 0x16241df89ac91cf 0x15a40d6851091f3 0x14ac12385b103ea)) (q (w 0x26b61a584e3145e 0x14ac29882470b61 0x197c14f8ab08b63 0x1c4c3b4870f0e52) (w 0x138c2a685109443 0x32c24383ee9553 0x1da43ca4aad887e 0x272e01689ca9563)))))))) (q (q (q (q (q (q (q (w 0x1e3c3ca83ff0f7d 0x1efe1df85bd0f2e 0x1b1a559c9a909ed 0x299c20c8ab58e92) (w 0x2ab255bc3cb087e 0x1da42674ab991ee 0x2af630488769577 0xa7c0cc8a210609)) (q (w 0x240088788957f 0x2132560c8510026 0x26a432f8a551382 0x32c183870d0e1e) (w 0xb7440980f7031e 0x3de14f88810582 0x13da440c5690b5d 0x3dc3fb49c18392))) (q (q (w 0x3de4e5802d108e 0x272e36488f714b5 0x289a561c9a90e4d 0x272e06584871396) (w 0x2a7a513c60510b9 0xb743374a9f8012 0xb407b8852958b 0x18f42cb8670958f)) (q (w 0x135c0ef852c9593 0xfba565c4f7040a 0x18aa566c3cd08ee 0x2a32567c5570892) (w 0x154c3154ad18a96 0x664510830695a7 0x2b1c42d4a21853e 0x443a8402d805a)))) (q (q (q (w 0x1cd2563c0090026 0x1a2442245878b0e 0x2b1e41c8ac695ab 0xfb403483190069) (w 0x494024848702b6 0x9bc36b88f70cbe 0x18a4386870f04da 0x63c06587991376)) (q (w 0xb740d288110726 0x3c4302866f0582 0x2b544dc82e3108a 0x1fd441d8843105a) (w 0xb601687c3105e 0x696186830f0da9 0xc3e0c38173023d 0xbfa1c9c1950609))) (q (q (w 0x153c4d649bb85ca 0x9410549ad8c1e 0xebc2694ad58096 0xc5c2fa4ad78756) (w 0xec42de4ad9862a 0xe40914adb8756 0x137c290403b8076 0x364074879095bb)) (q (w 0x81400d820895bf 0xb140c983008037 0x13c0ca812495c3 0x364074826495c7) (w 0x2b9e170867e95cb 0x636027818d0249 0x4c00480110029 0xbbc1484ae9916e))))) (q (q (q (q (w 0x82c0d3820885df 0x12c0e5820a834f 0xa3c534829095d7 0x7040f0820494d3) (w 0x29160258a4495db 0x263a577c5a50a39 0x221e45688870fc6 0x2bc6271854f0a21)) (q (w 0x2bce1d583b10b6d 0xfaa57acad5064d 0x1e2257bc30d0612 0xebc2654af984b6) (w 0x15cc3434afb8756 0x62407c812295fb 0x2bfe0ca83068313 0x263a580c24f1455))) (q (q (w 0x96c3c84b038ac6 0x2c1e12c8790960b 0x263a584c2890411 0x1482585c7bd102e) (w 0x3e41774b0d8bb2 0x136c27a42ef849e 0x3a406c879a961f 0x5b40b984ce9623)) (q (w 0x784086829282db 0x209c06c87809627 0x2c5e1118230962b 0x2c663d7874107d5) (w 0x2c6e3d7874107d9 0x2c761ee825b0be9 0x2c7e31a82c71435 0xb1c0cc897f0ca5)))) (q (q (q (w 0x12144904b218c6a 0x10fc4a749218bf2 0x2c7e14f8b1e9647 0x193c1af87290f5d) (w 0x2c962fc8485077e 0xa7c2fc84851641 0xf141de89909643 0x5624c8c5bf0b72)) (q (w 0x1eaa0c2c139030a 0x2c9e21f83c5032e 0x1d0a54bc435152d 0x21ec1ae4b298d7e) (w 0x2cae1d583ad15b6 0x10fc2428b1b0c9d 0x10d44cc4b1b8bf2 0x204c07487889333))) (q (q (w 0x209c0748b14965b 0x2b3e3048ace962b 0x6b455484610a25 0x14ac2d681f5000e) (w 0x2cbe30384e30a62 0x1dca4dfc9bf0525 0x2c643294b318b1a 0x2cce2fc83cd08fa)) (q (w 0x2cd627a85d907d5 0x2cde1f8893b0241 0x14ac123c24703e9 0x270259cc6070a62) (w 0x161458f4b3b8b22 0x25a42db4b1f8bee 0x1ec43284b3d8ca2 0x2cec2c88b3f91fe)))))) (q (q (q (q (q (w 0x2d0e2d1851c9683 0x2d1617582e90d41 0x147c2d18ae7051d 0x2b9e14e860103ce) (w 0x19625a3c03104c9 0x267c3ce4b4992fe 0x18cc39d499f887e 0x103a5a5c64f0c62)) (q (w 0xcbc2898b4d8bde 0x1b8c2e48aae969f 0x2d460e48a1d1446 0x2d4e12882530d21) (w 0x2d560e485891445 0x1e9e3d3839f0ff9 0x10325abc6dd0dfd 0x296c5554b5981c2))) (q (q (w 0x228a555c5fb152e 0x3f4465844914f6 0x47c3a08765090e 0x10fc3a383ff0322) (w 0x2aae24380cb1556 0x23442ab88eb1145 0x2aaa5adc29d1556 0x210c2ac88d10536)) (q (w 0x25ba555c85b16b6 0x156445188d1077e 0x10fc14e88430aba 0x12b421288ca92df) (w 0x47c26680f301fa 0x1d1c3a083ff0eca 0x228c1a783bf14b6 0x10fc3f6855d0aaa)))) (q (q (q (w 0x1aec1a34b5b92de 0x47c0c680fd01f2 0x24441ff88e30a42 0x79c300873d0e8e) (w 0x148455d8782831b 0x10a42138343095a 0x18240f3860109b2 0xf242ee88cb0a02)) (q (w 0x79c0c68aad152e 0x154c46a84d90c02 0x2d6c42189cb1146 0x14dc45a87eb0bf6) (w 0x121c555896f087e 0x210a0c6c0cb0322 0x155c2ac88a311d6 0x32c4b7818d11a2))) (q (q (w 0x133a0c6c4870322 0x1b3c3b4811f1516 0x6360c6885a8a03 0xa545a982eb0d41) (w 0x82402788fb0526 0x242c48886e911c6 0x79c30086c70d9a 0x14742d983588d77)) (q (w 0x1cf43a189110d7e 0x17fc1a289b71332 0xc742fd84d90882 0x97c0a582b88b67) (w 0x266632f812492df 0x272e30484451279 0x1942545c1d70a25 0x2aae2c68303123e))))) (q (q (q (q (w 0x16fc5adc6df0e21 0x16345afc30316bb 0x2d8e0c1813496c3 0xc025b2c55d1481) (w 0x1eba5b3c2eb0316 0x18d442d4b698d7a 0x25a42dd4b6b908e 0xcec1884b6d8caa)) (q (w 0x2dc6302887296df 0x2554330850b0821 0x199c208450b84da 0x17d428185070c4e) (w 0x99c16f850b16e2 0x76c13283d704da 0x1434338450383a6 0x76c132450b8822))) (q (q (w 0x9dc13e89630362 0x255624e82aa8363 0x104431f83350555 0x1032285cac90a16) (w 0x19a428a4b738be6 0xaaa5bac5f10f4a 0x19a424e851509ca 0x219c2854b7790ce)) (q (w 0x19b430a87b68a17 0x1274155863d0b2e 0x219c0d8850b092e 0x74c13283d704b6) (w 0xb74281450b83b6 0x2dc431545038a16 0x48c07e88468a17 0xc1c387865f16f3)))) (q (q (q (w 0x21ac0cc829f00aa 0x113422287f910c6 0x25e4285842f08a2 0x76c0e9826507ae) (w 0xc1a5bdc1d7105e 0x1542a18a7d94fa 0x1fe44318199053e 0x26145bec451089a)) (q (w 0x6fc5bd898310de 0x76c0e9826507ae 0xb0413681d7105e 0x17d44308872930b) (w 0x219c20783350a0e 0x21bc2718b388a0f 0x188c2228b7d069a 0xb445b88507089a))) (q (q (w 0x140c43889850362 0x20bc132825b07ae 0x6fc0eb81db03a6 0x138c29841b18f96) (w 0x77c0f3886f0a07 0x48c363890b0526 0x186c311882f00aa 0x10bc2e485c10546)) (q (w 0x261648885208a0f 0x19540f3834514c1 0x15642bc886f105e 0x11d443885370a9a) (w 0x1e945ba85130a2a 0x96c12c82650676 0x9f413c82c10be2 0x170414d81990a0e))))))) (q (q (q (q (q (q (w 0xd3443185c50b86 0x21ac07e844d0f96 0x211c22887f9088a 0x9645b745078362) (w 0x298613c89db04b6 0x964207833b04c9 0xa4a5b7c5f304b6 0x21bc0f386551416)) (q (w 0x15342bc80fd10e2 0x144c28a886b16ee 0x2d3423a83d308ca 0x170c2e08413081e) (w 0x20bc14b88470b92 0x298415287f90546 0x2dbc13d82c10f96 0x6f25bac1b10a0e))) (q (q (w 0xb840ef84ad15fa 0x1bd414988730832 0x48c363890b0e92 0xf54435801301fa) (w 0x219c2f285eb07a6 0x2bf62e485c70b82 0x21cc43788611509 0x1b1c485829303ce)) (q (w 0x17242e088670246 0x218434586a4950b 0x10a42fa834f0cc2 0x3cc07e886b0c12) (w 0x139c57e840d150a 0x66414b884710ce 0x110c19a8b6f04f6 0x2dd4197886300aa)))) (q (q (q (w 0xa943fc82a3105e 0x1f2c0d8850714c2 0x1f3c0be81528cc3 0x1c0c435815f08d2) (w 0xf5c3e580f301fa 0x218427185f482a7 0x79c439886f0c0a 0x48c363890b0526)) (q (w 0x9941eb840d02a6 0x218c22180550cc2 0x2dd4197833b066a 0x1fe40cc8b6f04f6) (w 0xa5c15182a5105e 0x219c3e5850714c2 0x6c442385c90b82 0x57e482820882a7))) (q (q (w 0x17040f38345137d 0xaaa0bec5c90b8e 0x6c643385970b32 0x1a244888b430cf9) (w 0x12b443987250c0a 0xefc29f8a8306b2 0xd142e385c50b82 0x10bc222850790d6)) (q (w 0x21c424b863f081a 0x54c43683190bee 0x10dc283466190c6 0xc642fb8871082a) (w 0x1c0e431815310da 0x144cd82a50209 0xe7c25d833f0d12 0x108c214840d02fe))))) (q (q (q (q (w 0x21ca3e7c609088a 0x21ac38189bf8c76 0x21bc1a786610f9e 0x21b42fb88710f96) (w 0x4a44e7466182a6 0x54c43685f710e2 0x1f3e5ad83068e07 0x6641df85450b7e)) (q (w 0x211c16085790536 0xaac31e866f0cd6 0x17dc43888670e06 0x100c431815310da) (w 0x58a542c4510ff2 0x1c1c4384afd853e 0x2d0e0a9886d0bee 0x18fc5b7c59d0cd5))) (q (q (w 0x2d0c3818a850712 0x21b42fb88710806 0x1afc3b3470382a6 0x110c1af84d5150b) (w 0x20bc3fc80550332 0x18943148555054a 0x123a5bac3bf0c0e 0x1c1c5ba448f8886)) (q (w 0x1c0c20684750a8a 0x17dc43888630cc2 0x198618c815310da 0x17242e0887d108d) (w 0x2dd634486288e07 0x1c0c4378a2b108d 0x1724182870b1216 0x199c3144703853e)))) (q (q (q (w 0x17d4130866c96ef 0x19fc31485710ad2 0xb8443986050d12 0x199c13b4b7b8c7a) (w 0x2d942ae85e70c5a 0x2b4c4374b7d8546 0x1c2c4858a2b16e2 0xa643fc82a5060a)) (q (w 0x17240c98b7b0e06 0x20544238b7d105e 0x103424b84a10556 0x219c330844d0656) (w 0x54c43685f710e2 0x21cc1708a9c8cc3 0x1b1c5a1890b0dea 0xa740be812310de))) (q (q (w 0x21ac21785c901fa 0x128440a8191088a 0x104424e82ab0c7a 0x17dc43888671426) (w 0x218c02a815310da 0x103c22887f9089a 0x2a765b888470cc2 0xd141fa89870ea5)) (q (w 0x9dc27482c110de 0x113443185c70bea 0x20540c8844510d6 0x1274155863d0942) (w 0x21c44338a130822 0x20bc1518b710bee 0xa6c0a9886d153a 0x198420784510ff2)))))) (q (q (q (q (q (w 0x2ac42df4ad3908e 0xefc2c48ab189aa 0x29fc33386270a6e 0x96c12c838703aa) (w 0x11d421787cb15a6 0x1274155844d10c6 0x1fe40c888671426 0x128440a840f08a2)) (q (w 0x17dc43886610822 0x2a7441782a316e2 0x992330c15310da 0x2dda54ec1d5039e) (w 0x14d2569c5e507ee 0x15a4226855f069a 0x1c1c33586290c4e 0x17dc43887cb035a))) (q (q (w 0x1b3c5bc4b4390da 0x152402a820b0dd6 0x64c3fc8863053e 0x104c2178451089a) (w 0x1cac3c78a3896ef 0x1de41598437077e 0xcac27c88630abe 0x6b45a182ab0b12)) (q (w 0xcc31582650a6e 0x2b4c5bb831907f2 0xb7440a8a9d105e 0x219c13c8277037e) (w 0x17ac2f285ef0b8a 0xf4c43583d707aa 0x17dc43886610be6 0x48a51cc15310da)))) (q (q (q (w 0x19aa569c20b14e6 0x21cc344867f0ad2 0xcac155870305c2 0x1545694b4390ce) (w 0x2dee4318b798a92 0x72407e84391686 0x21c416e8815031e 0x17ac2f28b770bee)) (q (w 0xa5c1e9886b07aa 0x205415287f9108e 0x21c433081c905ba 0x28e4151882f0bee) (w 0xc1a5a1c15310da 0x21bc5bbca1d120a 0x2b4c02a88630aa6 0x199c31284390a6e))) (q (q (w 0x7240c78b4307ee 0x179416082dd102a 0x20bc14b85f710e2 0x21ac42380fd0546) (w 0xa943fc866107a6 0xfde0a9886d1472 0x1a2433f85690cd9 0x66438182e110e6)) (q (w 0x127419584128e07 0x219c22687030556 0x19841ea85eb0bca 0xa8c41785f710e2) (w 0x21b451c82a50ff2 0x10e45bd83f702a6 0xa8c41782970332 0xf4c435884701fa))))) (q (q (q (q (w 0x6fc51c82a50ff2 0x19842f983f704f6 0x189a0a9c15310da 0x75c2ac82790bce) (w 0x24c58143f78546 0x13542df85bd05d2 0xc6c515820907a2 0x1cb43b4878b07ca)) (q (w 0x2444283895d0dda 0x40407887850f06 0x21ac1a2817d0a42 0x17043e4885f10ca) (w 0x17e443885c90b8a 0x218c21e83bf0a6e 0x21bc0f382990aae 0x21a42fd886d0a9a))) (q (q (w 0x1c1c314409382a6 0x21c4049844b02fb 0x21a45b882a50bf2 0x19fa049c84702a6) (w 0x3c42d183e58d12 0x141e3df82e110e6 0x66414f8abf16e2 0x155c43180930ff2)) (q (w 0x21c42fd886d0a6e 0x24e0a988690bf2 0xa7c0cc8507157d 0x1cb43c145078a82) (w 0x211c43589410f3a 0x1a043ac85a3095a 0x21cc07886890cfe 0x17ec43685f910e2)))) (q (q (q (w 0x28ac48683048cc3 0x141c33088628e07 0x21cc381860505c2 0xa7c0cc85c90a82) (w 0x54c43485f910e2 0x267c1f48ab68e5b 0xfa60cc85c101fa 0x21ac43b8421165d)) (q (w 0x189434084ad07d2 0x7ec43980f10d12 0x17ec436829f0126 0x181c42385f910e2) (w 0x21f21f4c15310d2 0xc14431870b1216 0x6642e485c1157e 0x21bc0a98869053e))) (q (q (w 0xb841f4479d8e5a 0x211c396886f0f3a 0xe7c28b43e98ff2 0x1cb65b886268a2f) (w 0xfa4383879d854a 0x21a42fc88710126 0x19944ab409382a6 0x15641fb8a7f04f2)) (q (w 0x24c41782a303ae 0x17e42fd887110da 0x144a049c15310d2 0x17c405a8259168e) (w 0x101c28540b58126 0x3bc13284e70a26 0x21c42fc886901ba 0x54e04981d70e0e)))))))))) (q (q (q (q (q (q (q (q (q (w 0x1cb21f4c191023d 0x18ec2fa415382a6 0x125c4aa49418c0a 0xa8c0a9495590ce) (w 0x113404f806482a7 0x6e4315820f0422 0x250443949578bc6 0x17dc438825907f6)) (q (w 0x37454e826512ae 0xa8c04980e701de 0x54c43685fb10d2 0xd720a9c2a30a16) (w 0x1ca420d8307022a 0x1e5c3c787490e2a 0xd141df85bf0f16 0x5f4217844510d6))) (q (q (w 0xb042c4818f16e2 0x2a74132825904ea 0x37407788150ff2 0x21a415180ed01ce) (w 0x218c2fb85fb10e2 0x15642ae886f10da 0x17040a985370aaa 0xaaa08ac0930b8e)) (q (w 0x18fc31e81b11496 0x238c47d415390ce 0x1c1c5b8862482fb 0x139c0e989bc92af) (w 0x21c42fb886d133f 0x110c431842f12ae 0x211a4abc43f10d2 0x28e608a882f053a)))) (q (q (q (w 0x101c27381d30a25 0x17e42fb886910da 0x299c4344a4b8126 0x1d4c22683ff156f) (w 0x13ac2988419069a 0x79c340886f095a 0xa4414982e103be 0x17242e385c10f96)) (q (w 0x45441780930182 0x189443580fd12ae 0x113455b4b0396e2 0x1b3c090805510c6) (w 0x1a243128b030e02 0x30407e88730c76 0x255c08a882f0126 0x47a55bc86b16e2))) (q (q (w 0x211a55ac419156a 0x22343664ab7956e 0x152c52a886d10de 0x6642fd83bf0a0e) (w 0x1114224886910c6 0x28e404980c10c4a 0x1c1c08a882f16e2 0x2ade4ab8a39156e)) (q (w 0x218c38780551331 0xb4c0c7832f1292 0x3b427388150a26 0x21b451c862b04e2) (w 0x17e42fb8a4b10d2 0x3045b88ab710e2 0x255c08a882f0126 0x1c1c4e9833c92af))))) (q (q (q (q (w 0x74c28985110742 0x21c443682a509ce 0x1c43485f90bf6 0x1fe407389570ff2) (w 0x25524abc09312ae 0x266633686730c7a 0x218c3cf81c910d9 0xfec203844d11be)) (q (w 0x304139826f0c52 0x2dc412c8115105e 0xfee04980e70ff2 0x10bc2268a7910c5) (w 0x45441780930182 0x24c060879e91bf 0x2b9a3cfc115105e 0x2824525c90b1222))) (q (q (w 0x21bc50e86e310e6 0x211c3cf88630aa6 0x171414f818f11be 0x3b440a85370b92) (w 0x24c07387f916e2 0x1e7e08a882f0392 0x74c0a985290361 0x26643cf886d09ce)) (q (w 0x255c12c8b7107f6 0xcf44df89ce82a7 0x10f40c98ab087f7 0x15e43cfc487077e) (w 0xb7440a83fb0a2a 0x74c2738537000e 0x17ec436855710c6 0xfee4ab815310d2)))) (q (q (q (w 0xa9430c85070ff1 0x21bc43183fb04ea 0x9640e9854d0aae 0x54c43485fb10da) (w 0x1c1c4ab8115105e 0x3cc4b9886a82a7 0x49408e842f0876 0x63c4a4870f0cbe)) (q (w 0x205406082d3053e 0x1fe402a8b7101da 0x17e4434809301ce 0xd3c4318115105e) (w 0x17dc436854d0aae 0x255c3e5815310e2 0x374077826482a7 0x141e0a9809307f7))) (q (q (w 0x24c07180d504c9 0xb8433048df82a6 0x211c16788950e06 0x150451c843f0322) (w 0x20bc2e484e310de 0x237c3fc8b71022a 0x24c0a98ae5102a 0x141c43485fb10da)) (q (w 0x155c13580b48cc3 0x23ac23288630bea 0x20545b8819d01ee 0x21b4049815315ca) (w 0x21c431f86610bf6 0xa7c28388690bf2 0x237c3fc8115105e 0x17e443881b1016b)))))) (q (q (q (q (q (w 0x141c43485fb10da 0x218c1cf89dc84d7 0xa7c07b88eb094a 0x1fe408a882f033a) (w 0x54c572881511be 0x21b42fc88710126 0x198428388690bf6 0x23a2049c0b504d6)) (q (w 0xf8404988630866 0x24ec08f40b58796 0xfaa07bc18f07de 0x54e27a8115936a) (w 0x1c020cec2490b5d 0x23dc3a5426b924a 0x198630488488a0f 0x6c4155863d0cd9))) (q (q (w 0x2126433849b0946 0x19bc339863f0361 0x1df428e46739092 0x22560cc89529093) (w 0x16f4104851b1461 0x21bc1df844300aa 0x237e2ab854d10c6 0x1352475c8f707dd)) (q (w 0x3c43364953887a 0x21b40e48a2c92af 0x20543c686731352 0xefc2a5879f0b7e) (w 0xfd24dac9570af2 0xf2c3fc82050eee 0x21ac229834303be 0x21dc312852b0a5a)))) (q (q (q (w 0x2d5443786070aa6 0x24c2b4856b0392 0x1dde2a388470532 0x16741d180f10cdd) (w 0x26d4431886d0eee 0x19ce339877792ae 0x1fe23bbc4f10eed 0x21ac1e58aad0f3a)) (q (w 0x21b43cec5570cc2 0xc1c38688f70eee 0x211c14c809303d2 0x20540c989b510c6) (w 0xa944e946738ce6 0x2ab449d8a668eef 0x1ddc3fc80fd0196 0x24c330886b0796))) (q (q (w 0x113434747778532 0xa9448d468f8c0e 0x1bb457e87f910ef 0x218c1df85bf0f2e) (w 0x2d5443786070d1e 0xa6404985470392 0x18fc24b866e9277 0x24ec43681b112af)) (q (w 0x19cc43489990af2 0x11445ac4673908e 0x6640c987f9102a 0x218c22188909333) (w 0xa6420688db0182 0x113456888629123 0x1b7c0a087f91122 0xf544cc83070e22))))) (q (q (q (q (w 0xa642bc86690362 0x4a433541418582 0x6c642386730282 0x1444201826d0a15) (w 0x6fc530450b8a1e 0x114407382a5040a 0x237c43787f903ce 0x1b7c28585370a9a)) (q (w 0x1c3c3888a770e52 0x20542728193060e 0x5040d884a112aa 0xb0442382990f96) (w 0x162449d41418ce6 0x506423814110da 0x1dda0d8c5890b71 0x1e7c43788630aa6))) (q (q (w 0xb7440a858916aa 0x211c14c80930a8e 0x142e0a088690ce6 0x254a334c0930f39) (w 0x19a44318777877e 0x1c3438988f70ed2 0x20542438193060e 0xb04423829905ba)) (q (w 0x21b40a088690ce6 0x152c2de41418a16 0x2dc448a450b877e 0x19ce256867c8cd3) (w 0x504417855d0cd1 0x1e764bd83048cd3 0x19fc25682e109a6 0x21242de48918cfa)))) (q (q (q (w 0x181c2aa862691bf 0x21cc094867c9277 0x237c54085a3095a 0xc742ff83450796) (w 0x246c225886910d6 0x19a4431853f077e 0x21b426c8629085e 0x24ec43789150ab2)) (q (w 0x254e0a0882f0546 0x1b7c18189430b7d 0x134c3b687670e2a 0x19f433f84ad05c2) (w 0xefc2d188730252 0x218c49d886f0a7e 0xa8c314842f0cd2 0x1fe40cc8141105e))) (q (q (w 0x15a40ce494392a6 0x4a433e86810cd6 0x1354256847510e6 0x16f43ca876909a6) (w 0x254c3fc81991286 0x14fc1df8629085e 0x20bc151893b10de 0x2dc433488630282)) (q (w 0x6762ae89148283 0x273c334c0330679 0x178c2f0850f0a22 0x17742e78a689287) (w 0x25562ec84fc92a7 0x39204bc3c5012d 0x125c20640e58662 0x26d61e9840a9333))))))) (q (q (q (q (q (q (w 0x161a4dfc0f30265 0x2a141ac457b8af6 0x147448887248b0f 0xf2c20b472586b2) (w 0x25964b283ea93bb 0x1442504c2dd04ed 0x1ba4b0c1d712c2 0x143a51cc07b0d62)) (q (w 0xd3a334caa90cd2 0x134a53cc3510892 0x2c40824ab192f6 0x2ade214842302fe) (w 0x134a0a0c7070281 0x166419e4707877e 0xcf627385130a22 0xbfa572c1bf04f5))) (q (q (w 0xc6427a4ae785a2 0x2d0e07389da9607 0xa5c14d87f908a2 0x96416f8274968f) (w 0x37407780ed04ca 0x6fc18c814113b6 0x2d660c1813293b7 0x21b25bdc2a514d5)) (q (w 0x38440a4b7f8b0a 0x2e0623a848d081a 0x1354079804916b1 0x1ca43b4841b06ba) (w 0x1ea43d787b30e92 0x1d3420b4b598ca6 0x21c404987728e9b 0x132a5c1c3bf0282)))) (q (q (q (w 0xd725c2c64f12ce 0x16f25c3c53f068a 0x14c1e18b8710f6 0x1eac3b487788787) (w 0x2e262c283bf11ca 0x196418c84750815 0x1d8c4d4891d09ea 0x24f41e984ad0e0e)) (q (w 0x161426c8b8910d2 0x1564431834f10da 0x21c404987cb0aba 0x2e2e43785370282) (w 0x2e36224855d0c55 0x2e3e2c285450ee5 0x2e460a0858d10e1 0x2c92475c8eb0ec5))) (q (q (w 0xc742a28b1b0232 0x2ca41af4b1b8b0a 0x2ca62aa8532964b 0x2e4e06d80eb04c9) (w 0x2e56013802f0421 0x9925cbc44d0c55 0x104c206833107ae 0x11d424688151726)) (q (w 0x15f431886509727 0x2e6e2ae8b969733 0x16f207dc0fb0831 0xfb25cec5410b52) (w 0x174c3274b9f890a 0x23fc3d78ba189ea 0x121447487430e82 0x161427883e10126))))) (q (q (q (q (w 0x23a618e854506a6 0x189a398c7310cb1 0x16142df4ba38ab2 0x2d624280b4974b) (w 0x263a5d3c5d309e9 0x132a5d4c4b1095e 0x14c5d4874d8e9a 0xd141df8a310b52)) (q (w 0x2eae48e874a9463 0x1cba5d6c9110a45 0x2a0c1ac84bf130e 0x205407084130632) (w 0x10dc5c0848d0792 0x21c422882d1077e 0xa641a285430282 0x21a24c3c475108e))) (q (q (w 0x5044388987090a 0x1e0c3958a30930f 0x174c2ea852111be 0xefc21b83450a86) (w 0x1ea42ec89848f07 0x15f43c1865316b2 0x21941df87310b16 0x180c04987c910be)) (q (w 0xd144c382d1086e 0x21c442381e70a86 0xc6c4af47838282 0x14841f580ff063e) (w 0x24443a0841b07a2 0x180c3d487af0e92 0x3fe1e58437068a 0x263c18fc19b060d)))) (q (q (q (w 0x28ac1f582e90636 0x1c544ae88f716ce 0x18cc29087850efe 0x194c4fa85d30c62) (w 0x114443483cb01fe 0x261c21b82d10f06 0x79c2a183450532 0x24c3e4885f10ca)) (q (w 0x211c301814110e2 0x181c2a6862a87a3 0x1c0d685268f07 0x1e0c2988b3908a2) (w 0x257e303854d09c6 0x21a4474c3cb11d1 0x504438842f08a2 0x23a4438498590da))) (q (q (w 0x2c0a474c4370282 0x11d43c684131352 0x39c39885bf0ba6 0x16141df82d11706) (w 0x21c404988e910d2 0x261443685490282 0x1f2c20a834d12be 0xf44437835303f6)) (q (w 0x21a41e98b8087a3 0x2d4c54c48e9890a 0x66c02486a10266 0x82400d8b9d0306) (w 0x1bb436f830716ce 0x1ed43d8890b0e2a 0xa640f386010f52 0xba40cd898e92bf)))))) (q (q (q (q (q (w 0x261e17f830716ce 0x8240b88053131d 0x29dc147829311c6 0x1c2c387890b1222) (w 0x194c2e98633130e 0x15f42c5895f13ea 0x219414c82d10e62 0x14dc04987c910be)) (q (w 0x18040a0887111d2 0x211c2a6886f03ce 0x1824225862b077e 0x21c24afc3d110d6) (w 0x1cc2518c14105a2 0x14dc04983bf0b0a 0x23a44af8a3110da 0x112c315814110e2))) (q (q (w 0x1fe41e8886b0c12 0x257e47b83ea87a3 0x12243188715130d 0x1cc43b9879708f2) (w 0xa941e84a838b7e 0x18cc32943d18ff2 0x103a5acc4791533 0x15643964b838bca)) (q (w 0x2d4434472d854e 0x21c4225845110d6 0x155431540b58282 0xf5c54e8278975f) (w 0x11440738b810be6 0x2e4432c848510d2 0xa9c0a088710126 0x18a439680b49703)))) (q (q (q (w 0x21c41688b80816b 0xa9c05a472d8282 0x2ec648e872c816b 0x1fe41e8882f0e1a) (w 0x2ed62ac862a9767 0x504438855916fd 0x138c1a6852a96ff 0x168c315886f0896)) (q (w 0x16ec29b853f10da 0x217c4328a83171e 0x211c04987cb0f92 0x50443882d106a6) (w 0x1eac4344bb7877e 0x21c43158975085e 0x276c4344bb98282 0x136447284f509ee))) (q (q (w 0x15542ac886f10da 0x2eee04985370c3a 0xfac318831b1751 0x12141e58bb70996) (w 0x112c434819b10d6 0x18ac4ba8bb9085e 0x2e4417f82e91776 0x1b7c3b480b5077e)) (q (w 0x1ec43d987410566 0x1f2442f88650f5e 0x18141a988470126 0x21c415382d110e6) (w 0xd6205ac72d0282 0x2d2396c4f51586 0x1fe41e8882f1766 0x24c4748730816b))))) (q (q (q (q (w 0xefc0a088710a76 0x50443882d10896 0x39c4e38a9c91d3 0xc744348451168e) (w 0x10dc1a2872d0632 0x2dfc1df88e910d6 0x14ec26c88470126 0x18144b5886891d3)) (q (w 0xd143968873063a 0x14ec26c8093086e 0x182453249c7877e 0x21b44e3886b153b) (w 0x2b0e3a48a8e938f 0x21b44748585138d 0x23a6153814110e2 0x2e023a5cbb10e95))) (q (q (w 0x1d2c547828301fe 0x2194242853f05a2 0x50443880930f92 0xd1421b88470c02) (w 0x2dc45da474b90d6 0xa9c3a5886908a2 0x23a42ac8a9d11d2 0xa9c532474b854e)) (q (w 0x1d2c43785550c0e 0x181c4c2862a91d3 0x196418c8b18930b 0xb440eb858d0a26) (w 0x114443484850796 0x10dc4c2878309c6 0x21bc2aa88e910d6 0x50443880930e96)))) (q (q (q (w 0xf4441780b5054e 0x18245c640b58ff2 0x15745b88b7a87a3 0x1d2e3fc80b510c6) (w 0x1ebc4c384790cb1 0x23a63bd82b30e2a 0x82432c891d0dc9 0xda44348049090a)) (q (w 0x23a427a831913b6 0x147c29085a50686 0x79c05a886308a6 0x2a0c1de83bb09b2) (w 0x1fe451182a505a2 0x211c3a5882f0532 0x1f24049814110e2 0x1962474c86510be))) (q (q (w 0x1c5448e8307098e 0x2a0c47487850efe 0x154c436886f05a2 0x217c43285370aae) (w 0x2d443180930f92 0x1d2c41788470532 0x1fe45bd814110e2 0x1d2e30280b510c6)) (q (w 0x1d2c0a0858510e1 0x1dfe2ab8b7a8e97 0x2d4431874b10da 0x2dea3a5c6050ff2) (w 0x180443788e98aa6 0x2d443186050e96 0x2d643988470ff2 0xa7404982d11435)))))))) (q (q (q (q (q (q (q (w 0x21c42c28847016a 0x1d2e2ab886d0282 0x1c0a4c2c7111129 0xa743a585d70332) (w 0x263a4e3c847016a 0x18c4319804f071e 0x1d2c10484f50b7e 0x219437488ff0dbe)) (q (w 0xa7404987c910be 0x16140f38537016a 0x21b426c814110e2 0x271c17582e90aae) (w 0xd1c529474b908e 0x1a44027871f0412 0xa7407a80fd11f6 0x4724edc1e70c02))) (q (q (w 0xbe4027827b0182 0x2d4c32886a10582 0x276c149824d0bae 0xbac3a586ff0f62) (w 0x70c35d89c705d2 0x136451181bf0396 0xd4c2ab886d0b0a 0x24c3e4885f10ca)) (q (w 0x2d414e814110e2 0x211c0f386010a6e 0x271e0cc83068e97 0x29dc38780b51462) (w 0x1d2c43180550412 0x211c14e853703ce 0x2d4c149474b816a 0x29dc387889493b7)))) (q (q (q (w 0x72457e4a31816a 0x2d42a988631462 0x1d2c437854d10da 0x1bb458481229463) (w 0x16fc3cb8a5387fe 0xa742218199077e 0x21ec1af4a6580aa 0xa74529487b8b7e)) (q (w 0x16145328a3094a7 0x154c2a6886310da 0x21c429b874b10de 0x1d2e05a88470282) (w 0x28c606280cd0d21 0x65414486a10242 0x1bb45298209034e 0xbac174829d07fe))) (q (q (w 0x116c2488144834f 0x5161e7807f07de 0x21b41ad8343165d 0x51434881cb15aa) (w 0x1b1c36686e915fa 0xa144378a310242 0x24c0f381e10512 0xa740fd814110e2)) (q (w 0x21cc17583e106a6 0x1540d387470e5e 0x217c3e48847016a 0x29520a2c6d310ca) (w 0x2d4423829d0332 0xa7408583e68397 0x48a085c0b5108e 0x1b3c0e5810b0332))))) (q (q (q (q (w 0xa740a282090dd6 0x69c3b6872f0e96 0x1f2442380b500aa 0x1a82085c86510be) (w 0x69c3b6810b164e 0x217c43282e905d6 0x211c0a088710f92 0xa52085c0b500aa)) (q (w 0x2afa0a2c20909da 0x2b92085c0b50216 0x2bf416080c1049a 0x1bb417f81210522) (w 0xa7438a83ff12ba 0x16142dc41a780aa 0x14cc27185a310da 0x79c3cb886f0a62))) (q (q (w 0x3f40a281a703be 0x21c43e5886b069a 0x21cc30283530282 0x211c14e874b00aa) (w 0x3040924145816a 0xc64387840f0cbe 0x11140cc848f112a 0xa740a281a787a6)) (q (w 0x21a405a8055108e 0x69c43541458216 0x211c14e81450c06 0x42c43480b500aa) (w 0x21c42c68a648217 0x211c08580b50282 0x42e2a580b50886 0x106a0a2c4630975)))) (q (q (q (w 0x2d4c35041a78bba 0xc1457581870397 0x1e5c38a86ed0726 0x21b42c285470b72) (w 0x14c429984e30b46 0x77c0f381e310de 0x217c43286f5052a 0xa740a088710f92)) (q (w 0x2d407e86030e96 0x61e4398605108e 0x61c485870b1129 0x12142674187816a) (w 0x135c27a4285887e 0x21b42fa85850a8e 0x41418c832f04b6 0x2adc33b84b7081e))) (q (q (w 0x24c1e989cb12e6 0x1124312814110e2 0xe4e30480b50212 0x108c18c83c907d5) (w 0xa141dd84ad06ce 0x21a421f84850f56 0x23dc4d487690726 0x664182870d0e26)) (q (w 0xa740a088710126 0x42c4318449108e 0x21ac304874b016a 0x6641424187830e) (w 0x61e0c388728727 0x21b42c285471741 0x103c23a8319065e 0x21aa1f3c093081a)))))) (q (q (q (q (q (w 0x211c1e483d307ea 0x21f4437445b816a 0x194c4fa85cb1456 0x3b440a848d05a6) (w 0x26a448e845b07ce 0x1c2c386890b0e92 0x24c2268199060a 0x211c14e814110e2)) (q (w 0xd0c0858863016a 0x2a5c43543e7830e 0x1c3438988f70a02 0x66421f8485112a) (w 0xa740a088710126 0x61c3c980b5108e 0x116e1f388690f96 0x15e42c289f110d9))) (q (q (w 0x116c1e48b22891f 0xf9c434814110e2 0x2d444a870d11ee 0x13b614e895288b7) (w 0x1240f385410411 0xc641a5836f10de 0x13b41fa83eb10d6 0x1eac1dd845b019a)) (q (w 0x23dc53b8769164e 0x1c3c389890b0e92 0x121444a870b0e1a 0x24c42f88650332) (w 0x211c14e814110e2 0x42c431874b016a 0xf9c43481870686 0xf9c43480b5087e)))) (q (q (q (w 0x21ac1e583f488b7 0x116c38584490e92 0x218c05a8847112a 0x21a40c383430216) (w 0x29d4591418787ce 0x9445a98a310096 0xf9e21f829d0bba 0x1c6c57a845d07d5)) (q (w 0x2d2c2c2857d0b6a 0x1a8434e8717077a 0x1ba437d891d11ee 0x1da426a83930dfe) (w 0x66421f84850e02 0x21943808769164e 0x21c404987c910be 0xbac174829d0282))) (q (q (w 0x2d40858847030e 0xd2c23f8abc88b7 0x3f4437886b0892 0x294c091854101e6) (w 0x13c593876d07fe 0x181414e814110e2 0x61c439843f0332 0x1d2c0858863108e)) (q (w 0xd2c23f4501816a 0x294c3c285208a67 0x14cc437854109be 0x49407982891462) (w 0xa743e4885f0246 0x112430280b5108e 0x3342c283268afb 0x11745668b4b07d6))))) (q (q (q (q (w 0xe4c26a84b3077a 0x197c47b891d0eca 0x121421f81990d92 0x2c4c518445d8ebe) (w 0x150456e45b5853a 0xa24488853310de 0x299c0578aa701e6 0x15f4024804b0b6a)) (q (w 0xd1c224862508ba 0x181414e809310d6 0x1c5c22d8485087e 0x21cc0cc86a107ce) (w 0x2d43a5810b10c6 0x1c8c42f814110e2 0xbac17485010d3a 0x1f244328847030e))) (q (q (w 0x2a3c2838a96815f 0x79c0f083491462 0x2bc14e80fd0526 0x116c242843f0126) (w 0x42c0cc86a107ce 0x217c0a08871016a 0xba4280869d0e46 0x2194423818705d6)) (q (w 0x25943d540af8f92 0xdb41b583bb0632 0xd2c22e81230092 0xa2c435886f0892) (w 0x2bc2e786030c02 0x1404350869d0e2e 0x217c432843f090a 0x50443880930f92)))) (q (q (q (w 0x66417582e9053a 0x42c4318847030e 0xaaa057c0b50e96 0x103420983d50656) (w 0x205438d80ed0ac2 0x11d424684790912 0xa2e433885f10ca 0x21b42c282d11691)) (q (w 0x21b21f3c093065e 0x2d242bc85850a1e 0x17bc04983e705a2 0x116e1698b4887cf) (w 0x3b41fd8815091e 0x9921fdc09304e2 0x21ba22ec25904b6 0x9ec27481bf1446))) (q (q (w 0x1264155845d0bea 0x2d2416082d3102a 0xcac43688610b0a 0x1034207832f0662) (w 0x24c43383fb07ce 0x66414e814110e2 0x2bc434844d0c56 0x1d2c05a810b10c6)) (q (w 0xf9e42388730c0a 0xfd43a9843914a5 0x21b443583430a8e 0xcbc1e483d30f42) (w 0x13c209840d00c6 0x1c35080ed011e 0x12345c9828b102a 0x21a422683e708ea))))))) (q (q (q (q (q (q (w 0xba41758199015e 0x1d2c0858863030e 0x21c443387c910ca 0x2d408488470282) (w 0x176c29040af83f6 0x1d3c4ae86dd0526 0x1482085c6010ea6 0x17742ec829316ae)) (q (w 0x10ec1a2810b0836 0xa4a0c3c60101fa 0x5fc082426b84d6 0xf9e0fe81208517) (w 0x7860f181e11201 0x48c2df86df0d99 0x264c37a43fb832e 0x140647f86cc891f))) (q (q (w 0x23dc24289c31645 0x1d6c2594507923a 0xe4431886330d32 0x62426a8b490ca6) (w 0x247421f8485050a 0x1da4387865f0e1a 0x6260cc83070e26 0x21a42228b711481)) (q (w 0x20bc16884150312 0x21c442380b5015e 0x219442f80930282 0x2a0c2618b8a850b) (w 0x14dc2aa8b7f1692 0x6244348445050a 0x1f2442f8865082a 0xb445b888470126)))) (q (q (q (w 0x2d40cc80af105e 0x48a0c4c14110e2 0x62443580fd0872 0x664183870f0cbe) (w 0x21c416880b5108e 0x271c05a41898282 0x2a0c1df8862850b 0x219429b8b7f0aba)) (q (w 0x21c404987c910be 0x2bc41788470282 0x2bc520882e8723 0x34a1c8c3910c0a) (w 0x1b0c17486f504a6 0x12342448735131e 0xefc38384d5095e 0x13408f81991732))) (q (q (w 0x218c07e88e100a2 0x10bc222844d10d6 0x217c43283e10722 0x62442380930f92) (w 0x247438587491216 0x1da4387865f0e1a 0x2d40cc82850e26 0x24c2026c14110e2)) (q (w 0xfac17482eb06ae 0x172c2ea8291012a 0x27d426a80cd021a 0x10fc24285070ca6) (w 0x1da40cc804d10d2 0x1c4c48588f7123a 0x2194142870b0e1a 0x211c0a088710126))))) (q (q (q (q (w 0x1360c480af016a 0x24e1e984450819 0x21c4168804d10e5 0x1114315404d8282) (w 0x2d414d804c815f 0x175432b404d908e 0x2d648e88f707d6 0x28ac0f385db0a3d)) (q (w 0x4365d3865081a7 0x138c51782471541 0x4d40ba81308283 0x1a3438c83248313) (w 0xe462408a98850b 0x3d412983e70525 0x10c30688fc87cf 0x12061c287870626))) (q (q (w 0x2692164c2c9055d 0x9140de451f83a6 0x110c09241bd8482 0x2594265424180aa) (w 0x16d640f8a9e8afb 0x27e107809f0421 0xb1c5158a0b0ca5 0x17e45144677849e)) (q (w 0x66414f82408d3b 0x157403082148483 0x215414d88068d87 0xedc33e46c78c12) (w 0x27640fc46eb8772 0x1d2e47584ce8e5f 0x1d7e26c853909ed 0x189a3e4c5f70b0a)))) (q (q (q (w 0xa6c42e47cb8d12 0x102c06e8310908f 0x1aa43e4485f881a 0x1b1c5c6885490c3) (w 0x1dd2363c2970536 0x11d433747758bf2 0x121c562881290c7 0x178c4b0486b88ea)) (q (w 0x73c596487d8bce 0x204c0b3827504ee 0x23f60ea8a7e91d7 0x23ac12c8789165a) (w 0x23ae40982dd02ce 0x190412b82d90571 0x12443a283ee9203 0x25a3a2c5f90196))) (q (q (w 0xb943e28a39162e 0x163432c87b50dee 0xb9624285f905a2 0x204c3e2c2d704ed) (w 0x12bc172804d04ae 0x304066838f0962 0x2c9c56b87ab0726 0xc0c57b8b2307d6)) (q (w 0x1ecc38a87410ed2 0x1d1432c87b50f5e 0xf2c21a858d05a2 0xa6c24285f90332) (w 0x92c10a42e5852e 0x1a24172885a8e8b 0xa5c42386050c4e 0xb96363829b0aba)))))) (q (q (q (q (q (w 0x1a1a363c5a30b75 0x2e6c42949539512 0xa5c14d82e5144e 0x23f607488fc85cb) (w 0x1d724b0c259134d 0x258c4b2c1cf03aa 0x24b40358ba8934b 0x34410c82210326)) (q (w 0x28e2035c6c10d22 0x13040cd85bb046a 0xa0408083030326 0x1c7c1a48a8f082e) (w 0x1f24010832100d6 0x8cc117894f07d6 0x1d0415986df0ed2 0x1ecc3a487150dee))) (q (q (w 0x1ea43da87af0f62 0x29c2c282d10cb2 0x7540eb87911012 0x1ee440081bf039e) (w 0x12142fc83cb0ff6 0x8ec125406b8c06 0xd410882150136 0x96c12c879100be)) (q (w 0xfac060831904f2 0x201c1e5855d129e 0xd624285f907a2 0x196202fc6350099) (w 0x1d043d782d10b1a 0x12143fb806b006a 0x1a24217880d0bf2 0x2e6c3138b65100a)))) (q (q (q (w 0x201c2ae83530c0a 0xd614b83d105ca 0x9dc0e781d51609 0xc43c8406b94fe) (w 0x147c2f8825b0a26 0x26e0eb806b04ea 0x29e0c984870e95 0xd61728035101d)) (q (w 0x193a080c14b057d 0x170c32a421992d2 0x17bc20844c18cb2 0x1f22075ca0d01d6) (w 0x9e232ac585167e 0x196627d80c1037e 0x83e107809f0495 0x2d82360c29b1099))) (q (q (w 0x6642a2874b85a2 0x24b614d8857077e 0x1f224d3c29b10b5 0xefc2c2854513de) (w 0x1b0414d885710b2 0x270e0eb81bf006a 0x259e26a89670981 0x2aca4ecc191091a)) (q (w 0x16fc5c7878d0ba6 0xefc2fb85850a8a 0x24b417b88571417 0x1b040df81d70536) (w 0x36413c492d806a 0x2dac5c74a4184b6 0x294e2fb829b05ae 0x294c13e89611659))))) (q (q (q (q (w 0xa5c4ec88131482 0x294e2c283bf0536 0x12143d580b50ec5 0xcec2bc88530bf2) (w 0x144c28887890632 0x2d62f8825b04b2 0x17e43d585070ec5 0x10243c445078332)) (q (w 0x214c07780dd080e 0x2d413c80c10a0e 0x6641688a5310ae 0x10bc14b829b077e) (w 0x18ac36089a7125a 0x1a243028035052e 0x215c2218a528a0f 0x1b044e1829b05a2))) (q (q (w 0x156434489a7006a 0xcfa283c5070aaa 0xcfe207840d073e 0x13d4354c6a90981) (w 0x103c206831908ea 0x17e02f86508f57 0x139424f84990011 0x3ae506833b01d6)) (q (w 0x24b648e858d0981 0x18ac21784d50ec6 0x12143984a55877e 0x23dc48e8a9294cb) (w 0x29961df8a6494eb 0x259e246819312cd 0x2a4e0e781d50629 0xf5c54985f304f1)))) (q (q (q (w 0x2a762fb87ab1533 0x1da449e84ad09a1 0x130421b87b3100e 0x1fcc246819312ce) (w 0x29944028a9d01da 0x17dc1df87bb052e 0x202c1a784d90b0a 0xb443dd862b0aaa)) (q (w 0xd43ff8545052e 0x13431a8b8e953b 0x1fcc076806b05ae 0x201454e842f12ce) (w 0x15142fb858514ca 0xb4401a87ff077e 0x2c1c13c4a9d852e 0x17e440280ed01d6))) (q (q (w 0xb7c2c68a410ee6 0x2a7e0eb880d1006 0xb44246819314a9 0x23d43a24a558ab2) (w 0x1084343802b0e8b 0x20642d58387069a 0x83c2cf81f10c86 0x2aa42898a150742)) (q (w 0x2a7c29f880b09c6 0x290416b804d0c6a 0x26c5da8a550fe6 0x2a7440481d70ab2) (w 0x1ffc40683bf05a2 0xa5c34485070f76 0x239204dc605006a 0x141e2fb84850d52))))))))) (q (q (q (q (q (q (q (q (w 0x26c5d18a9d1011 0x12e247ac2970c0a 0x285633f867d0302 0x23924f7c3bf13dd) (w 0x21242db48e58bf6 0xe2424b8b6e9093 0x19f40c084b906fa 0x212452ac5a30cfe)) (q (w 0x266c40385ff068a 0x14dc4f788e5100a 0x136414b86050c4e 0x1ffc1df863b1012) (w 0x23d440688090b12 0x202c3028ba3006a 0x23d614b809b1276 0x1ebc3a082b31669))) (q (q (w 0xefc4ec46578cae 0x16ca54ec44313b3 0x168c3394a9f8196 0x6641df8b5e954f) (w 0x23d256ac5891567 0xf7c2fa49a7934e 0x836015820c95bb 0x19ac33682dd0949)) (q (w 0x16bc1bf83890ad2 0x18ec340867d0492 0x2c1614d885295eb 0xc741df8b2514b5) (w 0x13363b284cc960f 0x2c1c1af81170e52 0x296a08bc3bf063a 0x45c08c811b1362)))) (q (q (q (w 0xa6c4354117877e 0x2bd42568b05022e 0x10bc3138537088a 0x18ec14b86050c52) (w 0x46614d8854822f 0x214c1df8a5511bd 0x13642ff8345153e 0x2e8c14d885911d6)) (q (w 0x18ec30286270a6e 0xa5c49d81170232 0x23d401a89a70d82 0xa6c42b41178136) (w 0x2e8c08b88f50237 0x45e14b86050136 0xd143b8810f1585 0x43e47285ff0b66))) (q (q (w 0x2c14087829b10b1 0x17a087c6c10232 0x43a02fc2c105ae 0x14dc49d88f5006a) (w 0x26c314842f0c4e 0x45c2c282970c0a 0x270c52986c0821f 0x10bc49d88f5006a)) (q (w 0x181404d86290c9a 0x4661608117052e 0x3bc3b782d313b1 0x25844b18a7f01da) (w 0x43c08c86c11386 0x10bc49d88f5006a 0xa5c302809b0c52 0x54a087c1170b0a))))) (q (q (q (q (w 0x2c6c18e85d30baa 0x17dc3608b05090a 0xd408784450b0a 0x10bc313853711ea) (w 0xa5c302809b0c52 0x26c5d1811b022e 0x26e47a82970c0a 0x2142087c5fb09f5)) (q (w 0x1eea08bc8030536 0x212a08cc7c70536 0x1824057411b8a76 0x8ec27181f8815f) (w 0x2e5401882150a26 0x167a0a9c007004e 0x101c230435f8ad2 0x178c0a985130a22))) (q (q (w 0x15b45d181d707ee 0x26c42341538ab2 0xc4058831687ef 0x842230c40b081a) (w 0xd32032c09f00ca 0x15a4334409f808e 0x138c29585b106fe 0x17644948512869b)) (q (w 0x165c33645b389ae 0x156e2ad88ec8cd3 0xd8e2168363084d 0x109e0c0846b0975) (w 0x12ee26c853b09ed 0x1d72360c29f1291 0x212e0b3896111fa 0x1c3c18248eb8546)))) (q (q (q (w 0x4c008875c91db 0x150c0c348f59176 0x27419780669253 0x35c097840f0262) (w 0x179407980fd101e 0x181430488cd144e 0x2760f3884480cf 0x102a06bc1e71251)) (q (w 0x1c3423a89a91606 0x17dc2c289491692 0x9ea494c18f0bca 0x258c06e82a303ba) (w 0x252630285e70eba 0x211438781c91329 0x265614b82a3060e 0x21140df829916ed))) (q (q (w 0x64c4ca896104ea 0x181c46b8a270bce 0x234c4a489a78c0a 0xe8c24b88f50b2e) (w 0xb3c2f0866f0cda 0x234a4a4c6051056 0x9d43ae81d3134e 0x179c4a4861512c6)) (q (w 0x2526302882b059e 0x14f408f850109ed 0xa7426c85f70b22 0x211407e84390322) (w 0x74c0e7880f11a6 0x1d7406080e7037e 0x179c4b1827704ea 0x233430388d7144e)))))) (q (q (q (q (q (w 0x252446c882b0c12 0x14341b545018c0a 0x12446989bd13e6 0x35c51a8995114a) (w 0x203c0c980fd0872 0xa8c30d82a5108a 0x178c28082970c32 0x233430388d7144e)) (q (w 0xb3c3f887930c12 0x47a280c6051056 0x1c3c4e349499476 0x64408f89958cbe) (w 0x22942c689d8934f 0xb9614e884505ca 0x203c07e8439134e 0xb924d3c0c101ce))) (q (q (w 0x13f2172c1090872 0x1aa626c85f70d52 0x181c46b81d711a6 0x103c18c81bf0c0a) (w 0x21124d8c5e508a2 0x12344d889c38532 0x179c13c82e5101e 0x233441582cf134e)) (q (w 0x16343028a270c12 0x1d242ea83f485cb 0xd1425d8771167e 0x113422888a5101e) (w 0x17dc3548319081e 0x181c46b8a270bca 0xfd63028609119a 0x12ee45280d7101d)))) (q (q (q (w 0x1be2354c44d08a2 0x130420d87a90bba 0xd1421b85430216 0x103c033832f114a) (w 0x21143ae81e70d52 0xfd446981d703a6 0x123430388d70bca 0xb3c4d38279037e)) (q (w 0x289c30488cd1056 0xb942f385fd0c0a 0x2df419f42e58b1a 0x203a2eec5e5081a) (w 0x23345138451128e 0x177237cc6050c12 0x203c073827903ae 0x7dc42286f9128e))) (q (q (w 0x236416c88730326 0x233451385e705ca 0x181441582cf0c12 0x107c43942e58a02) (w 0x24a446c45dd85b2 0x234c26c853d0bba 0x64c06b88a5137a 0xa941368845101e)) (q (w 0xa5c30c82a30c36 0x289c2f1850105ca 0x1824466860711ae 0xb96302882b059e) (w 0x140631a82e30ced 0x1bfc20d86dd1619 0xd62085c2930216 0xfa22eec3bf0a7e))))) (q (q (q (q (w 0x4c21f4c0fd0872 0xb92051c36d0146 0xa8c4a8467781da 0x19de0eb86771253) (w 0x16143d582c111d5 0x181c46b84d90a72 0x103425088d90bee 0x234c17285e5089a)) (q (w 0xfd24a8c6050cee 0x254445243f58b22 0xa8c13c49518c0a 0xb940768950934f) (w 0x1144070833e92a3 0x66437c49b18bca 0x36c19f88eb0582 0x203c2f281cf0eba))) (q (q (w 0x19dc4a883531362 0x24a206dc60505ca 0xb9443980db01da 0xb5c47540db8c0a) (w 0x36e172860501b6 0x128446c85f716a9 0x179414e86a9081a 0x233430388d7144e)) (q (w 0x181406d88450c12 0x236233bc2e501da 0xb0416e847507ea 0xa942288277081a) (w 0x234c0768677101e 0x6fc17285e50bce 0xa6408543f58c0a 0x9dc16b8873049e)))) (q (q (q (w 0x74c152875d00ce 0x289c0f385fd0bce 0x181c46b8543068a 0x229421b80db108a) (w 0x1794070840f065e 0x1824466845105ca 0x18a033c3f50c0a 0xcbc1b3836b0142)) (q (w 0x35c35488a50aae 0xfd4033880f053a 0x233430388d7144e 0x21143f887930c12) (w 0x9e2033c60501b6 0x203c07083f5854a 0x181417285e70cee 0x35c452467780ce))) (q (q (w 0xa944de84ba8df3 0x3b413c82970c32 0x235c51385e70bc6 0xb9430488cd0c0e) (w 0x234c03380db108a 0x1aa2033c6050cee 0x203c0ea8845053a 0xcc017840f08a2)) (q (w 0x181c46b8a270bca 0x19c3028609119a 0x203c19886f881b7 0x186c1528845081e) (w 0x3bc13c8929052e 0x235c51385e50bce 0x181430488cd0c0e 0x41a033c0db00ce))))))) (q (q (q (q (q (q (w 0x257c39340db8312 0x106c141811a820f 0x6261a287491222 0x1cf43b8865907e1) (w 0x17ec26c831d0312 0x179c29b855911a6 0x181c46b8a270bfa 0x231421982970796)) (q (w 0x181430488cd00ce 0x6243b884fa8507 0x75c46984d90a76 0x149c46942e5837e) (w 0x38c1f8873d0312 0x178c17282790182 0x235c51385fd0bce 0xd4c14b83cb0c0e))) (q (q (w 0x233403388c50866 0x62614186050c12 0x17e4469887d11b1 0x181403388c50bf6) (w 0xc7454588d285cb 0x18b417281890632 0x19c46285e30506 0x92a141c605052e)) (q (w 0x5e4361823b014a 0x75413c417983ae 0x12ee1cd82e581c6 0x1574030836d02f2) (w 0x1e4c2f38283114a 0xa5c03386050fe2 0x18144078a271386 0xa0e14c8a2682f3)))) (q (q (q (w 0x234c2fd831d0311 0xa5c03388c502a6 0x7e20c4c605114a 0x17450b82150476) (w 0xa0c0c48844842b 0x3543ae41898c0a 0x184c22981888477 0x5e6302880f02f2)) (q (w 0x1e140c4c6ed0409 0x21140f385430a42 0x17142fd88d303ae 0x19c4628a270bfa) (w 0x182446688a5068a 0x6fc302860711ae 0x15e43cf882a8507 0x19c462894305ba))) (q (q (w 0x229430388d70a86 0xb0426045e58c0a 0x236424280ff0b1a 0x1d7406a82770bca) (w 0x1fbc2f381d303b6 0x231430488cd1172 0x184c30b82a500ce 0x235c2a18a2703ce)) (q (w 0x181422988a50c0e 0xc74489811a81ff 0x150c07f88d309b2 0x231451385fd03ce) (w 0x114c452834500ce 0x181c46b8609119a 0x29ba07fc1bf0c0a 0x1de43a4872b124a))))) (q (q (q (q (w 0x14ec18e84fb0ee2 0x21140eb88d309b2 0x17f40df828301fe 0x5e403388c50796) (w 0x114c4528345085e 0x235c30488cd101e 0x46a07fc6050c0e 0x54c10888d303be)) (q (w 0x178c2934283914a 0xa0c04e811a8bcb 0x234c531873d1222 0x38c093882b0bca) (w 0x3fc13c80c101be 0x184c22988a5068a 0x289c2fe85e70c2e 0x1824466860711ae))) (q (q (w 0x203c1528067118a 0x844422409d8c0a 0xd6c0ef81e70092 0x1d0c48886bf0236) (w 0x14ec18e83f10e7a 0x38c2f288d30bf6 0x17f42f382790182 0xd1415283cb144e)) (q (w 0x2294219860711ae 0x18244668067118a 0x30409840ff8c0a 0xd6c1f880f30092) (w 0x1d2439589250836 0xc7427d87710ef2 0xf2c2fd84d90a76 0x4ba08dc433068a)))) (q (q (q (w 0x49e18380f30306 0x29dc3a4870f0836 0x9dc16082050dc6 0x1d740f3854301aa) (w 0x75c0e981db108a 0x3fc0df811b11a6 0x179c45283450866 0x181c46b8a270bfa)) (q (w 0x233403388c50796 0xa9404e81790c12 0xa4a07fc605101e 0x29dc2ed870f024e) (w 0x242c0f382050a42 0x1245b141279222 0x1b8c3858203060e 0x236424889f48423))) (q (q (w 0x13416b82d91056 0xa4c37282e3123a 0x1240798203052a 0x8444858135025e) (w 0x28a108c2a50582 0x29dc16b82030092 0xc1c0fb870f009a 0x9dc16082110306)) (q (w 0x21143ae81e701aa 0x179c0eb81d303b6 0x181c46b8a270bfa 0x19c46287f10f26) (w 0x203c152809d02f2 0x28e0df80ff0c0a 0xb6446c85911445 0x754030839a83ef)))))) (q (q (q (q (q (w 0xa0e2fd8b548423 0x84442288d3118a 0x181c46b8a270146 0x5e403387f10f26) (w 0x3fc302880f013a 0x93c1718aae8147 0x7dc10388730dc6 0x1240e4853d03ce)) (q (w 0x2314469839b0bf6 0x81e4fc84c083ef 0x23642fc849107e6 0x144418c85790cca) (w 0x23141e585e30a26 0x181430488cd00ce 0x7dc42242118582 0x20ac108839b00c2))) (q (q (w 0x9d406080df01c6 0x18b407f80a304f2 0x181c46b8a270bce 0x5e403387f10f26) (w 0x274302880f054a 0x13642c489b68147 0x15b42ae88d3114a 0x5e414140ff8a6e)) (q (w 0x9e406080ff108a 0xa9404e80a30c22 0x233403388c5101e 0x235c51385e70c12) (w 0x194a0fbc6050c0e 0x24443d785210ba6 0x12441f7873d0e82 0x42c02489be8423)))) (q (q (q (w 0x107c127873f0306 0x42e0f382d910e6 0x42c46c85f90421 0x155c45283450866) (w 0x21140f381f711a6 0x37c160882b01fe 0x179c13c82750182 0x181c46b8a270bfa)) (q (w 0x233403388c50796 0x203c15281790c12 0x184429b809d0c0a 0xb04093410b8146) (w 0x35410282770dc6 0x234c0e981db0eba 0x17f42f383450236 0x19c4628609119a))) (q (q (w 0x27440782a502f2 0x42c0df80a30a6e 0x181c46b8a2703ce 0xa0c46941278c0a) (w 0x49c452855703ef 0x231430388d7144e 0x28c302817900ce 0x234c08d88a4824f)) (q (w 0x49c422856d0aba 0x28c308810b037e 0x235c2fe82a5013a 0x231430488cd0c0e) (w 0x276302880f00ce 0x2292051c77d0a45 0x1b84452410b94a2 0x21140f3829d030e))))) (q (q (q (q (w 0x186413c80c101fe 0x179c29b86110c2e 0x27430388d7144e 0x19c4628609119a) (w 0x3da07fc605037e 0x1a7443940f78922 0xb7416b88d90237 0x304065827b1056)) (q (w 0xa7403388c50bce 0x6fc3028a27013a 0x93c13583f0824f 0xb5c46c88730bf2) (w 0x1a445a2417985ba 0x242c1ff83e7052a 0xfc4027873d0e8e 0x7040e3829d166e))) (q (q (w 0x2b1424d88f4830f 0x17e40c342118b2e 0x9d430a821111b2 0x17f42f085e702f2) (w 0xf2c45c87ef1126 0x19c462843501fa 0xcb418c851103ce 0x6fc07f85130666)) (q (w 0x22940e488d30bc6 0x233404e829d01ae 0x289c30388d70c12 0x1aea0bcc1270c0a) (w 0x63c0c3811f0b8a 0x20ac0e381c10a82 0x144c18c812702f2 0x79c14e81c911a6)))) (q (q (q (w 0x1fbc44985fd0bc6 0xf2c30388d71172 0x27421a8a2701fa 0x19c4628609119a) (w 0x49e07f8605037e 0x93c171848f023d 0x20ac1fb8873031e 0x3f408482dd05b2)) (q (w 0x13642d988d282f3 0x1bd437d88f70d72 0x21cc12782e30c6a 0x17f407b882b133a) (w 0x3f41e5860711ae 0x5e446c85f901fe 0xa8c13a89290182 0x49c42281bf0bce))) (q (q (w 0x1824466809d086a 0x181403388c5144e 0x1814093884507ee 0x46a07fc09d0212) (w 0x17e407b882b133a 0x9d4060817911b2 0x3f41e585e71252 0x231430488cd086a)) (q (w 0x27414d860500ce 0x177a07bc2a3144e 0xb8c31a86f512ba 0xb5c46c8873049e) (w 0x46e14d88eb05ba 0x63c08f8ab90d91 0x136408d882b0196 0x3dc0eb88d30bf6)))))))) (q (q (q (q (q (q (q (w 0xf2c30388d70bfa 0x1824466843501fa 0xa6c3028067118a 0x18144228a27013a) (w 0x1c043678a6681ef 0xa6c03388c501fa 0x289c30488cd013a 0x12c0e5411b8c0a)) (q (w 0xa6c0908ae3024f 0x49e02781268243 0x48436686e90406 0xa4c14a82e905d6) (w 0x22e43f788930236 0x235c07b81e7086a 0x3f407f829b0c0e 0x231404e8609119a))) (q (q (w 0x18142fe8a2700ce 0x48c53982028237 0xbac3508127032a 0xa4c14a8b5305d2) (w 0x150410241218536 0x48437f86e902f3 0x224c2fe811b019a 0x10d407e88b90fde)) (q (w 0x79c07f8067118a 0x233404e829b01ee 0x289c30388d70c12 0xd1c57740678c0a) (w 0xf3c34d87230e76 0x2447a409d879a 0x11c1a740f79176 0x46e023835081ff)))) (q (q (q (w 0x29e2090c0470f25 0x95c22e4187808e 0x72e43382aa832b 0x1d62108c4e91031) (w 0x37c56f426b8c12 0xaae0768b108507 0x1b0a196c6071651 0x4241fb4333854e)) (q (w 0xd4629d88e4869f 0x1fa06bc29d01ad 0xa7c571407f84a6 0xe6e14f8afe86b7) (w 0x2cea1f3c6331665 0x153c0a043f18bee 0xb361668a4c8283 0x11fa1f9c55b1465))) (q (q (w 0x207458543f78c1e 0x1176305853287ff 0xa1219ec0070679 0xb4c4b342858612) (w 0x123e2fc8a7488ff 0x1952230c5ef08c1 0x26bc3d045118bee 0x156e2fb8b408a67)) (q (w 0x34a2b6c2990e05 0xc3427640d38c02 0xf601e81e0861b 0x4320f0c3af1751) (w 0x17dc5c744ed8bee 0x25e1d580968b67 0x1402283c53b0a0d 0xe409345018532))))) (q (q (q (q (w 0x177e2a588f8824f 0x2e221e1c54b0785 0x17e432b45e18a7e 0x179614e8a688bc7) (w 0x2642308c54b0f7d 0xf141fd461395b6 0x18562fb87aa87f7 0x166e2cd837f0b41)) (q (w 0x16861da83b90a5d 0x191c32186450395 0x1fe062807e8397 0x2aaa062c2a302a5) (w 0x7242ef415385a2 0x17862fc85e08bbf 0x29921a6c6070699 0x13c1fd46198bf2))) (q (q (w 0x4a424b866a87f7 0x18b603386248c37 0x5fc19f80050209 0x4161e9893d156e) (w 0xb8c34086470099 0x277c516465585c2 0x258447e80148caf 0x264c148465982ce)) (q (w 0x1aa606f87c48cef 0x163c35cc4890981 0x15be2b786928b1f 0x1a4e325814f0571) (w 0x48a35dc6490f59 0x2be235fc197009e 0x74c13d46c384b2 0x1aee11586ba8d9f)))) (q (q (q (w 0x2cb2370c33b0f49 0x1ba613e827504b2 0x177e2fd831d0bbd 0x25da37cc44d11b5) (w 0x95c13b46fb86fe 0x5a404c80728dff 0x6c348407382ca 0x1942380c3b10d42)) (q (w 0x19ba381c5c10b96 0x18ec391c66d0746 0xa8c49d47278d12 0x112c229809e8e57) (w 0x151c2a5889e8eb3 0x102c0ae840e8ef3 0x20fc29c88408efb 0x151c2a088ce8f0b))) (q (q (w 0x154c08d47858f0a 0xa3a1b7c36f06d2 0xa323c9c5db0b9a 0x242c146c2950ba2) (w 0x17e42fb88be852b 0x1e8615189608ba3 0x9da3d5c5531541 0x1eb607684130c42)) (q (w 0xb442fc84851691 0x2bc5cb809e8f7f 0x7460e8895a9033 0x74243ec54513dd) (w 0x38c39941d189ce 0xb643d048db81aa 0x23ae3048a5891cb 0x1a1a47ac18f128d)))))) (q (q (q (q (q (w 0x72e17082e30396 0xed41dc86070955 0x96429581f891f3 0xed404583b90be2) (w 0x121435b83509227 0xcc403146b78bee 0xecc2268367135e 0x7d2492c3b50106)) (q (w 0x181c29585a109d6 0x16861da808b0772 0x9da494c1e70519 0xee40e5494385b2) (w 0x156a0e5c3b706f2 0x191c17a455b85a2 0xedc1dc86830dd6 0x22ec033808b0112))) (q (q (w 0x1bae2a688f88d07 0x7d247ccb5b0b79 0x27e432741b5836a 0x17e418e858507d6) (w 0x256e071827c92a3 0x22a24afc25703dd 0x121418c85b50f5a 0x13042768475091a)) (q (w 0xbfc38689a9123a 0xe0c1bc88bb0396 0x23bc02682570702 0x22ea276c5f70b0a) (w 0x259e34187ad8d12 0x17242eb84c702a5 0x1b7c51584c10b7e 0x1c34388890b123a)))) (q (q (q (w 0x22ec0e582ff0e16 0x214414c858d0a82 0x19c4b388b705a2 0x22bc29b84ec898f) (w 0x131c45986eb0b42 0x22dc16888510532 0x19c34181fb12ce 0x22641df8a82898f)) (q (w 0xea414c85a10aa6 0xb040fd88790faa 0x22bc2fb8547098e 0x22bc2c488510dd6) (w 0x1eb445b43a98dd6 0xea634183a90b43 0x17dc428829916a9 0x22a23d6c3a91166))) (q (q (w 0x2dec49288031642 0x2cc41df88990aae 0x131c160806703f6 0x22bc1d488b30a82) (w 0x1f5643386350f5a 0x76c43cc3d70629 0x29844bc892583a6 0x25de152845112ea)) (q (w 0x200c0cc841f10a1 0x22a416f80ed12ee 0x1f6443387d50bf2 0x22cc26380670d06) (w 0x1eb4457864d0752 0x1eb624684c08753 0x25da3eac70d123a 0x72c17e47d981ce))))) (q (q (q (q (w 0x22ec42881930532 0xb5c2da858d0faa 0xe041c183790752 0x168426382c100ce) (w 0x163432843a98d06 0x168601e8292898f 0x2d3a401c345082d 0x186444c4977889a)) (q (w 0x20e40eb89a68c33 0x13024bcc2570752 0x16d4246819313f6 0x1614151827705ae) (w 0x22ec0e58979115e 0xe041c1837904ae 0xe0642883a91072 0x144445985550a55))) (q (q (w 0x17a42f68279037e 0x18d415183b50772 0xea441c838110ce 0x25e434388ba92f3) (w 0x22c17a83b70772 0x1cca044c3810112 0x96412d891307e6 0x156415182790be2)) (q (w 0x22bc1d4883903ae 0xea441c40898112 0xbfc0e588ba8703 0x83c0e881f88753) (w 0x22c1c183790b3e 0xa8c37583810ab2 0x7e6326838103ae 0x2241d488db022d)))) (q (q (q (w 0xee4196860703e2 0xb444288381076a 0xefc199889883e3 0x6fc03383a9022e) (w 0x22cc29c87c90ee6 0x1ebc38a82b303e2 0x16141c086510f6a 0x21440fc88af0bee)) (q (w 0x22c041824b05a2 0x22a454386188107 0x45c07180e70682 0x16141c083b306f2) (w 0x19c04481f9115e 0xb5c40f408b85a2 0x22c17f84ed0faa 0x7e445785850a72))) (q (q (w 0x72c31a88670d06 0x214404180671176 0x39c454408b85a2 0x23dc147894f022e) (w 0x1c2c386842f1216 0x15540f881df0c56 0x30404588b3065a 0x22ec03381cb0112)) (q (w 0x20c2eb85cb0baa 0xee416888510546 0x1ada041c381076a 0xd142ee40898b0a) (w 0x45e00e89308117 0x20e0418967116d 0x16da0e5c8f90609 0x25aa0f8c3511356))))))) (q (q (q (q (q (q (w 0x7e62aa8607054e 0x83e46580931185 0x128424b849d0b69 0x127c24c8ae8865b) (w 0xaea199c8c31052 0x27dc45143518892 0x24c463437991aa 0x16242a389c08703)) (q (w 0xea62a384f68707 0xe0e2e685c10705 0x20d21d9c46d0be9 0x84a1dac5550aa6) (w 0x2cf21dbc0a1014a 0x13d21dcc5450b0a 0xc4206449f91fe 0xe2c56c44ed8816))) (q (q (w 0x20c54d80110012 0x216c30188ca89ef 0x16de24289508b6b 0x4a2e6c08313cd) (w 0x20c00840138106 0x2604180088023 0x2922041c08301d5 0x108a075c5cb0b82)) (q (w 0x11d4049428b8516 0x17bc1fe85148c33 0x1a0e256870687fb 0x4161e981050851) (w 0x232235bc5ff10a9 0x1ada375c8590c06 0x2ac418046b78c02 0x180c46347338332)))) (q (q (q (w 0x180c44e47d590ae 0x17fc413481f909a 0x11d420948399046 0x1ca40c884cc90a3) (w 0x6461df8443044a 0x20b2266c6b70dd5 0x180442d46eb8c02 0x15e44e6486791aa)) (q (w 0x231434488c29133 0x214618c88509153 0x262a44cc4751131 0x1bac42048af8252) (w 0x22de19884129167 0x273245dc4e70be9 0x1e0246dc49d0b32 0x1e0600880130012))) (q (q (w 0x23e600880130621 0x244e19d83350716 0x2400880130f0d 0x25e61ed85f492cf) (w 0x6824c5c49b0cdd 0x5940b481750132 0x191448985128133 0xf84196833282cb)) (q (w 0x5d632187b682d3 0x1452199cab7081d 0x128c56049918b2e 0x13a429a49938936) (w 0x157407f499d8b56 0x10f41f549ab8aaa 0x26be2e785c1063a 0x244a4d8c97b060d))))) (q (q (q (q (w 0xefc39649b78f6e 0xf9631d83e4937b 0x1daa4dfc54d0a05 0x270e00480110026) (w 0x3ae0c9897f01d5 0x25fe3fb8603100d 0x1e424ecc2e905fd 0xac19f49df8022)) (q (w 0x191c4b749e7881e 0x191425a868693df 0x190c322801293e7 0x2400989de93f3) (w 0xc6018851293bf 0x2b624efc49d13bd 0x27924fdc0dd01de 0x75419f49e581da))) (q (q (w 0x15341a64a1784f2 0x23dc1f18a5a869b 0x1a521f1c31d1352 0xf8c06380cf0386) (w 0x70e24388f714c6 0x206a1f1c3ad1111 0x11444104889868a 0xc7408a84fa944f)) (q (w 0x2eac547411589b2 0x1e8e18a87a289f7 0x1e6a516c0e304f1 0x9d2519c1cf03aa) (w 0x14f41f84a4985b2 0x109c15c4a4d89b2 0x294623883de884f 0x2562529c3bf1135)))) (q (q (q (w 0x13942bb4a558862 0x3860708a0e8aef 0x4ca507c0410261 0xc442074a5b833e) (w 0xb9402181cf1526 0x2986073813104f2 0x73c0eb8879067d 0x17402080e704f2)) (q (w 0xcc2074a6580c2 0x17e42804a69867e 0x76c3c44501890a 0x76c0e9875094df) (w 0x1c0d6863694e7 0x29d62718b390a62 0x127e3a185d3093d 0x19b24a6c2571299))) (q (q (w 0x6b41234a798a12 0x342123c5310a56 0x250a000c0010d8a 0x153453a40d184ae) (w 0x74c53746c58c0e 0x29be15280d09287 0x109a04ac09509a9 0xaec4e48a030be6)) (q (w 0x109e11c828e8577 0x1f12501c1e71549 0x1f1606f82a504ae 0x29d606f82a504ed) (w 0x282606f82a51411 0x18a2354c2570d51 0x5ec0a84a7f854a 0xc74083835882a3)))))) (q (q (q (q (q (w 0x94c01e41078a8a 0x64c1698300807b 0xadc0a882bc82f7 0xd660738a6e82a3) (w 0x38607085f31411 0x28261528609146d 0x13e627c85c509fd 0x204c16e81670dd1)) (q (w 0x18ac4d5842889ff 0xa9c30483db0206 0x162443e88848207 0x29ec4bd830287b7) (w 0x1e6c519895a8b8b 0x1ba615089611302 0x208a43ec4ad0af9 0x2a32442c81b07a2))) (q (q (w 0xeda537c5450b12 0xf1c04080a50e5e 0x1d044aa83ea814b 0x29fa1dbc7af0566) (w 0x112c504472f8d16 0xdb419580a492ab 0x296030855d132e 0xf5c13c81d7142d)) (q (w 0xdb60738a6514c2 0x258c4b081d50029 0x265e16082d104fa 0x2662504c5510a25) (w 0x13944c8499987aa 0x156415382149323 0x96c06a8278842b 0x1e003821481ab)))) (q (q (q (w 0x5e210ac5f104f1 0x2494207417983ce 0x27fe19789ff124b 0x249619789251421) (w 0x26044b2895b0eb9 0x22924adc2a112c2 0x3cc1ed813108a6 0x285e385890b0522)) (q (w 0x76c01488d30e6e 0x9640df82e30eba 0x29d413e8873049a 0x260414c80df0f8a) (w 0x76c13e4a61854a 0x147c3ae8a6581c6 0x2b840148a169517 0x93412c82e30eba))) (q (q (w 0x34413b81bf10e6 0x2a2c469829904fa 0x298441582a51302 0x229447488d6942f) (w 0x23dc53b8a63143a 0xb3c183870d0e1e 0x1d7412c8275037e 0x64c50b80c101c6)) (q (w 0xa640338a611056 0xa944c08a8b11a6 0x1ddc47488a4942f 0xbf446b87130ed2) (w 0x64c24382e3083e 0xb7416c882b10e6 0x19c14c8a170582 0x29862298b64942f))))) (q (q (q (q (w 0x1c4c3b48777114a 0x64c24382e30606 0xb7416c882b10e6 0x285c422895b0582) (w 0x3943ae4a1780ce 0x9dc2f9825914d2 0x298e073898104fa 0x26a4545c1bf09f1)) (q (w 0xc642f9870d04f2 0x104c20685890606 0x234c0c98a630cce 0x1f6441582e3058a) (w 0x246c070853710e6 0x11444ba80e706b2 0x19c1528a17118a 0x261a48dc85d0fe2))) (q (q (w 0x12142608b990b2a 0x22e444987ef0bf2 0x12142fc86530c66 0x297c422459585a2) (w 0xc9c0eb835506ae 0x1c6434d859111a6 0x31c503873b04f2 0x8c1cb84d50182)) (q (w 0x123c53b8769129e 0x1c34387871311ee 0x22e444987ef0b2a 0x18cc31885d50982) (w 0x194c31a887304ae 0x64c16884850bf2 0x74411d827886ab 0xb942c888d303ae)))) (q (q (q (w 0x20ac1aa8299108a 0x15e443987c504ae 0x121432984c10c6a 0x74615282d10bf2) (w 0x1f144158193060d 0x1c54168869d10e6 0x236446281d10f6a 0x211dc85d1236)) (q (w 0xab4157821f0152 0x21cc1718635049e 0x1fbc08481550f8a 0x42a000c2d11126) (w 0x9e41dd81d7150e 0xb7c0c9825709aa 0xc6401180011056 0xf2c4a783eb0182))) (q (q (w 0x21144ad8955119a 0x1d043b4823b0532 0x1ea43d787b30e0a 0x17e4242885d03a2) (w 0xa9448d88d9118a 0x42178a368003 0x6033891b054a 0x1cba054c2a71769)) (q (w 0x246c033800108a2 0x120c1de84d48003 0x1c8c54d84a48217 0x12c09241d18cde) (w 0xd5636986a08477 0x1aa241c5990ce1 0x17c413b406b8546 0x20604081a08b2b))))))))))) (q (q (q (q (q (q (q (q (q (q (w 0x24620d0c97b0601 0x248c0ac45c38b86 0x28e234dc2cf060e 0x2d4c2f246d38032) (w 0x1cee47b85c28e5f 0x24661e28a5d0609 0x197c3b480950249 0xaea04ac70f0e26)) (q (w 0x197c476491b8892 0xd3e1a7882c91db 0x120a491c9490609 0xedc32744838946) (w 0x336066823a876f 0x292211dc2d70cb1 0x121c34d465984ae 0x1dda34dc1990196))) (q (q (w 0x74c4f849498ed2 0x136429e89c092ab 0x27c60eb8a7292b7 0x285e40881d50edd) (w 0x20be41782d71021 0x34405b802f0629 0x194a51bc94d0cb2 0x10cc4014a3988fa)) (q (w 0xb4c49a4a498796 0x11c415e49358bf2 0xa644204a5d82a2 0x48425d4a5f90b2) (w 0x15745b280610bce 0x298e1a083688977 0x24d2539cb9500c9 0x13642ad4935923e)))) (q (q (q (w 0x2a1e3e288268ab7 0x2092547c0550411 0x195c57e4a938f8a 0x16242d18aca8caf) (w 0x1c344d481c90362 0x1c4436f870f14ee 0x176c2f24a9f8a8e 0x2aae06b8856954b)) (q (w 0x190432c82d914f1 0x2abe3038bae94f3 0x248a558c56b09dd 0xfca561c18f0196) (w 0x75c0328a73042a 0x47a032c5590546 0xa421f9c18f0196 0x8fc0da4a7396a6))) (q (q (w 0x8fe0908818836b 0x26723e5c6050f95 0x18145ba48198c16 0xf9630283e4933b) (w 0x11824f9c60d13e5 0xa8417244618086 0x39622780e485cb 0x38201fc03f07c5)) (q (w 0x17fc52440e188a2 0x113e2718a0887c7 0x40a1a7c29f069d 0xb1447a41038896) (w 0x280e29e8a0291eb 0x8ea0bcc29902f1 0x10f42f0423b8546 0x3ae16980ea8bc3))))) (q (q (q (q (w 0x1b4a1b6c2a106d9 0x114c25d46d38122 0x28262fb8a1e8977 0x4520f8c53f03e1) (w 0x65c04a41158bf6 0x41e2fd8106812b 0x2720cbc5490385 0x1804501409d8b9e)) (q (w 0x1e0ec80068387 0x12ea0ecc0390da5 0x14ec08a44bb8542 0x14ee0cd8918822b) (w 0x2720cbc5fb032d 0x175c148409d8796 0x14dc5bd87788da7 0xc0c4bd87769233))) (q (q (w 0xb144bdc4870326 0xc601885269407 0x287e004801315b1 0x195a05ec0bd14a1) (w 0x19dc1f946578392 0x6ec27746778536 0x14f42ad4a498aea 0x3bc06e87908ab7)) (q (w 0x10342f9827694a3 0x2b2e07684a105ba 0x13e410583570b7d 0x1c444d48a770dbe) (w 0x16240e4870d0e1e 0x18402e833e86af 0x2b7e019831080c3 0x17dc16885911435)))) (q (q (q (w 0x9641554ae3853e 0x412574c27d04ea 0x7ba577c4450c12 0xd7257cc25705ae) (w 0x217a1aec4d3150a 0x69c37a4a8589da 0x23b64768122834f 0xd761d583ad06b9)) (q (w 0x69a57fc29b069d 0x69e07e890b0e92 0x20d2581c60912e5 0x2282582c53f0a82) (w 0x2c1e58288410a96 0x244a584c4dd0a39 0xa54385464b8c96 0x148426f8694852b))) (q (q (w 0x1a5616b892e89bf 0x1dd2585c1c914f9 0x1eda1e6c47d079a 0x95c34a447d8c92) (w 0x10b405c84728d2b 0x204c06b882688e7 0x188420647759046 0x9ec2f685f30cde)) (q (w 0xb7425083e115d2 0x1e843cd4b0d81da 0xa8c16e88fd02ce 0x344202866e9623) (w 0x1554312440585b2 0x13ac5424b138c0e 0x9c5a74b178bde 0xd9c05080630052)))))) (q (q (q (q (q (w 0x262013c32f06d6 0x2adc05c817f028a 0xa61a589c90846 0x9e2268557004d) (w 0x18e4e3898d045d 0x26632082d90ce1 0xa440f681eb11f5 0xc3c840a1851e)) (q (w 0xb4440641458016 0x85610a852682ff 0x28e21b3c2d113d5 0x80a4c6c5f90c66) (w 0x1a62101c28915ca 0x123c57b8631072e 0x23dc2fc86530982 0xe6a1cbc91d131a))) (q (q (w 0x80a1adc35b1476 0x29dc1ad8a350182 0x80e02783070e1e 0xd6e57f858d0f7d) (w 0x8c4117801f00dd 0x2a240dd85f4803f 0x25bc33f82b707be 0x263a037c6470d26)) (q (w 0x9ea118c8830fbe 0xd6a1cdc0e903b6 0x11bc4d0435b8332 0x1a6614f89c6891f) (w 0x29340e481890ef5 0x22ac11841898a7a 0x18ec32388708463 0x15cc00984f6931b)))) (q (q (q (w 0x19fc391866f096a 0x56227bc2b70d02 0x1a6c41449a1890e 0x33426f49eb8476) (w 0x197c1a3854103ce 0x219c46a891100fe 0x27dc385870f0e42 0x80c45189c70d2e)) (q (w 0x27ac0da88431442 0xadc15c81370172 0x1fac12b82e10212 0xbac174888f116a) (w 0xd1e1ad819910b6 0x2b422f8355028d 0x1da45338095099e 0x32c243869b0cbe))) (q (q (w 0x271c414870f0e26 0xbac0cc834705ae 0x1fac45a885b05d2 0x45a04ac35b131a) (w 0x1a2427b40ad8eee 0xb84306809505b2 0x25612b835b131a 0x19bc2b98a9b12cd)) (q (w 0xadc34483e50e4e 0xb8404a88cb05b2 0x13412b835b131a 0xd6c42d4095887e) (w 0x271a08bc09505c6 0x133c0a3c76d0e2a 0x1a24340886b095a 0xd1e078860d0332))))) (q (q (q (q (w 0xd562a381c90409 0xd1a26fc011143d 0x45c04a82e105c6 0x10fc04a82e310aa) (w 0x242c03f85a0812b 0x80c385804b024e 0xae409b89c7146a 0xb8411d82d71086)) (q (w 0xbac174888f116a 0xd6c171887104ae 0x26541f9407f8332 0x3f44c6807f1052) (w 0x105442d85b505c6 0x1fe04a835b086a 0x6e42fa846b07bd 0x15a44c94117801e))) (q (q (w 0x6e616e8ac50cda 0x6e4409814714a9 0x1a241f28681095a 0x3c417080fd00ce) (w 0x80e1c584de828f 0xadc23787230ae6 0xd1e12b890105b2 0x2ad436485c11571)) (q (w 0x204c0c780cb07e6 0xd1c02682e30372 0xb84340867f095a 0x51c07884350796) (w 0x16ba0a3c6890c0a 0x7420dcc5730486 0x15a410141d185b2 0x1c8c336849b068f)))) (q (q (q (w 0x10d616e867f158a 0xd1e39183470cd9 0x11be33f866f08ce 0x11564ce855d08a9) (w 0x1fe04a814700fd 0x16bc3088abd1145 0x168c17c823b1086 0x95c15b82430ae6)) (q (w 0x1fc16082e310e2 0xb84306885b0cfe 0x1844451409586b6 0x63448a86611086) (w 0x19fc2d180951052 0xd6c306807f05f2 0x2040b5409585c2 0x255430f851e8103))) (q (q (w 0xde20a3c39b002a 0x144a0b5cb550bbe 0x6ec28f83a10c3e 0x542b781af0026) (w 0x95c349839b028e 0x23442fd816a828f 0x210c0da80b9028e 0xadc4f7823b0572)) (q (w 0x216c171887104ae 0xb3c414414785c2 0x42404a814702d7 0xd6c465807f0582) (w 0x51e171885a812b 0x2561ad8095131a 0x12ca121c4ef0be9 0x6ec4a942f98fba))))))) (q (q (q (q (q (q (w 0xf7c0a485f50972 0xadc4f782b90d26 0x51c438816b04ae 0xb0417083e100ce) (w 0x25420a835b00fe 0x2543238366812b 0x1a2421a409580fe 0xb8404a80f104ae)) (q (w 0x8b21bcc605009a 0xb0c1bc40818102 0x1a240e8437980fe 0x25407883e1009a) (w 0x204a04ac37905c2 0x2541efc2c505c6 0x13204ac37900fe 0xde404a825707be))) (q (q (w 0x1a24237407f80fe 0x134c2d18932812b 0x19c04a43798b7a 0x1fe57f807e87bf) (w 0xbe221ac55d0cc1 0x2742028c70700a2 0x3da17cc9cf0b32 0x53c391866d0ade)) (q (w 0x95c48082d903a2 0x3c417083e103a3 0xb8c439835b11b2 0x56227bc07f10ba) (w 0x234a0acc18f0196 0x1d741cd80630b12 0x57413d81bf035e 0xadc10b890112de)))) (q (q (q (w 0x168612b88d905b2 0xfb418f86c10159 0x1d043868763024a 0x56436c86d70cbe) (w 0x168441580cb015b 0x240404c813708ea 0xb8c17482eb009a 0x22e4170884710ba)) (q (w 0x66403f88d901e2 0x235a04cc35b087e 0x2114296839b03ee 0x259430f81f5070e) (w 0x15cc11582290aea 0x57407b827b04ee 0x19c3f884a312de 0x3c415b890110ba))) (q (q (w 0x20aa0acc2571536 0x21cc0ac815d859e 0x19c417b885d05c6 0xb8407880990582) (w 0xd6c27b807f11b2 0x196415188448133 0x234c03181bf0392 0x15bc07b82170906)) (q (w 0x13412b8693056e 0xb84423885d05c6 0x2364332857901e2 0x20ac1ad84f700fe) (w 0x2b2031c07f0132 0xbac0268901026e 0x211c42e82e305d2 0x1fc46c88b905c2))))) (q (q (q (q (w 0x32c21f819906b6 0x1962031c063090e 0x235a056c2a312ca 0x195c5aa88a51236) (w 0x234c2fd80ad108a 0x15bc05c80f70906 0x240412b896f0d26 0x42442e82e310e6)) (q (w 0x1fc46c80f105c2 0x1fc415857906b6 0x233403182f7059e 0x1fc46c80990cca) (w 0x20204cc4f706b6 0x19c407b80e9074a 0x5642ba81bb062e 0x53c0a482b7129a))) (q (q (w 0x24040e88257017a 0x2174171887312de 0x19c3f882e107c2 0x42441588d901e2) (w 0x26420a835b00fe 0xb3c03182f70582 0x3e4259406380c6 0x1da4148875b0726)) (q (w 0x1c34389890b072e 0x175c2e586330e16 0x66424289210602 0x175c495407f80c6) (w 0x18c0cc89210602 0xc04496870c8103 0x2660318199090a 0x1cca056c15f15cd)))) (q (q (q (w 0x18c03f83ab075e 0x16345a4407f887e 0x144518812482b3 0x12cc0f581ed0eae) (w 0x235443382ef051e 0x1bd444788b50fd6 0x10fc383885b049e 0xabc10f814280a3)) (q (w 0x172c07c80f5055a 0x77c00b828f051a 0x4240eb80650c6e 0x232c1e8888f0fd6) (w 0x8ec438824f0dea 0x234200bc2a31052 0x11dc028801714de 0x232c1e888a314f6))) (q (q (w 0x197c36f87690dea 0x1c44389890b0e0a 0x93c180870b0e1e 0x210c11d82a310e2) (w 0x66442d806307c2 0x5e04c8829087e 0x1c02028c15f05f9 0x94407c85a9009e)) (q (w 0x24a4069805104a6 0x18c0f385411456 0x77c33d852e8287 0x3cc05c828d0572) (w 0x1124330834b07ee 0x1afc01e415f8aa6 0x3f437a88e1051a 0x135c18c810e807b)))))) (q (q (q (q (q (w 0x28bc298836b11a2 0x77c10081fd0092 0xfdc079828d146a 0x232c22486610696) (w 0x50c46a8553007a 0x26a432f8a77019a 0x1c3c48587491222 0xc04451870b0e1a)) (q (w 0x66421f8017157e 0x1fac033806310b6 0x5e04c888f116a 0x1daa03fc08100fd) (w 0x2e8c3d088fd02ce 0x9ac4b340818546 0x66451089470e72 0x240088ac7032a))) (q (q (w 0x165c4c982030026 0x126c16e87230cda 0x26603380f1158a 0x19f438984ad1575) (w 0x10fc2b48301021f 0x20404c89c30332 0xb74391866d00c6 0x3c4562849b08ea)) (q (w 0x43c4e3408180ce 0x16740cc843f0ad2 0x204278806701e2 0x2b14336872308ea) (w 0x20600b80f105ba 0x270204cc603034d 0x43e2a38383154a 0x20600b86890101)))) (q (q (q (w 0x204441180cd0079 0x206c57a872b157a 0x11d42528a7b08c6 0x18c1f0866f0e46) (w 0x66440e881701e2 0x20920d3c067087e 0xa8c4428ba314de 0x206c55e882683a3)) (q (w 0x7444088a210286 0xb6440a89471046 0x29dc36f8769034e 0x242c3a489110cbe) (w 0x1c2c38787110e26 0x205c00b88130602 0x18c0cc80670f7a 0x5e00b80810d12))) (q (q (w 0x2061ec84b508e5 0x5a0d3c5a31121 0x24d4180401795fe 0x7ae03680a083a3) (w 0x23dc16c8863152d 0x10b41b180fe83db 0x74439d870c83eb 0x210c0e8c4910602)) (q (w 0x93c07e867683ef 0x2ac433641fd80c6 0xa8c16c88e5146e 0x1b240f6804c8453) (w 0x19dc1f981fd0b92 0x32c03180fd0c06 0x1fc46a41ed81e2 0x1fc45141fd90b2))))) (q (q (q (q (w 0x121c4a4407f909a 0x1a24180807f0e26 0x1fe00b818f00c6 0x121c148c97d0601) (w 0x634177caf5095a 0x10fc03f891503a2 0x18c1f082a307a2 0x19c00b80cb031e)) (q (w 0x944488817c831b 0x15b4385804b0bb6 0x14ec4e38ac300a2 0x223c2a081e7090e) (w 0x7440fb885b116a 0x146031818f0196 0x1440fbc68905dd 0x5c0c7806307c2))) (q (q (w 0x14621f818d00ce 0x1a2457a84ad0521 0x7f421f81f6831b 0x63c03183e100a2) (w 0x1dda028c067002e 0x28f41f441a18342 0x7de0c7885b1196 0x19c1f08487031a)) (q (w 0x32c028843f03a2 0x1460318017031e 0x1cac15183d100fd 0x18c0d0407f80a2) (w 0x21320c6c487031e 0x197c55680cd061a 0x1c34387890b11ee 0x225c29d83010e16)))) (q (q (q (w 0x18c0c68157106a 0x636243843f031e 0x154c22e80f31585 0x1fc0c68449157a) (w 0x14400b8063087e 0x1d5c2e0872e80ff 0x117c18684b3155a 0x23dc32f89a1019a)) (q (w 0x1c3c0b9890b0dae 0xa44561870b0e1a 0x220c41e853b0602 0x18c0f687df1156) (w 0x5ce24380cb031e 0x250c1388263017d 0x138c17c85131582 0x4dc18c85fb10ae))) (q (q (w 0x26841f68a970b56 0x3cc36b88f70cfa 0xa44561870d095a 0x189c0b988550602) (w 0x1a24395818d0aa6 0x7440fb848701e2 0x5c065818f00c6 0x1fc21f805100ce)) (q (w 0x1462c28b48802f 0x245200bcaff002d 0x121434584c10dce 0x1fe00b80670c9a) (w 0x2fe15182dd1095 0x160410e85a70acd 0x1c5c38d832709b6 0x6402d89310d5a)))))))) (q (q (q (q (q (q (q (w 0x1ddc1f685c308be 0x2564092830f0a76 0x32c24389a102b6 0x1c2c00b88931172) (w 0x197c38688f70dae 0x1c4c3b4810b0e1e 0x10fc0cc80630602 0x6405f882a8033)) (q (w 0x24740fd807f11b2 0x66403183010e1a 0x17ec54f4019802e 0x23344d6855311a6) (w 0x21740a1803d11ae 0x19c44988b90fde 0x1c2c48887491216 0x1c3c32f80cd14ee))) (q (q (w 0x66421f80630602 0x644228a21114a 0xea200bcaff002e 0x8ec0b540198ba6) (w 0x944027817c80ff 0x15b449487930412 0x232a065c1e70a82 0x32c01e88d502be)) (q (w 0x244432f8a77019a 0x1c2c387890b0e92 0x210c55f88951146 0x95c0cc843f00fe) (w 0xb0403181090c8e 0x216c44788b5002e 0x1fe1ad801706ce 0x2452085c2c30099)))) (q (q (q (w 0x133a092c2a308aa 0x12b40cc843f0f3a 0x18c12b83470cfa 0x19bc24d847500ce) (w 0x1a2407880170582 0x42e00b810b00fe 0x253415e81bb0459 0x12941c4846508d2)) (q (w 0xf8412b809505e2 0x1a24337872700ce 0x1fc07880170582 0x7a400b407f8216) (w 0x1fb203fc07f0216 0xb4442d410b85a2 0x57e57f807e8287 0x57c00b82d111b1))) (q (q (w 0x2ce435d85b082d7 0xa415d85ef0172 0x23342a9834b0892 0x2174065803d11ae) (w 0x22e400b82c10212 0x2afc45280671126 0x1c2c48887491216 0x1c3c32f80cd14ee)) (q (w 0x10fc4228063060a 0x3c405f815f0332 0x5c0ae815f02d6 0xb0c439402982be) (w 0x2bfc0af80170052 0x2ba40f78a32802f 0xb5c12b82a302ce 0xf60ef80648053))))) (q (q (q (q (w 0x1a1c3108a430971 0x77454480330cfe 0x3b40d7814913e2 0xae44b78693125e) (w 0x95c41d895f056e 0x134323802905ae 0x18e03382e105c6 0x22f414783d10079)) (q (w 0x1a8c37a8703117e 0x13412786350b1a 0x42441d80290546 0xbc411682bc807b) (w 0xf5c4f7814b08fa 0xb5c32389f103a6 0x20f2066c69504ae 0x11d42eb80930dea))) (q (q (w 0x16442fb84c10ca2 0x19c01480cd107e 0x9643c340cd81da 0x2bc0418a4104f2) (w 0x3b4151855903ae 0x96412d83108107 0xcec48986430f6e 0xf4c049840f0932)) (q (w 0x20c3e1883d088a 0xe02041c0ed00ce 0x130432884750bee 0x1bd4041858d02bb) (w 0x334026824f0c6a 0x242c48e803d01da 0xb44180870b0e1a 0xf600b80630332)))) (q (q (q (w 0x17144a38475041d 0xd9c5cd88a30886 0x8ec07682a3009a 0x66401e88c31086) (w 0xf600b806300ce 0x15640eb80b504f1 0x17dc22183bf10ae 0x2dac5cd8a1b109a)) (q (w 0x3b401482a30b1a 0x20b442d80670332 0xf40a1801710a6 0x1284588883a807b) (w 0xf431d8689158a 0x1774445403d802e 0x18e185830910ea 0x20e4e38b5b14dd))) (q (q (w 0x247438186d30ca1 0xc04385870d1216 0xa4c2ed8524816b 0x1d4c3a7895d0dba) (w 0x17a40b240cd8c02 0x8fc25588268287 0x209429b853f0b46 0xefc53785bf0b76)) (q (w 0xa8c36f8b9b1036 0xb442c689c70e22 0x57e00b88211052 0x16344e3891f0981) (w 0x59e169848d02cb 0xa4c060824d04f1 0x16d446580fd07d2 0x1940eb80af03be)))))) (q (q (q (q (q (w 0x228c53788d10ab2 0x216c08482a31736 0x1c2c48580171186 0x1c4436f870f0cbe) (w 0x57c0b382cf138e 0x56a032c03d00ce 0x444144828703d6 0xd0c23d84cf0a42)) (q (w 0x7d44b98613095a 0xf4c29b80f301f2 0x29cc35641118c02 0x1b4498805b05d6) (w 0x47408f84c302b6 0x238c502818f059e 0x180429c84d90b7e 0x1b5c38589111216))) (q (q (w 0x1624387865f0e1a 0x271c38886df14de 0x26ac577405b859e 0x10d422289d70ab2) (w 0x7a44a3411d8d12 0x10144ce415f809a 0x5ae344863b0546 0x66408e882302be)) (q (w 0x5c08488211026 0x22fa0b9c065007a 0x10d444d80c50106 0x42408e82cf002e) (w 0x19c09240838d12 0x47604181090d12 0x57c44e8ad5118d 0x49602682e303d2)))) (q (q (q (w 0xd141df81a711bd 0x215442c885709b2 0x14dc2178125109a 0x26745d18b9b099a) (w 0xa8c395891502d6 0x47434480670c76 0x1940b9818f0106 0x59c4084065807a)) (q (w 0x2242041c03d00ca 0x4761df84430856 0x28418c85c909e9 0x30406482e1081e) (w 0x4442d1805b07ca 0x162426c81b1140a 0x9ac4598841107e 0x1da408e8835076a))) (q (q (w 0x244436b89a90dbe 0x1c3438887131216 0x275c29b89c70e16 0x20dc416844507a6) (w 0x5c41d87c11062 0x18ec167818f00ce 0xd1c33e405b8d12 0x25424b82f30972)) (q (w 0x19c16c82570cde 0x57c04ac6890c76 0x20c421805b107a 0x20ec4168811031e) (w 0xf601e801700ca 0xb8c166891f02f5 0x3fc2ac8aee80b7 0x111421a8b130c5a))))) (q (q (q (q (w 0x2ed44d5810480cb 0x20e1518b65015e 0x20a050c48d14f5 0x6641804083888a) (w 0x6ec24782be8193 0x2ac36a4105801e 0x11b41c482428157 0x76c18941118972)) (q (w 0xf02092ca1103a6 0x74c18a415f93f2 0x1c344d484fc82d7 0x164457186990ba6) (w 0x5aa0b9c5f70392 0xb8c580416b83b6 0x6863058246831b 0x4c20d3c043141d))) (q (q (w 0x164450440db81b6 0x7760fd803c8377 0x7a62288b9b067d 0x26d20f5c54907e1) (w 0x190433741ed888a 0xdf41c4859c83df 0x7de31d800083eb 0x26720fec445013d)) (q (w 0x48452b421d88a2 0x5d211dc44d004e 0x99c0ed81d310f2 0x112c30480a882eb) (w 0x1a1c04b887c8487 0xa3c14982e102e2 0x5c61f5873d1216 0x2314133c017101d)))) (q (q (q (w 0x64c167830684d7 0xa462d28b08850f 0x2a1215dc49713bd 0x183c1e985f504b2) (w 0xbbe0f38852859b 0x1f42cb846309bd 0x220448b88bf0cfa 0xbc4179857916a2)) (q (w 0x1c8c337866d05c2 0x146446188a907be 0x32a17bc0670c8e 0x244453b89290226) (w 0x1c2c387804b1216 0x2b62a08ae7015a 0x1c4423c86df0c25 0x2b417589c702ca))) (q (q (w 0x229c17b82d10b1a 0xf42a087db10fe 0x3d41288700815b 0x1e4c47180d301f2) (w 0x244453b8929051e 0x1504385870f1216 0x34e0cc811c8197 0x191c15b81b90cfd)) (q (w 0xbbc056885281eb 0x20ea056c257007a 0x424056829f0136 0x6bc52e85f4815b) (w 0x9dc017879b0366 0xa9453a898104ea 0x191c12b80ad100a 0x74400a40ad80ce))))))) (q (q (q (q (q (q (w 0x42c21881930532 0x1dbc3c489f10ce2 0x241c2828ad90902 0xe2423885f502be) (w 0xbcc50c848f06fa 0xadc15e815105c2 0x260453a80670c8e 0x9dc0608275005e)) (q (w 0x2b7207cc257054a 0x1dac116838909ca 0x1e1c3e983cb022a 0x4cc217844b08a6) (w 0x2140438487033e 0x1dbc021804100fa 0xbc07c81af15b2 0x260413a8277037e))) (q (q (w 0x146412b82a514ea 0xbe05680670c8e 0xbc4056c5750459 0x2cc05b82b90bea) (w 0x191c12b81af15b2 0x24744fa828e8167 0xbfc385870d1216 0x23dc48e8aa2816f)) (q (w 0xb5426041138bf2 0x23a208ec58d022b 0xce41af41518c0e 0x74601580da82bf) (w 0x192a116c6cb0c9d 0x14a4489428f8c92 0xbde2a18a8e85df 0x17d2180c421013d)))) (q (q (q (w 0xc2e27186a507f2 0x2112029c0530411 0xf446288cd00ca 0x13e2104c0170212) (w 0xc362c982330732 0xc3e198832b11f1 0x2921adc63b13d9 0x742052c1f908a2)) (q (w 0x1619f840f000a 0x23ca0e8c48d0239 0x293a0e0c1c1038e 0x151427a41c789c6) (w 0x6ea1afc5f70b0a 0xd8e48e89a90392 0xf21c0c55712ed 0x210440583938136))) (q (q (w 0xcec5098008872f 0xd6c00043999592 0xabc49b86508737 0x230403f880a874b) (w 0xa5c58682a511ae 0x9d412c8b1480ff 0x235416e807f04fa 0x5c405407f82aa)) (q (w 0xea607680df1182 0x566246819302b1 0x1ebc2e982b306bd 0x15142c284c10bc6) (w 0x12ec450843d063a 0xd7e467848507c2 0x43616885910219 0xaba1e0c0ef04f9))))) (q (q (q (q (w 0x291408741398272 0x17c4018410f853a 0x2962018c27d04ea 0x276a1ecc8c9121e) (w 0xd2401f871f03c6 0xb2e16584c68693 0x193a1efc58d0b7d 0x17121f6c63308f2)) (q (w 0xb7445088270326 0x10bc22984750582 0x18ec4ce89cd0cda 0x216443782e30d12) (w 0x235c00b880b054a 0xfc42c688d487e3 0x64c4fe43f38af2 0x21bc2fc848510b2))) (q (q (w 0x1c5bd821487ef 0x1a7452f855903ae 0x21641fb88270752 0x5c40582a500ce) (w 0xbfa10ac8c110de 0x8541af83f794be 0x17e432887b50e2a 0x21bc17182c70c6a)) (q (w 0xfcc00b880b10b2 0x2b1441342159182 0x1dda1fcc475090e 0x6fc03f88270326) (w 0x1d0447f876509f2 0x17ec18e83eb0e86 0xf2c21787cb0a6e 0x267422988a107b2)))) (q (q (q (w 0x1a2431d83f9054a 0x235c00b880b11aa 0x1fc501882687b3 0x22841ec88cf0a12) (w 0x1f2c4ce83f108a6 0xa941f9821511aa 0xb8c46080171016 0x1fe46b885910de)) (q (w 0x297c1df8b5d15c1 0x14dc2ab85591142 0x85642c886f05c6 0x202c4508b071565) (w 0x189448a8975089a 0x19c42c82e3042a 0x85643782c500fe 0x100c4db82611339))) (q (q (w 0x1e040ba899107fa 0x15e44e6861b0cda 0x19c3f488db042a 0x235c31d868900fe) (w 0x28141c185e482eb 0x14dc405839715d6 0x26744eb8a7f052e 0x1b7c53788a1089a)) (q (w 0x1c4448589a914ee 0xc0c385870d0e1e 0xb8c12788b11116 0x64c03f806710b2) (w 0x233c2c4886f058a 0x209c46b868902ea 0x251c464844513ca 0x21bc16188590332)))))) (q (q (q (q (q (w 0x1fc34488771016 0x24a0bac8d700ce 0x59441384750752 0x6644a388c902ce) (w 0x5d446a82c700fe 0x2164405829b10de 0x29454c8004842b 0x29622880e7054a)) (q (w 0x1c5442c82e307ed 0x233c16386a30f6a 0x1fc03388770fb2 0x235431a82150fd2) (w 0x13421ecc86f02ea 0x4d425684750306 0x184211840d077e 0x26ac54c88a1014a))) (q (q (w 0x1ecc3b483d916ca 0x21dc3ec88cf0d46 0xa94073845112ea 0x23541638635042a) (w 0x21bc033807f02ea 0x1bec48340618fd2 0xd6413c80930fb2 0xa9407388770f8a)) (q (w 0x95c32383d30bea 0x1114168861480ff 0x17d4041878509ae 0x161412b864707a6) (w 0x184033807f119e 0x116a0bac8d70fd2 0x5d41d48827091a 0x216414d85f70b0a)))) (q (q (q (w 0x235c03f880b0332 0x233c3f4806100ce 0x125c2b5878082eb 0x1a2433787270cda) (w 0x18446b864705b2 0xb4423a8164842b 0x5d42738a8507b3 0x202c14d821511aa)) (q (w 0xf4c22285f500fe 0x19c12b88590fd2 0x1fe03088d70c8e 0xa1c0baca871015) (w 0x1ed438a806102ca 0x8562c682d10982 0x95c14b89e914bd 0xfce10a83f180c2))) (q (q (w 0x6641fbc0551469 0x27ec1f943f981fa 0x191c2fa87e909ce 0x18412b806711ae) (w 0x52c56f877c87e7 0x285413b82bd0c42 0x1bec2b882d70d2a 0x29244fd84ef0712)) (q (w 0xff612b86470bea 0x95c13c829700a1 0x1a62201c5f700c2 0xa6c1f4865f0e1e) (w 0x304073880b072e 0x209c0c982d30806 0x1fa41fe81b30d2a 0x17d403f88c910b2))))) (q (q (q (q (w 0x95c03388d70c8e 0x11d41f988cf00c2 0x3240ba43e991aa 0x209a064c06102f6) (w 0xb8415b82d7050e 0x13043da87150192 0x235c32385f51492 0xb44030825700ce)) (q (w 0x202a064c8cf0b22 0x1fa457f8a5f014a 0x2b7a052c07f0236 0x104415e81b30296) (w 0x1fa41d482d70d2a 0x19c46b86470bea 0x209a0bac06104ae 0x2940648175091a))) (q (q (w 0x235c32385f51492 0x326030825700ce 0xfc440583f9072d 0x2284168842f08a2) (w 0x139c37c8a8513f6 0x1fa42fa83e90192 0x191c033825710b2 0x1fc464806111ae)) (q (w 0xfdc45040c991aa 0x3f40ee8439004e 0x46c42c8109007a 0x235416881931192) (w 0x1a54413807f11ae 0x1fa406483d702d6 0x1f6443b417580c2 0x202c14d817482f7)))) (q (q (q (w 0x19c42c87e902f6 0x11e4318898e82eb 0x286c1de82eb05d2 0x66454180b51692) (w 0x23841a4841a816b 0x13c025890b0e92 0x271c51a870b00aa 0x1f9c07e81990872)) (q (w 0x133446488591116 0x235416883c900fe 0x5d4052803d0192 0x56441340c991ae) (w 0xb44064880b0f8a 0x5d446780a50bee 0x1fc04a806111aa 0x2ca03fc8d700c2))) (q (q (w 0x34432c80f901c6 0x3e2052c2a505b2 0x2ce07182730166 0x268409b89c50605) (w 0x44c3a3870d0db6 0x121c1e58431129e 0x155c25d40c98326 0x1e7c10a88a114be)) (q (w 0x112c31585370b1a 0x209c24382a51192 0x202c05288d50f8a 0x235c03f88c1002e) (w 0x3463f4806100ce 0xac425681b90d0d 0xf2c21880c9014e 0x304059827501a2))))))))) (q (q (q (q (q (q (q (q (w 0x1f1441382cf0c8e 0x23542fc8257054a 0x1fa40308067014a 0x1fc46080171016) (w 0xfc41af40a791ae 0x1f1441382cf14be 0x5c40580a511aa 0x19c46b807f1182)) (q (w 0x29e05387e900c2 0x1f1441382cf02b1 0x19c05288d50bf2 0x5c40588d70fd2) (w 0x29c030807f1182 0xf4c223840c80c3 0x296344800080ff 0x1ca053c6330799))) (q (q (w 0x282059c399029e 0x13245a440a18326 0x26c453d40c98986 0x3e63448a1481a3) (w 0x44e29b8a6b160d 0xae209bc6350595 0x53e007825d091e 0xadc15a825f091d)) (q (w 0x19fc340814f1512 0x2a9c392414f8c8e 0x5c0a241599502 0x140a0a2c79b08a6) (w 0x15243f487e50c0e 0x14dc02380450a86 0x3c42db87ec82eb 0x6e61e584310c5e)))) (q (q (q (w 0xc22885df0f35 0x9920eec00d0016 0x7dc32387ed0a02 0xc005875d0f8e) (w 0xb0401741f7801a 0xb8417a8485016e 0x7dc07c86870fda 0x19c3ae8299010e)) (q (w 0x180c04284b90f36 0x3400580030fc2 0x1842d787c703ce 0x112c0ee87e50d8a) (w 0xdf4043804708a2 0x2de3e981fb06fe 0x4cc0d38283033d 0x1eec05b819f854a))) (q (q (w 0x21403e80410086 0x191c1bc40b7801a 0xb8c36f8765011a 0x23b4366865f05c2) (w 0x1f41df81990246 0x2c3ae8087010a 0x3f4033800d0006 0x1f84046c43b0f8e)) (q (w 0x11c0218973034f 0x152c03387c70532 0x5c48b87d300aa 0x1f40438085016e) (w 0x245c22281a683bb 0x1f40438085002e 0x152c05b805503ba 0x2de3e382990fa6))))) (q (q (q (q (w 0x66434382e11245 0x3f421c85eb0182 0x102c20984b90b5e 0x25cc1ce85530fc2) (w 0xcac226836906d6 0x1040218017122e 0x21c042807d008e 0x1d741bf837d0f8e)) (q (w 0x19c00680030016 0x104021819e834f 0x1eec229808500fa 0x343e38299034e) (w 0x11340a240b7816e 0x34001800b0a66 0x51603e80470082 0x2c3ae8aff0079))) (q (q (w 0x84a0cfc00d0006 0x1f402280410496 0x5c20d3c2a7010e 0x18cc31885a90a36) (w 0x7c42eb862f0baa 0x12142c280890e5a 0x1f1c30087cd006e 0x17ec21e83bf09b2)) (q (w 0x112c07c4089863a 0x296a07cc63b133a 0x104021845113aa 0x141a0b8c08500fa) (w 0x1e6c04485e105f6 0x3e43f6858502e2 0x1842d787e50fa6 0x14dc2aa85590aba)))) (q (q (q (w 0x67c3dd82a7034e 0x2dc3e1875d00ce 0x21c00680030016 0xfaa044c37f06fa) (w 0x10f42428951093e 0x26fa05bc31d0bf6 0x3e602380450c0e 0x67c02a81750119)) (q (w 0x182046c1090232 0x146407f41199306 0x46e28c811a81ff 0x1820eec4e300c1) (w 0x14ac03041f189d2 0x85629880608427 0x182125c52d00c1 0x14642d7425d8a6a))) (q (q (w 0x9ce2a7806084cb 0x182141c55300c1 0x154403042b18aaa 0xb2e3038060856b) (w 0x18217dc60f00c1 0x1534030432b8c16 0xd7e28c855e8693 0x1821b5c4eb00c1)) (q (w 0x16b403043798b56 0xd2e1a5806086ff 0x1820f9c1f300c1 0x272403043978d4a) (w 0xea65178060873b 0x1820d1c1a300c1 0x223403043cd9422 0x846108806087d3)))))) (q (q (q (q (q (w 0x1821f8cabd00c1 0x2bc403043f39552 0xfe659c806087ef 0x1821fec78300c1) (w 0x1a3c03044039276 0x5060a08060880b 0x182205c45d00c1 0x2a8403044218b62)) (q (w 0x61e28c81868847 0x182216c72b00c1 0x1eac03041f983f2 0xed61da8060886b) (w 0x18221fc81900c1 0x146441c444793a2 0x116e4a5806088ab 0x18222ec6c500c1))) (q (q (w 0x91c030434d869a 0x1e28c8006848f 0x182227c44f00c1 0x2abc0304469924a) (w 0x6ae0d5806088db 0x1dd2238cb1700c1 0xbe403044738a32 0x8a628c822885f3)) (q (w 0x2202031c51900c5 0x49403044778a32 0x3d628c80f4824b 0x182185c30b00c1) (w 0x71c03042cd859a 0x5460a88060838f 0x4421a8c35100c1 0x68403041118a32)))) (q (q (q (w 0x11f628c8a488343 0x182089c5190225 0xda2030c7e501f2 0x1f40238041078e) (w 0x5c48b40f98112 0xda603e8087010a 0x274c07c85570681 0x3e6044800308a6)) (q (w 0xb8c33f85a30395 0x4ac02682f50306 0x10402180df0d52 0x1d743e38087010a) (w 0x34005800300ce 0x29ec0cb87628683 0x64c3cf84870af6 0x19141df83410ede))) (q (q (w 0x18421f838b08ae 0x1143e687d7006e 0x10f40ba8089008e 0x1d743a887c70532) (w 0x11600680030016 0x29ec2d18bad0ec1 0x1dbc0c984871122 0x5d41df81f70682)) (q (w 0x19c3ae8299087a 0x79c006800b0006 0x180c02283450f8e 0x2c00187510f8e) (w 0x23ac3c34045801a 0x245c07c8739008a 0x1e4403e8087010a 0x34005800306d2))))) (q (q (q (q (w 0x341b48791054a 0x298a022c00b0006 0x114c0a283c70aae 0xc00580170f22) (w 0x2240238041001a 0x1f40438085122e 0x3e636f83de8113 0x109425684cb0ece)) (q (w 0x5d402380430896 0x121400b8791087a 0x2c00183bf002a 0xa940984197801a) (w 0x1dba098c0410086 0x1d043b280a101be 0x1e4421e80c107de 0x542fc8485002e))) (q (q (w 0x286006800b0006 0x4ac0c182d101a1 0xf2c05081310c42 0x5424281970f0e) (w 0x5c3ae87910d12 0x22439c843d0532 0x1040218917008a 0x1f1c043808500fa)) (q (w 0xc006800b0ea2 0x226326810a808b 0x1dbc3c884510259 0x10c0c181930332) (w 0x34001800b0082 0x272c0f087868143 0x3442448707095a 0x2c02387cd006e)))) (q (q (q (w 0x1c4c3b4800d0006 0x42e0508089060e 0x114421b89730f0d 0x2e7402987910216) (w 0x161403081e705ee 0x1b7c28585bf0ac6 0xc1c387871114ee 0xa6403380890142)) (q (w 0x1143e380470086 0x2c1df875102ea 0x1e1a029c00d0006 0x10c21784371606) (w 0x34001800b008e 0x10c2228b0280c3 0x2343c84089808e 0x180c0298015014a))) (q (q (w 0xc02280890f0e 0x2363e3800d0016 0x1e5432a87690d05 0x22442d1850b0396) (w 0x2843ae80670252 0x1d440ba87c70532 0xefc046804500c2 0x18600680030016)) (q (w 0x2c03080530029 0x5c2029c003001a 0x9d2030c045054a 0x2d40df82c1032a) (w 0x187c14183fb1446 0x5142fb8585163e 0xdc3448547002a 0xa743ae87cd0fae))))))) (q (q (q (q (q (q (w 0x10e43e380fd0ea2 0x1dac04487870f22 0x1ce40228061004e 0x34005804700a6) (w 0x13c065408d8006 0x1f3401b889511da 0x10e407e829d0c06 0x2243c380610f22)) (q (w 0x2843e3840503ce 0x1ce4022808d0ea2 0x2c006800300a6 0x12e42358110806f) (w 0x107c0ca80370caa 0x1d443e380850142 0x11c03080270112 0x1d740468067080a))) (q (q (w 0xc0298739008a 0x1e4201bc00b001a 0x11e0d38045833e 0x34001800b0562) (w 0x11a029c03703f6 0x7ec00680030016 0x178448b4047806e 0x1d744ce8171002a)) (q (w 0x10402181330306 0x14c043808500fa 0x157439c85590ed6 0x34001800b008e) (w 0x1d72020c037054e 0xc740dc83cb02b2 0x185c3c38917068a 0x10bc22584510c3a)))) (q (q (q (w 0x21c042807d0082 0x136429b87c70c02 0xefc02985590ed6 0xdc023855d0e72) (w 0x11400680030016 0xc006803703f6 0x176411640038016 0xc742c280b70baa)) (q (w 0x2e24285f90a8a 0xd6a006c28b0851 0x1e6c3d1894104d2 0xc18a8317002e) (w 0x10616c81ee806f 0x12a2021c4450019 0xe1442f840f0556 0x1e6c326837b0622))) (q (q (w 0x1160018315002e 0xefc3b586df1749 0xfe41a486cd0a96 0x66402a80d70246) (w 0xc5c022844d0e72 0x3f43ae803d03f6 0x1e6c03380430f0e 0xc4c18a8109002e)) (q (w 0x1e1c21c80030f12 0x42418a83130086 0xc03380170f36 0xa7c04d8750808b) (w 0x116084875d008a 0x10c19688f50f0d 0xc4c0ca86c3006e 0x5c3cd8109070e))))) (q (q (q (q (w 0x11400a894100ce 0xc3ae8317062a 0xde226840e802b 0x10e0ee83490a25) (w 0xc52022c0030b99 0xc18b40478006 0x186001831080a7 0x1f6203ec00310bd)) (q (w 0xc4fd40858006 0x22600187a2810f 0x27fa046c0031531 0xc234409b8006) (w 0x2960018a848143 0x2b6205ac00308e1 0xc11440b78006 0x35e0018ade8197))) (q (q (w 0xb32085c003061d 0xc0b541118006 0xe001817a8257 0x4b61e982fb0be9) (w 0xa9c0d0833d07f1 0x4641a4875908a6 0x6aa098c1dd072e 0xdf4059413388a6)) (q (w 0x7ec1c940b3892e 0x56616e88ae828b 0x19d428981b705dd 0x684108821507f2) (w 0x7741a486050426 0x49406e80a082d7 0x49620382788143 0x5c61eb812b12e1)))) (q (q (q (w 0xbfa0bac2a308d9 0x57c109417b8532 0x1564368809f038e 0x11720afc243000e) (w 0x103a0cbc3fd0eb2 0x9f42f9825901ae 0x2604073845104ee 0x1d64109419f854a)) (q (w 0x14e2738052834f 0xdb20dcc45312d9 0x1d641fe41cb84ae 0x3c00641ef869a) (w 0x3e304834b07f2 0x620fbc43b170d 0x1a1423040199352 0x17bc141839d0696))) (q (q (w 0x1892114c44506d6 0x14720fec40503fa 0x229a116c3ad0762 0x17641164269802e) (w 0xa2e3a48911082e 0x212205dc0bb136d 0x1564456858509b2 0xec41d683ab0a6e)) (q (w 0x3f4066841c8557 0x3361d783b1075a 0xb364e38b5b15b5 0x1d32177c7cf15b5) (w 0x229c45584850796 0xeac21784510896 0x2b5a187c3af075a 0xc463a487610332)))))) (q (q (q (q (q (w 0xc4420e80fd109d 0x4400487088623 0xe8c28b43158026 0x5160848144862f) (w 0x200a196c2d10d31 0x1a24098433d8bfe 0xaae15582b08263 0x5921a0c29916a1)) (q (w 0xb440b9416585a2 0xd362a2835682e7 0x10b21abc6350749 0xa0c00740cb8196) (w 0x1be037814e801f 0x275c400844d04d1 0xb2c14188b916f6 0x844085840e84d3))) (q (q (w 0xffa1b4c34b07a6 0x67c25088010322 0x1dc03a83af075a 0xdd41b9837100f2) (w 0x1764396419188ea 0xc741d683ab020e 0x29fc400436b8bf6 0x20021bdc42f0882)) (q (w 0xdac44380170262 0x644453854b06f6 0x10b433688370af2 0x1d41ad868908ea) (w 0xdcc1b8807900ee 0x18ec134889706ea 0x20020c8c8b90656 0xa7c177436b802e)))) (q (q (q (w 0x22e40a288370a96 0xb741ff818f0582 0x1e403b837106e6 0x225c0c8837500ea) (w 0xf2c08342ef84d2 0x10bc45688ab090e 0x29fc08c88eb114e 0xeac34482a510ee)) (q (w 0xffc45c832b075a 0x1dc1b8837305ba 0x6441ba807500f2 0xbbc4008269112e) (w 0xebc1d6828a8323 0x79c06642698bfe 0xa2e3e588b8819b 0x6442a088370546))) (q (q (w 0xa9414542ef8a6e 0x213c066883686f7 0x10e414582970546 0x22ac2ff837b1002) (w 0x1e2c28540cd8322 0x20dc44b843704d2 0x6441d885590aae 0x33606682ef1156)) (q (w 0x8b4488878b15b5 0x334456822d89b2 0x64417788ab0bfe 0x9a62a08190819b) (w 0x18040f380a30b79 0xec41d683ab109e 0x28e41b819104d2 0x1a240a288eb1001))))) (q (q (q (q (w 0x28c06682a31172 0x6fc14b82788147 0x646301884e819b 0x1264300828306d1) (w 0x20740768093109e 0x8c414f88b901d6 0x17f45b288370322 0xdc403c807700ea)) (q (w 0x28c45a837506e6 0x2a5418a40eb889a 0x3c049822903e2 0xd2c1ce800d0162) (w 0x11343048b6507a6 0x2c629e822c801f 0x37413884090e11 0x155c567803701de))) (q (q (w 0x22b201bc3d3065e 0x20dc00780370162 0x424226860916ca 0xeb4188400f81d6) (w 0x10e40758037875e 0x18aa007c00f1156 0xda058c2cb0506 0x2e0c00140378872)) (q (w 0x3ae073844d065e 0x161411685cb1679 0x17dc03389750a6e 0x54416080eb115a) (w 0xeac0078801033e 0x3e05188b50762 0x22d41d883ab0771 0x225c2e585c10146)))) (q (q (q (w 0x180442740eb801e 0x20dc2a582cc8453 0x11140578175052e 0x22aa134c00f112e) (w 0x8a41a482690322 0x3ac44380031002 0xdc403c807700ea 0x2caa075c37506e6)) (q (w 0x5d441b80550a96 0x8a40c88231088a 0xb040cf88010886 0x1e403b807501d6) (w 0x225c1ba837306e2 0x6641ae40eb801e 0x152c0078897075e 0x646007889700aa))) (q (q (w 0x20040c88083106d 0xc642c38afa8323 0x1fc207853708ea 0xeac0c880e712ea) (w 0xf4c0078897075a 0xa6402d4191888a 0x95c0b0886507fe 0x20dc2fb8135109e)) (q (w 0xaac456802b145a 0x1fc207833f14d2 0x67c07389750006 0x6442218801054a) (w 0x1dc03a83d3088a 0xdd41b9837100f2 0x3c44b80a3116a 0xa94002405b81d6)))))))) (q (q (q (q (q (q (q (w 0x1d32002c0e708a2 0x141e48a8110a2 0x39c4ba80030a6e 0xebc1d683ab08a2) (w 0x16c455843701d6 0x2002002c00f112e 0x16c4558005006e 0xdaa002c06701d6)) (q (w 0x3e00288a7054a 0x16142e5821915e5 0x155c14188ad045a 0x22d424285f90a6e) (w 0xde00288a70146 0x5c400806716f5 0xde00288a7006e 0x2004033830f0c55))) (q (q (w 0x229c05188b5002e 0x143a02dc00f000a 0xb0418c80c10b2a 0x15f44a788870af2) (w 0x173c4d78b850ca6 0x23dc48e805b0b96 0x121421e8afb0ec6 0x1dc03a83af0756)) (q (w 0xdd41b9837100f2 0x22d400288a70bf2 0xdc44b800f0146 0x221c1148348801f) (w 0x121421e857d063a 0x1dc03a83af0756 0xdd41b9837100f2 0x22d400288a70bf2)))) (q (q (q (w 0x3c01b88970146 0x1b7c285405b8b9e 0xaac57d88370ece 0x3c02d8485087a) (w 0x22d41d88037112e 0x1600288a70146 0xeca007c1d701a9 0x14481403788d6)) (q (w 0x1d600288fa80b7 0x1ea03bc0050e69 0x143504079800a 0x1fe002871a80f7) (w 0xdda051c005140d 0x144c740eb800a 0x86600285e48323 0x2a0a0bec00502f9))) (q (q (w 0x144734229800a 0x49e0028126845b 0x76204ec0050139 0x144c341d9800a) (w 0x9a600288f28463 0x43a0e0c0050381 0x10cc1f74005800a 0x7940f0410f8796)) (q (w 0x44605a811083cb 0xc9403bc71d00ed 0x2b2424180108517 0x19c2fa42ab8cba) (w 0xb341ee8202859b 0xbbe033865d0b2e 0xc3e0a882a5032d 0xc462a285890f3d))))) (q (q (q (q (w 0x2fc46285df1089 0x9e205fc68b01c2 0x104c2f983191516 0x39c2288667081a) (w 0x26a418888c5033e 0x29bc05f878d1056 0x22942a285890d16 0x6bc06b40bf91a6)) (q (w 0x6be16e882081c3 0x3ac13484e10155 0xc461df847e8157 0xc5614c869f05fd) (w 0xc5219fc2a31745 0xc56163824f05c6 0x9a21aec3890949 0x201209dc13b027a))) (q (q (w 0x4f646281450dd2 0x64c5378b5b0605 0x53c44d82cf05c2 0x1f1401781511042) (w 0x8621b4c067118a 0xe0c52280050b92 0x1c3c48589a914ee 0x214c047870b0e1a)) (q (w 0x53c170804505fa 0x21fc0aa82cf031e 0x1614f85470b12 0xa1404882530431) (w 0x2bb4522820b02c6 0x8cc186838309f2 0x242c4c489a914ee 0x1624385870d0e1e)))) (q (q (q (w 0x21fc4e385470392 0x226a048c29f0fb6 0x3d41f889c7069a 0x95c04882e100de) (w 0x12e2048c853053e 0x2d4433e889b07e2 0xbcc1a38305069a 0x11bc24d819905c2)) (q (w 0x24416888c306b6 0xa7c002882110a6 0x4f441d8369100a 0x191c12b80670b12) (w 0xd8c3864005918a 0x51441d85470d82 0x294c23f4091918a 0x201453f842f08a6))) (q (q (w 0xb5c46188210122 0x162400282c105b2 0x4a4548400580ce 0x64c16f83030e0e) (w 0x174409b409182aa 0x231404881ae827b 0x19ca0a7c8690586 0x11d42ce84cb0ad2)) (q (w 0x53c1ad866d0e46 0x1da409e88c30252 0x1e343ca8715123a 0x226c53783bf0f2e) (w 0x231453f842f08a6 0x22fc002886900ce 0x18e409f82ae8253 0xf94051807905c2)))))) (q (q (q (q (q (w 0xc942d182550e32 0x87c111821b050a 0x8bc18684f90362 0x1c144c489a90dbe) (w 0x1c441a6804f0096 0x271c585870b0e1a 0x72416185890332 0x21fc027c29f0a8e)) (q (w 0x22fc00288690fb6 0x201446281451076 0x2c7c461413d8252 0x20140a2883b027a) (w 0x231400288690252 0xb643364005917e 0x1e6a09ec65d0253 0x1cda09fc98114ca))) (q (q (w 0xa64171818d121a 0x20842c6847e829f 0x21a416c87c51186 0x63621783bf029e) (w 0x201417b8905138d 0x79c14c82c1031a 0x1e3c32380d2831b 0xbdc39f8a7710d2)) (q (w 0x147c09f880500aa 0x15042ab889b031a 0x464314862703ce 0xcfc41d8299118a) (w 0x34e429800500ce 0x29dc146801b02f9 0x1c2c387890b1222 0x225404785db04a2)))) (q (q (q (w 0xa6417080450ada 0x6e0cc854103ce 0xb5c46181671041 0x95c00d80f505b2) (w 0x231443f814f10d2 0x19c19f883b0532 0xa944028853000a 0x19544c2401b81a6)) (q (w 0x152c1df830107d2 0x2314429889b08ba 0x34c15288051076 0x6c1cb842f0692) (w 0x1160028067067e 0xa6444a80990e15 0xb8c0378868811f 0x98c136808f05c2))) (q (q (w 0x214c1a183610086 0xa94402883b118a 0xcfc1cb842f01a6 0x1141f888bd00ce) (w 0x2252047c01b000a 0x27e408b8655052a 0x10c12c81df0742 0x6841fc821507ee)) (q (w 0xfc445e80fd011e 0x6c0ee8349008a 0xa6406982a5100a 0x2314033833f1076) (w 0x49a002c00510a6 0xa64146829305d6 0x3f41a888bc8037 0x2a54040404581e6))))) (q (q (q (q (w 0xa8400740818c8a 0x90c5388000801f 0x405f865a8003 0x9643ae80e50bce) (w 0xa8404680d504f2 0x19c0f4408f81ce 0x39c046808f03aa 0x26f2047c0010542)) (q (w 0x14e426c83450b12 0x29fc21688cd085e 0x17ec15080bf11d6 0x12ec452831d00ce) (w 0x4469808f118a 0x23dc4d48b348003 0x2660008266811f 0x34e16c89a50cb1))) (q (q (w 0x25844b283c10eb9 0x19c04140e592c6 0x242c37a88cd0107 0xb8c12787990e16) (w 0x34c16e88731056 0x2314423885d01ca 0xa8c000880f0132 0x452340d391b2)) (q (w 0x45e2c884c081eb 0x9e40eb848d11a6 0x247432f811f0182 0x3d4069870d0e1e) (w 0x229421d80e50582 0x3f415180671736 0x2644628083119a 0xc1c000880f10ba)))) (q (q (q (w 0x21cc57c82571056 0x39446682c1127e 0x231442e82a30106 0x203c57f80f50132) (w 0x2b2407b40018002 0x197416d80b30906 0x17cc12d800c8133 0x34e07e885c8167)) (q (w 0x9040608093119a 0xa1c51a870f0cbe 0x211414f8055059e 0x3960cc84430002) (w 0x211414f80d31469 0x2de446940d38002 0x1a5404c80fd037e 0xb4443988d910ba))) (q (q (w 0x24c46680d30586 0x664072882b01da 0x211414f80550886 0x77412540998002) (w 0x96c4bc40d38692 0x203c15280be81cb 0x199c2ef88c50132 0x203a04cc35309e2)) (q (w 0x1e5c0cf86ed15fa 0x177c53781c9118a 0xd1408340998132 0x442240f58796) (w 0xe6204cc8d90132 0x92423b40f781de 0x47e1eb8046820f 0x1eb2093c4630971))))))) (q (q (q (q (q (q (w 0x22fc41088c30b0a 0x5f62298926827f 0x1cb2019c0330419 0x604093418d9132) (w 0x6be06487308343 0x2e5a106c349088d 0x113405842518aae 0x91c2b483f28163)) (q (w 0x94e0ee82130842 0xe0404d826d172d 0xada04dc557089a 0x1ff420983d701c2) (w 0x146c28540e1881a 0xa3632e866e84cf 0x9ea14ac32b0425 0xba4213412b8256))) (q (q (w 0xcbc1398446855f 0xcc4077840e85b7 0xaac009804685fb 0xe645648a130822) (w 0xbb40b140478942 0x24bc12c80888557 0x1cc489850d029a 0x120c07680f7008e)) (q (w 0x19744a284a11592 0x1ce31e8668808f 0x18f431f810b0821 0x66c03d40898bd6) (w 0x1164269407b8316 0x1dc19440f789aa 0xf043b740778612 0x2720a6c963142e)))) (q (q (q (w 0xbb626c831d0642 0x136418e818d01e9 0x53207ac3450a72 0xfaa0a6c1fb12c2) (w 0x1724525418d8862 0xc161aa8b550dc6 0x5ee260891f02f5 0xca624681931691)) (q (w 0x7921a8c227003d 0xd2414a41e589ba 0x1614546429583ba 0x132c553850a86d3) (w 0xdae1df87610f16 0x1e2c1b588991519 0xd24129436b8c76 0xf4c19942538596))) (q (q (w 0x215a199c609088a 0xdc6416885b163e 0x34201ec03d0fe9 0xdce221829f0332) (w 0x16341ef89690981 0xdde0a7804c86eb 0xdee44d84851145 0xb8414983e51449)) (q (w 0x16245aa8b510b92 0x79c485829d0c02 0x70e48881c30b46 0xa7640380171179) (w 0x233446983a91149 0xe0600b880886fb 0x22fc00b81511011 0x5443bc438383ce))))) (q (q (q (q (w 0xde4085438583ce 0x2d420989a30496 0x209407683d90656 0xcb4386891d03a2) (w 0xe0c22683851012 0x14dc0f381df0ef2 0x10143bc40b583fe 0x22fc09983808707)) (q (w 0x234434483830ef2 0x2d62a381e7016a 0x4c00480110625 0xc4e2a5881a8267) (w 0x1ba1c1c54b0ffd 0x23bc0bd804d05c2 0x20340bf85f9090a 0xbe4177406f802e))) (q (q (w 0x15e43c8806f0c76 0x76c0e9826304da 0xea41b08043041a 0x1d6400b854b0ffe) (w 0xe5c08c81fd000a 0x14dc0ee821503fe 0x79c05a832b03be 0x13408087f280df)) (q (w 0x1e44477832904b6 0x76c0e985791512 0x1ffc1b08043041a 0x20340bf854b0bf2) (w 0x226a080c759002e 0x152c0cc8a35008a 0x40440288a905a2 0x10bc3ac8621047e)))) (q (q (q (w 0xb4451a41018a6e 0x22f445480450872 0x1160cc83a90142 0x167a106c54b1135) (w 0x44413183f3062e 0x77404f820d025a 0xcac29b862b0d12 0x28402288048223)) (q (w 0xde410081ff0222 0x92c33a8679042a 0x18ac15281df03ba 0x1160f3832b0a6e) (w 0x5ec260828909f5 0x25fc2c68431090a 0x152c3ff83a9100e 0x11400b880d02fe))) (q (q (w 0x19d4080862b054a 0x1bc34486790cf6 0xd0c125820103fe 0x14dc05a81dd042a) (w 0x1be0f3832b03be 0x203c2a3830f11a5 0x2d60f3806f03f6 0xe6a080c7590c55)) (q (w 0x180c16d86630cca 0x203c2a5837d114a 0x13c412981fd0d16 0x1bc29b81df03f6) (w 0x2d605a81e70596 0x1bc05a854711a5 0x28622680a0816b 0x234c12988a504d6)))))) (q (q (q (q (q (w 0x1bc0fd85470a96 0x1be05a810903ce 0x2d629181e50a39 0x4461df858508fd) (w 0x1ce14680730575 0x79625080ed0825 0x7fe0ed8273147d 0xcf2100c5890b7d)) (q (w 0x168c25688df0bb2 0x8361a283e50d02 0x270a129c2590d9d 0x1c8c3368a9b0ade) (w 0x98e16c82570082 0x9e2136c63f1315 0x992139c1d704ae 0x41c33e42898492))) (q (q (w 0x7d423184670232 0xd6c393866d094a 0x7d648480d4820f 0x22da146c34f0fed) (w 0x17cc2f5811f010e 0x2272043c44d014a 0x29657f884d127e 0x24fa08fc0e707e9)) (q (w 0x543c842bb858e 0xbbe1b9889e85b7 0x1fca028c5f700a1 0xa32187c81b08e6) (w 0x2416d428d9372 0xe7c20740118022 0xc5e04984450952 0x1c32191c32305d9)))) (q (q (q (w 0xa7c34c8a1b0032 0x15640af85268033 0xe0445f415f8372 0x214c00b87f68657) (w 0xf3c06383ee867b 0x460098010869f 0x4e4638aab1011 0xd863ff80171135)) (q (w 0x12141e5820707d5 0x230a103c80d100a 0x144a1bec80d002e 0x30c0e04125824a) (w 0x10640b6803e8383 0xa520f0c1e113ba 0x1ec429f86df0d8e 0xb442c684c10e62))) (q (q (w 0xe062fc8485052b 0x20844148385877e 0x25ac3e5881b013e 0x1fcc12182a714da) (w 0x15644158067028a 0x23ac07a88228487 0x2c21e88290d12 0x206a07ac5fb077e)) (q (w 0x208407a838794da 0x20ac0a287f300ce 0xb7a07ac243104a 0x11441b6814d04ae) (w 0x19c07a821d1736 0x3d641581450fe6 0x2084414800b070d 0x3d415881f90f96))))) (q (q (q (q (w 0x20ac03381450fe6 0x20aa07ac243104a 0x3d415387f3028a 0xa3c23180ba81eb) (w 0x25cc0068ab7081a 0x11141e98333127a 0x1364182400d8c12 0x26da05dc1e70a82)) (q (w 0xf4c19980810166 0x8ec18780ff088a 0x1a2431d80bb104a 0x18143f980f51022) (w 0x3fc00640819026 0x3607a8811061e 0xcbc08d83d903d9 0x209440a800d004e))) (q (q (w 0x2044148189062a 0x20440f380171042 0x20ac3f9829701ea 0x89440d400d9026) (w 0x5ac39483430142 0x5c19688210e1e 0x3d440886891052 0x206006882b0fe6)) (q (w 0x10c0a181b70615 0xfe41238211042a 0xd240ee860503fa 0x2ee00b88208167) (w 0x1fcc07a80810166 0x1fca040c00d1056 0xb441b140b3802e 0x29dc3c78a6e8237)))) (q (q (q (w 0x101440d81c902c6 0x1fcc14b80b31042 0x20440408825001a 0x72400c400d81ea) (w 0x50e16885f70b0a 0x209400686891052 0x1fcc07a88110102 0xda2006c2a51056)) (q (w 0x20442a38a770f1e 0x20440e48afd01ea 0x2c405d408181ea 0x20600680811036) (w 0xb441b1878d1519 0x2043f981511036 0x3d440885470b1a 0x1bb40bc88128103))) (q (q (w 0x72404087c90ef6 0xe12040c0f51022 0x6e4410881b01fe 0x20940068605010a) (w 0x206a042c82b0102 0x208436f8a8d04a2 0x19c19680170e22 0x163400680850fe6)) (q (w 0x20442a08081104a 0x1c54196408581ea 0x206c05dca8d0f2e 0x21403386270aae) (w 0x15040408825001a 0x53607a88110b1a 0x5343f98381144d 0x155c0c3881b077e)))))))))) (q (q (q (q (q (q (q (q (q (w 0x20ac03386270c52 0x204412800d010a 0xc4c36f8a8c810b 0x13040a887b11036) (w 0x204400b84850fe6 0x214168858d01ea 0x208411f816a829b 0xd2408c882b029a)) (q (w 0x3d40408825010a 0x20cc4144081801a 0x13c02640858102 0x21dc3f9882b012a) (w 0x3d440888170f7a 0x46441280811052 0x2144cd82cb07c2 0x2cc410404f801a))) (q (q (w 0x3d42ef8810812b 0xa0c40d8119104a 0x3416580850c4e 0x19aa027c04f1042) (w 0x11dc132838d06ba 0x168c12483c3016a 0xf8c10684ad0cfa 0x23ac41184551112)) (q (w 0x5c3a489110fe6 0x21440b87bd06d6 0x3d4408804f0a82 0x2674217863b0c0a) (w 0xd4c0408829001a 0xc3a059c3e1077e 0x2cc4108a271336 0x2044027808506a6)))) (q (q (q (w 0x20a4006899d01ea 0x113404a404f8102 0x2674027881b08a6 0x20ac0408829001a) (w 0x38c02e8134801b 0x3bc00a8a50809f 0x2e6202ec0e701ba 0x1c743aa849505a2)) (q (w 0x2061ca83250516 0xa2a042c2d1022d 0x1354267838f095e 0x2ce12c88ba812b) (w 0x30c23d8185044d 0xa1414586ef00f2 0x8e40d485650e32 0x6c41178071064a))) (q (q (w 0x2bac18684f906aa 0x7242a3858914de 0x262436b82cf002e 0x1c3c53b870d1352) (w 0xa7c14387110dbe 0x1741388408816b 0x155c04d832f172e 0x122c2bf81c08187)) (q (w 0x2a343538afd01ee 0x152c1df83730886 0x2d446980c3114a 0x197c53b86df0ed2) (w 0xa1c38787110e26 0x19c44987ef059e 0x211414f810904d6 0x11a061c1990002))))) (q (q (q (q (w 0x2d6c546404785ba 0x23642c680ba81bb 0x26c452854b008e 0x3b4000884500ce) (w 0x1dc40e1824a808f 0x9ec27c8569035a 0x251418c810b0c3e 0x2b2c4cc89e116e6)) (q (w 0x1134044808703ca 0x26404988a510ba 0x23640ac82dd0942 0x7242a385890286) (w 0x34076804711a6 0x4422826b0186 0x342023c10900ce 0x341678193090e))) (q (q (w 0x10f40a7804d0d52 0xc45281ef118a 0xa6415280670372 0x203c000884510ba) (w 0xf6c4624089808e 0x19c45280bf10ee 0x724023880f054a 0x4422808911a6)) (q (w 0x23641ac88c48133 0xb8c2fb85fb009a 0x2640a8834116aa 0xa6404488d30b12) (w 0x2114023880f10ba 0x10dc04540018002 0x2262c68ad0808f 0x9e2045c58b0d71)))) (q (q (q (w 0x114c53f409993e2 0x403387f50d12 0x130205dc83b002e 0x1b7c21540bf890a) (w 0x1ddc17087670cfe 0x121c1df897b0a6e 0x1a2415286270326 0x5c00080670fea)) (q (w 0x2ec006883501e2 0x2ee1f082c105ba 0x14dc14a82a50201 0x2a3400080670fea) (w 0x12142c685f9002e 0x30e005883f077e 0x121426087b10dbe 0xb0405d88430b1a))) (q (q (w 0x8ac1d38ac681c7 0x56c15f803700d2 0x30405b848f020a 0xb8413c8a2d0d0e) (w 0x129c18182570c8e 0x1c540aa819305be 0x163426087b50db6 0x19c00082c11086)) (q (w 0x1af2034c2a501aa 0x18d413c86eb049a 0x1a4006882f01be 0x7340e2831905da) (w 0x13643e484f5037e 0x20fc2cd83bb0b46 0x14dc2ab85bf0b72 0x1fd45bd82a502a2)))))) (q (q (q (q (q (w 0x38c41a801700ce 0x1ec448882b30dbe 0x121426087a90f5e 0xf8416087c11062) (w 0x2ec421858d0bf2 0x174c14584f480d3 0x6ec3288493039a 0x2e644d48591010a)) (q (w 0x279a05bc91d0722 0x2bc001813506ca 0x1c545738297051a 0x58417184c10f6a) (w 0x103c206882d08ea 0xb0415482df01da 0x11142c6864d00ce 0x2ee034883b07a6))) (q (q (w 0x1f415f8a19062d 0x11f44f984b7020a 0x168c3438acf05fa 0x16e41708835076a) (w 0x1c5436f8303151a 0x64c0e887b50f62 0x193416080af0a6e 0xb5c41784450b1a)) (q (w 0x20ec1e982570bea 0x134323806700d2 0xf203ec0010176 0x2be0008297054a) (w 0x405dc28d0079 0xacc3e483b481c7 0x6fc39887af077e 0x20bc08f848d03a2)))) (q (q (q (w 0x163416082a904ae 0x17dc057896b0a6e 0x20ec0718003107e 0x2d0a077c06700d2) (w 0xed41b28511037e 0x1dcc06d83bf106a 0x17dc077804d0c6a 0xc0fa8537107e)) (q (w 0x38c4b580e708a2 0x20ec160858d00fa 0x1f6057806700d2 0x1e5438a87690121) (w 0x24600082c10f2e 0x1f4421821d0175 0x1a441d8001015e 0x1f6344800080d3))) (q (q (w 0x20fc32e80bb8cda 0x15e42c685891086 0x1a40cf80e281b7 0xa5c01e800081c7) (w 0x6fc1ed883e807b 0x2b1c13e88350b2e 0x19b413680df08a6 0x1a243938107133a)) (q (w 0x19c000806901e2 0x38c41d80170fea 0x1bac126893881cf 0x7340e28275013a) (w 0x13641de8635037e 0x20fc398804d0f92 0x2dec2ab8113005e 0x1b7c061883502a2))))) (q (q (q (q (w 0x1ebc3d889110566 0xb4424284c10f52 0x1fd407388430bf2 0x20c400b800100ce) (w 0x20ec03480db0f82 0x32017c0af01c6 0x3f4429409d81da 0x126c00640af917a)) (q (w 0xc640608b9e8187 0x2c1206dc51304f2 0x33411740e383f6 0x1a342c182210652) (w 0x95c19387190146 0x237406080cf071e 0xfac1f7834f09aa 0x1ecc37b87410ed2))) (q (q (w 0x64c0e887b50f5e 0xb5424285f90796 0x33e0de82f4819b 0x2b9a073c34d050d) (w 0x234a076c11b0e1a 0x1745a640ef86b6 0x3d65b4865081e3 0x2d6405b80250101)) (q (w 0x16440868a09010a 0x9648e89a905a2 0x20141b481511135 0x72408d80190f1a) (w 0x174445f85890a8e 0x247402f401985a2 0x29bc088878d001a 0x10bc22986e91136)))) (q (q (q (w 0x20ec0a28175100a 0x22fc2c480010032 0xb4450540198ba2 0x6600c88c280bf) (w 0x400c86890009 0x7240bc88528033 0x2012040c019117e 0x20ec0a282a314da)) (q (w 0xd4c01286e50102 0x6429c860510fe 0x22a42e88001117e 0xa40264019800a) (w 0x247431a883b027e 0x17c3c685b30392 0x6444d8a6f077e 0x14454868905a2))) (q (q (w 0x57a00cc001117e 0x75c06f80990be2 0x3415381fb001e 0x114c44d83bf08fe) (w 0x2014054842f0b1a 0x4302864d028a 0x1dfc44d40258032 0x1e341968089100a)) (q (w 0x430280190e1a 0x2ba014c0251076 0x150414980f30816 0x642ab8001008a) (w 0xd42022c853053e 0x16e45028aed055e 0x29dc385890b053e 0x1a6438886df0e1e))))))) (q (q (q (q (q (q (w 0xa4c22480ae8103 0x204022c06f008a 0x28c07586b10de6 0x23bc3288b990bae) (w 0x22c0e887031312 0x163448e84c108f2 0x242c43f8005053e 0x1dfc40286990e16)) (q (w 0x6400086050052 0x214c16880251076 0x214c14f804480df 0x184c0ef80d2808b) (w 0x1d417581230036 0x130c2d182af0432 0x16e45028aed148a 0x1bc2e480450b7e))) (q (q (w 0x130423c870310a6 0xa7c0cc858d123a 0x242c3ed887f000a 0x1c3c53b865f0e16) (w 0x201434c87110dbe 0x430280290efe 0xb44012883b0032 0x1acc111801e8033)) (q (w 0xc7c4dd807b0322 0x13200dc3070316 0x21fc3ed801b0f8a 0x130423c808b1312) (w 0x744006858d05a2 0xcb44028029123a 0x226c04487970e2a 0x66012883b0032)))) (q (q (q (w 0x20ec00c829910a5 0x22a40024019804a 0xb5c00640058032 0x16942d480968033) (w 0x961d0859e8037 0x1452014c43714f5 0x4e2022c5ef0802 0x14fc546406f85ce)) (q (w 0xefc2c688a280eb 0x15da040c5bd0b72 0x87400040978b2e 0xf6151803c8133) (w 0x204bc63d012d 0x4840fe40a38262 0x2be0ee81fe8153 0x4aa027c2a1009d))) (q (q (w 0x151c0d840b78be6 0x3ae2a3820081a7 0x1ba079c3090515 0xa6c15d406f858a) (w 0x32e32080ca81ef 0x382080c2d30651 0x17dc1db40e196e6 0x2561848094820b)) (q (w 0x2083c63b0001 0x190c000410b8c8e 0x4463228000821b 0x208bc67b0001) (w 0x12d4000411986fe 0x4861798000823f 0x2091c2f10001 0x19fc000412b86f2))))) (q (q (q (q (w 0x4d634080008263 0x209cc67d0001 0x52c00640018d0e 0x5160a4800c827f) (w 0x3206fc0df0019 0xb7400640d981b2 0x52e250800c8293 0x32074c0e90019)) (q (w 0x55416f400d82c2 0x2ae0d280aa829b 0x55609c82890269 0xfe1e5803f0835) (w 0x4d20acc06714c1 0x2f415c415b895a 0x57e1e5818c817b 0x84a05ec0bd0be9))) (q (q (w 0x17a4088810d0266 0x5c00241338596 0x265c4b0805c82c3 0xb840ad41638582) (w 0x5ae2b4859c82b7 0x6162f685e70262 0x974019835f0c4d 0x60417a823d048a)) (q (w 0x16742b481390602 0x19ac3378261030a 0x95c2f685e70be2 0xcc42f984ed0dc2) (w 0x1402e87a5066e 0x96412d82db002e 0x151455940338212 0x234445182e30b12)))) (q (q (q (w 0x6161b3887110b6 0x37605280dd138d 0x24c31381990a6e 0xd9c57f85e7009a) (w 0xcc401981850b1a 0xb6c37082570f4a 0x1402e810904b6 0x61e1308259002e)) (q (w 0x5cc1fc80130149 0x24c311809f0332 0x174084803d0546 0x6140268017000a) (w 0x17c41b3818704fa 0xc642f984ed04ae 0x42416d86e10662 0x1402e87a501ae))) (q (q (w 0xcc12d8259002e 0xce47a82088027 0x15141b381990149 0x13400b80050126) (w 0xb1c35a88c681af 0x35c46888570126 0x35e0268017000a 0x6140cc858d01b9)) (q (w 0x2bfc00b80050126 0x1f402680d706ce 0x1e9437083310026 0x5c002805d04ae) (w 0x42412c825b05b6 0x213405a80328027 0x1b7c53788750fa2 0xb1457f89c70e22)))))) (q (q (q (q (q (w 0x4c0a5807d01af 0x95c0268017000a 0x37422682fc81bb 0x96412d82db0be6) (w 0x37600b80050212 0xcc20f840505dd 0x5c002885700fa 0xce162819915fe)) (q (w 0xcc19d81db1321 0x125c0a5800901ba 0xb6c00b8005093a 0x11d4084825904b6) (w 0x2612b804d0026 0x29206ec16511a1 0x1b44222802f06e6 0x11d42f385f10136))) (q (q (w 0x103c0ed81990026 0x42412d82db0676 0x142f9825900ba 0x95c1b3804d002e) (w 0xbf445141738012 0x232c36f844514de 0x271c42d89470e22 0x2bfc00b800502ca)) (q (w 0x17cc0b980dd0332 0x42412c825b05b6 0x134009847515fe 0x26004825706ce) (w 0xb22009c14710e1 0x4ee134813b0c72 0x51e06f809d0655 0x9f4027800d16e5)))) (q (q (q (w 0x1144006c2a103aa 0x202412c825b0ed6 0x13a0b9c1470012 0x14dc29f85a3034e) (w 0x54c3988b6d0306 0x1634242889f077e 0x5cc00285d10976 0x9f40a488d10c6a)) (q (w 0x17c40a382a103aa 0x1dac00488090bce 0x215c171825904b6 0x54e12b886d0586) (w 0x23442bc81490175 0x1b7c1df83df151a 0x544388889f0ef2 0x20fc14c814f05fe))) (q (q (w 0x21b417182c302a6 0x2412b880910ae 0x26cc09740bb8bda 0x1d2448e845102ba) (w 0x171c2e884c5097e 0x1e2c3c681830b82 0x2243a58b3106ea 0x215a097c58d077e)) (q (w 0x4bc44f8151029e 0x234431a82c3107e 0x51c15282770292 0x4be549804d0176) (w 0x13409782e310ad 0x20fc03389191526 0x23440a48276825f 0x7540e7876a82a7))))) (q (q (q (q (w 0x8c18d80aa82e7 0x43c29f821f0446 0x231c22f82ad02be 0x1d043b98b850faa) (w 0xefc08183570e0a 0xb8c3d487af087a 0x5cc42b8635049e 0x12144368137113e)) (q (w 0x2a4c0ac82790b1a 0xb443f180050ba2 0x2ec09782a102a6 0xb940f440ab828e) (w 0xa8403380ab011a 0x2ae05d8147025e 0x20c46386fd0de9 0x64436824f05c6))) (q (q (w 0x51c0a9827705a2 0x2bfc42b832b0176 0x2ac01e80ab1012 0x3dc1b8410383f6) (w 0xcb4386891d02ba 0x202419581470332 0x1934081883f0156 0x3de31a858d05a2)) (q (w 0x45c0d681b30495 0x21c22681ab0506 0x5e410b889f056e 0x262453b822f15fa) (w 0x374386870f08ea 0x9ec42b81bf065a 0x3dc02680190216 0x51c32682d10b1a)))) (q (q (q (w 0x202414f832b0176 0x19c081883f0156 0x5240a580ee810f 0x2ac195808711a2) (w 0x2ae1e8883e810f 0x2a7406e889f053e 0x1f4468858d091a 0xb3c404832b1336)) (q (w 0xa64055889e8177 0x1c5436f8287151a 0x16340e887b50f62 0x18ac03e853711a2) (w 0x2ae033844b11d6 0xa6444f8159107d 0x1c543b482870052 0x12340e887b50f66))) (q (q (w 0x132014c19311a2 0x25ec17082e304c6 0x1453f8453113e 0xa404c810700fa) (w 0xb3c15280ab118e 0xa642b8067010e 0x2474055c1d111a1 0xb3c0c783070e1a)) (q (w 0x49c1a3813881bb 0x98c02089570242 0xcac03380dd05b2 0x42c20a8aff0012) (w 0x202442b88f5009a 0x2aa06ec0870052 0x9bc07740ab80fa 0x74446880bb0126)))))))) (q (q (q (q (q (q (q (w 0x247405580dd118e 0x63c57f83070e1a 0xa419582cf1012 0x15ac09440bb810e) (w 0x12740198011009a 0x17d405d8475092e 0xf4c0e888d1020e 0x247405580dd118e)) (q (w 0x63c57f83070e1a 0xa4404832b0012 0xa60338087059e 0x762019c3bf0555) (w 0x21e105820503c6 0xb6a055c1490cdd 0x43400840bb81d2 0x1c8c0b540dd8222))) (q (q (w 0x76411940e98cda 0xd5410586f7046e 0x1b943da818b077a 0x214028810106ea) (w 0xb44242811b01da 0x7242c485470bf6 0x216c5aa815080a3 0x177c02888a306fa)) (q (w 0x14600285fb005e 0x42c12b8019056d 0x146028802881df 0x1214042886102a1) (w 0xa642ef885b109a 0x144146802f0392 0x3ca028c0050052 0x8cc0f584fd0042)))) (q (q (q (w 0x8c438689891352 0x19441f6858f0ba6 0x16440e485f71732 0x640cf402185a2) (w 0x2162fb85910202 0x156c0a8805f1099 0x214026863511de 0xa42fb81c90b22)) (q (w 0x643d781d0810b 0x156c4ad8b6b0566 0x164402f884d0162 0xa5c14c819f0392) (w 0xa42fb8051010a 0xbac043823280bf 0x3b41de86f70dda 0x151c11481010f6a))) (q (q (w 0x7242c882d10042 0x1fdc3dc87fb0bee 0x1441f0805f051a 0xd3445140218052) (w 0x4c0a7873702a2 0x17e42d8299009a 0x228c53b81790161 0x6414380e70e1e)) (q (w 0x72442d829900be 0x14401482a5033e 0x860178021101a 0x14601081430051) (w 0x2e40d181270001 0x77c2d180e1028a 0xd5406982e113c6 0x1c54376878f112a))))) (q (q (q (q (w 0x24084877b0566 0x2874141810b053e 0x72414f877b0dda 0x3aa02fc44d00ce) (w 0x2541dd87670dbe 0x2b4c024804b06de 0x1584465843901fa 0x103c23a816907a6)) (q (w 0x228c22683190826 0x7242a385890066 0xd9c02f827a8093 0x1dec38a89c70582) (w 0x2442d804909f2 0x228c04e80170332 0x151c2c4829f0066 0x4241be80290392))) (q (q (w 0x223c05a80510042 0x8401480510fd6 0x36405d4021805e 0x4e447581a08067) (w 0x12603382a50262 0x49a025c1070156 0x4e45aa8181086a 0xd8403387f70262)) (q (w 0x3a42ce856b0096 0xa405587230cda 0x177c03e8149020e 0x8401480050bf6) (w 0x52c03e80aa8097 0x84083804b00a3 0x2ac07480488097 0x41c025828d00fa)))) (q (q (q (w 0x1ba024c0210292 0x1e411382550c72 0x1aac378869100fe 0xc240d480590d5a) (w 0x16e411a856500da 0x8cc27c830d06aa 0x29dc36f8071045e 0xe438289891352)) (q (w 0x1c2c386870f0e22 0x72418380e714fa 0x16242a382cf0326 0x29fc229884c8097) (w 0x12c146829900ce 0xa400285df0092 0xa3404c802100fa 0x84014804b052e))) (q (q (w 0x41c02840498092 0x13e2025c017000a 0xe44d480b50612 0xb3c1438b0b0e1a) (w 0x151c0e485890096 0xa7c0cc80210052 0x452010c02f0092 0x12c45004039891a)) (q (w 0xa9c04c404982da 0xb0437f83668097 0x12ec4c0873880a3 0x6fc0ea81cf07b6) (w 0xa402cc00504fa 0x17e01082a501be 0x207c1e5832103c1 0x5f410d8223020a)))))) (q (q (q (q (q (w 0x11b4156842f0896 0x66c38287490ed2 0x27f43d487b30a22 0x1f4443a80bf0c6a) (w 0x16241ed88a306f6 0x1b612782e30bf6 0xf2c0af84f301e9 0x13c225817d103e)) (q (w 0x27f439c87410306 0x121400586350f5e 0x35412785fb017e 0x15a027c2a5037e) (w 0x2c3c116819b0d5e 0x1c544d4808f0606 0xefc43d87970f1a 0x10f42a2831d14de))) (q (q (w 0x964027888f1146 0x1b40df81cd04f2 0xa42fd85890976 0x7ec1528051002e) (w 0x17c00c804d05c6 0x13e002802101be 0x1acc0778217003d 0x1ec170804d0642)) (q (w 0xc1c21788ef040e 0xa744ec831f05fe 0x1c5437b8b65006a 0xa8c3da836107a2) (w 0xb4405f800b00ce 0x5c027880d0f72 0x162401080050bf6 0x341b6401f8052)))) (q (q (q (w 0x19c228815903d2 0x36010809d011a 0x9da027c01f054a 0x7ec01e806b0012) (w 0x1b7c53787fe80a3 0x28a402bc7b115fe 0x17e2c485f711e2 0x17c40686b51195)) (q (w 0x58c0288019009a 0x19c041803d1736 0x7c027809d03f6 0x213200fc0290042) (w 0x34002885b0016 0x7c151802902b2 0x29bc426400b8042 0x17dc47887b10dbe))) (q (q (w 0x64026885b0b12 0xcf404e8b9b00a2 0x7c03382a30016 0x2b2005c0210052) (w 0x17d415c82bd0246 0x162006c10b027e 0xa415280df033e 0x1e84019401f8292)) (q (w 0x142019c14900d6 0xcc00b8005013a 0x2c0108149003e 0x16c063813a8017) (w 0x6c450283210b4a 0x238c27a81c5039a 0x162426c875f0a72 0x1c1412784870bf6))))) (q (q (q (q (w 0x26a436b870b1222 0xc0c38886df0e1a 0x7e0c982cf05c6 0x12019c3e10975) (w 0x84019804b8096 0x21d400f884c8067 0x14e4026879f0fa2 0x19c03e84030196)) (q (w 0x162401082a10016 0x8402580330052 0x19c03e819c803f 0x15143cf40338042) (w 0x13e1f083610097 0x1ffc02cc09114dd 0x13403387a101ae 0x16405287fe80b7))) (q (q (w 0x13402d805d00a2 0x19431480cb085e 0x1403382a300fa 0x7c2c48033009e) (w 0xb3c0c980210052 0x18cc07a401f8016 0x13d430981c50646 0x162426c85390f92)) (q (w 0x56401040338bf6 0xdf401a87be809f 0xa8c5cd405187c2 0x1624028800500ce) (w 0x64c0108029009e 0xca027c01f0016 0x2134300827f05d6 0x1c5415986df0606)))) (q (q (q (w 0x1ed43d787b11222 0x21d401c81010f52 0x14e43cf88a30fa2 0x17ec2c482cf0326) (w 0xa04174803e8067 0x1c543b483030092 0x1ed43d983c50e92 0xe4080847f0f52)) (q (w 0x228c0be884d103e 0x5d4217844b0096 0x64c2fd84870066 0x532019c589059e) (w 0x140cf84510396 0x2bfc4e340338066 0x228c53787970e2a 0x40201fc2cf101a))) (q (q (w 0xfc2fb803900ae 0x7c02785890066 0x2e00580210052 0x55200fc25900c1) (w 0x4ac125402188c6 0x2a014c2cb03e2 0x4ac2cf403389e2 0x71c2898213066a)) (q (w 0xb2c0ee82b503ae 0x37409640398016 0x144c1e6809f066a 0x77415a81d70072) (w 0x96c00f40398016 0x28340eb80390a26 0x7e00581dd056a 0x2a01cc5570015))))))) (q (q (q (q (q (q (w 0x1564005403f83ae 0x12e273800a8093 0x2a027c33b0015 0xcd400540578a1a) (w 0x16e2cc800a80b3 0xc9a02fc3390015 0x74c00540658066 0x1b60ed800a80d7)) (q (w 0x2a037c5090015 0x165c00540718a26 0x1fe506800a80f3 0x2a041cacf0015) (w 0x3140054085976a 0x236489800a810f 0x2a003c0070015 0x9c005408f94f2))) (q (q (w 0x2464db800a804f 0x2a021c0430015 0xd240054095889e 0x2961f9800a8133) (w 0x2a056c1410015 0xbe400540b187ee 0xe001800a816b 0x2a018c0310015)) (q (w 0x71c00540b983ba 0x31622d800a8177 0x2a063c1970015 0x28c00540cb8372) (w 0x34e0b8800a8147 0x2a06ac33f0015 0x4f4005400f801e 0x1de019807681af)))) (q (q (q (w 0x2a04dc09b0015 0x2bc00540b7816e 0x1ce039800a815f 0x2a06cc2730015) (w 0x2cc00540a18142 0x386092800a8167 0x2a073c2530015 0xcc06640e9933e)) (q (w 0x33606d800a8067 0x2a04bc0970015 0x149c0054045808a 0x2e029800a81b7) (w 0x13e027806d00e1 0x182013c0a1004d 0xf4c07280538166 0x15a406e8213013e))) (q (q (w 0x10c05280590b3e 0x7c01380b9009e 0x166165809912ea 0x188407287a701b9) (w 0xb6c11f80a9013e 0x164035824700ba 0x2e4027801f004e 0x7e165809912ea)) (q (w 0x14a006c25f0019 0x1e404683d5163a 0x1fc01f80bb012a 0x9e08380b90562) (w 0x13e02d80790405 0x2a406980b307f1 0x41c03e80270c4a 0x2e404c82cb003e))))) (q (q (q (q (w 0x9e0f980c4803f 0x2c2027c107009d 0x2e4141834b048e 0xfc05d405385f6) (w 0x8e011806480b3 0x9e1658119004d 0x616581330001 0x1ac095802500e1)) (q (w 0x2e4056842300a6 0x6d404b40258506 0x36a014c12b0052 0x2e4158803f05ca) (w 0x6540664053803e 0xd401f842f0d3a 0x26405c81750546 0x13043d78741015e))) (q (q (w 0x16e168858d090a 0x65400c810b0179 0x5ec34e82e1009a 0x16c01789b9004a) (w 0xcf416884850b1a 0x2e4057800506fa 0x2012c01f0596 0x17c01580190e8a)) (q (w 0x12b402180db0062 0x132c01f80270b46 0x1da4017803d0b76 0x1ec43d983830dbe) (w 0x10f41df84c10e62 0xb442fc84850b1a 0x141be8361002e 0x7c04c80b9004a)))) (q (q (q (w 0x4ac02f859e8003 0x164109804301b6 0x18ac0638759007e 0x2e40008151054a) (w 0x61658099003e 0x64c14380510519 0x4743da87150b1a 0xdf400080050922)) (q (w 0xc42012c01f02a2 0xdf41b0858d087a 0x27f44264027800a 0x1f440be8033009a) (w 0x11fc3a083bf15ee 0x17e408e858d0f5e 0xae21784870326 0x31c009825700a5))) (q (q (w 0x18ac01588a312f6 0xb3c0128027054a 0x26400f8001000a 0x5dc06740018596) (w 0x119409a8041005a 0x96403580b3006e 0xa4008864d0172 0x7c05182cb01aa)) (q (w 0x264083807d016a 0x30c05540138002 0xd841c185790f3e 0xb6c03680af014a) (w 0xf40088b1d0026 0x189c06a80b50052 0x28c002801700fa 0x2641658001020e)))))) (q (q (q (q (q (w 0x2da000c0b9003e 0xe24010401187ae 0x15c20840138002 0x52c13d86710022) (w 0x5e0a48107013a 0x7e17b82670449 0x3ea010c03f134d 0x24c328889d0baa)) (q (w 0x11e40ab84bd0036 0xf7c040870308ea 0x18c2c681650112 0x197c39486df0076) (w 0x1c3c3888749123a 0xb44196870b0e1a 0x38c14f80170332 0x26c0048021005e))) (q (q (w 0x960008067013a 0x11d439481f7041d 0x66418383730e1e 0x41df8055053e) (w 0x340368014804f 0xd9c13d80e70022 0x9445180270582 0x5c04d8021005e)) (q (w 0x19c00483e1013a 0x384025805c801b 0xa8c04280490042 0x32008c067007e) (w 0x44017829f02ce 0x3a402e40158012 0x5e033809b0072 0xdda012c0271145)))) (q (q (q (w 0x413d884d05b2 0x6fc0bc884c804f 0x5c008802f004e 0x1b7c012801f0002) (w 0x1c3c3888a770e52 0x3416783e10d82 0x24008802f053e 0x7e0008017002a)) (q (w 0x2cc294804f0089 0x197c12088a3020e 0x12c03586c10e1e 0x5c00f80c100ba) (w 0xb3c008802f002a 0x360048067001a 0x163438880c901f1 0x5614f82d1065a))) (q (q (w 0x2cc166809101e1 0x47c00a88a3020e 0x55c44e893d07a6 0x5c01780ff01c6) (w 0x110c21c80670022 0x4004800d085e 0xa4400e80768013 0x201c1a28b87008e)) (q (w 0x1c0c23a84790126 0x2474394808b0982 0x1e343c7809d1222 0x1634546847f0f16) (w 0x14fc1df83e105a2 0x400480170ffe 0x1a40a787f8801b 0x1cc04387f705b2))))) (q (q (q (q (w 0x46000801700fa 0x744260809d0c31 0x10dc3c68807123a 0x5fc2c6800d151a) (w 0x1ffc29f8011101a 0x260008009002e 0x36419e869d0ff1 0x58400282a3006a)) (q (w 0xf9c0118acc801b 0x5bc03d801b0e2e 0xef42fc82ff060e 0x16e414680010b52) (w 0x343fa854107be 0x1ed438a87b90ff6 0x1ec436f87af0e82 0x14168858d017e))) (q (q (w 0x41a9800902c2 0x15045b38612801b 0x20c14b803d067a 0x253c05383cb053a) (w 0x1ee43fd800d0182 0x1ebc3a087b50e2a 0x163405f87b10dbe 0x24002816105a2)) (q (w 0x1d41b0400d8002 0x2fc3d886df001a 0x2400282d10b1a 0x4c027400d8002) (w 0x13412b80d70082 0x35419e87f5029e 0x584033810700fa 0x6ba008c0010012)))) (q (q (q (w 0x20c14b803d0a82 0x10c421e829d0ffe 0x16342fc8485001a 0x584008837d02fe) (w 0x260008009000a 0xe00480670005 0x362fc8005800a 0x2008c2a50011)) (q (w 0x10f40024013868a 0x5e1e58004802b 0x200dc4870009 0x1e7c002401d883e) (w 0x8e35b8000803f 0x1e00080070011 0x12012ca7f0011 0x2c1400040059406))) (q (q (w 0xa64758008804f 0xae00481130001 0x2016c0cb0011 0x3c0044001829e) (w 0x2606f8008801f 0x1bfa001c00301b5 0xa00cc0090032 0x12401080070be2)) (q (w 0x44033802d007e 0x2dac0068b308043 0x1bc313403190b6 0x1f40a4866d09fe) (w 0x21341df8031020e 0x84017802b0002 0xb0c033802d0012 0x60088019009a))))))))) (q (q (q (w 0x124003800b0005 0x19c016800f007e 0xa6442640038022 0x342c68101003e) (w 0xc013802f0002 0x1e0088067005a 0x228c14c801501a1 0x6c0c982cf10b6)) (q (w 0x44033802d0002 0x1e0038003005e 0x5c009815b0e99 0x213442a83bf000a) (w 0x8c047804d003a 0xa43138107085e 0xbc003807d004a 0x400d81930006))) (w 0x88067005a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2487440 : (runProg 6 (evenMask 217) (s2487440,get4 s2487440 0) p2487440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h22 h32 h48 h56 h60 h63 h90 h91 h122 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2487440 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,Z2152,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z321 71),Z4086,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1347,Z2339,Z3260⟩,⟨Z512,(R (R u32 Z1629 32) u64 64),Z2568,Z3578⟩,⟨(R u71 Z751 71),(R u101 Z1895 101),(R u22 Z2760 22),Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3971,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z1030 22),Z2201,(R u124 Z3097 124)⟩,⟨⟨(R u71 Z367 71),Z4109,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u90 Z1434 90),Z2374,Z3333⟩,⟨Z570,Z1729,Z2618,Z3645⟩,⟨(R (R Z809 u96 96) u112 112),(R u101 Z1937 101),(R (R Z2805 u86 86) u120 120),Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3994,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1169 71),Z2238,(R u121 Z3138 121)⟩,⟨⟨Z440,Z4135,Z440,Z440⟩,Z1500,(R u48 Z2444 48),Z3413⟩,⟨Z618,Z1763,(R u56 Z2654 56),Z3710⟩,⟨(R u22 Z865 22),(R u48 Z2029 48),(R u57 Z2914 57),Z3899⟩⟩,⟨⟨⟨Z187,Z4052,Z187,Z187⟩,(R u90 Z1315 90),(R u37 Z2296 37),Z3194⟩,⟨Z479,Z1553,Z2511,Z3498⟩,⟨Z694,Z1846,Z2700,Z3758⟩,⟨Z919,Z2117,(R u121 Z2935 121),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3954,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z995 u24 24),Z2161,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u71 Z331 71),Z4092,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1358,(R u48 Z2343 48),(R u124 Z3291 124)⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),Z2580,Z3613⟩,⟨(R u48 Z765 48),(R u101 Z1901 101),(R u56 (R u22 Z2766 22) 56),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3978,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1064,Z2220,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u1 Z392 1),Z4115,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1447,(R Z2379 u112 112),Z3341⟩,⟨Z588,Z1737,Z2626,Z3654⟩,⟨(R u1 Z823 1),Z1958,(R u56 Z2813 56),Z3873⟩⟩,⟨⟨⟨Z141,(R Z4036 u91 91),Z141,Z141⟩,(R u71 Z1175 71),(R u124 Z2257 124),(R u121 Z3149 121)⟩,⟨⟨Z451,Z4142,Z451,Z451⟩,(R u22 Z1508 22),(R u48 Z2453 48),Z3433⟩,⟨Z628,Z1788,Z2663,Z3716⟩,⟨(R u22 Z877 22),Z2064,(R u57 Z2918 57),Z3907⟩⟩,⟨⟨⟨Z247,Z4056,Z247,Z247⟩,(R u90 Z1320 90),(R u101 Z2311 101),Z3204⟩,⟨(R u90 Z483 90),(R u32 Z1558 32),(R u121 Z2525 121),Z3512⟩,⟨Z703,Z1866,(R u101 Z2729 101),Z3762⟩,⟨Z928,Z2136,(R u121 Z2939 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3960,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1020,(R Z2168 u122 122),(R u124 Z3083 124)⟩,⟨⟨(R u7 Z335 7),Z4100,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1364,Z2348,Z3319⟩,⟨Z550,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122),Z3617⟩,⟨(R u48 Z771 48),(R u37 Z1908 37),(R u22 Z2771 22),Z3829⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3985,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R u22 Z1100 22) u24 24),(R u48 Z2224 48),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z415 65),Z4122,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1475,(R u48 Z2389 48),Z3372⟩,⟨Z596,Z1753,Z2644,Z3661⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1974 7) 37),(R Z2856 u120 120),Z3877⟩⟩,⟨⟨⟨Z159,(R Z4040 u91 91),Z159,Z159⟩,(R u57 Z1250 57),(R u124 Z2265 124),(R Z3180 u64 64)⟩,⟨⟨(R Z461 u26 26),Z4156,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u32 (R u22 Z1515 22) 32),(R (R u48 Z2459 48) u64 64),Z3439⟩,⟨(R Z647 u69 69),Z1817,Z2677,Z3722⟩,⟨Z894,(R u57 Z2076 57),(R u57 Z2922 57),Z3915⟩⟩,⟨⟨⟨Z291,Z4063,Z291,Z291⟩,(R u90 Z1328 90),(R u101 Z2320 101),(R Z3209 u122 122)⟩,⟨Z488,Z1594,Z2541,Z3519⟩,⟨(R u7 Z722 7),(R u37 Z1873 37),(R u101 Z2738 101),Z3775⟩,⟨Z947,Z2141,(R u121 Z2943 121),(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3967,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z1024 22),Z2193,(R u124 Z3087 124)⟩,⟨⟨(R u71 Z362 71),Z4104,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u32 Z1399 32),Z2362,Z3324⟩,⟨Z560,Z1712,Z2594,Z3632⟩,⟨(R u48 (R u32 Z777 32) 48),(R u37 Z1912 37),Z2796,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3989,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R u48 Z2230 48),(R u57 Z3124 57)⟩,⟨⟨(R u65 Z424 65),(R Z4130 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1496,(R Z2430 u112 112),Z3385⟩,⟨Z602,Z1757,(R u56 Z2648 56),Z3668⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z2000 71) 101),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z3895⟩⟩,⟨⟨⟨Z163,(R Z4045 u91 91),Z163,Z163⟩,(R u121 (R u90 Z1270 90) 121),(R u37 Z2278 37),(R Z3184 u64 64)⟩,⟨⟨(R u90 Z472 90),(R Z4167 u63 63),(R u90 Z472 90),(R u90 Z472 90)⟩,(R u90 Z1533 90),(R u57 Z2490 57),Z3454⟩,⟨Z675,Z1839,(R u124 Z2688 124),Z3753⟩,⟨Z906,(R u121 Z2102 121),(R u57 Z2926 57),Z3920⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4082,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R u90 Z1338 90) u122 122),(R u48 Z2332 48),Z3245⟩,⟨Z499,(R u32 Z1609 32),Z2564,Z3572⟩,⟨(R u71 Z742 71),(R u101 Z1889 101),Z2753,Z3782⟩,⟨(R Z969 u91 91),Z2145,(R u57 Z2952 57),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z991 u24 24),Z2154,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z322 71),Z4087,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1349,(R u48 Z2340 48),Z3261⟩,⟨Z523,(R (R u32 (R Z1630 u24 24) 32) u64 64),Z2571,Z3579⟩,⟨Z758,(R u101 Z1896 101),(R u22 Z2762 22),Z3791⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1032 22),Z2217,(R u124 Z3098 124)⟩,⟨⟨(R u71 Z369 71),Z4112,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u124 (R u90 Z1435 90) 124),Z2375,Z3335⟩,⟨Z571,Z1732,Z2619,Z3651⟩,⟨(R (R Z810 u96 96) u112 112),(R u101 Z1939 101),Z2806,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3997,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1171 71),(R u48 Z2241 48),(R u121 Z3142 121)⟩,⟨⟨Z441,Z4138,Z441,Z441⟩,(R u32 (R u22 Z1502 22) 32),(R u48 Z2446 48),Z3415⟩,⟨(R Z621 u5 5),Z1765,Z2657,Z3712⟩,⟨Z868,(R u56 Z2030 56),(R u57 Z2915 57),Z3900⟩⟩,⟨⟨⟨Z188,Z4053,Z188,Z188⟩,(R u90 Z1316 90),(R u101 Z2304 101),Z3198⟩,⟨(R u90 Z480 90),(R u32 Z1554 32),(R u121 Z2516 121),Z3508⟩,⟨Z700,Z1852,(R u37 Z2703 37),Z3759⟩,⟨Z922,Z2126,(R u121 Z2936 121),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z996 u24 24),(R Z2164 u122 122),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z332 71),Z4093,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1360,(R u48 Z2344 48),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨Z547,(R u37 (R u1 Z1672 1) 37),Z2583,Z3614⟩,⟨(R u48 (R u32 Z768 32) 48),(R u101 (R Z1904 u69 69) 101),(R u56 Z2767 56),Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3979 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1067,Z2221,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u1 Z396 1),Z4116,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1468,(R Z2381 u112 112),Z3351⟩,⟨Z593,Z1749,Z2641,Z3656⟩,⟨Z833,(R u37 (R u7 Z1962 7) 37),Z2843,Z3874⟩⟩,⟨⟨⟨Z155,(R Z4037 u91 91),Z155,Z155⟩,(R (R (R Z1232 u86 86) u96 96) u120 120),(R u124 Z2259 124),(R u121 Z3150 121)⟩,⟨⟨Z453,Z4145,Z453,Z453⟩,(R u22 Z1509 22),(R (R u48 Z2456 48) u64 64),Z3434⟩,⟨Z631,Z1799,(R u56 Z2666 56),Z3718⟩,⟨Z880,(R u57 Z2067 57),(R u57 Z2919 57),Z3908⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4057,(R u22 Z261 22),(R u22 Z261 22)⟩,(R u90 Z1322 90),(R u101 Z2313 101),(R Z3205 u122 122)⟩,⟨Z484,(R u32 Z1559 32),(R u121 Z2529 121),Z3514⟩,⟨Z704,Z1868,(R u101 Z2732 101),Z3763⟩,⟨Z932,Z2138,(R u121 Z2940 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3963 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1021,(R Z2169 u122 122),(R u124 Z3084 124)⟩,⟨⟨(R u7 Z339 7),(R Z4101 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1365,Z2349,Z3321⟩,⟨Z551,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3618⟩,⟨(R u48 (R u32 Z774 32) 48),(R u37 Z1909 37),(R u22 Z2772 22),Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3986,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u22 Z1102 22) u24 24),Z2225,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z418 65),Z4123,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1483,(R Z2408 u63 63),Z3373⟩,⟨Z597,Z1754,Z2645,Z3663⟩,⟨(R u65 Z847 65),(R u101 (R u71 Z1988 71) 101),(R u56 Z2862 56),Z3878⟩⟩,⟨⟨⟨Z160,(R Z4041 u91 91),Z160,Z160⟩,(R u57 Z1251 57),(R u124 Z2269 124),(R Z3181 u64 64)⟩,⟨⟨(R Z465 u26 26),(R Z4157 u63 63),(R Z465 u26 26),(R Z465 u26 26)⟩,(R u32 Z1516 32),(R (R u48 Z2460 48) u64 64),Z3443⟩,⟨(R Z649 u69 69),Z1818,(R u124 Z2681 124),Z3724⟩,⟨(R u90 Z899 90),(R u121 Z2093 121),(R u57 Z2923 57),Z3916⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),(R Z4064 u63 63),(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R u90 Z1331 90),Z2325,(R Z3210 u122 122)⟩,⟨Z493,Z1595,Z2551,Z3524⟩,⟨(R u7 Z723 7),(R u37 Z1879 37),(R u101 Z2742 101),Z3776⟩,⟨Z950,Z2142,(R u121 Z2944 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3968,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z1025 22),Z2194,(R u124 Z3088 124)⟩,⟨⟨(R u71 Z363 71),Z4105,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u32 Z1400 32),Z2365,Z3327⟩,⟨Z563,Z1723,Z2613,Z3633⟩,⟨(R u48 (R u32 Z778 32) 48),(R u101 Z1932 101),(R (R Z2801 u86 86) u120 120),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3990,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),Z2232,(R u121 Z3132 121)⟩,⟨⟨(R u65 Z427 65),(R Z4131 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1497,(R Z2432 u112 112),Z3390⟩,⟨Z605,Z1758,Z2650,Z3670⟩,⟨(R u65 Z856 65),Z2011,(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3896⟩⟩,⟨⟨⟨Z164,(R Z4048 u91 91),Z164,Z164⟩,(R u121 (R u90 Z1271 90) 121),(R u37 Z2285 37),Z3186⟩,⟨Z473,Z1536,(R u57 Z2493 57),Z3458⟩,⟨Z678,Z1842,Z2689,Z3754⟩,⟨(R u90 Z910 90),(R u121 Z2106 121),(R u57 Z2927 57),Z3921⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4083,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R u90 Z1339 90) u122 122),(R u48 Z2333 48),Z3246⟩,⟨Z500,(R u32 Z1618 32),Z2565,Z3574⟩,⟨(R u71 Z745 71),(R u101 Z1890 101),(R u56 Z2754 56),Z3783⟩,⟨Z970,Z2147,(R u57 Z2954 57),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z992 u24 24),Z2156,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u71 Z327 71),Z4088,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1352,(R u48 Z2341 48),Z3262⟩,⟨(R Z540 u91 91),(R (R u32 (R Z1631 u24 24) 32) u64 64),Z2574,Z3589⟩,⟨Z759,(R u101 Z1898 101),(R u56 Z2764 56),Z3792⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3974,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1034,Z2218,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u71 Z370 71),(R Z4113 u63 63),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u124 (R u90 Z1436 90) 124),(R Z2377 u112 112),Z3337⟩,⟨Z572,Z1734,Z2620,Z3652⟩,⟨Z811,(R u101 Z1941 101),(R u56 Z2807 56),Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3998 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1172 71),(R u124 Z2252 124),(R u121 Z3143 121)⟩,⟨⟨Z444,(R Z4139 u63 63),Z444,Z444⟩,(R u32 Z1503 32),(R u48 Z2448 48),Z3417⟩,⟨(R Z623 u5 5),Z1773,(R u56 Z2659 56),Z3713⟩,⟨(R u22 Z871 22),(R u56 (R u48 Z2031 48) 56),(R u57 Z2916 57),(R Z3905 u91 91)⟩⟩,⟨⟨⟨Z189,Z4054,Z189,Z189⟩,(R u90 Z1317 90),(R u101 Z2307 101),Z3199⟩,⟨Z481,(R u32 Z1555 32),(R u121 Z2519 121),Z3509⟩,⟨Z701,Z1860,(R u37 Z2716 37),Z3760⟩,⟨Z924,Z2134,(R u121 Z2937 121),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1017,(R Z2166 u122 122),(R u121 Z3037 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4094,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1362,(R u48 Z2345 48),Z3317⟩,⟨Z548,(R u37 (R u1 Z1677 1) 37),Z2586,Z3615⟩,⟨Z769,Z1905,(R u56 (R u22 Z2768 22) 56),Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1072 u69 69) u86 86),Z2222,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R u1 Z398 1),Z4120,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1469,Z2382,Z3352⟩,⟨Z594,Z1750,Z2642,Z3658⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1971 7) 37),Z2850,Z3875⟩⟩,⟨⟨⟨Z156,(R Z4038 u91 91),Z156,Z156⟩,Z1235,(R u124 Z2263 124),Z3158⟩,⟨⟨Z455,(R Z4146 u63 63),Z455,Z455⟩,Z1510,(R u48 Z2457 48),Z3436⟩,⟨Z632,Z1813,(R u124 Z2675 124),Z3719⟩,⟨(R u22 Z883 22),(R u57 Z2070 57),(R u57 Z2920 57),Z3913⟩⟩,⟨⟨⟨(R u22 Z264 22),Z4059,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u90 Z1325 90),(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨(R u90 Z485 90),Z1564,(R u121 Z2532 121),Z3515⟩,⟨(R u7 Z710 7),Z1869,(R u101 Z2734 101),Z3764⟩,⟨Z935,Z2139,(R u121 Z2941 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,Z2170,(R u124 Z3085 124)⟩,⟨⟨(R u7 Z341 7),(R Z4102 u63 63),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1366,Z2354,Z3322⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3619⟩,⟨(R u32 Z775 32),(R u37 Z1910 37),(R u22 Z2773 22),Z3831⟩⟩,⟨⟨⟨Z87,Z3987,Z87,Z87⟩,(R u7 Z1145 7),Z2227,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z421 65),Z4128,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1494,Z2420,Z3382⟩,⟨Z598,Z1755,Z2646,Z3665⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1997 71) 101),(R u56 Z2871 56),Z3879⟩⟩,⟨⟨⟨Z161,(R Z4042 u91 91),Z161,Z161⟩,(R u57 Z1254 57),(R Z2271 u112 112),(R Z3182 u64 64)⟩,⟨⟨(R u90 Z469 90),Z4160,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u22 Z1520 22),(R (R u48 Z2461 48) u64 64),Z3445⟩,⟨Z652,Z1830,(R u124 Z2682 124),Z3745⟩,⟨(R u90 Z904 90),(R u121 Z2096 121),(R u57 Z2924 57),Z3918⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4079,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u90 Z1336 90) u122 122),Z2329,Z3239⟩,⟨Z496,(R (R Z1600 u91 91) u96 96),Z2562,Z3528⟩,⟨(R u71 Z736 71),(R u37 Z1880 37),(R u101 Z2745 101),Z3778⟩,⟨(R Z964 u91 91),Z2143,(R (R u121 Z2945 121) u122 122),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3969,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1027 22),Z2195,(R u124 Z3095 124)⟩,⟨⟨(R u71 Z365 71),Z4106,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1402,Z2372,Z3328⟩,⟨Z567,Z1726,Z2615,Z3635⟩,⟨(R (R Z807 u96 96) u112 112),(R u101 Z1933 101),(R (R Z2802 u86 86) u120 120),Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3991,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R u48 Z2234 48),(R u121 Z3136 121)⟩,⟨⟨(R u65 Z431 65),Z4132,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1498,(R u48 Z2437 48),Z3397⟩,⟨Z609,Z1760,Z2651,Z3707⟩,⟨Z859,(R u56 (R u48 Z2025 48) 56),(R (R u56 (R Z2884 u24 24) 56) u64 64),Z3897⟩⟩,⟨⟨⟨Z181,(R (R Z4049 u63 63) u91 91),Z181,Z181⟩,(R u121 Z1279 121),(R u37 Z2287 37),Z3188⟩,⟨(R u90 Z476 90),(R u90 Z1545 90),(R u57 Z2499 57),Z3479⟩,⟨Z685,Z1843,(R u124 Z2693 124),Z3756⟩,⟨(R Z913 u86 86),(R u121 Z2109 121),(R u57 Z2928 57),Z3922⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4084,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R u90 Z1340 90) u122 122),Z2335,Z3258⟩,⟨Z503,(R u32 (R Z1627 u24 24) 32),Z2566,Z3575⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),(R u56 Z2755 56),Z3784⟩,⟨Z973,Z2148,Z2999,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z994,Z2158,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u71 Z328 71),Z4091,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1355,(R u48 Z2342 48),Z3263⟩,⟨(R Z545 u91 91),(R (R u32 (R Z1632 u24 24) 32) u64 64),Z2577,Z3591⟩,⟨(R u32 Z764 32),(R u101 Z1899 101),(R u56 Z2765 56),Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1049 u5 5),Z2219,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨Z387,Z4114,Z387,Z387⟩,(R u124 Z1440 124),(R Z2378 u112 112),Z3339⟩,⟨Z587,Z1735,Z2623,Z3653⟩,⟨(R u1 Z814 1),Z1957,(R u56 Z2810 56),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4034 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1174 71),Z2253,(R u121 Z3144 121)⟩,⟨⟨Z447,Z4141,Z447,Z447⟩,(R u32 Z1504 32),(R u48 Z2450 48),Z3432⟩,⟨(R Z625 u5 5),Z1787,(R u56 Z2660 56),Z3715⟩,⟨(R u22 Z876 22),(R (R Z2061 u112 112) u120 120),(R u57 Z2917 57),(R Z3906 u91 91)⟩⟩,⟨⟨⟨Z190,Z4055,Z190,Z190⟩,(R u90 Z1319 90),(R u101 Z2310 101),Z3200⟩,⟨(R u90 Z482 90),(R u32 Z1556 32),(R u121 Z2523 121),Z3510⟩,⟨Z702,Z1865,Z2722,Z3761⟩,⟨Z926,Z2135,(R u121 Z2938 121),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3959 u63 63),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1018,(R Z2167 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,Z1363,Z2347,Z3318⟩,⟨Z549,(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122),Z3616⟩,⟨(R u32 Z770 32),(R u37 Z1906 37),Z2770,Z3828⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u22 Z1098 22) u24 24),Z2223,Z3105⟩,⟨⟨Z410,Z4121,Z410,Z410⟩,Z1470,(R u48 Z2383 48),Z3359⟩,⟨Z595,Z1752,Z2643,Z3660⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1973 7) 37),(R Z2855 u120 120),Z3876⟩⟩,⟨⟨⟨Z158,(R Z4039 u91 91),Z158,Z158⟩,(R u57 Z1248 57),Z2264,(R Z3179 u64 64)⟩,⟨⟨Z458,Z4153,Z458,Z458⟩,(R u32 (R u22 Z1514 22) 32),(R (R u48 Z2458 48) u64 64),Z3437⟩,⟨Z635,Z1814,Z2676,Z3721⟩,⟨(R u90 Z892 90),(R u57 Z2074 57),(R u57 Z2921 57),Z3914⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4060,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u90 Z1326 90),(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨(R u90 Z486 90),Z1565,Z2537,Z3517⟩,⟨(R u7 Z713 7),Z1870,(R u101 Z2736 101),Z3773⟩,⟨Z943,Z2140,(R u121 Z2942 121),(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,Z1023,Z2191,(R u124 Z3086 124)⟩,⟨⟨(R Z360 u24 24),Z4103,(R Z360 u24 24),(R Z360 u24 24)⟩,Z1394,Z2361,Z3323⟩,⟨Z558,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122),Z3620⟩,⟨(R u48 Z776 48),(R u37 Z1911 37),Z2784,Z3832⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,(R u7 Z1146 7),(R u48 Z2228 48),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z422 65),Z4129,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1495,Z2427,Z3384⟩,⟨Z599,Z1756,Z2647,Z3666⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z1999 71) 101),(R (R u56 Z2880 56) u64 64),Z3881⟩⟩,⟨⟨⟨Z162,(R Z4044 u91 91),Z162,Z162⟩,(R u121 (R u90 Z1268 90) 121),Z2276,Z3183⟩,⟨⟨Z470,(R Z4161 u63 63),Z470,Z470⟩,(R u90 Z1532 90),Z2488,Z3452⟩,⟨Z657,Z1831,(R u124 Z2687 124),Z3752⟩,⟨(R u90 Z905 90),(R u121 Z2100 121),(R u57 Z2925 57),Z3919⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4080,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u90 Z1337 90) u122 122),(R u48 Z2330 48),Z3240⟩,⟨Z497,(R u32 Z1607 32),Z2563,Z3534⟩,⟨(R u71 Z739 71),(R u37 (R Z1888 u5 5) 37),Z2748,Z3780⟩,⟨(R Z967 u91 91),Z2144,(R u57 Z2951 57),(R Z3943 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3970,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u22 Z1028 22),Z2198,(R u124 Z3096 124)⟩,⟨⟨(R u71 Z366 71),Z4108,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u32 Z1411 32),Z2373,Z3331⟩,⟨Z569,Z1727,Z2616,Z3644⟩,⟨(R (R Z808 u96 96) u112 112),(R u101 Z1936 101),(R (R Z2803 u86 86) u120 120),Z3841⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3993,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1167 71),(R u48 Z2236 48),(R u121 Z3137 121)⟩,⟨⟨Z436,Z4134,Z436,Z436⟩,Z1499,(R u48 Z2439 48),Z3401⟩,⟨Z612,Z1761,(R u56 Z2653 56),Z3708⟩,⟨Z864,(R u56 (R u48 Z2028 48) 56),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z3898⟩⟩,⟨⟨⟨Z183,Z4051,Z183,Z183⟩,(R u121 Z1280 121),(R u37 Z2291 37),Z3193⟩,⟨(R u90 Z478 90),(R (R Z1550 u86 86) u96 96),(R u57 Z2503 57),Z3481⟩,⟨Z688,Z1844,(R Z2696 u120 120),Z3757⟩,⟨Z917,Z2112,(R u57 Z2929 57),Z3923⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4085,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1342,Z2336,Z3259⟩,⟨Z509,(R (R u32 (R Z1628 u24 24) 32) u64 64),Z2567,Z3577⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),(R u56 (R u22 Z2757 22) 56),Z3786⟩,⟨Z979,Z2150,(R u57 Z3013 57),Z3948⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2487440 ok2487440)
