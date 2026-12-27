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
private def s2487440 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201194520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727112241161) (lf 117112149942421) (lf 7986798647)) (node (node (lf 1433745) (lf 14228676692) (lf 1433745) (lf 1433745)) (lf 34638441930775) (lf 68725718605853) (lf 9445881521099733975230)) (node (lf 47832447049751) (lf 1441185969646010400) (lf 130307766132963) (lf 3506487)) (node (lf 14966841503) (lf 1794255) (lf 7315742821) (lf 3457383))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (lf 7181000739) (lf 122610110881991) (lf 17248755897)) (node (node (lf 14026940553) (lf 126457259802696) (lf 14026940553) (lf 14026940553)) (lf 12416524441) (lf 139103053717661) (lf 3449251)) (node (lf 84628054252196339615170568) (lf 55531042086981) (lf 108203214755541699262988326) (lf 3227975)) (node (lf 88521290481808) (lf 15906480325) (lf 138554371768524) (lf 3252619))) (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 48933972287513) (lf 16980598971)) (node (node (lf 1220629) (lf 126458065109076) (lf 1220629) (lf 1220629)) (lf 1548349) (lf 6376005665) (lf 3195157)) (node (lf 50031738707987) (lf 8412670172895966150788) (lf 7047274537) (lf 3424597)) (node (lf 2751766563) (lf 5436416017) (lf 974965) (lf 11274616839))) (node (node (node (lf 110512261243017) (lf 13087752250) (lf 110512261243017) (lf 110512261243017)) (lf 12685090995) (lf 8255135771) (lf 139105067049149)) (node (lf 117108525703317) (lf 1564735) (lf 106993846205060452603936802) (lf 3162407)) (node (lf 121508719763613) (lf 119310502125765) (lf 1925227) (lf 3375457)) (node (lf 30239321546787) (lf 1744981) (lf 2056439) (lf 14362402902)))) (node (node (node (node (lf 1597573) (lf 125354526933016) (lf 1597573) (lf 1597573)) (lf 10920940896786378440712) (lf 121510330671253) (lf 2023639)) (node (node (lf 1695903) (lf 15302418532) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 8389369933) (lf 17249067261)) (node (lf 1253401) (lf 565315) (lf 130307766132901) (lf 3350935)) (node (lf 2214846489) (lf 1925339) (lf 893029) (lf 3285391))) (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 129205167055019) (lf 9076770979996205891734) (lf 140753998905528)) (node (node (lf 1812111379) (lf 14228774996) (lf 1812111379) (lf 1812111379)) (lf 1531963) (lf 1135028616763637916) (lf 3383707)) (node (lf 119309428007061) (lf 97926681115943859833552900) (lf 131407277777095) (lf 3424585)) (node (lf 2886000675) (lf 1695823) (lf 7449927727) (lf 3375485))) (node (node (node (lf 1122313) (lf 548918) (lf 1122313) (lf 1122313)) (lf 16040583343) (lf 14564384969) (lf 16846250171)) (node (node (lf 15944596496389) (lf 126458199326806) (lf 15944596496389) (lf 15944596496389)) (lf 4094124061) (lf 5973352481) (lf 3408153)) (node (lf 102815008792731) (lf 98531217785703672605851654) (lf 57731139051561) (lf 3359063)) (node (lf 6778331173) (lf 1728595) (lf 958515) (lf 12482723847))) (node (node (node (lf 1155085) (lf 116560715481146) (lf 1155085) (lf 1155085)) (lf 12685041813) (lf 14832853147) (lf 139104127525053)) (node (lf 10537312389) (lf 4228309039) (lf 15772475619) (lf 3457321)) (node (lf 8117414155484147122316) (lf 7969930299079227113608) (lf 16040960235) (lf 3490145)) (node (lf 30239724199971) (lf 64327672045589) (lf 2056419) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 92369446043676) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 990909030104334484) (lf 17249001705)) (node (node (lf 1140957193) (lf 16913031292) (lf 1140957193) (lf 1140957193)) (lf 93696104730989123407855638) (lf 68725718556701) (lf 3195139)) (node (lf 48929945346069) (lf 1614019) (lf 1062977070778040484) (lf 3473729)) (node (lf 2214830105) (lf 7315529805) (lf 8389501029) (lf 3457393))) (node (node (node (lf 13221666949) (lf 11274838056) (lf 13221666949) (lf 13221666949)) (lf 1351139265865924620) (lf 5973401685) (lf 8389615723)) (node (node (lf 10134659219) (lf 15435874383) (lf 10134659219) (lf 10134659219)) (lf 105016045559979) (lf 6376054815) (lf 3178765)) (node (lf 7969822186296669536392) (lf 117111478853765) (lf 9076843046387410583718) (lf 3162443)) (node (lf 12013838499) (lf 909391) (lf 1144045712696787118) (lf 3473789))) (node (node (node (lf 40133852274697) (lf 1695798) (lf 40133852274697) (lf 40133852274697)) (lf 3691405347) (lf 14564368537) (lf 14020088513050675347516)) (node (node (lf 10182728842672787832836) (lf 138553766936676) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1024061) (lf 1585318752055590944) (lf 3522841)) (node (lf 981871590655615122) (lf 8486466157489704943750) (lf 128108608659625) (lf 3490135)) (node (lf 125905424130211) (lf 6107619411) (lf 974899) (lf 13422362631))) (node (node (node (lf 112710479093893) (lf 138550948364346) (lf 112710479093893) (lf 112710479093893)) (lf 12416491669) (lf 14698569883) (lf 1139548160517701820)) (node (lf 7822122132367603810436) (lf 140200551866543) (lf 1876069) (lf 3195179)) (node (lf 4228112407) (lf 647245) (lf 16040943843) (lf 3375461)) (node (lf 127004935774371) (lf 102762974708232082422267924) (lf 1859763) (lf 2080903)))) (node (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (lf 3154468899) (lf 103367511432038939215151126) (lf 16577798329)) (node (node (lf 10805715085) (lf 13893173320) (lf 10805715085) (lf 10805715085)) (lf 3825655849) (lf 121510733455517) (lf 3285391)) (node (lf 31337759285257) (lf 1613893) (lf 1892455) (lf 3178821)) (node (lf 270361) (lf 5167947789) (lf 139104127590605) (lf 3359091))) (node (node (node (lf 73735) (lf 13892911144) (lf 73735) (lf 73735)) (lf 7449468967) (lf 5973401625) (lf 8255135803)) (node (node (lf 10403111059) (lf 2080847) (lf 10403111059) (lf 10403111059)) (lf 9224227824150620029082) (lf 1004422578034032798) (lf 3244303)) (node (lf 32437673631771) (lf 125907840311429) (lf 7047274597) (lf 3293515)) (node (lf 15235080355) (lf 1958095) (lf 202317522370664) (lf 10200743943))) (node (node (node (lf 79791760533807327459983364) (lf 15435874358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1466531) (lf 6376104027) (lf 14020088509751603462204)) (node (node (lf 10537312403) (lf 17047715964) (lf 10537312403) (lf 10537312403)) (lf 16980091067) (lf 6913040483) (lf 3440925)) (node (lf 85837127663781805736280084) (lf 99135754527527676485877828) (lf 15638241449) (lf 3244383)) (node (lf 125905424130181) (lf 14698602707) (lf 811091) (lf 1695879))) (node (node (node (lf 647215) (lf 1695811) (lf 647215) (lf 647215)) (lf 101167016476820) (lf 8389369947) (lf 141304358887647)) (node (lf 30238650343447) (lf 4228358177) (lf 107598382910851810972958756) (lf 3359031)) (node (lf 10671579287) (lf 1695949) (lf 1941613) (lf 3506533)) (node (lf 1035923583015338118) (lf 119311307530437) (lf 8389566549) (lf 102264782405656))))) (node (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 10920724715757726105608) (lf 121510599237829) (lf 7986667575)) (node (node (lf 1695889) (lf 14362001475) (lf 1695889) (lf 1695889)) (lf 31339772698647) (lf 6241820749) (lf 9445881521099197104318)) (node (lf 118207768879251) (lf 175926021685280) (lf 128108474425509) (lf 3522871)) (node (lf 1318945) (lf 1925327) (lf 8389501035) (lf 3506535))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 7181131819) (lf 9076798002144061571270) (lf 15638143161)) (node (node (lf 14027071633) (lf 138551887888456) (lf 14027071633) (lf 14027071633)) (lf 1515689) (lf 139103053652125) (lf 3482023)) (node (lf 84628054252200188107210760) (lf 55531042021381) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 88521156264080) (lf 15906611405) (lf 1957999) (lf 3449251))) (node (node (node (lf 1237127) (lf 138549740404776) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 5973286937) (lf 17114816747)) (node (node (lf 15944596496403) (lf 138552693194836) (lf 15944596496403) (lf 15944596496403)) (lf 499771) (lf 6241853521) (lf 3227925)) (node (lf 10404368998033204142098) (lf 1630279) (lf 57731273269289) (lf 3473749)) (node (lf 55528088969251) (lf 5436416017) (lf 1007733) (lf 11275395112))) (node (node (node (lf 6198790635083801870468) (lf 109963645616186) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12416606373) (lf 14967087323) (lf 141304224653533)) (node (lf 10268876933) (lf 4228341815) (lf 15504023779) (lf 3375401)) (node (lf 8117288054694580748428) (lf 128107668906183) (lf 7449976939) (lf 3408225)) (node (lf 30239724216359) (lf 46734814781461) (lf 2023651) (lf 15301640199)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 10920940896786378424328) (lf 990910679573217476) (lf 17114783975)) (node (node (lf 1695919) (lf 15435874371) (lf 1695919) (lf 1695919)) (lf 65425170161687) (lf 6241755165) (lf 17249059068)) (node (lf 18143619768341) (lf 581699) (lf 128108474179749) (lf 3375425)) (node (lf 270367) (lf 1053962173398220994) (lf 8389501005) (lf 3375473))) (node (node (node (lf 13221568645) (lf 17046929436) (lf 13221568645) (lf 13221568645)) (lf 129205167022243) (lf 9076798002144061472918) (lf 135255501242552)) (node (node (lf 5570207763) (lf 14362001487) (lf 5570207763) (lf 5570207763)) (lf 94902964506261946789871642) (lf 1135028616360984732) (lf 3178761)) (node (lf 6789122479188201341064) (lf 117111747322053) (lf 9076870068535266394310) (lf 3457353)) (node (lf 87650737709102135901454371) (lf 663631) (lf 140203773485287) (lf 3391869))) (node (node (node (lf 22541666164741) (lf 1597494) (lf 22541666164741) (lf 22541666164741)) (lf 11879694480) (lf 14564384921) (lf 16846119099)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (lf 8389107771) (lf 1585318752055656528) (lf 3424537)) (node (lf 102814874558611) (lf 127008023060679) (lf 7047028777) (lf 3408215)) (node (lf 55528088969221) (lf 5839167571) (lf 1007735) (lf 12483354682))) (node (node (node (lf 1946296333) (lf 117660227125306) (lf 1946296333) (lf 1946296333)) (lf 12013838485) (lf 14967070931) (lf 1153060609606910172)) (node (lf 117108525670533) (lf 4228309023) (lf 15504007331) (lf 3506473)) (node (lf 8117414157133615890572) (lf 8560262138234951729288) (lf 15906726115) (lf 3514795)) (node (lf 56628540137507) (lf 102762974726248130400632900) (lf 2056403) (lf 16912449543)))) (node (node (node (node (lf 1597603) (lf 10469425180) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 990910679573102740) (lf 17249001689)) (node (node (lf 2214731785) (lf 2080835) (lf 2214731785) (lf 2214731785)) (lf 93696104703966975552176150) (lf 68725718491165) (lf 3227907)) (node (lf 18143619768329) (lf 1630403) (lf 1044961022799544484) (lf 3506497)) (node (lf 270365) (lf 5436448781) (lf 7315693645) (lf 3482023))) (node (node (node (lf 13221798021) (lf 13087604776) (lf 13221798021) (lf 13221798021)) (lf 1351139265865875468) (lf 48934106603593) (lf 8389615707)) (node (node (lf 10403094675) (lf 15436734566) (lf 10403094675) (lf 10403094675)) (lf 138001394393243) (lf 12913148743045081579550) (lf 3195149)) (node (lf 7969822190145161576584) (lf 125907571875973) (lf 9076870068535266164902) (lf 3195211)) (node (lf 15235063971) (lf 1712335) (lf 7449976913) (lf 3506557))) (node (node (node (lf 40134926016521) (lf 14227767350) (lf 40134926016521) (lf 40134926016521)) (lf 3691405331) (lf 14564270233) (lf 14020088513050675216444)) (node (node (lf 10182981046450943836164) (lf 17047519332) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 8389107741) (lf 1585318751787155488) (lf 3195163)) (node (lf 981886983952629915) (lf 1646665) (lf 15638257865) (lf 3539287)) (node (lf 15369281699) (lf 14430150867) (lf 1007715) (lf 13422878792))) (node (node (node (lf 112159850864772) (lf 17047175226) (lf 112159850864772) (lf 112159850864772)) (lf 12684927125) (lf 9224371956933029675162) (lf 1153060608667254972)) (node (lf 1237015) (lf 140200551866527) (lf 55531981545509) (lf 3309867)) (node (lf 6375596055) (lf 745551) (lf 16040943787) (lf 3391845)) (node (lf 127005338443943) (lf 102762974726246480931749908) (lf 1728691) (lf 85772107743256)))) (node (node (node (node (lf 2483101701) (lf 109961632350236) (lf 2483101701) (lf 2483101701)) (lf 3959808043) (lf 103367511405016791359471638) (lf 16577667257)) (node (node (lf 11879456909) (lf 116561655005256) (lf 11879456909) (lf 11879456909)) (lf 3825655833) (lf 139103053766813) (lf 3326211)) (node (lf 31338296188937) (lf 46734412161093) (lf 61029808136231) (lf 3195205)) (node (lf 270353) (lf 14027432133) (lf 138554371817700) (lf 3391859))) (node (node (node (lf 188423) (lf 116559507521576) (lf 188423) (lf 188423)) (lf 11879702695) (lf 48934106505241) (lf 17114833147)) (node (node (lf 12013723795) (lf 2080975) (lf 12013723795) (lf 12013723795)) (lf 9224227824150619963546) (lf 1144036915530023070) (lf 3326223)) (node (lf 32437539397651) (lf 125908377182341) (lf 57731273498697) (lf 3342667)) (node (lf 15235113123) (lf 1712209) (lf 202317522370640) (lf 10201653272))) (node (node (node (lf 79791760605864921497911300) (lf 16912449590) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466515) (lf 6241869851) (lf 141304224768237)) (node (lf 117108525670547) (lf 139100906021021) (lf 7181475939) (lf 3522845)) (node (lf 85837127663781805736230924) (lf 99135754527523827993837576) (lf 128108474212521) (lf 3277151)) (node (lf 15369281669) (lf 14430134419) (lf 811059) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 1597519) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103366039732372) (lf 6241869853) (lf 141304358887615)) (node (lf 47830836387863) (lf 4094107681) (lf 107598678058756990325784612) (lf 3408183)) (node (lf 12819095707) (lf 1679555) (lf 7315742821) (lf 3539301)) (node (lf 1384489) (lf 119311307530389) (lf 7852564565) (lf 10201096216))))) (node (node (node (node (node (lf 1204357) (lf 116558433779736) (lf 1204357) (lf 1204357)) (lf 10920940896786378440740) (lf 121510599237781) (lf 2089207)) (node (node (lf 1302663) (lf 14362894422) (lf 1302663) (lf 1302663)) (lf 34638307680295) (lf 8389369941) (lf 9445881518900173848766)) (node (lf 711652314142883974) (lf 175926021652512) (lf 130307497681061) (lf 3359035)) (node (lf 18144022470681) (lf 1794243) (lf 8389501029) (lf 3539303))) (node (node (node (lf 4630814725) (lf 125354795368476) (lf 4630814725) (lf 4630814725)) (lf 32438747488291) (lf 8191327264458147414166) (lf 140753999036632)) (node (node (lf 14027202705) (lf 17047289928) (lf 14027202705) (lf 14027202705)) (lf 1515673) (lf 995415378645057692) (lf 3514795)) (node (lf 84628054252200188107194376) (lf 97926090784102505085681668) (lf 108203214782563297027211302) (lf 3375433)) (node (lf 1335331) (lf 15906480269) (lf 7449960551) (lf 3187075))) (node (node (node (lf 1368199) (lf 17047027752) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 14564384981) (lf 17114816731)) (node (node (lf 46730922074131) (lf 17047388244) (lf 46730922074131) (lf 46730922074131)) (lf 4094124061) (lf 6241853473) (lf 3277077)) (node (lf 10404369013426501156891) (lf 56630687899719) (lf 7047258185) (lf 3490133)) (node (lf 6778298403) (lf 663569) (lf 958563) (lf 442375))) (node (node (node (lf 7379382255801213173892) (lf 12482895930) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416606357) (lf 14832853203) (lf 141304224653501)) (node (lf 117108257235077) (lf 4228341807) (lf 15772459235) (lf 3408169)) (node (lf 8117414157133615939732) (lf 128106595131529) (lf 7449960491) (lf 3440993)) (node (lf 56628003282983) (lf 64327672045637) (lf 2023635) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 990910679573217428) (lf 17114783959)) (node (node (lf 927837191354318982) (lf 15436636262) (lf 927837191354318982) (lf 927837191354318982)) (lf 93694038668630720082395158) (lf 8389369885) (lf 3162371)) (node (lf 13745439023113) (lf 680003) (lf 130307497435301) (lf 3408193)) (node (lf 18143888220177) (lf 1679437) (lf 1024109) (lf 3408241))) (node (node (node (lf 11074117765) (lf 11274731560) (lf 11074117765) (lf 11074117765)) (lf 128654538793122) (lf 9076798001593970114710) (lf 140753059381432)) (node (node (lf 1812127763) (lf 15301640271) (lf 1812127763) (lf 1812127763)) (lf 94905178124558541550665770) (lf 1826911) (lf 3211529)) (node (lf 7969714099905612644488) (lf 125907840344261) (lf 9076870068535266394278) (lf 3490121)) (node (lf 11208532131) (lf 647239) (lf 140203773452463) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 13422362678) (lf 40133852209157) (lf 40133852209157)) (lf 1466419) (lf 14564368585) (lf 2072701)) (node (node (lf 46730922074117) (lf 17047404630) (lf 46730922074117) (lf 46730922074117)) (lf 68723570860061) (lf 12986931216839938277408) (lf 3473689)) (node (lf 120407060603027) (lf 7896134315035445444742) (lf 15638257893) (lf 3424599)) (node (lf 6778298373) (lf 6107603027) (lf 974947) (lf 1105987))) (node (node (node (lf 1946263557) (lf 125356808634426) (lf 1946263557) (lf 1946263557)) (lf 12685090981) (lf 16846151899) (lf 1153060609606910140)) (node (lf 14295474325) (lf 34638576148527) (lf 15772442787) (lf 3522857)) (node (lf 2214846487) (lf 8560262142083443769480) (lf 16846266603) (lf 3539297)) (node (lf 56628540203047) (lf 102762089264516544363790356) (lf 2056371) (lf 16912539772)))) (node (node (node (node (lf 873787397950718084) (lf 102265050841116) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 1761367) (lf 17249001657)) (node (node (lf 5435957257) (lf 2080963) (lf 5435957257) (lf 5435957257)) (lf 93696104730989123407757334) (lf 105181121517887267174711324) (lf 3252619)) (node (lf 31337759301641) (lf 1728707) (lf 1062975421309026468) (lf 3522881)) (node (lf 2214797329) (lf 6241755205) (lf 8389501005) (lf 3506545))) (node (node (node (lf 7231862348606289805445) (lf 109962437656616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468971) (lf 48934106603545) (lf 8389615675)) (node (node (lf 12013707411) (lf 16912449615) (lf 12013707411) (lf 12013707411)) (lf 7010609527555859234970) (lf 140202699612375) (lf 3162383)) (node (lf 7969822190145161560200) (lf 125908377247941) (lf 9076870067985174806694) (lf 3244363)) (node (lf 11476983971) (lf 1695943) (lf 7315726417) (lf 3539325))) (node (node (node (lf 40134926082057) (lf 14362001462) (lf 40134926082057) (lf 40134926082057)) (lf 3959840787) (lf 977398781112287384) (lf 14020088513050138345532)) (node (node (lf 10268876947) (lf 138553901154406) (lf 10268876947) (lf 10268876947)) (lf 8389107741) (lf 1585317652275527712) (lf 3244315)) (node (lf 1286173) (lf 57729796874309) (lf 15638257833) (lf 3244381)) (node (lf 11342749829) (lf 14698586323) (lf 1007699) (lf 1695751))) (node (node (node (lf 647185) (lf 13422362691) (lf 647185) (lf 647185)) (lf 103366442500260) (lf 1810525) (lf 141304358985967)) (node (lf 30238247673875) (lf 105015844126878) (lf 107598678076773038304280644) (lf 3391789)) (node (lf 10805829783) (lf 876623) (lf 15772442795) (lf 3424613)) (node (lf 783718705347707014) (lf 102762974726248130400518164) (lf 1126035161941164210) (lf 92369177608216)))) (node (node (node (node (lf 4630585349) (lf 10469629980) (lf 4630585349) (lf 4630585349)) (lf 7181033515) (lf 103367511432038939215052822) (lf 17248887001)) (node (node (lf 10805715081) (lf 117661166649416) (lf 10805715081) (lf 10805715081)) (lf 31339772715033) (lf 139103053717709) (lf 3350935)) (node (lf 84626873552489231146975240) (lf 55531042054213) (lf 108203214782563847118798918) (lf 3227973)) (node (lf 88521290514584) (lf 14832771277) (lf 130307833233612) (lf 3424627))) (node (node (node (lf 319495) (lf 117659019165736) (lf 319495) (lf 319495)) (lf 12819243183) (lf 5973385289) (lf 16980599019)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 9224218816401005428890) (lf 6376104017) (lf 3490065)) (node (lf 50031738724379) (lf 7822338331541218279556) (lf 57731273498665) (lf 3375445)) (node (lf 8338730055520019054755) (lf 663629) (lf 202317522337872) (lf 10469212167))) (node (node (node (lf 92919001325701) (lf 2080822) (lf 92919001325701) (lf 92919001325701)) (lf 12550824099) (lf 6376087635) (lf 141304224768189)) (node (lf 14295408787) (lf 16980091037) (lf 7181492323) (lf 3391779)) (node (lf 121506572230805) (lf 99135754527527676485877768) (lf 15638012073) (lf 3318163)) (node (lf 1026913085091496068) (lf 14698569875) (lf 679987) (lf 14228185172))) (node (node (node (lf 1187975) (lf 1695939) (lf 1187975) (lf 1187975)) (lf 103366442385556) (lf 68725718605909) (lf 9445881521099734106334)) (node (lf 47832447000599) (lf 1441185969646010400) (lf 107598678076771388835266596) (lf 3424567)) (node (lf 14966579355) (lf 1794253) (lf 8389501035) (lf 3359079)) (node (lf 22542605918217) (lf 121510330785989) (lf 2023543) (lf 13087473688))))) (node (node (node (node (node (lf 1335429) (lf 117657945423896) (lf 1335429) (lf 1335429)) (lf 89464347826474012186542088) (lf 119311307415701) (lf 2023655)) (node (node (lf 1433735) (lf 15301640259) (lf 1433735) (lf 1433735)) (lf 30239992635415) (lf 6241820701) (lf 9408965512754617893054)) (node (lf 963857191810515078) (lf 175925887434784) (lf 125909316706469) (lf 3391803)) (node (lf 2214846489) (lf 1925315) (lf 7315693645) (lf 3359083))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 10994736881380318601250) (lf 9076798002144061571222) (lf 140753999036600)) (node (node (lf 1204243) (lf 14227767375) (lf 1204243) (lf 1204243)) (lf 12416524441) (lf 1135028616763703452) (lf 3547567)) (node (lf 119307280490633) (lf 97926681079912863791333380) (lf 128108608643271) (lf 3408201)) (node (lf 2617548835) (lf 8707854109071898083468) (lf 7449960495) (lf 3219847))) (node (node (node (lf 1630343) (lf 12482723894) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 119311441764505) (lf 17114816699)) (node (node (lf 46731190509587) (lf 125358687682646) (lf 46731190509587) (lf 46731190509587)) (lf 8389107771) (lf 6241787937) (lf 3375385)) (node (lf 10404369013426501148690) (lf 98530627489893313900199942) (lf 7047258153) (lf 3539285)) (node (lf 2751766533) (lf 114912791199888) (lf 958547) (lf 1105974))) (node (node (node (lf 7379454313395251101828) (lf 13893058618) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685041829) (lf 16846135515) (lf 141304224522429)) (node (lf 14295441557) (lf 4228341791) (lf 15369789603) (lf 3424553)) (node (lf 8117414157133615939724) (lf 8560262142083443769540) (lf 109412288176133265261609002) (lf 3473761)) (node (lf 56628540153895) (lf 51132995510293) (lf 2023603) (lf 15435874311)))) (node (node (node (node (lf 1335443) (lf 17046896664) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 972894631594852500) (lf 16577781975)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 93696104730989123407855654) (lf 51132995575837) (lf 3187075)) (node (lf 31337759301653) (lf 811075) (lf 1062977070778040516) (lf 3440961)) (node (lf 2214830105) (lf 5436448837) (lf 68726792429645) (lf 3441009))) (node (node (node (lf 11074183301) (lf 102265856147496) (lf 11074183301) (lf 11074183301)) (lf 1351139265865924644) (lf 1777753) (lf 2056315)) (node (node (lf 82814444134824463330082835) (lf 15302516836) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 94905178124558541550665754) (lf 6376087639) (lf 3326217)) (node (lf 7969822190145161576596) (lf 125908377215173) (lf 8781695141208057757862) (lf 3539273)) (node (lf 11476967587) (lf 778319) (lf 1076488969238724782) (lf 3441021))) (node (node (node (lf 22541666230281) (lf 647222) (lf 22541666230281) (lf 22541666230281)) (lf 3959873587) (lf 119311307448473) (lf 14020088513050675347548)) (node (node (lf 46731190509573) (lf 126459138850916) (lf 46731190509573) (lf 46731190509573)) (lf 499741) (lf 1585318752055656480) (lf 3490073)) (node (lf 120409073885339) (lf 8486430125394151096454) (lf 128108608659657) (lf 3473751)) (node (lf 11342749859) (lf 5704933395) (lf 974931) (lf 1597575))) (node (node (node (lf 9887797112474236461060) (lf 126456320278586) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12685090965) (lf 14967070875) (lf 1153060609606779068)) (node (lf 14295408773) (lf 34638576148511) (lf 8634112179769926238370) (lf 3162411)) (node (lf 4228128799) (lf 8560262142083443753096) (lf 15906726059) (lf 3309923)) (node (lf 88859811120685952352403462) (lf 102762974726248130400632852) (lf 1859795) (lf 2080775)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 103367511432038939215151174) (lf 16577798361)) (node (node (lf 10035389081661512712200) (lf 13422420040) (lf 10035389081661512712200) (lf 10035389081661512712200)) (lf 1515577) (lf 139103053766869) (lf 3260675)) (node (lf 31338296188949) (lf 1859779) (lf 1062977070777794724) (lf 3547567)) (node (lf 2214797329) (lf 7315497029) (lf 139104127639781) (lf 3539313))) (node (node (node (lf 1105927) (lf 11274936360) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 5973401673) (lf 8255266875)) (node (node (lf 14161191059) (lf 16913129596) (lf 14161191059) (lf 14161191059)) (lf 9224227824150620029098) (lf 140202699579551) (lf 3211535)) (node (lf 1269787) (lf 117111747289221) (lf 1908841) (lf 3260747)) (node (lf 12013854883) (lf 1827023) (lf 1657385143260479568) (lf 3383707))) (node (node (node (lf 79790579942186610048679940) (lf 15301640246) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532083) (lf 1794139) (lf 114852565098911132447113276)) (node (node (lf 117108257235091) (lf 17047535718) (lf 117108257235091) (lf 117108257235091)) (lf 12685107357) (lf 1859683) (lf 3391773)) (node (lf 15944730714125) (lf 44535120437257) (lf 15638241481) (lf 3211615)) (node (lf 15369314469) (lf 14295916691) (lf 1007667) (lf 1105999))) (node (node (node (lf 647199) (lf 13423370312) (lf 647199) (lf 647199)) (lf 103366442500244) (lf 6241869909) (lf 141304358985951)) (node (lf 47830433718291) (lf 4228358201) (lf 107598678076773038304280612) (lf 3522861)) (node (lf 12819112095) (lf 12175328519692063703106) (lf 9224444023324234498218) (lf 3457381)) (node (lf 1035920284480454790) (lf 121510599237843) (lf 8389566565) (lf 10200989720)))) (node (node (node (node (lf 2483134469) (lf 13892812828) (lf 2483134469) (lf 2483134469)) (lf 3959775267) (lf 119311441748167) (lf 17248886969)) (node (node (lf 11879456905) (lf 125357748158536) (lf 11879456905) (lf 11879456905)) (lf 3825541145) (lf 121510330736797) (lf 3416479)) (node (lf 84628054252200188107210772) (lf 46734143692805) (lf 108203214782563847118798886) (lf 3211591)) (node (lf 88521290514576) (lf 14832738501) (lf 138554371817676) (lf 3539315))) (node (node (node (lf 581639) (lf 125355600674856) (lf 581639) (lf 581639)) (lf 11745452199) (lf 5973385241) (lf 16980599003)) (node (node (lf 7748434236364146507923) (lf 125358553464916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227823600260169882) (lf 6376103969) (lf 3358995)) (node (lf 50029859659795) (lf 8412634141899923931268) (lf 7047274569) (lf 3391829)) (node (lf 1351717) (lf 663625) (lf 202317388120144) (lf 10470088732))) (node (node (node (lf 110512261111941) (lf 12482797626) (lf 110512261111941) (lf 110512261111941)) (lf 12550824083) (lf 6376087579) (lf 139105067180221)) (node (lf 10537345173) (lf 138551150198940) (lf 6913024035) (lf 3424547)) (node (lf 121508719730843) (lf 99135754527527676485861384) (lf 1049465172316979368) (lf 3342687)) (node (lf 1368103) (lf 8043744303020015894674) (lf 111830139851395718072385586) (lf 14362001415))) (node (node (node (lf 1302673) (lf 14227767363) (lf 1302673) (lf 1302673)) (lf 34638441930803) (lf 51133398294557) (lf 9445881521099734106302)) (node (lf 47832446984211) (lf 175926021685304) (lf 107598678076773038304034852) (lf 3473719)) (node (lf 14966579351) (lf 1925325) (lf 893035) (lf 3408231)) (node (lf 57728185999399) (lf 121510330785941) (lf 7986798679) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x133a46dc32f0815 0x135246ec47b095e 0xa4246fc3bd0916 0x12c417584190bba) (w 0x16a428f48e18202 0x128c1c548e383da 0x171c1fa48e58936 0x10e420d43ed87da)) (q (w 0x521fac60301fa 0x9d413b81d501aa 0xc741f548e78542 0x23a6431886d10d2) (w 0x23ae0e781d50029 0x23b632186450715 0x1942477c6f90521 0x1e8439a48f18c6a))) (q (q (w 0x23ce00083770d26 0x23d603f808105e9 0x1c3447bc7ad0e7d 0x125c24e838a91f3) (w 0x1c56353871491f7 0x1dda47ec3d90859 0x1a5434948ff8f26 0x1ada34ac0010d27)) (q (w 0x403d86910f4e 0x1b409d81391203 0x1c3a481c15b02b2 0x6cc27749058f46) (w 0x1400781dc920f 0x242e3db86f89213 0xbf4147890d8e16 0x243e300829903ce)))) (q (q (q (w 0x1dc4488c7b70ef9 0x245615186269227 0x206a48bc2e310c5 0x1144314491991ca) (w 0x24763d687aa9237 0xc04329891f8e1a 0x248e3d6870c9243 0x1d12490c1991241)) (q (w 0x112c44e49258d4a 0x23e647c83ee924f 0x10b2494c31907e1 0x1234267492b87a6) (w 0x1ec34e86ba925b 0x9ea35dc7230d3b 0x1e94355492f81da 0x24c603d805b0d6a))) (q (q (w 0x194a499c7990bbd 0x1edc3d449358922 0x177c3298799126f 0x24ee3d686c89273) (w 0x227249ec3d30845 0x24ae07980fd1256 0x147a49fc1990609 0x1c2c49f494183ce)) (q (w 0x19b249fc6f90d52 0x25024a1c2c10af2 0x24fa4a0c5c50b82 0x246249fc68105c2) (w 0x984092866f0196 0x107c35085f50d96 0xc1445185310e1e 0x6642fc85ab09c6))))) (q (q (q (q (w 0x80444d88a1113e 0x10bc22285410a8e 0x24543138625106a 0x77c44c88770a6e) (w 0x15e413185109233 0x1e4420f85b90bea 0x1c4427186a30a62 0x6642fd8305113e)) (q (w 0x189c31284451136 0x25162fd889a883f 0x1534294889f1256 0x168c0f388a1083e) (w 0x107e07e889d03be 0x18a444f84451289 0x20d415189150ab2 0x3f444e8919083e))) (q (q (w 0x19f449f8291051e 0x17242e0868105c2 0x14a61ea85f4883f 0xe2c48cc3350a1d) (w 0x1e8c37e492b8cb6 0x25162508670927f 0x17a431e863f1255 0x74c0ed80149257)) (q (w 0x25260c78306928f 0x2e60bc80b90209 0x14b20bcc6891149 0x17d24a5c4e30aa2) (w 0x374475494d8c82 0x22724a7c27504ee 0xa7c182495181fa 0x9d405b894692a7)))) (q (q (q (w 0x251a4aac5f304ee 0x255e13b827d04b6 0x25662438193099d 0x1c0a4adc5590a21) (w 0x245c426495d8d4e 0x197413a491784ae 0x2586332827492bf 0x258e12d80dd04ed)) (q (w 0x3bc289861d081d 0x96c12c80150676 0xe2a4b2c5f10be6 0x102c2b683a308ce) (w 0x123432a456d8bea 0xc1c386869f0f56 0x20d42e1818f053e 0x228c2fb889f0ab2))) (q (q (w 0x24743c6496782f2 0x25ae33b85f492d3 0x9d4160858d12cd 0x3b440d80e70ffe) (w 0x226c3e9896504f2 0x17dc44f88770bf2 0x22924b3c1791146 0x101c315896d8c0a)) (q (w 0x5427389670a26 0x259413c80dd01de 0x17dc44f85f91136 0x21dc3e981791146) (w 0x9ec076881a92cf 0x25aa4b7c2c105a6 0x22841e9842709c6 0x3cc07e81e7113a)))))) (q (q (q (q (q (w 0x17242e08291051e 0x1be442686150c42 0x20d4183870b0d52 0x25944b782970546) (w 0x21dc3e985f7113e 0x22940cc85f91136 0x228c4b382a50ffe 0x15a4295496b82f2)) (q (w 0xf4c1ea834d0716 0x144428985f50742 0x1f4c44c887709c6 0x25ce1e9842892e3) (w 0xa4c07980fd113a 0x25c41a788a103ce 0x25ac17188630c8e 0xc1c38586a90df2))) (q (q (w 0x21344b788a50332 0xa9415187ff106a 0xa5c30f86210c2a 0x226443b896512ce) (w 0x227c2e485c10fa6 0x228c2fc889b0bee 0x1c34183496582f2 0x1eac14f81990d3e)) (q (w 0x11d422886550ffe 0x3742e18411081e 0x21dc3e9894707ae 0x20d416885f91136) (w 0x227c4b2858d03ae 0x259e0bc88a30bee 0x141c19a88ed0be9 0xf5c12d889912ce)))) (q (q (q (w 0x17dc44f8965128e 0x17e444d88770fa6 0x1d8a0bcc1791146 0x259e3d589658f5a) (w 0xa944b5c4510c55 0x25de285840e92eb 0x1dac3b449798c3a 0x133c4bdc7130ed3)) (q (w 0x25b40bc88a492fb 0x25fe48f830682f3 0x11d42c681990caa 0x142c3ff8411053e) (w 0x5e42e186271236 0x20d44b685f7113e 0xf5c2fb889f03ae 0xb0412d80dd04f2))) (q (q (w 0x1534313498192c6 0x19842fa49838c0e 0x189c28585030822 0x14342f0866a930b) (w 0x22924c3c411130a 0xe8433589898c76 0x21dc2088987067e 0x96c13c800502f2)) (q (w 0xf5c4c088a312c6 0x1ac481498781ba 0x8cc10f821b02ae 0x1b5c37a82af055a) (w 0x1c34354869f0e0a 0x17242e183030e16 0xb8433f88a482af 0x227c2b8858902ae))))) (q (q (q (q (w 0x21d43e889850bea 0x6fc1608179112e 0xb64431825b04f2 0xf5c16e881b0326) (w 0x226447d847501ba 0x261c4b1866110ee 0x55e4b689811146 0x260609b80f3017d)) (q (w 0x1a024c2c9770c59 0xb8c25688630c8e 0xa4420c88a505c2 0x1c2c35486f90e92) (w 0x17242e385c1060e 0x19ba4c3c0fd02f2 0x206c320898b8942 0xb0c16788a310c6))) (q (q (w 0x18924c6c17905a2 0x261c44e497792ee 0x25dc4c3c42f088a 0x26340cc896d02f2) (w 0x1ffc14b83d701ba 0x55c136884d054a 0xa8c007800503ba 0x2604157497782ae)) (q (w 0x1be438289818522 0xb8c17e870b0d52 0xb6440d88630326 0x17242e185c105ba) (w 0x55c426829707ae 0x96c4bb827b0582 0xb8c4c0498f81ba 0x1be42e485c30b82)))) (q (q (q (w 0xacc05f49818e0a 0x3cc303854d12e2 0x170448782911142 0x260443186f90b92) (w 0x2272159c3d70582 0x14dc07e8625088a 0x22840f389410526 0x19fc2fa85a309c6)) (q (w 0xb8445286050c8e 0x1df44c088630566 0x5e42e485c10df2 0xc1a159c2c107ae) (w 0xb0415986a90e16 0x228c0cc85f7113e 0x21344bb827b131e 0xa9415187ff106a))) (q (q (w 0x96c06e8157052e 0x1bf448282fc82af 0x2274159c0fd0522 0x1bf62e485c107a6) (w 0x25c62f783f90a25 0x1ffc160861b130d 0xc642074977854a 0x162444e84f907a6)) (q (w 0xa4444f80fd0392 0x1be43b985370a9a 0x181c354869f0c4a 0xbf4450870b0e1a) (w 0x17242e285c1121e 0x1c54183498182f2 0x22844a08785130f 0x17dc29b889f0a9a))))))) (q (q (q (q (q (q (w 0x19fc45186250b46 0x229416c86050c8e 0x260417082e310c6 0xa8c3ff883512ee) (w 0xb040bc8279054a 0x1ffc4a8829092ef 0x18a448d86f9088a 0x228438586070d52)) (q (w 0x218c171890f05fa 0x227c2fb88a305b2 0x23ac4a3826d106a 0x17043e9887712ee) (w 0xb040ab81790b92 0xb740c9881a92a3 0x251c44f85f71146 0x25de0ab87d310ee))) (q (q (w 0x9e415281990ffd 0xaca4a8c95112ee 0x11143ff889d0332 0x98448b86291236) (w 0x17242e089510bce 0x9e2159c2c102f2 0x23ac48d89518bce 0xa6414d88350ffe)) (q (w 0x1f4c43b82b3052e 0xace426815702f2 0x1cca4bbc3890951 0x1ec1bb86b70f4e) (w 0x26462d485a5131f 0x133c2dc83c50962 0x1e3446e84d511be 0x19543d5869f0ec6)))) (q (q (q (w 0x139c45085150af2 0x17dc246889f1306 0x170c44b88750fa2 0x1eae29b82c102f2) (w 0x139c2fa865f0a29 0x1be43db86c691bf 0xa444cac11f1327 0xb8c07e829b132f)) (q (w 0x228c16c8863109a 0x101c44e81910f56 0x189c314842f088a 0x3040bc85c90b82) (w 0x39c3ff827304de 0x3bc00a80ed1036 0x21dc0ab87d30566 0x1eae3db878a8567))) (q (q (w 0x218a159c96d0565 0xa442fa82e30c8e 0x1aa413a86f90366 0x47c00a86c704b2) (w 0x21dc06080ef07f6 0xa6c2e485c10fa6 0x1a9c3a94999885e 0xa4425687030832)) (q (w 0x9dc2f68917083e 0x18a421781991332 0x170414d88a50c0a 0x3f40bc85c90b8e) (w 0x1c0e0ab82b3109a 0x5e420289890cdd 0x182422286289333 0x39c2f382769337))))) (q (q (q (q (w 0x227438187ff1236 0x1c0e15981791336 0x251c1cf8033067d 0x21dc13d840d081e) (w 0x23b4452499d8fa6 0x227c27383350bea 0x267e44c88770bee 0x18f431f83a10715)) (q (w 0x267c451866f0ce6 0x5e444c88770816 0x26860be8150933f 0x218c45282b9083e) (w 0x25bc37e82e105c6 0x17ac1ea866f1146 0xa5c1598179133e 0x994138896d109a))) (q (q (w 0x55c3e980ef002a 0x3b440d818f10ee 0x1bf638182a50ffe 0x15b6273856d0a29) (w 0x23ec31e84ed0be9 0x15b444f85f71146 0x226437e83ff0812 0x1c0c132827112da)) (q (w 0x55c3e980ef002a 0x139c28943ff90ee 0x228c2fb889f0813 0xffc31184071332) (w 0x21dc13880ef002a 0x1c0c15981570fa6 0x13b648586e287ff 0x79c29e82050526)))) (q (q (q (w 0x6b444f85311142 0x9ec0df89470366 0x17043e9887704b2 0x14c4450456d8b92) (w 0x23ea37ec1df03ce 0x17a4337866d0ad6 0x229431d841e92df 0x1a943a88419095a)) (q (w 0x25bc37e82930e02 0x171c2e0889910ee 0x1a9607e81790b92 0xcec13d85f10a25) (w 0x228c2fb889f128e 0x3f42b680150d4a 0x188c222889d069a 0x1f4c44c8877085e))) (q (q (w 0x1ffc14b82b302ae 0x21341518835054a 0x15b61ff896d0e06 0xb8417182b710c5) (w 0x206c4c6818f1302 0x19b447d84a10ade 0x227c2fb88a30cde 0x9ec4ce89470bd6)) (q (w 0x5e43e9889910ee 0x1ffc14b82b302ae 0x21341518835054a 0x55e2b683ff0e06) (w 0x245c0cc898d1301 0x21341ff856d02ae 0xa9415187ff106a 0x55e1598703052e)))))) (q (q (q (q (q (w 0x22841618199121d 0x1ffc41a854d05c6 0xa8c312884d10c6 0x9f42f38257054a) (w 0x227c0bc85c904f6 0xace0ab889b0bf6 0x19b4284896d0c49 0x227c2fc88a302f2)) (q (w 0x228c15989890bf6 0xace0ab889b0bf2 0x14541ffc39f0ce5 0x18a41c582710b32) (w 0x17842f4863d0c7e 0x99428085f48adb 0x11944b686290c4a 0x19bc2cb83a30716))) (q (q (w 0x17e4451856d0cda 0x227c15988771132 0x5e40ab889b0bf6 0x251c06a845484cb) (w 0x182430d827704ea 0x227c3e988770bce 0x9940ab889b0bf6 0x3cc4ca82928567)) (q (w 0x64414e842d0a03 0x79c07187ff08aa 0x96c12c884d002a 0xe2c13a881b08c6) (w 0x165c1d1850911ca 0x170444c866f0cda 0x17e445181790b92 0x17ec44f8955085e)))) (q (q (q (w 0x30443b87d31136 0x226c2fc88a31312 0x22842ac883512ae 0x21dc4c18627069e) (w 0x227c0bc87d31132 0x9940ab889b0bf6 0x107c452456d8566 0x165c1d1838b08c6)) (q (w 0x226443b866f0cda 0xe7c287441f82f2 0x18fc1c585990ce6 0x213420f85e90c7a) (w 0xa5c15286230ffe 0x21dc13282b30ada 0x17e445181791132 0x55c44d85fb113e))) (q (q (w 0x3f41ec889c84cb 0x197c148838b0bea 0x144437c83a10b2e 0x1c2c27186a90a26) (w 0xb8c48782fd1142 0x1ffc41a884d031e 0xa8c130826d0c46 0x226443b8297054a)) (q (w 0x17ec44f85c90b82 0x218c16e881b0582 0x17e4451826505b2 0x243a159c1571136) (w 0x64c426841f85c6 0xb7440d82c10b92 0x228c13282d910c6 0x20d44c188a10bf2))))) (q (q (q (q (w 0x5e415986270ab2 0x55c44d85fb113e 0x1664018833c8567 0x75c28882790a26) (w 0x2284426841f106a 0x179c303861b0c2e 0x21dc0c982b30bc6 0xb042fd889f0b92)) (q (w 0xb6443182dd1036 0x226c2fc88a304ca 0x156431642b382ae 0x1534312456d8546) (w 0x1c2c17f46a58c0e 0xa3c37ec6f90d52 0x1704171829903ce 0xb6443182c10b92))) (q (q (w 0x228c132856d106a 0xacc35288a10bf2 0x55c44d85fb113e 0x8420abc84d02f2) (w 0x5e62ad82a103ae 0x99643087cb0029 0x2fa159c7a30ee9 0x22a4046470387ae)) (q (w 0x17ec2ef49178fba 0x220400a49558796 0x248e49186d69103 0x1bc24abc5f10a21) (w 0x155c31546f18f4e 0x25964b2873e92db 0x35413b496f89aa 0x1eb437a498184b6)))) (q (q (q (w 0x1b4a4c6c70d1313 0x3544a346d38f4e 0xfc24cac27504ee 0x18f447d49998796) (w 0x1d924cec66d0ce6 0xe6c1a0499f8d42 0x10321cdc36d06d6 0x96413a49a387aa)) (q (w 0x269e0e78274934b 0x1dca473c2a111ce 0x26ae3c689a98f5a 0x1b6a4d6c5bf09fe) (w 0xed41b646db8d4e 0x259426649af8766 0x26ce3b587b29363 0x26d63bb87930e85))) (q (q (w 0xc4c1b549b787de 0xcac1e349b98622 0x144a4ddc36d06d6 0x1e4c3d849bd865e) (w 0x26ee4dd839a937f 0x2706303860906a1 0x13ea4e1c5d50ca5 0xb8415f49139226)) (q (w 0x271e1eb840e938b 0x27261a5860f0851 0xdac1b6832d078d 0x18ec33549cb935e) (w 0xe841cf866a939b 0x1b5e3d686d6939f 0x18b24e8c4e30a1d 0x38409849d388a6)))))))) (q (q (q (q (q (q (q (w 0x1814344862493ab 0x275622889d493af 0x13523bec7ab0ef9 0x6b410a47ab890a) (w 0x18fc1c549d98426 0x36447549db8c7a 0xa8c4eec27704ea 0x27862f7840c93bf)) (q (w 0x2362096c0e10259 0x10324f1c6410c8e 0xae24f2c4a107a6 0x2324f1c2e113c6) (w 0x9e24f3c2f105e6 0xb0c43849e983ae 0x27b6344866e93d7 0xdda4eec2dd13b9))) (q (q (w 0x26ac2df47338e66 0x27c6273851093df 0x194a4f9c32f0a1d 0x5d40cf49f58bae) (w 0x1d063d1874093ef 0x247c18149f98f5e 0x18d4171865313f7 0x27fe2f0862a93fb)) (q (w 0x12ea500c3cb0831 0x68a501c17d08de 0x14c20cec19d00fe 0x68e1a589c90bde) (w 0xdda502c3c50b7d 0x102a503c68f0e62 0x103a504c8fb0656 0x242c3d440e581ca)))) (q (q (q (w 0x24de49b87049417 0x28360ec833b0a25 0x18f431f83350715 0x153c2894a0f8816) (w 0x1042508c4e3065e 0x17ac5074a1387aa 0x28560ec8210941f 0x11a40a84a178ab2)) (q (w 0x1edc3a44a198166 0x284e24b8a128e93 0x286e0cc897f0ca1 0x287629e81e70409) (w 0x287e27b85d30ca1 0x288601d803d0525 0xb8c328891f05fd 0x3f44664a238c6a))) (q (q (w 0x18944078609144b 0x79c4228559054e 0x235c14b8291051e 0x16345114a278d4a) (w 0x18040f3828e9453 0x181c2a981a29457 0xd2c2a78530945b 0xd72517c4e30c1e)) (q (w 0xcf2518c54b077e 0x144428983a10056 0x28ce50681d90422 0xbfc51ac2e310b9) (w 0x168c1a18534946f 0x1b2a51cc5bd06b2 0x28f617e8a3b920a 0x1b3a51fc3330a25))))) (q (q (q (q (w 0x3cc4e446cf8ed6 0x28ac08f8a4191ae 0x1aa435086f90d96 0x10fc182870b0e1e) (w 0x188442e824f05c6 0xa5c32088730bd6 0x18f445d88e50ce6 0x1a6439b4a43912a)) (q (w 0xb0c17f469986ee 0x29160e3820a8e6f 0x37c523c199101d 0x292e19a85149493) (w 0x276c31e85eb1411 0x282631d88951176 0x1442526c50f11a5 0xc745264a4f8aa2))) (q (q (w 0x16c2526c5e90632 0xd0c298852b048e 0x17a42f08a4d06b2 0x293631d88bb0c7a) (w 0x29462f4855b0a21 0x1104529c0550249 0x295e2ab862494ab 0x18a2529c19114a5)) (q (w 0xc741f64a598896 0x17641f84a5b887a 0x162427b4a5d89f6 0x136446b4a5f89b2) (w 0x298e2438a5a94c3 0x47a532c44b0c55 0x13fa533c43f0332 0x13da534c31d0a8a)))) (q (q (q (w 0x298629b855314c2 0x1574535c4530c55 0xfac25e841694db 0x1cf43a58a6f86b2) (w 0x1e6c354869f0e4a 0xc7426c89550f32 0x1e662ff83450796 0x203c4ef80551089)) (q (w 0x121c225835f1056 0xfb41e588cd077e 0x1a8c393874307e2 0x13fc3b987770d3e) (w 0x17ec3f888950af2 0x13fa4aac42f063a 0x14dc18e85fb0b12 0x29c626c84f493bf))) (q (q (w 0x21142aa88d70b12 0x17ec31d89df0392 0x20aa4efc537063a 0x11d4339848705ba) (w 0xfaa539c42f07da 0x112c46684870796 0xb7441580cb101e 0x1d0c53980c104ee)) (q (w 0x17b44ef87770d46 0x10bc18e85fb0c76 0x25524efc5e10c52 0x9dc13a80c1037e) (w 0x178431489df0cbe 0x197e29b863b0bda 0x13fc4efc9a90dc9 0x29ce2bc81c90416)))))) (q (q (q (q (q (w 0x49449dc93b0e7d 0x11d40cc8a5b14eb 0x49253bc4410ce6 0xb74415818f147a) (w 0x1542208a770582 0x239416e867294f3 0x29cc53c80cb1056 0x203c42282e300aa)) (q (w 0xa5c15282a310ba 0x1904439863d0cbe 0xc742fd88951176 0x1b3232fc63b0a6e) (w 0x494539c6e90f26 0x29e614f80550416 0x2174466824f0f31 0x2c446b834f0852))) (q (q (w 0x17ac2f088eb0aaa 0x22ec3f888950c5e 0x10f429b85fb06a6 0x23ae0cc8a788f33) (w 0x121c4b7c96f14b5 0x203c06f882b0326 0x10f43cc884511d6 0x9d406081bf077e)) (q (w 0x197430e861f04ee 0x18ec43985ed0cbe 0x297232fc5370c82 0x1cfe2fd873f0ee6) (w 0xdda3ccc18f0601 0xb143cc47358e6a 0x121c4ee882a8f33 0x1d0c14f83ed108a)))) (q (q (q (w 0x1ddc22586a3101e 0x13641a284fb119a 0x1c9c526835911ae 0x6fc1df873f0d3e) (w 0x18ac32d865d04ea 0x17b42f082970c4e 0xc742fd87f1112a 0x135252ec63b0cbe)) (q (w 0x63c2438a7b877e 0x2774473882b101e 0x1fc444a85ed0546 0x146c46b48e78c76) (w 0x8142de8a4d06b2 0x197c18e865b077e 0x15453b4a4d8c76 0x18941528955101e))) (q (q (w 0x239c4228a4d0c4e 0x18ec32f85ed0bc2 0x1d8c39386e514ba 0xc7439f869f0f1a) (w 0x203c02a820a91cf 0x189c48a82a5108a 0x1a7c37288e70cba 0x197c18e85e10e7e)) (q (w 0x1ca239fca5d0c76 0x6641af8305120a 0x72439f48e7877e 0xa8c4af891492ab) (w 0x1cfc0df8955108a 0x18ec32f85ed0bc2 0x255632e82768e7f 0x17b42f082a3122a))))) (q (q (q (q (w 0x17844aa862692bf 0x241437349558bda 0x6641058305120b 0x20ac16e827b037e) (w 0x203c17180550196 0x255414b82a510ba 0x17b4060895f108a 0x18ec32f864110e6)) (q (w 0x197c21e873e8cbf 0x9b41ff465f8a8a 0x1784288850f0c4e 0x8221ffc5990bd2) (w 0x154513873f89da 0x93c17181e70c02 0xa94311885d101e 0x15644228537052e))) (q (q (w 0x28aa513c54d11ae 0x93c17181e70e7e 0x14dc02a885d0e7f 0x1904439854d11ae) (w 0x276c1ff8559108a 0x197c46988951176 0x25ec26a4a4d8c76 0x64c243830714bb)) (q (w 0x265416082dd1056 0x17b4526880f077e 0x289c314842f0fe2 0xffc2f0864110e6) (w 0x234c44a88bb13b6 0x2652513c63b0cbe 0xa6442e49958bda 0xffc2ac8845144e)))) (q (q (q (w 0x234c44a88bb13b6 0x294a1ffc63b0cbe 0x23ac4074a278196 0x17b413b89950182) (w 0x29362a587f1112a 0x82a53bc7a30dcd 0x15417f8a7d920a 0xa9442e880f05c6)) (q (w 0x152c0df82c3149a 0x144430f8274949b 0x211253fc5ed0bd2 0x10f453f81d7149a) (w 0x234c2cc864110e6 0x225445d89db0cbe 0x29361ff865d0c76 0x75c407829f1089))) (q (q (w 0x293414b8275132a 0x197c46983ff0cba 0x18ec3f888950bda 0x16640eb8a5087ff) (w 0x1d1c38a83028cbf 0x64c1e583ef146a 0x112416288cd090e 0x18ac060882b085e)) (q (w 0xa8c2ae895f13ba 0x178432f88d30bf6 0x190443987f10bda 0x229444a88bb13b6) (w 0xc1a32fc63b07fe 0x77247cc48711f2 0x197c007802f09e2 0x27762ab850e92bf))))))) (q (q (q (q (q (q (w 0x257c4698599065a 0x225445d89db0bd2 0x257e31d83ff114a 0x121c21889b714c1) (w 0x17ec22989ff0b12 0x257c4a380f111a6 0x1fc40608271005e 0xffc45283e1112a)) (q (w 0x23341e5882b037e 0x10d44cb40f18c76 0x180c07e818f0196 0x2174407824f05c6) (w 0x9dc4afc297054a 0x20ac2f688cd01e2 0x3c631d864110e6 0x235c4cbc24f083d))) (q (q (w 0x14dc5028902936f 0x1e3436c830305ca 0x1dd434f86a10e1a 0x6942c48a610ee6) (w 0x35446980150bf6 0x26544ff80c1005e 0x22e42f682a504ee 0x1fc444987ef112a)) (q (w 0xb140df83ff114a 0x64c243864110e6 0x1b9c50e47758c76 0x1a8c37449958d42) (w 0x28ac5208a668dd3 0x1aa435086f90d96 0xb8c3cc870b0e1e 0xa7c065885d049e)))) (q (q (q (w 0x3c42248775101e 0x21141ff88a50bd6 0x1904439882b0cbe 0x178431340f18c76) (w 0x1a7c3b98a608eeb 0x234c38685fb0b12 0x18a24ffc557060e 0x178414f880f08a6)) (q (w 0x29360c989fe9483 0x29040c989ff0ee9 0xb14078865d04da 0x229432088731056) (w 0x18ec32f884507fe 0x50405740f1837e 0x40f7837701ea 0x1a3c34686e10e62))) (q (q (w 0x176c26c806f0d62 0x88c04880210bb2 0x13fc10582050436 0x1b9c117823309ee) (w 0x1a8435f86f50ee6 0x1c3438786a90d3e 0x5062c485470e16 0x37c407829f05fd)) (q (w 0x211416e85ed04ee 0x28d40a0863b0cbe 0x69414f85fb0586 0x251c00a880f11a6) (w 0x30406c80df01d2 0x1fbc45c85ed04ee 0x190443987f11126 0x225445d89db071a))))) (q (q (q (q (w 0x6fc31d865f108a 0x7be07882dd02aa 0x168c530852d11ad 0x162427b85b909b2) (w 0x17a42f085fb0a8e 0x197c42283ff114a 0x1a7c3b981bf0c76 0x1c4435187910e1a)) (q (w 0x19cc30f850e8d1f 0x1a3c4698599065a 0xffc45289db0bd2 0x225431e88bb11ca) (w 0x7bc07882dd0c76 0x14ac1a588cc81e3 0x93c14782470c06 0x14dc42e81f703ea))) (q (q (w 0x3c40ef81ad040a 0x21cc3f885e90bc2 0x21141ff88a50c82 0xa5c0df863b0cbe) (w 0x1c2c35486f903de 0x28d438786a10dce 0x3c631d864110e6 0x18ec3208a3710e5)) (q (w 0xb0c07881ef052e 0x3c631d864110e6 0x9ec31d8a490609 0x21720f7c5ed01e2) (w 0x154c31241f7936e 0x265c22488d70d1f 0x17844af885d119a 0x155c0e488d28d3f)))) (q (q (q (w 0x1dd45208a4d0dc3 0x197441581930d3e 0x190443982c105ba 0x197c42283ff114a) (w 0x24fc515465d8c76 0xc1c46b869f8e1e 0x28b446b46f58aa6 0xa4451581df01e6)) (q (w 0x23e437c85cf051e 0x234c38585fb0d52 0x189432d8a7f0602 0x2334224843f0dea) (w 0x1784162895f031e 0x197c42283ff114a 0x203c13d80c1052e 0x2174171824f054a))) (q (q (w 0x17b4078865d04ea 0x1bd6320863b10e6 0x1aa430180fd11dd 0x7bc521870b119a) (w 0xffc452865b1492 0x30414b865f108a 0xb8c12782a5101e 0x1904439827510ba)) (q (w 0x197413d86f51056 0x7be31d85ed01e2 0xb0c0e4814105fd 0x19cc2cc88d30bf6) (w 0x3a400a81a503de 0x1bd441588e501b2 0x30442e880f05c6 0x9d413d8297054a)))))) (q (q (q (q (q (w 0x197c42280f10cba 0x1fbc45c863d0bda 0x190443987f11126 0x225445d89db071a) (w 0x3b441540f18c76 0x26741d08411031e 0x231447d89db0bd6 0x22ec31e889501e2)) (q (w 0x63c41541418c76 0x50631d814105ba 0x17ac20581290821 0xe8416e899c8253) (w 0x276c31e88fb0252 0x225445d80f1118a 0x64c41541298c76 0x18ec0a0880f0252))) (q (q (w 0x7be07682768253 0x203c2f081291235 0x18ec07888c50282 0x39c228840c8253) (w 0x231447d85eb0283 0x22ec31e889501e2 0xa9c48d43ff8c76 0x19762f089148cb7)) (q (w 0x152446985991231 0x1134452865d108a 0x17a42f085370c4a 0x231444a88bb13b6) (w 0x82a32fc63b01e2 0xa7c52981c914e6 0x1aa602a82dd1056 0x1aa446982730a29)))) (q (q (q (w 0x10bc22680c1114a 0x17ac2f4840b0822 0xffc407863d11f6 0x3c4462899d0cbe) (w 0x1aa631d88951176 0x1a843878a3505f9 0xa7c0e4820b0dce 0xcd445288d300aa)) (q (w 0x267416086a90656 0x22ec4ed864110e6 0x4a407888c5112a 0x197c31d83ff101e) (w 0x30453c88a48d43 0x10440e4842f089a 0x16641d088d30816 0x23ec4ed85eb0d42))) (q (q (w 0x18f444a80f1118a 0xffc40781291176 0x1ea1ffc65f0c76 0x28d418146a18d6e) (w 0x16fc3c886a30e22 0xa8c4a782c10b12 0x156445288d3077e 0xffc422865d0aba)) (q (w 0x1fc444a85ed0cbe 0x3c4462864110e6 0x1b42094c1290c76 0x187450743ff8d4e) (w 0x3c446288fb1256 0x18ec45d863d112a 0x1e8c365465d8252 0x17dc2c286508cbf))))) (q (q (q (q (w 0x1a9e2218a528d47 0x193c354c9bf0eed 0x1b2e35484f48d6f 0x234a368c5590a25) (w 0x180c14846e78b0a 0x25a42df46f581fa 0x1b9a3b9c6510e63 0x27e41f746e78ab2)) (q (w 0x1dde3a486e28eeb 0x288a472c31d14e1 0x3d448048ef858e 0x17541f748fb81f2) (w 0x24ae48686f49233 0x24fe171824f05fa 0x12141f749478536 0x137c479494f8bf2))) (q (q (w 0x1841b5495f89ba 0x9d24cbc4530aba 0x13d24cec5e705ae 0x10cc18e83f1136a) (w 0x1d9426a49b78796 0x9e42f9840e937f 0x23c616388f093b7 0x27fe20785f304f5)) (q (w 0xa4a507c4a10819 0x7da37cc7b70df2 0x277c27b41f78c0e 0x288e26c853d143a) (w 0x28d60918a3b060d 0x18aa51bc68b0c51 0x17244fa4a418546 0x290e1e9840e93eb)))) (q (q (q (w 0x194a39dc73b06ed 0x293631a8a49891a 0x1b8a528c31d11a5 0x1ea2529c5211222) (w 0x2172530c5211222 0x9f2538c8cd0c06 0x267c3a64a7f8546 0x1c924cfc4cf0e9b)) (q (w 0x2a061ac84170e92 0x17d2541c53f068a 0xdba542c60b09d6 0x2a1e229855d00c2) (w 0x238ec7a10e39 0x105a346c7a50d1a 0x8b21e8c3d1095e 0x12b42134a898ae6))) (q (q (w 0x21844764a8b81e6 0x1f2c04648618c8e 0x23b602f8a14811b 0x129e255837d094d) (w 0x14b2255c4e30a55 0x16fa50ac1f30b5a 0xf2c20d4a8d877e 0x2a462e783ee951f)) (q (w 0x2a4e32985d507d5 0x1d163a289b30cb1 0x1a0e34285e10d05 0x1a161cf839d06cd) (w 0x108a4d9c0f30831 0xfba54ac46508c6 0xf8c27d4a978796 0x3cc14943e38bb2))))))))) (q (q (q (q (q (q (q (q (w 0xd0618883409533 0x2a6e23384690571 0xad615d85ed0569 0xaee307834b0855) (w 0x109621285e50855 0x19fa215c5a30b79 0xf8c1f54a9d8b56 0x236433808c87c7)) (q (w 0x1a023bac7750ca5 0x1b52233c46708c6 0x50e0a180010d26 0xada05fc3dd017d) (w 0x1edc49946938c92 0x1c163db87048dab 0x2499c4ad0d0d 0x3f420c46918d22))) (q (q (w 0xd2c2954a9f8796 0x24643294aa18c1e 0x2a9626c851e9547 0x280a05cc0430171) (w 0x57450c4a03876e 0x2a261218a889433 0xd321a7c313069d 0xc4c1a8434d8626)) (q (w 0x12e61db84b886a3 0x241a277c31709dd 0xee42d84907862e 0xcfe188833e8b63) (w 0x12ea1efc31507bd 0x1140fc44bb876e 0x7d602281f483f3 0x4122d7c3b90b5d)))) (q (q (q (w 0x10c08341058086 0xf1e1d983c6820f 0x18a032c04100c9 0x10403340638082) (w 0xcf6188833c80cf 0xd1a4e0c3131381 0xfc1a44347807e 0x15e01c80568693)) (q (w 0x16a02cc03900b1 0xc24192405b8072 0xca61848328864b 0xc9a259c3af0965) (w 0xc3c27043278612 0x5e6030817889c3 0x28b2051c0a313ed 0x182c50a49f78892))) (q (q (w 0x238e30088e2942b 0x29a20d1c60f0345 0x10d454f4a2d8bf6 0x24c601c893094d3) (w 0x107a1cdc9b90735 0xb44514441f8586 0x1cfe14c873e9453 0x289a4dbc5fb136d)) (q (w 0xc3c4af4a27887a 0x238630188e092bf 0x28ca4fec2c713f9 0x152c53c4a338012) (w 0x23ee01d88fa94f3 0x2a0a0fbc60503ed 0x152c4754a838bfe 0x26e64dc89ba91d7))))) (q (q (q (q (w 0x2481c2c91205 0x1a5c000469b8d36 0x1a5e35c807a8003 0x25a03dc6b500f5) (w 0x1afc05740978d7a 0x1ad636e81aa815f 0xdda0d5c6df0355 0x1dbc27043778e72)) (q (w 0x159e3c3856689c3 0x177a35cc79b0bbd 0x1e7c2ef46bd8f3a 0x2be3db80ae8bbf) (w 0x1caa2b3c7b70acd 0x1e4c3c046bf8f26 0x1b7e3c987908dbb 0x1d42395c76b0e59))) (q (q (w 0x1dac04b472d8ed6 0x1c1e3d68706812f 0x1ae235ac7ad0d69 0x1e8c39446b98f5a) (w 0x6ae3d181aa8e53 0x1bda35ec7a30d79 0x1c5c37646f78e2e 0x1bbe3d286ee8ddb)) (q (w 0x1aca03dc7a500f5 0x1e9c36046b38f4e 0x1c5e3d3871a8d83 0x1cca348c7a70d21) (w 0x1e84390471b8f4e 0x1b0e3d086c28e43 0xdda000c7890001 0x1c2435743778eba)))) (q (q (q (w 0x1a6e384869a8d5f 0x5218bc3170029 0xdec00a43118622 0xc5618a801486f7) (w 0x521c3c3870029 0xe1400a43138626 0x1c2643d8014870b 0x52399c87d0029)) (q (w 0x20cc00a473990ee 0x1d7644a80148ea3 0x523b5c8890029 0x223400a476f9032) (w 0x1e1e44280148f03 0x523c4c84b0029 0x224400a47918ffa 0x46008838a802b))) (q (q (w 0xe2a004c0090715 0x1f3c1c540138026 0xd1e18583468717 0xd1a1a4c30b0691) (w 0xeb41a44347875a 0x1cce3ec87328693 0xd321a7c3b5069d 0xed41a8434d876a)) (q (w 0x1e4e1da89c086a3 0x1c22189c0470625 0x1f641c547098fae 0x1ce63e987388717) (w 0x1d723a8c7c30ea1 0x1f943b5475d8fe2 0x1dbe3df876e8ed7 0x1e1a3c0c7e90f01)))))) (q (q (q (q (q (w 0x1f7444047878fc2 0x1e263e387888f37 0x523c8c7bb0f21 0x180c53440158fda) (w 0x107e127841e8f3b 0x23aa0fbc2c303ed 0x272c4dc479f8886 0x1e8e18884108f43)) (q (w 0x14be29785e30a65 0x103a3d2c5f30821 0x97415e47a78bd6 0x1ede27285f48f5b) (w 0x1094213860f069d 0x1f7634e875e8f9f 0x14aa3fec5eb0819 0x25a40cc60b0b56))) (q (q (w 0xab204bc06b0786 0x86c419c28f0b96 0x23ea425c24f03c6 0x49409180970192) (w 0xa74453887f00aa 0x189434488c490ef 0x80a43dc89b0aa6 0x21dc43ec1e10382)) (q (w 0x181c43d829d00aa 0x197c53b88c11096 0x1c4c487890b0e0a 0x1e640c7870b0e1e) (w 0xb2414e824f05c6 0x2206410883b100a 0x221607981df13ed 0x2304303844310f5)))) (q (q (q (w 0x93c171818f121e 0x2014440887b8592 0x23ea440c8211076 0x48c064809710fa) (w 0x112444d80550d4e 0x197c53b88bd1096 0x1c4c4a3890b0e0a 0x1e640c7870b0e1e)) (q (w 0xa74453887f05c6 0x220404bc42f0592 0x20ec46188531042 0x29ea440c869100a) (w 0x1da4444c4870326 0x1ffc17182ff0e26 0x173435a488d8ff2 0x70410f828f0d6b))) (q (q (w 0x212c12788fb03c2 0x13c43a889710c6 0x47c092804b00aa 0x1c3c48587050cbe) (w 0x2246180870b0e1a 0x1541838a3b0249 0x224644882e310c6 0x223444ac0cb031e)) (q (w 0xfbc247873a91d7 0x11842e185d50c6e 0x23ec10d82ab055a 0x3d4065824f0d36) (w 0xd3c29386248557 0x211421485f50d12 0x1d4412d83db01e2 0x14430482ab034a))))) (q (q (q (q (w 0x49441e80f3009a 0x23dc32f86f5023e 0x1c34387890b0e0a 0x1e64065818f0e16) (w 0x1fd4421824f05c6 0x20dc3e08831106a 0x69616788eb105e 0x1444230c3a10679)) (q (w 0x153427185278a26 0x6fc0e488250c6f 0x28ac413854b0416 0x1c2c387890b14ee) (w 0xb0c171805505fe 0x1fcc408881b049e 0x23ea0d2c1a5102a 0x13541f683ab0612))) (q (q (w 0x2322475c0cb090e 0x6aa487c6070c12 0x70410f828f0b9a 0x93c42588eb03c2) (w 0x23dc38587051216 0x47c38987690e1a 0x197c092804f0096 0x63c06583070e1e)) (q (w 0x17042e788f88357 0x23e60c780cb051e 0x72410e8581045d 0x123c23f83270e6a) (w 0x17242ee83ef07e2 0x1a340f1871911f2 0x32c1a988fb0d2a 0x11fe432885f01ea)))) (q (q (q (w 0x11fc12881e111f1 0x2624385890b0356 0x12c01c870d11ee 0x197c08f8125009e) (w 0x32c0c783070e1e 0x189429b820488ff 0x23ec30486890382 0x217c432886b10e6)) (q (w 0xb8c174828910e2 0x13c0258a7708fe 0x197c08f80fd024a 0x32c0c783070e1e) (w 0x123e344880e88ff 0x181c47cc5530c4a 0x1c2c4858a2b1016 0x1fe412782e305fe))) (q (q (w 0x56a4dcc47f101a 0x270603589bb890e 0x20ca4ddc06d1375 0xaac498821f03d2) (w 0x49407c89c11376 0x1b5c47b865f023e 0x1c34387890b0e0a 0x1e64065818f0e16)) (q (w 0x20c43fa824f05c6 0x26e441788370f82 0x1a2441541e986a6 0x243c2a986251067) (w 0x242c37a8a2b104e 0x93c17182ff0e16 0x20543f988111052 0x20520d2c1a503d2))))))) (q (q (q (q (q (q (w 0x1fd20f4c2cf0586 0x1ffa4dcc2990536 0x202c303843d11f2 0xbfc385890b1456) (w 0x20343fc824f05c6 0x10fc3fa48f9887e 0x6944ddc9b911f2 0x297a0d2c1e91372)) (q (w 0x215c42c81c90bf6 0x189452b85370aa6 0x272e344885c9383 0x272c4e0c1f71381) (w 0x32c0928055109a 0x1c3c32f870d1352 0x10fc14f818f060e 0x20b43fb88471026))) (q (q (w 0x22040f481a510b6 0x7840e08206834b 0x23ac17682aa94bf 0xc2426a83ab0076) (w 0xaae065848707da 0xbb62df8a770f1d 0x23ae1df865f137d 0x26fe380872d0835)) (q (w 0x212c534c1e111f5 0x93c4858705051e 0xdba54fc04f0096 0xfb426a83190776) (w 0x12ca553c73d0ec2 0x1d6426a84d308ee 0x3e447d86950782 0x314066887d0783)))) (q (q (q (w 0x66444881230eb3 0x29dc3b486f51096 0x1c4c48587050cbe 0x15417f870b0e1e) (w 0x205c40d824f05c6 0x225440a87bd103a 0x21f60f4829d085e 0x7840e0821f0d69)) (q (w 0x93c17182ab153e 0x3f443588831156 0x49408f804b009e 0x1c1447b865f0ed2) (w 0x1c2c386870f0e26 0xa74065818f060e 0x1ad60cc89468557 0x112415588151046))) (q (q (w 0xaae0f4842f10fa 0x1a0243ec5c11521 0x29a2548c2e1095a 0xaac4404a6983c6) (w 0x10bc44487fe953f 0xb2417f87130ed2 0x33c34a488985c6 0x7841e286971206)) (q (w 0x1354148828f01fe 0x121c0c988e10c06 0x10bc4448449100e 0x1d2440087b90ff6) (w 0x1c4c3b4870d0dae 0x1c2c48587051096 0xb8c12782c905fe 0x1fe43f988899372))))) (q (q (q (q (w 0x2a7e0d28881153e 0x1ec34682250559 0xc9c340871905c2 0x17ec0fb80f110ba) (w 0x12b41c985c30b92 0x133c0ad83ed07de 0x272c07b80fb09aa 0x112442a84870796)) (q (w 0x12c02a804f109a 0x197c3b48125023e 0x1c4c38286d711ee 0xc1c385870d0e1e) (w 0x2124217829f031e 0xb24065884f0f8a 0x1fdc423881301ef 0x6944408a9f10b6))) (q (q (w 0x13541ab83ec844b 0x20f42248835090e 0x197c3b486f5024a 0x1c3c389890b11ee) (w 0x63c3cc870b0e1a 0x93c21789b905c6 0x20441c9c7f50196 0x694112882f105a)) (q (w 0x110c51841a59102 0x21f4147422580aa 0xfb41d5830914d2 0x12c027848709aa) (w 0x10fc0658125023e 0x1c4c3b4870d11ee 0x197c127870b1216 0x63c17187990e1e)))) (q (q (q (w 0xf242e083f09093 0x29a44e48319051e 0x12c02780f306d6 0xd2c092811f0092) (w 0x4c008876e90fb 0x4c0088264953f 0x232c22488a29553 0x10fc4758a269557)) (q (w 0x6aa475c191090e 0x1eec17181ab887e 0x6940f487cb0f7e 0x19ba3dfc9b91102) (w 0x2ab616e88818252 0x1c32557c90b1455 0xb0c17f82af0e0e 0x262403482328e0f))) (q (q (w 0xbfc09b870d02ce 0x16fa0b3c2c30e0e 0x19c41df854b0af2 0xb7446280f1114a) (w 0xb8c39b87110dbe 0x2e450184248e0f 0x154c43e80c102ca 0x224c0cc843f0696)) (q (w 0x231446688b911ae 0x197c37a8a2b0e0e 0x1c34387890b11ee 0x93c17187370e16) (w 0xf9c26a470785ba 0x152c1df8a5506be 0x21aa1f3c43f00aa 0x1bd41478291110a)))))) (q (q (q (q (q (w 0x1a24383887290fb 0x59a383c9b9155a 0x18bc2bc88090392 0x123c33786730d4a) (w 0x1c2c4858a2b1016 0x93c17182dd05fe 0x1c1c0b3c7f90586 0xf9c45247079372)) (q (w 0x231446684490332 0x2ac60cc83e6910b 0x1ca43b486f51109 0x1c3c389890b0cbe) (w 0x220434487370e16 0x26e416e82e3049e 0x123c44047078e0e 0x21ca247c70705ba))) (q (q (w 0x123c55687078d12 0x21ec43b448f8f7e 0x22523dfc8211136 0x197c38987bf087e) (w 0x7a4485884b0e1e 0xb8c39b870b0e0a 0x10fc1e04877831e 0x1efc40e88171036)) (q (w 0xa440f080f510ee 0x1c3c32f8a21051e 0x93c37a87130ed2 0x1c140f4890b1096) (w 0x66417187370e16 0x1efc1f3881a8783 0x172c156821f10ee 0x1ca432f81990782)))) (q (q (q (w 0x93c38987690e1e 0x1c140f4890b1096 0xf0617187370e16 0x154c46081ab104d) (w 0x243c0f486250782 0x1c2c4858a2b0dea 0x6ae171824f0e6e 0x6ac15580971041)) (q (w 0x6ae303868e812f 0x1c2c4858a2b1016 0x222439b88f9111a 0x26e404b88050fe6) (w 0x93c0f4848f002e 0x2124462409785c6 0x1a2440786891056 0x224204bc9b9012e))) (q (q (w 0x32c47c83c188fe 0x21a43fc818f0556 0x26e40f48097102a 0xd2c4428424812f) (w 0x59445280b91406 0xb74074819907ce 0x1a2446288cd11ae 0x1da437a8a2b155a)) (q (w 0x1c4c485865f0e52 0x26e439b870b0e1e 0xf9a23fc2e3049e 0x9f23dfc7290ed2) (w 0x22040b58621005a 0x11fc0b382dd01d2 0x1c1c33741679372 0x5ac016827b0bda))))) (q (q (q (q (w 0x25c0b382dd01d2 0xef44c7402d891e 0x96c06c8276812f 0x11fe2f7852a82cf) (w 0x123e02a854b11cd 0x154c424c4490c49 0x10a433c847e90ef 0x28bc1cd447f884a)) (q (w 0xa3409181df0092 0xd2c46c847f01e6 0x243c46a88cb0aa6 0x21ee12786f51456) (w 0x10fc43d83e71145 0x1ca432f88c30332 0x242c38987690e1e 0x21ee17187370e16))) (q (q (w 0x228c442c5891459 0x189446885530392 0xf1c1b648898d4a 0x58c03f804900e2) (w 0x3cc05c81050246 0x228c2a9834b08fe 0x23640cc843f07ce 0x222443d800501d2)) (q (w 0x197c38689a91186 0x1c4c3b4870f0e52 0x28ac48788d51196 0x1cdc385890b0dea) (w 0x1c640682e3049e 0x66409187590249 0x10bc22488a300aa 0x223c3f588c300e2)))) (q (q (q (w 0x1c3c53b865f116a 0xb0c42587130ed2 0x242c37a88cb0e0a 0xb8c12787370e16) (w 0x10fc1e04071901a 0x20a4155818f0196 0x203443882c300e2 0xb64dc802d1186)) (q (w 0x2ba038c06b0465 0x23ea03fc3cf01ea 0xa74092811f009e 0x1542a5820a815f) (w 0xaae0048aa882c7 0x295a1e0c1b30be9 0x136429047598892 0x21ee394878e9097))) (q (q (w 0x222634b87210691 0x14ac18c834306b1 0x16f42bc85a30a1e 0x138c35f86df0b7e) (w 0x11dc241873a911b 0x16241df89ac91cf 0x15a40d6851091f3 0x14ac12385b103ea)) (q (w 0x26b61a584e3145e 0x14ac29882470b61 0x197c14f8ab08b63 0x1c4c3b4870f0e52) (w 0x138c2a685109443 0x32c24383ee9553 0x1da43ca4aad887e 0x272e01689ca9563)))))))) (q (q (q (q (q (q (w 0x1e3c3ca83ff0f7d 0x1efe1df85bd0f2e 0x1b1a559c9a909ed 0x299c20c8ab58e92) (w 0x2ab255bc3cb087e 0x1da42674ab991ee 0x2af630488769577 0xa7c0cc8a210609)) (q (w 0x240088788957f 0x2132560c8510026 0x26a432f8a551382 0x32c183870d0e1e) (w 0xb7440980f7031e 0x3de14f88810582 0x13da440c5690b5d 0x3dc3fb49c18392))) (q (q (w 0x3de4e5802d108e 0x272e36488f714b5 0x289a561c9a90e4d 0x272e06584871396) (w 0x2a7a513c60510b9 0xb743374a9f8012 0xb407b8852958b 0x18f42cb8670958f)) (q (w 0x135c0ef852c9593 0xfba565c4f7040a 0x18aa566c3cd08ee 0x2a32567c5570892) (w 0x154c3154ad18a96 0x664510830695a7 0x2b1c42d4a21853e 0x443a8402d805a)))) (q (q (q (w 0x1cd2563c0090026 0x1a2442245878b0e 0x2b1e41c8ac695ab 0xfb403483190069) (w 0x494024848702b6 0x9bc36b88f70cbe 0x18a4386870f04da 0x63c06587991376)) (q (w 0xb740d288110726 0x3c4302866f0582 0x2b544dc82e3108a 0x1fd441d8843105a) (w 0xb601687c3105e 0x696186830f0da9 0xc3e0c38173023d 0xbfa1c9c1950609))) (q (q (w 0x153c4d649bb85ca 0x9410549ad8c1e 0xebc2694ad58096 0xc5c2fa4ad78756) (w 0xec42de4ad9862a 0xe40914adb8756 0x137c290403b8076 0x364074879095bb)) (q (w 0x81400d820895bf 0xb140c983008037 0x13c0ca812495c3 0x364074826495c7) (w 0x2b9e170867e95cb 0x636027818d0249 0x4c00480110029 0xbbc1484ae9916e))))) (q (q (q (q (w 0x82c0d3820885df 0x12c0e5820a834f 0xa3c534829095d7 0x7040f0820494d3) (w 0x29160258a4495db 0x263a577c5a50a39 0x221e45688870fc6 0x2bc6271854f0a21)) (q (w 0x2bce1d583b10b6d 0xfaa57acad5064d 0x1e2257bc30d0612 0xebc2654af984b6) (w 0x15cc3434afb8756 0x62407c812295fb 0x2bfe0ca83068313 0x263a580c24f1455))) (q (q (w 0x96c3c84b038ac6 0x2c1e12c8790960b 0x263a584c2890411 0x1482585c7bd102e) (w 0x3e41774b0d8bb2 0x136c27a42ef849e 0x3a406c879a961f 0x5b40b984ce9623)) (q (w 0x784086829282db 0x209c06c87809627 0x2c5e1118230962b 0x2c663d7874107d5) (w 0x2c6e3d7874107d9 0x2c761ee825b0be9 0x2c7e31a82c71435 0xb1c0cc897f0ca5)))) (q (q (q (w 0x12144904b218c6a 0x10fc4a749218bf2 0x2c7e14f8b1e9647 0x193c1af87290f5d) (w 0x2c962fc8485077e 0xa7c2fc84851641 0xf141de89909643 0x5624c8c5bf0b72)) (q (w 0x1eaa0c2c139030a 0x2c9e21f83c5032e 0x1d0a54bc435152d 0x21ec1ae4b298d7e) (w 0x2cae1d583ad15b6 0x10fc2428b1b0c9d 0x10d44cc4b1b8bf2 0x204c07487889333))) (q (q (w 0x209c0748b14965b 0x2b3e3048ace962b 0x6b455484610a25 0x14ac2d681f5000e) (w 0x2cbe30384e30a62 0x1dca4dfc9bf0525 0x2c643294b318b1a 0x2cce2fc83cd08fa)) (q (w 0x2cd627a85d907d5 0x2cde1f8893b0241 0x14ac123c24703e9 0x270259cc6070a62) (w 0x161458f4b3b8b22 0x25a42db4b1f8bee 0x1ec43284b3d8ca2 0x2cec2c88b3f91fe)))))) (q (q (q (q (q (w 0x2d0e2d1851c9683 0x2d1617582e90d41 0x147c2d18ae7051d 0x2b9e14e860103ce) (w 0x19625a3c03104c9 0x267c3ce4b4992fe 0x18cc39d499f887e 0x103a5a5c64f0c62)) (q (w 0xcbc2898b4d8bde 0x1b8c2e48aae969f 0x2d460e48a1d1446 0x2d4e12882530d21) (w 0x2d560e485891445 0x1e9e3d3839f0ff9 0x10325abc6dd0dfd 0x296c5554b5981c2))) (q (q (w 0x228a555c5fb152e 0x3f4465844914f6 0x47c3a08765090e 0x10fc3a383ff0322) (w 0x2aae24380cb1556 0x23442ab88eb1145 0x2aaa5adc29d1556 0x210c2ac88d10536)) (q (w 0x25ba555c85b16b6 0x156445188d1077e 0x10fc14e88430aba 0x12b421288ca92df) (w 0x47c26680f301fa 0x1d1c3a083ff0eca 0x228c1a783bf14b6 0x10fc3f6855d0aaa)))) (q (q (q (w 0x1aec1a34b5b92de 0x47c0c680fd01f2 0x24441ff88e30a42 0x79c300873d0e8e) (w 0x148455d8782831b 0x10a42138343095a 0x18240f3860109b2 0xf242ee88cb0a02)) (q (w 0x79c0c68aad152e 0x154c46a84d90c02 0x2d6c42189cb1146 0x14dc45a87eb0bf6) (w 0x121c555896f087e 0x210a0c6c0cb0322 0x155c2ac88a311d6 0x32c4b7818d11a2))) (q (q (w 0x133a0c6c4870322 0x1b3c3b4811f1516 0x6360c6885a8a03 0xa545a982eb0d41) (w 0x82402788fb0526 0x242c48886e911c6 0x79c30086c70d9a 0x14742d983588d77)) (q (w 0x1cf43a189110d7e 0x17fc1a289b71332 0xc742fd84d90882 0x97c0a582b88b67) (w 0x266632f812492df 0x272e30484451279 0x1942545c1d70a25 0x2aae2c68303123e))))) (q (q (q (q (w 0x16fc5adc6df0e21 0x16345afc30316bb 0x2d8e0c1813496c3 0xc025b2c55d1481) (w 0x1eba5b3c2eb0316 0x18d442d4b698d7a 0x25a42dd4b6b908e 0xcec1884b6d8caa)) (q (w 0x2dc6302887296df 0x2554330850b0821 0x199c208450b84da 0x17d428185070c4e) (w 0x99c16f850b16e2 0x76c13283d704da 0x1434338450383a6 0x76c132450b8822))) (q (q (w 0x9dc13e89630362 0x255624e82aa8363 0x104431f83350555 0x1032285cac90a16) (w 0x19a428a4b738be6 0xaaa5bac5f10f4a 0x19a424e851509ca 0x219c2854b7790ce)) (q (w 0x19b430a87b68a17 0x1274155863d0b2e 0x219c0d8850b092e 0x74c13283d704b6) (w 0xb74281450b83b6 0x2dc431545038a16 0x48c07e88468a17 0xc1c387865f16f3)))) (q (q (q (w 0x21ac0cc829f00aa 0x113422287f910c6 0x25e4285842f08a2 0x76c0e9826507ae) (w 0xc1a5bdc1d7105e 0x1542a18a7d94fa 0x1fe44318199053e 0x26145bec451089a)) (q (w 0x6fc5bd898310de 0x76c0e9826507ae 0xb0413681d7105e 0x17d44308872930b) (w 0x219c20783350a0e 0x21bc2718b388a0f 0x188c2228b7d069a 0xb445b88507089a))) (w 0x140c43889850362 0x20bc132825b07ae 0x6fc0eb81db03a6 0x1b18f96)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(8,1053962173398220947),(9,1053962173398220963),(10,1134996176338190460),(13,10920940896786378440709),(22,66498742336053757865033852),(29,10330573028833030774791),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(49,756688309946753156),(50,900803498022609028),(51,900812294115631236),(56,11068532865973251973137),(61,14351918195407746891782),(63,1022564164152757960321387364371),(70,837765198806908986),(75,2150158271677774269922496143818758),(81,114909770907799),(87,3122224120148755144278218918196238449356472324),(92,10403119255),(95,8080475629690918437011),(114,7969952822025031721093),(120,16980598869),(123,42041298021753565754516151768495857705),(130,86871620378770),(131,117658348609682),(148,17181942011),(150,65289853292827638014066824),(160,120960574963865),(161,1825580282690812405835944039596036),(171,13422731336),(177,10920801285197929938969),(179,103366442328211),(182,1585317652275126295),(188,1031434826929193113),(194,703177749821822150881258446868),(196,84628054252212832893607944),(198,9298208420038216753177),(206,10805805208),(209,70126220906306276448059542),(210,15237560108917600051250),(211,10920940896786378416136),(213,140752992272585),(216,8449568154745260113978),(244,12483526717),(247,959370087072415901),(250,95668787273890),(251,135793645789216),(252,126455515504802),(274,1477220814649892889),(291,131402915176610),(306,837758600931737658),(341,8634058124478226317370),(345,3449189),(346,855787295844155546),(349,8523395679932774949014),(374,163284725334096),(375,93696104717478324525588505),(391,84628312650745602659000340),(392,887298196832829572),(393,109412279795844),(394,950348591616016516),(395,1022406185653944452),(402,11953868503918762827780),(403,11953940561512800755716),(404,11953940565911115702276),(414,954875284611965060),(415,1026932878649892996),(416,1026937276964839556),(419,179226167279687),(420,179227241021511),(422,117661167575174),(423,126457260597382),(424,126458200121478),(443,14942340130748496445506),(445,923326993851793540),(450,986377388634980484),(451,1058434982672908420),(453,128657491853447),(457,1441185969377320977),(461,574473094970082794893887996036),(480,9224480037823776596131),(483,14027423888),(488,12618104421207048380486),(495,981902380739747986),(497,484618585038254266976980523600410250084373),(499,7140220353779102846999901006725145),(502,12544200349672429617172),(506,12617964804669589348377),(511,3547417),(516,1044961020786016419),(527,463903200903503904),(530,999917878962077846),(533,202326179381328),(560,1067469673342738564),(563,9445881518899032973502),(575,5213210691916013078894813218652310),(583,26599061562435466718158873),(595,138553297895580),(597,9076870068535266418886),(601,1576312102422495262),(604,122610177982622),(605,139652943790238),(624,14905446649199623692322),(630,2548009),(631,1053968771944571042),(640,583965419778733641543896270535980684091412),(645,1044953873289510970),(659,70126147164364328548991108),(660,9224480046622621474994),(663,1071984270166769830),(691,124826092376219787239112746),(694,140752858054825),(707,119687678009493448857075778),(727,131407344877742),(728,76775866397583089350754502),(729,257522661737848336671320514580),(751,130568490055422470280331314),(795,8523427202930136350852),(813,1153056758832636057),(814,16980599013),(815,3449113),(833,1153061708313116862),(834,8560284664479895593158),(838,14351864145614343290884),(839,1153056760040980681),(840,14499438098204019703812),(841,8670825501939333480618),(842,14647012050793696116740),(843,14610172612439680614406),(844,14794766178158820032578),(845,15089733908562725355524),(846,15089787958356128956422),(847,97020097332607142351749161),(848,14462598659850004201478),(849,1711436586065633340),(850,140752992379096),(851,84627500849882924891447316),(852,3121509),(855,3350793),(857,3219725),(858,391846156889939993),(859,13171538285660035973212),(860,126035018231867610875183154),(861,25668782284586925889921960995290072529249442512900),(862,127243944051482240049889330),(863,3481929),(864,3219733),(865,3252501),(869,115154464449364470646194244),(871,3514649),(872,1031448572636504228),(873,3219739),(874,124826092412252981700476978),(875,3416349),(877,3547421),(878,3481959),(879,3481969),(880,1144042411945959461),(883,1144042409799164013),(884,3481897),(886,3547433),(887,3186987),(888,3219755),(890,93694961032856553415655449),(891,3547437),(892,124825944559043676800860182),(894,170978219360312),(897,7859114700806403817619),(898,3383611),(899,141304224235578),(900,89070240825423),(906,3547457),(907,3219781),(909,14499618272979467206722),(910,3252549),(912,3252551),(916,3449161),(917,3514697),(918,3514711),(920,209464213700688),(921,113810326306948),(922,14610298737421724516418),(923,175926021677112),(924,900808995714924616),(925,15053020595190753755202),(927,3837386670532490240008),(928,3449173),(930,12581242472002258436156),(932,3383639),(934,2892119),(936,756693807639068712),(940,1153056759906754761),(942,139648849559684),(948,3514721),(949,1026909785281298532),(951,729668911339962396),(953,37783433390988084223017020),(954,2535603292888287801877792377241620),(955,2810153),(958,3023207),(960,1035916984536039526),(963,963859390498111574),(964,89070240825398),(968,729666712316706840),(969,16577519750),(972,11806195462790361358361),(973,954852191243370580),(974,12617996332616766644249),(975,328785315202539540),(976,574469467823639528283380449412),(977,544758000333823975430472908932),(978,990909029164671124),(979,1130522268021661844),(981,12987070826229162180640),(982,9224218816400468500634),(987,9224480051571094864050),(991,272378243850368926928848814105),(999,67103352950441143751065734),(1006,12949965645805820968966),(1022,1130524467246309524),(1036,9408897951063156211910),(1049,141304223989788),(1060,1153056760108081353),(1061,108203214755541699464314918),(1072,1148555907514859578),(1083,1153056760040972489),(1085,3023177),(1086,421988520517566863834613863456187202551833),(1088,131407546204334),(1090,1603336998385950756),(1091,564532698138107373520033136656),(1092,252563344724350988826827685894),(1094,8620633218177509302064873290203209),(1096,33234472640704758901098235292725485588),(1098,33234472640712314835049290611556589593),(1133,8449599696438547857609),(1134,12986917703841965408285),(1135,5132058765441952712611825968251043),(1136,103374594954741094082338847),(1137,13208337187768711438383),(1138,881448370804924730888380129353),(1139,15053020596840490975298),(1140,56496814735195586989961691611341144122),(1141,3136275286092499099673),(1142,70126147051758942621581445),(1143,4612208495361750663223),(1144,1711436585663037499),(1145,2150158270771006118228631549427716),(1146,12819316881),(1147,3416405),(1148,4280113054992099213348),(1149,1582191373794443236556237485244420),(1150,9076798003793328914582),(1151,3481957),(1152,1582191371073917402547305542893572),(1153,3166831055063687135480225824754870399061327878),(1154,2629929),(1155,1053968771944571045),(1156,125355601207443),(1157,3383607),(1158,2629943),(1159,16576725078),(1160,3383655),(1161,108505372423467962206814244),(1162,140753999036585),(1163,954858789118541908),(1164,102763233088753752615854100),(1165,1153056758832758937),(1166,3416445),(1167,3121473),(1168,37783433251351204054106137),(1169,2629917),(1170,3514709),(1171,977391080570536008),(1172,102765963206874462404886548),(1173,97019507036796783646097433),(1174,12987070829527897997341),(1175,959370086669648029),(1176,193140408490553001469529890820),(1177,9408965512754617630815),(1178,114852565098911130903347229),(1179,3121467),(1180,2535603293493636200440489587474482),(1181,2793753),(1182,9076798002144061595846),(1183,26296350451650197727739929),(1184,108203177889075699699343401),(1185,1153060609605869629),(1186,9335178530960543547549),(1187,3210003717242388480025),(1188,1441184869865725977),(1189,9076870067985375895718),(1190,9335160511064274591922),(1191,12544348968460132958228),(1192,135802035404948),(1193,1441185968370745369),(1194,626468390193292657315880058938),(1195,1062977070777655460),(1196,1585318751787196445),(1197,1062975421308805284),(1198,3547447),(1199,255045572327589054522597621764),(1200,9482765994896911646884),(1201,117110606332051),(1202,2892117),(1203,3121505),(1204,3121521),(1205,1108013065977659545),(1206,1108011416911683768),(1207,9224227824150619857043),(1208,8560320693827207323812),(1209,9076770979996407218326),(1210,135255501217945),(1211,1135036313546358940),(1212,77682081124419699876339860),(1213,2892097),(1214,1445707163607171104),(1215,209460992081952),(1216,103366442295443),(1217,140752992379064),(1219,238048294404128),(1220,3416365),(1221,9445872513898264363165),(1222,2629933),(1223,2150158270771006118235229424582662),(1224,7464194160628172102778361240338438),(1225,2547993),(1226,127243242998613257186779172),(1227,905332389907341465),(1228,127242689393615866515587080),(1229,140751918506168),(1230,1112491924647084189),(1231,28413151353713248679755801),(1232,1004422574141300882),(1233,990912329042010260),(1234,103366442385571),(1235,846777896962171043),(1236,3416421),(1237,3023205),(1238,9371986446866886238376),(1239,1044953874698936456),(1240,12581102847218328141856),(1241,103368729025237493704482898),(1242,2924885),(1243,267426484283635823224025587732),(1244,92369177747511),(1245,1441184870067273775),(1246,8560320698775009566884),(1247,19607898005298982870083131366172835862),(1248,107598678076773038304280617),(1249,14020088509750529646652),(1250,9224214307853038731327),(1251,972894630654935187),(1252,8523368657784919367830),(1253,122060220833990),(1254,1153061709319864540),(1255,1153060609606656197),(1256,1062977070912282820),(1257,1153049061446058137),(1258,7859141724053636825224),(1259,140204712984792),(1260,8560118009301034098824),(1261,7969952814327645110420),(1262,1062975421309067460),(1263,2924841),(1264,1022438076189417620),(1265,6936818042711980343359),(1266,9335025397028340605076),(1267,9408767324131020636294),(1268,1031425481684361364),(1269,138550948364349),(1270,1148557009979408572),(1271,196270074167376),(1272,1062977070777532579),(1273,8707908163813708046537),(1274,1711436584052031539),(1275,1040449724912812182),(1276,3121493),(1277,209461126332448),(1278,4612208486565657632800),(1279,7969952814327913545876),(1280,103367511432038939215175702),(1281,17047478427),(1282,202317388120081),(1283,14352044320389790793794),(1284,1139548708931281097),(1285,3121463),(1286,8560320698775009304709),(1287,9335025395928627650708),(1288,1040457422299799716),(1289,1139531116543770772),(1290,9408884439714182324393),(1291,8449437541010284544133),(1292,121506639339669),(1293,37783433390988081270030361),(1294,89464311135656095477211172),(1295,7708197100478817945883887129821220),(1296,382846104527773721),(1297,287234733911821992300862840868),(1298,1144031956787470359),(1299,2023478),(1300,563013729055604791),(1301,93695551328666912121307177),(1302,13134568224771998818340),(1303,1040457422434017446),(1304,12101460469257546833928),(1305,574473397570418527482049511557),(1306,26598581893029859986423816),(1307,1144052860327755960),(1308,500950147445493358875770843888826582638660),(1309,2629913),(1310,1265545584178561056),(1311,8560320698774203957381),(1312,135255501242537),(1313,972895731307806868),(1314,10920940896786378334213),(1315,17046896673),(1316,14020088513050674954269),(1317,8707894651364686012580),(1318,14020088509748381966365),(1319,8707903660214080315556),(1320,1144039655382523973),(1321,89767096006418604348719142),(1322,693272114366956623696335413268),(1323,1153056759906762953),(1324,1153056758966976665),(1325,12544240884268099248148),(1326,1445706063827042336),(1327,89464347826481708969254920),(1328,115154538218325817017548838),(1329,12544240880419002884116),(1330,1108013066111877273),(1331,10330559518033678876692),(1332,3456776132010745021351053678364112711363723268),(1333,1108013065172353177),(1334,1107996021601149081),(1335,31243389071101873948763948095832991988001278574660),(1336,17047404663),(1337,2433305),(1338,103064173001323283021463560),(1339,3449129),(1340,26599061440823981517250580),(1341,1585317652275470368),(1342,31434285171493325225852936),(1343,103365435752596),(1344,19608222541185615862841066156418711620),(1345,255044061096568095640633548868),(1346,9408965504506401276067),(1347,936859236566376601),(1348,16040419490),(1349,1044961022799544489),(1350,202317388120137),(1351,103367511405016791560798230),(1352,9445881521099732934719),(1353,7708157486397560741648699153219644),(1354,9076793500193768792262),(1355,102762974726247580644352020),(1356,93697322468299567371010086),(1357,8154447273364238590130),(1358,77380661420849021597835454),(1359,8634058124478226071580),(1360,8781695141208057897161),(1361,7708157486397560741648699153154068),(1362,108203214782563847118823462),(1363,68459947836802065153733100838119014420),(1364,129757876101284),(1365,4612235521357762756640),(1366,12544308434414017421337),(1367,124825391183743613369991209),(1368,3023201),(1369,126034796825896133218549796),(1370,2810137),(1371,292182262238226994243590864916),(1372,15385107021765288370201),(1373,1932095923363184672),(1374,140752992264393),(1375,382846104661991449),(1376,128657491853366),(1377,2924873),(1378,1153060609606779037),(1379,1053962173263708200),(1380,1139539913710731452),(1381,32521712275779370751425975517592269134574010048548),(1382,12544308437712955416596),(1383,125908511432888),(1384,202317387866153),(1385,1108012516423311544),(1386,89464347885029053880803333),(1387,193519952715808),(1388,75566940325728392431321220),(1389,24696913999),(1390,108203214755541697383677987),(1391,729669461498568728),(1392,1441185969578901533),(1393,84628054252205135909519377),(1394,837758601670074426),(1395,32704556099276242982012515796421293645621310595097),(1396,1135035763589218428),(1397,89464348029144241956659205),(1398,10920940896787317989411),(1399,108203214769053048236687430),(1400,1062976521022021796),(1401,202317388120143),(1402,53839737680053527868128533550052220953),(1403,12544308438262711230531),(1404,98417163403318),(1405,193520221225039),(1406,77078245480484180512456875),(1407,1441184869865693201),(1408,93695551328668561455898665),(1409,18445249447015289697669830032568221702),(1410,806233403942797336),(1411,806227905982005272),(1412,732891937652797088204681568264),(1413,3164318368661698062457567396986896),(1414,108203214755541698256355366),(1415,107598678076774687773073476),(1416,954852191981707348),(1417,51509978299664629946973915500177956873),(1418,1035916984737120284),(1419,11068532891813386084364),(1420,115154464377298079441371204),(1421,37783433354946640403963924),(1422,1126035161941237907),(1423,563005482718273561),(1424,562996686625251353),(1425,12544348966810663723028),(1426,2535603290470878884506302453153800),(1427,1585335794015608849),(1428,2793801),(1429,468422745060352008),(1430,729665063048626204),(1431,631419546256508791620822941864),(1432,4612235521360581492796),(1433,37783433278387097147310140),(1434,59157542118928731860879056489618776132),(1435,19275591001400993670928665712114434056),(1436,8560329705973257404578),(1437,107599010154195162095173673),(1438,309521886338983395354844201020),(1439,13171538285660035973180),(1440,309521886338956369908386463785),(1441,108207678930658481849253958),(1442,14462598669197530759174),(1443,7268854923642696515642),(1444,37783211994021603643424800),(1445,8276163990502950416001006710652994),(1446,1022435876964696212),(1447,70126147119328882098208916),(1448,32644797613771822868127785),(1449,14499438109751106387972),(1450,4280108551391330885673),(1451,2941239),(1452,8117540287063797244057),(1453,3023169),(1454,176478864867408),(1455,3984965138267136032800),(1456,4612154436773260787744),(1457,7969822186296535220257),(1458,135254427377833),(1459,1441184869865938975),(1460,115154685855335948302827570),(1461,138550948356150),(1462,37783433363966485653487676),(1463,8449568160792372723846),(1464,16577413178),(1465,990910679572963476),(1466,626466878740771141462305046676),(1467,42041480585732592393612845840910811194),(1468,5679535229316659906397727000567816)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2487440,get4 s2487440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2487440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc281c4e30a61 0x242c14981df03ce 0x20bc02a81230d8e 0x1704151861b0c46) (w 0x1482283c42f0b92 0xd1453049859222 0x21bc417865503ce 0x14dc2a685590af2)) (q (w 0x144c28a847510e2 0x99419d87a516ea 0xb042f8825b04b2 0x664283827d04f2) (w 0x17142e185c10536 0x11343e5834d10c6 0x1fe4222886b01fa 0x141e0d8884708a2))) (q (q (w 0x276c12d825916dd 0xcec1324a6184f2 0x17cc12d8259081e 0x1954505829296df) (w 0x3f4438886f03ce 0x21ac5bb854d0af2 0xf4c23285130a2a 0x104c2078b4d08ea)) (q (w 0x211c2e485c30b82 0x1fe4151882f052e 0xb043e58a61054a 0x6c42838b6f04f6) (w 0x12b457e81bc96eb 0x21cc20c82e103be 0x242c3a486f50526 0x4c07e81230d8e)))) (q (q (q (w 0x17ac1e983d510d6 0x171c2e088670bca 0x21845424afd8b92 0xa4c0f3887310de) (w 0x219c09186c71216 0x1a92542c5c90b82 0xd3c33088610d16 0x21ac30484290bea)) (q (w 0x103454280f301fa 0x211c43384e715fa 0x2dbc13d8199052e 0x218c02a8443066a) (w 0xa8c4178b75065e 0x141c53082a50ff2 0x54a330c7cb0362 0x57c23487cf02fa))) (q (q (w 0x3cc07e870310d6 0x17d20a9c3d70f96 0x21bc302886109c6 0x242c14981e710e6) (w 0x10340a981230d8e 0x154330826507ae 0xcec19a88630886 0x2dbc13d8b75065e)) (q (w 0xa9441787f90332 0x141c53082970546 0x17242e088670f96 0x8220a9c1b1108e) (w 0xd144df415f920a 0x17242e385c103ce 0x165c2cc82aa82fb 0x2d0c33e41b190ce))))) (q (q (q (q (w 0x1c9430286891222 0x2a0c1ac84ad10e6 0x17142e083bf0a7e 0x141e43583450b8e) (w 0x18fc206842f088a 0xc642fb8871092e 0x1986431815310da 0x21c420a84370a0d)) (q (w 0x54c43683190bee 0xa94082470390c6 0xcfc34480051336 0x10340bf839f0976) (w 0x182422284230852 0x26fe31d88728f9f 0x19843e7886b0e06 0x21c43e5886f069e))) (q (q (w 0x19860a9886d0bee 0x17dc4388129139d 0xc1a381c15310da 0x15142df87cf96b6) (w 0x15e414d8199077e 0x19bc33588470582 0x219c38182ab0c7a 0x54c43685f710e2)) (q (w 0x11443fc840310c6 0x2bf614f8162950b 0x21b42fb870710e1 0x16743354b4382a6) (w 0x2a141c4863f16df 0x21c42018b430e06 0x1c0e0a9886d0bee 0x1354542c6bf0ecd)))) (q (q (q (w 0x1540cc844306be 0x1554152882f0ff2 0xefc30386250c52 0x123e221848e96eb) (w 0x11d42a2870716e9 0x218c3308703081a 0x54c43685f710e2 0x21f442346618632)) (q (w 0x18a2381c5c90b82 0x28ac4234b758d12 0x1c2c485870310de 0x1c0e14f85c9060a) (w 0x19b25bbc6670c51 0x15c42b485f504c2 0x1814344867f0c52 0x2dee31e82e110e6))) (q (q (w 0x179c316866704ed 0x2df61518b650aba 0x28ac5b88ad310dd 0xa94182870b1216) (w 0x2dec38182990ff2 0x2df441785c90326 0x12841558815108e 0x1134195840d092e)) (q (w 0x17dc43888670cc2 0x2a72330c15310da 0x242c37a887305c2 0x48c43786c71686) (w 0x172407e829d02fa 0x644222886b085e 0xaac31e84a1102a 0x219c5098411093a)))))) (q (q (q (q (q (w 0x54c43685f710e2 0x1fe4226886300aa 0x211c330840f08a2 0x261c3a94a9d96e2) (w 0xb04437834507ea 0x171c2fa827709d2 0x1114435844d10c6 0x18f425088150322)) (q (w 0x284c208849d0556 0x2dc42fb887110ce 0x21b454e882f0546 0x11443fc829b02a6) (w 0x2b4e4238661081e 0x2ac626a8ab10b7d 0x189c29b83bf0b12 0xe1c0ea8a7f0cce))) (q (q (w 0x1f2c569825b04b2 0x11344318475085e 0x219c509849d0556 0x103c22887f90322) (w 0x198420884a1102a 0xa8c5b885f710e2 0x54c4368a9d105e 0x7540e782648cc3)) (q (w 0x17941fb8b76953b 0x157c1a6853495a7 0x18a43138569089a 0x1f2c0d687070cd6) (w 0x2d0e43685f710e2 0x82c37586cf16f1 0x218c14f854900aa 0x114422681930ff2)))) (q (q (q (w 0x28e25bbc413085e 0x10dc1df872b0f1e 0x218c2af87790566 0xaac2c4832b09f2) (w 0x99429b81ad1686 0xc641fc80330c56 0x2a744178ad316ee 0x9dc0df82dd102a)) (q (w 0x17bc2e2886704f2 0xf5c1ea85eb0bca 0x19842f983d310d6 0x54c43685f710e2) (w 0x82c53981229473 0x19fc2b4866a95a7 0x1c0c17088730d12 0x2d0e433832b0556))) (q (q (w 0x2de62a4805515a5 0x10e45a18b7b90c6 0x20540c781c901fa 0x2ddc2fb887105ba) (w 0x21ac1ea85eb0bca 0x1fe4423829707a6 0x72416e8815054a 0x20bc2fb88710cc2)) (q (w 0x54c4368a390546 0x287448283069687 0x218c2a9886f16ef 0x10e429b8ad300aa) (w 0x2d0c1fb86670c4a 0xb7440a81c9031e 0x17dc43885e50582 0x3f4151882f052e))))) (q (q (q (q (w 0x19841e9886b108e 0x21b451c82a50ff2 0x15a433643f782a6 0xb8443986890cfe) (w 0x104a381c1990e06 0x1c0c155849d0656 0x17ac2f28867089a 0x17dc438866107aa)) (q (w 0xa943fc82a3105e 0xfdc0a9886d1472 0xa5c0cc843916f6 0x211c07e82a3105e) (w 0xa943fc83d310d6 0xfdc13d81bf1472 0x54c43686610be6 0x9e42f3862682a7))) (q (q (w 0xfde15181d70ab2 0x16f417480931605 0x8241e884d50b7e 0x1e2c1f2831b1456) (w 0x2574376872d0ed2 0x1e143c189110a0e 0x5f4290810101e2 0x217c432886b068a)) (q (w 0x17242e285c10f92 0xefc29b85f910e2 0xa642ab8863087a 0x21b42a6886f03ce) (w 0x24e0a988690bf6 0x112c0bec7070c51 0xa942fc88710126 0x211c0a9886916e2)))) (q (q (q (w 0xf96344867e8127 0xb8443980f10b46 0x2afc5b885078f7e 0x24c3fc8199053e) (w 0x21b429b855710c6 0x21a42fc88710bf6 0x141c55f409382a6 0x141e2a0829f0332)) (q (w 0x25043ce872d0f05 0x168c256884710d6 0x1a2433f86810eb2 0x17e4438887301e2) (w 0xc12330c5fb10da 0x218a381ca2b121a 0x181417085070cc2 0x17242a088730e06))) (q (q (w 0x17e4438829f0332 0x2ada396c15310d2 0x170407e899f07d2 0x108459743e98332) (w 0x12b41f4886b10ee 0x3c434486250d02 0xa7c04981fb10e6 0x17e443885fb10da)) (q (w 0x54c4348607108e 0x1c2c485887c87d3 0x170455f830510c6 0x21a414f81990b92) (w 0x1e76396886f02a6 0x21bc3ce82e107d1 0xfa63fc88470e5a 0x189a28bc39f0a2d))))))) (q (q (q (q (q (q (w 0x1e76152872d96e2 0x21c404983e90e0e 0x24e0a988690bf2 0x29fc13c866512ad) (w 0xa8c0eb855907ee 0x21c44368093105e 0x54c43485f90bf6 0x9645a385128127)) (q (w 0x2d604985f1016a 0x139c28984070a15 0x21a406e80ef04ca 0x75c38388710bf2) (w 0x64408f41538126 0x54e0a9872c87d3 0x2506302863b0be9 0x2556433849712a9))) (q (q (w 0x1920a9c2a302a5 0x83c108844d013e 0x255e2f181b90c56 0x9641fd894110e5) (w 0x9944ab85f710e2 0x39c07780dd153a 0x17ec43482a30126 0xa8c285815310da)) (q (w 0xc1c08a835c82a7 0x1d2438a87290836 0x16fc3c587970f1e 0x11144358345077e) (w 0x63c5b8817d085e 0x96413a82c10b12 0x20543fc8a9d04ca 0x3b407380dd01de)))) (q (q (q (w 0x17ec43888690546 0x21bc43688630bee 0x14dc2aa85590aba 0x24c2e385c102a6) (w 0x6c452582aa822b 0x54e433863f0c7a 0x18920bec8e311f5 0x26f24abc70716e2)) (q (w 0x21b44cfc4e703a6 0x10bc4ab88710bee 0x10fc434844310c6 0x20bc14e884692af) (w 0x74c2894a39822a 0x21a4436840709ce 0x292e04985f90bee 0xffc55bca6710d1))) (q (q (w 0x10641a68753089a 0x21bc25684eb0a62 0xb840ef81e70d02 0x17043e582910526) (w 0x24c06085c90b8e 0x3f44ab8115105e 0x2c0e5b8862510d6 0x154431844d156d)) (q (w 0x2c0c38086cf0242 0x21cc31d86890c4a 0x20bc04980c101fa 0x21ac5b88957022a) (w 0x106455a811e956f 0x2ade55b8846956b 0x21b4437888d0d99 0xefc283854b14aa))))) (q (q (q (q (w 0x21a443181990bf6 0x30431284450892 0x20bc5b88a390126 0x28e455b8707022a) (w 0x1544cc4ab792ae 0xcbc4a488630e1e 0x205428982d3031e 0x18ac13880ed09ce)) (q (w 0x292c434886d1472 0x2adc43885f90bee 0x20bc04980c116e2 0xcf24abc957022a) (w 0x14441d0870713a6 0xa9427381d30a26 0x17e42fd887110da 0x255c3fc800710d2))) (q (q (w 0x24c4ab87f901ce 0x19cc31e895492af 0x72443649998cda 0x113446f88630f3e) (w 0x9bc31483fb080e 0x45441780c104e6 0x39c3fc8b7104b2 0x29e443143fb8126)) (q (w 0x24c060842f089a 0x1e7a46fc115105e 0x45441780930182 0x242c4888ae68f3f) (w 0x1b8c4398a091497 0x218c2a9886f143a 0x63c46f88470f3e 0x14dc2e485c5053e)))) (q (q (q (w 0x1fe45b880ed102a 0x20bc0e4809301ce 0x14a40d8479f822a 0x21b427381d302a6) (w 0x2dc41fd89990f3e 0x273a0a9c95704b2 0x2ac21fdc33d137e 0x121c1df843d0326)) (q (w 0xfec28a85790f3f 0x14dc00382dd102a 0x155c43181d309ce 0x54c43485fb10da) (w 0x141c3fc43fb92ae 0xfec13a82a50c32 0x15342ab886f10c6 0x17ec436825903a6))) (q (q (w 0x454417815310d2 0x21aa0a9c70712ae 0x10bc21d80f312e6 0x1c3c32f8125023a) (w 0xb4c14f818f1292 0x2dc407688150182 0x24c07387f900aa 0x45441785f910d2)) (q (w 0x15342ab834f10c6 0x54c43885f710da 0x9920a9c9570f96 0x24c1fdc0dd01de) (w 0x354132450782a6 0x237e0a9809301c6 0x225438182e10cc1 0x10fc0c88847059e)))))) (q (q (q (q (q (w 0x138c43785411472 0x2dc408a882f0b92 0x2b9440a88df0ff2 0x17ec436809302a6) (w 0x2d2330c50710d2 0x218c2fa855704d6 0x67407b88eb08ca 0x54c572881516e2)) (q (w 0x19842fd886d0126 0x21a42fc88710c7e 0x454417829f0a0e 0x6c405ac8df0ff2) (w 0x17ec43685f910e2 0x2772135c50710d2 0x23ac2528863073e 0x20bc0ce829f01ee))) (q (q (w 0x205446f87f9022a 0x21c4049815315ca 0x21a42fd886d0bf2 0x2d413586610a0e) (w 0x218c21988e88127 0x2d61e583e10126 0x63c1f7893b023d 0x4564da83ea81ef)) (q (w 0x9242d7415389ea 0x9ae4928700833b 0x2122283c8f70e95 0x18f433646618c12) (w 0x126c25181b10556 0x18fc0d8484990ce 0x19ce424866f0ce6 0x254a424c77d0a39)))) (q (q (q (w 0x146c51848958332 0x110c02a85bd0412 0x1534431886f077e 0x23dc1f748df8aae) (w 0x254e21e84d491d7 0x28b24abc0f10cd9 0x19cc4d4886d0392 0x1e7c2df88150f1a)) (q (w 0x255c2bc83bf0a96 0x8143bb83f4936b 0xd0c0ef83cb0ff2 0x14ac296886b08a6) (w 0x181c2a988770c4a 0x15ac0e48b5510de 0x211c14c80930ad2 0x3c433747778a8e))) (q (q (w 0x21b43bb859d0746 0x1dde4ab89b510c6 0x13c43bb46738ce6 0x2ab43ce87f88eef) (w 0x155c330886b0796 0x23dc3bb886d0f3b 0x24c0f483070e1a 0x26d443188470532)) (q (w 0x19ce33988150326 0x299a3bbc2a513a5 0x3f40658aad1276 0x21ac1e587770ff2) (w 0x1dde14c80930cc2 0x1a3e303844d0d1d 0x1fe443bc2a51235 0x16fc3cb86ed15fa))))) (q (q (q (q (w 0x181c3478863077e 0x151c0e48b5510de 0x19ba49dc2990126 0x6c44abc63f092e) (w 0x26642bc893b10da 0x19ce423867310d2 0x1fe440a845116b1 0x22424ccc1990326)) (q (w 0x236c06088630886 0x218a448c299081a 0x1fe4448844d15a2 0xc1c38886df0282) (w 0x19a40d883d51332 0x50616082990af2 0x19cc0a081290cd5 0x9b428541b1908e))) (q (q (w 0x142e28785110806 0xa9410281bf14c1 0x1fe40f3845101ce 0x14dc2a688df10de) (w 0x29dc39486df0a16 0x64c183870f0e22 0x12844aa881509ca 0xa643e581410362)) (q (w 0x50633982c1108e 0x50443685891275 0x16242dc4141908e 0x218c2a987768363) (w 0x16245aa879f10de 0x24c2a382dd102a 0x21a433988470532 0x24c3ce450b8282)))) (q (q (q (w 0x1dde1df89528cd3 0x23dc3b4866910c6 0x64c183870d0e26 0xa6416e8815090e) (w 0x21a433982c1108e 0x506285886d0282 0x142e1df854b0b79 0x19f2334cb711229)) (q (w 0x15743344673895a 0xc12334c141105e 0xb84269879d92f6 0x224633e867f095a) (w 0x189a46fc8490b79 0x19f249dc6070aaa 0x168c25688730252 0xd141e588df1502))) (q (q (w 0x21a4435831d0bfe 0x14fc1df891b0896 0x18a4217866910c6 0x24542ac886d09b2) (w 0x20bc151893b10de 0x250c2df49538282 0x1d9c38a86df0606 0x12b417084d30eda)) (q (w 0x21cc094867d0cfe 0x21bc29f83bf0b46 0x10bc33488631276 0x50441782a30c52) (w 0x250e4a987f90332 0x1a0433585690339 0x11d443981290cfa 0x1da426984d5095a)))))))) (q (q (q (q (q (q (q (w 0x6644a185bd0f2a 0x18a421789530ff2 0x24ec437853f077e 0x218c0a0882f0546) (w 0x24520a0cb710cd2 0xcc19e419d8aba 0x143c28889cf0cd3 0x29a24a1c5e30bc2)) (q (w 0x13f24a9c5dd0b9e 0xf1404b49558bb2 0x39619880e4812f 0x102a4ccc4970819) (w 0x3cc09949b587a6 0x15ee2bd8586937f 0x1c922c3ca8506b1 0x1c961ac851d1222))) (q (q (w 0xfaa4eec3cb082d 0xb7413b496592ca 0x75c4b085109413 0x1ec358806e92c3) (w 0x2aa4334850e9473 0xd44224834e8cd3 0x2ac64bd84d294f3 0x108c0bf80b10209)) (q (w 0x1c1c0a04ab78852 0x1c1e1df84d28283 0x144c28885990679 0x6fc13d433d89ce) (w 0x2b9e16882fe95cb 0x276a581c31909e9 0x1fe42288b4381ce 0x9d25a3c2970536)))) (q (q (q (w 0x3b4132825905be 0x5044ed80dd01de 0x4ca4edc1bf0632 0xa945354b598306) (w 0x2dfe2c2886c96f7 0x123420680e11029 0x1245ac4b8188ea 0x106c1ae84d501e6)) (q (w 0x1ecc3a487290ed2 0x2d6632987a90f5e 0x1dca3a6c74d082d 0xefc0a088710126) (w 0x193c4b384ca9707 0x14fc1a2835c970b 0x2e1c43d85bc970f 0x1de21e1c0530786))) (q (q (w 0xefc47287ab0ed2 0x11d42054b898b0a 0x247427a86590632 0x12b438387631352) (w 0x2e24434893d07a6 0xd3c436858509b2 0x1f2c2ae855910c6 0x14dc0a088710126)) (q (w 0x15743154b8b90de 0x15143b94b8d8892 0x16344384b8f8b0a 0x23ac3b14b918282) (w 0x2c6c08c8b2491d7 0x2c6e2c2831d0a8a 0x14ca592cb2906bd 0x3ac1324b298aaa))))) (q (q (q (q (w 0xbc1084b9381b6 0x11343154b95804e 0xcc41eb8264972f 0x20545c98413081a) (w 0x19425c9c475091a 0x2e5a5ccc57d0c62 0x3ec20c4b9b8aba 0x15042d485bc81f7)) (q (w 0x2e7e24283ec973b 0x2e8627a85d30c9d 0x1d0c3a088ff0f5e 0xf84049848511d2) (w 0x15141a9858509e2 0x1cc432c48e9863a 0x2e8e2ac86268e63 0x2d25d2c5850b7d))) (q (q (w 0x174c27a40b5890a 0x12c4257898e974f 0x1d363a684ca9753 0x28c42d480531752) (w 0x1d2a518c345077e 0x24442914bab923a 0x12fc4c3872e975b 0x104c18c8a8306b2)) (q (w 0x12341e4881501c2 0xb441df84371702 0x150c0a0887108a2 0x11d44238299068a) (w 0x261c2428868930f 0x28c24c3c14110e2 0x148446f87830e56 0xd142a185d30baa)))) (q (q (q (w 0x26123c1c3bf086e 0x194c5ac87a90bb2 0x1cc42c5857d0f06 0x1f2442f8865077e) (w 0xb4421b86030126 0x79c2a18345130e 0x1e0e0a08871108e 0x3fc18f831b12bd)) (q (w 0x106c1e8852107d6 0x1ebc3a489110e82 0x10dc1a286030f52 0x66c18340ff8796) (w 0xba418d898f063f 0x23dc5b38a2b07d6 0x1e143bf871512ba 0x174c31886330a42))) (q (q (w 0xf2c07f865313ea 0xb443c1845110d2 0xd1414c8987086e 0x217c43281e70a86) (w 0x50443880930f92 0x18aa1e8c8470c06 0x149a3c1c6070a9a 0x2ce42288007035a)) (q (w 0x153427187830a62 0xf2c474495f8c0e 0x10bc228886911d3 0x2616436814110e2) (w 0x10dc0a088e910e1 0x104c4d48b0291d3 0x16fc2e984750f1a 0xb445c180e70e62)))))) (q (q (q (q (q (w 0x23a44348585077e 0x15240a088710126 0xd344af898510da 0xd4c0fd87cb082a) (w 0x2e021e8c3d110de 0x23a6242886907a6 0x1a840998b531531 0x2e740c1819b0092)) (q (w 0xc1c5b382090036 0x242c38a86ed0dbe 0x18043d487b50f62 0x263a4afc29903ce) (w 0xc1c5b382e90336 0x14c4c7498785fe 0xa4c471820902e2 0x242c4888a77051e))) (q (q (w 0x18cc4c3870b0e1e 0x257c4fa86530ba6 0xb44398857d0b16 0x1f2442f88650532) (w 0x21c447485370126 0x21bc0f386010282 0x18ac1df88470a9a 0xf4443586090896)) (q (w 0x504168887092bf 0xefc2c287309463 0x28c443685370126 0x50443888e912be) (w 0x21ac304844b0c56 0xfaa1e8c7f907a2 0x1c544c3495f91ee 0x1e5c23c84890c62)))) (q (q (q (w 0x2a0e2df87310ee6 0xf463fc82a507a1 0x11e454cc6330ca5 0x2e0e2f2840e96b3) (w 0x1cb615385590e59 0x114443580b510d1 0x2d60a088710896 0x9e25d7c5550c55)) (q (w 0x2e042f983d7153a 0x1214434845101ce 0x21c40498b910cb2 0x2d25c0c2a70282) (w 0x2e0205ac6290e5a 0x1cb60a0887105a2 0x1cb205ac2a70169 0x20bc3868bb1923a))) (q (q (w 0x18aa5d9c7f907a2 0x15645bf4bb58ab2 0x14aa5bfc14110e2 0x21bc22584e3069a) (w 0x14fc43685a30c56 0x2a0c5c785bb0a6e 0x1f2c3e4885f10ca 0xb441a988470126)) (q (w 0x2ede1df814110e2 0x25d421787ab10d1 0x2ee60a088710c56 0x13d427b89db10d1) (w 0x21bc43684d911ca 0x14dc30e85550ab2 0xc6c5d44bbb8126 0x2edc26583eb0c62))))) (q (q (q (q (w 0x66c43584850796 0x2ee4217844b10d2 0xba45dd862b12ea 0x2d41df8b9105fe) (w 0x1d0415986df0ed2 0x21943d787b10f66 0x211c04987c910be 0xb44439860506a6)) (q (w 0x1cb40a08871054e 0x13d45618358816b 0x20bc5d980b48e5b 0x1cc205ac7f907a2) (w 0x21c429d809311d2 0xb4422583bf0282 0x2a72474c14110e2 0x11445a380e7138e))) (q (q (w 0x1cb418c831d10d2 0x23a44358437068a 0x211c0498b7f077e 0x21a2474c53b09b2) (w 0x21cc18e860512d6 0x24c21b83450e5a 0x271e1df853b09b2 0x21ac54ec60914c9)) (q (w 0x2a3a4e3c86d138e 0x16144e34ac38e92 0x504438886d11d2 0x2ec43a548e9854e) (w 0xa0c07f8b808e97 0x14fc168874b151e 0x24c3e48865090a 0x211c300814110e2)))) (q (q (q (w 0x1d2e4358345086e 0x21a42288b711769 0x2a7447482a70e96 0x1d2e15388e90ab2) (w 0x155430382a714c9 0x18aa474c74b10de 0x2c624c2c607130a 0x163428986590632)) (q (w 0x12141e582d103ae 0x1e0c271845110d2 0x23a44358437130a 0x24c3a5886f0aaa) (w 0x2d4153814110e2 0x2d63fc83d1105e 0x2dea1e8c6091719 0x2d4431855d16e2))) (q (q (w 0x11e432c474b8ff2 0xacc38a87af130e 0x247437248e98ef6 0x12424282090cb2) (w 0xc644ed836910d2 0x16941a188e909ea 0x218c229851f0a42 0xeec26c81e7016a)) (q (w 0xa941688a83077a 0x20bc14c87f91446 0x50443888470e96 0x219442f87c90126) (w 0xc1c263865891d3 0x1e143bf8715123a 0x21bc1688a8311d2 0x14dc2ab855310da))))))) (q (q (q (q (q (q (w 0x24c3e4885f10ca 0x211c14c80b510c6 0x504438874b105e 0x2d443187f916f6) (w 0x1614438474b8c0a 0x2dea3a5c74b0282 0x1d2c436877f8aae 0x18143fc80b510c6)) (q (w 0x23a62a98b7a8e97 0x18143a5860110de 0x211c3fc80b510c6 0xb4450d40b590e6) (w 0x211c05a829d0126 0x21b40a088710b0a 0x1c4444a474b8aae 0x175c0cc8702930b))) (q (q (w 0x211c05a829d0e96 0x13c1c7898e938f 0x13d42df86310c66 0x23fc36f874b0412) (w 0x1f2442f88650dd2 0x14dc05a829d0126 0x504438858503ce 0xba42ab886d09b2)) (q (w 0x1d2e42389c705d6 0x1c7c104834714a5 0x3f447d8691009e 0x79c300829d01ea) (w 0x9ec060811c93b7 0x1a8416082f9009e 0x9342eb8b530ca2 0x1bfc3d889db0526)))) (q (q (q (w 0x271c17482eb0e96 0x6fc0e581c30d76 0x21b42c284d91446 0x217c43283530aae) (w 0x50443880930f92 0x180429b80b5053a 0xc1a3a5c84703ce 0x2d451889c78332)) (q (w 0x1541048a770e1e 0x14dc0f3874b10c6 0x1d2e05a8847053a 0x22524edcb530525) (w 0x28c605a8a770e1e 0x218c51881c915f9 0x153443680b50aa6 0x48a518c74b10de))) (q (q (w 0x294e1ff86ed1612 0x6641df85bf0f2e 0x299602a829d0886 0x21ee2df887b06bd) (w 0x28c2529c29d14a5 0x218c436858514ca 0x1d2c43785530a9a 0x211c0a088710a6e)) (q (w 0x334348474b816a 0x1a840908a31818a 0x8240d381950512 0xa741ff86ed14a6) (w 0x5120d3c2eb05d2 0x1fc1f7845b0922 0xd0c5974145879e 0x72c56a886d06b6))))) (q (q (q (q (w 0x1ba457e81450d22 0x28c409086c70d9a 0x784144828510de 0x504438809303ce) (w 0xf841a9829d03f6 0x1d1c397887305d6 0x211c05a8055034e 0x1b4c432885f0f92)) (q (w 0xa740cc8a54828b 0xf9a0e5c0b5108e 0x2d4423829d0216 0x42c0cc81228217) (w 0x82437586cf0396 0x1cbc3a5829d028a 0x2d402a81a70eda 0x219442f87c9108e))) (q (q (w 0x42c59386a08217 0xba417581a70eda 0x21c43e4885f10ca 0x2d402a88470282) (w 0x82427682948217 0x2d40858abe828b 0x3041268ae48217 0x4841488afd0582)) (q (w 0xffc4ae86ed05fe 0x69e02a829d0e2a 0x168c43685850b71 0x21bc298853309c6) (w 0x69c0ef81e70f2e 0x21ac1a680fd028a 0xd4c0a088710f96 0x1d2c02a88730c0a)))) (q (q (q (w 0x51605a8847053a 0x103c32f80c10249 0x123c44a83190e1e 0x69e1e984450332) (w 0x154423829d028a 0x5160858869016a 0x51430181a710d5 0x2d402a8847053a)) (q (w 0x2992085c10b10d2 0x2d40a088710b1a 0x2d422188470216 0x118c25d410b8a96) (w 0x69e2ee841a828b 0x61c0e5cb530d41 0x1bb41c9830515d6 0x151c2dc87970e2a))) (q (q (w 0x138c2d1886d0b0a 0x78c43785310a66 0x1bd414a81df03ce 0x21c43e4885f10ca) (w 0x180c3a5829d0282 0x181442380b501fa 0x1c2c44a418790e6 0x61e05a81871216)) (q (w 0xa1621f8485099d 0x16142a384d709e9 0xcbc12d886d0bea 0x12dc20781050632) (w 0x272c4b98ab70cee 0x504438809307a6 0x2d408484490c4a 0xf241f543938c12)))))) (q (q (q (q (q (w 0x12b41b384230632 0x12143d582850776 0x1da41c98869087e 0x1c3438988f71352) (w 0x21c40498199060a 0x1124423829d0282 0x1d2c05a810b10c6 0x61e0c3886b0c12)) (q (w 0x21ca1c9c1990509 0x151c5d04187830e 0xc64197886d0b0a 0x24c206840f08ea) (w 0xf4c1fa886a87cf 0x116e05a88470792 0x172c515887d10dd 0x1234169865313ea))) (q (q (w 0x116c1f380ed102a 0x242c3a489a9123a 0x664182870b0e1a 0x5044388093089a) (w 0x218c05a8847053a 0xf9e0c383430216 0x23dc2808a9710d5 0x121444a870d0e26)) (q (w 0x21c40498199087e 0x2d4423829d0282 0x21a43e581870f26 0x27c4436445b87ce) (w 0x2c8a247c5790b0a 0x504438845b0792 0x1c3447b83e710d2 0x254a22dc0b5112a)))) (q (q (q (w 0x150410444ed853a 0xdbc437804903ce 0xfac43583190696 0x116c06684ed07ea) (w 0x1da459387ab0776 0x242c3a488f714ee 0x1c2c386870f0e26 0x21940cc8485112a)) (q (w 0x504438809310be 0x1d2c05a8847053a 0x61c1a1810b10c6 0x2d421f83e710d2) (w 0xfd222dc3e710d2 0x11243a4886b0796 0x211c44a845b0e16 0xd0c0858863016a))) (q (q (w 0x61e1f38869030e 0x28c40258a751645 0xa742ee825116a6 0x11741f543e7887e) (w 0x15f42da871b15ea 0x1c5c1de8b4b0b0a 0x247447b86a10d3a 0xe4c37f86e90df6)) (q (w 0x1214380876909aa 0x1da45938199087e 0x1f2442f88650e02 0xa740a088710126) (w 0x211c0c382eb05d2 0x2af222dc0b50216 0x21ac224834b08fe 0x150407980fd10de))))) (q (q (q (q (w 0x1db41ff8a530246 0x504438804f164e 0x10fc0cc8605053a 0x218c423818710e6) (w 0x140605a874b0216 0x1482299c34b08fd 0x150426f8a530f0a 0xa24518853310de)) (q (w 0x217c091812501e6 0x2d4423829d0f92 0xc9a2bec4490c0a 0x2d2c1f580cd0b0a) (w 0x12cc1de845d159a 0x24743b2839309aa 0x664364865f11ee 0x11763af8485087e))) (q (q (w 0x16d614e8b131461 0x14cc437854115b9 0x2a9c07982891222 0x12c2da8a67015e) (w 0x189422e857d0092 0x24c43583470892 0x121421f8605053a 0x1a841f3871708b6)) (q (w 0x42c43188730332 0x50443880b50e96 0x140434e872310be 0x211c0c382eb05d2) (w 0x2a5a057c7c910ca 0xd245188a8f0a0e 0x3f414981e703c2 0x10fc04980af053a)))) (q (q (q (w 0x1a841f3845b090a 0x21c405a810b0332 0x1a74391885f0282 0x61c17582e90a02) (w 0x2be3e48865108e 0xeec18c89650f55 0x48c024836d06d6 0x21bc224834b08ba)) (q (w 0x180c300828b10d6 0x1a7438b80af0b9e 0x10fc24285010d42 0x24c3e4885f10ca) (w 0xba414e814110e2 0x211c0c3819905d6 0x2d43a5810b10c6 0xf5419582aa815f))) (q (q (w 0x3b42b0840d0826 0x11e424488150e36 0x217c4328475091a 0xb445a4428b90ce) (w 0x24c197886d0b0a 0x1614287886c87cf 0xf9c1688b490af2 0x2d221f3c5ef0126)) (q (w 0x2054247845b85a6 0x24c13880ed07f6 0x96412d826487f7 0x6fc511886e88bb) (w 0x11742fa827b09d2 0xb4c40a84990556 0x21842c28b490582 0xcbc198832b10da))))))))) (q (q (q (q (q (q (q (q (w 0xfec1f3840d081e 0x504438809310ce 0x11343158199053a 0x42c43180af10d2) (w 0x21cc302874b016a 0x10e452943e7908e 0xd0c2a383f50ea6 0xf4c3d0886d10d6)) (q (w 0x1034031832f0792 0x3b4047804f0826 0xa2c40a80070d42 0xf9c23a848d1726) (w 0x6640578869089a 0x218c0c382e905d6 0x1f24432874b0216 0x211c0a0887110ce))) (q (q (w 0x2be0fd80b50212 0x1b7414985db0a41 0x18043a9874f12ba 0xa4c5ab85208217) (w 0x42c20d85dd0bb2 0x180407e843b068a 0x9ae1358292830f 0x482145c17f0209)) (q (w 0x78448043e783fa 0x1b7c36641e183c6 0xfee0cb81230b7e 0x1b32247c9930de9) (w 0x270c591450191fe 0x141e48e88f7090a 0x18cc34c875b0965 0x2d2432983910c62)))) (q (q (q (w 0x1214142818909aa 0x197c386891d087e 0xc1c38987690e1e 0x2dc452041898332) (w 0x10540c48869088a 0x2d4057882f05a2 0x24c0a08871108e 0x2e2a142c86510be)) (q (w 0x2dfc5a48a830986 0x111414285370aaa 0x219420a818910d2 0x211c04987c910be) (w 0x2bc41782d116e2 0x50443880b50332 0x3f421c81228313 0x1c3c32f818910d6))) (q (q (w 0x2d44238199060e 0x6260a0887105a2 0x218a142c9c70169 0x2dfc2ae8a83077e) (w 0x1f2442f88650a6e 0x211c0a088710126 0x20ba1c8c0af105e 0xe4430280af1482)) (q (w 0x1bd412980d28723 0x1cd44c786c305d2 0x1354257848d0912 0x6645cc83bf0e0e) (w 0x2384028804d023e 0x1134435886301fa 0xf841c8842f088a 0x24c3e4885f10ca))))) (q (q (q (q (w 0x1d244858189108e 0x197c386891d0e16 0xa1438987690e1e 0x50443880b50332) (w 0xbac1ab8930809b 0xa4404a83eb05d2 0x33408685cb0baa 0x141c32989f509aa)) (q (w 0x134434843f090a 0x23dc48e87690332 0x1c2c38687131216 0x21c40498865050a) (w 0x2bc05a88470282 0x1114206404d8312 0x134439409387a6 0x1360a0887105a2))) (q (q (w 0x132057c4450c55 0x13642380b50536 0x23dc1f585d50cad 0x176c28f40b5923a) (w 0x1942069ca2b03ce 0x91c550410d974e 0x4c20a0c4e3145e 0xc920c4c13502ea)) (q (w 0x2a62142c68d0e32 0xf9c14943918902 0x23f21f3c0f504a6 0x1e1c18980430c1a) (w 0xb241574481870a 0x147e0e989a48593 0x6f612082450379 0x90602a84430249)))) (q (q (q (w 0x2a7a2bec9650995 0x27c10845b5903e 0x282c329409f841e 0x19de12782c71456) (w 0x90234ec5f91451 0x852120c199053e 0x201a361c55d00c2 0x1b1e30488550536)) (q (w 0x1bae1dc83b70cf9 0x133a397c9d903f1 0x14e427b474b91d6 0x17dc2c2875f89b2) (w 0x1f2e34486268f93 0xc42423c29b10b9 0x217e206840b01ba 0x2152430c6a90f91))) (q (q (w 0xa5c14d86c7171a 0x1dd62fc87748d8f 0x204a431c4750cdd 0x21ae23a8487158a) (w 0x21f62f385e312c1 0x9d413b81cf1659 0x29fa475c81302ce 0x1e2459688fd83aa)) (q (w 0xb740b388eb04b2 0xb6415c48eb9026 0xfba480c64104ae 0x17e406584910e8a) (w 0x28e458b80968e8b 0x1ed437b82e50f8a 0x17e4168858d0cb2 0xb5c13b42e5890a)))))) (q (q (q (q (q (w 0x13412b88130f8b 0xe3c25884af05ca 0x1eac1c980c1019a 0x2c8c1f58b2715ae) (w 0x1d043b4830315ee 0x1ed43d787b30e2a 0x163416887450cb2 0x17e40cc83cb086a)) (q (w 0xb9614b829b090a 0x216a3a2c24b0429 0x1814313868905ca 0xa6c2ae8297108e) (w 0x168c2dd42e58d8e 0x254e54486868d8f 0xb945138b9b10a5 0x23f2172c2970536))) (q (q (w 0x9644d348fd81d2 0x73c0ea875c92c3 0x2ea24d2c96312cb 0x8840c9892d00d6) (w 0x1b0434880d10432 0x16ec11a8a3880d7 0xc0c0c984c10336 0x2a3c20b82810202)) (q (w 0xc84035871f0692 0x253c1f587c90042 0x1b7c3b48233045e 0x1c5437b87410566) (w 0x1ebc3d887b30e92 0xb4432c87a90f6a 0x1e4440480a70b0a 0x6fc0e781d503ae)))) (q (q (q (w 0xf2c3fd87b91002 0x1ae30184850bf2 0x85404d823b0495 0x1e4402f80350422) (w 0xc6413c825b04b2 0x15744a783eb0182 0x17e41e888070796 0x18d40264035890a)) (q (w 0xb442c6865880bf 0x1ac01a87410f5e 0x20342fc84850fee 0x2d944028689085e) (w 0xd4c3028b9b0c4e 0xf4417288070aba 0x7545824035852e 0x1ae53f8277039e))) (q (q (w 0x96c28980310f21 0x1ac13a851f0be2 0x121c3a5409b83ae 0xd440740a78326) (w 0x52c15f403585ca 0x8664b4864e8203 0x130632c85c30ca9 0x283407585ef0821)) (q (w 0x161459f87c881d7 0x3040df82788cab 0x27c125465989f6 0xa6c426420f841e) (w 0x1d2e1688b608d83 0x215c1df81990a8a 0xa6c42d492d8536 0x15144f787c8934f))))) (q (q (q (q (w 0x215c42c83bf0b0a 0x6fc01a86c10536 0x259c26049c383ae 0x644246896789aa) (w 0x1e342e98ab293b3 0x16142a285bf171e 0x215c505c3bf0bee 0x75c14d892d05ee)) (q (w 0x24b601a86c1037e 0x290612d80d904f1 0xa6c16b8b6b171d 0x25845964a538bee) (w 0x204c5208a5304fa 0xefc14d829713b2 0x2d43b14a538b0a 0x214c2fc84850f56))) (q (q (w 0x1e2418c833b0af2 0x96c12c85130a22 0x141c3b140b58be2 0x141e0cc85f90f56) (w 0x37420384090f11 0x304283885301de 0x294c42b80b504f2 0xa6c1df819905a2)) (q (w 0x269c496842f052e 0xd414b862b0d82 0x294a283c6890c0a 0xa6c16888570886) (w 0x269c01a86c11386 0x141c2aa85590d12 0x10341cf833e8a0f 0x1aa4260433f881e)))) (q (q (q (w 0xc6423a84f50d53 0x19423d5c40f081a 0x1264004405f80be 0xcec07584e5093e) (w 0x163426040eb941a 0x13543b1892d923a 0x29561df862b085e 0x2a4a532c4850e61)) (q (w 0x299253ac8f7123a 0x64c4b34a65877e 0x75418a4967891a 0x17cc13c4a93839e) (w 0x1eac54cc3d71526 0x12b42684a9d8bee 0x1ecc4038769127a 0x64c4b384c1086e))) (q (q (w 0x2a7407687f3091a 0x1eec14b8a65100a 0x13642c285f7077e 0x18ac2aa880b069e) (w 0x151414b82d10f76 0x2e3a54ec0350ffe 0x1ac16b804d0c6a 0x10bc4b387f301da)) (q (w 0x16145328805153a 0x1ffc1df85450bee 0x2a7614b82d1006a 0x3b40758b0704f1) (w 0x29043b985f9100a 0x203440182df0b1a 0x64c52a4a9f83ae 0x29562ac82d1091a))))))) (q (q (q (q (q (q (w 0xac3a2c8f50e89 0xe1c1a684210d0e 0x7c432188190b56 0x28541d0820f0b3e) (w 0x202c2718aa90a26 0x13431a8a9f0a7e 0x29543f98a4105ae 0x75c2ac809b176a)) (q (w 0xefc1688a9d1012 0x141c3dd87ff101a 0x181401a82970d12 0x121435488e48137) (w 0x2a7440445078bee 0xa5c302809b1746 0x19f40c084b891eb 0xefc4f74a158cfe))) (q (q (w 0x23962fd88e493df 0x2dba424c8490b6d 0x12e41be8389092e 0x168c33f867d0302) (w 0x17fc1a2884914ab 0x2394402899b100e 0x1814313853713de 0x18ec40484d9052e)) (q (w 0x20242c487ff077e 0x2e8c01a88f5101a 0x26c49d880b0c0a 0xacc59a48f5852e) (w 0x195e32b87af0e82 0x110c4ecc3bf13b1 0x2a7e06585b2953b 0x2d7a553c5a30ce5)))) (q (q (q (w 0x1624559c199077e 0x269e4d388f495ab 0x83256ec3df0be9 0xb74252420d8056) (w 0xe242b4866b0cda 0x19f412485af06fe 0x214a57ac63b0d02 0x2c9452d4b058536)) (q (w 0x1332583c31d077e 0x45c39484cd8eca 0xefc18e8b0706be 0x46c4d88a5a822f) (w 0x45e1df81170232 0x2c1408b829b10d5 0x14dc2228af5095a 0x1814314842f0c4e))) (q (q (w 0x215208bc63b052e 0x295446f41198536 0xd1454f8853077e 0x216447584d90bfe) (w 0x189c29b8ba30536 0x45c08c863b0c0a 0x269c36082971276 0x45e04d88f5006a)) (q (w 0x23d408dc29b10ad 0x181404d8ba3022e 0x43c5614117852e 0x17fc2d983450ee2) (w 0xa6c42c410f91ca 0x1b0408c8b05021e 0xb0416b805e821f 0x23d401a810e80bf))))) (q (q (q (q (w 0x10bc31385371276 0xa5c302809b0c52 0x1b02087c1170b0a 0x23d401a89c314a6) (w 0x18a4326842f1276 0x45c14b86050136 0xb4c4ec41198582 0x29fc07680ef0ede)) (q (w 0x1b044e1896112c6 0x23d401a810f0232 0x26c314842f1276 0x45c2c282970c0a) (w 0x174c2ea8152821f 0x2c142428b1b063a 0x11142c285f70d82 0x14dc47a8035021e))) (q (q (w 0x26c314842f0c4e 0x46c08b82970c0a 0xa5c302809b1746 0x17ec27d409b91ea) (w 0x200c14d8850821f 0x1f1c14d87ba822f 0x46e29d884a8233 0x7e2057c609015d)) (q (w 0x854289823b09c6 0x1c0138b950062 0xd7e2b4859e82a7 0x144c288840708c1) (w 0x75c1fb85e302a6 0x54e2ac856d1746 0xc5a1fbc09b108d 0x102c20680310162)))) (q (q (q (w 0x27c032821088c3 0x27e023834c80cb 0x16c41bf85690cd1 0x144a1a6c4e30a56) (w 0x16ce26b85d91252 0x23b2334c5970cd9 0xd8c213455b8ab6 0x11ac25d4363885a)) (q (w 0x14ec27b44278302 0xa7c4a444bb89b2 0x258447e875c8d83 0x23ae151884b82ce) (w 0x1d72476c70f0609 0x23d645d80130022 0x19a494c543030d 0x103c098809d065e))) (q (q (w 0x3f440780d7025e 0x233451385e501e6 0x2112033c6050c12 0x79c494409d83ce) (w 0x26a4581840a81af 0x25245a4870d08ea 0x63c2f285f70b0a 0xa8c0ee827a9253)) (q (w 0x179c3ae896301ba 0x7244ca49498c0a 0xa8c18388450e1e 0xa645bb4995852e) (w 0x258413a8845037e 0x289c2f38193132a 0x269e302860711ae 0x23d42cb88d31292)))))) (q (q (q (q (q (w 0x19bc33683a3092e 0x181441582cf0bc2 0x74c4d388d29293 0x18544b182750eba) (w 0x20ac16785e71292 0x140427b49498c0a 0x17dc2c8853d023e 0x10e40c8829d09b2)) (q (w 0x203c469884501fa 0x39c0df81d3039e 0x9dc13a875d0182 0x235c51385e712c6) (w 0x20ac30488cd0c0e 0x1406302894911b2 0x26f44f9850d06d5 0x2654452804911a6))) (q (q (w 0x3f421c80d7146a 0xa94422880f0326 0xa5c30c82a30c36 0x235c51385e30a02) (w 0x1e4c30488cd0c0e 0x181441582cf0fe2 0x252651d811e8a03 0x265632f870f138d)) (q (w 0x27624d3c191023e 0x211417288a50b1a 0x10e44d382e5853a 0x304073880f01fa) (w 0x42421c82e4934f 0x17dc35484fc85cb 0x75c46986a989b2 0x6fc302860711ae)))) (q (q (q (w 0x1794228840f0632 0x270e14c88449363 0xb94407848d1362 0xb3c4d385e704f2) (w 0x289c30488cd1056 0xfd2172c58d0c0a 0x1dc459f87490baa 0x229440783450976)) (q (w 0xc64207844d08a2 0x289c2f285f70d52 0x1824466860711ae 0x35c40743f58c0a) (w 0x113422884bb914a 0x1ea42ee86f88d53 0x150c08584c10836 0xcbc4528345086e))) (q (q (w 0x79c354840f00ce 0x75c0e988450eba 0x235c2f283f511a6 0x9e40df848d0c0e) (w 0x233441582cf134e 0x17f43028a270c12 0xb962c682e50bce 0x17942068b7d067d)) (q (w 0x11444a3880e8bbb 0x181430488cd144e 0x9e40eb85dc8df3 0x1be44a3880f01ce) (w 0x21cc0c981f7108a 0x179c17288d905b2 0xb3c30488cd144e 0xb9628086051056))))) (q (q (q (q (w 0x177616c841f10e5 0x14f42ee892911b1 0x22944de88d309b2 0x2114407819301ae) (w 0xa8c30d82a504da 0x140417282970c32 0x181c46b8a270bc6 0x20ac1678609119a)) (q (w 0xb8c33b42e58c0a 0x1b7458645018c6a 0xa4c08586ff0836 0xefc29f83588217) (w 0x3f421c83e88bbb 0xdb4051813087d3 0x19de07682e48147 0x19dc494c2a312a1))) (q (q (w 0xb04475467783ae 0x136429c85850f56 0x23642fb860711ae 0x1794226840d0942) (w 0x181433b88d305ca 0xfd62c883f492a3 0x254630289511149 0x25424d3c2a304f1)) (q (w 0xcfa4a8c2e501da 0x26c62f2845101c2 0x23ac16081990df1 0x73c3ae80db067e) (w 0xd4c4d8880f0bca 0x1814172867712a2 0x36c076892881b7 0x36e30282e510e6)))) (q (q (q (w 0x181406d82d711d5 0x17dc5aa40db85ca 0x1aa420684a111b2 0x235c51385e5053a) (w 0x211430488cd0c0e 0xb94076860501b6 0x11d41fa88d88cef 0x9dc20682c105ba)) (q (w 0x19dc40782a508a2 0x17942f388d301da 0xfd630281bf05ca 0x21cc12782990215) (w 0x1d74033827705ae 0x17f42f381d3054a 0x150c1a28a2703ce 0x36c422860711ae))) (q (q (w 0x103c19788a5086e 0x114417285e501c2 0xfd43028609119a 0xdac050806280cf) (w 0x22942ab832f06ce 0x203c14e80d70d52 0x235c51383f500ce 0x1e4c30488cd0c0e)) (q (w 0x181406d88450fe2 0xfd6152827880cf 0x179c33b880f01c2 0x19de033860505ca) (w 0x12ea37cc0d71149 0xa5c30c82a5137a 0x179c2f180ed04f2 0x233430388d7144e)))))))) (q (q (q (q (w 0x36c42282e50c12 0x181433b88d300ce 0x211414e86a880cf 0x103c228880f03aa) (w 0x289c2f28033005e 0x1824466860711ae 0x1be206dc0670c0a 0x2114207880f0662)) (q (w 0x24a414b861b054a 0x17942f380ef04f2 0x233430388d7144e 0x36c03386050c12) (w 0x36e0c4810680cf 0x46a083c95f0e4d 0x1d24488841b0506 0x19641f84189868a))) (q (q (w 0xc740c4873d0ee2 0x156446985fb09b2 0x289c2fe85e70a6e 0xa5c1e5860711ae) (w 0x233403388c50866 0x13ea141c6050c12 0x136429d81890ee2 0xb960df81d711a6)) (q (w 0x1cf40c4852711a5 0x9e406080e307e2 0x17f42f385e305ca 0xf2c30388d7144e) (w 0x23142198353052e 0x181430488cd00ce 0x21f446c41898506 0x23142fd85f911a6)))) (q (w 0x234a172c60500ce 0x62418c831d1516 0x178c141862d05ca 0x181414b8067118a) (w 0x8ec052824a8507 0x5e60eb81790d86 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(8,1053962173398220947),(9,1053962173398220963),(10,1134996176338190460),(13,10920940896786378440709),(22,66498742336053757865033852),(26,110512261234745),(29,10330573028833030774791),(38,1523770),(43,9740061028098951421956),(44,9740205143287027277828),(45,9740205152083120300036),(47,14020376762668884590700),(49,756688309946753156),(50,574464631308560197744541761668),(51,2023637),(53,6936804526965161885720),(56,11068532865973251973137),(61,14351918195407746891782),(63,1022564164152757960321387364371),(70,837765198806908986),(73,120960709206164),(75,262470492148165804433898455046),(77,140199075184697),(78,1144006671241502759),(79,14362935495),(81,38551993375948693484942756445301145736),(83,35062317153073605418131476),(87,127557778972856),(90,38552256992793901181590206057812508704),(92,10403119255),(95,8080475629690918437011),(105,59489240650539215899052608955766726697),(107,31133049917339089525612569),(109,534854781291724614308432330888),(114,7969952822025367265413),(117,70126147105814232777859205),(120,16980598869),(123,19275672138467955724196190385487396884),(125,846786653651262990050518097945),(127,4248449868620388285109948307944921761279426566),(128,75564874330933331311698067),(130,86871620378770),(131,99438428722307900170190916),(133,160630559239934251580816217814850313961494),(134,7708197100478817945883887129886780),(135,107598235323386772274577444),(138,107900909459610304393134148),(139,13892780089),(140,10201653305),(141,108203214751036998446268454),(148,17181942011),(150,65289853292827638014066824),(160,70126220964853071603892386),(161,1825580282690812405835944039596036),(162,139652943814814),(169,1153047412111507625),(171,13422731336),(175,11843278100471856021512),(177,10920801285197929938969),(179,103366442328211),(182,1585317652275126295),(188,8449550148594363080857),(190,3991974965117418967746239495816759563348213764),(194,703177749821822150881258446868),(195,257522661221276436268543426585),(196,74657405049814784928153657),(198,9298208420038216753177),(206,140753998782633),(209,70126220906306276448059542),(210,15237560108917600051250),(211,103367511405016790554009622),(213,140752992272585),(216,202317522337893),(222,8338788606713825362083),(229,1582191373794627758042918418432004),(240,12961311734122568021084135179107221508),(244,12483526717),(247,959370087072415901),(250,95668787273890),(251,135793645789216),(252,126455515504802),(262,59546385810566066260443269),(263,8560118008201522495652),(268,13614260143429065211996),(274,1477220814649892889),(288,1261048030589820948),(291,131402915176610),(306,837758600931737658),(309,103065279805980351656149014),(321,9113664442851031326777),(322,1703910595355922394415119149875204),(325,122605748281490),(341,8634058124478226317370),(345,3449189),(346,855787295844155546),(349,8523395679932774949014),(356,94905178124557991190700058),(374,163284725334096),(375,93696104717478324525588505),(391,84628312650745602659000340),(392,887298196832829572),(393,109412279795844),(394,950348591616016516),(395,1022406185653944452),(399,175925887434769),(402,11953868503918762827780),(403,11953940561512800755716),(404,11953940565911115702276),(414,626467786025503726433236967556),(415,68916741670855888258367620),(416,1026937276964839556),(419,179226167279687),(420,179227241021511),(422,628947897455209186966464168134),(423,126457260597382),(424,126458200121478),(431,138554506059980),(433,74357535088955371766227094),(443,14942340130748496445506),(445,923326993851793540),(450,986377388634980484),(451,1058434982672908420),(453,128657491853447),(456,14020088509750462349341),(457,1585335794620080153),(461,574473094970082794893887996036),(480,9224480037823776596131),(481,272378244514519284621381017617),(483,14027423888),(488,118210990375081),(495,981902380739747986),(497,484618585038254266976980523600410250084373),(498,9408979025753060262078),(499,421996660355358394354938284537504153632787),(500,84628017358724685340286996),(502,12544200349672429617172),(506,97867541979284),(507,92918933561369),(509,2190757755321871527672442033152008),(511,3547417),(516,1044961020786016419),(527,463903200903503904),(530,999917878962077846),(531,139652943732927),(533,202326179381328),(557,37783211994021603374792733),(558,102266594951226),(560,562091276725594271431561240710),(563,9445881518899032973502),(575,5213210691916013078894813218652310),(576,77077212341178725563400278),(583,84930248840650491899035673),(595,138553297895580),(597,9076870068535266418886),(601,1576312102422495262),(604,122610177982622),(608,1711436585126035516),(614,15495688410864437297184),(624,14905446649199623692322),(630,51509268469801188855854661134522122244),(631,1053968771944571042),(640,309520072470557535760084820009),(641,9076843046387611910310),(643,309517654655861357336746074172),(645,202317522083881),(651,8707908163813372436644),(655,125906699354275),(659,70126147164364328548991108),(660,9224480046622621474994),(663,1071984270166769830),(665,5213210691916013078894813218676886),(685,8449514110450488623237),(691,124826092376219787239112746),(694,140752858054825),(701,14610312254268725903426),(702,287230502265566440626716278852),(707,106691540900119108827791428),(727,131407344877742),(728,76775866397583089350754502),(729,6896593738636850588055304122572820),(730,1053962173263609884),(750,12101528031498496163908),(751,130568490055422470280331314),(795,8523427202930136350852),(810,37783433390985335242457124),(811,170161456540431892206626464753610547298364),(813,1153056758832636057),(814,16980599013),(815,3449113),(816,140753059373257),(820,9445872513899741094076),(825,9445881521099734106207),(833,1153061708313116862),(834,8560284664479895593158),(838,14351864145614343290884),(839,140752992248009),(840,14499438098204019703812),(841,8670825501939333480618),(842,14647012050793696116740),(843,14610172612439680614406),(844,14794766178158820032578),(845,15089733908562725355524),(846,562996686625374263),(847,97020097332607142351749161),(848,14462598659850004201478),(849,1711436586065633340),(850,140752992379096),(851,84627500849882924891447316),(855,3350793),(857,3219725),(858,391846156889939993),(859,13171538285660035973212),(860,126035018231867610875183154),(861,25668782284586925889921960995290072529249442512900),(862,127243944051482240049889330),(863,3481929),(864,1441184868859093017),(865,7416419876731041906841),(867,202326179414096),(869,115154464449364470646194244),(871,3514649),(872,1031448572636504228),(873,3219739),(874,124826092412252981700476978),(875,3416349),(877,3547421),(878,3481959),(879,3481969),(880,1144042411945959461),(883,1144042409799164013),(884,3481897),(885,1153061709118619855),(886,3547433),(887,3186987),(888,3219755),(890,93694961032856553415655449),(891,3547437),(894,170978219360312),(897,31132127503573660291375136),(898,3383611),(899,1585318751787098144),(900,89070240825423),(906,3547457),(907,3219781),(909,14499618272979467206722),(910,3252549),(912,3252551),(914,19608344260406572436250161416688418884),(916,3449161),(917,3514697),(918,19275996696640531701773554442528407620),(919,574473698252238837059125829768),(920,37783211994028202860871740),(921,113810326306948),(922,14610298737421724516418),(923,175926021677112),(924,900808995714924616),(925,15053020595190753755202),(927,3837386670532490240008),(928,3449173),(930,574461911299320599516529590408),(932,3383639),(933,563007133395173408),(934,292182262422707962825824403526),(936,756693807639068712),(940,1153056759906754761),(942,139648849559684),(943,13134604257418516668452),(948,3514721),(949,1026909785281298532),(951,729668911339962396),(953,37783433390988084223017020),(954,309521885453440587979123294228),(955,1585317652074143776),(958,3023207),(959,135255299793049),(960,1035916984536039526),(961,127008962707640),(963,963859390498111574),(964,89070240825398),(968,729666712316706840),(969,16577519750),(972,11806195462790361358361),(973,954852191243370580),(974,194067963510816),(975,486445940065509405),(976,574469467823639528283380449412),(977,544758000333823975430472908932),(978,990909029164671124),(979,1130522268021661844),(981,294039359974751090619162980302524074704956),(982,9224218816400468500634),(987,9224480051571094864050),(991,272378243850368926928848814105),(994,842274297334702228),(996,1603350193733672996),(997,1148557009711071416),(999,202863922315296),(1006,12949965645805820968966),(1022,1130524467246309524),(1036,9408897951063156211910),(1049,141304223989788),(1059,17046118425),(1060,292187098716354298092433571910),(1061,1144017671794532509),(1071,66498890031626627358703748),(1072,1715940184417935396),(1073,1153060609606516829),(1077,9445872513890210455606),(1083,140753998880921),(1085,32644834448723071877021704),(1088,131407546204334),(1090,1603336998385950756),(1091,564532698138107373520033136656),(1092,252563344724350988826827685894),(1094,8620633218177509302064873290203209),(1096,5192928283521803768374378596073504),(1098,175926021529625),(1133,8449599696438547857609),(1134,12986917703841965408285),(1135,35667370430758769427873862),(1136,103374594954741094082338847),(1137,13208337187768711438383),(1138,107598382910852910686052425),(1139,15053020596840490975298),(1140,135255434010777),(1141,139650594578589),(1142,230901603041312),(1143,4612208495361750663223),(1144,1711436585663037499),(1145,2150158270771006118228631549427716),(1146,1144042962843959428),(1147,3416405),(1148,4280113054992099213348),(1149,1582191373794443236556237485244420),(1150,103365435695237),(1151,3481957),(1152,139100973129882),(1153,3166831055063687135480225824754870399061327878),(1154,2629929),(1155,1053968771944571045),(1156,125355601207443),(1157,3383607),(1158,2629943),(1159,16576725078),(1160,3383655),(1161,108505372423467962206814244),(1162,140753999036585),(1163,954858789118541908),(1164,102763233088753752615854100),(1165,1153056758832758937),(1166,3416445),(1167,3121473),(1168,37783433251351204054106137),(1169,2629917),(1170,3514709),(1171,977391080570536008),(1172,135801028771988),(1173,97019507036796783646097433),(1174,229256563753020),(1175,959370086669648029),(1176,193140408490553001469529890820),(1177,9408965512754617630815),(1178,114852565098911130903347229),(1179,3121467),(1180,2535603293493636200440489587474482),(1181,140752992010409),(1182,9076798002144061595846),(1183,26296350451650197727739929),(1184,1148557008368713906),(1185,633901773785959875526948192456),(1186,9335178530960543547549),(1187,3210003717242388480025),(1188,97019543903250137147949076),(1189,9076870067985375895718),(1190,9335160511064274591922),(1191,12544348968460132958228),(1193,77078245480477031539237026),(1194,107598678076771387828633636),(1195,1153060607526346940),(1196,1585318751787196445),(1197,1062975421308805284),(1198,3547447),(1200,103366442426531),(1201,117110606332051),(1202,139649319477394),(1203,4612172455571024740381),(1204,3121521),(1205,1108013065977659545),(1206,1108011416911683768),(1207,9224227824150619857043),(1208,8560320693827207323812),(1209,9076770979996407218326),(1210,135255501217945),(1211,1135036313546358940),(1212,77682081124419699876339860),(1213,2892097),(1214,1445707163607171104),(1215,209460992081952),(1216,103366442295443),(1217,140752992379064),(1218,233100626173977),(1219,53171269989667405922270525338964910086),(1220,3416365),(1221,9445872513898264363165),(1222,2629933),(1223,2150158270771006118235229424582662),(1224,7464194160628172102778361240338438),(1225,2547993),(1226,154485410693145),(1227,905332389907341465),(1228,9335038908376978964628),(1229,140751918506168),(1230,1112491924647084189),(1231,1044961021927170211),(1232,1004422574141300882),(1233,990912329042010260),(1234,9371905359531524563109),(1235,97867877613716),(1236,3416421),(1237,3023205),(1238,9371986446866886238376),(1239,1044953874698936456),(1241,103368729025237493704482898),(1242,990910679707459780),(1243,267426484283635823224025587732),(1244,92369177747511),(1245,1441184870067273775),(1247,7969822190145161461783),(1248,107598678076773038304280617),(1249,139649251483703),(1250,9224214307853038731327),(1251,175925887434777),(1252,8523368657784919367830),(1253,122060220833990),(1254,1153061709319864540),(1255,1153060609606656197),(1256,1062977070912282820),(1257,1153049061446058137),(1258,7859141724053636825224),(1259,140204712984792),(1261,65304613132084922887887386868919091204),(1262,103367511432038939215175750),(1263,2924841),(1264,1022438076189417620),(1265,6936818042711980343359),(1266,9335025397028340605076),(1267,9408767324131020636294),(1268,1031425481684361364),(1269,138550948364349),(1270,1148557009979408572),(1271,196270074167369),(1272,1062977070777532579),(1274,1711436584052031539),(1275,1040449724912812182),(1276,3121493),(1277,209461126332448),(1278,4612208486565657632800),(1279,7969952814327913545876),(1280,103367511432038939215175702),(1281,17047478427),(1282,202317388120081),(1283,14352044320389790793794),(1284,1139511872741154964),(1285,563005483657953316),(1286,8560320698775009304709),(1287,9335025395928627650708),(1288,1040457422299799716),(1289,1139531116543770772),(1290,77380661420849021799055574),(1291,8449437541010284544133),(1292,121506639339669),(1293,37783433390988081270030361),(1294,89464311135656095477211172),(1295,7708197100478817945883887129821220),(1296,382846104527773721),(1297,287234733911821992300862840868),(1298,1144031956787470359),(1299,2023478),(1300,563013729055604791),(1301,93695551328666912121307177),(1302,13134568224771998818340),(1303,1040457422434017446),(1304,118780098020886115820675078),(1305,574473397570418527482049511557),(1306,26598581893029859986423816),(1307,1144052860327755960),(1308,1582216129874555527191914881269764),(1309,2629913),(1310,1265545584178561056),(1311,8560320698774203957381),(1312,101166076895379),(1313,972895731307806868),(1314,10920940896786378334213),(1315,17046896673),(1316,14020088513050674954269),(1317,4605452375014514296856753885502471437377937433),(1318,14020088509748381966365),(1319,8707903660214080315556),(1320,1144039655382523973),(1323,1153056759906762953),(1324,1153056758966976665),(1325,12544240884268099248148),(1326,1445706063827042336),(1327,89464347826481708969254920),(1328,69218973125745249484963974),(1329,12544240880419002884116),(1330,37783211994028202391052348),(1331,10330559518033678876692),(1332,3456776132010745021351053678364112711363723268),(1333,1108013065172353177),(1334,1107996021601149081),(1335,31243389071101873948763948095832991988001278574660),(1336,17047404663),(1337,2433305),(1338,1032479775975929111078129664060),(1339,3449129),(1340,126458401448070),(1341,1585317652275470368),(1342,31434285171493325225852936),(1344,19608222541185615862841066156418711620),(1345,170160459457165865915790555440387025461254),(1346,2892105),(1347,936859236566376601),(1348,16040419490),(1350,202317388120137),(1351,103367511405016791560798230),(1352,9445881521099732934719),(1353,950352441181880454),(1354,9076793500193768792262),(1355,102762974726247580644352020),(1356,7859263336088056529030),(1357,8154447273364238590130),(1358,4612172447323345100825),(1360,8781695141208057897161),(1361,7708157486397560741648699153154068),(1362,108203214782563847118823462),(1363,9445881521099733065823),(1364,129757876101284),(1365,4612235521357762756640),(1366,12544308434414017421337),(1367,124825391183743613369991209),(1368,1445707163338670112),(1369,3984965134418845335577),(1370,19608019702233996458672799008914849812),(1371,74356907868128918665101461),(1372,15385107021765288370201),(1373,1932095923363184672),(1374,140752992264393),(1375,382846104661991449),(1376,128657491853366),(1378,1153060609606779037),(1379,1053962173263708200),(1380,1139539913710731452),(1381,32521712275779370751425975517592269134574010048548),(1382,12544308437712955416596),(1383,125908511432888),(1384,202317387866153),(1385,2109588493153162220784929458012168),(1386,3837377671030286811161),(1387,193519952715808),(1388,75566940325728392431321220),(1389,24696913999),(1390,619044376919506660841263349906),(1391,729669461498568728),(1392,1441185969578901533),(1393,84628054252205135909519377),(1394,103366039601189),(1395,175930249560120),(1396,1135035763589218428),(1397,89464348029144241956659205),(1398,10920940896787317989411),(1399,108203214769053048236687430),(1400,1062976521022021796),(1401,202317388120143),(1402,77380661434359820144328916),(1403,12544308438262711230531),(1404,98417163403318),(1405,193520221225039),(1406,1333105624627839001),(1407,1441184869865693201),(1408,93695551328668561455898665),(1413,3164318368661698062457567396986896),(1415,107598678076774687773073476),(1416,954852191981707348),(1418,1035916984737120284),(1422,1126035161941237907),(1423,563005482718273561),(1424,562996686625251353),(1428,9076870067983295520934),(1429,468422745060352008),(1430,729665063048626204),(1432,4612235521360581492796),(1433,37783433278387097147310140),(1434,59157542118928731860879056489618776132),(1435,19275591001400993670928665712114434056),(1436,8560329705973257404578),(1437,107599010154195162095173673),(1438,309521886338983395354844201020),(1440,309521886338956369908386463785),(1441,7969952814327645110425),(1442,14462598669197530759174),(1444,37783211994021603643424800),(1446,1022435876964696212),(1447,70126147119328882098208916),(1448,32644797613771822868127785),(1449,14499438109751106387972),(1450,4280108551391330885673),(1452,1711436585662898236),(1453,3023169),(1454,176478864867408),(1457,7969822186296535220257),(1458,135254427377833),(1459,1441184869865938975),(1460,115154685855335948302827570),(1461,138550948356150),(1462,37783433363966485653487676),(1465,990910679572963476),(1466,1148557009710940344),(1468,2048741269480695367717670613098518),(1469,135255501119641),(1473,1112507869512106132),(1474,309521886338974380458202824784),(1475,99135717634043377827258376),(1476,2535588433981444805388672298459168),(1479,37783433390984234321649724),(1482,8560118005452541960325),(1483,1108013065977798840),(1484,1711436585663029308),(1485,1108002619811889321),(1486,1657381293090267177),(1487,12544348968460132843540),(1489,1153056759906500777),(1490,1657393389329227856),(1492,2150170652891555898194181360844806),(1493,3121495),(1494,124825944802264998270779430),(1495,1108012516423172265),(1498,1108011416911544489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2487440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9607181d504f1 0xdb40bc84bb8736 0xa0c452855d00c2 0x18143f887930bce) (w 0x289c4e1829700ce 0x289a0bcc605101e 0xc740c442838532 0x23140a988d30bf6)) (q (w 0x1814452829700ce 0x85411d81f88313 0x211210ac05d142e 0x62630282830312) (w 0x62211dc0d50eb9 0x203c0bc861308a6 0x1bb410241798c0a 0x150c29087850313))) (q (q (w 0x234c0eb884503ce 0x289c2fe85c50bf6 0x22941a28067118a 0x181c46b8609119a) (w 0x20aa141c1bf0c0a 0x250c16e85790f3e 0x235c2a18067118a 0x179630288a50c0e)) (q (w 0x3fc2c682c10981 0x9dc2f288d9090a 0x74c0ed875d01aa 0x233445c87ef0bce) (w 0xa9403388c50c12 0x289c0f386130c2e 0x229430388d70a86 0x46a07fc60508a6)))) (q (q (q (w 0x234c26c831d1226 0x17f40f3854301fe 0xd1403388c5144e 0x18244668453114a) (w 0x6fc302860711ae 0x1cac4928a6e81ff 0x13ec3b887790e92 0x234c26c853b063a)) (q (w 0xa0c07f884503ae 0x23141e585fd037e 0xd14217817900ce 0x23344078453114a) (w 0x181430388d70c12 0x234c0ef811a81ff 0xa0e45281530422 0x46a2f2c5e30a4d))) (q (q (w 0x1cf44888283013a 0x20ac2f288d314c6 0x30406f80e3024e 0x22941a280ff04f2) (w 0x179c30b861308a6 0x181c46b8a270bfa 0x19c4628609119a 0x276302880f054a)) (q (w 0x79c02482111089 0x1afc08d835b03be 0xfc439e87431222 0x234c2fd853b063a) (w 0x9e406080e30bca 0xf2c51385fd0bce 0x181c46b8345054a 0x19c46288a50866))))) (q (q (q (q (w 0x3fe3028609119a 0x3cc02480c10261 0x249420d835b07e2 0x1dc43bc87490e56) (w 0x136429d831d09f6 0x10cc1a283cb0bf6 0x3cc0c1812e8237 0x1c3c20d8127860e)) (q (w 0x8143718a770e92 0x150c06a82770582 0x76c422875d03ce 0x46c46981d703a6) (w 0xd1421980ff037e 0x289c2fe85e7114a 0x23141e5860711ae 0x5e430488cd00ce))) (q (q (w 0x181440782a5013a 0x1c3c093829281ff 0x8142908a770bb6 0x49e488890b03ce) (w 0x80c183804916c5 0x27d2108c6e30e16 0xb6441588d90922 0xb8c48e804d05ae)) (q (w 0x80c14a82930dca 0x4d4097804901e6 0xa9416082111216 0x80c02480a28423) (w 0x1c3c0268a7705ae 0x8440c1830703ee 0x79c06a82770582 0x74c0ed88450eba)))) (q (q (q (w 0x289c2fe85e703ae 0x1fc43c9860711ae 0x2740bc8067118a 0x3fc302880f054a) (w 0x164451140a3837e 0xe6a0fbc2d911b2 0x2d52108c1d500c2 0x234c46282838bf6)) (q (w 0x289c0518211108a 0x1fc43c9860711ae 0x203c04e817900ce 0x2aba051c0ff0c0a) (w 0x21cc371824f05c6 0x14f40f381f7040e 0xe6c2fd80490392 0x13020fbc8c511a6))) (q (q (w 0x12441f9820793f2 0x15e433288d90bf2 0x178c28985110632 0x233403388c50796) (w 0x84616086050c12 0xe6c03081f71089 0x37c071882b0422 0x28c13c82750182)) (q (w 0x289c2f3862d01fe 0x1fc43c9860711ae 0x203c152817900ce 0x26da051c09d0c0a) (w 0x234c45284d90b12 0x3fe29b856d0aba 0x3fc42281790505 0x28c30882790182)))))) (q (q (q (q (q (w 0x231440782a5013a 0x179c30488cd00ce 0x181430388d7144e 0x14842e9865283ef) (w 0x1cf43a089110f5e 0x26fa108c49107de 0x1cfc0c1810b0092 0xb64439841f049e)) (q (w 0x17e4108410b83ce 0xd14219810b11b2 0x7dc4698557114a 0x20ac07f884503ce) (w 0x9d406080df0582 0x289c2fe85e704f2 0x23141e5860711ae 0x5e430488cd00ce))) (q (q (w 0x274302880f054a 0x42e05186110a6e 0x9dc37182c1024d 0x76c3ae80d5040a) (w 0xd1408d88d303a6 0x182446685fd0bce 0xa940bc8067118a 0x28c29b809d101e)) (q (w 0x289c0f3810b037e 0x49e302860711ae 0x155c0fbc28311a5 0x235c5138127114a) (w 0x5e403388c50c0e 0x2292093c0a30c0a 0x15b42ae88d30236 0x42c0df8127108a)))) (q (q (q (w 0xa9404e80a30c22 0x233430388d70bfa 0x203c03388c50c12 0x1df4291409d8c0a) (w 0x42e52888a48147 0xa740c386e11149 0x30407f884503ce 0x184430b861904f2)) (q (w 0x235c51385e70a6e 0x1824466809d0c0e 0x18140df8067118a 0x3de24880f681ff) (w 0x236408dc69d10e5 0x9ec41582dd05ae 0x23142f380c10196 0x289c04e829d00ce))) (q (q (w 0xfc2093c1bf0c0a 0x21cc2fc824f04d6 0x5e616e82d711b2 0xf9c14a86911689) (w 0x1cf43a3890b07fe 0xa7459b83f1009e 0x23d20c3c1c1038e 0x8462cb8ac50936)) (q (w 0x84446c85f9030d 0x179c0bc82750c2a 0x1fbc44985fd0bc2 0x10d407e83cb1172) (w 0x14440f38067118a 0x144c199832d0632 0x234c2f181bf01fe 0xa7406b88a50392))))) (q (q (q (q (w 0x235c30488cd013a 0x49c3028a270c0e 0x47c2e286ba82f3 0x7042a0818f030e) (w 0x49c0bc882b038e 0x72446985130632 0x17f42f181e7053a 0x235c45c87ef1126)) (q (w 0x289c07e83cb0c0e 0x1824466809d086a 0x18140df8067118a 0x123c08f412781fe) (w 0x21cc0c7824f05c6 0xb7416c882b07ee 0x234a0bcc0fd0212 0x23dc35c84d90b66))) (q (q (w 0xb8c31a86f50df6 0x20ac4ce8873049e 0x181c46b85fd01ee 0x17e407f80fd0796) (w 0x24a4060817911b2 0x6fc2f382a304ea 0x27421a8127108a 0x23145138609119a)) (q (w 0x21141fb860500ce 0x2740848605024e 0x20ac4ce811a81ff 0x5e446c85f901ee) (w 0x179c49482750182 0x233421a80fd0796 0x181403388c50c12 0xa8c513809d0536)))) (q (q (q (w 0x1bd44ae85de81ef 0x21cc12782e30c6a 0x23ac16e82d711b2 0x2ae4364411b8536) (w 0x20ac065818f023e 0x234c2fd84d90236 0x235c2fe80f703ae 0x10d407e83cb0c0e)) (q (w 0x19c4628609119a 0x289c04e829b0c0a 0x299a07bc605108a 0x231407e87010d9e) (w 0x233404e829b00ce 0x46e3028a270c12 0x2b8c093c04b0395 0x49a090c29b0242))) (q (q (w 0x1ba41018127809e 0xba417581210d9a 0x224c08d8293052a 0x79c21a88b90fde) (w 0xa6c30388d701ee 0x182446680fd01fe 0x289c03388c5013a 0x80a08dc6050bfa)) (q (w 0x49c0ca812314e6 0x2d4c17482eb0d42 0x48614d8293052a 0x1ba40bcc5410409) (w 0x46c06681210dfe 0x22e43f788930bfa 0x19c462843501fa 0xa6c07b81e701fe))))))) (q (q (q (q (q (q (w 0x235c30488cd013a 0x19e3028a270c0e 0x1c8c39d834715dd 0x2761e683cf0d36) (w 0x3de45d800911e9 0xd4207fc047069d 0x11c3c9411b808e 0x61e0238a788243)) (q (w 0xaaa0cac25708b9 0x13a440c41cb90ce 0x9ae30487588423 0x2c42141c0df15bd) (w 0x181c59442ab81da 0xcce15386c2865b 0x23921a7c10907ed 0xa7406b43518a76))) (q (q (w 0x1fe129807e81af 0x2bfa1adc29f15c5 0x18cc599439b853e 0xfc62fb8b3a87cf) (w 0x29320a0c54f0281 0x156c51942cd859a 0xfde307847e87e7 0x14ca1ffc81d1615)) (q (w 0x1c19e445d8c16 0xa161848284867b 0x29d223fc2d312cd 0x17bc230448f8bf2) (w 0x14462fb865488c3 0x2d02299c9af0f41 0xa64381455b8bee 0x34e30080d28adb)))) (q (q (q (w 0x782186c30d09d9 0xebc5d4403d807a 0x13b62fb810c83c3 0x25a2d9c5f7171d) (w 0x14ec28340978756 0x140614c85008a0f 0x23e2093c039024d 0x152c1e145df8a96)) (q (w 0x178629f8b888787 0x29a22f1c5f90cad 0x152c3df45e5853a 0x184e56d89908c23) (w 0x1eaa1fdc3c507f5 0xdfc2d046158bee 0xee4297459b8b36 0x19140e545a1876a))) (q (q (w 0x1fa0e5c6470c86 0xa8c0a9407f818a 0x54e1688aaa818b 0x17822efc1c90bbd) (w 0x181c1a645e18bf2 0x18662fc8a64869b 0x19aa1fdc04f07f5 0x189230dc129092e)) (q (w 0x14082462d80ce 0x24f455b817f067e 0x191c026410587a6 0x195617082e30d02) (w 0x5232bc9df1459 0x19660b3896111fa 0x1f1233bc9930521 0x122426046a981be))))) (q (q (q (q (w 0x1a4a2c7c58f0d73 0x53c15c456f8ade 0x19243d646938c96 0x65c02781228d77) (w 0x1b0e12c8af88d7f 0x1aea367c1d304f5 0xcec3d246bb8456 0x9d412c8b2c8dc3)) (q (w 0xc742ef46e984fa 0x113446d45df8bf6 0x1bee1bf89768df3 0x1ca37fc25704ed) (w 0x1ce0b281690132 0xec4350801b0d21 0x17042e586508e03 0x19b41d1866e8e07))) (q (q (w 0x1c9e344863b0e47 0x27a395c2a31275 0x227a3acc44b08a6 0x103a3bcc5470a96) (w 0x21023bec40b02ba 0x233a3c2c83f0a72 0x1e163c285470a82 0xdbc1b485530235)) (q (w 0x176c2e6828e86df 0xa542e8828c8f27 0x22fa14ac90b051b 0x25822e8c5f90bee) (w 0x154c55047a18546 0x104c31082768f57 0x12145a447ad81da 0x27a3dfc2d10bf2)))) (q (q (q (w 0x256a40cc0af172e 0x15144f741d183a2 0x74627381d090fb 0x236e06a80e30e65) (w 0x2962472c2d90f41 0x63c4a348eb8c12 0xb8c0e5868691eb 0x181c25541cb85c2)) (q (w 0x7e247cc3b50772 0xee42f882590a56 0xd42489c3b50116 0x1ade2fb84850d6e) (w 0xd9c4d7833100c5 0xed404183b3089a 0x168427581f4924b 0x22c1dc86070a56))) (q (q (w 0x79c14645a1876a 0x250e16c82769253 0xedc1bc83b90395 0x156e168855a8397) (w 0x1a0c375864705e9 0x22c04483b70772 0x23e2341c8bb00ce 0x2d6c2de46eb8a9a)) (q (w 0x6d60da81f491f3 0x16141f589f90c9d 0x9f24a8c5f9063a 0x95c0f7495b81c6) (w 0x16d43d688a892bf 0x11d424684850632 0x26a448e84c109da 0x22ec0e582ff0e1a)))))) (q (q (q (q (q (w 0x95c1c0838306f2 0x17dc2c288ef009a 0x1eb634488ba89db 0x131c0a949678d06) (w 0x13042df85c90bae 0x242c48e86df1456 0xbfc385870d0e22 0x16342a088bb0396)) (q (w 0x22dc16888510532 0x13b2263c06712ce 0x1bac2d088af0a6e 0x214414c84c71166) (w 0x7ec4b388b705a2 0x2a0a263c0670d06 0x16842a98899077e 0x21e43ea83a90532))) (q (q (w 0x151c26382c103f6 0x214437588af0bee 0xea637588af0b12 0xea42d0c7ad116d) (w 0xa645aa43a98d06 0xea445985f710a2 0x200c59088a88f5b 0x22642ab8b7b124a)) (q (w 0x19c0fd8b31077e 0x22cc2a084c70582 0x18d43d688af0752 0xf5c18a47d590ce) (w 0x24960e981db10f3 0x11444ba8a6112f2 0x107c4284977854a 0x3b44bb88030332)))) (q (q (q (w 0x1f542fc88a905be 0x19c34187d910ce 0x19341d488b3098e 0x13021d4c7ad115e) (w 0x1c3448e87ad891a 0x1f6607389768fab 0x64c14c81cb05f9 0x16343ea88bb10a2)) (q (w 0xde41d482d70b6a 0xb0403383810706 0xea634185a1098e 0xa4a263c58d0ca1) (w 0xd1420b45a1807a 0x25de2268b4e9007 0x269a30cc6191131 0x95c1d4883903ae))) (q (q (w 0x64c4fd84c092f3 0x9dc16b85b5091a 0x25e445785850546 0xde412b88bb0396) (w 0xea441c83810706 0x1554295438190a2 0x9e40df85111166 0xed41dc85e90bda)) (q (w 0xe0443386350546 0x22ea4bcc3a91072 0xedc1dc89790d0e 0xe04044808b05ea) (w 0x244c1f987328113 0x9e42f8825904b6 0x20e40eb85590546 0x22604488af0752))))) (q (q (q (q (w 0x22ea1c0c3a91071 0x7e21d4c2ff0396 0xde42cf820f03a2 0xe042ac808b0706) (w 0xe040eb82a30dd6 0x236c08b41f98c9a 0x181c0f880890752 0xe041da83b9065a)) (q (w 0x22620f8c2d110a2 0xea408b83bf0666 0x1f243b981bf00ce 0xacc0f888b30a72) (w 0x19443da87af0e2a 0x22bc2fb85850702 0x92c168885103f2 0x1862041c08b0106))) (q (q (w 0x39c1a088a9150e 0xecc1bc811701c6 0x7e445785850702 0x22e16880670112) (w 0x13b43ea82d7103d 0x161429c808b05fe 0x219c34181f9115e 0x19c45d81cb0c6a)) (q (w 0x22e16888510106 0x253c08b80e71151 0x10bc48588f7051e 0x77c315870b0e1a) (w 0x22cc196855503e2 0x72c04480c10116 0x172c2ea88bb00ce 0x214415180830bae)))) (q (q (q (w 0xe041da83b905a2 0x2262c286b68107 0x24c2045c3450bb9 0x259c45b4117803a) (w 0x23e418240838106 0xd444d585b68397 0x181c153896a83e3 0x24c46141f98aaa)) (q (w 0x12742da420f9196 0x2ba2196c4a1092e 0x230c414849f0932 0xd4622482ba8667) (w 0xde646a89f71145 0x27021c0c093118d 0x13da1c1c5890a8e 0x17041c143a98a8e))) (q (q (w 0x11b42fa43838b9a 0x15542a988348767 0x2840528212876b 0x15142c28b3c876f) (w 0x127e47f84f48773 0x13b620580310819 0x44004838b15b1 0x232a27bc0831536)) (q (w 0x25422dac85b0c06 0x20c4f345b7890a 0x4e04180128b9b 0x22008c0830021) (w 0x20c07540098106 0x172c2e08a488107 0xa2e145842281d7 0x145230cc4750125)))))))) (q (q (q (q (q (q (q (w 0x1c1a1fec5ef07fa 0x4142144683895a 0x17fc42a410587a6 0x216430188c88d6f) (w 0x1ade30086b68dd7 0x1cce0cc8ab10601 0x1f5642b8603118d 0x207e42686031139)) (q (w 0x20e641185ff104d 0x1332428c4750825 0x110c11287290322 0x1adc3754191877e) (w 0x1bae300882c899b 0x219e46a860110b5 0x230a44cc5791399 0x2142454c8c50d12))) (q (q (w 0x11d444c48518632 0x22be094898a9133 0x104a459c6eb1081 0x139c2fa48b78662) (w 0x12742cc89cc9177 0x4c004878091b7 0x4c18847818022 0xcd41c588f98022)) (q (w 0x4c3c349138676 0x17d24b3c0090022 0x126c337497987b6 0x5d404c81a09317) (w 0x144a04cc16502d2 0xcca0b2c6451226 0x1eda0b4c3e1065a 0x2adc20741758c86)))) (q (q (q (w 0x26462cb85148667 0x264e24d84a31581 0x26762d584e90a69 0x26ae2aa855d01fd) (w 0x170418e843d07d5 0x25ec18349af8b9e 0x26de3db89129363 0xf924dec3bf0e59)) (q (w 0x153428143e58c76 0x44009876a937f 0x25fc07549c38012 0x180c40340eb8326) (w 0xba417f497f8fee 0x277e008879093b3 0x279e207802b067d 0x1a1a4f7c64712dd))) (q (q (w 0x4a4f9c645096a 0x277a4fcc6430c8a 0x144a4efc0090026 0x12744ef40318062) (w 0x3740778ad893bf 0x279607689e493f7 0x285e13c81d5067d 0x296a1a6c54d0699)) (q (w 0xc744d488f707c6 0x33c0e1869487c7 0x23dc53183e3018e 0xeb444441c3890e) (w 0x22261a2881a87c7 0x13ea513c4511041 0x45626c831d022a 0x1e8a27dcbab151d))))) (q (q (q (q (w 0x38c13c47a3862a 0x73c0ea879a945b 0x292616c82749467 0x293626c853d07e1) (w 0xf7a213c4270571 0xefc44d4a5188e2 0x2956218895894a7 0x283a2bbc4e50aed)) (q (w 0x10409840e181c2 0x296e0cf8132941f 0x73c5498311081d 0x4c413c82e50086) (w 0x21e419f4a6181ce 0x39c13c81cf03ae 0x2996030805d0082 0x29a619f8033081d))) (q (q (w 0x140624285f90a01 0x1d42537c1db0f11 0x18da539c1db03a6 0x2ce42988007035a) (w 0x174c24f4a7589c6 0x95c4a6449f8e86 0x29e6284866c929b 0x14c429581ad048d)) (q (w 0x436280d0848f 0x34612b89428003 0x1b16303854d14e9 0x3424a1c1d314dd) (w 0x25426a4a6f854a 0x280c2f98426812b 0xa3a15dc2bb1392 0x79c55244278472)))) (q (q (q (w 0xa9412b87c49407 0xa9413b47c581be 0xa945044a7581be 0x95c3544a0981be) (w 0x29fe15286288d53 0xd620a8c17b02a1 0x41e2a2831d020e 0xc0201ec2530079)) (q (w 0xaf20bdc19305a6 0x29ba0a8c2b702a2 0x17cc504435981ce 0x182451b40e181c2) (w 0x171427f4a09854a 0x59c37444f989f2 0x10a227fc81305ba 0xf6c081862b1356))) (q (q (w 0x2212081c2a70c12 0xc0a1edc58910fa 0x256a2e2ca7b12f6 0x25844c0879b1466) (w 0x12b42be46e98542 0x206c1e8882290fb 0x15142c48a8c910b 0x29439783b694df)) (q (w 0xfaa052c3c70102 0x1ebc159874112aa 0x1cbe3458a7e876f 0x2924aac44b1411) (w 0x15744cb836d0656 0x75c50b40a580c2 0x299453083d704f2 0x75400a436d81ce)))))) (q (q (q (q (q (w 0xb4413e896312c2 0x154428949978582 0x26661ea89989413 0x8524c8c4e51321) (w 0x9e210ac559054e 0x85206ac25b01aa 0x17c413c4007800e 0x5e60f38178842b)) (q (w 0x27fc492c925081d 0x249450849ff865e 0x256c3ae4925865e 0xa844b0898112ca) (w 0x4c422988a492b7 0x242c14880f307b6 0x234c39b8a178e16 0xb8c3ae81db0052))) (q (q (w 0x21cc1268259037e 0x37c3e28a7504fa 0x298615289810532 0x299607181db04f9) (w 0x285a545c51f0eba 0xb8c3ae8ae10052 0x6fc439824d04b2 0xa6413e80d104ee)) (q (w 0xa944c08a8b11a6 0x235a50bca611056 0x298c50e88a511d2 0x1c3438788f714ee) (w 0x9d40df82cf060e 0x304071875d04b2 0x29844158193142e 0x2a2c469829900ce)))) (q (q (q (w 0x229250bc2a51302 0x1c4c3b4877711d2 0xb8c20f82fd11ae 0x20ac4398193090e) (w 0x285c16082dd05b2 0x2d9250bc0670532 0x1ddc4528a6188a6 0xb8c18187130ed2)) (q (w 0x20ac4398193090e 0x256c16082dd05b2 0x285e0338a17108a 0x96453480e50eb9) (w 0x260413e82770be6 0x6fc27c4a6381ce 0x1c3413c89a91517 0x162418183190be6))) (q (q (w 0x298c3338413081a 0xb8c16288d30326 0x14dc43987d91056 0x39c1ac891b01c2) (w 0x285c462845112ea 0x21743f88067054a 0x2e642ca89869237 0x1fbc2fc84850982)) (q (w 0x194c31988b91126 0x165616884850bf2 0xd541ab8a5f1089 0x1644469832703ae) (w 0x1cec13c87190d36 0x135406080c7140e 0x1da44a78023072e 0x1c4c47b848f14ee))))) (q (q (q (q (w 0x1fbc2ca870d0e1e 0x175426088b91126 0x21cc12b86330c62 0x12142fc86530c6a) (w 0x9e21aac19305a2 0x234c0eb81d10476 0xa6442282e50b22 0x1f1412b882b06aa)) (q (w 0x130431a857910e6 0xb442fc84850ca6 0x64c18341d1854a 0x1a7443987c51056) (w 0x7443da871505a2 0x217448d88d9118a 0x87c05480008477 0x18d412782ad055e))) (q (q (w 0x5543e2887305c6 0xb4444987ef0212 0x75c543810a8003 0x95c26a82790776) (w 0x441582df0326 0xfac06083190046 0x255446683cb129e 0x8ec14c884512b6)) (q (w 0x1ecc38287410ed2 0x21740e887a90f5e 0x236446285f9090a 0x28da000c2a51236) (w 0x246c1528001085e 0xa9c5da400180ce 0x4228872e8153 0x1352000c91b00ce)))) (q (q (q (w 0x1292085c483077a 0x74633787231536 0x1a8211dc04b0249 0x166433843558da6) (w 0x1ae151806a8907 0x6822cac5f104ed 0x25ec18040818102 0x170e2e189188343)) (q (w 0xb3c183892302b1 0x1b4e00c8a388d37 0x170a397cb530bc9 0x2974182473b91ee) (w 0x2540924919878a 0x1c3c389865f0ed2 0x246e22482ba812b 0x20b2476c65f11d9))) (q (q (w 0x2524182434f869e 0x120e25184829247 0x8ea1dbc3b70c9d 0xb5c32c40cd819a) (w 0x196612b8a488477 0x66406584870d35 0x25263b487768d37 0x27024aac1d313e1)) (q (w 0x29ca4adc4d90a7a 0x7543b749f183ae 0xb5c4084a179022 0xbc18a482f905e) (w 0x253432c80d1016e 0x28e623e8652946f 0x29261e584331005 0x24d62fc82d31269))))))) (q (q (q (q (q (q (w 0x29760a884710579 0x297e42c82991081 0x1842f381210975 0xda225dc55d16ca) (w 0x2e540324a638682 0x24d648f893494e7 0x209a2adc4d90ab5 0x1541044a878f8a)) (q (w 0x2a4e3e28824951f 0x2b2a32bc65715f9 0x7240d885890b46 0x1c3c53b870d1352) (w 0x2a7e2a387110dbe 0x215a552c5db0bc9 0xb6453c4aab81ae 0x2eba53cc6410cb2))) (q (q (w 0x15ac2774aaf8c0e 0x63c06589229563 0x29cc10a83f29587 0x156415181d700ca) (w 0x63c065811e80cb 0x29ce5a9829087e7 0x20620dac23f0369 0x18143e5423f8242)) (q (w 0x2066305899c8f97 0xf924cec60516e9 0x18344f943e58c0a 0x1186021846093e7) (w 0x392172c2a105c9 0xfc1f140e5889e 0x38622880e0807f 0x28221f1c5ff1491)))) (q (q (q (w 0xa7c1a7444f89c6 0x40e2258102869f 0x280a47ac2c511e9 0xa640bc4a038a7a) (w 0x8ee151823a82f3 0x3aa2f0c43d0bc1 0xa841b640eb85a6 0x1b4e04886d286db)) (q (w 0x287a25dc4530975 0x14fc0f84a098bee 0x4562fd811483e3 0x41a04ac1970129) (w 0x15240e141078bf6 0x2762e7809c832f 0x1a0e1c6011405 0xe4369400783b2))) (q (q (w 0x12ee15084ba83b3 0x246208ac53b0229 0x17ec0cb453b8336 0x2761e5809c832f) (w 0x1de2369c5d70521 0x1dda48cc53716f6 0x121c0c9830312f6 0x149a501c2c512f7)) (q (w 0x4c56c40318062 0x2f45284a1f8012 0x195e0e48656817b 0x19de14d867707e5) (w 0x29262ba81bb09dd 0x1e422adc53d0ab5 0x9da528c0ef01ba 0x128416e840d0be6))))) (q (q (q (q (w 0xd5c2df4acb81da 0x29dc36f84f90416 0x1c3438787111352 0xcfa1abc5890392) (w 0xc42030c06100ba 0x164450d4adf8066 0x2b8e14f85f705a2 0x9f413a82590555)) (q (w 0x1114304810495d3 0x95c16b81ee95df 0x134c542835c95f3 0x2a16276885e86bb) (w 0x48a0d3c1a70de9 0xeb41ae48ed91da 0xa6c1a7435d8756 0x242c3a481a695ff))) (q (q (w 0x18244b941a781fa 0x14fc2a088349607 0x21042a588a0960b 0x137428e4b07960a) (w 0x192e32589129613 0x1a5214ac2950e15 0x24ba26fc52109be 0x72453e469585ae)) (q (w 0x11f41e687749617 0x11f632487b6879b 0x11ca34ac2570d29 0x209a239c42d0172) (w 0x1dd6411881301ae 0x17cc33786210819 0xf84574827b0bda 0x2c3607682dd0942)))) (q (q (q (w 0x23f40b387a10f35 0x19ba588c2a305ba 0x101616c80d1080a 0x2c4e30385550c49) (w 0x2c5e2f784eb1509 0x18c0148027169d 0xcbc1b583670142 0x5fc0a28098804f)) (q (w 0x27242118ab70172 0x155c01340298696 0x26341174027889a 0xb643384063938e) (w 0x7ac47d40998c82 0x286147829103da 0x51600580030f21 0x149a0bfc2d11019))) (q (q (w 0xb444f54215842a 0x17e43198a3886cf 0xa245728202931b 0x18c41cb86988407) (w 0x194c260848f15ee 0x24744c688f70bf2 0xd6c51d839a872f 0x28d4060820286b7)) (q (w 0xc1c3878a7706b6 0x16343df4203809e 0x7c037435b95fe 0x17d200fc231045e) (w 0xadc1ef8a890376 0x191c349896f0cfe 0x220c3ef898e80df 0x3a40ed827a8463)))))) (q (q (q (q (q (w 0xd6e0cc835a8737 0x271a247c46f1341 0x6243bd4699853e 0x62629e8a4d0392) (w 0x21c2118c8ab0461 0x13da4c6c63b0c8e 0x19bc25a85730026 0xadc340867f0e46)) (q (w 0x2686243815889ef 0x27ae11d869b1051 0x15040f380cd09bd 0x244403f865f068e) (w 0x1c3c390886711aa 0x271c34b89f70e16 0x210c51082031146 0x4dc05c89eb036a))) (q (q (w 0xb8408482b70572 0x223c45a87eb04ae 0x66442d82eb05d2 0xd540a3434786b6) (w 0x25426780ad08be 0x1a6c32f876914ce 0x1c3c38980cb090e 0xd1c16b89c71052)) (q (w 0x216c17482eb0332 0xd6c4c687eb116a 0x2b63bb8116812b 0x25416c868909ed) (w 0xd6c4c682e10c1a 0x2a6c4b3409584ae 0xf94393866f0ae6 0x232c16c82b70d12)))) (q (q (q (w 0xd6c4c682e1012a 0x25621f804d04ae 0x254171835b10b5 0x1db438a89c6822f) (w 0x21ac25684cf028f 0x18340cc86890d02 0x724102434781e2 0x4450f43558a8e)) (q (w 0xb84171834689bf 0xb8c42a8117012a 0x168204ac43f012a 0x12c093890b00fe) (w 0x271c51a82030e16 0xb5c42182b9026e 0x223c45a82e10476 0x21c412b82eb05d2))) (q (q (w 0x1fe0cc835b05c6 0x1fc414899507e5 0x16d417180fd131a 0xd6c21a841510b6) (w 0x11ac1ef407f812a 0x45e00781b90bea 0x2b1433685691325 0x51c52a41b985ba)) (q (w 0x1a0425681b91026 0x3f4033868907ca 0x137a0a3c0f105c2 0x1c8c2b982038716) (w 0x240416c82b708de 0x170455c434784ae 0x32c1f98ab50d92 0xb8c0dc8813031e))))) (q (q (q (q (w 0x19fc2568347009a 0x10d41e582e10d02 0x1a24302814701e2 0x15cc12185ae828f) (w 0x74616c81d08373 0x126c1a3c5690405 0x19fc56287230cda 0xd1c336443585ba)) (q (w 0x19bc23383478e46 0x157422a446f8cfe 0x51c03f4455933a 0x2af4451407f812a) (w 0x8ec42185af0c22 0x90c2b985a305f2 0xb8c4388257056e 0x216c33f807f0582))) (q (q (w 0x2561ad82e10c1a 0x198442186111145 0x254414818d122a 0x1fc17c867f0b46) (w 0x256170835b0c1a 0x147a040c08102d5 0xe6c00a89550c3e 0x2d542ef8378828f)) (q (w 0xe8430f851282d7 0x6bc00981bb0a3e 0xe6c0a380150ade 0x5aa0a3c2570d26) (w 0x2e40a388d10bf6 0x8ec15c8843036a 0x21c412b82b713de 0x51e170885b05c6)))) (q (q (q (w 0x51c0b5c2cf1051 0x1fc1608109012a 0x216a04ac35b1196 0x2544c6814785c6) (w 0x13bc2fa409586b6 0xbe63ee84b28487 0x17d425c81bb12a5 0xae434983df0292)) (q (w 0x5ac12b82b713de 0xf84033814710e2 0xd6c03f82c105c2 0xd9a04ac095082a) (w 0x25603f80950c8e 0x3c412b86890869 0x181402682e1012a 0x206040822c86f3))) (q (q (w 0xde603f82c306f1 0xf84026868903a1 0xde4170809501e2 0xb141718812812b) (w 0xde403f809507bf 0x95c1ef804c812b 0x1fe03f8379012a 0x24ca04ac68908dd)) (q (w 0xde62de84d30b46 0x1fa1efc0670129 0x1574330407f95fe 0x1c1c02882f8886b) (w 0x273c2cc89d080a3 0x19b42b780f685f3 0xb640e8814f0e46 0xf840e8c2571202))))))))) (q (q (q (q (q (q (q (q (w 0xd6c46c80f105c2 0x1fc42e82e310e6 0x63c065815889ef 0x18c2c488d282b3) (w 0x6fc0d7875d0736 0x24044b7815d04f6 0x236416c82b7042e 0x1b0405645a184ae)) (q (w 0x1d8c09283ed063e 0x1b5c32f87410e1a 0x32c056c1590db2 0x4dc23a85a11056) (w 0xbac02689010132 0x211c42e82e305d2 0x236407888b905c2 0xd6c21f819900fe))) (q (q (w 0xe6c0fb88d68133 0x7d41c388450a5a 0x8a42ba89650c3e 0x9ec13b85730456) (w 0x128c4b7815d01ee 0x240442e80670fe2 0x95c54d80f1056e 0x576167882a82b3)) (q (w 0x2174171887302b2 0x264160867105ee 0x1fc46c82e101e2 0x211204cc35b09ee) (w 0x6fc0e486590546 0x85c24188d300c6 0x1a4c15b856f01ee 0x2174171804d04ae)))) (q (q (q (w 0x15e407882e1108e 0x13dc03f88d90cca 0x1fc04c882b06b6 0x240409b80ac80c7) (w 0xb8c17482eb009a 0x22e4170884710ba 0x6641ad807f11b2 0x18c24380cb087e)) (q (w 0xa8c4b2865880c7 0x229448d88d6815b 0x2b4422865716aa 0x3dc24188d30bf6) (w 0x25bc349856f0172 0xb8c439890104ae 0x3c4170810910ba 0x15e41ad807f11b2))) (q (q (w 0xbdc167807f1056 0x26433288cd00c6 0x13dc1ad807f11b2 0x3a41d280808133) (w 0x6ec18b867101ee 0xadc4a681590aea 0x95c05e814f0292 0x21cc4b7890103a2)) (q (w 0xb841f0885d05c6 0x236407880670fe2 0xd6c03f81091056 0xbdc1608099082a) (w 0x18e03182cf00c6 0x1d6c1c980f90965 0x242c1cb87690522 0x18cc385870d0e26))))) (q (q (q (q (w 0x248418085d70b96 0x1fe0318199090a 0x248418085d71255 0x1c32040c0630332) (w 0x6642428301125a 0x57c573409980c6 0xeac1d78732815b 0x1fe21f806300fe)) (q (w 0x4920acc58d1691 0x7b43ab80511462 0xbbc14784b303d6 0x22d43f588d510ce) (w 0x216c12786f5111e 0x50a028c43f0e0e 0x3d415682af043e 0xa3c14685cb01f2))) (q (q (w 0x19431b81df002e 0x223c3f5810903ae 0x93c37a88cb07a2 0xa8c414823b10e2) (w 0x5c53788d0802f 0x228c53d847700a2 0x1da437a88cb07a2 0x242c382865f0dbe)) (q (w 0x1c2c38787110e26 0xa8c438824f0602 0x18c1f088430476 0x20a421f819910b6) (w 0x57c17e40178132 0x16a4027870080a3 0x144129825101f2 0x1504515892901a6)))) (q (q (q (w 0x14ba0a1c06303ce 0xa3415c81df0cf6 0xd2c1fb80f30172 0x57e2a984490cc2) (w 0x238414686bf0079 0x43a01ec0fd0dea 0xdac46884d70632 0x7f40248a2f0a62)) (q (w 0xa3451a81df0402 0x19841a583f701e6 0x154c01e88cb0892 0x29dc066814311aa) (w 0x1d2448889a90cbe 0x1c2c386870f1216 0x5c55f83011146 0x18c42d8199087e))) (q (q (w 0x223c45a87eb00ce 0x20403f40178132 0x23f40b3876a80ff 0x2061518ba30f42) (w 0x251c39c826b12cd 0x2b1c0ca81991442 0x80c00980090022 0x1c8c33685971326)) (q (w 0x3c4562849b05ba 0x12b455d409980ce 0xc04087c67d0e26 0x270c0cc843f0ad2) (w 0x19b403180810132 0x126c23a82dd0e46 0x20603380f1158a 0x10fc2b4810f138d)))))) (q (q (q (q (q (w 0x19c078859d0332 0x1c8c23a808109e2 0x3c416e8ac50cda 0x180c0d34081802e) (w 0xe0c55289c08133 0x1a24040410f8a8e 0x33401e4081802e 0x1cac55e88111046)) (q (w 0x29ec231881b15ea 0x19bc3918475094a 0x205c078806307c2 0x19c21f8199103a) (w 0x2e8c5378824834f 0x209a0e8c2a3110a 0x28840a1881b157a 0x251c41181d11022))) (q (q (w 0x1da40d382d9102a 0x244432f8a770dbe 0x1c44389890b0e92 0x204c180870b0e1e) (w 0x19c3de8817002e 0x20434480630332 0x12d42394017802e 0x168c448408187b2)) (q (w 0x5e57f8016834f 0x2820e8c9350601 0x218c54b41eb80da 0x3fa0f6c8f705b2) (w 0x1c320fac42d06c6 0x124418081d10e76 0x19da0fbc84303a3 0x7f6031824f01fa)))) (q (q (q (w 0x239451b8ab10cd9 0x132114c2a305b2 0x7f42e486c903da 0x3f4301867707e6) (w 0x7b607880cb00c6 0x7f642c807f11a9 0x1fe426807f1145 0x1fc38984871291)) (q (w 0x63c03186890602 0x25f4180407f802e 0x2bd425684870523 0x24540e8818d05df) (w 0xa8c1e8843f00fe 0x32c0c7806307c2 0x5f20c6c067002e 0x12c2ed82511222))) (q (q (w 0x2b0c028856d0e16 0x79c243853b138e 0x216c45a888f0a82 0x63c06581d103ee) (w 0x1a24177405180c6 0x18c1f0805103ef 0x6340338017031e 0x12b41484051887e)) (q (w 0x7da0c6c68915ea 0xf8402881fd087e 0x19c00b818f00c6 0x6860d0877680a3) (w 0x216c4658a3d07d1 0x121c0c681f7831e 0x10fc0e8806707c2 0x5c0c780cb00a2))))) (q (q (q (q (w 0xf4403f405180c6 0x1fe028872b0546 0x121c0c780630341 0x334186884c831b) (w 0x242c47b865f155a 0xc04385870d0e1e 0x55c41a88970a76 0x10fc0c78063031a)) (q (w 0x3cc561418d890e 0x112455e855308ba 0x18c21f807f031a 0x1cba03fc051002e) (w 0x12cc55687570b82 0x2684066845f061a 0x242c36b88f70cbe 0x1c2c386870f02e6))) (q (q (w 0x14ec18082911586 0x1f7c4558883107a 0x32c0c7806303da 0x98c05f4173890e) (w 0x144c560894304e2 0x17ec42b84e305f2 0x2a5c2d581370632 0x23dc33e89a107da)) (q (w 0x1c3425680f30dae 0x215418082911586 0x6342a9862702e6 0x121c07886890e56) (w 0x63c03181d103ee 0x14403380170196 0x2d2200bc07f087e 0x2bfc00b40518b0a)))) (q (q (q (w 0x13043738914802f 0x19c32684850d16 0xb74425407f802e 0x169c2b340bf8546) (w 0xc9c26d8581043a 0x24c435687170e36 0x170c22f801900b6 0xc3c29d877707da)) (q (w 0x26840ad8959024a 0x224c45c80cb090e 0x23dc36b870b002e 0x42c387865f0e1a) (w 0x18c18087130ed2 0x20aa00cc43f0332 0x1fc46c8019017e 0xc04386891d03f6))) (q (q (w 0x6600b819900c6 0x154c46985fb153d 0xf446b88cd135a 0x22e43f7885d0286) (w 0x1d2448580671126 0x33453b870b1222 0x18c180870f0cbe 0x28844528199087e)) (q (w 0x2bfc00b8019108a 0x662e983a8802f 0x5f203fc23b02d5 0x1e4c1048251009e) (w 0x79c2a0856d1252 0x23540af88ca8197 0x29dc06680cb007a 0x242c3a489110cbe))))))) (q (q (q (q (q (q (w 0x2254451870b0e1e 0x10fc03f8843157e 0x42432382570332 0x22d400b82c100c6) (w 0x5c1b3885b111e 0xb0c026407f86b6 0xa8c22a89148217 0x10fc3ce84ce824b)) (q (w 0xd1c33e84ad0332 0x11d4033806304ae 0x5c160866f0936 0x42c03f868901e2) (w 0x6ec116410b802e 0x1194234894d057a 0x25417884a50712 0x1c9c03383e104ae))) (q (q (w 0x5c16086890cde 0x1fe085807f01e2 0x1fc08581e9002d 0x42e16887ec80ff) (w 0x1fa0a1c2d110b5 0xb4446c415f95fe 0x16c20b5c15f002e 0x17bc05c8b390d76)) (q (w 0xd2c22480290576 0xf446b88cd0aa6 0xb04084885d0196 0x19c44988b9002e) (w 0x1d244858abf114a 0x33453b870b1222 0x18c182870f0cbe 0x57c0cc843f108a)))) (q (q (q (w 0x57c0b580f1017e 0xa60af801702ba 0x5c01482c310e5 0x28ca00bcaff02be) (w 0xa8c0b38ae903de 0x192014c2d704ae 0x290c25c403d83be 0xcc33f86870c42)) (q (w 0x5244f881dd1512 0x1a4c49780ed035e 0x257c15b82b912de 0xa416b82571076) (w 0xb84171804d0c8e 0xf4401e406380ce 0x1c0c45f88bd051e 0x18d42c686a30dea))) (q (q (w 0xa4151804d049e 0xaf201ec1091076 0x52c23e82f1045a 0x27c40e983d713de) (w 0x1a5412b82d70c8e 0x24c37a883c819b 0x130432884750bae 0x33441f85910bee)) (q (w 0x33607680670052 0x290413c82590f0d 0x15640eb80af0106 0xc42041c0ed0546) (w 0x190c3db825904b6 0x103c24c833b1226 0x20f422283d30126 0x3b403380830f86))))) (q (q (q (q (w 0x11d42fb83808107 0x16340aec4c10ca2 0x93c31a86f50106 0xf407680cd009a) (w 0x1c2c386890b123a 0x18c0cc82d10602 0x11d4107403d802e 0x228c22185c5128e)) (q (w 0xa8c02683671736 0x230c421823b01da 0x18c0338199007a 0x2d413c403d802e) (w 0xefc42b855903ae 0x286c42685f70886 0xa8c2c68b6b1736 0x19c0cc80ed0052))) (q (q (w 0x5c429882d10b6 0x20ea01ec03d0286 0x1a2456284a11622 0xf600b803d0c76) (w 0xc2443a85dd1115 0x2d6c53740638616 0x1b4c3284083938e 0x1c34485891d0e06)) (q (w 0x149205ac3010e16 0x257436e82930bb6 0x33630087530e9e 0x209a0a1c5e902c9) (w 0x14fc2d1823f0956 0x16fc2dd88250a6e 0x2e6c40d83bf14de 0x271c38882a30dbe)))) (q (q (q (w 0x208441482d10b1a 0x247c260415f802e 0x12340b2c58d138e 0x93413c416785a6) (w 0x3f41f482930182 0x2bc0ef85b51196 0x23442ac806503ae 0xa8c5cd88a314de)) (q (w 0x5c461885b0212 0x1c3c32f870b1216 0xb3c4e387110dbe 0xf4033815f02ce) (w 0xa1c0f5815a80cb 0x133c29081110512 0x184c256834308f6 0x3cc07c81f512e6))) (q (q (w 0x44630083d30a6e 0x16c1758a730d59 0x130c0ad806d1262 0x63c167811d023e) (w 0x13642df88e3140a 0x244448586010a72 0x197c38686d70e16 0x1b7c53785890e1e)) (q (w 0x16e16789c70e22 0x275c2ac89ab15dd 0x4763448435088a 0x57e02681e9128d) (w 0x18ec15184051339 0x208c0af816b8d12 0x20844098199023a 0x19401e80170212)))))) (q (q (q (q (q (w 0x31404188be82e7 0xb3c00b84351136 0x20e3448109023a 0x42434480670249) (w 0x2b54463411d8106 0xb8c0f4815f113a 0x69c46f4125809a 0x215c26c8345077e)) (q (w 0x494426885510b2 0x2e6c2668537085e 0x24540b5899d1746 0x19c31d82a30e56) (w 0x63c041811d0d12 0x19601e806502e6 0xf403281671021 0x110c21588908107))) (q (q (w 0x172427a411d877e 0xb8420780a10632 0x16c1f280c10192 0x6c450281110b46) (w 0x210441f858909b2 0x20d41da826b1166 0x26a436f8769023a 0x1c4c48589110dae)) (q (w 0x271c385870d0e22 0x11141e989d70a6e 0x1f044188837105a 0x63c03380171076) (w 0x16e344863b059e 0xbcc25c83470cf9 0x95c3378095092e 0x1a2431d806705b2)))) (q (q (q (w 0x16c41e815f012b 0x20440c780831086 0x5c032883b105a 0x247c0bd403d807a) (w 0x2bba02dc2e3059a 0x2c4c31680ff0ab2 0x412032c445086a 0x2d940578bb51356)) (q (w 0x123453d40838546 0x20e22280828143 0xafa064c1990601 0x41600781bb091e) (w 0x90a055c0ab0da9 0x44625c846d0712 0x28440e981db0625 0x57e4fc83c0824b))) (q (q (w 0x13f20b5c1d30629 0x1a642e9870d1352 0x17dc0e4859115c6 0x5ae0ed816a82e7) (w 0x91a0c6c2e31601 0x10c50741a18c16 0x36e06d8130834f 0xf20ddc5911411)) (q (w 0x2e6c19f41dd83f6 0x15241f841e988a2 0x7b622289b483d7 0x16720f7c6410cdd) (w 0x20fac37d0712 0x111404f41f78c76 0x876228899c83fb 0x1134013812114ad))))) (q (q (q (q (w 0x74c43c81748477 0x2a20bac26703b6 0x21f2121c44b0c12 0xb840b88687012e) (w 0x1cf4485828f0526 0x5c407417187d6 0xc1a135c8c504cf 0x2c22143c193059e)) (q (w 0x125c4ef42918b4a 0x17d412c8a848577 0x214a166c60f07a6 0x118c26f42ef83ce) (w 0x22fc33e807d0b2e 0x15e45a88881122e 0x19b417082f105e6 0x22a41ef87230cde))) (q (q (w 0x19c32385191186 0x24a408980ca85ef 0x12c485891114ee 0x2b9c056870b0e1e) (w 0x1b7c30940ad8a82 0x271c0b2871108f2 0xb442c680ad05d6 0x1f6c43f88a705ee)) (q (w 0x1c02056c03d0a82 0x34c07c80f504a2 0x24a4147879311c6 0x1c3c485891114ee) (w 0x472065c5410e16 0x6e433f40d38332 0x214a07ac647056e 0x95c01e82ef015a)))) (q (q (q (w 0xa7c04d883a815b 0x17d2056c109015a 0x1e6c0d981af14ba 0x260413a8277005e) (w 0x2b440282a514ea 0x2b6033864704ae 0x64c14c81d10029 0x27c4338810b0862)) (q (w 0x2b64240876f0f12 0x17d40af89070a0a 0x123c1be838908e2 0x54417082f31432) (w 0x19c32382b7057a 0x9d4017898114ea 0x95c15282770182 0xe242728adc81f3))) (q (q (w 0xf2c08a876b045a 0x112c22987870fa6 0x121c0cf8133085e 0x10403e8085010e) (w 0x6bc56c876f0086 0x9dc0df802f01f2 0xa9453a898104ea 0x19c323851904ae)) (q (w 0x15d4116402f815a 0xae42fa82f1015b 0x6bc56c80b3016e 0xa3a059c64704ae) (w 0x1c34485891d13ea 0x2a8a05bc2ff0e16 0x44e2fc88f7123a 0x163408ac2d50981)))))))) (q (q (q (q (q (q (w 0x54630388e8823b 0x36a0afc33906bd 0x1b2c32741d18056 0xa3e324864a845b) (w 0x2a3a177c5291225 0x108404f42f78a86 0x1a941fc85f48603 0x14c104430b89c6)) (q (w 0x2334032884480a7 0x5c084803d118a 0x8cc1cc84f88413 0xcac47c430d8b26) (w 0x18ec4f6430f8662 0x7e422880a486b7 0x103c00281d0814b 0x123408e4005867e))) (q (q (w 0x7040e388f283a3 0x71e2718a4e8383 0x17dc2c2854509e9 0x26a40e481ba86bf) (w 0x155c4bb4363923a 0xe4e04d803c8703 0x221cbc8411016 0xe66564833b1426)) (q (w 0x19421cdc35b0001 0x202a1d2c2af126e 0xa9446b88c100fe 0x2c5203fc297161a) (w 0x1fc13e827504b2 0x1fe0aa88d505ba 0x37c46080171015 0x64c0ac43a981da)))) (q (q (q (w 0xacc1af4159891a 0x13042f187af0ba6 0x10f418e85450b0a 0x12141f084bb1142) (w 0x1644086435f919e 0x3bc13e410d85a2 0x4e609c82ae8783 0x43e14e8a45021d)) (q (w 0x9f413a85f10061 0x23244878a588063 0x1c7c0f189da87b3 0x131a1a4c349007e) (w 0x16342df42cb8596 0x18cc23c864e87bf 0x209c0c985c487db 0x11d416082dd1142))) (q (q (w 0x2734336842f08a6 0xb8c344863b133a 0x202c152885910de 0x23521f8c8d7002e) (w 0xfce2bc83f10b1a 0x121442c819313f9 0x8521fbc86f0bf2 0x15640eb800716f6)) (q (w 0x209c1d4869d14be 0xa94033885907ee 0x230443780171016 0xfde52f82fe842b) (w 0x1ed438a821506be 0xb1c31a85f90ca2 0x202c42c886f05c6 0x85646083f3002e))))) (q (q (q (q (w 0x11d42438ac5104d 0x209c0c9877687f3 0x1d9427c81bf00fe 0xfac3a1874111fe) (w 0x1f2c29b85fb063a 0x22841ec83cb085e 0xfe4152899d08a6 0x202c46a86890c76)) (q (w 0x209a1ecc8d7002e 0x233c284807f1406 0xfc422988a107b2 0x85446a87cb133a) (w 0x5c40582a507e6 0x216443782e31182 0x2d74570407f91ae 0x15644508a5f077e))) (q (q (w 0x21bc17185370aae 0x2c1c559421590b2 0x25d4226880b1142 0xb8c10a8625122a) (w 0xb1403f806710b2 0x9844ce421590de 0x26441fe8403136e 0x186c336878102ea)) (q (w 0x236c10a8579139a 0x1a2403f80670fd2 0x17920bac8d70c76 0xe5c5758a050706) (w 0x29fc14b85371016 0x2284226899d13ae 0x26a453b86df14de 0x1c3438787111216)))) (q (q (q (w 0x22c444583030e16 0x19c42c82e3049e 0x21bc162819300fe 0x1a240ba88cf0b12) (w 0x11144f2882711ae 0x21640cc89471192 0x21dc405886f0586 0x235c033807f0d12)) (q (w 0x11d41d4809282eb 0x23240b38165104e 0xb1c03f8199128e 0xa6c437817511aa) (w 0x1210ac8591016 0x39c15280a51532 0xb8c1fb40a588a2 0x1a8c3da871510b2))) (q (q (w 0x21dc3ec88cf058e 0x8543f4807f00ce 0x21bc0ba88d50c6a 0x11d40c184d087b3) (w 0x10341df8135095a 0x228405280610846 0xf645b289ab1532 0x233c35187b30ed2)) (q (w 0x11444ba88770fb2 0x18d410a82a501ce 0x1fc0ba88d5058e 0x1863f4886f00ce) (w 0x24c3ec86fb120d 0x21dc3e2835904f2 0xf4c2fa82a501ce 0x185203fc2570c8e)))))) (q (q (q (q (w 0x1e1426b844505a2 0x191c1e985f50106 0x1fc467858504ae 0x235c3f4806100ce) (w 0x209c246845a82eb 0x17dc2c281750752 0x202c0cc88590536 0x18403388d700fe)) (q (w 0x1e020bac8cf0fd2 0x1c9c33684970ad6 0x191c16c86890cde 0x59210ac06111ae) (w 0x2a141ecc2d108ea 0x85446a817509ce 0x17d403f880b0536 0x21643f483d3088a))) (q (q (w 0x235c323806704ae 0x2a1c405407f80c2 0x1840b2828702eb 0xb4426087b50e2a) (w 0x27a452f42158b1a 0xfc60308257052e 0x15451a43f3842a 0xfe607e819907ef)) (q (w 0x1fa427389fb07e5 0x19c46b86470bea 0x1df21f9c06104ae 0xaf4310814b15be) (w 0xb5c34a8a1504ee 0x13bc1c486fb0ae2 0x191c2fa8a4913f6 0xa5c02843fd84ae)))) (q (q (q (w 0x17dc030825704f2 0x197c38786988807 0x202c1cb829b07d2 0xb4c20180c101ce) (w 0x6cc34a88270326 0x232442c87e907fa 0x235c32385f500fe 0x233c030825700ce)) (q (w 0xfa646a847507e6 0x1840bd80c902e9 0xb5c14388268193 0x1c5406482e1056e) (w 0x17d452484c10f6a 0x95c03388d70c8e 0x233c2c882d100c2 0x297c052880a8193))) (q (q (w 0x1fc08d87e915fe 0x6cc0a58ade814b 0xb5c34a8411057a 0x191c2fa87e90752) (w 0x18412b806711ae 0x5d4246882682eb 0x17d452480a50192 0x95c03388d70c8e)) (q (w 0xfe41cb40c980c2 0x10bc22883f11016 0x2a144fd88a105a2 0xfa406484e70df2) (w 0x95c42c87e90bea 0x18446b864700ce 0x32646a807f1192 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17046904950),(2,4624924244414942749162676090511508),(3,1035953819719245957),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1134996176338190460),(11,696345),(12,107598936367221066279755812),(13,10920940896786378440709),(15,742845025585981371575290789904),(19,8449568162993812078744),(20,102815679881300),(22,66498742336053757865033852),(23,9408794344079517491303),(24,70126147101307335890895012),(26,110512261234745),(29,10330573028833030774791),(30,140191490965529),(31,3763460089245669244944),(38,1523770),(40,37783211962496406251831328),(41,89464347903043452390391825),(43,9740061028098951421956),(44,9740205143287027277828),(45,4612208468423514447901),(47,14020376762668884590700),(48,15436562534),(49,1477307135037210691),(50,1153039716402405528),(51,247),(53,846769648879960088),(55,42540468488697423790911684937958965405),(56,11068532865973251973137),(57,66498447197149730050310276),(61,14351918195407746891782),(63,126458267344998),(64,631424986976058851116046663832),(65,1108003720128700568),(68,4612235514213554626633),(69,12101528031499435712580),(70,837765198806908986),(73,120960709206164),(74,1148557007563432123),(75,32039854998548797636984838),(76,1022565072027804383796517068825),(77,140199075184697),(78,32702258914241896325796158089501491219058447663108),(79,14362935495),(80,12987070826228356481053),(81,111527760786504077349011494),(82,1035953272915804217),(83,35062317153073605418131476),(84,1108011416911421593),(85,1022575349041176426088159682579),(86,124806248095906),(87,127557778972856),(89,5172623572256917739579194020511876),(90,2535588435188857807324078368096278),(91,309520676527503866013996736550),(92,10403119255),(94,117661972979867),(95,139654956654749),(98,140752857923753),(100,1135033564230467686),(101,3579430234756500935457362231647541717108916230),(102,849260116210154832831204081686),(104,139100771778708),(105,7464560636522174311125489325375513),(106,101166076862611),(107,3800421132487614603289),(109,65289890294399977131229320),(112,139102516387993),(114,959382182840967301),(117,68727463149597),(120,16980598869),(122,633902378211949150003856367794),(123,139653681987788),(124,77077507349486061973872725),(125,846786653651262990050518097945),(127,15436677319),(128,75564874330933331311698067),(129,118208842637459),(130,619038634411056911275171012764),(131,250091696476507760027194957894),(133,16912539709),(134,114861087508183984873709636),(135,266419146334469821298333342399438009016295585829036048),(136,4990042283833382128993995756683422),(137,126035128795223068785475604),(138,1711436585126035485),(139,619044376808808180898703138979),(140,10201653305),(141,15436792007),(142,208915598639133),(144,2023623),(146,8523427203479959560338),(147,1582191373794627758048966672064521),(148,17181942011),(150,65289853292827638014066824),(156,777463219196383572383053897757),(160,8523427204579470934178),(161,77078282319927483605622948),(162,89070643503128),(163,138546787115067),(168,15503794329),(169,563017031415742496),(171,13422731336),(172,563013729122713629),(174,7707880214426309588247161948782652),(175,9298235503768052998277),(177,10920801285197929938969),(178,563000534983180313),(179,68723235069977),(180,1053963823134769180),(181,1031440324218732678),(182,1585317652275126295),(184,57676790769829528543724246088639984756284139876063196456527322513188302667782),(185,4612140919377174536217),(188,1333122118241820708),(190,3991974965117418967746239495816759563348213764),(191,138548666146840),(194,703177749821822150881258446868),(195,15436816583),(196,4612149944718102700070),(198,11437445228900892729385),(200,28413151290654606619811865),(202,12013568058),(203,69294061646991877028222879037397377030),(206,140753998782633),(208,77077581330138583144923301),(209,70126220906306276448059542),(210,15237560108917600051250),(211,972878684850651271),(213,140752992272585),(216,202317522337893),(218,11476992167),(220,16040902827),(221,114861087508177387602280484),(222,8338788606713825362083),(224,2150158270771006118232481115291654),(225,13208364209366676987945),(227,1062976521021759652),(229,4058752114561974206496),(232,25502392349),(236,23576857594766550171230217),(238,140199074398233),(240,262472003526792244405626601478),(244,4990037327539273413441589819375748),(245,13134644785966536532009),(246,120960709206212),(247,1153060607593251003),(248,33249445000048516228841545),(250,15906668763),(251,139105066492022),(252,127007888580761),(254,119311307440327),(257,9224480051020600803506),(259,1535796199658586172),(260,1152968787365265433),(262,59546385810566066260443269),(263,9298149886439818182740),(264,1148547113166889158),(266,1035896640617807928),(268,13614260143429065211996),(270,1148557007496085657),(274,1477220814649892889),(276,5192923331761646590901454976131206),(278,2535603292888878169754542287847492),(280,529870376669163829950157144080),(285,9445764407165436887192),(287,127557644640440),(288,1261048030589820948),(289,125908511170713),(291,74357498236005667501834405),(306,837758600931737658),(307,17046896725),(309,17047388312),(321,89070979162136),(322,207996898847158477818741964804),(323,21475295261),(325,609131789255712101704511185042),(326,11437260579666835849238),(327,1130529414847176891),(328,13208400240362920927302),(330,11843088949288445984790),(341,89070979162196),(345,3449189),(346,855787295844155546),(349,9335106465120168116248),(356,94905178124557991190700058),(357,1711436586065756219),(358,619039843447692114280826183814),(370,97867877523589),(374,163284725334096),(375,619044377214704112213654282418),(379,89464311009555304971288601),(380,77380587633865029909782733),(384,122610110759111),(389,633900867054679156759169900722),(390,107605466460576114031427620),(391,8634058128326315778182),(392,887298196832829572),(393,109412279795844),(394,950348591616016516),(395,1022406185653944452),(399,175925887434769),(402,11953868503918762827780),(403,11953940561512800755716),(404,11953940565911115702276),(406,1139539363417989148),(409,609131789255725619103550439576),(414,76473118411316372855619747),(415,68916741670855888258367620),(416,1026937276964839556),(419,633901773896685379813031510194),(420,231980319589172244831282859611046832278760608906657796),(422,9371986446866684903622),(423,3825647641),(424,1040453574143320214),(426,1333121018797301798),(427,11843278125213015277609),(428,139102516633753),(429,140204712886460),(430,31435539694226418755174408),(431,569521333078681576699694063676),(433,15385147564608570490921),(435,16912957501),(438,7969952816526265753753),(439,7969957324525483360392),(443,14942340130748496445506),(444,61151627845711602517488034102131687456),(445,923326993851793540),(448,1031441426146427028),(449,195721056526377),(450,986377388634980484),(451,1058434982672908420),(453,128657491853447),(456,14020088509750462349341),(457,1148510823912898585),(460,626466878999102127934845124741),(461,1139531664621510774),(466,2535603292888877980580815332327450),(473,9076816020391130185906),(474,128108607373352),(475,20771662175345689855908208085115109412),(476,309521886338983391504942833724),(480,959370087072301189),(481,33249260465046087335747601),(483,14027423888),(486,37783433278387097147244564),(488,118210990375081),(492,121504423936025),(493,55531042054180),(495,202318528970832),(497,12618036868861838139465),(498,140204713033918),(499,4612095894377695051836),(502,1711436585663037531),(504,1035953818309541945),(506,97867541979284),(507,217899512024296408331099250710),(509,267426483803831300830433296401),(511,386269332112014665571836854288),(516,1044961020786016419),(527,463903200903503904),(530,999917878962077846),(531,767558491764070840328545255471),(533,202326179381328),(551,1040457421158686884),(558,636378257774015594384877756566),(560,8375812720143709257879),(563,9445881518899032973502),(567,633902378470293669814797303986),(575,563009332955447325),(577,9335178527111715979421),(583,122606016749714),(591,103065464543666207076425796),(595,138553297895580),(604,122610177982622),(605,1026937276763283609),(608,1711436585126035516),(614,15436791927),(624,14905446649199623692322),(630,990910679573217413),(636,13134568226422339960868),(637,115154538146259426014183446),(639,1139511871800786972),(640,4612149935922211119145),(641,9076843046387611910310),(643,37782916823603375633932348),(645,202317522083881),(648,4612235514213554421796),(651,8707908163813372436644),(655,125906699354275),(659,70126147164364328548991108),(660,9224480046622621474994),(665,70125667436420721076666500),(685,563017030543646761),(694,3800308532600990146592),(695,8744815141316982169778),(699,9224444023324234522794),(701,14610312254268725903426),(702,287230502265566440626716278852),(707,106691540900119108827791428),(711,1711436584656150588),(714,124807187726484),(717,16913375460),(727,131407344877742),(728,76775866397583089350754502),(729,4612235513112633614396),(731,37783433323423093421129801),(742,1148522920890466438),(744,125358553669749),(751,55531042054185),(752,4612149944720049119264),(754,421969742677092898114105378711087295365124),(777,911156513748556164889131073542),(780,118211795386461),(810,9445881518899098804279),(812,139100771778724),(813,1153056758832636057),(814,16980599013),(815,3449113),(820,9445872513899741094076),(825,9445881521099734106207),(833,1585389670287089696),(834,8560284664479895593158),(838,14351864145614343290884),(839,140752992248009),(840,14499438098204019703812),(842,117110539059357),(844,175925887311897),(846,562996686625374263),(847,97020097332607142351749161),(848,14462598659850004201478),(850,140752992379096),(851,84627500849882924891447316),(852,102816686514329),(855,3350793),(857,3219725),(858,391846156889939993),(859,14362271847),(860,1711436585125912636),(862,127243944051482240049889330),(864,1441184868859093017),(865,12013568054),(866,8523427202930136629416),(867,202326179414096),(871,1031427680707567764),(872,1031448572636504228),(875,3416349),(877,3547421),(879,3481969),(880,8449599694786998206597),(884,954866486438207572),(885,92366963531816),(886,3547433),(887,3186987),(888,3219755),(890,93694961032856553415655449),(891,3547437),(894,170978219360312),(895,103366643875988),(897,1711436585864364092),(898,3383611),(899,1585318751787098144),(900,89070240825423),(906,3547457),(907,3219781),(909,14499618272979467206722),(910,3252549),(913,1153060609606656188),(914,19608344260406572436250161416688418884),(915,140204712763580),(916,3449161),(917,17181761705),(918,19275996696640531701773554442528407620),(920,37783211994028202860871740),(922,14610298737421724516418),(923,175926021677112),(924,900808995714924616),(927,3837386670532490240008),(928,3449173),(930,574461911299320599516529590408),(932,3383639),(933,563007133395173408),(934,292182262422707962825824403526),(936,756693807639068712),(940,14564253849),(942,139648849559684),(943,13134604257418516668452),(948,3514721),(949,1026909785281298532),(951,729668911339962396),(953,37783433390988084223017020),(954,69521130536906402029600793),(955,1585317652074143776),(956,125357748199465),(959,135255299793049),(961,127008962707640),(963,963859390498111574),(964,89070240825398),(968,729666712316706840),(972,11806195462790361358361),(973,954852191243370580),(975,486445940065509405),(976,12617851043),(977,66498779121444518171295876),(978,990909029164671124),(979,1130522268021661844),(981,1071983720075550921),(982,1711436585125773341),(991,563009332753924128),(994,12550643865),(996,1603350193733672996),(997,140204712984760),(999,202863922315296),(1002,125358687838308),(1004,9482734465303419494534),(1022,1130524467246309524),(1025,846786653983331405525146026057),(1036,1148547113099509926),(1039,117661166919752),(1047,851272692442398748),(1049,141304223989788),(1052,1035945572509343772),(1059,17046118425),(1060,292187098716354298092433571910),(1064,972894627433259077),(1071,66498890031626627358703748),(1072,1715940184417935396),(1083,140753998880921),(1085,32644834448723071877021704),(1088,131407546204334),(1091,564532698138107373520033136656),(1092,7379400247656378327068),(1094,8620633218177509302064873290203209),(1096,5192928283521803768374378596073504),(1098,175926021529625),(1100,1153061709318824029),(1108,141301472264276),(1111,1153060607123488925),(1115,8117540287063193190533),(1117,9224480048271284650147),(1134,12986917703841965408285),(1135,35667370430758769427873862),(1136,103374594954741094082338847),(1137,13208337187768711438383),(1139,15053020596840490975298),(1141,140751918268569),(1142,26598655680006154824630280),(1143,4612208495361750663223),(1144,1711436585663037499),(1145,2150158270771006118228631549427716),(1146,391845606865477657),(1147,3416405),(1149,1582191373794443236556237485244420),(1153,3166831055063687135480225824754870399061327878),(1154,2629929),(1156,125355601207443),(1157,3383607),(1158,2629943),(1160,3383655),(1161,1053968221517553861),(1163,954858789118541908),(1164,1108010862927224873),(1166,3416445),(1167,3121473),(1169,26598655680006154824630292),(1170,69823915664425224804401286),(1171,977391080570536008),(1175,959370086669648029),(1180,2535603293493636200440489587474482),(1181,140752992010409),(1182,9076798002144061595846),(1183,26296350451650197727739929),(1184,1148557008368713906),(1186,9335178530960543547549),(1187,3210003717242388480025),(1189,9076870067985375895718),(1191,12544348968460132958228),(1192,309521885785499997353873653833),(1195,1153060607526346940),(1197,13134604257418516668457),(1200,103366442426531),(1201,117110606332051),(1202,139649319477394),(1204,3121521),(1205,1108013065977659545),(1206,1108011416911683768),(1208,8560320693827207323812),(1209,9076770979996407218326),(1210,135255501217945),(1212,9224480046622352752787),(1213,382846104662147101),(1215,117657945694232),(1216,103366442295443),(1217,140752992379064),(1218,233100626173977),(1219,53171269989667405922270525338964910086),(1220,3416365),(1221,9445872513898667016349),(1223,2150158270771006118235229424582662),(1224,1139539913710534820),(1227,9298118381036656295997),(1228,1139531116745236628),(1229,140751918506168),(1230,140204712853688),(1231,1044961021927170211),(1232,85836869409364773802557460),(1233,990912329042010260),(1234,9371905359531524563109),(1235,97867877613716),(1236,3416421),(1239,12544321954009664102473),(1240,194067829293088),(1241,103368729025237493704482898),(1243,619044377030187124733630783666),(1244,92369177747511),(1245,1441184870067273775),(1246,2353026940507877405001654125248580),(1247,1108012517295702182),(1249,1053967671761666148),(1250,9224214307853038731327),(1251,175925887434777),(1252,8523368657784919367830),(1253,122060220833990),(1256,1062977070912282820),(1257,1153049061446058137),(1258,7859141724053636825224),(1259,140204712984792),(1260,1441184869865938991),(1262,103367511432038939215175750),(1264,1022438076189417620),(1265,6936818042711980343359),(1267,68916741670855888258367625),(1272,125905155538984),(1273,1148548761561784510),(1276,140204578537635),(1277,75566940483363176556175494),(1278,4612208486565657632800),(1279,69218973125754596944412806),(1280,103367511432038939215175702),(1281,382846104662138909),(1282,202317388120081),(1283,14352044320389790793794),(1284,940942028867007175288410308644),(1285,563005483657953316),(1286,8560320698775009304709),(1288,1040457422299799716),(1289,1139531116543770772),(1290,77380661420849021799055574),(1291,6088155213235491242012),(1292,121506639339669),(1293,37783433390988081270030361),(1294,89464311135656095477211172),(1297,287234733911821992300862840868),(1298,1144031956787470359),(1299,977366891314708508),(1300,563013729055604791),(1302,828760198978150533),(1303,1040457422434017446),(1306,26598581893029859986423816),(1311,8560320698774203957381),(1314,10920940896786378334213),(1315,17046896673),(1316,126459139874987),(1317,4605452375014514296856753885502471437377937433),(1320,959355791273533464),(1321,116561655005265),(1325,534845713388860324655253291144),(1327,126455112319033),(1328,135253420482713),(1329,4624924243810295344893577338617988),(1330,1031427681110139013),(1332,68916741670855888258506900),(1333,1108013065172353177),(1334,1107996021601149081),(1335,24696889417),(1336,17047404663),(1339,3449129),(1340,9445872504553489260728),(1341,1585317652275470368),(1342,31434285171493325225852936),(1343,140753998905497),(1344,19608222541185615862841066156418711620),(1345,170160459457165865915790555440387025461254),(1346,8117540287063797284998),(1348,16040419490),(1349,13134824933800324931652),(1350,202317388120137),(1352,9445881521099732934719),(1353,1026923529646145564),(1354,9076793500193768792262),(1356,7859263336088056529030),(1357,8154447273364238590130),(1358,4612172447323345100825),(1360,8781695141208057897161),(1363,9445881521099733065823),(1364,129757876101284),(1365,68912572197720843518025753),(1367,127008090030249),(1369,3984965134418845335577),(1371,74356907868128918665101461),(1374,140752992264393),(1379,1053962173263708200),(1380,1139539913710731452),(1381,1139529467276230813),(1382,12544308437712955416596),(1383,125908511432888),(1384,202317387866153),(1385,2109588493153162220784929458012168),(1387,193519952715808),(1388,75566940325728392431321220),(1389,24696913999),(1391,887299847174111366),(1395,175930249560120),(1397,89464348029144241956659205),(1398,10920940896787317989411),(1400,1062976521022021796),(1401,202317388120143),(1403,12544308438262711230531),(1404,117110539223197),(1405,193520221225039),(1406,1333105624627839001),(1407,466969),(1409,972895731307823254),(1410,109962437927015),(1411,126457260343401),(1413,31435797822530014591320072),(1415,107598678076774687773073476),(1419,8523418200130002264198),(1422,1126035161941237907),(1423,563005482718273561),(1429,468422745060352008),(1432,4612235521360581492796),(1434,59157542118928731860879056489618776132),(1436,8560329705973257404578),(1438,309521886338983395354844201020),(1441,7969952814327645110425),(1444,37783211994021603643424800),(1446,1022435876964696212),(1448,32644797613771822868127785),(1450,4280108551391330885673),(1452,1711436585662898236),(1453,3023169),(1458,135254427377833),(1459,1441184869865938975),(1460,115154685855335948302827570),(1461,138550948356150),(1462,37783433363966485653487676),(1465,990910679572963476),(1468,2048741269480695367717670613098518),(1469,135255501119641),(1473,1112507869512106132),(1474,309521886338974380458202824784),(1475,99135717634043377827258376),(1483,1108013065977798840),(1484,1711436585663029308),(1485,1108002619811889321),(1486,1657381293090267177),(1487,12544348968460132843540),(1489,1153056759906500777),(1490,1657393389329227856),(1494,124825944802264998270779430),(1498,1108011416911544489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2487440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e401383f71141 0x42401e80fd03ba 0x64c464811b10b2 0x1fc46b88d505a2) (w 0xf5c0b58695104e 0x5d603087e90192 0x5d20bdc7d910ed 0x1fa40bd880b0536)) (q (w 0x263a0bac06710b2 0xbac17484790c62 0x2d45a48a1b077a 0x106a05ac1991506) (w 0x242c3a488e10692 0x1c2c02a804f0096 0x66421c89c7146a 0x216444587e701fa))) (q (q (w 0xf2403f84cd1192 0xf406488d505a2 0x32646b8175014a 0x202c3e28159104d) (w 0x2942fb82d10192 0x18446a8175119e 0x235c030807f012a 0x3e407180b280ff)) (q (w 0xa9416c80d10cb2 0x9cc05980f8814b 0x271418140b381c6 0x1c3436d89a1026e) (w 0x10c44a781130e8e 0x3260c984870796 0x228452f85570975 0x14dc2c6879f042a)))) (q (q (q (w 0xa94464844b0c56 0x23543e28827090e 0x230400b880b014a 0x18403388d700fe) (w 0x6e434340d18fd2 0x32405382b1095a 0x9d406883cb0862 0xb3c32380c10166)) (q (w 0x95c15287c5104e 0x19c05288d50bf2 0x5c40587e900c2 0x29e46b807f1182) (w 0xb3c52f83f106bd 0x29446a87c5104e 0x1fc46080171016 0x1fa4030806711ae))) (q (q (w 0xb3c0ac40a7814e 0x23542fc87c5104e 0x235c3f48067014a 0x1fc46080171016) (w 0x1032030c0a700c2 0x203fc3d3088e 0x18cc1e640a58d12 0xe640a78072814f)) (q (w 0x2860c980a08167 0x32626184c91691 0x2852068c9b114f5 0x29ac58340f98d12) (w 0x18d416541138a6e 0x97424782b8826f 0x97c247414f801e 0x53c54482b7056a))))) (q (q (q (q (w 0x53e323867f0d02 0x5665408aa70e49 0x1e6c22980170289 0x1f943038502828b) (w 0x1142a185490fd2 0x1fb20bac537008e 0x10c431780f10b6e 0x177c3cd41b98796)) (q (w 0x34005800308a2 0x1fb4280826483bb 0x1d743e381f70c8e 0x7de00680030016) (w 0x121405b82c1005d 0x1a1c3f682e105ea 0xa6404381f701f2 0x12e43cd80670eba))) (q (q (w 0xc3f08603010a 0x1f1c0f3800d0016 0x1f9436280610b5e 0x11c228844b03ba) (w 0x7ec1bf837d010e 0xa0c0cf40b78fa6 0x67e1528133034e 0x10402187bb016e)) (q (w 0x2de006808500fa 0x1d94046864706f1 0x197c17082e30dbe 0x66409188ed0d9a) (w 0x21c042807d077e 0x34001800b0eba 0x10ec3e380fd00ce 0x25cc0d3c7e1011b)))) (q (q (q (w 0x1f1c14c80470086 0x1f4c02a854b00ce 0x21405b8017122e 0x69a0eec07d010e) (w 0x21400b8917088a 0x1540ee807d010e 0xa643e9854b016e 0xb8449140b78f8e)) (q (w 0x17ac06081990d0e 0x12e42d780fd0872 0x154c3f0840b0826 0xda41b58973073a) (w 0x5c48b832b089a 0x1f402380410086 0xdf43e38087010a 0xc005875d06fe))) (q (q (w 0x67a0d3c067001a 0x21403e80410086 0xa640d387bb08a6 0x2de05b800d0f8e) (w 0x2c299844d0289 0x11c020800d0006 0x2bfc01e414580fa 0x34001800b0eba)) (q (w 0x1041258212833f 0xa9c043807d008a 0x16a428d8170834f 0x18bc2ea86330c62) (w 0x22439681f10bae 0x1f3401b84850b0a 0xefc26c87c70c02 0x22618e85fb087a)))))) (q (q (q (q (q (w 0x18ec4ce844b01f1 0x11444ea8a5a81f3 0x21403e80410086 0x178417d850682e3) (w 0x16140b8879b0112 0x1f943e980f90fda 0x15642ae80610b5e 0xa9c0d385370aaa)) (q (w 0x1d74033819f0f76 0xc00580b70f86 0xdfc1be8087001a 0x254424f83ea8113) (w 0xc742fd843d090a 0x11430389be816f 0x5d404640f9808e 0x42408c819f00aa))) (q (q (w 0x4664c18060811b 0x46a07fc51901fd 0x138c030411b8a32 0x7c6274806083bb) (w 0x182109c52b00c1 0x14b403042158a62 0x97629a80608497 0x182132c5190b5d)) (q (w 0x154c03042738a9e 0xac62aa80608507 0x18215ac55100c1 0x183c03042cb8c0e) (w 0xcae305806085f7 0x157a1a4c54d00c1 0x13ac030435f8a32 0xde62d5806086d7)))) (q (q (q (w 0x1821bfc5ad00c1 0x7cc030434b8696 0xe5e352806083e7 0x1821cec9c900c1) (w 0x68c03043a9945e 0xf3650880608347 0x1821f4c88d00c1 0x2af403042118422)) (q (w 0xfce554806087e3 0x1821fbcaf100c1 0x1e0c03043f99672 0x100e49d806087fb) (w 0x182202c68f00c1 0x117403041418282 0x10862d880608817 0x61a211caa100c1))) (q (q (w 0x1cac03041878a32 0x7e60fc8060885b 0x18221ac7ab00c1 0x206403043b5876a) (w 0x111e4e88060887f 0x18222ac5191071 0x1b14030445b9296 0xd361a6806088bb)) (q (w 0x1a123c24700c1 0x113c03040078a32 0x11a64928060889f 0x182236caaf00c1) (w 0x2c5c03041ab8356 0x11ce28c877488e3 0x8a217cc2f900c1 0x146403142298a32))))) (q (q (q (q (w 0x11de28c888080c7 0x3d2092c12500c1 0xc2c03040f58a32 0xb3616680608617) (w 0x1820e3c1c700c1 0xd44030415182a2 0x44628c811086a3 0x29220d0c1a100c1)) (q (w 0x1464089447d8a32 0x1f9407c80608227 0x1041e3836880c3 0x3e6044807d008e) (w 0x21c0428017122d 0x155c1a0436980fa 0xc22989d301f2 0x168c0e540f98112))) (q (q (w 0xbd40c182e30cfe 0x37c354812b009a 0x21c04280410086 0xc033875d0f8e) (w 0x1d8a1a0c00d0016 0x121c2bd8a7b032e 0xd043b781930f3e 0xe2c22b8645077e)) (q (w 0x1f5c01b8061087e 0x22402380450f9a 0x1f1c14c843d02ea 0xc005875d0ea2) (w 0x2eb43b04045801a 0x121c4488a7b0b46 0x7dc1a0876f0326 0xa6421e8175077e)))) (q (q (q (w 0x2c00180670eba 0xd143e381e7001a 0x1d443e38603008a 0x116006800b0006) (w 0x1ce402288eb0f0d 0x21c042891701f2 0xc1b4879100fa 0x1e44152800d0016)) (q (w 0x2c001800d06d2 0xf1c2ab8a62808b 0x5c3c88453028a 0x10400680030016) (w 0x21448b8089008e 0xf7a044c07d010e 0x132c3b380f98dbe 0x10c2258425095a))) (q (q (w 0x1e4421e8175008e 0xefc00a8485002e 0x65e006800b0006 0x10402182a50261) (w 0x28406f876e8263 0x3041f787410eca 0x121400b8791087a 0x2c00180150bf2)) (q (w 0xb4406840a1801a 0x4c4310812b0306 0x65c3c383cb0142 0x1e443448015090a) (w 0x10f414c80170eba 0x245c02280890e72 0x21403e80410086 0x2c3a887c7010e))))))) (q (q (q (q (q (q (w 0x42a022c003001a 0x114409640898c9a 0x64c0cc876f0f22 0x2c02080430306) (w 0x1e1a050c00d0006 0x1c1c25689cb03c2 0x1f3401b80d10912 0x34001800b008e)) (q (w 0x22418387130ed2 0x25cc3c3410b8142 0x1e440858451086e 0x79c17b8b9d00a6) (w 0x16fc2b1858500c2 0x1c4453b86df0a16 0x22405083070e1e 0x11c021829900ce))) (q (q (w 0x1d440ba80450f8e 0x34001800b077e 0x10dc581878680a7 0x2c0238043085e) (w 0x2c0a030c00d0006 0x2260238043088a 0x54052808d0f21 0x2243c3860300a6)) (q (w 0x340058003008a 0x1da4341408d8f8e 0x142c0e587950caa 0x19c09488910b46) (w 0x1f1c14c80a10eba 0x114030875102ea 0xc00583bf011a 0x14c00a4061801a)))) (q (q (q (w 0xc006800b00c2 0x114152817080a7 0xb040ca827480c3 0xfec51180b5037e) (w 0x161458f861f0506 0x151c00a81450bee 0x1f343eb80370d12 0x3f43a8829d0eba)) (q (w 0x1e1c3c884390f8e 0x184013876b0112 0x11c0298739008a 0x236001800d0016) (w 0x2254476804f0195 0xa7430187cd006e 0x1843c8843901fa 0x10140f380890f0e))) (q (q (w 0x2343a880a10f8e 0xc0298739008a 0x44201bc00b001a 0xdc32a84b908d6) (w 0x214050841f032a 0x9c04487510f8e 0x19c202804700c2 0x1ce4022875d011a)) (q (w 0x2c006800300a6 0x1160cf8790806f 0x2c1588047834e 0xdc0fd800d0006) (w 0xc005804680a7 0x11e01b81fb001a 0x5c400a85e1122d 0x4cc0c1875d133a))))) (q (q (q (q (w 0x21403e80410086 0x15643b58053010e 0x2c023855d0e72 0xdc153800d0006) (w 0xf2c0ac875c8083 0x245c1a2831d0372 0x114430e86170f0e 0x1f4020842f0896)) (q (w 0x1f1c3008087010a 0x15643b584d90a6e 0x157439c83bf00a6 0xc0058037008e) (w 0xdc0fd8045001a 0xe0058003001a 0x2dc2ea85d90459 0x17e42a2831d0b0a))) (q (q (w 0xa2c214400b890a 0x2504134835a801b 0xc5c00b879b0f46 0x7ba01bc003062a) (w 0x1114006404185b2 0x103c15584a88087 0xdec188838510be 0xc5400b879b0c9a)) (q (w 0x1b7c5d240458006 0x1b342a583bf0ed6 0x35c09183f90692 0x113439c819900aa) (w 0xf40fd8317008a 0x10c3c380fd0eba 0x42400b879b00ce 0xc3c48313062a)))) (q (q (q (w 0xc4c02187870872 0x5c3cd8109062a 0x1d42022c00300ce 0x1d74022829f0136) (w 0x23d43c340458212 0x1b0c01b8043065a 0x4241c38313032a 0x250403380170f36)) (q (w 0xc5c18a8045002a 0x103a00ac0030eba 0xd242894037889a 0xc2e6404383ba) (w 0x11e0018314808b 0xc42029c003062d 0xc42f40618006 0x21600187d880fb))) (q (q (w 0x1e8a043c00313f5 0xc54c40898006 0x26e00189fe811b 0x2a12050c00308d1) (w 0xc23840a58006 0x2de0018ad8816b 0x2b7a065c0030451 0xc18740d78006)) (q (w 0x44600182cc8217 0x5ea095c00302d5 0xbec2fa40038006 0xcf41fc412d87a6) (w 0x1d6422982a70342 0x7741cb81190692 0x4ce22981aa8263 0x2ce24b837d0165)))))) (q (q (q (q (q (w 0x22ba0a2c1fb0725 0x6dc177415985ba 0x8541fc86750a26 0x181410981a10422) (w 0x2820b5c1dd0692 0x9e2050c12501ba 0x4ac4b84125880e 0xa8c236417187ae)) (q (w 0x5ee14c82fe82eb 0x27c0e3815f0425 0x90c00385590da2 0xff43ac845c82bf) (w 0x96406b840e832f 0x114413b827d0be6 0x67e152898101ce 0x14a0d3c7590425))) (q (q (w 0x114c4b6405389ce 0x72e12b836c8373 0x7be1a6875907f9 0xd2c1fc800f0019) (w 0x10ec5c3400f8c12 0x664d4801883ef 0xe741a5868508c1 0x11141b585ef0506)) (q (w 0x10140fe86248453 0xeb41d8851c83fb 0x9a600b88a6845b 0x244420b85d90459) (w 0x2ec4db428b8e92 0x161426c88488177 0xeac29b8559115a 0x1072155c3b1075a)))) (q (q (q (w 0xec41d680fd019a 0x2d6c56d40cd875e 0x1f3c56d42cd938e 0x12141e5874c85df) (w 0x114422588a71156 0xebc1d683ab085e 0x1d840cc8ad6861f 0x3f442743118e92)) (q (w 0x1c22188c311083a 0xc5600980110012 0x51218bc3a30a2d 0xb4434c41458212) (w 0xcf62ff8802865b 0xac2098c6890261 0xa645a842ab8556 0x59616881648683))) (q (q (w 0xd5a0b9c2d102e5 0x18d41d2434d8a8a 0x32e065842c86af 0x53a007c283001d) (w 0x1134134406f80de 0x22e45bd89d71002 0x103a134c2cb0506 0xd2c1e982110216)) (q (w 0x20040c883fe86d3 0xebc1d6819f0942 0xdc403c807700ea 0x64623a837506e6) (w 0xeac08385d90e59 0xdae2fd831d075a 0x10bc2208a7f1001 0x5c098880086f7))))) (q (q (q (q (w 0x152c1bd836b110e 0x20dc2bc8191114e 0x1a2423a842d0cda 0x1e403b807506b6) (w 0x225c1ba837306e2 0x22e4195863b04d2 0xdae00b88008323 0x20dc2a5829f05dd)) (q (w 0x63c16088b9028a 0xdc41b982dd07fe 0xdd403a807900ee 0xbbe13488970322) (w 0x22ac24383cb020d 0x23ac453842f115a 0xa9443b8a7f0232 0xcac1d683ab0d12))) (q (q (w 0xdcc16e83ff1172 0x1d403c807706e2 0x9a444b819106ea 0xa2a0c8c2ef1002) (w 0x9a62ff83af075a 0x22e2066c1e70199 0x20dc151828b8f96 0xbbe29b81910a82)) (q (w 0x20da1bdc2a50515 0xa5c151884f019a 0xdec40084390516 0x3360c888ab0bfe) (w 0x10dc134878b0a15 0x15642ab8837112e 0xbbc45581910762 0x1e2c56d40cd819a)))) (q (q (q (w 0x8b626c822d1222 0x22ac2ff80cd115a 0x642066c19105de 0x28c2de42698a82) (w 0xeac427860103ce 0x64413483b1075a 0x23ac40040a3906e 0xa8c45c8689028a)) (q (w 0x9e2051c0a3019a 0x213a066c1bf052e 0xa0c1b441918c06 0x24c42784990c02) (w 0x22e4075881d01da 0x20dc0c88231053e 0x1dc03a85fd16ca 0xdd41b9837100f2))) (q (q (w 0x3ae22680a3116a 0x8a40f88a950629 0x34058800f0126 0x2d941e9834b073a) (w 0x8b2007c44d0c12 0x102438440b18a7a 0xdc07780dd04e2 0xf4c1978557159e)) (q (w 0xdc05888ac806f 0x18245b28837001e 0x3e0758109089a 0xde1d783ad0621) (w 0x3c455843901d6 0xb2c141862a801f 0xde21c80368163 0x11341978b830005)))))))) (q (q (q (q (q (q (q (w 0x172c59e40eb81ce 0x25d429b8585045a 0x3ac45685f700ce 0x20040cf81510582) (w 0x22d41d883ab001e 0xeac1dc400f8146 0x170405188b50762 0x3ae00788970b96)) (q (w 0xb32114c601109d 0x5d414b88370a96 0x3c44b8445015e 0x9a40c888aa84d3) (w 0xc40082290692 0x1dc03a80eb110e 0xdd41b9837100f2 0x1542a58b2a81d7))) (q (q (w 0x8c42228175106e 0x200422182290322 0x1d407582c1033e 0xdcc1b8807900ee) (w 0x3ae007889706ea 0x225c1d7819906b9 0x225c02a854b001e 0x20c41b4191801e)) (q (w 0x2bea0c8c8010322 0x14dc23a83190b0e 0x39c4ba807f081e 0x225c1d683ab0322) (w 0x64622283d3001e 0x21941ff829900b5 0x4d4427825702c2 0xac51688370bee)))) (q (q (q (w 0xcfc53482ab115a 0x25d4001807f081e 0x2004152819f01ce 0xf4c22281910886) (w 0xdc403c807700ea 0x28c45a837506e6 0x16e075800f112e 0x39c22882a50009)) (q (w 0x2a04428874c800b 0xc29b80050792 0xeac22880e712ea 0x10dc07583af075a) (w 0x3c44b805b1156 0x1401b8800800b 0x19c075805b1156 0x229c152836a800b))) (q (q (w 0x864579400f800a 0x22b411685850b96 0x17e429b85570506 0x229c05188b5090a) (w 0x19c5bd4037800a 0x229c01b80171002 0xc3c3154037800a 0x22d400b880100ce)) (q (w 0x3c00288a70146 0x3042ca850e80b7 0x221c2bc82c10632 0x2e14329857d129e) (w 0x16c2e585cf135e 0x2bec3b188f7123a 0xebc1d58485087a 0xdc403c807700ea))))) (q (q (q (q (w 0x229c2fc837506e6 0x3c05188b5000a 0xd22007c037112e 0x15f418e88870452) (w 0xebc1d58485087a 0xdc403c807700ea 0x229c2fc837506e6 0x225c05188b5000a)) (q (w 0x16e2e7800f006e 0x20dc3b386df0a15 0x121421e82ab15f6 0xdc44b800f00b6) (w 0x229c05188b50762 0x75c06a4005800a 0xde23583b2801f 0x23ea02dc0051205))) (q (q (w 0x1439a4075800a 0x1e6002807a80ef 0x1c6a03dc0050d41 0x14503407f800a) (w 0x3ae00283768147 0x17920c8c005131d 0x140be4219800a 0x8a60028a8282fb)) (q (w 0x49a116c00511cd 0x1404e4127800a 0x76600281d8813b 0x23ca118c005130d) (w 0x140e04269800a 0x16002810e8383 0x43e1e5843307dd 0x4420f2c1e503c1)))) (q (q (q (w 0x1c7403b4111816a 0x42145c32500ef 0xaae32e8ac90906 0x80a166c0670be9) (w 0x19742cb82cd07ba 0xa940cb42ef80ce 0x16243cf430f82a2 0x177c42243118a8a)) (q (w 0x1a2c07080bf118a 0xc645458278817f 0x199c20684130be6 0x23140cf80e708a2) (w 0x1e3441589a90622 0x16243458a6f017e 0x2fe46988a50a8a 0x2082070c1af01ad))) (q (q (w 0x138405541af85ba 0x11fa055c0eb04d2 0x1a7c17f4311877e 0xa8c5d143158532) (w 0x93c1718314867f 0xe242524315858e 0x4ec09e826886bb 0x51437488048277)) (q (w 0x2d6c181413d918a 0xb3c170819314de 0x544410814f1136 0x19c46287c5005e) (w 0x142e4821886d3 0x26a453b8383148a 0x1c2c386870f1216 0x11417e8853011e)))))) (q (q (q (q (q (w 0xb3c0c7814f05c2 0x151c2c4887f02aa 0x94c10c4005853e 0x82c0b182850122) (w 0xe0c27c8aed148a 0x26a453b8233061a 0x1c34387890b1312 0x151c0e485890e16)) (q (w 0xa7c3ed887f138e 0x271c1a6889a8123 0xb8403780f507e2 0x214c14f82570122) (w 0x226c1f884b88123 0xc141a68b510cfa 0x66417082f3068e 0x230c1ad846f0936))) (q (q (w 0x2084429809105a2 0xda4402829f000a 0x19c2c4813d1076 0x16462864704ae) (w 0x151c36083630e19 0x24646281451076 0x10bc2298a5308fd 0x2084048880514fe)) (q (w 0xb0416c82d71186 0x160338589000a 0xc0c38381291521 0x2460aa819305be) (w 0x6ba09ec5d1026d 0x21a416188c50122 0x132c2b48672829f 0x19b439184750b3a)))) (q (q (q (w 0x230c094814f06b6 0x1c5448e8769027a 0xefc3cb878d0f2a 0x10bc229889b14de) (w 0x21a403388c514fe 0xaba094c8bf000a 0x1e41708639027e 0x95438c83e50146)) (q (w 0x86c14283250b46 0x13e40d8821f0446 0x26a436f822f061a 0x13c02587051312) (w 0x1c2c3868711069a 0x16240cc89c71616 0xa7c2a381c90586 0x21a43ed887f009f))) (q (q (w 0x51441d88bf000a 0x4f60948805118a 0x20ec09e8b1f1185 0x21a40948805028a) (w 0x1645f88c5000a 0x1974094c2d90cd9 0x2604532879a827b 0x6344868736827f)) (q (w 0x11fa0a7c29905c6 0x1f1446188210b1a 0xefc0a7886905b2 0x24144e3418d885e) (w 0xb040c6880505ee 0x34a0c6c1e70532 0x29dc434878f0c8e 0x201402a82f70e7e))))) (q (q (q (q (w 0x226c0c6851f027e 0x189c0f385410aae 0xa6446281190c52 0x14033833f1076) (w 0x6c0be40d390a6 0x242c4888a77051a 0x176c128870b0e1e 0x1142b68895011e)) (q (w 0x15040f3829905c2 0x59c410401b8332 0x3d416c82d71186 0x53c43482570036) (w 0x20ec14c88c510fe 0x214c0028067067e 0x6e06982a5100a 0xc041f486551309))) (q (q (w 0x226c22e854b077e 0x201441d88c510a6 0x10bc1a480d3054a 0x19c19f801b072e) (w 0x2643854045800a 0x21a2047c299112a 0x23c17082e300de 0xd84021826304da)) (q (w 0x20ec46288530686 0x10bc06982a5100a 0x22f4033833f072e 0x6c002804507e2) (w 0x195414a8894811f 0x77c1d089f9022e 0x8541fb804304b2 0x3f404781a107f2)))) (q (q (q (w 0xd2402283f1117a 0xa94402801b03ba 0xcfc41d829901a6 0x1442988c500ce) (w 0xa4c1758126800b 0x22f200dc299051a 0x11607980fd06a2 0x2063228a950101)) (q (w 0x2007c2a1001d 0x196a000c24314e2 0x3942f38001017e 0x35413c82590eba) (w 0x23e07382a1011a 0x23c0ea806703d1 0x415080e7011a 0xd142c489bc811f))) (q (q (w 0x2334217853909b2 0x2fc4758a7f085a 0xc7403385fb0542 0x23c46284bb114a) (w 0x2cd2000c00111a6 0x99a047c8f71352 0x269432c40998002 0xf043ae40d385b2)) (q (w 0x3964b1896112ca 0x2334041c0670105 0x1e64385890b0dea 0x21cc41582e3049e) (w 0x217407280d305ba 0x203c04c88c5108e 0x34e46c82a30002 0x130207ac001148d))))))) (q (q (q (q (q (q (w 0x123446981178b22 0x47c060827903ae 0x1c34387891d0cbe 0x39416080f501a6) (w 0x19c5cd88a50876 0x20c46680fd0546 0x203c42e8099118a 0x95c41583070002)) (q (w 0xb0449f887315f2 0xa8c04180e5119a 0x3d404c88c510ba 0x6000880f15fe) (w 0x2cc2418ac901ed 0x3204cc65d05b6 0x2172059c5f304b6 0x24c46680d381fa))) (q (q (w 0x1c3c32f82410182 0x1541678287146a 0x110c0008845053e 0x34c51a40e58332) (w 0x34e0008845053e 0x3f40df8b7911a5 0x236442e86950132 0x34c16182d110e6)) (q (w 0x20ac0768093119a 0x154221819901ca 0x2660008845053e 0x34e1a481dd0495) (w 0x2fa072c25b12f1 0x231404c880f054a 0xd4c27886670bbe 0x1bb457e880e8133)))) (q (q (q (w 0x7244628797033e 0x26604c85df14de 0x3d61e58345020d 0x236404c80011089) (w 0x3de07783988133 0x11a083c24908ed 0x118c25c411f87ae 0x230c2c287ac824f)) (q (w 0x249a09fc8bf1042 0xcc106417d88a6 0x63644c872c8067 0x1cc20d0c181024d) (w 0xd2422341af8192 0x9462ab8b96841b 0xfca058c44d0161 0x84c21082470ad2))) (q (q (w 0x9b45cb425383ba 0x155c22683810136 0xf5c07082b68137 0x38620687fd0826) (w 0x19ba133c51b0a15 0xcac109428d8cba 0x4ae095827a852b 0x111a157c2e9084d)) (q (w 0x103a16dc32f04e6 0x11a17ec33101de 0x284c20882ab0026 0x11e25083991592) (w 0x222155c2ed02c5 0x14340a6892f04b2 0x3dc02380731226 0x1284564848301da))))) (q (q (q (q (w 0x19a2023c65d128a 0x42c20840738c7a 0x2262f5863d0c7e 0x1ee0c5819b00f5) (w 0x3de26a845909a5 0x1de18480770651 0x258c50b83c10edd 0xc74190809c829b)) (q (w 0x63407a42ed89b2 0xd1429c84d9063a 0x7ec4b0814c81eb 0x63621883ea829b) (w 0x2d5437185c91495 0x247c0bd430586aa 0x64c5a4417b8982 0x89c00f4329891a))) (q (q (w 0x79626e81e486a3 0xa560ee83490529 0x142a1b4c5851519 0x1d843c584cb154e) (w 0x2264546436b877e 0xdae31d878b06d6 0x94e165834904a5 0x182422283d30665)) (q (w 0x216c58f88568667 0xf43fa4371905a 0xa7c0cc80d0807b 0x25a426043738886) (w 0x1321bac58d07be 0x12144514377829e 0xf94512437b9136 0x2d442e482e10526)))) (q (q (q (w 0xa74300858916aa 0x70c2d181e71216 0x5c45e41c39222 0xea4452429d900e) (w 0x20221bec8cd11a6 0x5444044381802e 0xe0e0f388bf002e 0xe160f381510ef1)) (q (w 0x268c12583790215 0xf6419580b50826 0x24740e8882501da 0xe14404832d0e1a) (w 0x77c3bc8383089a 0x2d60ff853703ce 0xe021c1c4050ef1 0xe0c3bc88bf0266))) (q (q (w 0x79c05a88d10d12 0x4418940b58a8e 0x206a099c0130012 0x152c3ff43138a96) (w 0x134170806e8707 0x17e424288ef02f6 0x1be00b880d02fe 0x1bc31d82f905dd)) (q (w 0x98c13685790f22 0x10c10681db03a6 0x152c3ff83a906c2 0x7f40028759002e) (w 0x8540ff83970232 0xcac0ef853703ba 0x1fca037c1e7016a 0xca412d804d0202)))))) (q (q (q (q (q (w 0x15e4544879111de 0x10c10681db03a6 0x152c2fc87ff06c2 0x1d6400b880d02fe) (w 0x28d4022889a8203 0x22a4168854b0332 0x188411f8101100a 0x40629b842f0eb2)) (q (w 0x11421c82d11469 0xea405088bd1152 0x152c44d40458332 0xfcc18b859e841b) (w 0x834096811104c6 0x18ac34481dd013e 0x2012088c32b0a6e 0x7fc08880a1008a))) (q (q (w 0x19e410a83790402 0x77c0ee824b0cea 0xcac29b862b054a 0xa2427d404583ce) (w 0x10c4242817b0982 0xea4403897f0b1a 0x20340bf854b0ffe 0x18ac1528045002e)) (q (w 0x19e433d86750202 0x8040ff806f0d12 0x77410a83430496 0xcac0ef8537016a) (w 0xc3c469406f83ce 0x1bc0fd880f0a8e 0x1d6431540b583ce 0x198c332839a8203)))) (q (q (q (w 0xdf4452860305b6 0x7f4345880f0a96 0x77c0fd84f104a6 0x79c165806f0a6e) (w 0x151c46940b5816a 0x28205ac06f016a 0x229413580a1889a 0x151c2a588d304a6)) (q (w 0x4240f3806f03f6 0x79428e406f816a 0x161423f40b58a46 0x1cc15d4111877e) (w 0x3b42094073851a 0x9cc51f41e58942 0x16242df41ff83b6 0x237c2ec833c8403))) (q (q (w 0xf9434085a3095a 0x964367420d868a 0x2a6c2b789c284a7 0x95c02087230cda) (w 0x18fc4c5426385b2 0x75c12b827884db 0xa26124826484e7 0x119c08c81070cf9)) (q (w 0x19b425281f508c6 0x352083c35b0e4e 0xd3c3fb41f59212 0x47c04388b6851b) (w 0x113405285f30bd6 0x213449f889c810f 0x39c1fa40a595fe 0xaee163893e823f))))) (q (q (q (q (w 0x227a16dc0150f21 0x17dc02842ef86e6 0x206c23987f280a3 0xa364dc828c861f) (w 0x46008800905b5 0x1114254839f081d 0xc8c17643178126 0x286c00c870c8647)) (q (w 0x149a00cc29f0d32 0x57e0dc855902be 0x1fda195c381117d 0xfba19ec853002e) (w 0x421a7c3cf018e 0x2aac40440118026 0x5c44d4013918e 0x81c1f543618ffe))) (q (q (w 0x203440284850796 0x203400b88c2840f 0x496092851286fb 0xfa0e0c0c30381) (w 0x7844ee841902da 0x1b7c363829483c3 0x130439887b10a7e 0x121414ac2d10b1a)) (q (w 0xe161df83818bf2 0x206c04f88211052 0xa9c536896b0f96 0x19c0a287f30486) (w 0x208a121c5591056 0x20a434488eb01ea 0x17ec1df800b087a 0xe1e536881a81eb)))) (q (q (q (w 0x1fcc033882101ea 0x90c412882b028a 0x53412b82de81eb 0x8745cd845106da) (w 0x5143f9806701ea 0x2c1c340f59056 0x7e43e588211052 0x5143f980f50562)) (q (w 0x90c412882b00ce 0x1fcc0a2882a81eb 0x2ea07ac0f5054e 0x2adc206828f08c6) (w 0xccc49e8973001a 0x36304844507a6 0x79c2a084d90609 0x20405989b68177))) (q (q (w 0x3fc22283d30666 0x2ec412823b061e 0x3d440886890c76 0x20640986050fe6) (w 0x204418780ff0019 0xf640f6400d81ea 0x34013832f0236 0x62418a8825102a)) (q (w 0x5c41080811052 0xa5c07a881103ce 0x36409882b0fe6 0xd0c05082251035) (w 0x2084387816b0e52 0x1a244148017065a 0x20ac3f980f51022 0x6dc1854081801a))))))))) (q (q (q (q (q (q (q (q (w 0x84410a80430286 0x18140fe83f9048e 0x2082059c34903ba 0x20405980bb802e) (w 0x3441587f301ea 0x2ce00b87f28103 0x29ba08dc2d106c5 0x7240b18a770f1e)) (q (w 0x2cc41084051036 0x209400687f3052e 0x3607a88110102 0x17dc2c281c90031) (w 0x1a24414814385a2 0x20440408825001a 0xa9441587f301ea 0x29dc3c78368801b))) (q (q (w 0x2bf407a88110a8e 0x20607a88110392 0x20440d80b10175 0x1e345464081801a) (w 0x54440d82d106c6 0x151c2c680810fe6 0x204a040c0f51022 0x1f243bd86ed02f2)) (q (w 0x3d440881c90102 0x206c07f83848103 0x181404281b91042 0x20ac0408825001a) (w 0x2a34128881a810b 0x5c38888210dbe 0x2143f98067065a 0x204412858d001a)))) (q (q (q (w 0x21607a88110a82 0x2a343cb87150659 0x189c2ab881b0177 0x2094006808500ce) (w 0x20442c685410102 0xe04513414d81ea 0x206c1df814d0fe6 0x189c3148557030e)) (q (w 0x34042882b00ce 0x2a32042c081104a 0x1ec440d83130dbe 0x12143f984c102a2) (w 0x163407a8811002e 0x5aa0a6c08505a2 0x20ac0a68821047e 0x209404283490232))) (q (q (w 0x20600680f50102 0x21604088331051 0x20ac04a804f0099 0x205c3de88770fe6) (w 0x20441480f51022 0xb2c1f08119104a 0x13e00680851336 0x204204ac0b31041)) (q (w 0x46441280f50bbe 0x21431382831036 0x13c410800d0596 0xe341ae866a809f) (w 0xf0c05a847704ca 0x12b433e85a30492 0x115444483e3041a 0x24443f988eb1046))))) (q (q (q (q (w 0x1ef41b580170e92 0x13c2a08085102e 0x18ec30280f51022 0x20a4006899d085e) (w 0xf841df83530102 0x289c4cd830e8167 0x2141a980b31042 0x267407a8811009e)) (q (w 0x13e0408829001a 0x206c229844d0129 0x20a4006899d009e 0x4d2006c82b0102) (w 0x2942027c0e300ba 0x39c06e80ef002a 0x12541688b9880bb 0xc94145871d0eaa))) (q (q (w 0xb4408b4081872a 0xe3c257828a810b 0x22ea04ac4d5099e 0x61411340b384b2) (w 0x1bbc03c80c308f6 0x159438c82850516 0x1c419282390352 0x13e41aa81b1045e)) (q (w 0x16245378aeb061a 0xb3c00b81c90a8e 0x1c344d489890dae 0x1c4436f870f14ee) (w 0x102205ac29f050e 0xcbc5cb805d04e2 0x702061c5570136 0x2bf407b848b0afe)))) (q (q (q (w 0xdcc2218a8d0d4e 0x30c452854b077e 0x1b7c3b480b511a6 0x1c44389865f14ee) (w 0x1fbc16782870e1e 0x42413580671126 0x6640008845053e 0x11e16e80468187)) (q (w 0x2ea06ecb5b1519 0x152c02388d90b1a 0x2114033809b114a 0x92a023c0ed0002) (w 0x15a40d687710386 0x42c30f827b09f2 0x27845b989450632 0x21c0f28acb1332))) (q (q (w 0x229442e844d0112 0xb7425080990126 0x16240a188d902b2 0x11c46981c90a8e) (w 0x9ac061800d01da 0x4240338001108a 0x64c24380d0808f 0x134354800d059e)) (q (w 0x7bc462843d029e 0x19c0dc8003114a 0x211442e8299054a 0x226023880f0002) (w 0x2fc43b83db1189 0x203c1528067114a 0x22446981c9008e 0x231204cc001108a)))))) (q (q (q (q (q (w 0x17ec02688d906b2 0xd045aa82e30bee 0x234c2c4809902a2 0x203c42e82990112) (w 0x60008845008e 0x2b42023c4370115 0x162c35c40898b1a 0x2664f882788117)) (q (w 0x1fd4344845314fd 0x20ec00b800100ce 0x2fe24284c08177 0x1d9c33f86df0855) (w 0x25ec29b877705c2 0x189c0c98487077e 0x19c3fa8689054a 0x20d407880170002))) (q (q (w 0xb0416e80bb001a 0xa9408040bb87c2 0x19c3fa8537052a 0x17e400b8a8d0002) (w 0x20fc1df84850b1a 0x1ec436f80c38016 0x210c2c684850982 0x2b1a071c2c10176)) (q (w 0xdc034822b074e 0x123c082815b057e 0x28b434380c1016e 0x95c32382e104f2) (w 0x64c16f84a70606 0x1ed436d871502aa 0xb04421858d0982 0xa9406a80670002)))) (q (q (q (w 0x1bac12686bc80d3 0x20bc06f863504f2 0xc641768069001a 0x13d40df81cd038a) (w 0xeec2d184d90f92 0x16fc2dc883f0b36 0xa940a885370aae 0x5c03387f516f6)) (q (w 0xacc36f80e3106a 0x1ea43d787b11222 0x1f0441884850982 0x16342fc83e10582) (w 0x13d2034c0bb1086 0x124c0e685d30516 0x164404281bb0ca2 0x24741c88b991352))) (q (q (w 0x4d41b289e6816f 0xa5c14680af0006 0x13043da871515ce 0x20b423a816105c6) (w 0xb7c076840f081a 0x193403382c10552 0x20ec1e984450b1a 0x286418b40bb80d2)) (q (w 0x12dc082807d057e 0x2b3c17e847d13e6 0x20d41da85a30d0e 0xc0c54685b905c2) (w 0x1ed43d887150dbe 0x2bc29b819303a2 0x11142c6864d0582 0x95c2fa82d7105e))))) (q (q (q (q (w 0x19c034883b07a6 0x405d804d0c8e 0xa5c152803c80fb 0xa3401e40af8002) (w 0xed2071c0010177 0x1ebc1df82b30f92 0x12340e881bf0e62 0xaa412b882f023e)) (q (w 0x25ac29b858d0582 0xc41f85f7015e 0x19c034883b01c6 0x14440df8b4281df) (w 0xefc41a83b506ca 0x13431a877301b6 0x14dc41f85f701de 0x39c228800303ea))) (q (q (w 0x163403e80e312d6 0x19c034883b0582 0x1da4048407d815e 0xb043cb87950e2a) (w 0x87405d40918002 0x4057807d1086 0x2034c0691076 0x2ee336807d8d12)) (q (w 0x1624421883f0cba 0x38a06dc5790b1a 0x2071c069033e 0x20fa01ec297007a) (w 0x20d42cb81bf07b6 0x37c2298ac704fa 0x41c4ce866d04da 0x1a407886890e4e)))) (q (q (q (w 0x5c3fa80670002 0x24e2073c0e31076 0x9d404e86eb049a 0x18d40df81cd038a) (w 0x1343e484d9077a 0x44c017883f0e62 0x20d40a88b7b0aae 0x244415986df0186)) (q (w 0x13043d487af0f62 0x210c2fc82d1090a 0x403387f501ce 0x36c3e08831002e) (w 0x2bc071883b00d2 0x276076800c805f 0x2be45e80fd10a5 0x2e7a061c49b0019))) (q (q (w 0x144c13c83190182 0x38e0fd8b0481b7 0x88419480cd045d 0x1c64051868d0b06) (w 0x33c1c78257064e 0xd3c26a88dd0182 0x1d043b483eb07de 0x1ed43d787b30dee)) (q (w 0x17e41e5819303a2 0xbd2066c2d5090a 0xd3414340cf837a 0x46c3868ae681cf) (w 0x3be1ad88d281db 0x1942078c05d1699 0x9404040f596d2 0x28240428b59016e))))))) (q (q (q (q (q (q (w 0x26a41688591021a 0x54444d4025923a 0x643c6880506d2 0x16242a381c90236) (w 0x6616885d1117e 0x1e34006891d00bd 0x1ba444d8a6f0222 0x5d4402842f08a6)) (q (w 0x400c883b028a 0x662e888bf0b12 0x230a02fc2d11415 0x1a2400240198032) (w 0x214a00cc0010032 0x6445f81c902f2 0xa8c53688048103 0x1b94040883b028a))) (q (q (w 0x181443f8353004a 0x445f80190a72 0x6600288a90ba2 0x20ec09f80290099) (w 0x16cc0e4891d0c6a 0x29bc1df805f0f1a 0x1a2416880191136 0x445f80051152)) (q (w 0x2642f8815e8033 0x7ec00781d701be 0xefc23f800d054e 0x10bc2c684531136) (w 0x19340a288050152 0x9600c80010c0a 0x224402877f1135 0x64386878d065a)))) (q (q (q (w 0x9441d80010c0a 0x3cc20580ae8053 0x402285410526 0x214c14f80190aae) (w 0x2bb41578350808b 0x242c14f85b9140a 0x1b7c3878a770e16 0x2ba040c6990e22)) (q (w 0x1bc02282930892 0x1ac43798081008b 0x2e642eb80a301d6 0x1c0c4c488ef0ca2) (w 0x130423c808b03a2 0x1414f858d123a 0x1a64385890b10fe 0x1814014877f100a))) (q (q (w 0x9441d80190002 0x112037c85305a2 0x34a022c853053e 0x48c00d861303be) (w 0xabc10c807505d6 0x2bb452284c30b46 0x1142df85b9140a 0x1c0c429806f0b92)) (q (w 0x163448e84c108f2 0x21fc002829f0332 0x197c385890b0fb6 0x1c4436f870f14ee) (w 0xa43bf88050d32 0x20ec00c80010c0a 0x7a00cc2d1004a 0x1ec0c886b30446))))) (q (q (q (q (w 0xc1c0c5831f1376 0x6c3e2804c8037 0x22c4c4887f0fb6 0x163416884c108f2) (w 0xa448e81d1001a 0x1e5c38a832d100a 0x20ec00c889b0112 0xa644294019804a)) (q (w 0x66012883b0032 0x1600c88a90009 0x25a00cc2d70019 0x167a00dc5a50b52) (w 0x10dc53d40258742 0x17bc20085148053 0x1be1738138808b 0x228a03ac53f1519))) (q (q (w 0x16f42dc83bf0b1a 0x25e2cb85768103 0xf204cc21d0001 0x18f404b403d8546) (w 0x28e0988000812f 0x7fa054c12103f9 0xa8402740af83ba 0x2de2f9812a809f)) (q (w 0x802069c5470361 0xc2414540eb8a8e 0x1be162806e81e7 0x32a07bc29b0575) (w 0xb4c19440cb8c82 0x3865b980e08203 0x252082c5f7076d 0x18ec00040958612)))) (q (q (q (w 0x42e3238000820f 0x2086c6430001 0x19ec00041118c8a 0x4661bf8000822f) (w 0x208fc4b50001 0xbc4000412185e6 0x4ae1bc80008247 0x2098c67f0001)) (q (w 0x19f400041358d02 0x634380008273 0x3209fc14b0019 0x37c00641458292) (w 0x36606c800c81bf 0x320a4c2dd0019 0x3a4006414b8942 0x360b0800c81d3))) (q (q (w 0x2aa0a6c15505bd 0xa2409a40ab834a 0xfc20d41558272 0x19c530403f8796) (w 0x56e256813482b3 0x63205ec0bd0571 0x2f42fa415f8796 0x4340998212817b)) (q (w 0x4ce16585e90222 0x1720b0c0170009 0x58e160899712c2 0x16720adc2e102b5) (w 0x179c098816b8ad2 0xd7c31341858bda 0x8f4122825d0066 0x4e4180818105ea)))))) (q (q (q (q (q (w 0x9840c2859d0ad2 0x179c2f8866b0cde 0x13b437082570bda 0x1e9419b83310be6) (w 0xb6c00b800500ba 0xce084825904b6 0xb8c2c485451565 0x21c442d88d11146)) (q (w 0x3744e3418586ce 0x66429b80dd814a 0x179c02680930c4e 0x6142c6836715fe) (w 0x95c3d283310066 0x42412d82db0dc2 0x96400b800500ba 0x4c052418784c2))) (q (q (w 0x27c0cc817307f2 0xf415180930c46 0x5c002805d0212 0x61c13e8185009a) (w 0x13b412b85f106ce 0x1b8419883190be6 0x1e9406b810905b6 0x96400b800500ba)) (q (w 0x822009c03304b6 0x664052403391ea 0x14049854506ce 0x231a06bc04d002e) (w 0x215c04982c70d6a 0x5c00280d711a2 0x163406e40d7809a 0x1404981850332)))) (q (q (q (w 0x35c1b38aff002e 0xcc4009807d009a 0x17412b87a50dc2 0x96c16d8017000a) (w 0xca009c10904b2 0x21d43e8884d016a 0x271c38886df14de 0x1f406bc2c515fe)) (q (w 0x5c00280130296 0xbf206ec257009a 0xb6c2f980dd089a 0x14084825904b6) (w 0x101417740dd802e 0x215c03e8033083e 0x66457f8017000a 0x76c4c84033858a))) (q (q (w 0x2406e80330676 0x1424e84970296 0x96412d82db002e 0x13400984750212) (w 0x594468400984ae 0xbc1b980a481bb 0x17c404d86d1088a 0x66400984750bce)) (q (w 0xb6c19d840f03b6 0x96402e810904b6 0x13400b80050be6 0x5ce004825706ce) (w 0x111453782fd1145 0x251c38888cb0dbe 0x140b289c710b6 0x3740cc8aff002e))))) (q (q (q (q (w 0x96c16d85f302e6 0x11d457f810904b2 0x95c1b3804d0026 0x51c43840098012) (w 0x4ec31c82c88027 0x274195413b84d2 0x345b9414781be 0xa840ea827d009e)) (q (w 0x96c3b58451001b 0x51c004880904b2 0x168c0d3804e82e7 0x2db40c185370a7e) (w 0x227c1df81530e62 0x174425d858d090a 0x234431a8173000a 0xa840ea827d0292))) (q (q (w 0x20242f385f1028e 0x96412d876b0012 0x21b4161885705c6 0x52405d415384ae) (w 0xf7c54688d10af2 0x227c3bc86df077e 0x53c17f81510e22 0xb0c0a9883f0532)) (q (w 0x202442b886d05c6 0x2ee2f6800904ae 0x11440ae89b3025d 0x131425f8749123a) (w 0x60c2e085c70ba2 0x2cc41ba878b0f1a 0x16341df80890e96 0x5440a78856825f)))) (q (q (q (w 0xb0c41f812f113e 0x9dc0a488d10c6a 0x13405d8147054a 0xb8c42b412f9526) (w 0x2464549804d025e 0x9da097c83f00ce 0x1daa0a9c8d10292 0x2aa0b9c1d5039e)) (q (w 0x87c11180230636 0xab40af810f0a7e 0x2e143ea88c708be 0xd5c38287410ee6) (w 0x1ebc21e83bf0206 0x18d412782e30f52 0x4dc44f817310ae 0x9e42c6848510da))) (q (q (w 0x142e88a9302b2 0xa840a982d10fc6 0x2ae0a380bb025e 0x2ac04682e503d1) (w 0x51c09782a100ce 0x1bf437a40ab8176 0x93c1718083118e 0x9dc168801910da)) (q (w 0xcac05d814702a6 0x2ac4048aff10ae 0x40e0fd80ab007a 0x24740ae80f706e1) (w 0x51c0cc832d0e1a 0x20fc05588090656 0x1634168864d0206 0x6cc12540f78c6a)))))))) (q (q (q (q (q (w 0x6ac1418117035a 0x227c15b8087089a 0x8bc57e8179042e 0x1c3c23a898914ee) (w 0x6fc19680dd0e1a 0x64085827b10ae 0xb442c680f7009a 0xcac05d81470c9a)) (q (w 0x20fc0558809053e 0x3ba043c0670206 0x21c46881490296 0x20fa043c0ab0656) (w 0x227c14f80ab87a2 0x16342468a9d01ba 0xcac4cd807d11a2 0x227a05dc2cf1012))) (q (q (w 0xa1c54682990156 0x1ed43d887150dbe 0x14dc468858d03a2 0x112c475862b00fa) (w 0x56441f40ab80ce 0xa1c0148299113e 0x1ed43d987150ed2 0x64c468848d03a2)) (q (w 0xb8c131804c8053 0x114c44f897b05c2 0x41c03e800514fe 0x2ac46380290132) (w 0x19c04382cf054a 0x744468402990ae 0xc1c386891d0157 0x4e206ec2cf031e)))) (q (q (q (w 0x255c0908127068e 0x37416c82630082 0x2bfc004832b00ce 0x23d4026810b082a) (w 0x21c014880910ae 0x2ae03e80aa81bb 0x2ec049826f01dd 0x37446381d111a2)) (q (w 0xc1c386891d0156 0xb3c404818f15fe 0x2ee04380290656 0x44026856b0251) (w 0x11d424b849d0066 0x234408385f50176 0x37446383d303a2 0xc1c386891d0156))) (q (q (w 0xcac004818f15fe 0x21c16780291012 0xefc155402980ce 0x8140f181d88067) (w 0x52433740878416 0x2ee07482da8157 0x376088810d0021 0x3a6336872302d5)) (q (w 0x1bdc11b81d90465 0x62c1de83550416 0x4041ba86e50f6a 0x46c076808500a2) (w 0x151c2fd82d1090a 0x542028c1c90b12 0x228c1be885b16aa 0x17ec01785df00a2))))) (q (q (q (q (w 0x6415b4051800a 0xa2077c10b04ae 0x21840a8405180a2 0x216c4268485010a) (w 0xbc0e482990bbe 0x140148051051a 0x13f401080f280a3 0x26244d4823303d6)) (q (w 0x163c2e982310e1a 0x17dc5cc865107da 0x8616885910392 0x16440808019033d) (w 0x17c42640858bee 0x18d4477855b02a2 0x7242c88085009a 0x742042c0290bee))) (q (q (w 0x2dac15980190f5e 0x2134058855b12b6 0x67c0e4859100be 0x14404282970532) (w 0x8ca02fc0290bee 0x1bdc37682eb010e 0x4043da80ed077a 0xb4401085470452)) (q (w 0x1fec2fb81c90b22 0x17c14687f70f72 0x86014805107c2 0x1cdc0a8834d1145) (w 0xa640268013029e 0x5e4058405f90b6 0x39c38788a314ee 0xa6402f8019050e)))) (q (q (q (w 0xa940cf81c910b6 0x8440680510052 0x50c0144021805e 0x49c00040518042) (w 0x3840a280b90346 0xb844f181df0b46 0x1e3c44a835501a6 0x1dec15987150dda)) (q (w 0x42c14f80090212 0x1dec3768a1d0506 0x113403381c9053e 0x1d9c36f80ea80bf) (w 0x12c1b780950776 0x10e407e8ad30092 0x5a41e985611196 0xc64209840f08ea))) (w 0x162401988a3089a 0x24c1c90a8e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1126035162746568894),(1,135255299891353),(2,1736788),(3,1031417233669136487),(4,1466393),(5,68726255427657),(6,534854478875874328607592587292),(7,125905424031891),(8,128657491853464),(9,138550948364351),(10,89070240825369),(11,696345),(12,12685107228),(13,33551491928953644879429638),(15,742845025585981371575290789904),(16,138553767297048),(18,138554371817669),(19,8449568162993812078744),(20,1867876),(22,66498742336053757865033852),(23,1376296),(24,70126147101307335890895012),(25,32644834381155881179185177),(26,110512261234745),(27,1108009768114151602),(29,10330573028833030774791),(30,12416385064),(31,465525886129805328843679251686979050586128),(32,140754468700347),(33,125907236061286),(34,8707894644217725878421),(35,1477237308465422404),(36,23021026018793130772934210987080599333108258668569),(38,1523770),(39,972870438983245957),(40,1135032461698244649),(41,125909316288644),(43,9740061028098951421956),(44,9740205143287027277828),(45,386576056282922745696479318973018689110022),(46,14295515285),(47,32612130585927678529338922362201643701845432172569),(48,108312768168068),(49,1477290635853234243),(50,1153039716402405528),(51,247),(52,12684951592),(53,846769648879960088),(55,11585104749883086331933),(56,11068532865973251973137),(57,77380587539278989488226328),(58,202317388111945),(59,32040223973972566092587012),(60,1751925545827958790),(61,215507366322182),(62,2105597),(63,1769972933713297474),(64,1657463214760116328),(65,118211795558552),(68,202318528716841),(69,208915598516284),(70,959382731456061588),(71,8458052039456695282286245492465732),(72,913677129321715345997894852637),(73,120960709206164),(75,1139541563380900010),(76,139102516609177),(77,1108011416710357140),(78,14295408668),(79,14362935495),(80,1031441426146713702),(81,1139536614034448486),(82,64684910371304307146620953),(83,4612095894377694986260),(84,1153049062251487334),(85,1153060609606778908),(86,124806248095906),(87,125907571351654),(89,1126035162142490787),(90,3726539563006670610438),(91,1031440325762252946),(93,729666712518148124),(94,5071211535724450982639746474795186),(95,1711436585125978172),(97,139103053766684),(98,140752857923753),(100,37783211994019955785302072),(101,9445872511700247732393),(102,31073239950287472423153374642768683014),(103,68311356302230103652589726),(104,3394597266465967505440),(106,101166076862611),(107,9445633741194061389849),(108,10000424988),(109,56496895906931820876666098303512543317),(110,16845996184),(111,10268876828),(113,109958210052137),(114,1126035161941205139),(115,454903698297266205),(116,9445872513900009521340),(119,104466155388956),(120,1022435876964696226),(122,2535603293493636245479784396062770),(124,233654610362448),(125,846786653651262990050518097945),(127,13423403111),(128,563013732343939101),(130,2535603290470768222057908778074148),(131,2072827),(133,2056379),(137,9076626838965780815975),(138,1711436585126035485),(140,16040452198),(142,208915598639133),(143,14967070935),(145,12819325103),(146,574473397570495104619640144036),(147,122610379309214),(149,16040943718),(150,9224389968582357172326),(152,1153058960071049406),(153,1130534363924627558),(154,1153058960070918334),(156,1153058960071049438),(157,3501361288521887063642556414527506987639422980),(158,1153060608667328699),(159,102814740275228),(160,8449577170191053504614),(164,16980090908),(165,139103053717532),(166,138551150198813),(167,56628808704041),(168,13490135142),(170,9445859000901768560743),(171,13422731336),(172,13490266265),(173,1153058960069877823),(175,12544308438262644121668),(176,1736729),(177,1135024216435138621),(178,68725651210265),(179,68723235069977),(182,1585317652275126295),(184,1044961022195704019),(186,14496899174),(188,1333122118241820708),(189,37782916774042337578246185),(190,119307279974472),(191,138548666146840),(202,12013568058),(203,69218825493245864921210982),(206,140753998782633),(207,14295728281),(208,122610379309247),(215,309520072655079037836865273912),(216,202317522337893),(218,11476992167),(220,1108011415904911513),(227,1062975417483559014),(229,7969952816526869733529),(232,25502392349),(238,15369789542),(240,17678415029056564073714208831874271833172036732771605804089350),(244,4990037327539273413441589819375748),(248,15772442726),(249,96218610196582),(251,99135717629535929439035400),(257,9224480051020600803506),(259,41874982114429658927017311553295187992),(263,9298149886439818182740),(265,9076870068534930620518),(274,1477220814649892889),(278,1837526928325255234),(287,127557644640440),(288,1261048030589820948),(291,74357498213472274188902502),(293,9076870068534930358374),(297,125906699182228),(307,13577267549148788629543),(313,1031427131354456212),(321,15638012006),(323,21475295261),(326,11275534393),(328,13208400240362920927302),(334,117661972496470),(344,15637749862),(345,3449189),(346,128108473950310),(357,2023526),(358,137454121795762),(365,89070643593348),(370,97867877523589),(379,89464311009555304971288601),(380,77380587633865029775368294),(381,16577650790),(390,107605466460576114031427620),(392,563009332955389981),(399,175925887434769),(401,59485062437019941692223391714836234246),(403,11953940561512800755716),(406,175930249388057),(414,14228324406),(415,140753999012009),(420,15638241382),(421,118210990497894),(426,1333121018797301798),(432,116561655562312),(435,16912957501),(438,7969952816526265753753),(441,414371301919367193),(443,102261494046761),(445,1135023667752443976),(446,138552693424252),(449,900803495404576792),(486,1031441426146426982),(488,118210990375081),(493,55531042054180),(495,202318528970832),(499,4612095894377695051836),(505,129757741351014),(507,1062975419631042662),(508,8560307172579944448102),(513,140749837770854),(527,463903200903503904),(529,8781695138458540515430),(538,1071980970558169190),(551,1031432078150107238),(557,9076870066881837711462),(566,118759605215334),(575,563009332955447325),(605,1026937276763283609),(608,1711436585126035516),(636,13134568226422339960868),(639,1139511871800786972),(648,4612235514213554421796),(659,70126147164364328548991108),(660,9224480046622621474994),(751,55531042054185),(777,911156513748556164889131073542),(780,118211795386461),(815,3449113),(840,14499438098204019703812),(846,562996686625374263),(855,3350793),(857,3219725),(858,391846156889939993),(859,14362271847),(864,1441184868859093017),(875,3416349),(879,3481969),(888,3219755),(891,3547437),(895,103366643875988),(897,1711436585864364092),(898,3383611),(906,3547457),(907,3219781),(913,1153060609606656188),(916,3449161),(920,37783211994028202860871740),(924,900808995714924616),(928,3449173),(930,574461911299320599516529590408),(932,3383639),(934,292182262422707962825824403526),(940,14564253849),(943,13134604257418516668452),(948,3514721),(975,486445940065509405),(976,12617851043),(979,1130522268021661844),(991,563009332753924128),(996,1603350193733672996),(1039,117661166919752),(1085,32644834448723071877021704),(1137,13208337187768711438383),(1141,140751918268569),(1143,4612208495361750663223),(1144,1711436585663037499),(1160,3383655),(1161,1053968221517553861),(1166,3416445),(1182,9076798002144061595846),(1191,12544348968460132958228),(1210,135255501217945),(1213,382846104662147101),(1216,103366442295443),(1220,3416365),(1231,1044961021927170211),(1235,97867877613716),(1236,3416421),(1243,619044377030187124733630783666),(1244,92369177747511),(1251,175925887434777),(1260,1441184869865938991),(1278,4612208486565657632800),(1280,103367511432038939215175702),(1281,382846104662138909),(1282,202317388120081),(1286,8560320698775009304709),(1300,563013729055604791),(1335,24696889417),(1339,3449129),(1340,9445872504553489260728),(1342,31434285171493325225852936),(1343,140753998905497),(1350,202317388120137),(1382,12544308437712955416596),(1383,125908511432888),(1403,12544308438262711230531),(1407,466969),(1410,109962437927015),(1413,31435797822530014591320072),(1415,107598678076774687773073476),(1422,1126035161941237907),(1432,4612235521360581492796),(1450,4280108551391330885673),(1458,135254427377833),(1459,1441184869865938975),(1461,138550948356150),(1475,99135717634043377827258376),(1485,1108002619811889321),(1498,1108011416911544489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2487440 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xb041b3805f04f5 0x13e43bd8715138e 0x664004885b0092 0xcc451809d002e) (w 0x7242a38589053e 0x84084837d0052 0x1fac44780b500a2 0xbc010802900a2)) (q (w 0xce06c80ba8043 0x4c409c88eb0341 0x2ac024c067054a 0x10d4093404b820e) (w 0x4c409c8b550302 0x12c1b080670fee 0x19b4074859d0ad6 0x41c01480ab0e46))) (q (q (w 0x17ec2ef807d0292 0x12e0108029000a 0x1460a5807d0155 0x12e01081070096) (w 0x1f405580e90091 0x524083804b051a 0x18e403740498042 0x1fc03c822704aa)) (q (w 0x1ab435586f10d22 0x1b418481a900b2 0xd542dc82350aca 0x8bc11984f9061a) (w 0x26a453b86df00e2 0x1c4401c87051312 0x29f4385870d0e1e 0x64c0e4830701ce)))) (q (q (q (w 0x12e2c48547059e 0x19c53f84531099 0x124025828d0532 0x1f401480050bbe) (w 0xa5c14680990042 0x12401080290096 0x1408380508093 0xc2427c404b802e)) (q (w 0x1c3401c89a9016a 0x12c16782871616 0xa42a381c90b12 0x12414f81990042) (w 0x123408a4021805e 0x5b42588a008073 0x12e15380988093 0x14616086ff06cd))) (q (q (w 0xf6c25d89810e71 0x9f40df81d5039e 0x37c0148059800a 0x78202fc021054a) (w 0x41440f83cb0642 0x112c0be821b0446 0x1da423682ad085e 0x14440cd87050e92)) (q (w 0x18d44fe87a90f66 0xdec3e88875017e 0x17ec2c483db1146 0x3d2036c24f05c6) (w 0x207c1e5815f09e6 0x60c027844b02fa 0x1ebc4fe87390e82 0x2fc242800b0c6a))))) (q (q (q (q (w 0x6fc06a824f0bf6 0x1abc02b404f854a 0xc0c587822d0336 0x1e3438a89a9011e) (w 0x29bc1df887b0f2e 0x228c21e8545063a 0x9e412c804f111e 0x12ec03681bf039a)) (q (w 0x5c01485fb0b12 0xb8c0fd82a500a2 0x37c02f8019009a 0x7a027c0050042) (w 0xc8435980ef042e 0x81c03d82e1009a 0xbfc183842f11de 0xd414e89d9063e))) (q (q (w 0xf4438a86f716ca 0x19c15187b506c2 0x1ee416880bf0016 0x17ec00b804f101a) (w 0xa42c48021000a 0x7a4006836c803f 0x234033845102b2 0xa94006c021013a)) (q (w 0x2413b404f803e 0x1460fd803d00d6 0x2bfc36f8a6f0ffd 0x23c451480578f62) (w 0x232a02fc5890bee 0x13402f880d0d6a 0x2e6c0b180510032 0x7ec0338083007a)))) (q (q (q (w 0x8400f804f013a 0x2c426401f8052 0x564006800510b6 0x8400f82a30052) (w 0x1b7c537884c8017 0x16242fb88f10f62 0x14400c804d10b6 0x2c19e809d1736)) (q (w 0xa400f80670546 0x48c056400b8042 0x4fc2fa82b9057a 0x67c02c400d8216) (w 0x52401482a501be 0x1ac3d08032803f 0x27402840338292 0x7c0198017000a))) (q (q (w 0x2e00580210292 0x169402d80c70275 0x7340d88a050642 0x14e447184f5038a) (w 0x17ec2c484d90ebe 0x2444382824f090e 0x1c344d486d70e16 0xb8c18187110dbe)) (q (w 0x12ea00fc193059e 0x12c002403387c2 0xce01080330097 0x1f4443a801f1099) (w 0x32c29c804d0f3e 0x2c033807d0806 0xa42c480210542 0x7e010804b0066)))))) (q (q (q (q (q (w 0x84033807d0339 0x12e2a2879e8067 0x29ba027c3e106c2 0x35c3ff80598122) (w 0x16e02680670f42 0x14402c80a50ffd 0x10bc026805b00ba 0x1f403286290196)) (q (w 0x13c00280670546 0xa400f85890066 0x2c16781930042 0xc8c31980f4803f) (w 0x1f2427a8613038a 0x17ec2c484d90a72 0x13e0ac80208067 0xf841be80350f7d))) (q (q (w 0x19c1518b9a80a3 0x13c2c48051000a 0x2c0c980210052 0xbac019404f803e) (w 0xc0c426860104fe 0x244438a82b30dbe 0x1ea43da87af0f62 0x1f4443a80390202)) (q (w 0x64c29c879f1146 0xce2fd8589059e 0x12414082e9007d 0x1d2438a87690606) (w 0x1ea43da87b3078a 0x207c01c810108fe 0x12c451817d109a 0xcc0ba842f0896)))) (q (q (q (w 0xb3c0c985fb090e 0x72c0a640338b12 0xcc002819f08a2 0x1c5457f89c68067) (w 0x20344518a6f0f2e 0x15c080403f859e 0xcc01f85f70072 0xa400f804f0b12)) (q (w 0x182005c00b0042 0x118c0aa401f84b2 0x7c4095824a8043 0x13c400540298596) (w 0xcd4095859e8067 0x75c0e385130426 0x2c16581dd056a 0xcd406e812c8073))) (q (q (w 0xe428983cd013e 0x2c0ee82b503ae 0x144c12d801e8073 0xad450681d70072) (w 0x2a00fc00b03ba 0x75c00540398aae 0x1262ac800a807f 0x2a025c4e70015)) (q (w 0x1434005404f8676 0x16619a800a80af 0x2a02dc5990015 0xcc193405f8672) (w 0x1ae0e9800a80cb 0x2a036c1db0015 0x144c005406f8a12 0x1e62cb800a80e3))))) (q (q (q (q (w 0x2a03fca0d0015 0x2ed40054083959e 0x21e062800a810b 0x2a046c9130015) (w 0x29e40054007800e 0x9e013800a811f 0x2a048c9b70015 0x113c00540438086)) (q (w 0x2661a4800a812b 0x2a052c3f30015 0xfdc00540ad8282 0x2d617c800a8163) (w 0x2a001c0030015 0x77400540318062 0x2ee0e3800a8173 0x2a062c45b0015))) (q (q (w 0x6e400540c7832e 0x28e051800a8197 0x2a069c1710015 0x3c00540d5867e) (w 0x35e09e800a801f 0x2a03bc03300ed 0x2dc005409b8136 0x2be057800a816f)) (q (w 0x2a039c0730015 0x28400540d984e6 0x2ce059800a8143 0x2a070c1250015) (w 0x267c00540e784a6 0xce01980cc81d3 0x2a066c0db0015 0x1140054097812e)))) (q (q (q (w 0x36e293800a808b 0x1c2005c0530015 0x9a027c04f00da 0x2cc03040278142) (w 0x27c1e980e500a7 0x167c2b480dd0426 0x13c02180a500b2 0x25d400f80270172)) (q (w 0x37202cc2cb0132 0x27c31080e50f4e 0x17416d823f0152 0x9c02c806b048e) (w 0x25d405c804f003e 0x3200fc2cb0132 0x2c74029400d84be 0x25403c808d07aa))) (q (q (w 0xac403f803f0176 0x80a013c1070172 0xfe2027c05b00f2 0x189405480d30166) (w 0x7c083807d004e 0x7e05c80990596 0x13a013c1f30189 0x91c058404f820e)) (q (w 0xbec05c82830696 0x16601f80ba80a7 0x9a011c02300c9 0x2013c2cb0232) (w 0x1c2000c2cb0266 0x14c035812b004a 0xa0c05c80ad0846 0xa40da8096804b))))))) (q (q (q (q (q (q (w 0xb9406d40298256 0x7c05c82b1007e 0x1a740ca80cc80a7 0xa8c01a803f085e) (w 0x2bc04c80b902ea 0x121426087af0e82 0x2f202dc2d10b1a 0x1340ca80190216)) (q (w 0x940bd869d05c2 0x163402d802f1372 0xdf419e82d1090a 0xb2c05c80af000a) (w 0x1d140004025803e 0xc402f802b0032 0x168c256804301b6 0x16ec265803f004e))) (q (q (w 0x1b7c3b4802f007a 0x1cc43d887b30706 0x163421e83bf0982 0x5c16885f9090a) (w 0x94002837d06c2 0x600f80990172 0x36c095805f0b3d 0xfc02c82130086)) (q (w 0xa9431580c70eb2 0x7c05c800102a2 0xa32000c2cb0132 0x16340c9828700a2) (w 0x124408e87b50e2a 0x5441be8001000a 0x10f41884025803e 0x141be83610b1a)))) (q (q (q (w 0x1344fe884c804f 0x2bdc3e8817d0066 0x1ebc23f8741077e 0x64c2fc811d0b1a) (w 0x14a015c42f090e 0x25ec063801304ae 0xa94315802b1146 0x141678025004e)) (q (w 0xb2c04c801f0002 0xb40bb80ce8003 0xdc23281350082 0x2e412c806b0166) (w 0x35401480110c9a 0x2d400f80a30596 0x404c810700fa 0x1e7c06180aa8027))) (q (q (w 0x2941b083830af2 0x4c16d806d015e 0xa401e8011163a 0x1f431380d5016a) (w 0x41c0518005002e 0x7c04c82cb0002 0xf5c05b40018172 0x41c480208023)) (q (w 0x4402b84108027 0x2740a5827b0ce2 0x89200bc149020e 0x269a00fc2f704ce) (w 0x175407d4021807e 0x6c0498651113a 0x11d423c8157097a 0x2241ef80810e06))))) (q (q (q (q (w 0xec031858d02ca 0x247432f87290dbe 0x1c3438787110e92 0x664168832d0e16) (w 0xbc071829f002e 0x27404d80090042 0x83a012c00100ce 0x1c3c23a872903ee)) (q (w 0xa7c0cc830706e6 0x9e00083bf00aa 0x44006806d0029 0xb041b3827b01ce) (w 0xbc01288a3004e 0x27400b809b0042 0x36033800907c2 0x84070804b00b9))) (q (q (w 0xfc15180850092 0x59c006401180ce 0x24008802f053e 0xe4074805c802b) (w 0x228a00bc0670136 0xb641bb4025804e 0x9e000827b109a 0x9c0df81791099)) (q (w 0x400b8011005e 0x1ca436f8025003e 0x1b04387871114ee 0xa7c00682cf07c2) (w 0x540048011005e 0x11200fc001002e 0x41c0598529009e 0x1c3c32f82411146)))) (q (q (q (w 0x174025806b0d82 0x5400b801f0182 0x341678011005e 0x3e2006c00900ce) (w 0xcb42c687110192 0x3c200ac29f05a2 0x41c05982cd0122 0xf4c08f80151146)) (q (w 0x38c0ab889d127a 0x4400b802f01fe 0x10bc221843900ce 0x260008009001a) (w 0x11c148801d00ed 0x24c4038345170e 0x1304381847508f2 0x244448e87290116))) (q (q (w 0x1e2c3c6878f013a 0xb442c68a8d08fe 0x1ffc29f83bf07c2 0x360008009002e) (w 0xb64034814f0ff1 0x1f403980870fee 0x1862008c001002e 0x24740e884c1013a)) (q (w 0x2a3421b878d100e 0x20340bf858d001a 0x5c3ff853f0022 0x1fe2004c0010012) (w 0xd406c833d0d3a 0x360b080050546 0x1c5c1f380231599 0xc1c0b7807b0036)))))) (q (q (q (q (q (w 0x16a41de85f905fe 0xf7c2dc828d0002 0x1fec00687f50a82 0x1d043da87150f72) (w 0x2fc3d886df0f5e 0x58400282d10b1a 0x3600083530012 0xcf42a08b670c25)) (q (w 0xa740418297007a 0x3044a780a70796 0x1c543dc87fb001a 0x1b7c3d787410f6a) (w 0xb442c680bf0f62 0x4004800502c2 0x3403a8360801b 0x163405f87b10dbe))) (q (q (w 0x4004800505a2 0x104009804e801b 0x53c026825701ae 0x1f406a833d0fea) (w 0x240b08067020e 0x15040d740118002 0x1ffc0418297007a 0x34218843d053a)) (q (w 0x5fc2c685f9090a 0x140b0801106fa 0xa004c0010012 0x14001c00900ce) (w 0x22006c5f9000b 0xd140004011854a 0x5621e80048027 0x1200bc3cb0009)))) (q (q (q (w 0x107c000401b890e 0x7e3cf8004803b 0x22011c6b70001 0x22003c001000e) (w 0x280c002402594fe 0x9e5828000800b 0x2014c8eb0011 0x22015c0090226)) (q (w 0x53c000402d8196 0x3e00780088003 0x36a004c0df0011 0x6437f40038006) (w 0x17c400140198012 0xfc0248021000e 0x860088067005a 0x216c5b5800d1661))) (q (q (w 0x13fc03786268063 0x41c03e81490cda 0x442683bf0062 0x24010802f0056) (w 0x1341618067005a 0xa000c0110032 0xfc02480070016 0x44033802d001e)) (q (w 0x7c14c884c8007 0x4006858d0202 0xb40018027005e 0x342003c01100ce) (w 0x216c4518299002a 0x400d8193059e 0xbc0088067005a 0x1d32003c0070006))))) (q (q (w 0x1400b801302b6 0x744268855077e 0x10bc011808f009a 0x940148627020e) (w 0xc017800700fa 0xb4000801b0326 0x1100ce 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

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
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
