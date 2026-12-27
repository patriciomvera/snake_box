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
private def s2485729 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3490145) (lf 141839281831940) (lf 141839281831940)) (lf 15235080355) (lf 11953940561512800755716) (lf 57731273498665)) (node (lf 1433759) (lf 58827831877675) (lf 114912724066449) (lf 1007735)) (node (lf 5838675991) (lf 4362477585) (lf 53332287332425) (lf 3514795)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 1843297) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (lf 3020201989) (lf 127008023060679) (lf 7315742763)) (node (lf 14027202705) (lf 26941055131685) (lf 14430134419) (lf 958549)) (node (lf 84628054252196339615170568) (lf 1387172460931514388) (lf 1008925627905540248) (lf 3490065)) (node (lf 10671579287) (lf 12953559197) (lf 9445746396616225063072) (lf 3506497))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56627600613411) (lf 8560262138234951729288) (lf 13429720636300764741676)) (node (lf 15944596496403) (lf 4228259887) (lf 972894631594852500) (lf 17181802684)) (node (lf 32437673631771) (lf 532537) (lf 51133398294557) (lf 3391773)) (node (lf 35736342732817) (lf 12953575583) (lf 57731139018789) (lf 3162443))) (node (node (node (lf 42334217805837) (lf 1572928) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826474012186542088) (lf 14027432133) (lf 16040911023)) (node (lf 86321931657363) (lf 8781505959783715651750) (lf 122610110881943) (lf 2105537)) (node (lf 981886983952621714) (lf 11585104751533025091626) (lf 14832803997) (lf 3522857)) (node (lf 106113677893777) (lf 7121298999747529801888) (lf 61029808136231) (lf 3408215)))) (node (node (node (node (lf 10872832132) (lf 3391845) (lf 10872832132) (lf 10872832132)) (lf 1351717) (lf 117111478853765) (lf 7047258185)) (node (lf 2214731789) (lf 10994736881380318601250) (lf 114912656949392) (lf 1007699)) (node (lf 118207768879251) (lf 106114751766697) (lf 12691760790363645214744) (lf 3211529)) (node (lf 2214846487) (lf 4362575917) (lf 53332287299617) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (lf 95119098552483) (lf 1646665) (lf 15906726059)) (node (lf 1812127763) (lf 90673421238059478307651596) (lf 51132995510293) (lf 974935)) (node (lf 101715094446217) (lf 4228325415) (lf 8255168603) (lf 3522835)) (node (lf 14966579351) (lf 4362592315) (lf 6778806307) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 3277179) (lf 92919001325701) (lf 92919001325701)) (lf 6912532515) (lf 181426532859980) (lf 15906676941)) (node (lf 46731190509587) (lf 7449468967) (lf 52232775720983) (lf 17248936159)) (node (lf 50031738740763) (lf 4362543129) (lf 51132995575837) (lf 3178785)) (node (lf 53328528744465) (lf 1581121) (lf 107598382910851810972958756) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 1736788) (lf 95118293082253) (lf 95118293082253)) (lf 128105521225897) (lf 15906480325) (lf 7449747505)) (node (lf 117108525703317) (lf 35737416622121) (lf 8191327264458147414166) (lf 3187075)) (node (lf 85837127663780156267462668) (lf 105016045559979) (lf 53332690034775) (lf 3440941)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 108203214782563847118569510) (lf 3539287)))) (node (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (lf 3020202019) (lf 1026937276964864197) (lf 13282128667113555558440)) (node (lf 82209907429036952849055752) (lf 129204227498147) (lf 6107603027) (lf 2023635)) (node (lf 117658348609682) (lf 797232803100295312) (lf 123709622509769) (lf 3195149)) (node (lf 4228112407) (lf 106115557187757) (lf 106390194929471084095471648) (lf 3440955))) (node (node (node (lf 22541666164741) (lf 3408241) (lf 22541666164741) (lf 22541666164741)) (lf 125905692598437) (lf 99135754527527676485877828) (lf 1941613)) (node (lf 12013707411) (lf 130303739125901) (lf 102762974708232082422267924) (lf 8255266875)) (node (lf 119309428007049) (lf 7986470935) (lf 104576584825608357357961242) (lf 3375385)) (node (lf 18144022470681) (lf 4362592287) (lf 15772459235) (lf 3227975))) (node (node (node (lf 110511187435657) (lf 1245208) (lf 110511187435657) (lf 110511187435657)) (lf 127004935774371) (lf 15705260236) (lf 1067481769849749676)) (node (lf 1677893637) (lf 12819243183) (lf 65427317907479) (lf 140753999085790)) (node (lf 120407194837147) (lf 3825541145) (lf 14832853205) (lf 3211559)) (node (lf 88521357631641) (lf 96718788228421268288241712) (lf 128108474425509) (lf 3342673))) (node (node (node (lf 918828891648401540) (lf 1867876) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 15906480269) (lf 13577299093589848621104)) (node (lf 954846693886673028) (lf 26941055115281) (lf 9076798001593970114710) (lf 3285391)) (node (lf 103914386186389) (lf 102816351084699) (lf 1576312102422495262) (lf 3359023)) (node (lf 2617548835) (lf 55530505183301) (lf 9076870068535266394310) (lf 3244383)))) (node (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 1026937276964839556) (lf 128108474212521)) (node (lf 10805715081) (lf 837765199746654370) (lf 14430150867) (lf 1728691)) (node (lf 31337759301641) (lf 3825508373) (lf 123709622493337) (lf 3244303)) (node (lf 10805829787) (lf 12685107373) (lf 9445746397716005191888) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (lf 1026915284114751620) (lf 128107132035271) (lf 7315693645)) (node (lf 14161207443) (lf 8707709974640019669132) (lf 121510599237829) (lf 17248919741)) (node (lf 7969822186296669536392) (lf 1396180759832100886) (lf 999920078253867162) (lf 3490073)) (node (lf 53330676293663) (lf 106115691405487) (lf 15772442787) (lf 3424585))) (node (node (node (lf 900812294115631236) (lf 126455112319016) (lf 900812294115631236) (lf 900812294115631236)) (lf 1384489) (lf 6241755205) (lf 7449927727)) (node (lf 46731190509573) (lf 16040452267) (lf 103367511432038939215052822) (lf 135255903944894)) (node (lf 120409073901723) (lf 12886417560) (lf 123709890928797) (lf 3408169)) (node (lf 123708011454623) (lf 96718788228420168508112928) (lf 1044961022799544484) (lf 3473749))) (node (node (lf 385055) (lf 1400875) (lf 6510223433) (lf 974965)) (node (lf 1677910035) (lf 3288702993) (lf 48934106603545) (lf 3375365)) (node (lf 121506572181645) (lf 846779546229620890) (lf 14967070935) (lf 3391797)) (node (lf 12013838499) (lf 55530236715013) (lf 9076870067985174806694) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 12013887651) (lf 11953940565911115702276) (lf 7047274569)) (node (lf 11678236816) (lf 58827026554915) (lf 123709085556881) (lf 974947)) (node (lf 5838659603) (lf 97318524526761) (lf 53332287332377) (lf 3547567)) (node (lf 8117414155484147122316) (lf 4094124077) (lf 70925010329693) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (lf 6778363941) (lf 14362935495) (lf 109412288176133265261609002)) (node (lf 7674638256168252833928) (lf 59926403964965) (lf 14698569875) (lf 2023543)) (node (lf 84628054252200188107210760) (lf 1387172460662915092) (lf 1008925627771322520) (lf 3358995)) (node (lf 12819095707) (lf 12684992669) (lf 1859683) (lf 3522881))) (node (node (node (lf 9740205152083120300036) (lf 3449251) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 3154452519) (lf 8560262142083443769480) (lf 15906726117)) (node (lf 1677893651) (lf 7449485359) (lf 990909030104334484) (lf 17181671612)) (node (lf 32437539397651) (lf 466985) (lf 53332555767885) (lf 3490077)) (node (lf 53328528777233) (lf 12819325103) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 9887797112474236461060) (lf 125357748158536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826477860678565896) (lf 14832771277) (lf 131407344877742)) (node (lf 117108257235091) (lf 1450033) (lf 119311441649815) (lf 17248821441)) (node (lf 1286173) (lf 11585104751533025091610) (lf 14832738461) (lf 3195179)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 108203214782563847118798918) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 125907571875973) (lf 7047258153)) (node (lf 2214731785) (lf 102816082665643) (lf 123159329734800) (lf 811091)) (node (lf 118208171548823) (lf 97318390276241) (lf 123709622509781) (lf 3227913)) (node (lf 4228128799) (lf 4362575901) (lf 106390194929471084095537232) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 40136939708425) (lf 16040943787)) (node (lf 10109185061857406386195) (lf 90673421238059478307602444) (lf 102762974726248130400632900) (lf 2023655)) (node (lf 119307280490633) (lf 3825524759) (lf 6376087579) (lf 3178773)) (node (lf 14966841503) (lf 35738356244527) (lf 7181492323) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (lf 6912598055) (lf 1794253) (lf 15906676909)) (node (lf 5704425491) (lf 7449600047) (lf 48934106488855) (lf 17248936127)) (node (lf 10404368998033204142098) (lf 3825541145) (lf 123709890978005) (lf 3359011)) (node (lf 53330676293657) (lf 35738356260913) (lf 107598678058756990325784612) (lf 3342667))) (node (node (node (lf 95118293049477) (lf 1753174) (lf 95118293049477) (lf 95118293049477)) (lf 128104984289417) (lf 13758931085) (lf 7315529777)) (node (lf 117108257235077) (lf 3288719401) (lf 9076798002144061571222) (lf 3195139)) (node (lf 85837127663781805736230924) (lf 105016045559963) (lf 53332690001951) (lf 3457325)) (node (lf 123708011454609) (lf 9445602263833815416992) (lf 128108608643239) (lf 3342681)))) (node (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (lf 55528357404707) (lf 954875284611965060) (lf 128108608659657)) (node (lf 10805715085) (lf 129205167038635) (lf 5704933395) (lf 2023603)) (node (lf 1253401) (lf 12550824099) (lf 123709622509721) (lf 3244301)) (node (lf 6375596055) (lf 106115557187741) (lf 106390194929471083827036192) (lf 3506491))) (node (node (node (lf 40133852209157) (lf 3441009) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 99135754527527676485877768) (lf 7315742821)) (node (lf 14161191059) (lf 6936768500368374268044) (lf 102762974726246480931749908) (lf 8255135803)) (node (lf 6789122479188201341064) (lf 7986274327) (lf 14967087323) (lf 3408153)) (node (lf 35736342749213) (lf 4228341807) (lf 15369789603) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 1277980) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 1679437) (lf 1957999)) (node (lf 46730922074117) (lf 16040468655) (lf 103367511432038939215151174) (lf 140753999085758)) (node (lf 102814874558611) (lf 35737953443865) (lf 14832853149) (lf 3227943)) (node (lf 106113677910173) (lf 96718788228421268288241696) (lf 130307766132933) (lf 3375445))) (node (node (node (lf 918828892453707908) (lf 1884262) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118005452542083208) (lf 1712209) (lf 13577380159482921353264)) (node (lf 954848892909928580) (lf 3288703017) (lf 1777753) (lf 3293443)) (node (lf 121506572230797) (lf 855787295844221098) (lf 15101321435) (lf 3457327)) (node (lf 2886000675) (lf 42336097181701) (lf 9076870068535266394278) (lf 3277151)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506535) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751766533) (lf 1630279) (lf 128108541542600)) (node (lf 11879456905) (lf 1053937981860438178) (lf 14698586323) (lf 135255098540210)) (node (lf 48930482233353) (lf 4093943829) (lf 119311307448473) (lf 3260687)) (node (lf 10805829783) (lf 12685107357) (lf 9445746397716005191840) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (lf 1026915284316102788) (lf 128107668906181) (lf 7315693613)) (node (lf 12013756563) (lf 8707709976289488437388) (lf 121510330671253) (lf 17248788669)) (node (lf 7969822190145161576584) (lf 1396180759429300246) (lf 1810525) (lf 3522841)) (node (lf 18143888220177) (lf 106115691405471) (lf 1053968771944571042) (lf 3457353))) (node (node (node (lf 1155085) (lf 1376296) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 5167947789) (lf 1648378493627318318)) (node (lf 5704491029) (lf 12819226791) (lf 103367511432038389123694614) (lf 2105473)) (node (lf 120409073868947) (lf 12416516248) (lf 15101305037) (lf 3424553)) (node (lf 88521223381137) (lf 106115691421881) (lf 1062975421309026468) (lf 3490133))) (node (node (lf 148437157003280) (lf 32438747504683) (lf 53331750363153) (lf 1007733)) (node (lf 47830433718291) (lf 35737416572945) (lf 53332287348809) (lf 3449251)) (node (lf 6936696433977169445004) (lf 1548349) (lf 14967070879) (lf 3424565)) (node (lf 15235063971) (lf 55531042086981) (lf 1908841) (lf 3408225))))) (node (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (lf 15235113123) (lf 125907840344261) (lf 7047274537)) (node (lf 1187857) (lf 58827831894059) (lf 123709085524113) (lf 974931)) (node (lf 5838725143) (lf 106114751783085) (lf 48933972287513) (lf 3383707)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 53332690051105) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 6778298373) (lf 15436677319) (lf 16040960235)) (node (lf 1204243) (lf 90671650296583557193433100) (lf 981902380739747986) (lf 7986798679)) (node (lf 84628054252200188107194376) (lf 1387172460931350548) (lf 1794139) (lf 3391763)) (node (lf 14966579355) (lf 864795044787617948) (lf 6913040483) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (lf 6912548903) (lf 876621) (lf 130307900350637)) (node (lf 46730922074131) (lf 3154468903) (lf 990910679573102740) (lf 140753327849660)) (node (lf 50029725442067) (lf 466969) (lf 53332555767837) (lf 3522845)) (node (lf 53330676293661) (lf 12819325087) (lf 107598678076773038304280644) (lf 3244363))) (node (node (node (lf 9887797121270329483268) (lf 1638472) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824393) (lf 15906513101) (lf 8657952877)) (node (lf 117108525670547) (lf 35737416622125) (lf 122609976533143) (lf 17248821441)) (node (lf 51129505521677) (lf 11585104750433446215706) (lf 8265136760400524181660) (lf 3309867)) (node (lf 106113677861009) (lf 9445602264933595545760) (lf 108203214782563847118798886) (lf 3473751)))) (node (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (lf 2751766563) (lf 125908377247941) (lf 57731139051561)) (node (lf 3288473609) (lf 129204361732267) (lf 1728595) (lf 13651140118578578866258)) (node (lf 86871620378770) (lf 106114751766673) (lf 119311441764553) (lf 3326217)) (node (lf 2080595991) (lf 35738221912093) (lf 106389051217826615441096736) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 57729259986953) (lf 15772442795)) (node (lf 10134659219) (lf 130304007577771) (lf 102762089264516544363790356) (lf 2023639)) (node (lf 119309428007061) (lf 4228177943) (lf 6107586587) (lf 3211543)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 6913024035) (lf 3342661))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (lf 10847144907794660253730) (lf 1925325) (lf 130307497500845)) (node (lf 1946361877) (lf 91277957943850287122169894) (lf 65427317907527) (lf 17248805055)) (node (lf 10404369013426501148690) (lf 4362543145) (lf 15101305051) (lf 3391779)) (node (lf 53330676293649) (lf 70922862583869) (lf 107598678076771388835266596) (lf 3440973))) (node (node (node (lf 112710479093893) (lf 1835104) (lf 112710479093893) (lf 112710479093893)) (lf 6789194545579406164104) (lf 15906611405) (lf 13577380159482921549904)) (node (lf 117108525670533) (lf 4362477615) (lf 9076770979996205891734) (lf 3227907)) (node (lf 103914654638235) (lf 103916399648923) (lf 52232909938719) (lf 3506477)) (node (lf 8264866511433774596240) (lf 1613893) (lf 128108608413863) (lf 3359067)))) (node (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 6778298403) (lf 1026932878649892996) (lf 128108608659625)) (node (lf 11879456909) (lf 102816082649251) (lf 6107619411) (lf 1859795)) (node (lf 13745439023113) (lf 12550824083) (lf 119311441666201) (lf 3162383)) (node (lf 6375858207) (lf 12953559227) (lf 106390194929469984315408416) (lf 3277119))) (node (node (node (lf 40134925950981) (lf 3457393) (lf 40134925950981) (lf 40134925950981)) (lf 125905692565637) (lf 99135754527527676485861384) (lf 7315742765)) (node (lf 10403111059) (lf 8707709976289488486564) (lf 102762974726248130400518164) (lf 1702428286225432634)) (node (lf 7969714099905612644488) (lf 1396149973103722518) (lf 14832853147) (lf 3424537)) (node (lf 53328528793629) (lf 4228341791) (lf 15772475619) (lf 3375433))) (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 95668787273890) (lf 5436448837) (lf 7449960551)) (node (lf 5704458261) (lf 11745452199) (lf 103367511432038939215151126) (lf 140753998954686)) (node (lf 120407060603027) (lf 106115288604825) (lf 123709890928845) (lf 3309863)) (node (lf 106113677910169) (lf 96718788228421268288176160) (lf 1062977070778040516) (lf 3391829))) (node (node (lf 253969) (lf 8560118009301034123400) (lf 53331750395977) (lf 13577380159482652917808)) (node (lf 1237015) (lf 35737416605713) (lf 53332287348821) (lf 3326211)) (node (lf 103914654638229) (lf 855787295844221082) (lf 15101321431) (lf 3522863)) (node (lf 10699552938607316860963) (lf 55531042054213) (lf 9076843046387410583718) (lf 3318163)))) (node (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 6778331173) (lf 56630687899719) (lf 128108541313192)) (node (lf 11879587985) (lf 1053944579064422562) (lf 14295916691) (lf 7852564565)) (node (lf 84626873552489231146975240) (lf 1387141674337337364) (lf 123709622395033) (lf 3293455)) (node (lf 12819112095) (lf 106115557073053) (lf 9445746397716005126304) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 128106595131529) (lf 7315497005)) (node (lf 7748434236364146507923) (lf 1433647) (lf 990910679573217476) (lf 15906611389)) (node (lf 7969822190145161560200) (lf 1396180759831953430) (lf 53332555817045) (lf 3195163)) (node (lf 35736342732825) (lf 12953575611) (lf 1876069) (lf 3490121))) (node (node (node (lf 24740957921293) (lf 1409068) (lf 24740957921293) (lf 24740957921293)) (lf 22542605918217) (lf 7315628109) (lf 16040943847)) (node (lf 5704425477) (lf 16040452263) (lf 119311441748119) (lf 8657838145)) (node (lf 837756402579759250) (lf 1531963) (lf 15101304989) (lf 3457321)) (node (lf 106113677893785) (lf 106115691421857) (lf 1062977070777794724) (lf 3539285))) (node (node (lf 1302673) (lf 32438613270563) (lf 6510223377) (lf 958563)) (node (lf 2080579607) (lf 4362477609) (lf 53332287348761) (lf 3482023)) (node (lf 8117288054694580748428) (lf 4362575931) (lf 14967038111) (lf 3473717)) (node (lf 11476983971) (lf 55531042021381) (lf 7047274597) (lf 3440993))))) (node (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 125908377215173) (lf 57731273269289)) (node (lf 1140957193) (lf 10994736874783114616866) (lf 123159329734856) (lf 1007715)) (node (lf 10256777031044749778962) (lf 106114751783081) (lf 53332287234073) (lf 3178761)) (node (lf 1302559) (lf 33539064438813) (lf 70925010329681) (lf 3473719))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 88255274378863047984037892) (lf 15436792007) (lf 15906726115)) (node (lf 1543675923) (lf 90673421238059478307651620) (lf 1744981) (lf 974951)) (node (lf 88520954929289) (lf 11363716799950965997588) (lf 6376104027) (lf 3490067)) (node (lf 12819095703) (lf 1564735) (lf 7181475939) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (lf 3154436131) (lf 876635) (lf 15906726061)) (node (lf 1946329107) (lf 4228243495) (lf 1761367) (lf 15839494332)) (node (lf 50031738724379) (lf 4362543145) (lf 53332555702301) (lf 3440927)) (node (lf 35736342700049) (lf 864796144299262110) (lf 107598678076773038304280612) (lf 3260747))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289445) (lf 14832738501) (lf 8657952817)) (node (lf 86321931657349) (lf 3288719405) (lf 9076798002144061571270) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 105016045559987) (lf 1826911) (lf 3391789)) (node (lf 123705863905425) (lf 9445602264933595480224) (lf 108203214755541699262988326) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 125908377182341) (lf 7047028777)) (node (lf 5435957257) (lf 102815948431523) (lf 5839167571) (lf 2023651)) (node (lf 117658348617879) (lf 106114751733905) (lf 119311441764505) (lf 3178765)) (node (lf 4228112411) (lf 4094009373) (lf 106390194929471084095537184) (lf 3391803))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 44535120437257) (lf 1071986469458690218)) (node (lf 10403094675) (lf 130303739125925) (lf 102762974726248130400632852) (lf 16577781975)) (node (lf 119309428072601) (lf 7986470951) (lf 8255135771) (lf 3277079)) (node (lf 1318945) (lf 4362592303) (lf 15504023779) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196643) (lf 1925339) (lf 15906480301)) (node (lf 46731190542357) (lf 11879702695) (lf 52232641372183) (lf 16040845503)) (node (lf 102815008792731) (lf 4362543129) (lf 123709890977949) (lf 3178789)) (node (lf 87046200935750735069642768) (lf 96716463925156082222497824) (lf 107598678076773038304034852) (lf 3244369))) (node (node (node (lf 918820095555379332) (lf 126459138850916) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123428) (lf 14832738445) (lf 13577380159482921549872)) (node (lf 702645114753925252) (lf 35737416605737) (lf 9076798002144061472918) (lf 3252619)) (node (lf 121506840682651) (lf 105015911276699) (lf 1576312652513886238) (lf 3522861)) (node (lf 1335331) (lf 46734412161093) (lf 131407143297191) (lf 3211615)))) (node (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (lf 3020234789) (lf 1026937276696404100) (lf 128108608430249)) (node (lf 14026940557) (lf 129205167055019) (lf 5839151123) (lf 1859763)) (node (lf 18143619768329) (lf 102266595197074) (lf 123709622493385) (lf 3211535)) (node (lf 86441664369572614550798358) (lf 103916399599773) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 1026915284316102818) (lf 114912455614661) (lf 59930565189677)) (node (lf 12013723795) (lf 8707709976289488486540) (lf 119311307530389) (lf 17248919773)) (node (lf 7969822190145161576596) (lf 1396180759832100902) (lf 14967070875) (lf 3473689)) (node (lf 35736342749209) (lf 11732417495893935505438) (lf 15504007331) (lf 3408201))) (node (node (node (lf 900803498022609028) (lf 125355600674856) (lf 900803498022609028) (lf 900803498022609028)) (lf 126455515504802) (lf 7315529805) (lf 7449960495)) (node (lf 1946329093) (lf 12819226795) (lf 103367511405016791359471638) (lf 140753462083774)) (node (lf 120409073885339) (lf 12886417576) (lf 15101305045) (lf 3375401)) (node (lf 123705863954585) (lf 96718788228421268019740704) (lf 1062977070778040484) (lf 3424597))) (node (node (lf 385041) (lf 8560118009301034107016) (lf 6510223437) (lf 13577380158383141290032)) (node (lf 17044108140563) (lf 4362477613) (lf 48934106603593) (lf 3350935)) (node (lf 121506840682637) (lf 855787295844155546) (lf 15101321375) (lf 3375413)) (node (lf 11208532131) (lf 46734143692805) (lf 9076870068535266164902) (lf 3342687)))) (node (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (lf 55528088969221) (lf 179227241136199) (lf 1925227)) (node (lf 14027071633) (lf 1417261) (lf 14698602707) (lf 958565)) (node (lf 84628054252200188107210772) (lf 1387172460931514404) (lf 1008925627905638600) (lf 3326223)) (node (lf 14966595743) (lf 12953559213) (lf 9445746397715736690848) (lf 3473729))) (node (node (node (lf 9740061028098951421956) (lf 3391859) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 2751782947) (lf 8560226109437932765320) (lf 59930162339885)) (node (lf 1220629) (lf 3288719399) (lf 990910679573217428) (lf 17181802716)) (node (lf 1269787) (lf 1515577) (lf 53332555816989) (lf 3244315)) (node (lf 53328528777241) (lf 12953575599) (lf 59930162520101) (lf 3539273))) (node (node (node (lf 24740957888517) (lf 1523770) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826477860678582308) (lf 100344827939109294114897932) (lf 16040943791)) (node (lf 83418980732527781374738436) (lf 16040583343) (lf 122610110881991) (lf 2105569)) (node (lf 981871590655615122) (lf 11584834534455803985946) (lf 14832804045) (lf 3506473)) (node (lf 123705863938201) (lf 106115691389089) (lf 1892455) (lf 3359063))) (node (node (lf 1433745) (lf 58826892337187) (lf 12396644407632368042000) (lf 958547)) (node (lf 47830836387863) (lf 3288670225) (lf 48934106505241) (lf 3490053)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 1008928926708973726) (lf 3506485)) (node (lf 12013854883) (lf 11953868503918762827780) (lf 57731273498697) (lf 3473761))))))
set_option maxRecDepth 65536 in
private def p2485729 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0xea443ac2f707a1 0x21de42f885d06fe 0x163a43cc4070979 0x165243dc53f0ad2) (w 0x179243ec4770a8e 0x12d243fc24b0cb2 0x1de2256c4ad0cfe 0x1bec3bd44b59096)) (q (w 0x220e2ab86be9103 0x112437688410f89 0x1fc1e348858002 0x156c228488780fa) (w 0x212c3ea48898a9a 0x223607a83389117 0x20323d1c7030f45 0x22463be888f906e))) (q (q (w 0x1bbc37648938b8e 0x1c4c377c0010ddb 0x5ac0b380650286 0x1bac42387168e27) (w 0x1e7244ac00100f6 0x21343c148979086 0x204a44dc7991133 0x128c34d4813909a)) (q (w 0x1f6e38087da913b 0x20a44fc21d063d 0xc7a450c1d903d6 0x85c18f48a38446) (w 0x1ec37b871e914b 0xaea38fc7b30def 0x211438348a780d2 0x22a603d80430e2a)))) (q (q (q (w 0x20a41ec83d0d19 0x127425f48ab83ce 0x1f6c3bf48ad81c6 0x1de44258732915f) (w 0x139a458c1210ef3 0x1c0c3c048b38932 0x19e412285e48f03 0x210c3f148b58cfa)) (q (w 0x22e62b086c6916f 0xf6245dc49909d5 0x2d408648bd837a 0x18542f948bf8342) (w 0x127434d48c18b5e 0x23161a983d69187 0x231e2a281c50b1d 0x205a3c5c7030f15))) (q (q (w 0x126427648179086 0x232e42587fa9193 0x1e84400c8031001 0x233e2ab84be919b) (w 0x1f0a468c5610d85 0x1ec2248717108e 0x1e0c426873091a7 0x57a46ac11f0f07)) (q (w 0x22643ab48d7834a 0x236e28a886a91b3 0x2f2405c8431015 0x38c00440bd893a) (w 0x237e1aa886091bb 0x1d8a470c51b10d1 0xe2c1e74763908e 0x239625a879a91c7))))) (q (q (q (q (w 0xe2c47188e7863a 0x23a632586c091c7 0x1da23eac8cb0fa9 0x1d9a3bdc77b1086) (w 0x232e3cd87679096 0x13aa39ec8470e79 0x23b62ba88eb8d5a 0x1302477c48f0961)) (q (w 0x237634a85b311ba 0x106237dc6fb0ff9 0x1066221844108c2 0x8e2478c49b097d) (w 0x23ce13b827503ee 0x20c4404c84b1011 0x23de183808291eb 0x1daa3b3c7671061))) (q (q (w 0x1c0c3a2476b906e 0x20c637e877c8e8b 0x23e6168819d0105 0x203640688370fb1) (w 0x172a47dc3bb0105 0x23fe19188fd9122 0x13b2480c4070bb1 0xf3a481c4210d5e)) (q (w 0x1a8443349058752 0x119c35f48678d3e 0x14ec35f490788d2 0x1d02485c6311213) (w 0x192c2eb47419096 0x243e2d785d4921b 0x20a488c8e507b1 0x1a84434491385ae)))) (q (q (q (w 0x245e4578324922b 0x9da48cc8af0961 0x20a48dc27503ee 0x1b0a48ec3bf0782) (w 0x24862b0891f8742 0xa9415586210511 0x24961cd86c29247 0xde4489c19d1225)) (q (w 0xee447d492786ea 0x158424c84be8773 0xdd2494c0e911f7 0xa3c1bc492b874e) (w 0x1c143c68362925b 0x15d435686d48e0b 0x20a498c6df125f 0x2412499c3c3078a))) (q (q (w 0x239c1ec493586fa 0x1c063808742926f 0x11223a1c3a906c5 0x23d433b47c38f86) (w 0x24ee21084f09273 0x175249ec6e10d81 0xb6c13a493f880e 0x1f5e42187d685b7)) (q (w 0xc7a4a0c21d10e1 0x25162e589439122 0x251e21386170845 0xc044a4c47d0ced) (w 0x92c12488949297 0x253619c83370206 0x11224a7c37d063d 0x20a374c6e90f82)))))) (q (q (q (q (q (w 0x11023e0c09d05a6 0x13024a8c04b0812 0x16c42ea495381d6 0x255e11585d692ab) (w 0xa624acc49b0979 0x94412983bd0462 0x17cc369862f0bae 0x256e2d7865d0c86)) (q (w 0x2576119840f0bb1 0x16bc20386130bb1 0x258624d84c292bf 0x37c37388450e55) (w 0x8cc13940df8002 0x1c6c41587948e57 0xc3c1aa83e88f2b 0x1411d496383ca))) (q (q (w 0x21343ef4237846e 0x1a8406a83268477 0x25862a889608fbf 0x2596122860704c1) (w 0x259e300824504bd 0x25a63538245066d 0x1abc21086130be9 0x11e4219496b8b5e)) (q (w 0x75c455496d8c1e 0x11a401084129157 0x8cc13985d70bb2 0x18544ab496f92ba) (w 0xa4c15c49578b5e 0xe0c45249718732 0x194c20d85f892e7 0x1cd24bac6750862)))) (q (q (q (w 0x102c2ec4977912e 0x16c444486be92f3 0x1ce6401873892f7 0x25f616a81fd0539) (w 0x1bc622486f10f8d 0x176a1bfc37f07a1 0x11c40c247c7881a 0x11c61d081dd0d8a)) (q (w 0x175a4bfc0d50961 0xf409249818c2a 0xbdc1ec4983837e 0x261e1fa84ac930b) (w 0x16324c4c3f511dd 0x14044c3498b8ace 0x172c34584b0930f 0x263e31d85c6931b))) (q (q (w 0x36c4c3c545130d 0x140c0e5811e9323 0xfd430485ce9327 0x16162c2811e932b) (w 0x1d624cbc5a50b89 0x1f1422449999012 0x266e23c85948f8b 0x1d6a4cec8970f71)) (q (w 0x23342ca4897912e 0x1d6e421875a933f 0x1d7244bc89704c5 0x6940b046fd8dfa) (w 0x268e44883249343 0x1ea4d2c7790249 0x1c0c39d47178e2e 0x1cd642187348e07))))) (q (q (q (q (w 0x20a39dc5071305 0x179a4c1c30d060a 0x1aa419c49a7883a 0x20c43ae49a98202) (w 0x20c61fa89968ebb 0xc8a4cbc34f064d 0x3e444a49ab843a 0x1a2425749ad81fa)) (q (w 0xf3c44d89a8935f 0x22124d8c3490752 0x22124d9c5ab0b5a 0x179c2f182490caa) (w 0x26d630183f71366 0x14e24dbc0550881 0x1a844bf49b98aa2 0x26ee1be832092ff))) (q (q (w 0x26f609287790641 0x18044b389990b8d 0x182c13149998b4a 0x3544de49bf843a) (w 0x226c1e949c18a06 0xc843bc811c9387 0x1f2e3e58448823b 0x14824e2c0cd1379)) (q (w 0x158426184c50932 0xc8445784ae938f 0x270635089c09393 0x1f8a4e5c30907c5) (w 0x8ec3da46fb8df6 0x180c20e843109a6 0x1c2e420870a8fc7 0x4824e6c05504e9)))) (q (q (q (w 0x21043d549cf8202 0x211437380008f57 0x1a40ed818493a3 0x12542b484d293a7) (w 0x275e147820693ab 0xa6a4ecc2330bad 0x159c27549db8c56 0x3d427549dd81ea)) (q (w 0x278634289c893bf 0x17ca395c04d0e55 0x19da4f1c2530cc2 0x123c26b49e588f2) (w 0x27a602780a293cf 0x215a47bc30f11ed 0x20a4f5c223042e 0x123c25749ed834e))) (q (q (w 0x27c608484ea93df 0x27ce191875d04bd 0xf9a4fac42109cd 0x27de48e8083060a) (w 0xdd24fcc06902f5 0x20ac38d49fb8a6a 0xedc3ca807a8e37 0x1abc21084ee876f)) (q (w 0x13a434884ee8f2b 0x13be32e86d289d3 0x1ec38a88450e91 0x20ae34983728e93) (w 0x8044fec1ff0d35 0x18a441586d28403 0xa4c1b9482b8c4a 0x4f2500c39713ff))))))) (q (q (q (q (q (q (w 0x159c2734a0380aa 0x4376873e940b 0xa3c1b9414b8296 0x1cfe426883c8ddb) (w 0x89c37388450e9d 0x27447c42278002 0x1b9e426878c813b 0x23a7c3630eee)) (q (w 0x94c17046eb8dd6 0x1c6e38d807a85c3 0x13523c6c421136d 0x17c241ec48f0202) (w 0x276a47cc6af0842 0x191c4b849b785b2 0x254628d895092e3 0x278a4dcc49b1371))) (q (q (w 0x1a9c43f49db8d56 0x24d61a0893490ff 0x252a238c56308e1 0x1a744ca494b8dba) (w 0x20f627c883c932b 0x256a4f0c67913c1 0x1a744c6495b8d56 0x1f8e35287e2931b)) (q (w 0x26d24a6c6a51299 0x1bd400049b587de 0x637980008deb 0x6a379c6f90035) (w 0x1c6403d401b8dfe 0x1bfe38a807a8df3 0x24203dc71d00f5 0x1c9405540918e42)))) (q (q (q (w 0x1c6639380aa8e2b 0x2aa38ec7230155 0x1d1c0cb40ab8e52 0x1c863a681f4832f) (w 0xb320fac74b03e9 0x1dc416647238ee6 0xb363ba82cc8e4b 0x117a224c7c90891)) (q (w 0x1fb4298445f8f9a 0x1c9e41086228a63 0x1a32311c8230c45 0x212435a468d907e) (w 0x1c76426871c8d6b 0x1c920fac84d03e9 0x21342984725909a 0x1c9e42687268a63))) (q (q (w 0x2062394c8370f75 0x20dc41a4747906e 0x1c8e41b87228e97 0x1f9a3a6c8030f79) (w 0x200c00d47719006 0x24640180908037 0x1e3a38cc8030e31 0x212c38a47739096)) (q (w 0x1c8642587208e2b 0x1ee2346c84b0d19 0x1e943b747759086 0x1d863d287608edf) (w 0xb32055c7a50155 0x211437f42cd8f4a 0x1c4642387108dff 0x1baa3c7c8470f51))))) (q (q (q (q (w 0x211c3e146eb908e 0x1ea642087b08f4b 0x23a9c8410ea5 0x1fd403d40018fea) (w 0x11263fa844880f7 0x1bd2386c7970e19 0x1aa441e46f58f2e 0x1ec630a895a8f2f)) (q (w 0x223dcc6a71369 0x56c00447bb8626 0x1f0e34c84c28f7b 0x4f4099850f0221) (w 0x20c0a783768f93 0xc5405e47cd8772 0x1f9e3498374817b 0x1f323f6c5a70e7d))) (q (q (w 0xc161c88305061a 0x130a1c8c7bd06e9 0x1eea3e6c46d08d2 0x16c434d47bb862a) (w 0x13ac35784248feb 0x12d43c2480389d2 0x208619c83211033 0x208e18a89ff08a1)) (q (w 0x20d624d85730a71 0x20de32e85b50c5d 0x229a41ec6f70fed 0x4a4137483f872e) (w 0x2d4088412984e2 0x19742f840b58342 0x11ec04848418d56 0x1f4188409180ba)))) (q (q (q (w 0x210e4bb81248623 0x17642eb84690825 0x1c7e38f841e908b 0x26b2423c2f30ced) (w 0x14f42b84849847e 0x212612188489097 0x213601e850712d9 0x19da1bfc2ef06fd)) (q (w 0x1a54273495b8c62 0x43b2828692db 0x159c20d84e892ef 0x278e23b88d2936b) (w 0x1cda4ffc6950be1 0x267421a4a078e52 0x13b436489fe933b 0x18ec4ca49ff89d2))) (q (q (w 0x1a8406a83209413 0x1e6c25a88a49417 0x283e3b087be941b 0xaaa508c493095d) (w 0x7d2509c2f100ba 0x98a50ac27d0b5a 0x49250bc03d0c1e 0x1b1250cc0370392)) (q (w 0x20641914a1b8c62 0x1e5c2c284ae943b 0x1dfc11d87390fb6 0x40424785030eee) (w 0x14f42a187ca8b0b 0x172a50fc6f50f2f 0x2e434d4a2187ea 0x33c2a284ae8173)))))) (q (q (q (q (q (w 0x18943314a238a06 0x289e10c85c6944b 0x171a514c8090f6d 0x24da515c5a50c02) (w 0x1d1c3be4a2d842e 0x28c647283d2945f 0x28ce4dd837d1221 0x124c0a180f70e31)) (q (w 0x1f143e586ef0dee 0x35413e827b0502 0xa04374870e81ef 0x28d615582a700c6) (w 0xa9c030805f01ed 0x1dac3bf8a130556 0x85c1a887df0efa 0x28de0a1836481ef))) (q (q (w 0xc7a51cc7810645 0x17843374a3b91ca 0x101430985d4947b 0x124429e84ae947f) (w 0x18cc2d385c69483 0x3c605780f09487 0x1e92522c6390f89 0x291e52185cf07f6)) (q (w 0x29262488527095d 0x292e0db8193023d 0x14c2526c64b0d8d 0x12440a385411492) (w 0x12bc22c84b0949f 0x1c5c32b87c488b3 0xf4a528c6eb0dde 0x29561c08a53838a)))) (q (q (q (w 0x49252bc1c30b29 0x171a52cc037038e 0x2541f54a5b841e 0xdc0dd812494bb) (w 0xbc6178826294bf 0x290c52386390f49 0x2986035802c948f 0x298e018821f04c5)) (q (w 0x1672532c5b30bb5 0x71c37c4a678aea 0x29ae121833694d3 0x212619b88490671) (w 0x29b6105823f04bd 0x1a6a49dc6af1275 0x14442cd4a6f893e 0x16bc30985d694e3))) (q (q (w 0x296e2d48a5a94e7 0x71e17d81c707b1 0x1bba538c57514e1 0x179a53ac7c50b52) (w 0x169c2e24a778d16 0x6240c9858e94f3 0x29f62d38a2694f7 0x229a53fc4930961)) (q (w 0xecc37c48a7861a 0x1b8c5334a81876a 0x2a0e27c89ee94cf 0x23ba45ec2fd1179) (w 0x1a2c25548ef89f2 0xb7412a4a858b8a 0x29041f788d2950f 0x1b4a544c501095a))))) (q (q (q (q (w 0x1a542604a8b8cbe 0x1c22546c4070bb2 0x18ec4cc4a8f8f1e 0x2252548c21905e6) (w 0x1be2549c0ff01f6 0x125c37787c50ada 0x22122b6c4d709b2 0x29f254ac495092e)) (q (w 0x2dc0884a7d8c6e 0x2a660148414952f 0x17a454dc7470f0d 0x23fa54ec24512d2) (w 0x1c5a54fc69d043a 0x5ac0c780650e22 0x24641914aa182ce 0x87454f868b1547))) (q (q (w 0xa6a54fc69d06a2 0x54c1ba4aa583fa 0xc4c3764aa7862a 0x3c0088aa28ddb) (w 0x1a7c11283229547 0xc8c00c897e9553 0x49439984b51116 0x2a92555c0d11546)) (q (w 0x3c4214aa585aa 0x210e068893707b2 0x2702556c74b0f3d 0xc82557c1cb069e) (w 0x6e41e94ab1915e 0x130255ac3b11567 0x103c4b04ab78a36 0x225e44b83d89573)))) (q (q (q (w 0x2255dc5af0be9 0x285a55ec22d046a 0x47a55fc35305fa 0x35454f4ac1837e) (w 0x2b0e3ae8a16953f 0x1dfa562c0d51041 0x222c3f04ac78ee2 0x151424784af09a6)) (q (w 0x2b2e18783ea9593 0x2312566c6530da1 0x154436148c58396 0x2b4631d866e959f) (w 0xf64569c8e50641 0x19d256ac1c501b6 0xce256bc4790c1e 0x104a56cc3d71136))) (q (q (w 0x8745154adb8056 0x1cee066873a9457 0x254a4f1c47d13c5 0x154425f4add8812) (w 0x2b8634585e295bf 0x2912571c4990979 0x123c2694a458c66 0x1f563ea84aa95cb)) (q (w 0x18a573c0ad0221 0x1752574c6ff0e1e 0x23342c94adb95b6 0x49418d826295d7) (w 0xf64576c75b0e6a 0x2bbe40287fd0f46 0x139c0d480ad0219 0x235419c4af189da)))))))) (q (q (q (q (q (q (q (w 0x2bce23c859291ab 0x1b1a57ac5b31089 0x2bde209864908ce 0x2be607a81af0275) (w 0x2bee19080bf097d 0x10ca37dc6fb09a5 0xa7257ec603083a 0x1ac15d82b30c52)) (q (w 0xac1394629845e 0x9c1394aff8042 0x196433a4b01803a 0x24641934b038c0a) (w 0x182c10e825e864f 0x2a7a583c2fd160b 0x1ca457e4b0987ea 0x6f44d289969617))) (q (q (w 0x234a4cbc34f019a 0x162a586c56b0ad2 0x6a408846fb8df6 0xbec0e683d8961f) (w 0xebc0e688d29623 0x2c4e1e883d9156a 0x9144b2842b0bcd 0x96c18f4b158d4e)) (q (w 0x1a44260425b866e 0x16bc2d98256962f 0x171451484309633 0x1e2c12d83d09453) (w 0x96e1a387a30f02 0x1a9c080841d13cd 0x27fe21089fe9637 0x128408681a70da9)))) (q (q (q (w 0x4362ba84e709d2 0x1a9c3f4878b0675 0xcec54d85e68f17 0x1e2e3c584d70d16) (w 0x1a9c08084ff083a 0x2c7612e81209537 0x225258fc23b09b1 0x15ba590c243047e)) (q (w 0x30c3754b238fde 0x3544588a0a964b 0xc82458c4f90202 0x45408b8a319462) (w 0x2c9e0a88538822f 0x2ca6047808b0b25 0x19da595c0110805 0x23e2596c08d011e))) (q (q (w 0x2cbe2d7896b150e 0x2cc60f081d30105 0x1bba599c21d0b9d 0x31c1904b35842a) (w 0x2cde10a82250dd6 0x66e09e819b0271 0x1b4a59cc23d04e1 0xffa59dc661077e)) (q (w 0x2cea3d3c9d10f4e 0x143c4644b3b8d56 0x29d62d38a749193 0x12c459ec68b0b89) (w 0x2c7658e833a967f 0x14e24e4c6a11391 0xd8a5a0c4a3015e 0x1ab45374b43870e))))) (q (q (q (q (w 0x185c21085f694df 0x192422845f78d5e 0xd341e84b458c86 0x1f542c54b4785fa) (w 0x2d2611580088fab 0xd3c1e94b4b8466 0x36c066884e969b 0x9bc04d8272909f)) (q (w 0x14143068b08969f 0xd0c1a088549613 0x4dc00e813a90ab 0x2d462b986d4803b) (w 0x1be2467c50b119d 0x1c9a5a9c7c5050a 0x9da334c9e30cd2 0x17f42e3472780a6))) (q (q (w 0xb5c14d4b558b4a 0x2d66119827696af 0x10fa5adc2110ddd 0x135a5aec04d0816) (w 0x8bc13b4a7794ee 0x10525afc30b008e 0x2d8626084bf08ce 0x5ea418c69d1061)) (q (w 0x268c5aa406780ce 0x188a4d1c63b0446 0x2052311c6550502 0x9f410985e70e42) (w 0x84e2d286a70492 0x104a390c3290bcd 0x1a742e54b638052 0xfe44424b6587ea)))) (q (q (q (w 0xcac2f34b6787e2 0x17fc2d289a696d3 0xe5c0a98182934f 0x2db623d859296d7) (w 0x11ee23d81cd0b29 0x2dbe2db82510be5 0x11e187804704ed 0x2d524e5c39f1395)) (q (w 0x2dc634f82230c76 0x15e5a7805704e5 0x1b025a7c7811009 0x185455d4b738c86) (w 0x2dd62af84509577 0x1b1c2d88b778aa2 0x25525bcc40f0bb6 0x18642ea49558c32))) (q (q (w 0x1cae30c872a96f7 0x21725bec3f50961 0x3b40044b7f8446 0x1c9e187872681db) (w 0x8ec4098ae109ad 0xde2570c603083a 0xc227839116ae 0xe460ad8315000e)) (q (w 0x2d5e434849910d5 0xf5a45ec3531179 0x19ac3344b818f3a 0x19ae3fb856e8cd3) (w 0x12d426b867f0641 0x47c39887330476 0x172a5c1c41d09fe 0x2e1634f83f9044a)))))) (q (q (q (q (q (w 0x1f402781110275 0x270e4e18336970f 0x10c25c4c4790861 0x2b025c5c4790c06) (w 0x1b025c6c10109fa 0xea44104b8f8c8e 0x2e4e20384c09723 0xde25c8c37d1721)) (q (w 0x26402c4b958526 0x2660cd811080b3 0x2e5e13b82cf04ad 0x204c3a687b91715) (w 0x10ca5ccc7770efe 0xc7a507c965141e 0x2e7612f8b9b8eba 0x1a8406a8a1d0675))) (q (q (w 0x181417e825e943b 0xeac0e686f8973f 0x21025d0c3d107b2 0xd4442d48418b6a) (w 0x20d62a588349747 0x28fa453c39d114d 0x18645ae4a3f8b5e 0x20c62ff883096bb)) (q (w 0x29623d8c6e10f61 0xd4c0e34a5986a6 0x26ae1a189aa838f 0x227a597c613165d) (w 0x13dc58d489f8d3e 0x22c61a288b09637 0x25ba581c2eb1605 0x70c048472b8e56)))) (q (q (q (w 0x25be1c589968123 0x27fa314c0050c51 0x1457a49978d56 0x2bd61a08b9093ff) (w 0x293a50ec3451439 0xd3c4214a4f8d66 0x2a8e06e8aa29087 0x2aaa54ec6a71539)) (q (w 0x1a845624aab8d42 0x2b661a08ad8958b 0x105a46ac34511a9 0x1a7459f441795ee) (w 0x2cfe350832295ef 0x2b52523c69d148d 0x181c58a4ad58716 0x45e08c8116962b))) (q (q (w 0x1e2a08cc35115d9 0x181c507478b8d52 0x21261a58848941f 0x2c72576c6a51705) (w 0xe3c07b434b8696 0x2c762808b9881ef 0x26aa467c499119d 0xd0c44f49ab8d3e)) (q (w 0x28ae34f8a2a913f 0x2b12551c6a11545 0x1a8456a4ac5868a 0xd54027813295ab) (w 0x2e462a886be9707 0x14e25ccc6950ba9 0x13d44e44ba582ae 0x2e9e2a280db091e))))) (q (q (q (q (w 0x9144d58a2f0bcd 0x28be30085a50d4e 0x1bf43a38b150b95 0xcec3c287871012) (w 0x1a7c2d286a7048a 0x275a3a3c343043a 0x275e18985b70452 0xce258ac3a70da9)) (q (w 0x1d240e747838f06 0x15d4289859a839f 0x27c625089f08e93 0xf94168809b13d9) (w 0x55c1ba42d187d6 0x1c1609f870493db 0x1f0a5d4c1570301 0x15743614bab881e))) (q (q (w 0x3160628a10975b 0x27da508c0d5095d 0x27de1ce818100d2 0xe5c0ab87bb1259) (w 0x2ebe3bc831c925b 0x2ec6360846d0d85 0xd1c1e888e5113d 0x3340de89369767)) (q (w 0x182c3078862976b 0x215c2fe885890c7 0x182c302886e90af 0x1934228485790ae) (w 0x193c323845090b3 0x2ede034893290df 0x1f1a42cc64510b1 0xae2326c22d0c9a)))) (q (q (q (w 0x109a3e3c22d10b2 0x275a42cc4390be6 0x2edc37649d784a2 0x23644b44bb7872e) (w 0x3544284bb992ce 0x2ef606586ea9777 0x114431786cb0d81 0x7ec002892d0ac6)) (q (w 0x2edc15c831306e6 0xe5c3638397051e 0x2ede341833683f7 0x14496886f03f5) (w 0x1de63bc811e83f7 0x47a496c24513e5 0xd0418f4bbf8322 0x2dc411189429783))) (q (q (w 0x2f0e1c4869f0682 0x24e630484791271 0x2f1610e89431455 0xa9a5e3c3431149) (w 0x26c25e4c2ef042e 0xbd438b49b1837a 0x25a2172c7a505ca 0xd0c13042f58686)) (q (w 0xd0c4cc4261843a 0x1ab408649998d3e 0x2f2e07a84f0821b 0x1be25e6c50f1165) (w 0x294a5e7c0410e16 0xea452a4a538716 0x2f4610b831c94ab 0x19d24e2c1bf1389))))))) (q (q (q (q (q (q (w 0x7f412a4bd3955a 0x7d62d481f483fb 0x183c01e8aef15e5 0x9560e582fd06a2) (w 0x134a577c06b0305 0x4045624bd5883a 0x295e23e8a56958b 0x2f5e0e6830107b1)) (q (w 0x2e2a43ac38910e9 0xe643634b8b883a 0x2f4e5e983d697b3 0x20c641888f50cd9) (w 0x214a47ac3f512fd 0x2f6e1bd838b11a2 0x21a45eec56110a5 0x2f8620384c497bf))) (q (q (w 0x21ac432896b10e1 0x28ec1ec4be390e6 0x22f25f3c67917cb 0x19e4066838b15a6) (w 0x2e6c1314ad386a2 0x293442e4b9b8cf2 0x2fae1bd838917d3 0x2bea5f6c40b0011)) (q (w 0x182c5134bef8cf2 0x182c2e34bf18c76 0x1a0c33c8bf097e7 0x2fd624f8ba497e3) (w 0x21e25fbc53b0d8d 0xfb447f4bf98a1a 0x19e425e84bf017e 0x141450848ff8d06)))) (q (q (q (w 0x282a5fdc6850cf2 0x24461c482f71222 0x16bc5a5872b00ad 0x12fc4838a9897fb) (w 0x23ec4294a99897a 0x12fa47dc0bf019a 0x2bca5ffc4bd0052 0xfaa4eec11f13ba)) (q (w 0xe6c4684c018742 0x3541a789929807 0x27ee4fd84509327 0x5ec0c2853502c1) (w 0x224e449831e82c3 0x15c25fcc49917f1 0x1fdc57985950a4e 0x2f5c1ec82ed0dee))) (q (q (w 0x2204400879d156a 0x278a602c4790efe 0x2bac1e949e38c3e 0xe7c49e4aeb8396) (w 0xe8c4744c078c62 0x23d628288f49813 0xf62605cb450d7d 0x303e0e58c0d8dba)) (q (w 0x18c435f4c1185ee 0x1b0c1ed86d49827 0x30542bc8c0a982b 0x301636e8c049817) (w 0xf4a60ac0bb0a71 0x305e0e586dd0662 0x15e424f81550a71 0x1b1c419895a9833))))) (q (q (q (q (w 0x213208cc37b0232 0x13442668123140e 0x1762091c507007a 0x266a266c5af0462) (w 0x19e44e244d18dba 0x1bac3f78570909b 0x266e3198a1e92b7 0x2d1424d855110f1)) (q (w 0x271630985af127e 0x193c323849b08a1 0x2f7c363885d11fe 0x2f9c569837b0712) (w 0x129c17e86dd0c16 0x1aa443548ff8396 0x2b4e3538872940f 0x23fa60dc50d138a))) (q (q (w 0x21b460d88711282 0x216c503850d10c2 0x1b74091825491ff 0x219428381cb10d6) (w 0xe2c5ef8bea8247 0x11e44ce8c0e84ab 0x141c01e82fd0c1e 0x2fc5ef84c307da)) (q (w 0x126412a89bd109a 0x72c25386790246 0x48e4328507007a 0x11e436e811917cd) (w 0x141c01e81cb05fa 0x2504306896f17be 0xf4283812310e2 0x19e4430886d10ca)))) (q (q (q (w 0x46642d88ff094e 0x2b4a091c4090989 0x192c2288293106e 0x217442f85630aa6) (w 0xe241be8beb10a6 0x64437b42558716 0x19e408b83d90582 0x25fc20087ad0dba)) (q (w 0x1ce43ed879d1326 0x22042a18037007a 0x282c4f08aaf0efe 0x2aac06a85bd04aa) (w 0x45e34285030396 0x19e4363863117e5 0xccc58347ad8d06 0x1ce437e899310b6))) (q (q (w 0x2504191877f0efa 0x21a406a811710e2 0x19e442d886110da 0x1d3c42f41178232) (w 0xe9c09f836b114a 0x2d442b989b910ba 0x220c3618b450c96 0x1a0435186790aae)) (q (w 0xe6c42f41198dbe 0x4c0b28853146a 0xe9c10b82ab079e 0xbf42928b5110ba) (w 0x11643188b450c96 0x1b0c35f8a5912fe 0x1a8c33c89e10a76 0x1ce406a86df0d0a)))))) (q (q (q (q (q (w 0x1df43b5877f0fb6 0x21a450588810f3a 0x4320b2c2550232 0x1d3e36f83338842) (w 0x1414569886510d6 0x59447fc4f309f2 0x44c12a811910d2 0x59608b886110b6)) (q (w 0x18c43be888f17e5 0x19e45ed8883063e 0xdec361496f8d06 0x182c60985c6933b) (w 0x1f6c508853b0d06 0x1df444786850efe 0x25bc43480d50646 0x5944a0867910e2))) (q (q (w 0x216c43081170dbe 0x214c2ae899c94b3 0x26fc08d88e3079e 0x1e743be86fd05fa) (w 0xe9c33c83231102 0x296427c886b125e 0x25044b7886901aa 0x45c36f816510e2)) (q (w 0x3ba08bc86110b6 0x1b0c2cd80ad02ea 0x155c46788eb17fe 0x1b7c2ba84990a16) (w 0x2ec42a884508237 0x301c42e41658d86 0x19e43058bf10b8e 0x1df444781758d06)))) (q (q (q (w 0x21c44a08323119f 0x143433c8c1b11f6 0x2d12471c869022e 0x1b84361893d0aa2) (w 0xe84426885291f7 0xe3c42e496f86f6 0x5944298647109a 0x1b844b788d1127a)) (q (w 0x219401e8507109b 0x45c4348a0711c6 0xe3c42948e390da 0x23a45a2885d0aa6) (w 0x1b841bd86c3127a 0x26761d0885292df 0x14ec2a28a598d86 0x2aae370896f13c2))) (q (q (w 0x247a557c50301aa 0x214c29d891f8dc2 0x1dfc3ed8a231422 0x19e455789410646) (w 0x140c06a81170d0a 0x2482471c86d11c6 0x192435f49218dc2 0x1142511c55f1423)) (q (w 0xe845d6440d881a 0x217c17980f6955f 0x18c4325839510ba 0x14ec2a086bf0d86) (w 0x23fc06a896f13c2 0x4644348aaf10a6 0x46608986e312de 0x57247fc55b1421))))) (q (q (q (q (w 0xccc4394a118176 0x2c2443286a70a22 0x1aa4435811b10d2 0x1b8c08c811310e2) (w 0x14e208bc8e3022e 0x120c2288119893e 0x216a471c57514ce 0x154c3614117822e)) (q (w 0x2abe1cd837494cf 0x2c1e11182f717cd 0x1b1c1f686311451 0x214c5ef83a3138e) (w 0x1a0c33c80bf019a 0x219428384a70226 0x305c08f49c790da 0x1dfc44087390f3a))) (q (q (w 0x2c1c42e89c70642 0x141c36e81cb0cf2 0x2194304886d08f2 0x15e45ba84be938f) (w 0x185c2738af11082 0x2bc624c850d0842 0x1eec18b85791829 0x175c5ef8251168a)) (q (w 0xc8410480cd00ae 0x30144ae869b1782 0x19e430a82550b5e 0x126426381cb094e) (w 0x45c57888650a0e 0x2e92584c6a30226 0x193c32384510af2 0x2f7c42e885f0d8e)))) (q (q (q (w 0xe2c1c4837d10a6 0x8945924b7586f6 0x2f0419087af042a 0x2dd44e38c05083e) (w 0x21942838b0910e2 0x131c24c835915e2 0x44c3518679140e 0x21840e584a7022e)) (q (w 0x271e56985df10da 0x26e436a81a31421 0x1a6c22883950af2 0x1ec42d78a2311f6) (w 0x284649086e10932 0x24f4584c64710b9 0x1b841bd838f02ca 0x171a49ec92110a6))) (q (q (w 0x2d4c31886ef042a 0x14ec2a3853f0d7e 0x159c42f858d06c2 0x19e436986d1077a) (w 0x1b8434186810d46 0x2174111898e964b 0x2c9432e8165073e 0x1a0c33c84790c12)) (q (w 0x24f449088530dc2 0x47c07e80f90662 0x1b9c39c8801111e 0xc843bb877f0efa) (w 0xe45088871127a 0x2194283884d0066 0x214c06681bf15e2 0x44c35186791242))))))))) (q (q (q (q (q (q (q (q (w 0x15e42284331822e 0x271c198886c909b 0x176a198cad3140e 0x1b74488498f8c86) (w 0x25fc1f684cd10ba 0x954505877f0fb6 0x185428186850396 0x2aac43044cd822e)) (q (w 0x133606a8503099a 0x154c488c56308a1 0xddc15686c692ff 0x9cc1678083029e) (w 0x185c0268b5f04ee 0x3d44da42ad845e 0x1ff44c9843115e6 0x1f643eb87030e52))) (q (q (w 0x11e447a83f50fba 0xab443285230c12 0x1ac117897112fe 0x44c55380090dba) (w 0x21b40e588690a06 0x275c1c5885306f6 0xe2442e837d10be 0x24ec36686c4855b)) (q (w 0x54c1bc80ad055e 0x25fc250831516d6 0x2d7c13b88410012 0x275c30b80530842) (w 0xabe49980690616 0x9dc31885fb0b89 0x494104802f107e 0x1e04381888f0646)))) (q (q (q (w 0x23d41fa87dd0fb2 0x24cc18582af10ca 0x214c42e885f055a 0xdec1c5838906fa) (w 0x45c34286830cf2 0x133443880d50a06 0x21ac08983590396 0xcc443488610d52)) (q (w 0x305c4c942ad90da 0x1dfc44087390f3a 0x21a443082ad1416 0x1b12156c86d0662) (w 0x120421f846908ce 0x15e4041845100a6 0x3c40c242af8afa 0x25fc314806913ee))) (q (q (w 0xe0c429885d1662 0x247447b885f070a 0xabc36a83c1077a 0xdec30b84211082) (w 0x1632157c6e11676 0x2cc423c88530a8a 0x1b541f38567035e 0x1712240c6e11676)) (q (w 0x214c45386310c12 0xef448e885f070a 0x88c42e83090902 0x223c3fe83230412) (w 0x1f743ec87d70f02 0xabc43288f507ea 0x44c34286830cf2 0x21ac1bd84cd10e2))))) (q (q (q (q (w 0x21b428182ad0d52 0x45c198886901aa 0x247c42942af8d46 0xabc4f0853b0a8a) (w 0x3544368503055a 0xab6569833110d2 0x21841c58bad10a5 0xabe15686df06f6)) (q (w 0xcc632e85b50bf1 0x17d2072c0e501d9 0x144430b842112da 0x17e44a385f281db) (w 0x1aa408d886a8903 0x1b42266c113055a 0x15d435185238dbe 0x127c5e54629855a))) (q (q (w 0x23fc58a8451066a 0x19742f785750dbe 0x1aa443586a30c52 0x282c3bb8899055a) (w 0x14443a74335847a 0x44c34288f510ca 0x29ba314c6a910d6 0x2ff424f85390176)) (q (w 0x14ec36f88ff08a2 0x3b45f1865d17f6 0x18542d783350be6 0x15d43ed862910e2) (w 0x1aa4505886b0efe 0xab408b86a310d2 0x44c1ac85df055e 0x238a076cad3099a)))) (q (q (q (w 0x15343bb885f0e0a 0x282c1d383bd123a 0x25bc3d8892f08a2 0x21a4371868111fe) (w 0x276c4508a07099a 0x3b408b86150b5e 0x14441994117855a 0x2eb41c28852855f)) (q (w 0x1b8c49783bd10be 0x1f743c08a0b06f6 0x219408b887111ea 0x13344348a07055e) (w 0xab437181130d0a 0x3b61a28ad301da 0x217208bc60d1441 0xab61bd838911d2))) (q (q (w 0x45e3418679022d 0x10c2157c6150e55 0x2f9a199c7d90e52 0x12aa19ac38b038a) (w 0x1a1433c83f50a02 0x18a617e8ad6899b 0x1b8e02881db0279 0x1c1607380450279)) (q (w 0x1ca634186791289 0xf3a395c8cd07b1 0x242c2e2474f91ca 0x20fe28d89c48f63) (w 0x228622d801315d1 0x19e42e2880d0965 0x2d4a406c6850d06 0x50c0a381410dde)))))) (q (q (q (q (q (w 0x229e340836306c2 0x238e07380e10011 0x87417e860b1739 0x6e41eb48ff8cf2) (w 0xcbc121803b0e3e 0x1d3458289bf0862 0x204440787a30ec2 0x183c1fa81170a02)) (q (w 0x1c7e23c821d05fa 0x1d865d9832f11fd 0x20da47fc3990d81 0xcbc1e8491f8406) (w 0x220437e879d04be 0xbf433c831f0efa 0x24ee1498836925f 0x2024258831b0b95))) (q (q (w 0x1a1434186791116 0x25160ed80828637 0x1a1433c89190641 0xebc17683d0928f) (w 0x42c027808292db 0x25fa4c9c137027a 0x2c143d6823d0662 0xd0435186fd111e)) (q (w 0x218417e86a710e6 0x1d6440487ac936b 0xcbc1bb825f02de 0x6bc04183d70516) (w 0x24025813d0336 0x2fc3718933154e 0x26d43cf877d1356 0x214428a83570682)))) (q (q (q (w 0x1aa4435842101da 0x182c0fd86a710e6 0x250442d886105fa 0x217442f825510e2) (w 0xe2c1c4837d10a6 0x216c36d886106f6 0x29bc5a28a728097 0x2cbc4b581ff03ee)) (q (w 0x1d84438416f8b5e 0x21841a082fd02de 0x1aa443586a710e6 0x12e025885b0db6) (w 0x9e442f83a906c1 0x2fbc5bb88371276 0x1e643cd86e7096a 0x24a442981c507b2))) (q (q (w 0x3b442886810932 0x1a9c43988610682 0xcca371c6a910d6 0x14ec3d784ab083e) (w 0xe8c0658a4d0dd6 0x2b542808853128e 0xd0435386850cf2 0xcce43082550d52)) (q (w 0xccc434850f0dc5 0x217432585db07da 0x82410d820d042e 0x21442d78255125e) (w 0x1a9c439834101da 0x218417e86a910d6 0x24a2199c4790c1e 0x21a4371c8530a1e))))) (q (q (q (q (w 0x21c44a0871f066a 0x1b7c43682fd0666 0xd0435380ed10a2 0x1b6c354886b10c2) (w 0x12e025886510b6 0x1104128810917d9 0x108402a896b132e 0x24323b0c6150a2a)) (q (w 0x1adc57d47ad8462 0x8243cd85d7096a 0x214c0e2833507b2 0x214433c84991252) (w 0x1aa4435834101da 0x1b7c43682550db6 0x18543d6885d05ee 0x12c35388730b5e))) (q (q (w 0x15e45fa433590c2 0x24be35b8b45121b 0x24bc4ab89d90011 0x21d41cd83a7154e) (w 0x217436d834110ee 0x265e2d786150f5a 0x105c5378003062d 0x27fc5a286b9125e)) (q (w 0x2f0410485d70bb2 0x214c4cb879b096a 0xd0433c886915aa 0x1aa443587610db6) (w 0x21b412a80ed10a2 0x1eb442e82f70dbe 0x1a9c43985af0c2a 0xcd220bc8610096)))) (q (q (q (w 0x3b442884170a1e 0x114219ac6a910d6 0x1adc3278647121a 0x1ae649d897e882f) (w 0x217442f84170d8e 0xe2c1c4837d10a6 0x20da20bc86106f6 0x1adc5bb80090522)) (q (w 0x130425e80eb01c6 0x10542bc89f48ec3 0x193c3238bff08a2 0x2ddc363490d8d6e) (w 0x12fa497c3991276 0x9e405f883716ee 0x1b9c25a83610642 0xea41e987990f36))) (q (q (w 0x1d84486892f10be 0x214c0e28b0710ba 0x19e44348b571252 0x3b442886810d46) (w 0x21c436d88610682 0x1aa44358417066a 0x28a2340c6a710e6 0x182423c83f50a02)) (q (w 0x139c20d842110ca 0x191c2288579093e 0x1a8c33c86310c9e 0x39c53047618d06) (w 0x20dc14880090092 0x24361d186c712fe 0xf4c22d80131541 0x1f6c3ce816b0966))))))) (q (q (q (q (q (q (w 0xc843bf88810e02 0x36c2a2830105da 0x1a1433c81c515aa 0xfd428087d4925f) (w 0x13ac432856708f2 0x19e408484a11206 0x24323eac6850d46 0x1f5447c890d8822)) (q (w 0x25fc2b1865d0b6a 0x214c1d186c70a76 0x214414f8761125e 0x1b6c430834101da) (w 0x105c19a88710096 0x1a9c43986a910d6 0x22824cbc681094e 0x1e7415585cd12da))) (q (q (w 0x1df4440876b111e 0xc7c0dc81cd038a 0x88c31d8b0705ee 0x17361a086830cf2) (w 0x14ec2b187d51219 0x214c30b83a30d8e 0x21744978761132e 0x214434084a70b9a)) (q (w 0x1b6c430834101da 0x105c19a88710096 0x1a9c43986a910d6 0xe8c5fb87d49143) (w 0x1d8411488530012 0x173442e892f045e 0x214420b86811142 0x21cc430834101da)))) (q (q (q (w 0x1b6c354886b0d4e 0x105e19a88710096 0x105c340c6df10d9 0x11ec4258b28882f) (w 0x1c343f8803f00ea 0x107c55187b30f52 0x1edc3fd8431086a 0x266a03ac0ed0d0a)) (q (w 0x17145c282150196 0xc6c5e083210956 0x1d425a888b1012 0x21b41fa860908f2) (w 0x1454289886910ca 0x21c420b84f30a1e 0x1b6c0258259066a 0x214434286830cf2))) (q (q (w 0x21841a086a701da 0x1b02025c6a910d6 0x1ae4362431b8ec2 0x21a412a88710ec2) (w 0x2f6c429885d10be 0xdec1c5838906fa 0x21ac353887310c2 0x2b3212ac04b0d52)) (q (w 0x18c45a286730af2 0x8243cf85d70e96 0x217417b8be707b2 0x11e442d86150f5a) (w 0x214c43281c50666 0x214435189291836 0x1aa4435834101da 0x218436e82550096))))) (q (q (q (q (w 0xcd635388730b5e 0xa7c604892f10a5 0x218436e804b0682 0x114460c8008882f) (w 0x1e344bf89070816 0x5bc309884104a2 0xf1a23dc42112d6 0x1b545d284eb0342)) (q (w 0x15e424f85530a72 0x27642b184128343 0x6845a286bf121e 0xccc42d861513b6) (w 0x2b54429847b10ca 0x21a420b885d05ee 0x214435185af066a 0x1a9c439834101da))) (q (q (w 0x95402586a910d6 0xf1a0d0c8610dba 0x1b4c368828d0356 0x197432388371276) (w 0x241c42688b28357 0x2ddc54c84bd0842 0x25fc42943358932 0x1d8449786bf08f7)) (q (w 0x21740d5833510d2 0x1b740d088710b9a 0x21cc43083410d46 0x12c354886b0d4e) (w 0x22243a441a184aa 0x148c32e86611156 0x68443681ab8aea 0x21cc07688510d46)))) (q (q (q (w 0x12c354886b0d4e 0x1b4426f85f08343 0x19cc556887684ab 0x1afc36186310736) (w 0x954329865d12fe 0x185417b8ad510a6 0xccc20b885b10ba 0x143c43483410d46)) (q (w 0x144c43684790dba 0x21ac0d0851510ca 0x16bc07688510d52 0x12c15686a710e6) (w 0x1ec426642ad90c2 0x1c7c03a888b1012 0xab4438860907ea 0x1a0c33c86dd08f2))) (q (q (w 0x12c43083410d4e 0x2194287886909e6 0x684289886d0a2a 0x3b442886a910d6) (w 0x1d623984348097 0x6860f281d50105 0x4cc01480270bb5 0x12840048b45008a)) (q (w 0x8d42ed4029893e 0xb740414045881e 0x184c4b588f900a2 0x1b8402542ad8b5e) (w 0x214c04d8c008667 0x105e05f80db0266 0x23ec5bb83db09dd 0xe845b9897e886b)))))) (q (q (q (q (q (w 0x140455580db10a6 0x5bc432843510d2 0xf2419f88df1816 0x21ac0d5886d0096) (w 0x3b442883330d52 0x18415544358d46 0xcbc45384ef8c7a 0x1bf43b5825f14da)) (q (w 0x1df401a803b0dce 0x25cc10b8b9b0eee 0x21741a182f30c1e 0x214c432885b10be) (w 0x20fc5088395073e 0x19e443488fb1242 0x25bc07688510d46 0xcbe354886b0096))) (q (q (w 0x1b5404d857d0105 0xd0c55545cd87d2 0x219442d85010d07 0xf0448e82ad009e) (w 0x4ec09b80bf0b9a 0x6ac436804b1676 0x214419986a910d6 0xcbc21a86a301da)) (q (w 0x2fc341885a855b 0x17342be813311ee 0x12c35183e90daa 0x21ac19980ed10a2) (w 0xa427846838d52 0x9d448d86cf0bde 0x185402788f704aa 0x105c555834310b6)))) (q (q (q (w 0x13cc34183c1123a 0x16bc0258b3b055a 0x1aa443581ab10da 0x1a8c07688510666) (w 0x2aaa014c32f086a 0x5bc1a188650a02 0x6ac436804b10b6 0x214419986a910d6)) (q (w 0x5be19786a301da 0x246c13b80270011 0x2fc0b7861511ee 0x42c21a804b027a) (w 0x3b442880290212 0x214a12ac6a910d6 0x13c1d0816f01b6 0x20c197843505a2))) (q (q (w 0x1aa443580290216 0x12c59d80ed10a2 0x25fc36142ad8666 0x5bc06d88530742) (w 0x197418b81ff1576 0x1b54368869b077a 0x95427084dd09c6 0xcbc0148109055a)) (q (w 0x12c35186a910d6 0x16bc19980ed10a2 0x5be4488bf08053 0x21c449e88cf113d) (w 0xf2446f885b1282 0xccc59d81a10052 0x95602580ed10a2 0x2fc06d847110a5))))) (q (q (q (q (w 0xab446789aa855b 0x1b5432e857908a2 0x21ac43886a30da6 0x237c42d89410d52) (w 0x2cec0d080290792 0x12c07688510666 0x216a197c25510d2 0xc6c42e417582ea)) (q (w 0x19e4408878112e6 0x21ac0d5886d10e2 0x216c19f86a30d52 0x68401483c911be) (w 0x3b442883331676 0x217c1ed825510d2 0x5d4025832f077a 0x237c42d894110e2))) (q (q (w 0x2cec0d080290792 0x12c07688510666 0x19442be898282eb 0x1b4c36a83e70cba) (w 0x274c1c1885c84ab 0x9541de891d10be 0xab4429853b0d8a 0xdec1918991099a)) (q (w 0x203c39487810fb6 0x45c1fa860d1022 0x236c287886510d2 0x216c4a08175025a) (w 0xf2433c833f11be 0x2cec0d0802910e2 0x21ac0d5886d0096 0x3b442883330d52)))) (q (q (q (w 0x1af448f41178d46 0x38c54c83eb0012 0x7409b89030136 0x143c59d81a10276) (w 0xc5c0ff833082eb 0x24740ba810909ca 0x1b4c368869b077a 0x143c19a865d0b6a)) (q (w 0x5d6435886916ae 0x2fc42d816f1355 0x15f409e885d11ee 0xfa436a85cd073e) (w 0xa443886a307ca 0x21441998b3b0342 0x1aa4435804b01da 0xfd44a3416f822e))) (q (q (w 0x21941bd83430a02 0x13c02883eb10b6 0x12c09d84170136 0x14619980ed10a2) (w 0xdec05f82d10279 0x2504467831f0646 0x247402886790686 0x21b408b817502de)) (q (w 0x1a8c354886b0356 0x2cec0d0802910e2 0x12c07688510666 0x1f6c4c888648137) (w 0xc94023877f0c2e 0x214c0798223004e 0xdec1cf83a110ba 0x23dc4c983eb017e)))))))) (q (q (q (q (q (q (q (w 0x144084809b10b6 0x19e40b783c1123a 0x21ac0d5886d10e2 0x1aa408b8175094e) (w 0xccc59d81a10052 0x1a8c02580ed10a2 0x105c2a2880c80a3 0x214c31d86090106)) (q (w 0xe842be84e110ba 0x21b41f286d5073e 0x21941fa886b0356 0x45c0ba805111b6) (w 0xa443886a30d52 0x21441998b3b0342 0xc9204dc04b01da 0xfac1bd839f16fe))) (q (q (w 0x1e044d5885b11ee 0x1a1433c84b10fba 0x5820b7c3330096 0x214c08483a114ba) (w 0x5bc05f80db082e 0x26c1e083bd123a 0x13cc46d886507ea 0x21ac08b817500a2)) (q (w 0x68401488710d52 0x214402586a31676 0xa6569833301da 0x23a2025c40f12a5) (w 0xe2c18e4051873e 0x3b61778a2c8137 0x1a8410e83f5064d 0x158c0368184822f)))) (q (q (q (w 0x5be1cc8a4c82c3 0x23420bac1c316d9 0x36c4f741ab8746 0xbbc1ec41ff8a8a) (w 0xe2417783d084ab 0xb462a9817e855b 0x20a18dc64b14c9 0x2f22193c15313f2)) (q (w 0x22c0e7432f8712 0xcce0e8817a8663 0xcd635084b50641 0x25121d0c4a71229) (w 0x36c564440f83a2 0x29c26b44178d42 0xe2412a40a7892e 0xcce0a7833284ab))) (q (q (w 0x18ba21ac69f129d 0x1a1c44944718b62 0x2cc34d44cd8d3e 0x138e075800889bb) (w 0x15420386190881 0x17be17688d28b9b 0x21a233cc69d1311 0x88c18e468389ea)) (q (w 0x2d8401584c08d0b 0x1c2c1fe80408d47 0x1b3e1fe85ca8d73 0x2a1a386c64b11fd) (w 0x7de2fa85f103ee 0xab2168c15705a1 0x105238fc389141a 0x36c1904729804a))))) (q (q (q (q (w 0x1d8604785948e93 0x1b3a3d8c0e715dd 0xac220421f843e 0x36c51844198832) (w 0x1ac4b846cf8716 0x1f5624989c88f67 0x1ac11a897108a1 0xe6c52685530ac6)) (q (w 0x54c5ca8450901b 0xc5444e483f862a 0x57e0d1815e9083 0x1342367c6a10d9d) (w 0x102c2ee484b8a02 0xdcc0af8378909b 0x21de34f8b3282bf 0x17262e4867d0b9d))) (q (q (w 0x28222e7c211063d 0x222631d82f71272 0x37a168c39b05a1 0x29fa06fc2110442) (w 0xf52449c6a10196 0xf5617b84d1119a 0x1f5244ec0dd1551 0x22bc25647d58196)) (q (w 0x3741fe889d1143 0xff448c889c914f 0x7c4126489d81ba 0x55c2a987b083e3) (w 0x1b3e1a086ce8f63 0x22ae38b8b37063d 0x25c415a830b00dd 0x233e32383990526)))) (q (q (q (w 0x2b7a2ecc6150bb1 0x16c44c748e98936 0x8a4128827091f7 0x6ce0d988aa84e3) (w 0x2e7a486c03b1641 0x23f45e04919848a 0x32c5588892923f 0x3ac46e48938d42)) (q (w 0x15ac58f87989253 0x2c4a497cab5020a 0x2cfa172cab505ca 0x193c3634939896a) (w 0x175a4a2c563127b 0xfec25649478b62 0x254e2a98ba8929f 0x25ae32382930569))) (q (q (w 0x21d24b7ca390fb9 0xc409249898f3a 0x263e32486c68063 0xf4a4cbc55317e9) (w 0x2e3c4bf48cd919a 0x19ec4d7499b8d86 0x26d60068ae8935f 0xc0423e899f07ad)) (q (w 0x20043b0812487af 0x1d863ce87a10e6a 0x286417d87351701 0x158c4c7499f8396) (w 0xc60698030931f 0x532069c0250825 0x2f52296c52d0926 0x4f24dfc48f09ee)))))) (q (q (q (q (q (w 0x42c09d49c5809e 0x274e5cb8afe938f 0x9324edcb3d0965 0x8fc37749e183e6) (w 0x6de0db8a6893df 0x19e24fac55d1249 0xbb40d949f789ee 0x1e041e883d30602)) (q (w 0x189c2dd41b38f46 0xc8445786788c4f 0x1eb233cc4f70d3a 0x224bdc64b12f6) (w 0x47a4fcc18500d6 0xf62503c1bd019e 0x283618081c18382 0x11fa032c01300c9))) (q (q (w 0x115e337867508ae 0x12ca508c0cb0641 0x16bc3d64a218d16 0x7f616a81fc945b) (w 0xcda394c46b0e51 0xa419c4a398052 0x19362d9864c94bb 0x20fa530c1e51705)) (q (w 0x1a944d3483f872e 0x29a628d8adc934f 0x17624dfc6a5137d 0xe644b545d98b5e) (w 0x254e1cd895292d7 0x28424a2c3a31289 0x21642114a118d42 0x28760148a1c90b3)))) (q (q (q (w 0x2bd2303c6070e8d 0x8744cc47478052 0xe061c089b09333 0x2b124d8c6dd17ad) (w 0x16bc1574a6f8d52 0x1e3628a878c855f 0xab2314c6dd0c51 0xd3412a42ad869a)) (q (w 0x7fe35081fe84ab 0x246210fc69d043d 0xe5c3d84919868e 0x266e1d1899a8f63) (w 0x2b62410c0291041 0xa446a4a7f8052 0x188e358862291ab 0x2ed2554c6a515c1))) (q (q (w 0x1a7c5e24aab8716 0xc9e1cb8326955b 0x105a076c38901d9 0xd3438f441789ea) (w 0x26d604389b48e3f 0x2272444c6dd1111 0x1134467489d8d3a 0x96e014825a919f)) (q (w 0x20c24e1c0291385 0x7243b048318c06 0xf5e36e83d68393 0x247a3b0c353133d) (w 0x1b741ea491f8d3e 0x24be354892e87ab 0x6ca455c69f1155 0x119436241b38d3e))))) (q (q (q (q (w 0x8b418d499f88c6 0xc6e30b878c845b 0x188a0ffc4f503fd 0xd3c55546238c6a) (w 0x3b61a680ec8f1b 0x270a20bc029082d 0x7341eb49c38682 0x2aae06e8bbc87af)) (q (w 0x28b20d9c38b0365 0x18e44ed4a2d8c2a 0xe2c19049db87f6 0x238c4fc4ab181b6) (w 0xd243c18a0691c7 0x18b410285ba8f07 0x1540248b60840b 0x227c40c82f48b77))) (q (q (w 0x243601a890c9033 0x27e643a88e51781 0x702015c02b0011 0x3ac09141c185f6) (w 0xbee1c489f88247 0x186448089291519 0x38c2714929880e 0x27e6177889689c7)) (q (w 0x6f406688e707a5 0x12745b048e7869e 0x3341c58a30951b 0xf4a518c34f037a) (w 0x3344104ac58f32 0x2b362d585e29593 0x2b4e27888bf0a71 0x1e324d2c9a50639)))) (q (q (q (w 0x239a56cc2f70446 0x3344d24add8716 0x10d610e8434934b 0x2baa518c69f1461) (w 0x239412a4adf88f2 0x2b86080886a91cb 0x2bae27985110f06 0xbea578c8fb16ed)) (q (w 0x26b257ac69f0446 0xcdc19c824b0492 0x26e06d809a935b 0x37457dc2210639) (w 0x2b6e56d85d695ff 0x249a069c46b01a5 0x11ae0c1817f00d2 0x172a127c24f040d))) (q (q (w 0x14dc46b492794ea 0x2c1e080877891af 0x2c4e06a8a0b09f2 0x59a58ac18b177d) (w 0x1a2c33441678a8a 0x22a400884b10d12 0x4942b8859315e6 0x164e38d87f31482)) (q (w 0x2852334c579132d 0x97a105c20b0482 0x2eb2120c60b0432 0x189422849978dbe) (w 0x198a58fcbb10d82 0x15c2315c62b05b2 0x15c4579483d907a 0x2c960928a411152))))))) (q (q (q (q (q (q (w 0x22a2594c47d0b29 0xbf42c94b3180ba 0x1ddc35080d5069e 0x1dfc40087db0e72) (w 0xe441e45938396 0x24c4436483d95e6 0x164a59bc3a71667 0xd3c505837304f2)) (q (w 0x2c922c9c39b011a 0xc4c004800b05fa 0x214c1cd8aa70b26 0x1cf43fb814d02ce) (w 0x217c04687170dee 0x200438089bd07b2 0x1f6c52088810f3a 0x1ce408f80f90d42))) (q (q (w 0xd3c06a8a0b0efe 0xea41d783b10dba 0x27ca2c9cb37074e 0x8bc49d885b10ae) (w 0x11444b886470412 0xf2c1a7832d128a 0x7ec004880d00d6 0x214c1bd83a7154e)) (q (w 0x21741be885f0716 0x251422848578712 0x12d4191820912e2 0x19a442b811f0e66) (w 0x2a9c0fd800900d6 0xe9c429885d10be 0xe241c5837b069e 0x164c35080d506fa)))) (q (q (q (w 0x2ccc435459390d6 0x72c43648578a06 0x164e1d388570b26 0xe9c2c9893110d5) (w 0x164c1a78b128b27 0x185c51e887290af 0x216c432804d04e6 0x8f410485c30b82)) (q (w 0xc8c4d588ef13ee 0x222c3a5833b13ce 0x1cdc44c823b096a 0x40408f87310e66) (w 0x354014811306b2 0x203443884f90d42 0x217c55381fb0012 0xd3c1e4885310ba))) (q (q (w 0xf2c1c5838906fa 0xe9c42b837b079a 0x27d442f404d8b26 0x214c43686df0752) (w 0x13602681cb037a 0xf2e4838649121d 0x13421e6c50310d9 0x64c2b74593919a)) (q (w 0xe401989ac8b83 0x1cde36e8ade8b87 0x122242bc19d078d 0x15e456948cd88ca) (w 0x23342ce48ef893e 0x24c42ba8a71110e 0x28f6537886a919b 0x67429182df078d))))) (q (q (q (q (w 0x1ab44988575119a 0x253e2a1894e919b 0x28f2538c2231329 0x15744fa86bf119a) (w 0x21b24fac04d0792 0x1e6c4cd885d1822 0x2d32569c0d5066a 0x2b4a56fc1cb0dba)) (q (w 0x282a4fac85313ea 0x21b456f879b096a 0xd244fa86df009a 0x13c407a878293eb) (w 0x23aa569c04d091a 0x1e0c21280f515d6 0x1ab4026848d15a6 0x1e0e43986a70aea))) (q (q (w 0x170e43285c30249 0x127c29c836b0d85 0x233435f4ad38a9a 0x282c17b874e919b) (w 0x2b4c58f839910ba 0x1e0c4e4474f809a 0xc042f74783819e 0x1a341e789db0d66)) (q (w 0x20543d1888b1012 0x17f42d285e3103a 0x12345cc886710e2 0x219420d8439086e) (w 0x1414086859f11d6 0x129c089878309e6 0x194c06781bd009a 0x21cc35685750a46)))) (q (q (q (w 0x189432e88730d4e 0x61c0d384510c3e 0xf1c29d855b0a9a 0x1d3c42f88cd10ae) (w 0x148c16f81bd0792 0x27d449886ad0aea 0xf1e0268a3c821b 0x83c0fa410d821a)) (q (w 0x10040218283048e 0x1c2c37787a50e36 0x1fc43f787f30f56 0x3e4295857103eb) (w 0x163c53d887d001a 0x12b4503812509a2 0x1cd4400816702d6 0x1e743d087411116))) (q (q (w 0xf5c1e987990f36 0x1341e384c70dba 0x15141e680cf037a 0xd3c4fa810d10da) (w 0x15c400981f4801b 0x5ac26884ad0a56 0x7240b380a90326 0x231c43e8545171a)) (q (w 0xf344368a07024a 0x222c39a88010dbe 0x1e6c3ce87a10e82 0x1341a483d30f32) (w 0x27d436d80cf037a 0x15e4275400d801a 0x8bc3d94013893e 0x7ec228883f0012)))))) (q (q (q (q (q (w 0x72608088d4821b 0x4340e5866910d6 0x265c4a2886d079a 0x214c06a837b009a) (w 0x217c1c4885d0716 0x21220fac00d06fa 0x1e7444c87350062 0xbf446287610f32)) (q (w 0x21b41e686db0396 0xdec02689971336 0x7d406a802910b6 0xc6006838910ba) (w 0x34018838b10a5 0x6b444c888c801b 0x14f425489268063 0x15ec593404d8a86))) (q (q (w 0x361a4800c835b 0x23b20fac2251669 0x4044358b570a16 0x2972107c86901ea) (w 0xd261e982839136 0x21d21e3cb070641 0x1eec46142838506 0x9ec0db43cd8012)) (q (w 0xbdc09f83cf06be 0x2d1424d85730a72 0x84411186ef10e2 0x1d1c5e080d10186) (w 0x21a436f8883041e 0x2d120dbc3a9001a 0xd8c438813f106a 0x1e640db867b0d3e)))) (q (q (q (w 0x1e1444c84b50ee6 0x217c43583a91352 0x300c44188cd06f6 0x2f7c1e486df11a2) (w 0x6de006886902c6 0xc4c3dd80e51571 0xe6c3638b4513da 0xf3e1d383a910be)) (q (w 0x1cdc421852712b5 0x2fe4432850707aa 0x72c0068869098e 0x2b841e9c2f70dba) (w 0xbec07c80fd0422 0x21a41e786dd0506 0xf560b1800d17be 0x21b4440879d1821))) (q (q (w 0x88c5e04439836e 0xf3442f44a98d3e 0x21cc1b085af055e 0xf4c0f7824903e6) (w 0x8f4373886b0d5a 0x1e6407c810101fa 0x1b7460882831386 0x21c41e783d50cf6)) (q (w 0x44c1ac84390952 0x21a40b18bdf0792 0x6dc43681cb001a 0x6de42d885d0712) (w 0xaac27f805f1661 0xabe07a88208507 0x21aa1e6c50713b9 0xf2442f88cd0702))))) (q (q (q (q (w 0x3443485570dbe 0x219457688728703 0x21921e7c6190c2a 0x1ce430b811f09fe) (w 0x12a45e1877f10e6 0x9ba1e7c3cf10e2 0xb7416980090456 0x1a3c355866312ba)) (q (w 0xdac0ad8b510dae 0x2d143218573106a 0x1b7c2ab86c31106 0xec4141811e84df) (w 0x208439c876b075e 0x88c3bf877d023a 0x9bc43884a90d3e 0x46c066886b079e))) (q (q (w 0x220c318838106b2 0xf2408986df041e 0x6f41c6800d10d2 0x195c391411d85ee) (w 0x1bbc3d2824704fe 0x15c41d787f10fde 0x292c41e803301f2 0x2bcc17b8125023e)) (q (w 0x2bc2107c6dd0a0e 0x9fe5fc826f880e 0x134443e853f041d 0x1e7c36e81bd0a0e) (w 0x1cd45c687a11002 0x83e1c68c110f3a 0x21ac107827f10c9 0x2b645c6820910e2)))) (q (q (q (w 0x1e7439a80cd0f1a 0x47443686dd1822 0x2174429838d05ee 0x216c0db800d10d2) (w 0x21941378878823b 0x5920dbc499079a 0x12e447d4165971e 0x6dc35f8b9108a2)) (q (w 0x1cd4400864b1446 0x1e743d088710412 0x1b7456f8a3111ce 0x6f4089811b10da) (w 0x6ac42980cd06f6 0x5941cc885f0752 0x25ea08dc00d10d2 0x21b443288710c32))) (q (q (w 0x208427e84ff0d3e 0x46a107c1010392 0xea4107886b0d5a 0xdec1cc885f019a) (w 0x6ac42981bd02ca 0x34434885b023a 0x6ae3bc83208237 0x2e22107c50d0849)) (q (w 0x23bc432841b0c12 0x21bc279850d07da 0x1b1c25f84c310e2 0x19a4086426f949a) (w 0x20f4432410d928a 0x2004279850d024a 0x22fc3bf80130e72 0x14942bc85390642)))))))))) (q (q (q (q (q (q (q (q (q (w 0x1b1c438886f0d3e 0x1ab4263811302de 0x13c2009c3990932 0x22fc46b84eb041e) (w 0x208c149893b06ee 0x157c2a88b770d6e 0xe9c1d783b10026 0x21b40e586db0226)) (q (w 0x21a424c86ad0dbe 0x214c1c58399001a 0x2de44678b768027 0x824438864b02de) (w 0x3443488e71462 0x83e429838b0732 0x214c10780cd0025 0x170a009c6db021a))) (q (q (w 0x6dc43984f30a1a 0x1a7c1048871145a 0x3443489bb063a 0x1e6444c80290396) (w 0x1e7439a879b096a 0xdf456f87a11002 0xe8c137410d8752 0x2fc066885317be)) (q (w 0x2b7c3ce8775021a 0x4c42f837d0752 0x1b7c43686db0226 0x3443484990d5a) (w 0x43611888fa8027 0x3940ab8aef0f75 0xc841c5885313da 0x2f64438886f0d3e)))) (q (q (q (w 0x278a0dbc39902de 0x2f7c5bb859510f6 0xe6437681b70a76 0x1cd442f84b50ffa) (w 0xebc1d883a90e66 0x4040e4811f074e 0x13f40e5800d10d2 0x216c009886b0db6)) (q (w 0x46c36f886d023a 0x55c05e8008836f 0xea41a440bd83f6 0x40405e885f06fa) (w 0x344348113021e 0x2584290840910d6 0x21bc24d81ad11d2 0x214c5ef83a30d8e))) (q (q (w 0x4c0db80bf019a 0x1b6c36f886d0396 0x44c42d88690236 0x19b2009c11d001a) (w 0x19144a340bd8bc2 0x46e0808aec821f 0x297208ec21d04c5 0x26409c41938326)) (q (w 0x8601089d28133 0x19420d6c2f30481 0xa620dbc44b089e 0x2142107c36905ae) (w 0xe341ec42418026 0xc1415b426f838a 0xe0c18f427f8526 0x195456642838446))))) (q (q (q (q (w 0xc160a186ee85af 0x1f3a1acc3950d81 0xbac46943698f56 0x23f419242eb85fe) (w 0x2b1c58d42ff8d3e 0x259421585ca86d7 0x87434f85a5145e 0x1df444786fd0c1a)) (q (w 0x1a7c45143819356 0x136445b8196879b 0x2e320cbc56b0282 0x194c33843cf819a) (w 0xf5620e878a87a7 0x7c2204c21704bd 0x116c2e441f184ba 0x21c221cc63f0556))) (q (q (w 0x404564444b9786 0x25745a4445b868a 0x1eea282c9290c32 0x55c0c1846b00d6) (w 0xe061a1838088d7 0xfac1f181e50771 0x128408484ec8a47 0x149e3bd82aa89db)) (q (w 0x7c2023c233008d 0x22a403d841d0eaa 0xb1c1a5800f0116 0xc8c090811f162a) (w 0x1c0c4d4833b13ce 0x1f7444c823b0f02 0x40406a80290fa6 0x1ee29b89a0801f)))) (q (q (q (w 0x139a0f8c6191099 0x26021a5c49f0af2 0x42c09a44e78b5e 0x163e0df89a48a57) (w 0x62e0c582c70661 0xcc60e2838b07b1 0x165607e81b1023d 0x170e24c850f097d)) (q (w 0x148a2f0c04916b1 0xbf460745ef86aa 0x1541aa82768c1b 0x1b7e17e83308caf) (w 0x22e22e6c51b0b99 0x1cac26846ed8746 0xe7c5c747038dba 0x13a41d382ae8e57))) (q (q (w 0xf9418783b8855f 0xee61aa83950a46 0x1d22057c0af00f5 0x36c4e44737870a) (w 0x22445b847418716 0x1d861c7874f879a 0x109230ec5df0c39 0x177c30d44258bbe)) (q (w 0x109e2ef84268c37 0x21ca2d7c5af10e5 0x17ac43945b58b6a 0x17c62f888728bd7) (w 0x21ca2fac5f510e5 0x17e443945f38be6 0x95e2ef82568bf3 0x21ca331c5df0cc5)))))) (q (q (q (q (q (w 0x185c43946138c26 0x185630a88728c2f 0x21ca357c6af10e5 0x16dc43946ab8d56) (w 0x197632e88728b6f 0x21ca330c66110e5 0x94443944218842 0x17b62f6887284a3)) (q (w 0x21ca129c25310e5 0x25d443947739206 0x1dee4af88728ef3 0x21ca3c1c95710e5) (w 0x20dc43942e185c2 0x1ece53988728f17 0x21ca3e7ca3f10e5 0x243c43947f1965e))) (q (q (w 0x207647c8872902b 0x21ca41acabb10e5 0x275c43945f78bee 0x1e563ca8872906f) (w 0x21ca240c48110e5 0x24ec439431b8636 0x210e4608872907b 0x21ca0fbc1f710e5)) (q (w 0x1764439427184e2 0x212651688728bb3 0x21ca313c5df0c4d 0xf2c439484d96de) (w 0x215e2ef8a248797 0x21ca010c5df0041 0x177c31544e789ce 0x8162ef82048c57)))) (q (q (q (w 0x2f422efc0cd1581 0x1abc34d4873871e 0x7ec0af48838932 0x27a20afc007051e) (w 0xa54127488d861e 0x2345e7424f8626 0x6444b382610582 0xd0c014833b05ea)) (q (w 0x204c53b408d848a 0x9c07741918476 0xa5619585e884c3 0xc92451c3431521) (w 0x1d7448c48b7870a 0x85c1c48bc70ebb 0x23061c483cc917f 0x1a12204c2f30811))) (q (q (w 0xe542f74685871e 0x230e1cd88b88bdf 0x1412462c385063d 0x1aec1f445058a36) (w 0x106c2f143e187c2 0x1aee28687728837 0x28223b9c42109d9 0x16bc34d48c78432)) (q (w 0x233e1aa89cc919b 0x1302468c5b30011 0x109c004849901c6 0x24a42e6822b0466) (w 0x7944e244c1880e 0x235e30c89788b9b 0x11541ff836908fd 0xa4c32282b886d3))))) (q (q (q (q (w 0xc2c181808288ab 0x45e24781168607 0x1916203851b11b9 0x20f246ec21713f1) (w 0xe3c1e648e78c8e 0x1df43a58670879b 0x23b6601885e91d7 0x23be35784210be9)) (q (w 0x24fa3e7c6490f9d 0x145c43648f98c86 0x1b96372886c8a2f 0x21b20f1c1e310d9) (w 0x146443645578aae 0x15762ae886c8a33 0x21b20efc1df10d9 0x156c43645598ab2))) (q (q (w 0x15562aa886c8ab7 0x21b22bac57510d9 0x15dc43645738ae6 0x165e2cb886c8aef) (w 0x21b2242c48510d9 0x147443644838906 0x1446288886c8a3b 0x21b2289c51310d9)) (q (w 0x7a4436450b8a16 0x152e2a5886c83d3 0x21b22a6c54d10d9 0x764436454f8a9e) (w 0x75e0eb886c83b3 0x21b20f5c1eb10d9 0x168443641e783ce 0x16662cc886c8b43)))) (q (q (q (w 0x21b22cdc59b10d9 0x167c436459d8b3a 0x15fe2c0857e8b3f 0x122a243c581090d) (w 0x1604290448b8b02 0x15962c085648a43 0x147a0f6c58103d9 0x146c091451f8b02)) (q (w 0x16061a28a0a8247 0x12a221ac34d0869 0x1a7c14144a98712 0x21b60f2888c8507) (w 0x17323b9c5150ee5 0x18ec53845cd86aa 0xf3e1a283ce911b 0x2f5239dc3510e75))) (q (q (w 0xd0455848fd8d4a 0x130628d84c09207 0x2bd2306c3530c19 0xd041a4490f8682) (w 0x1d061a087408693 0xc7a36fc34d0dbd 0xd140d549278d3e 0xf1e1a283c68357)) (q (w 0x3a0cbc1b5032d 0x1a9c4d6400f868a 0x24c62ab86c29253 0x110c220846108a1) (w 0x166c04f85988883 0x184c2d7893e88c3 0x15562aa85a09277 0x24fe24281eb0b3d))))))) (q (q (q (q (q (q (w 0x251e32c82e70ce9 0xbcc10b8ac310e5 0x58c077435186a2 0xc46040831081df) (w 0x21a23bcc23d0ef1 0x13dc25749579776 0x1b744f2495b891e 0x170c456809892bf)) (q (w 0xa4432382b492cb 0x259e3d587c48c8f 0x3341a843ff87fe 0x126c2a5887886a3) (w 0x1d763ae8bc092eb 0xeb451a814906c5 0x4413d89b5010e 0xa9c15588770872))) (q (q (w 0x1bf43b5888f023a 0x10d43bb877d0dce 0x52610e834d099a 0x25e60ec81eb0105) (w 0x244a0ccc19906ed 0xad615d82b50126 0x22121d6c3ad1565 0x1afa489c143028e)) (q (w 0x214494497b8ab6 0x156e2ad84509303 0xda433b49978a9a 0xda63a5888f0b92) (w 0x1be417483af07a1 0x1afa174cab51622 0x5c18e499b8aae 0x202454240178032)))) (q (q (q (w 0xb3c12b40199116 0x202630c8900859f 0x87a480c0290675 0x36606c83fd1442) (w 0xeda10fc65b0ce1 0x165409081ab0116 0x334190877f0e72 0x2222045c32d058e)) (q (w 0x1bc43f941218446 0x15428d813c858f 0x222611988d6876f 0x68246bc51b10f1) (w 0x40c26a49a1860e 0x5641bb49a5892e 0x26b628e8a0282b3 0x271628c85571159))) (q (q (w 0x23be2db825111dd 0xf0c1e281db064d 0xe5c0708aa71266 0x235c2448598864f) (w 0x147424448d78a32 0x274e24285a0939b 0x275e0f384850b3d 0x221d2c29f0749)) (q (w 0x75c04149dd893a 0x33451949e383ce 0xe0c4d149e5837a 0x27a627188689347) (w 0x4ea4f6c5330afd 0x21924fac0550a3a 0x17fc5b249f991b6 0x18fc51445ff8b4a))))) (q (q (q (q (w 0x6bc57943f187e2 0x280e34383628c7f 0x281e0a3814111a5 0x116452487a51645) (w 0x282e21185f89413 0x28862b9854d0b39 0x268a512c6810d85 0x36c48b49a38d3e)) (q (w 0x223c57b4a2d83fe 0x28be3bf877d0fb6 0x17c1fb80330035 0x28c62ab8a988037) (w 0x2a624acc55112b1 0x26ca51ec5510936 0x6444ea85e70206 0x646354823b1026))) (q (q (w 0x1b7a425c1c51095 0x3c47a46df8dba 0x26ce122890091eb 0x2982477c61711dd) (w 0x1a6a51fca5d01ea 0x288a2d9c5b30626 0x1d4c37c4a238d02 0x292e32e86d89493)) (q (w 0xb4616880e70f75 0x22aa512c55d1449 0x6cc506896d0762 0x6ce3c087a30716) (w 0xce2526c1cd1651 0x29ce53d8a718762 0x21fc12583af176d 0x25d253bc8131132)))) (q (q (q (w 0x6942bf49758a2e 0x26841dc41a58a6e 0x1b045d886508773 0x94c13645378b6a) (w 0x2a1628388509343 0x52a490c92110c1 0x1ac41b28361031e 0x21420a5c4470502)) (q (w 0x2e8c428418f868a 0x24864908868888f 0x4e24a4c2f91291 0x168202cc13700b2) (w 0x1244442413793c6 0x12aa548c4ab0926 0x73438b4aa78a7a 0x142c4594ab18372))) (q (q (w 0x1bbc08286f89567 0x2aee1d886f89573 0x125439f852911f9 0x259c20144958476) (w 0x1a1606686848807 0x259e361872b16ed 0x1b04560c39f10b9 0x17ca561c6310c76)) (q (w 0xa664db829905aa 0x12aa16ac6a11459 0xf0c1b944ab89ea 0x25b453b8798945b) (w 0x23fe47f885c958f 0x1b62566c3bd0da5 0x10dc2cc4ad39266 0x1ab42ba86811166)))))) (q (q (q (q (q (w 0x188a21bc55715c6 0xbf438145998b56 0xd4e28383530396 0x2172283c91b04ad) (w 0xe145d342318462 0xf3c0668bae8b57 0x22ce1c78ba68c47 0x156a56cc49b10f1)) (q (w 0x2cac2184adf8a9e 0xeec0ac44338866 0x19dc161866c82b3 0xeee2ab86c68587) (w 0x91e1d982471471 0x1b9c51c82c506bd 0x2b52570c3b31132 0x1bac5584ae38dba))) (q (q (w 0x2bbe358891295d7 0xa0a3a7c3830e9d 0x26ea448c88d1122 0xbb437c4af1945e) (w 0x18ec4234af59742 0x2b461798ad0908f 0x259a1f8c47507e1 0x29a4322439f873e)) (q (w 0x2b409e46458d2a 0x244c1b240ad8276 0xa8e1c382a30c7a 0x190637488250c81) (w 0x185c47789510011 0x1ba635787730842 0x64a159c2b310b9 0xb2c51c4193832a)))) (q (q (q (w 0x8944bb41958592 0xee42f742c9842a 0x22b45ff80088773 0xa2c42e45ef8932) (w 0x17be28785ee8517 0x209c5968afd0cb5 0x209633687a511a6 0x167c2cd84630911)) (q (w 0x2a040cb86f888c7 0x2ac3f484d68b3f 0x2ae0a180c1092e 0x22a23f4c9cd0b39) (w 0x6ec0d883b31546 0xe141e3845b1162 0x198a22dc48f019e 0xdc17848b185be))) (q (q (w 0xe5e1cb885c85e3 0x21721cec39d10b9 0xc2c42e430d861a 0x8d611a885c8617) (w 0x2172114c22910b9 0xe6442e422f845e 0x192e325885c8733 0x8e215dc2bb10b9)) (q (w 0xa7c11b4239853e 0x193e327885c846f 0x217215bc2b710b9 0xa7c14d42b98572) (w 0x1c614f80708537 0x2172184c30910b9 0xa3c42e43a38746 0x1ae035885c851f))))) (q (q (q (q (w 0x2172328c29f0ca1 0xa4c42e42918522 0x1ce14f80728527 0x2172158c2b110b9) (w 0x1a442e428d851a 0x23ce14f88f280d3 0x26da4a8c97110b9 0x260c42e4967853e)) (q (w 0x208e411885c92e3 0x2a924c1cabd10b9 0x272c42e49b7853e 0xe4614f83909397) (w 0x21723e3c7c710b9 0x7ec42e464d8c9a 0x1eb63d6885c83f7 0x2172116c22d10b9))) (q (q (w 0x203442e483f907e 0x1ec63d8885c901b 0x21724b5c96b10b9 0x212442e4945928a) (w 0x27365ec885c9093 0x2172471c8e310b9 0x5bc42e470d8e1a 0x2a8e5ca885c82df)) (q (w 0x2172087c10f10b9 0x21bc42e410d821a 0x5960b2885c90df 0x83a235c46b10b9) (w 0x9fc42e420f853e 0x20f641e885c84ff 0x2172395c72b10b9 0x9c442e4837906e)))) (q (q (q (w 0x2806500885c84e3 0x2172181c30310b9 0x57c42e46ed8dda 0x239e473885c82bf) (w 0xc4222ac45510b9 0xad442e4311853e 0x116022885c856b 0x2172323c64710b9)) (q (w 0xc9c42e493d927a 0x14de14f8536864f 0xa620dbc29f036d 0xe7c42e4299853e) (w 0x146028885c853f 0x12f21cfc3471209 0x2a4242ec46908da 0x172c31c804d0b52))) (q (q (w 0x1a7452185c9131a 0x124c06484ae809b 0x16e4148862e8193 0x1a7c24788f48b53) (w 0x141c13a48f589fe 0x141e0828a7084eb 0x47a1b5c36b0b01 0x1d2060c0fb0182)) (q (w 0x14010407587da 0x87451d860c8043 0x12d446045818d3e 0x241616f89e29183) (w 0x2c12358c6b10fd9 0x1dcc00447ed9642 0x126435d477391de 0x2636340899a8d77)))))))) (q (q (q (q (q (q (q (w 0x1f1a51dc9dd156d 0x1b944cd47c78522 0x2a46101820e94e3 0x19bc15f82c11471) (w 0x87446242bf832a 0x78c42942c190be 0xbcc10b84ee83c7 0x3b60e280ec89df)) (q (w 0x1672462c4fb1715 0x156442940af815e 0x248649088528ab3 0x2ad437c4aa5871e) (w 0x1c5c0a0835e956b 0xb9c17c82a11502 0x1dce3578772957b 0x1414071849d156d))) (q (q (w 0x102c18d40e3880e 0x12761c48aa48817 0x2972282c3f5145d 0xe7442941898312) (w 0x28be5848450873b 0x10242c881931219 0x31c44c875b1002 0x1e643ce87a1112e)) (q (w 0x214c13781c501da 0x85c23c853b0ac2 0x3a60748852912f 0x2a961848ac107d5) (w 0x204c25a88b5178d 0x127420487570eb2 0x2b45c348b5848a 0x77c4294ab7809e)))) (q (q (q (w 0x214c2ae86c295ef 0xc7c1e6837b160b 0x1a7446388110f02 0x11243b243cd843a) (w 0x10841a584408893 0x1a2c3ed8b7c8883 0x1a7c19282ff0efe 0x14345c942ff87ea)) (q (w 0x197c20747658932 0x2c242258860918f 0x231c31781dd0c86 0x112e20782970d2e) (w 0x137c27282690271 0x17cc4998ad305c2 0x12412984810bf2 0x112c0ed80e70d26))) (q (q (w 0x103c14b8697118e 0x216c47284a88273 0x2a2c36d886110e2 0x190c58481391266) (w 0x76c0ee81af0d26 0xa5c34b88c70c5e 0xb4c15b4139881e 0xb4e47288a4852f)) (q (w 0x216a207c1dd10c1 0x1b6c1c4891505a6 0x263c406845114ce 0x77442a8139035e) (w 0x1142169c40f0736 0x3032225c7b1128a 0xe2418f88810f3a 0xb4c43389eb05ee))))) (q (q (q (q (w 0x77442a81df035e 0xb4e09c844b081e 0x15845d587cd0ca1 0x1a6422582d31186) (w 0x2f92169c13901ce 0xb410483890682 0x39c328806d08d2 0x1b643382f70092)) (q (w 0x25fc36386510895 0xf62207c39b0272 0xcfc1c482a91196 0xddc28f82790132) (w 0x222417b89330cd2 0x16c0128961081e 0x1a5c22881570306 0x77c0d780e7062a))) (q (q (w 0x112c169804903b6 0x1b1c31889250db6 0x2661cd813912fe 0x2644c787cd00d9) (w 0xb4c0d780e70d32 0x1b6c1cd86c70896 0x218409c897f124a 0x8bc159406d83ba)) (q (w 0x254422840998606 0x14d41b882b908da 0x39c036818502f6 0x18ba09cc39700d6) (w 0xdc45848697052e 0x39c1cb806b02f6 0x21920efc44b00da 0x145442d88710c0e)))) (q (q (q (w 0x1c1409980f5016a 0x7c11a8357107a 0x9fc0ef80830272 0xdc404c844b1612) (w 0x39c199806d02f6 0x19a00fc39700d6 0x19e499836706de 0x2d60c2836d02f9)) (q (w 0x4f409984e1161d 0x77e30b881c8273 0x1b8411ac82b0d81 0x114413fc39300ce) (w 0x21841c982d102c2 0x21c214bc0e700da 0x48643488650242 0x88c254863b0a4d))) (q (q (w 0x9447d88710712 0x584228805b0046 0xa5c00f82f705a2 0x8e1cd80e700da) (w 0x5ec35b83710c5d 0x8d43648023030a 0x584228869700ce 0x39c03682d10736)) (q (w 0x1bac3c085ce8047 0x1f5433a8ab11076 0x140423c8703158e 0x22244ec88650bf6) (w 0x22fc5e1885b10e2 0x21a41c4834105ee 0x1b1c29d89150016 0x1b6436d86530c4a)))))) (q (q (q (q (q (w 0x1a5c03382351496 0x1144011801f0d26 0xb44073839b02c2 0x9405a401f80da) (w 0x39c00f85610f86 0xe6c512401f80da 0x9fc430401f803e 0xe6c0b08451003e)) (q (w 0x24073806d05a2 0x281a00fc3150626 0x8e1b08b4304f6 0x171a033c0cf149d) (w 0x2212036c5a70c6e 0x112205ac27d0502 0xd841b18287028e 0x5ee5a2899a82c3))) (q (q (w 0x214a11acadf10a5 0x7f4317427f8aa6 0xa5e3078864850f 0x7e407280b104c1) (w 0xaa65d1868484c3 0x214a168c34310b5 0x1c440314185830a 0x1bbc1408a3680c7)) (q (w 0x27e2169c6f911a6 0xc82199c1ff1322 0x3344394367868a 0x33406a892086db) (w 0xdc60d4813a86df 0x214a145c28b1459 0xea419b4397872e 0xeb61be83ac881f)))) (q (q (q (w 0x2bfc5088b5b063d 0x18f457444498d42 0xa22152c2a7054a 0x248c1528ae9088a) (w 0x271a144c7170ec6 0x237c32b88f703aa 0x131c214805513f2 0x18145a2893a854b)) (q (w 0x27a41304445852e 0x2584130c1f9094e 0x1dec222849b0d36 0x181420385af0d56) (w 0x6fc0b54297852e 0xbcc49640cf819e 0x264a222c343042e 0xd540d0850f09c6))) (q (q (w 0x35c06388848897 0x24540bd887088d3 0xebc535446d8d3e 0xdc55d8a5c89bf) (w 0xd1c01484df022a 0xdc4f7833a806f 0xde0148347022a 0x2aba08ac4cf083d)) (q (w 0xe2c429801f1266 0x133e14580828677 0xe241bd833b029e 0x217c1c58853003e) (w 0xdec471433b86fa 0x217c19381db03f6 0xdf41c588530676 0x1a44a989110712))))) (q (q (q (q (w 0x214c19d885f03b6 0xc9e1c4837d0716 0x137e4388bb910b5 0xb8c18188e710aa) (w 0xadc1048983074e 0x2c244a88a01107e 0x254c193844d0526 0x1a40ed885f003e)) (q (w 0xdec1e4833b00fa 0xe2c429837d0712 0x21a40068850803f 0x11aa193c8b900fb) (w 0x1f442f81fb01ca 0x2c2432784510aa6 0xdf41c4837b064e 0x7e00f838b10a6))) (q (q (w 0x3963768945145d 0x23ea0fdc55f1279 0x21c44328209080e 0x16041a982fd126e) (w 0x63c4288241019a 0x23fc29d81c50db6 0x114458489cd0776 0x214c00f839903f6)) (q (w 0xbf44f2424181ca 0x2c0a193c34f0026 0x1e2c4bb891308ee 0xd841b182790286) (w 0x1e643cf86e70e96 0x2b74529820d0436 0x4c584861f003e 0xc9c33d83a9069e)))) (q (q (q (w 0x13420a1cb09131a 0x50c428432789f6 0x217c4c686dd10a6 0x50e12080e51612) (w 0x3fc528825d0bc9 0x21ec2ef8a19024a 0x21e443584f30182 0x219434a85af17f2)) (q (w 0x103414b873b0bb6 0x86c40987351002 0x21c433e8209041a 0x1e343cc879d0f42) (w 0xbf430685811466 0x7c014885f0026 0xd3c06681bd0db6 0x214435f8853131a))) (q (q (w 0x1144229864f0abe 0x39607282410286 0x182c55f8a6306d1 0x71c37e82fd0c1a) (w 0x8743be88810f3a 0x4c253801f086a 0x21444388631069e 0x192c43841438c96)) (q (w 0xe9c5018bf2837b 0x15cc29c86d5027e 0x223c3ce860d0936 0x1ddc3be88810dce) (w 0x2ab421a821d0d56 0x50c36d81bd0d3e 0x4c0728551003e 0x4fe3188851069e))))))) (q (q (q (q (q (q (w 0x1b0c43885810d01 0x192c09f885f0732 0x4c0728551003e 0x1c8a09fc851069e) (w 0x294412e83ab050a 0x30444280ff1526 0x21f42ef8a19024a 0x2b645fc84f310d6)) (q (w 0x1cd4400873b10ca 0x1e84438820d0436 0x16043c6879d0f3e 0x72c06682fd117a) (w 0x263442986db10be 0x4fc3768b91139a 0x1544292801f0026 0x306428834f01ca))) (q (q (w 0x39600688690226 0x21a414b803711b9 0x24dc06180d1001a 0x22641778217003e) (w 0x4c36e82550f32 0xde0e580e5069e 0x4c00f858110e1 0x1c6201bc037069e)) (q (w 0x1e9c54a8a93028a 0x296c43582c507fe 0xcbc21c887700da 0x10dc53182f104be) (w 0x1bf43b5888f0a2e 0xd443bf877d10ca 0x85c00f80cd06da 0x6dc236863105de)))) (q (q (q (w 0x34434898d01ca 0x21c430580370d02 0x23b2036c34f0026 0x182c03688530292) (w 0x394177801f10e2 0x18c4340834f0026 0x344348037131a 0x130c279807480db)) (q (w 0x5c43a6859b1442 0x285c429875f02da 0xa5c432803d06a2 0x1a044988557042e) (w 0x15cc4dc89750936 0x1b4511864308a2 0x3941778037131a 0x341a788690026))) (q (q (w 0x1d245a7884a8027 0xde350801f0a8a 0x21d201ec96d1569 0x1914071406d9136) (w 0x245406d844480eb 0x265a061c60510d2 0x34636186c11612 0x2e60888a970171)) (q (w 0x1afa071c64308e1 0xb144f040e58ab6 0x44611981f081ff 0x23e209fc01f1781) (w 0x1a8448141438b62 0x27604e82b48293 0x26920b6c51d13ad 0xc4c0af41718d52))))) (q (q (q (q (w 0x6de1a189b282bf 0x2d1a0dec44f0f8d 0x7c4e141c7803e 0x7c635087488397) (w 0x2932106c01f0691 0x1244553421b8dba 0x9063058ad08467 0xb0212ac60b108d)) (q (w 0xe3c277425d8d3e 0xad63548506850b 0x33a160c6a10e6d 0x7c12d40cf8a8a) (w 0xbc600f8bb284b7 0x3a197c01f123d 0x7c3ae400f89f2 0x2ae07d80aa8677))) (q (q (w 0x276a07dc3450c45 0x1a7406c43498d3a 0xba61a382e881b3 0xb221a3c6a50929) (w 0xd3446e42c98446 0xd4e34085a0869f 0x22d20d9c3410365 0xe1c55e43698686)) (q (w 0x23610e808c86db 0x167a1bec4f908b5 0xe1c01143898d52 0xa8e31a82a28047) (w 0x214a1c5c50d1175 0x554429415382a6 0x53e0a7885282ab 0x214a0a8c15110a5)))) (q (q (q (w 0x55c429417382e6 0xeae2b1885282af 0x214a070c0e110a5 0xe6c42943938726) (w 0x7760ee88528737 0x214a0edc1db10a5 0x39c42941e183c2 0x1ae035885281cf)) (q (w 0x214a0bcc17910a5 0x1a4429417782ee 0x74e0e9885280d3 0x214a0e8c1d110a5) (w 0x157442943bb8a9e 0xe8e1d1885287ff 0x214a0bfc17f10a5 0x5f442941838306))) (q (q (w 0x6060c0885282fb 0x1ba0aec16302b9 0x58c039406f82c6 0x3ce0b180f280e7) (w 0x7b221ac1630ac9 0x58c1d241ed82c6 0xb0e161882482c7 0xe9636888b10da9)) (q (w 0x28a21bc4350d7d 0x106c2744439890a 0x17e42ba84228837 0x11162da865d0da2) (w 0x2a8a22dc48f0955 0x194c36b446b82a6 0x11c61f6895888db 0x273a0d2c1a50db1)))))) (q (q (q (q (q (w 0x189c15c449589fe 0x55c1bc4205840a 0xa3e1cb828f02be 0x12ae07485590989) (w 0x23c2270c5730749 0x250c43b44e58a96 0x3a42e144e9843a 0x141e034818089df)) (q (w 0x1ab42ba838b1005 0xfaa1c5c4990a16 0x245a285c35503ba 0x88c06d8987071e) (w 0x21ac2d5885e8a4f 0x16dc4fe454f90d2 0x20414d81588aa7 0x259c2f94081889e))) (q (q (w 0x1418b4159936e 0x15761c1885e8ab7 0x2aca2b0c6ab0da5 0x1b422b1c5750d5a) (w 0x249a2b2c5750d5a 0x12ec5b145819102 0x169e0018a8c8b3f 0x2f742d5c39b0d85)) (q (w 0x102e20587728b9f 0x128625088890011 0x1458082cf0bc1 0x197414385f8859f) (w 0x15e429045e58d56 0x21c430488648c0b 0x18260d781848c0f 0x23da306c5750da9)))) (q (q (q (w 0x1a404146238aee 0xe5c0a7837480d3 0xc3c48e414f878a 0x18d60f58aca8c4f) (w 0xdcc36a862b0d55 0x11bc15d46378dae 0x3e0078a8288df 0x17e22bfc57f0da9)) (q (w 0x1a84007466990b2 0xa7404c400f81aa 0xc4c147429d800a 0x166c0eb815c851f) (w 0xffc34085aa8d2f 0x1a9635988d28d43 0xd82376c66113c5 0x1a40c2470592ee))) (q (q (w 0xf62034c14f0516 0x98c12f81c70316 0x1df444086fd0f3a 0x227c0c5c2fd003e) (w 0x182c10e801f0226 0xa2e1fa84e8838f 0x227a388c60b0d3e 0x1aac2224719803e)) (q (w 0x111411a86c4888b 0x223c12f85ff047a 0x87438c877d0dfa 0x1c4431882fd0c16) (w 0x7c0e386db10ca 0x19a20e3c8710746 0x11cc2ba86710ca6 0x1aac1ff85a10b36))))) (q (q (q (q (w 0x1a7c2e38a2b0b46 0x1b1211ac60b043a 0x8d431883ff0746 0x1d2c44781c70a3a) (w 0x8f4089818b0db6 0x1c643be86fd04be 0x182c10e82fd15ee 0xe8c36141c790e2)) (q (w 0x71c43485598ab2 0x182c38c818b0db6 0x21c44308113043a 0x1e04254418b90b6) (w 0x20444468864838f 0x197431741c7838e 0x8f431d82348b43 0x1bf4447874b04be))) (q (q (w 0x1a8442f82830efa 0x2bdc0e3851d0d02 0x71e17788710432 0x13a211ac60b10e1) (w 0xfb4340899b0c62 0x71c43485190956 0x21c434f818b046a 0x62e42d8861003e)) (q (w 0x21420e3c6810ab1 0x156643084ab8026 0xd34430418b8316 0x1b520c5c85b0316) (w 0x15d42b2859b120a 0x23c10f45ff8d02 0x1c24413804100ee 0x219406d811680ef)))) (q (q (q (w 0xe64068411790d6 0x1d1c57c839e843f 0xbc1ab821f10be 0x7c34e82fd023a) (w 0x1bf406d88810f3a 0x8d410e809b0efa 0xe7e430818b10e2 0x13a450986b90df1)) (q (w 0x1a7431d82b50486 0x1ddc44c801f001a 0x1f6c06d89f70ed6 0xbbc08e825f0efe) (w 0x87404d877d0dfa 0x21c411a886b073e 0x45a1cfc8610316 0x7c1cf84f30a3a))) (q (q (w 0x45e430818b10e2 0x21a204dc21d0135 0x14ec2ff4117822e 0xfd42e5868b0966) (w 0x1f6c06d85130d5a 0x1a74447821d0efe 0x26e432809b0efa 0x20c08584df0f29)) (q (w 0x159436a83a705be 0x21c410e85130d5a 0x26c17e857502da 0x21840c58871046a) (w 0xd343408869022e 0x265c4e9409b90c2 0x198432e89e30106 0x26c42841178a3a))))))))) (q (q (q (q (q (q (q (q (w 0x26e4308869001a 0x24340a280c70e39 0x10bc2e5868b11a6 0x19bc33a84570c72) (w 0xcb43e8882d0cb6 0x98c52181c10dee 0x223c3a5879d04be 0x22041d783b10dfa)) (q (w 0x227c17887770efa 0x87400f869f0676 0xe64498414585fa 0x13a423884508383) (w 0x266c3188b090c9e 0x1b6c00f869f0a32 0x13120a2c60b028a 0x13a41f685190aae))) (q (q (w 0x182c00f81450c76 0x81c4ee42df8d3e 0x3ac2ab84bd0d32 0x9e42d183ed05be) (w 0x18ec1538a2709d2 0x97c11e8145046e 0x1df437e876b111e 0xbf43058519113e)) (q (w 0x21c410e801f0d3e 0xd34430809b0316 0x216c43084ab10c2 0x14644e286968137) (w 0x69c4fa41458aae 0xe5c0a784ce8317 0x1a041d18b04829f 0x17cc2da80e4840f)))) (q (q (q (w 0x1b4c1d38337047a 0x15dc2b9811710de 0x39635580290d02 0x19740eb89970b35) (w 0x185c07286d1022e 0x39628e86810d56 0x11fc26d80bd1201 0x17140fa83fb0206)) (q (w 0x123c014869d0b8e 0x12ca05ec5fd0b4a 0x1504297816900ca 0x2f4319863911a6) (w 0x1bfc37c87d10e1e 0x1c0411d8a0d0dee 0x1d2c447877f0fb6 0x19e4440879d0efa))) (q (q (w 0x226415a801f01b6 0x169439f85fd14ee 0x1ddc014869d091e 0x1d1c35a40658292) (w 0x15042f186f10996 0x12cc31986390cca 0x204c06d84b10b8a 0x1df4447877f0fb6)) (q (w 0x123c2d2873f0bfa 0x5243bb80290d3a 0x1bdc294866a817b 0x1e7400f8a0d00ca) (w 0x29dc44c82b51102 0x123c2d2873f0bfa 0x5243bb80290d3a 0x40c124888480cb))))) (q (q (q (q (w 0x1ac420786b302d3 0x169439f88990e8e 0x87c42f42378052 0x2f41fd83fd046e) (w 0x19e443280e500ca 0x7c34e886b091e 0x1ddc44c834101b6 0x3442882070292)) (q (w 0x17f420d40658d02 0x208432e80f50b4a 0x17fc32983a7132e 0x15d428985650daa) (w 0x1ddc40980650d5a 0x81c06d83410292 0x1a0434e8029003e 0x21a4438800d10a2))) (q (q (w 0x73a032c09b10c2 0x217c49a827b0112 0x12a4440879d0d42 0x15dc08b408990e2) (w 0x1aac34086d50da6 0x7cc0818894817b 0xe9c19b8339058a 0x22402f805d017a)) (q (w 0xa9c155888d10ca 0x22643b5888f056a 0x2f0c25487770efa 0x214400f82230682) (w 0xbdc438863b001a 0x75c0c540898d52 0x1aac05e86d1022e 0x22443540e58d02)))) (q (q (q (w 0x226430886900ca 0x17fc4cb8bc30cb9 0x22435685130aca 0x34428868110e2) (w 0x36032886110d2 0x11442b981451371 0x2c2432780c100cb 0x1a044cd81c70382)) (q (w 0x5f403d859a8113 0x155c57b80e90b9e 0x4da03dc519138a 0x17e4328866108ca) (w 0x13142718251088a 0x28c42e4869507da 0x18c443884230c0e 0x218404486811336))) (q (q (w 0x146435585ff0136 0x45a09bc00d0aae 0x2f4004884d078a 0x58c09b81230c2e) (w 0x223c155805b00f6 0x2f0c3be86ab0ed6 0x155c43882230952 0x24c41bd899b0c62)) (q (w 0x218404482f70d02 0x12ac04d800d138a 0x704032400d90c2 0x1a044cd864f1612) (w 0x2194431828a80cb 0xe2c435407b90e2 0x26a2044c0f50202 0x12142aa409b874e)))))) (q (q (q (q (q (w 0x15cc4bc808308a2 0x1b54330865d0aee 0x145c35586e50da6 0x1aac32e86d2822f) (w 0xa1414080228247 0x13343c8876906c2 0x4de31d82190b02 0x23dc1f4835510a1)) (q (w 0x62e1aa8ab6828b 0x1a2c54081f50b95 0x136401c842d0856 0x13fc24a817109aa) (w 0xf9a0e0c6a90202 0x29220e3c1e30726 0xd8c13d80ff0282 0x1a4c31b41cf86c2))) (q (q (w 0x78e37283930daa 0xf941f181d90f81 0x2d040ae853883b3 0x7ce2a5849b09ca) (w 0x183210fc20104ad 0xf6c582425f8d5a 0x14ec06c42818dca 0x41408186c51642)) (q (w 0x15d42b9886b10de 0x286a145c93110d2 0x5b432e807b132e 0x1aac19b828b0da2) (w 0x206444c87db111e 0x1dfc3be81371042 0x36c01483850eee 0x219c434823504ba)))) (q (q (q (w 0x2141d3833f10b6 0x1b941ed8931123a 0x3414083bd10be 0x194203dc35b10e2) (w 0x2b04068416d933e 0x97600680d18dca 0xd4c28c83cd10d1 0x198422880830906)) (q (w 0x21944cb85770ae6 0x2f409186d50da6 0xbcc31d89990d56 0x974372887110b6) (w 0x194212ec00d03d2 0x1942140c3591762 0x1ec12e428b8c4a 0x1cac4cb407b867e))) (q (q (w 0x1ee03d835a85bf 0xa2e3608bb10515 0x1dfc07b87db00cd 0xbcc31d84f90eee) (w 0x216c43588690552 0x216c1a8886480cf 0x21ac007886881ef 0x2b04498853b0553)) (q (w 0xd5442886c30dca 0xb7a1a8c6e51582 0x3c40c242df8dca 0x141416040f18a0e) (w 0x217c066886910ca 0x25c303829d01e2 0x18c458484f30a22 0xb7c36284610b3a))))) (q (q (q (q (w 0xf0448e83bf07be 0xd442ba825f077a 0x1b944388ac11262 0x1ec1aa8851067e) (w 0x268c32e4097801a 0xa2c2b240f1932e 0xd54428853b0552 0x1ec3728931012e)) (q (w 0x157453742df801a 0x5b21a8c86b10d2 0x15d42b2859d0c4a 0xf7c16f86c506a2) (w 0xd5442883a7077a 0x1ec3728931012e 0x188c0e3416d801a 0x28720e3c6e503c6))) (q (q (w 0x88c1c788210116 0x21ac434810109f2 0x21c41ae81c7019a 0xd54428833f0792) (w 0x1ec4988867012e 0x34372816d04be 0x71e3728b048117 0x21ac43488f506f9)) (q (w 0x22c0e3885f03c7 0x24c4433816d04be 0x96419f86e510e2 0x3403d835510a2) (w 0xcfc43381e28117 0x267442f835510a2 0xe54438807b04b2 0x1b9404583db04be)))) (q (q (q (w 0x159c0e0416d801a 0x1ce444786d510ca 0x1df435581170476 0x1d3c41087770efe) (w 0x22434f80cd0506 0x45e372825f10d6 0xe541ed885f02da 0x25c045837b133a)) (q (w 0xcfc03d835510a2 0x60203dc00d10e2 0x22e1ff8185015e 0xe1c42d8235026d) (w 0xe9c04bc87110be 0x254045830d010a 0x7ac03d83eb0142 0x3437283bd123a))) (q (q (w 0x165c361408b85a2 0x1b941f281d90dae 0x1ec006808b0143 0x216c1a180968117) (w 0x22c1ca899d1582 0x3448e8085074e 0x25c168825c812f 0x217c0338ac0815f)) (q (w 0x25c12f8395133a 0x2144438869f0dca 0x45c006808b015e 0xdec0578851068a) (w 0xe544ce885f1582 0x25c438800d0116 0x22e330856080cf 0x1b9431a891d0141))))))) (q (q (q (q (q (q (w 0x15dc2ba8ae6812f 0x219407289f5135a 0x268c3be888f111a 0x88c34f80db116e) (w 0x5140c5891c8143 0x155c2cd85770aea 0x2a9405088690a32 0x25c4ce885f03d2)) (q (w 0x21c437288510772 0x286006806700f6 0x3c443285110b35 0x21a42ba85651122) (w 0x2b043728351068a 0x2674066839510be 0x1aaa057c097074e 0x23dc2bb86d51346))) (q (q (w 0x2b0437280af07d2 0x2674066839510be 0x19c0508871012e 0x2b22057c00d00f6) (w 0xe9c1a280890d3e 0x25c438899d06f6 0x2bc050807b00ce 0x215c35540e5801a)) (q (w 0xc1c2bb86d70daa 0x29c407283e911ee 0x1ec00686e5015e 0x3344d140af80ce) (w 0x25e41ee808b10e2 0x2b041ca885f015e 0x19c04b899d0142 0x3600686e500f6)))) (q (q (q (w 0xb2033c1db029d 0x4bc09881850972 0x1a5424c8a0a80f7 0x19e0338068812f) (w 0x19d402085891139 0x20b4248865b15ae 0x1c5c37b870b148e 0x290c58882e907b2)) (q (w 0x223c3a5879d04c6 0x22041d783b10dfa 0x1a7444f82f10efa 0x1b7410e801f069a) (w 0x1a7419d82fd0c16 0x344308871043a 0x23844af88648083 0x3a42c084bf1066))) (q (q (w 0x7c24d860b05fa 0x21c422888511282 0x2c245ee834d001a 0x2f740fd86c70c62) (w 0x16043ce40698746 0x21c410e801f0dbe 0x29a2050c34d001a 0x28403440af8d32)) (q (w 0x106020886910c2 0x26d408e88c10eb1 0xaac0dc84770596 0xab41ec82550482) (w 0x16043ce88330ed2 0xbbc36e860b0c76 0x104006801f0432 0x284430834d10e2))))) (q (q (q (q (w 0x4c430404190c2 0x27c24540418082 0x253423e859080d3 0x1b7428482b50992) (w 0x27e1af891310fa 0x2bd2020c04110b5 0x2861d6801f03ea 0x10c42c587a90229)) (q (w 0x1edc3fd803d14ba 0x641eb879b0f0a 0xfd4280801f0d3e 0x374026401988f2) (w 0x8cc52281f505fe 0x140434f87dd1022 0x1a409a404d87ea 0x1a628a84210886))) (q (q (w 0x20a072c5150a55 0x1a32078c1db03a2 0x16fc5228a950d66 0x110208ac6330c72) (w 0x219443580550c2e 0x45e279850109ea 0x19c0c1806b0f75 0x384004406782ae)) (q (w 0x21bc4e640e181ce 0x239c23d80e100ce 0x1042097c3a3051e 0xb44be82d90bee) (w 0x1241178099053a 0x107c514409980d6 0x32c37587af14ea 0x2bc41fa869d01ba)))) (q (q (q (w 0xfd423c80190a86 0x1dcc004886503de 0xea41a0869d0dba 0x39c04c413190d6) (w 0x1dcc30381308133 0x14e40aa81510132 0x21c4435849f0af2 0x266292885f001a)) (q (w 0x72c18186171671 0xb40d781d10822 0x1ac024822f030a 0x1ac4442402d81ce) (w 0xcbc40382150263 0x224c2a18a750b8a 0x1a7436e83f50032 0x22741d4801f0052))) (q (q (w 0xb8404141458682 0x76c15886cd0d92 0x128c0bf81830a72 0xc0c138800902aa) (w 0x5fa0a7c61700aa 0x1b0a0aac1d102a2 0x21bc1d18155029e 0x4c20a7cb0908f6)) (q (w 0x7bc3bb81030a86 0x3844dd87471392 0x7c014869d017e 0x4c61a0848f113a) (w 0x53c43286070289 0x264247802d0262 0x21bc08b847b0a4a 0x21c4318864f1612)))))) (q (q (q (q (q (w 0x21a41d1800d0dba 0x1aac097885f0752 0x21aa016c8610082 0x140427a886503be) (w 0x1e04050813e8133 0x641eb804d0f46 0x224c1d4869d0dba 0x661a0801f07ea)) (q (w 0xbfc19780dd14e9 0x14f42a187c503ea 0x181c1fa88930032 0xd0400f887110ca) (w 0x4fc50880a08033 0x1e1444c84b50f32 0x1b740e5840f039a 0xd0400f80290d3a))) (q (q (w 0x17dc00c404d8752 0x16d432e80990902 0x13411e86ab0c3e 0x1b1a00cc871001a) (w 0x217c016801908f6 0xe8c4308041025e 0x66430807d10d2 0x127c2bc842109e1)) (q (w 0x1ec4d0402d8d56 0x1054024822f053a 0x55447083030e52 0x4bc07484c3097e) (w 0x129c43788510936 0x2f743638b0903f6 0x6602080190746 0x266035822f12a1)))) (q (q (q (w 0x264004831508d5 0x164a04cc3a3051e 0x1bd437587971562 0xfd4449832f044a) (w 0x7c56385a50a02 0x2861a085fd0dba 0xc0c25281d101c9 0xc5c10282bb0d36)) (q (w 0x14073806b045e 0xada035c0550006 0x5dc1818083051a 0x27c409a819f03b6) (w 0x13cc27a886b0212 0x8344008a7a81cb 0xf437c8ab10f42 0x229c1eb86ef0dd6))) (q (q (w 0x7c36e80a501ca 0x1e62052c53b0682 0xf440e881730062 0xc0c36586c90572) (w 0x191c2d4829105c6 0xd0400f83a30452 0x29400440319612 0x1b7400f8ac700d6)) (q (w 0x15422783410bfa 0x13412480a110ca 0x21c430f885f0752 0x414106406b81c2) (w 0x1bbc37586f91562 0x1a0c45387d507ae 0x2961a0801f0dba 0x1a9c360803100d5))))) (q (q (q (q (w 0x14ec052886b0d5a 0x217c1d4804d0492 0x1b7400f8ac70132 0x3443883410bfa) (w 0x287a018c3a31612 0x1a0c24780a5113a 0xc4363406b8682 0x19a018c3a31612)) (q (w 0x20c2033c28f01c2 0x1b7423c80a10caa 0x32c11b87768133 0x123c1a0801f1422) (w 0x1ac45588ac48143 0x150c050806b0dd6 0x1a0c24780a5113a 0x1b7400f8ac70d4e))) (q (q (w 0x9241d483410bfa 0x32c575406b809a 0xea43a3820d01ba 0x28435689de8143) (w 0x21ac46d849f0af2 0x92404c886500d6 0x19c42f83a9009a 0xe8c318864f08a2)) (q (w 0x17f436e801f158e 0x11ec363847b0682 0x3443488670062 0x10443883a310c2) (w 0x8bc03d80208063 0x238439484150c36 0xe8c43788e912c2 0x7ec36380e9094e)))) (q (q (q (w 0xe8c020803117ba 0x2184009801910a2 0xd2c43782ba8033 0x108418d822f004a) (w 0x21ac43282e30ee6 0x7fc4c88ad50666 0x2bcc2b582c28043 0x181c4328a7908f2)) (q (w 0x13cc47083ed10fa 0x17bc474896110d6 0x1494006887109c6 0x25844708414804b) (w 0x12d419080bf11d2 0x20dc42f8a550f36 0x21bc35b8025000a 0x7c34f81c50c62))) (q (q (w 0x204440287bf0682 0x1b7443881b31076 0x169c18b4031801a 0x120428786e91106) (w 0x138c1d481cb047a 0x197447385a910be 0xc43638b770b6a 0x8443481fb02ca)) (q (w 0x21c435581b30fba 0x640e286dd0082 0x864308341001a 0x1cf41fe852d0965) (w 0x59c1a487171542 0xc0438087db111e 0xea41d8877f0efa 0x36c367814915aa)))))))) (q (q (q (q (q (q (q (w 0x1a7c0e286dd0a8a 0x257a018c341003e 0x219430d891b05c6 0x12f4470812d0256) (w 0x126c01283ed12c2 0x18c443786b70b8a 0x1a7c00681c50dba 0x9643885fd0b4a)) (q (w 0x13cc5ab8a0510d5 0x11e426883270b22 0x13636e842510ca 0x25ac04e81990605) (w 0x12d409a813f0412 0x294c106879b01ea 0x19e1498341038a 0x208c1b980af0011))) (q (q (w 0x146c02a8067074e 0x21aa033c4e30526 0x134193806b8d5a 0x57c033404d90ca) (w 0x1b1c5bb855103f6 0x25dc3f5809e80cf 0xc8411280c70dea 0x1b9c25a8249027e)) (q (w 0x1e6c10681cb1132 0x217c52a83a90f32 0x187c026842900ce 0x94363853b16ee) (w 0x1efc40288111076 0xc443481650366 0xd0401085fd158e 0x21c4089869f003e)))) (q (q (q (w 0x640e286dd0082 0x1a6a010c861001a 0x1f2012c6ab0b6e 0x8643080210182) (w 0x504522894b1155 0x9341af85fd028e 0x1d2c3cc86e70592 0x1bac3a881f50f3e)) (q (w 0x26ec06b80c7042a 0x1b74529879b096a 0x131c24040318d3e 0x41c35585b50cba) (w 0x187c01880790496 0x72c11e801304b2 0x4fc10a86eb0e5a 0x12d44dd80d7018e))) (q (q (w 0x1a7c1a08a530f36 0x7141d486dd041a 0x22ac2fe894a8063 0x11dc5774067849a) (w 0x2b84162867306c2 0x45403382ed032a 0x2ddc2e1886b056a 0x7d437587510062)) (q (w 0x2fc06b80c7042a 0x12d43a589bb027e 0x1e7c06088990dce 0x72c43487990f36) (w 0x1a7c1a086cf14a6 0x71436e82590052 0xdec1cc885f0752 0x10443880190042))))) (q (q (q (q (w 0x27b200cc861001a 0x8636986d70d5a 0xde41e1862d0535 0xc60a9869b06ea) (w 0x11ec034865d0349 0x24040c280f50756 0x1d4c18980ff01c2 0xf40d7837306ee)) (q (w 0x26c41ec827900b6 0x15430b82a70556 0x22643b5879d0736 0x1df4440885f0242) (w 0xe9c1d486ab0eee 0x243c1a08bc30952 0x21c431d8223003e 0x96417b800d0dba))) (q (q (w 0xf643080190082 0xaac1ec805b0c11 0x217c3b5879d0736 0x12a41d4877d1102) (w 0x2f74074890f0682 0x18ec36e82f7007a 0x88c430801f001a 0x4c42888710032)) (q (w 0xbdc571401390c2 0x1b744c2403d8682 0xd0409f88810f3a 0x88c34f838d038a) (w 0x4c00c800d10e2 0x6616d82748027 0x1060d3819d0265 0x163202dc57d0da9)))) (q (q (q (w 0x1fbc0218571011e 0x11d422f40678e12 0xfe405a406980c2 0x125c2c383611452) (w 0xca426b84d90d12 0x10741f883470656 0x269c11d86e70b4a 0x4c43040799026)) (q (w 0xf94313850a8027 0x7741aa86e1133a 0x2ddc32f802080f7 0x25940cd81a1123a) (w 0x238437083b70b9a 0xc9405f80db10d2 0xe3c5b888110f02 0x1541aa869f0446))) (q (q (w 0x21c4006801300f6 0x23dc48e805a8043 0x16e35686e1061e 0xf92047c1e50315) (w 0x228a04cc6e1133a 0x21c442d809d8d3e 0x98434d40218042 0x8042dc85cd04da)) (q (w 0x21ac356844b0a1e 0x1fc434835516ae 0x1ec42d409f809e 0x1a8c13b40a18026) (w 0x13ec5ab80a58b76 0x2be434886509e6 0x29434884990afd 0x173448e83e903aa)))))) (q (q (q (q (q (w 0xd54370800d147a 0x84c5b340a58026 0x21ac20e88c5068e 0x3405780a50a1e) (w 0xd5443885fd0b4a 0x8430d88650026 0x13ec03c40a590d2 0xb8c02d867710d6)) (q (w 0x344328479014a 0x17f431d80210026 0x2fc06d80c710e2 0x217c18f89a30b32) (w 0x88c34f80290772 0x1d344088781100e 0x2dc44058833101e 0x1b84050838f10e2))) (q (q (w 0x21c404e885b0026 0x63c4ab83228043 0x1d3c2e7885e80f3 0x88c34f818f00f2) (w 0x2dc440887810dc2 0x2740c78760813b 0x86010801310e2 0xf941f1819f0f81)) (q (w 0xef41c98acd0daa 0xfac0f0891c813b 0x2a0449440a587c6 0x166440b82d6815f) (w 0x32e1aa885a8183 0x39621084190549 0x3425384f510d6 0x15427980130792)))) (q (q (q (w 0x3429388650c2e 0x3fe438869f0042 0x1b540d083710105 0x1ba4047891d0116) (w 0x42637086ab00aa 0x2ddc091809f1239 0x27e5ab805b1532 0x42443284fb10d6)) (q (w 0x13cc42d80ff10d2 0x2843708021001a 0x39207fc0130196 0x21ac4fc80550c2e) (w 0x129c29382d510ca 0x8400983c9001a 0xe3c43882230d3e 0x426470810881cb))) (q (q (w 0x4c37084c7013d 0x9ac2fa409f90d2 0x2a6409d869504ca 0x20c5bb83e90352) (w 0x22c09186d50342 0x27c0478423123a 0x21a408486e10d56 0x73c51c409f8026)) (q (w 0x16043bb87911132 0x88c34f831f099a 0x3ac3e44115871e 0x12dc01241178006) (w 0x8e400381f90f92 0x2982012c1170042 0x9442f584e30172 0x45c479802504da))))) (q (q (q (q (w 0x247447b81e5009e 0x8435580130782 0x17444a40258a1e 0xaac06b827d04f6) (w 0x1dbc0b88325054e 0x20bc41d823b0f02 0xfa40c382e30ce2 0x68404185670ca6)) (q (w 0x22c4b186d50da6 0x27c287886b004a 0x424432860708f2 0x1aac00680e510d2) (w 0x4c37082230d3e 0xe3c438863b0042 0x32c05080ff10b6 0xc443e040258026))) (q (q (w 0xe542918acd07ca 0x9442f83bd0772 0x4c37086ab0196 0xa2c40e40258042) (w 0x21ac4ca88650c2e 0x1e43be8585111e 0x1a7c00684a701aa 0x14dc438863b0446)) (q (w 0xcfc4ce86e10042 0x1e6009802510a2 0x1e404fcbdf0d85 0x1e6009899d0dc2) (w 0x23dc48e81d30131 0x1b8403c80a5061e 0x1e642d8013133a 0x1cf437582470299)))) (q (q (q (w 0x290402e80671152 0x27043ea88a70b2a 0x140c29380cf02ce 0x3340df869f0a8a) (w 0x22641c7822301f6 0x1f6c38087390eee 0x266342877f1002 0x3d408a86bb0c0d)) (q (w 0xe9c48e8339010a 0x18ec01480210026 0x14fc53a40a190e2 0x3e423c85c70b1a) (w 0x6ac43286070066 0x2174279850d0b1e 0x15e435f845108a6 0x48c36a8b770ace))) (q (q (w 0x18ec37086ab0142 0x21ac0df80210026 0x26443480fb16ae 0x1ddc44c800d031e) (w 0x1df4447877f1002 0x9442880cd064a 0xe3c43882230d3e 0x48c140402580f2)) (q (w 0x217c03cc3bd072a 0x8400986e1004a 0x21c0318076804b 0x223c155811d14fa) (w 0x1da41fd83fd0dfa 0x1604274877d1066 0x1a7c1c182831122 0x182c179863b0446))))))) (q (q (q (q (q (q (w 0x217c1458acc80c7 0x9443886ab00c6 0xcfc010899d0dc2 0x9641ad80130226) (w 0x1b844ce809f004a 0xd0c03140778026 0x290451a40638226 0xff439c87db1432)) (q (w 0x13a43bf876907f6 0x255c28187df0b02 0x15740318851088e 0x129c03b809d10be) (w 0x18ec179860b013e 0x88c34f86ab001a 0x1b84012825910e2 0x18e009899d0042))) (q (q (w 0xb4c2b3853f0a61 0x244c1d383b50daa 0x284c3c884cd026e 0x1da4155805f050a) (w 0xbcc53687770b02 0x6b4121860b14fa 0x223c5f9868b0dfa 0x88c1c78bc70efa)) (q (w 0x1e203bc63b0d3e 0x1e601080130dc2 0x3403c807710bd 0x4c37080630d56) (w 0xd0c01288710042 0x11ec3614021804a 0x841ce872b004b 0x2472031c0130dc2)))) (q (q (q (w 0x247203bc3a71302 0x1b8455289cb03ca 0x8400980cb10b6 0x223c06c808c80f3) (w 0x1df444c87db0dfa 0x26ac1c087770efe 0x21a42a280db0c02 0x1e4089800d10e2)) (q (w 0x5840da86a4810f 0x8fc12183850e26 0x247451c885f010a 0x151406d83a7077a) (w 0x15f4435408d8686 0x1b540d083e712e2 0xd24521808d0116 0x1f6c44781ff01b2))) (q (q (w 0x1df444c86e70e02 0x2b044d587770efe 0x36c355821d0dc2 0x21c434860b0a8a) (w 0x219c006887100f2 0x1e6009802100c6 0x1df44478ac316a9 0x2142043c6e10646)) (q (w 0xb043bb889900ee 0x7b2045c3bd10be 0x18ac0cf82b30126 0xaa435686d30daa) (w 0x89404583e710a2 0x2b0437080870412 0x21e1848545109e 0x21a045c5330749))))) (q (q (q (q (w 0x21e434885b031e 0x187c21f899f08a1 0x1e9430b8421005a 0x19c07a886507da) (w 0x12b44a78a41005e 0x49408f85951322 0x1dfc39987fb0fb6 0x3c0df83231272)) (q (w 0x3e2a28503114e 0x1c1c3ed89910085 0xb044e889c10efe 0x217c04280f9070a) (w 0xe9c1de891d11aa 0x151428188a7037e 0x114423786c4805f 0x48c36a857910de))) (q (q (w 0x3c1048215005e 0x2b0437088510552 0xc242a286ab109e 0x21c434885b031e) (w 0x290c17587ec801f 0x165452f80c51482 0x1d641fd87db111e 0x229c3bf877d0e66)) (q (w 0x182c4d58939153e 0x96442884470a06 0x213c0068545043a 0x21c4007886910e2) (w 0x4c0318867001a 0xa7a006c0790042 0x3e01080130dc2 0x1aac2da865d0be5)))) (q (q (q (w 0x36007800c8027 0x1b52007c0851239 0x21aa010c6ad0af2 0x244c1b1402f8136) (w 0x18e0818ab88087 0x3203cc5bd0019 0x101c00640878c32 0x24e202800c811b)) (q (w 0x3204cc5b10019 0x1e4308409b8ba2 0x2862ee800c813b 0x32052c5d70019) (w 0x1e420040c58c92 0x366115800c81ab 0x32072c5d30019 0x257400640ff8c86))) (q (q (w 0x4562ed800c8213 0x3208ec7f50019 0x2d74006411f93fe 0x4965a2800c8243) (w 0x32095cb790019 0x2554006412d96f6 0x4d6326800c8263 0x3209bc07917c5)) (q (w 0x1034006413b97f2 0x51e3d6800c828b 0x32025c04b0019 0x23ec006414d845a) (w 0x54e422800c829f 0x320aacadb0019 0x2994006410f821e 0x11e023800c82bf)))))) (q (q (q (q (q (w 0x32088c1110019 0x176400641658baa 0x5ce5f0800c82db 0x320c2c7f10019) (w 0x184c00641878ef6 0x66641a800c8317 0x320cec7b30019 0x1e0c006419f8796)) (q (w 0x69e40a800c834b 0x320d6c5af0019 0x210c00641b389ce 0x71e30a800c8383) (w 0x320e8c7cf0019 0x178400641d38982 0x776444800c83b3 0x320a1c1430019))) (q (q (w 0x235c00641df88aa 0x78e03c822683c3 0x320f5c8090019 0x2dcc00641ed92ea) (w 0x7d603c840283df 0x320fcc93b0019 0x16cc00641fb919a 0x8365a5800c840b)) (q (w 0x32109cbe90019 0x1e4320416f82de 0x866386800c842b 0x10ca022c0450019) (w 0x144006407980f2 0x876424800c80a3 0x32111c64b0019 0x8c400642258c8a)))) (q (q (q (w 0x436086800c844f 0x320dec1bd0019 0x1d400642298eca 0x8ae14b800c80eb) (w 0x32116cbab0019 0x5ec00640e381c6 0x8be205800c82f7 0x32118c4a10019)) (q (w 0x2c64006423391a2 0x36167800c846b 0x8de32e82870025 0x114211cc0bb02b9) (w 0xc54018423f81fe 0x90637080508063 0x6b45c885a108a1 0x26e40d182388487))) (q (q (w 0x9840fd41a38daa 0x61c092849b12c2 0x6920c3c08d03f2 0x42424d89dd024a) (w 0x90a11cc1ad038e 0x6b40d283590532 0x71c0cf80510d56 0x26e430288f08487)) (q (w 0x2ee2a880bb0162 0x8410683db00ad 0x3bc12888f10a42 0x1eec4ce80bb062e) (w 0x90c0928551159e 0x71c084823903f6 0x61c2ac86e1035a 0x267404f40578d56))))) (q (q (q (q (w 0x15cc3dd81a2813f 0x90c02b81fb024a 0x3dc0e381090472 0x1b840288187013e) (w 0x6b435588510ab2 0x2a1c2f84051894e 0x166a02bc1ad0bea 0x2205dc5730a96)) (q (w 0x126c42082050096 0x11140c5801281df 0x68e12981c0830f 0x7064738b7702dd) (w 0x90e5ee83a30425 0x138c09a85a908a1 0x143c27580590af2 0x194c2fc80970846))) (q (q (w 0x29fc5e9823d01ea 0xbf40e284790396 0x217c1d4822b0dba 0x19442d886110ca) (w 0x21541ab86ab0382 0x7e410e80510482 0x90c0d68223008a 0x48c548862e80b3)) (q (w 0x1b042af84510cba 0x1640d686bf1722 0x11442bd86d480cb 0x21b432e891d0106) (w 0x1cc2f8848705ba 0x1ec211819f0bea 0x6b403a81c70212 0x1b84355805900a2)))) (q (q (q (w 0x50c4ac845080eb 0x23428d818b03a2 0x154c02b409780a2 0x2ec0bd40578bea) (w 0x13ac085815c8213 0x3bc27788ad1372 0x126428785510af2 0x71c0d282988217)) (q (w 0x3ac1164135835a 0x15e0d6805681d7 0x50e0d680ff0bc9 0x3bc0eb81f315ed) (w 0x1a040bd80bb0ae6 0xea4036840e8177 0x218411e83410dba 0xa402c80750332))) (q (q (w 0x25c0d6810b0846 0x154407587bb10be 0x1aac24d81fb00a2 0x17e43a583d280db) (w 0x138c18e85530efa 0x18c40728961017e 0x129c24e8051035a 0x103a03ac49b00b2)) (q (w 0x22643ba874b0ef2 0xfb43cc879d0f3e 0x3a41d48961055a 0x1b6c370816310c2) (w 0xbcc03a8b910d8e 0x15c11582170686 0x1eec42f806d10b6 0x21ac21180eb09f6))))))))))) (q (q (q (q (q (q (q (q (w 0x126c2a8810b03f6 0xa402c8051035a 0x1aac04b886508f2 0x197409a862e80db) (w 0x7ec1068145062a 0x71c11c81b3034e 0x4943558059035a 0x196370806480eb)) (q (w 0x3b444b80bf0b85 0x1b8c03288610dba 0x219402881ad1106 0x8ac09284a7093a) (w 0x1d442d82f30686 0x19602c809700da 0x1d6c15a890d0811 0x1e74063834f1132))) (q (q (w 0xcc407681c50f32 0x2432072c2f30686 0xad419c82630152 0x1b9c3ad8743081e) (w 0x1e643ce867b1132 0x217c1d482ad0e3e 0x1b8443080e50736 0x2ddc35f86c70db6)) (q (w 0x19443584230286 0x8ac10b834305e6 0x1b4092807510b6 0x25c4328029093a) (w 0x2ea02cc059094e 0x6b402c85190d56 0x7dc0ce405180a2 0x1abc0d6818b0842)))) (q (q (q (w 0xe001855a80b3 0x1c404181510301 0x1b618a81fa80cb 0x1d635586610345) (w 0x2bca041c0930141 0x24e0c983b50312 0x2e41e081a90da9 0x2cc0fd40978dc2)) (q (w 0x25c09980f30162 0x6b40ee822f00aa 0x1d40d086ab00a2 0x2a613f84508143) (w 0x2674012c1ef0049 0x28205cc6e10167 0x1b0a050c0b906aa 0x7444ce81ef0152))) (q (q (w 0x94404a81288153 0x240c0817f01b2 0x71c0d6884102ae 0x69c2338154812b) (w 0x2205dc051035a 0x1abc477823100da 0x2ea036c1ad03ba 0x20447b40e58d6e)) (q (w 0x8340a9811f03b2 0x39436381250722 0x6b40e383550772 0x1b1a040c39500a2) (w 0x127c0fd40bb8176 0x228419240e58d5e 0x6cc0d3820907da 0x22bc22d40eb838e))))) (q (q (q (q (w 0x8241f6853b027e 0x6b40d9812d0d8e 0x9fc04a806481db 0x156407880ed024a) (w 0x1b405c886b10c2 0x6b410e807503ba 0x14448a86ab10d2 0x11ea032c39b03a2)) (q (w 0x2560d686c7046e 0x24ac1bb831302b1 0x1b84430871f074e 0x9fc0ab86c30db6) (w 0x25409280ff0446 0x6b41cd806510b6 0x62c02889150d56 0x286050886080cb))) (q (q (w 0x123c27a88510e82 0x1514036886b0552 0x1b6028886900ca 0x21ac104896f03fd) (w 0x36c48a8059033a 0xd0c028886900ca 0x154a02cc06d10b6 0x21ac09b8185093e)) (q (w 0x16409282231166 0x194036885b0686 0x10a4355805110d2 0x1e7436e887480b3) (w 0xafc12640659102 0x1e7c44c874b081e 0x207c43a809d0f32 0x431886dd0eaa)))) (q (q (q (w 0x2bfc1048211033a 0xea4032813f1422 0x157405c88610682 0x24544348259043a) (w 0x217c214802900a2 0xea4032400180b2 0x26741d1831f10c2 0x67404a820906f6)) (q (w 0x217c0c58051122a 0x442d834300b2 0x108424f805680cb 0x1b8405440578316) (w 0xea436e837e80db 0x22043ce806d10c2 0xd0c032822312e6 0x14448a800110b6))) (q (q (w 0x2142000c05910be 0x13d4281886b045e 0x22032c05110d2 0xb407288ef016e) (w 0x282016c1ad03ba 0xb42a7818f0682 0x245403280eb024a 0x14443480db0a8a)) (q (w 0x16442f8001070a 0x15c32e8450805b 0x216c1a1854f103a 0x74402c8001005a) (w 0x1aac02881ad0316 0x34c073817c8003 0x15640b6815301e2 0x55c42080b9041a)))))) (q (q (q (q (q (w 0xe6c05d812504fe 0x43558051035a 0xbea016c075038e 0x218436d83410752) (w 0x55410480b9120e 0x24540d681b3034e 0x71c10e800100a2 0x196a02cc02d10be)) (q (w 0x8440a58829032a 0x284457f84490ce6 0x1b9c25a874b027e 0x1e643cd879f1132) (w 0xea436e82f710ea 0x18c405c88610682 0xb442f855d00b2 0x11e4028891510d2))) (q (q (w 0xb610e800110ca 0x5240c7808110c1 0x12b43ee878103e2 0x2104106816d07da) (w 0x3ac09286ab035a 0x140410e838f01b6 0xb42a2800110ca 0x1660288869122a)) (q (w 0x247451c8085039d 0x1a243c286e7074e 0x272419a87770042 0x36c2a282c10a9e) (w 0x217c1c7805110d2 0x2474039886c80cb 0x87407280210006 0x8240a940038dc2)))) (q (q (q (w 0x147c04b82d5003a 0x63c0d0800310d6 0x6b43708065067e 0x1d40e382590d56) (w 0x3ac0628487024a 0x140410e838f01b6 0x2454016854510ca 0x164000805110d2)) (q (w 0xc01e88608007 0x144434821d005a 0x761cd80248007 0x98c58880350511) (w 0x1bf43b5879d14da 0x1df444083af0762 0x4bc45282170e3e 0x21842ac801f05fa))) (q (q (w 0xd7400e86db0dc2 0x2c82012c60f0686 0x1f5410d8a3901ba 0x14ec44c833514e6) (w 0x84c3cc879b100a 0x1c7c1e8825b0746 0x7c17e83a90dba 0x9442f80b910c2)) (q (w 0x21942808029122a 0xd0c000805110d2 0x1632012c00310b6 0x98c4868193036a) (w 0x1f543c287590ff6 0xbcc1c789f31272 0xdc4308241042e 0x183c012854501b6))))) (q (q (q (q (w 0x11e4001885b0686 0x245400088650a02 0x2962000c05110d2 0x3ca001c6e507fe) (w 0xe3c0f84025815a 0xf606c811e805b 0x1b54091857308a1 0x10e202cc6810d56)) (q (w 0x14e0ee807300a6 0x242518c1503f5 0x15cc36183db008e 0x55407f84510a9a) (w 0x247447b8053007a 0x67c4bc80590782 0x1440d681c700ea 0xc12086810d56))) (q (q (w 0x11e062897a807b 0x38a029c3ff0b55 0x4e32e801303fa 0x15cc2cd86ed0da1) (w 0x19634086ab0a9a 0x50c0c385ed0025 0xeec2cd406d8d02 0x15cc3f440758ae6)) (q (w 0x494443806515ee 0x1afc430805900fa 0x1441ff800300a6 0x14e0008681008e) (w 0x15cc02b802f0da9 0x3dc3bb84511132 0x90401e802d00da 0x21a44288559031e)))) (q (q (q (w 0x1a0402386ab00a2 0x872017c0530002 0x4c06c80e3041e 0x1144360819d0cba) (w 0x147405e8065024a 0x434080470316 0x25cc30788ea8027 0x216c42f834305e6)) (q (w 0x14448a803d077a 0x18c436a801310ca 0x11cc32986bf0446 0x1b4433089e30b3a) (w 0x15342b9802f0d56 0x17d201ec0010d02 0xcdc338823d0bf6 0x1ddc3be88990e96))) (q (q (w 0x218417b83410292 0x278c2ce8473007a 0xe9c32986610846 0x1b4428986310446) (w 0x15cc03286bf0daa 0x14443481ad0a9a 0x14c00086810d56 0xf601780130052)) (q (w 0x11440aa81c700d9 0xbc009803d024a 0x1a040238051035a 0x17044f340018002) (w 0x1b0c2a681248027 0x193c041402f8d82 0x6f201ec227010e 0x352028c0e102f2))))))) (q (q (q (q (q (q (w 0x17c03080670f1e 0x14e24880cf095a 0x9202bc36710a1 0xd5402a89ad001a) (w 0x138c51d400d810e 0x53c130811c804b 0x4ec11486ad16ee 0x1b5202cc08d0932)) (q (w 0x13540f585670d1e 0x19fc1d3823b10b6 0x7243988209042e 0x4041e780fb078e) (w 0x3341c78029037e 0x214402c886b09fa 0x16605c82410dc2 0x3f438087db00a5))) (q (q (w 0x1dfc3fd89c91382 0xd9c06183350356 0x6fc0668915031e 0x15144288503071e) (w 0x10a4263800110d2 0xaa405c80590482 0x16442888690a8a 0x8fc53840538172)) (q (w 0x166372804703da 0x15d412f893f1239 0xdf443586e50a22 0x2454214818f0186) (w 0x34402c886910a2 0xbc1ca885f0006 0x14e00080530dca 0x1f9c000844f0115)))) (q (q (q (w 0x2c5c36940658a6a 0xbd443983a7017e 0x1d643298899096a 0xd0c20483690eae) (w 0x27c42d822b048a 0x129c04681d30a36 0x412086e100a6 0x9d416e86d280cf)) (q (w 0x1ab402d88cf0032 0x1541aa80870dc2 0x4e436b406d8002 0x1405280f310ae) (w 0x95c11a81d5000e 0x9cc47b8307123a 0xb5410486570e4e 0x1ec1c7806d10d6))) (q (q (w 0x14c043835500aa 0x19c43482410dc2 0x30c05940558002 0x904033805510b6) (w 0x9202ac0010dc2 0x4941128045029a 0x96046851b12b2 0x147402c800d0005)) (q (w 0x4029805503d2 0x34061885a801b 0x15402c800301a2 0x9c079400d8002) (w 0x6dc46c8408804f 0x14e20e8078808b 0x156356857d0db1 0x1b541f485670c7d))))) (q (q (q (q (w 0x16637086ad00b6 0x215c226844f086d 0x19e2b386d1074a 0xe22036c20104d9) (w 0x1c1c38586ff020a 0x28fc48e407b807e 0x88445b407d874e 0x1b0c03281248103)) (q (w 0x1b841ca83bd06b2 0x20e08d800080cb 0x1bbc19682111429 0xcc44c80af1252) (w 0x26f43bb80f90072 0x63c42880570356 0x49448440398002 0x13c42b385790b1a))) (q (q (w 0x1ce440085df01ea 0xd9202bc6ad037e 0xbe415080af060a 0xa8c36986530ce2) (w 0xc74110821100ee 0x1e243c988390efe 0x19ec48a849900ae 0x20c43586ad0072)) (q (w 0x6fc0c7806510be 0x90405c836f071e 0xf244288a850dc2 0x219423c8603084a) (w 0x2a7201cc001001a 0x15e00083b30cb2 0x83404d80b109b9 0x1f451c823d04da)))) (q (q (q (w 0x24740278019074e 0x6600080cb10b6 0x2fc434850f0b99 0x1e1425a8321005a) (w 0x1ab442d891d0032 0xb45bb88688033 0x49432f87810d7e 0x16401081a1100a)) (q (w 0x16c00c83e90da6 0x90400688650d5a 0x32c42d86e10166 0x92c166883a8107) (w 0xb9c13d8659128e 0x1c1c38586ff1502 0x21f452b81b5007e 0x275400881f50a8e))) (q (q (w 0x1d343b88afd118a 0x180c20e80c108f2 0x242c52b408b8002 0x1bbc37c808d9292) (w 0xc7c06b80c70422 0x1dfc04989470642 0xa404587891072 0x25600084790c06)) (q (w 0x25840a7845308a1 0x35c10483ed03ea 0xc8418f88c5017e 0x8ec3c0877513aa) (w 0x2543fc88050ffa 0x21ac253841d0182 0x180c01480830a9e 0xe4089800d10ca)))))) (q (q (q (q (q (w 0x19442f82410aba 0x20e00086e10166 0x834004812700d9 0x13b4464801907d2) (w 0x21ac02586ad00b6 0x140427d886916ae 0x2194212808309e6 0x904032855d001a)) (q (w 0x32c42d86e10166 0x264a00cc0010072 0x12ec09380e30cbe 0x57c136820316ee) (w 0x494100869b0d7e 0x15e410680090466 0x23245e6804b09da 0x2d5c356805b0a1e))) (q (q (w 0x1b84006842510d6 0x2600080cb10b6 0x12e29f854711a5 0x420e86fb02ea) (w 0x138c06c826c80db 0x247403e88f7009e 0x1b42b386d70782 0x21fc2f38653047a)) (q (w 0x1e2440d80930bc6 0x216c08984790116 0xa420e80c10196 0x400688650c06) (w 0x1b5c007894c80db 0x15ac19686530022 0x179c57e88c50ace 0x1dd426984d70bc6)))) (q (q (q (w 0x1ff444c823b1026 0x180c014806d0ff2 0x34432841d08f2 0xe8400484fb0002) (w 0x6433e867f122a 0x90401c800d10ca 0x1b84059806510be 0x260048868801f)) (q (w 0x1642c583bf00cd 0x435686e108f2 0x1bac1b686768033 0x88410882a30dde) (w 0x1d2c45b80c9135e 0x1ffc37387811116 0x643fc88050ff6 0x129c12084790c06))) (q (q (w 0x140400080db0a8a 0x219443580090742 0x2cc032885f001a 0xe4065885b0dc2) (w 0xca431e80228033 0x178c2f4866d0d0e 0x20e43c9881b0182 0x6d446940598002)) (q (w 0x162c579853f0a8e 0x16432986d70ace 0x11e441c89470182 0x65a02cc0010c06) (w 0x1cc0514067820a 0x162c5868453090e 0x79408b80670096 0xf0448e88f7009e))))) (q (q (q (q (w 0x251c0468059074e 0x11e4006808b1072 0x30427d86e10226 0x41208603083a) (w 0x18f44a4807a8097 0x23144a3801103ea 0x1dd43a589d515fa 0x1fe43fe87ff0476)) (q (w 0x44c23c88690096 0x32c42d86e10166 0x180c20e80c109f6 0x217c120800d10ca) (w 0x162025c00100ca 0x1d2c3fe891d011a 0x1f643eb87db011e 0x12c25381ff0a3e))) (q (q (w 0x6426384fb083a 0x21943018029001e 0x217c1208039001a 0x216c37080b300ca) (w 0x6bc4c5400f8002 0x9b200cc3e90daa 0x220445b8209043e 0xfbc05a83610f22)) (q (w 0x12bc256848d07ee 0x151406489af1482 0x12e000850101b6 0x1407a80f314c1) (w 0x8f412b833d000e 0x1e0445b820904da 0x12c3e987dd1132 0xe9c48e83bf009e)))) (q (q (q (w 0x406d84a70052 0x1740a082d2800b 0x290422982210422 0x22dc0b58167135e) (w 0x1e043a2888b086a 0x1fec35f82bd0dce 0x6bc0d087f9100a 0x841f48019024a)) (q (w 0x151406d8501000a 0x1ab402d84a70742 0x219423c886b0012 0x1942ae885f001a) (w 0x216c37080b30482 0x11a2002c0390196 0x19fc18f83210422 0x1efc11d878111fa))) (q (q (w 0x1f143d580790f6a 0x13ec29f85470b06 0x1e1a003c001083a 0x9ec32c824b0e46) (w 0x19c37c894d05ce 0x401f870b1502 0x99c0d083e08013 0x4540b284c30cbe)) (q (w 0x1a3c348812508a2 0x2fc36a86d712c2 0x70c2c6816b0ace 0x7d422980610012) (w 0x23144ea801107da 0x1c043a6877115fa 0x1b84059811308f2 0x30427d80cb10b6)))))))) (q (q (q (q (q (q (q (w 0x344328603083a 0x21a4032885f0482 0x19c4a640198002 0x19c2010c0011502) (w 0x1b5c23486530c7a 0x70c2c685670ad2 0x1bbc375836d0042 0xc7c06b80c70422)) (q (w 0x401480c10642 0x5c0048b0a8043 0x23f43f181c30fca 0x194c36b85670b1a) (w 0x8433e867f0bc6 0x206c3c988390efe 0x11e400380190f12 0x13ec37080b30226))) (q (q (w 0x180c014841d0182 0x217c120800d10ca 0x2da200cc00100ca 0x204c26984d90d16) (w 0x1e43da80218476 0x151c2c187c50f56 0x420e84fb0a7e 0x1c9441786708097)) (q (w 0xb9c13d86590496 0x18f454080670dfe 0xfc0fa87070e16 0x2bf446289d50022) (w 0x13ec23c874d0ee2 0x4301841d0182 0x16e06b808080b3 0x92c124832b0ad9)))) (q (q (q (w 0x1b6000823b0322 0x2bf403c8a8f007d 0x11e4301806d0f6a 0x1b6000841d09f6) (w 0x19ec33e87210045 0x1074060806d00b6 0x1dfc3c9881b0c06 0x8e000802900b2)) (q (w 0x417386590ce1 0x180c14a8aa880db 0x1bba03cc001083a 0xaac2b3821102e2) (w 0x1e432986670dae 0xfc57e87b50476 0xa437f86f90e0e 0xed4033403f8002))) (q (q (w 0x253406b8afa80cf 0x21402c87890efe 0x107403383a7123a 0x1ee000802909f6) (w 0x2fc0a7896108a1 0x18f4155816b0412 0xbe402e81c308a6 0xfb400b800903ea)) (q (w 0x1dd44ea8afd118a 0x8ec3c087450ede 0x643fc88050ffa 0x44c23c800700f6) (w 0x30427d86e10166 0x21943018029083a 0x19442f8241001a 0x1a2003c00110d2))))) (q (q (q (q (w 0x431e88c50eea 0x28c08b80728013 0x247447b804f03ca 0x241f9803f0782) (w 0x18431e848700da 0x206c41c876d08a6 0x44c00680590046 0x30402584fb00ce)) (q (w 0xa43018479083a 0x1d9c33840098002 0xc640fa863d0556 0x2440b588c50022) (w 0x11e430187010e9a 0x40e1805d05f2 0x18f402d80428023 0x19f434385ad0652))) (q (q (w 0x1dfc2f185e90ce2 0x4440d87931072 0x159c2b486d70ca6 0xa420e80c108f2) (w 0x4600082f90c06 0x442c680210ff1 0x2404281c3123a 0x11e443480070096)) (q (w 0x32c42d86e10166 0xa420e80c109f6 0x90400688650c06 0x1e000806510be) (w 0x204c48e846d00f1 0x147c3e98567011e 0x129c45981ff082e 0x131c27d841d000e)))) (q (q (q (w 0x219442d800f000a 0x157401c8029001a 0x1b8405980650482 0x91402240058002) (w 0x4464834301ea 0x180c21286ad0186 0x90401c800d10ca 0x400286e10166)) (q (w 0x1d5c1058062800f 0x10241ea80350076 0xd0c1228a0f00ae 0x420e82170c06) (w 0x14003886b09f6 0x11e4120806510be 0x53a002c00d10ca 0xe9427680270b3e))) (q (q (w 0x1ab4289899308c2 0x11c21285630aea 0x146408440078002 0x136411d86f28013) (w 0x884019805f07e6 0x149437587cb0ade 0x217c09280ab0182 0x1c5c3fb806514e2)) (q (w 0x2bb40d881bb0dee 0x92c1248241071e 0x21ac20e84ff1536 0x1421285630112) (w 0x3443286030052 0x214405c80cd031e 0x88400d400f8002 0x2264435825f00ee)))))) (q (q (q (q (q (w 0xe3c3bb877f06d6 0x3c4348241005a 0x21940c780b9019a 0x214400286e5001a) (w 0x4c572400f8002 0x7a437280088023 0x118c1df80068027 0x342ba851304be)) (q (w 0x32c42d81e90dca 0x90400180130186 0x1e000800f000a 0x152411d82c70021) (w 0x7c44e487770a82 0x6624780db0052 0x2143c0805b00c5 0x179c48e87dd0b5a))) (q (q (w 0xcac2b386d71412 0x26fc3298659020a 0x8ec409807913ce 0x6424780db0dca) (w 0x13dc30180290182 0x6e000838f083a 0x40c00887150fc1 0x1bc448988850fe6)) (q (w 0x256c22c82110a82 0x1ddc3e9832500b6 0x19442f80c10036 0x21ac20e848f09ee) (w 0x21a448a80db000e 0x180c120838f0026 0x3443280050006 0xe000800f0052)))) (q (q (q (w 0x16000844f09c1 0x1562003c00310c1 0x29c06f400d8006 0x46089800c801f) (w 0x14a007c00f0641 0x5ca009c00108f2 0x78a00dc00d0a36 0xc7c1908015018e)) (q (w 0x72c3cd8249096a 0x71400f83a914aa 0xc2c03740158002 0x157c09581df12d6) (w 0x90c0b7839916ee 0x19b2010c2270446 0x151c0b086550c42 0x1d2c4008361009a))) (q (q (w 0x1e8433d82490dce 0x540e587990f3e 0x8442f83a914aa 0x129c42d8341158e) (w 0x90c0e286dd003e 0x219423c860310c2 0xc0068001004a 0x117429f82148043)) (q (w 0x18a44af804d0caa 0x1e7c3d0874b1002 0x180c01086df05fa 0x90c01281c510ca) (w 0x340008861094e 0x3c18f40218006 0x1e643cd823b096a 0x492007c0110052))))) (q (q (q (q (w 0xe6c363817f02ae 0xf641d481af10be 0x218417b801f10ea 0x8e001800d01d2) (w 0x135c00b863d02d1 0xb5c462895f0bce 0x1d2c33e867f13aa 0x8ec40984b50eea)) (q (w 0x1e6c3ce879f001e 0xa41a080230f32 0x8417b86dd003e 0x21ac20e84fb10c2) (w 0x6c43286030dc6 0x42538bdf01d2 0x812007c003001a 0x21ac5ab85ef0d5a))) (q (q (w 0x4a00bc00d094e 0x58c3d5801709f6 0x14ec29f86c70f8a 0x13432a86310c7a) (w 0x1d2c400867512be 0x1e743cf87a10eea 0x2194137860308f2 0x129c42d81d30682)) (q (w 0x71401082f70dba 0x40018861001e 0x1d6c48c4013801a 0x4c36f82170f3a) (w 0x44308021001e 0x79c0f0400f8006 0x1a040bd80090ae6 0x126c006800f0aae)))) (q (q (q (w 0x3c340817b008e 0x462007c8690013 0x48403840138af2 0x5fc0c181db0916) (w 0x8c40184017801a 0x4c405280d90056 0x6e3568099010e 0x2010c00306ad)) (q (w 0x36c00740238c3a 0x460088106804b 0x2013c6030001 0x1094000402b883a) (w 0xc6259800e805b 0x3a019c13d0019 0x24209403589ee 0xee024800c8073))) (q (q (w 0x3a01fc501001d 0x924000404389ea 0x1261258000808b 0x3a025c48f001d) (w 0x14f4007404d8926 0x14e2a1800e809f 0x202bc0091229 0x1ee4000405992d2)) (q (w 0xc443405b801e 0x17e544800e80bb 0x3a030c19b0019 0x2c7400040658f2e) (w 0x2aac0074067801e 0x1b63ea800e80d3 0x3a037c6cf001d 0xb5c00040719422))))))) (q (q (q (q (q (q (w 0x1de315800080e7 0x203cc6630001 0x1474006407b884e 0x20645f800080fb) (w 0x3a041c0090a3d 0x144c00640858292 0x22e19d80008113 0x3a004c00901a5)) (q (w 0x2b1c000408d95fe 0x2464f1800c811f 0x3a000c8c50001 0xdc007409395c6) (w 0x256224800e806f 0x32001c00302c5 0x116c007409795ee 0x106020800c8137))) (q (q (w 0x3204ec0e10019 0x144006409f81e2 0x3e00c800e801b 0x10403080550105) (w 0xec181826900ee 0x2401c82bb0572 0x434006810f010e 0xe8c109847b0756)) (q (w 0x27ea004c2270446 0xe644e6896b0f76 0x217c1d3803d0222 0x54171806f10ca) (w 0x2404981c5006e 0xd0402b8259044e 0x2600382230dba 0x27c0bb828d0571)))) (q (q (q (w 0x8c21d843d0066 0x11ec006810f029e 0x24c10483a30426 0x216c01082fd0116) (w 0xd0402b82230012 0x55c0094009800e 0x361cd86c7024a 0x3423d86b70035)) (q (w 0x1acc05a40138736 0x16441b1835f08ee 0x1940088193031a 0x1bac0a5872d1562) (w 0x23402280490dea 0x2004207833900e2 0x1e8444c86e7096a 0xea443a87990f36))) (q (q (w 0x24c36e801f0052 0x1c1a0800905ee 0x217c009801c802b 0x20442d84c7002a) (w 0x2417b809300ae 0x2622009c0070682 0xc8418988811256 0x55c00b80bf013a)) (q (w 0x7c3638125018a 0x15c040885b0dba 0x24c1cd801300f6 0x1c1a0800905ee) (w 0x26c457813e802f 0x4c405283ed0412 0x14ec23d86b70132 0xbdc049801d002e))))) (q (q (q (q (w 0x20442d80870682 0x4c43580570012 0x19410d4017800e 0x124031814b0dea) (w 0xce4038808d008a 0x1b9c25a8801081e 0x1e643cd87a11132 0x5c42f83a910ea)) (q (w 0xa4009886b0086 0xbdc04986dd003e 0x4e00383410012 0x240402f804500d1) (w 0x1ddc3bf88990fb6 0x1be439780950022 0x6e40e68ab10e36 0x11ec03687030c3e))) (q (q (w 0x15c263800d0a76 0xfc00482f70126 0x4c4328027011e 0x1c00f86dd0682) (w 0x1e8c03982e4801b 0x257c417883b1026 0x13c02986c70c62 0x1b7400f80290a76)) (q (w 0xbdc049839b004e 0x21ac01583410012 0x1c0098865001a 0x1be403380948023) (w 0x1c0c37d81cd0ad2 0xac497801100da 0xa4006886b0096 0xfc23c800905ee)))) (q (q (q (w 0x4c4328027011e 0x1c00f86dd0682 0x1c402d8000801b 0x204c25a877513aa) (w 0x1e643cd879d0476 0xea400a88750056 0x219401f800d10be 0xa436e80090026)) (q (w 0x60038341003e 0x1a24026800b0e09 0xfb404380310072 0x114024810d028e) (w 0x187c02c840f10b6 0x226437387db0132 0x1dfc29d89970752 0x21435f885f0eee))) (q (q (w 0x81c1118219004a 0xd0400f802900ae 0x1c0008681008e 0x1ef4106824e8013) (w 0x14e40ee809102b6 0x15cc34786910b36 0x1a0435f8125000a 0x1ac34d400580fa)) (q (w 0xc418a848d0096 0x4c405283ed041a 0x14ec4cb86bd0132 0x216c0178087000a) (w 0x9402b80090102 0x74042877f0fb6 0x1600380010d02 0xd40158073001d)))))) (q (q (w 0x204c1a0801f0052 0x1a0400e80850eee 0x1443280270002 0xabc12f400b800e) (w 0x2c43580890aea 0x740128005005a 0x1a041a0801f00ae 0x1b5a002c0070002)) (q (w 0x122403f805d00f2 0x15cc03a859d00fa 0xffc35f812501fe 0x240028003012e) (w 0x4340802f008e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2485729 : (runProg 6 (evenMask 217) (s2485729,get4 s2485729 0) p2485729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h56 h60 h63 h90 h91 h122 h124 h125 h126
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2485729 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3762,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u65 Z853 65),(R Z1735 u33 33),Z2651⟩,⟨(R u71 Z330 71),Z1032,Z2050,(R u57 Z2919 57)⟩,⟨(R u27 Z503 27),(R u56 Z1202 56),Z2234,Z3337⟩,⟨Z702,Z1503,Z2435,Z3570⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3801,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u26 Z881 26),Z1799,(R u37 Z2710 37)⟩,⟨(R u71 Z370 71),Z1077,(R u121 Z2106 121),(R u57 (R u26 Z2956 26) 57)⟩,⟨Z570,(R u26 (R Z1311 u25 25) 26),(R Z2274 u124 124),Z3397⟩,⟨(R u71 Z742 71),(R u126 Z1542 126),Z2487,Z3618⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3854,(R Z163 u3 3),(R Z163 u3 3)⟩,Z921,Z1868,(R Z2778 u62 62)⟩,⟨Z441,(R u7 Z1137 7),(R Z2167 u122 122),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨Z602,(R u27 (R u26 Z1395 26) 27),Z2336,Z3452⟩,⟨Z772,(R u127 Z1589 127),Z2557,Z3661⟩⟩,⟨⟨⟨Z267,(R (R Z4076 u60 60) u124 124),Z267,Z267⟩,Z994,(R u101 Z1932 101),(R u127 Z2850 127)⟩,⟨Z467,Z1177,Z2203,(R u127 (R u126 Z3294 126) 127)⟩,⟨(R Z651 u69 69),(R Z1469 u25 25),(R u126 Z2374 126),Z3515⟩,⟨Z798,Z1653,Z2613,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3776,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z864,Z1753,(R u56 Z2659 56)⟩,⟨(R u7 Z336 7),(R Z1049 u5 5),(R (R Z2060 u103 103) u120 120),(R u57 Z2924 57)⟩,⟨Z523,Z1219,(R Z2247 u60 60),Z3352⟩,⟨(R u7 Z710 7),(R u26 Z1511 26),Z2453,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,Z891,Z1818,(R u101 Z2736 101)⟩,⟨(R u1 Z398 1),Z1100,Z2135,(R u57 (R u27 Z3015 27) 57)⟩,⟨Z586,(R u27 Z1346 27),(R u37 Z2290 37),Z3410⟩,⟨(R u71 Z749 71),(R u27 Z1554 27),(R u57 Z2497 57),Z3633⟩⟩,⟨⟨⟨Z181,Z3870,Z181,Z181⟩,(R u27 Z932 27),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u126 Z2796 126)⟩,⟨Z447,(R u7 Z1148 7),Z2177,(R u127 Z3245 127)⟩,⟨Z615,(R u27 Z1400 27),Z2347,Z3469⟩,⟨Z776,Z1606,Z2564,Z3668⟩⟩,⟨⟨⟨Z287,(R (R Z4137 u60 60) u124 124),Z287,Z287⟩,Z1014,(R u101 Z1937 101),(R u56 Z2869 56)⟩,⟨Z479,Z1187,Z2218,Z3318⟩,⟨Z677,Z1475,Z2383,Z3530⟩,⟨Z803,Z1657,Z2619,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3783,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z869 26),(R Z1759 u97 97),(R Z2671 u60 60)⟩,⟨Z360,Z1056,(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨(R (R Z545 u67 67) u91 91),(R Z1231 u120 120),Z2254,Z3373⟩,⟨(R u7 Z722 7),Z1528,Z2459,Z3593⟩⟩,⟨⟨⟨Z155,Z3827,Z155,Z155⟩,Z903,Z1839,Z2753⟩,⟨(R u65 Z421 65),Z1112,Z2141,(R u57 Z3123 57)⟩,⟨Z592,(R u27 Z1360 27),Z2299,Z3432⟩,⟨Z759,(R u27 Z1559 27),(R u121 Z2519 121),Z3645⟩⟩,⟨⟨⟨Z185,(R (R Z3957 u60 60) u124 124),Z185,Z185⟩,Z947,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2802 u120 120)⟩,⟨(R u26 Z454 26),(R u71 Z1163 71),Z2189,(R u127 (R Z3258 u125 125) 127)⟩,⟨Z629,(R u26 Z1408 26),(R u126 Z2361 126),Z3500⟩,⟨Z785,Z1628,Z2571,Z3696⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z4155 u60 60) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1019,(R u101 Z1941 101),(R u56 Z2882 56)⟩,⟨(R Z490 u90 90),Z1194,Z2222,Z3324⟩,⟨Z684,Z1490,(R (R Z2408 u39 39) u63 63),Z3536⟩,⟨(R u1 Z814 1),Z1724,Z2641,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3789,(R u1 Z45 1),(R u1 Z45 1)⟩,Z877,(R Z1763 u97 97),Z2689⟩,⟨(R u71 Z365 71),(R Z1070 u69 69),(R u121 Z2093 121),(R u121 Z2944 121)⟩,⟨Z554,(R u26 Z1302 26),Z2262,Z3385⟩,⟨(R u71 Z733 71),(R u126 Z1535 126),Z2482,Z3614⟩⟩,⟨⟨⟨Z159,Z3831,Z159,Z159⟩,(R Z915 u90 90),Z1850,(R u56 Z2765 56)⟩,⟨(R u65 Z428 65),Z1127,Z2154,(R u126 Z3199 126)⟩,⟨Z596,(R u27 (R Z1364 u25 25) 27),(R Z2325 u125 125),Z3437⟩,⟨Z768,Z1581,(R u121 Z2532 121),Z3654⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3994,(R Z190 u67 67),(R Z190 u67 67)⟩,Z970,(R u37 Z1910 37),(R u56 Z2813 56)⟩,⟨Z458,(R u71 Z1171 71),Z2195,(R u127 (R Z3263 u125 125) 127)⟩,⟨Z641,(R (R (R Z1443 u90 90) u91 91) u124 124),Z2368,Z3509⟩,⟨Z794,Z1632,(R Z2591 u122 122),Z3712⟩⟩,⟨⟨(R u7 Z314 7),Z1023,(R u56 Z2028 56),(R u57 Z2914 57)⟩,⟨(R u27 Z496 27),(R u56 Z1198 56),Z2227,Z3329⟩,⟨Z696,(R Z1498 u125 125),(R u127 Z2420 127),Z3564⟩,⟨(R u65 Z845 65),Z1728,Z2646,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z854 65),(R Z1737 u33 33),(R u56 Z2653 56)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1036,Z2052,(R u57 Z2920 57)⟩,⟨(R u27 Z509 27),Z1209,Z2236,Z3339⟩,⟨Z703,(R u26 Z1505 26),Z2438,Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3805,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z882 26),(R (R (R Z1813 u67 67) u97 97) u103 103),Z2722⟩,⟨Z386,Z1083,(R u121 Z2109 121),Z2999⟩,⟨Z571,(R u26 (R Z1312 u25 25) 26),(R Z2275 u124 124),Z3401⟩,⟨(R u71 Z745 71),(R u126 Z1546 126),Z2488,Z3619⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3861,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u27 Z922 27),Z1869,(R u126 Z2784 126)⟩,⟨(R u26 Z443 26),(R u7 Z1139 7),(R Z2168 u122 122),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨Z605,(R u27 (R u26 Z1396 26) 27),Z2340,Z3456⟩,⟨Z773,(R u127 Z1594 127),Z2560,Z3663⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4108,(R Z269 u5 5),(R Z269 u5 5)⟩,Z996,(R u101 Z1933 101),(R (R Z2855 u103 103) u120 120)⟩,⟨Z470,Z1182,Z2205,(R u127 Z3300 127)⟩,⟨Z652,(R Z1470 u25 25),(R u126 Z2375 126),Z3519⟩,⟨Z800,Z1654,Z2615,Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,Z865,Z1754,(R u56 Z2660 56)⟩,⟨(R u7 Z339 7),Z1051,(R (R Z2061 u103 103) u120 120),(R u57 Z2926 57)⟩,⟨Z526,Z1220,Z2250,Z3353⟩,⟨(R u7 Z713 7),(R u26 Z1512 26),Z2456,Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,Z894,Z1822,(R u101 Z2742 101)⟩,⟨(R Z410 u25 25),Z1102,Z2138,(R u127 (R u121 Z3036 121) 127)⟩,⟨Z587,(R u27 Z1349 27),(R u37 Z2291 37),Z3412⟩,⟨(R u71 Z751 71),Z1555,(R u57 Z2499 57),Z3635⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,(R u27 Z935 27),(R u101 Z1891 101),(R u126 Z2797 126)⟩,⟨(R u26 Z450 26),(R u7 Z1149 7),Z2179,(R u127 Z3246 127)⟩,⟨(R Z621 u5 5),(R u27 Z1402 27),Z2356,Z3477⟩,⟨Z777,Z1608,Z2565,Z3670⟩⟩,⟨⟨⟨Z290,(R (R Z4144 u60 60) u124 124),Z290,Z290⟩,Z1015,(R u101 Z1938 101),(R u56 Z2875 56)⟩,⟨Z481,(R u56 Z1189 56),Z2219,Z3319⟩,⟨Z678,Z1476,Z2389,Z3531⟩,⟨Z804,Z1658,Z2624,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,Z871,(R Z1760 u97 97),Z2676⟩,⟨(R u71 Z362 71),Z1058,(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨Z546,(R u121 Z1279 121),Z2256,Z3375⟩,⟨(R u7 Z723 7),Z1529,Z2460,Z3595⟩⟩,⟨⟨⟨Z156,Z3828,Z156,Z156⟩,Z906,Z1843,(R u56 Z2754 56)⟩,⟨(R u65 Z422 65),Z1123,Z2142,(R u57 Z3124 57)⟩,⟨Z593,(R u27 Z1361 27),(R u101 Z2304 101),Z3433⟩,⟨Z761,(R u27 Z1564 27),(R u121 Z2523 121),Z3651⟩⟩,⟨⟨⟨Z186,(R (R Z3977 u60 60) u124 124),Z186,Z186⟩,Z950,Z1905,Z2806⟩,⟨Z455,(R u71 Z1165 71),Z2191,(R u127 (R Z3259 u125 125) 127)⟩,⟨Z631,Z1411,(R u126 Z2365 126),Z3501⟩,⟨Z787,Z1629,Z2579,Z3707⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z4159 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1020,Z2011,(R u56 Z2883 56)⟩,⟨(R Z491 u90 90),(R u56 Z1195 56),Z2223,Z3325⟩,⟨Z687,(R Z1495 u125 125),(R u127 Z2411 127),Z3540⟩,⟨(R u1 Z823 1),Z1725,Z2642,Z3754⟩⟩⟩,⟨⟨⟨⟨Z61,Z3791,Z61,Z61⟩,(R u26 Z878 26),Z1765,(R (R Z2694 u120 120) u124 124)⟩,⟨(R u71 Z366 71),(R Z1072 u69 69),(R u121 Z2096 121),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z564,(R u26 Z1305 26),Z2264,Z3386⟩,⟨(R u71 Z736 71),(R u126 Z1536 126),Z2484,Z3615⟩⟩,⟨⟨⟨Z160,Z3832,Z160,Z160⟩,(R Z916 u90 90),Z1858,(R u56 Z2766 56)⟩,⟨(R u65 Z430 65),Z1128,Z2161,(R u126 Z3200 126)⟩,⟨Z597,(R u27 (R Z1365 u25 25) 27),Z2329,Z3439⟩,⟨Z769,Z1582,(R Z2537 u97 97),Z3656⟩⟩,⟨⟨⟨Z247,(R (R Z3996 u60 60) u124 124),Z247,Z247⟩,Z971,(R u37 Z1912 37),(R (R Z2832 u39 39) u63 63)⟩,⟨(R u26 Z459 26),(R u71 Z1172 71),Z2196,Z3264⟩,⟨Z644,(R (R (R Z1444 u90 90) u91 91) u124 124),(R u126 Z2369 126),Z3510⟩,⟨Z795,Z1633,(R Z2592 u122 122),Z3713⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1025,Z2029,(R u57 Z2915 57)⟩,⟨Z497,Z1199,Z2228,Z3333⟩,⟨Z699,Z1500,(R u127 Z2424 127),Z3566⟩,⟨(R u65 Z847 65),Z1729,Z2647,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z856 65),Z1750,(R u56 Z2654 56)⟩,⟨Z334,Z1038,Z2055,(R u57 Z2921 57)⟩,⟨(R u27 Z512 27),Z1210,Z2238,Z3341⟩,⟨Z704,(R u26 Z1506 26),Z2439,Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u26 Z884 26),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2729 101)⟩,⟨Z387,Z1097,(R Z2112 u97 97),(R u57 Z3013 57)⟩,⟨Z572,(R u26 (R Z1313 u25 25) 26),Z2276,Z3403⟩,⟨(R u71 Z746 71),(R Z1547 u90 90),(R u57 Z2490 57),Z3620⟩⟩,⟨⟨⟨Z178,Z3866,Z178,Z178⟩,(R u27 Z926 27),(R u37 Z1876 37),Z2786⟩,⟨Z444,(R u7 Z1141 7),(R Z2169 u122 122),(R u126 (R Z3208 u125 125) 126)⟩,⟨Z606,(R u27 (R u26 Z1397 26) 27),Z2342,Z3458⟩,⟨Z774,(R u127 Z1595 127),Z2562,Z3665⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4111 u60 60) u124 124),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1002,(R u101 Z1934 101),(R u56 Z2861 56)⟩,⟨Z473,Z1184,Z2214,(R u126 Z3306 126)⟩,⟨Z667,(R Z1472 u25 25),Z2377,Z3524⟩,⟨Z801,Z1655,Z2616,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u26 Z866 26),Z1755,Z2663⟩,⟨(R u7 Z340 7),Z1053,Z2064,(R u57 (R Z2929 u25 25) 57)⟩,⟨(R (R Z540 u67 67) u91 91),Z1222,Z2251,Z3359⟩,⟨(R u7 Z716 7),Z1514,Z2457,Z3589⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,Z897,Z1828,(R u101 Z2745 101)⟩,⟨(R u65 Z415 65),Z1106,Z2139,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z588,(R u27 Z1358 27),(R u37 Z2294 37),Z3424⟩,⟨Z754,Z1556,(R u57 Z2503 57),Z3641⟩⟩,⟨⟨⟨Z183,Z3881,Z183,Z183⟩,(R Z940 u3 3),(R u101 Z1892 101),Z2798⟩,⟨(R u26 Z452 26),Z1151,Z2187,(R u127 Z3247 127)⟩,⟨(R Z625 u5 5),(R u26 Z1405 26),(R u126 Z2358 126),Z3479⟩,⟨Z778,Z1610,Z2566,Z3674⟩⟩,⟨⟨⟨Z291,(R (R Z4150 u60 60) u124 124),Z291,Z291⟩,Z1017,(R u101 Z1939 101),(R u56 Z2880 56)⟩,⟨Z484,(R u56 Z1191 56),Z2220,Z3321⟩,⟨Z681,Z1479,Z2395,Z3533⟩,⟨Z806,Z1712,Z2630,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z873 26),(R Z1761 u97 97),Z2677⟩,⟨(R u71 Z363 71),Z1060,(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨Z548,(R u121 Z1280 121),Z2258,Z3382⟩,⟨(R u7 Z725 7),(R u126 Z1530 126),Z2461,Z3610⟩⟩,⟨⟨⟨Z157,Z3829,Z157,Z157⟩,Z909,Z1844,(R u56 Z2757 56)⟩,⟨(R u65 Z424 65),Z1124,Z2143,(R (R Z3129 u62 62) u63 63)⟩,⟨Z594,(R u27 (R Z1362 u25 25) 27),(R u101 Z2311 101),Z3434⟩,⟨Z762,(R u27 Z1565 27),(R u121 Z2525 121),Z3652⟩⟩,⟨⟨⟨Z187,Z3984,Z187,Z187⟩,(R (R Z964 u67 67) u91 91),(R u37 Z1906 37),(R u56 Z2807 56)⟩,⟨(R u26 Z456 26),(R u71 Z1167 71),Z2193,(R u127 (R Z3260 u125 125) 127)⟩,⟨Z632,Z1437,Z2366,Z3505⟩,⟨Z790,Z1630,(R Z2588 u122 122),Z3708⟩⟩,⟨⟨(R u7 Z304 7),Z1021,Z2022,(R u56 Z2884 56)⟩,⟨Z493,Z1196,Z2224,Z3327⟩,⟨Z690,(R Z1496 u125 125),(R u127 Z2414 127),Z3543⟩,⟨(R Z833 u25 25),Z1726,Z2644,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u26 Z879 26),Z1773,(R (R Z2698 u120 120) u124 124)⟩,⟨(R u71 Z368 71),(R Z1075 u69 69),(R u121 Z2100 121),(R u57 Z2954 57)⟩,⟨Z567,(R u26 (R Z1309 u25 25) 26),Z2267,Z3388⟩,⟨(R u71 Z739 71),Z1540,Z2485,Z3616⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,Z917,Z1860,(R u56 Z2769 56)⟩,⟨Z436,Z1129,(R Z2164 u122 122),(R u126 Z3204 126)⟩,⟨Z598,(R u27 (R Z1367 u25 25) 27),Z2330,Z3443⟩,⟨Z770,(R u127 Z1583 127),Z2541,Z3658⟩⟩,⟨⟨⟨Z261,(R (R Z4014 u60 60) u124 124),Z261,Z261⟩,Z973,(R u37 Z1913 37),(R u127 Z2843 127)⟩,⟨(R u26 Z460 26),(R u71 Z1174 71),Z2200,(R u56 Z3284 56)⟩,⟨(R Z646 u69 69),Z1447,(R u126 Z2371 126),Z3512⟩,⟨Z796,Z1635,(R Z2593 u122 122),Z3715⟩⟩,⟨⟨(R u71 Z320 71),Z1028,(R u56 Z2031 56),(R u57 Z2916 57)⟩,⟨(R u27 Z499 27),(R u56 Z1200 56),Z2230,Z3335⟩,⟨Z700,(R u26 Z1501 26),(R u127 Z2427 127),Z3568⟩,⟨(R u65 Z849 65),Z1732,(R u56 Z2648 56),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,Z859,Z1752,Z2657⟩,⟨(R u7 Z335 7),(R Z1046 u5 5),(R (R Z2058 u103 103) u120 120),(R u57 Z2923 57)⟩,⟨(R Z515 u3 3),Z1213,Z2241,Z3351⟩,⟨Z705,Z1508,Z2443,Z3577⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,Z887,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2732 101)⟩,⟨(R u1 Z389 1),Z1098,Z2117,(R u57 (R u27 Z3014 27) 57)⟩,⟨Z577,(R u26 Z1314 26),(R u37 Z2278 37),Z3408⟩,⟨(R u71 Z748 71),Z1553,(R u57 Z2493 57),Z3632⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,(R u27 Z928 27),(R u37 Z1885 37),(R u126 Z2788 126)⟩,⟨(R u26 Z446 26),(R u7 Z1146 7),Z2170,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨Z609,(R u27 Z1399 27),Z2344,Z3463⟩,⟨Z775,(R Z1600 u91 91),Z2563,Z3666⟩⟩,⟨⟨⟨Z284,Z4134,Z284,Z284⟩,Z1009,(R u101 Z1936 101),(R u56 Z2868 56)⟩,⟨Z477,(R u56 Z1186 56),Z2217,Z3317⟩,⟨Z675,Z1474,Z2382,Z3528⟩,⟨Z802,Z1656,Z2618,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3782,(R u1 Z38 1),(R u1 Z38 1)⟩,Z868,Z1758,(R u56 Z2666 56)⟩,⟨(R u7 Z341 7),Z1054,(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨(R (R Z544 u67 67) u91 91),Z1225,Z2253,Z3372⟩,⟨(R u7 Z719 7),(R u26 Z1517 26),Z2458,Z3591⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,Z902,Z1831,(R Z2748 u125 125)⟩,⟨(R u65 Z418 65),Z1109,Z2140,(R u121 Z3039 121)⟩,⟨Z591,(R u27 Z1359 27),(R u37 Z2296 37),Z3427⟩,⟨Z758,(R u27 Z1558 27),(R u121 Z2516 121),Z3644⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,Z944,(R u101 Z1901 101),(R u126 Z2799 126)⟩,⟨Z453,(R u71 Z1161 71),Z2188,(R u127 Z3257 127)⟩,⟨Z628,(R u26 Z1406 26),Z2359,Z3488⟩,⟨Z780,Z1627,Z2567,Z3691⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4153,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1018,(R u101 Z1940 101),(R u56 Z2881 56)⟩,⟨(R Z487 u90 90),Z1193,Z2221,Z3322⟩,⟨Z682,Z1485,(R (R Z2406 u39 39) u63 63),Z3534⟩,⟨Z811,Z1723,Z2639,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3787,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z875 26),(R Z1762 u97 97),Z2683⟩,⟨(R u71 Z364 71),Z1064,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨Z551,(R (R Z1282 u90 90) u91 91),Z2260,Z3384⟩,⟨Z728,Z1534,Z2465,Z3613⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,(R Z912 u90 90),Z1845,Z2760⟩,⟨(R u65 Z427 65),Z1126,Z2147,(R u126 Z3198 126)⟩,⟨Z595,(R u27 (R Z1363 u25 25) 27),(R u101 Z2317 101),Z3436⟩,⟨Z764,(R Z1577 u63 63),(R u121 Z2529 121),Z3653⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3993,(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R Z969 u67 67) u91 91),(R u37 Z1908 37),(R u56 Z2810 56)⟩,⟨(R u26 Z457 26),(R u71 Z1169 71),Z2194,(R u127 (R Z3261 u125 125) 127)⟩,⟨Z635,(R (R (R Z1442 u90 90) u91 91) u124 124),(R u126 Z2367 126),Z3508⟩,⟨Z791,Z1631,(R Z2589 u122 122),Z3710⟩⟩,⟨⟨(R u7 Z305 7),Z1022,(R u56 Z2025 56),(R u56 Z2885 56)⟩,⟨Z494,(R u56 Z1197 56),Z2225,Z3328⟩,⟨Z693,(R Z1497 u125 125),(R u127 Z2418 127),Z3563⟩,⟨(R u65 Z840 65),Z1727,Z2645,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,Z880,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2700⟩,⟨(R u71 Z369 71),Z1076,(R u121 Z2102 121),(R u57 (R u26 Z2955 26) 57)⟩,⟨Z569,(R u26 (R Z1310 u25 25) 26),(R Z2270 u124 124),Z3390⟩,⟨(R u71 Z740 71),(R u126 Z1541 126),Z2486,Z3617⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3835,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u27 Z919 27),Z1867,Z2772⟩,⟨Z440,(R u7 Z1135 7),(R Z2166 u122 122),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨Z599,Z1394,Z2333,Z3445⟩,⟨Z771,(R u127 Z1588 127),Z2548,Z3660⟩⟩,⟨⟨⟨Z264,(R (R Z4062 u60 60) u124 124),Z264,Z264⟩,Z992,Z1931,(R u127 Z2847 127)⟩,⟨Z462,(R u71 Z1175 71),Z2201,(R u127 (R u126 Z3293 126) 127)⟩,⟨(R Z647 u69 69),(R Z1468 u25 25),(R u126 Z2372 126),Z3514⟩,⟨Z797,Z1638,Z2594,Z3716⟩⟩,⟨⟨(R u71 Z321 71),Z1030,(R Z2033 u39 39),(R u57 Z2917 57)⟩,⟨Z500,(R u56 Z1201 56),Z2232,Z3336⟩,⟨Z701,Z1502,(R Z2430 u103 103),Z3569⟩,⟨(R u65 Z851 65),(R Z1734 u33 33),Z2650,Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485729 ok2485729)
