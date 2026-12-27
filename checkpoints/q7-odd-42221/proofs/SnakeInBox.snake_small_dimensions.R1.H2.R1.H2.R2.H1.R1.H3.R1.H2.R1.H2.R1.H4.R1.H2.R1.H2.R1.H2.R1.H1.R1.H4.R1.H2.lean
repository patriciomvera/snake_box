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
private def s2485729 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3490145) (lf 141839281831940) (lf 141839281831940)) (lf 15235080355) (lf 11953940561512800755716) (lf 57731273498665)) (node (lf 1433759) (lf 58827831877675) (lf 114912724066449) (lf 1007735)) (node (lf 5838675991) (lf 4362477585) (lf 53332287332425) (lf 3514795)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 1843297) (lf 3522869))) (node (node (node (lf 13221568645) (lf 3359083) (lf 13221568645) (lf 13221568645)) (lf 3020201989) (lf 127008023060679) (lf 7315742763)) (node (lf 14027202705) (lf 26941055131685) (lf 14430134419) (lf 958549)) (node (lf 84628054252196339615170568) (lf 1387172460931514388) (lf 1008925627905540248) (lf 3490065)) (node (lf 10671579287) (lf 12953559197) (lf 9445746396616225063072) (lf 3506497))) (node (node (node (lf 9740205143287027277828) (lf 3252619) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 56627600613411) (lf 8560262138234951729288) (lf 13429720636300764741676)) (node (lf 15944596496403) (lf 4228259887) (lf 972894631594852500) (lf 17181802684)) (node (lf 32437673631771) (lf 532537) (lf 51133398294557) (lf 3391773)) (node (lf 35736342732817) (lf 12953575583) (lf 57731139018789) (lf 3162443))) (node (node (node (lf 42334217805837) (lf 1572928) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826474012186542088) (lf 14027432133) (lf 16040911023)) (node (lf 86321931657363) (lf 8781505959783715651750) (lf 122610110881943) (lf 2105537)) (node (lf 981886983952621714) (lf 11585104751533025091626) (lf 14832803997) (lf 3522857)) (node (lf 106113677893777) (lf 7121298999747529801888) (lf 61029808136231) (lf 3408215)))) (node (node (node (node (lf 10872832132) (lf 3391845) (lf 10872832132) (lf 10872832132)) (lf 1351717) (lf 117111478853765) (lf 7047258185)) (node (lf 2214731789) (lf 10994736881380318601250) (lf 114912656949392) (lf 1007699)) (node (lf 118207768879251) (lf 106114751766697) (lf 12691760790363645214744) (lf 3211529)) (node (lf 2214846487) (lf 4362575917) (lf 53332287299617) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (lf 95119098552483) (lf 1646665) (lf 15906726059)) (node (lf 1812127763) (lf 90673421238059478307651596) (lf 51132995510293) (lf 974935)) (node (lf 101715094446217) (lf 4228325415) (lf 8255168603) (lf 3522835)) (node (lf 14966579351) (lf 4362592315) (lf 6778806307) (lf 3195205))) (node (node (node (lf 92919001325701) (lf 3277179) (lf 92919001325701) (lf 92919001325701)) (lf 6912532515) (lf 181426532859980) (lf 15906676941)) (node (lf 46731190509587) (lf 7449468967) (lf 52232775720983) (lf 17248936159)) (node (lf 50031738740763) (lf 4362543129) (lf 51132995575837) (lf 3178785)) (node (lf 53328528744465) (lf 1581121) (lf 107598382910851810972958756) (lf 3293515))) (node (node (node (lf 95118293082253) (lf 1736788) (lf 95118293082253) (lf 95118293082253)) (lf 128105521225897) (lf 15906480325) (lf 7449747505)) (node (lf 117108525703317) (lf 35737416622121) (lf 8191327264458147414166) (lf 3187075)) (node (lf 85837127663780156267462668) (lf 105016045559979) (lf 53332690034775) (lf 3440941)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 108203214782563847118569510) (lf 3539287)))) (node (node (node (node (lf 4630585349) (lf 3539301) (lf 4630585349) (lf 4630585349)) (lf 3020202019) (lf 1026937276964864197) (lf 13282128667113555558440)) (node (lf 82209907429036952849055752) (lf 129204227498147) (lf 6107603027) (lf 2023635)) (node (lf 117658348609682) (lf 797232803100295312) (lf 123709622509769) (lf 3195149)) (node (lf 4228112407) (lf 106115557187757) (lf 106390194929471084095471648) (lf 3440955))) (node (node (node (lf 22541666164741) (lf 3408241) (lf 22541666164741) (lf 22541666164741)) (lf 125905692598437) (lf 99135754527527676485877828) (lf 1941613)) (node (lf 12013707411) (lf 130303739125901) (lf 102762974708232082422267924) (lf 8255266875)) (node (lf 119309428007049) (lf 7986470935) (lf 104576584825608357357961242) (lf 3375385)) (node (lf 18144022470681) (lf 4362592287) (lf 15772459235) (lf 3227975))) (node (node (node (lf 110511187435657) (lf 1245208) (lf 110511187435657) (lf 110511187435657)) (lf 127004935774371) (lf 15705260236) (lf 1067481769849749676)) (node (lf 1677893637) (lf 12819243183) (lf 65427317907479) (lf 140753999085790)) (node (lf 120407194837147) (lf 3825541145) (lf 14832853205) (lf 3211559)) (node (lf 88521357631641) (lf 96718788228421268288241712) (lf 128108474425509) (lf 3342673))) (node (node (node (lf 918828891648401540) (lf 1867876) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560081976655523119240) (lf 15906480269) (lf 13577299093589848621104)) (node (lf 954846693886673028) (lf 26941055115281) (lf 9076798001593970114710) (lf 3285391)) (node (lf 103914386186389) (lf 102816351084699) (lf 1576312102422495262) (lf 3359023)) (node (lf 2617548835) (lf 55530505183301) (lf 9076870068535266394310) (lf 3244383)))) (node (node (node (node (lf 4630814725) (lf 3457383) (lf 4630814725) (lf 4630814725)) (lf 55528357437477) (lf 1026937276964839556) (lf 128108474212521)) (node (lf 10805715081) (lf 837765199746654370) (lf 14430150867) (lf 1728691)) (node (lf 31337759301641) (lf 3825508373) (lf 123709622493337) (lf 3244303)) (node (lf 10805829787) (lf 12685107373) (lf 9445746397716005191888) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3506545) (lf 40133852274697) (lf 40133852274697)) (lf 1026915284114751620) (lf 128107132035271) (lf 7315693645)) (node (lf 14161207443) (lf 8707709974640019669132) (lf 121510599237829) (lf 17248919741)) (node (lf 7969822186296669536392) (lf 1396180759832100886) (lf 999920078253867162) (lf 3490073)) (node (lf 53330676293663) (lf 106115691405487) (lf 15772442787) (lf 3424585))) (node (node (node (lf 900812294115631236) (lf 126455112319016) (lf 900812294115631236) (lf 900812294115631236)) (lf 1384489) (lf 6241755205) (lf 7449927727)) (node (lf 46731190509573) (lf 16040452267) (lf 103367511432038939215052822) (lf 135255903944894)) (node (lf 120409073901723) (lf 12886417560) (lf 123709890928797) (lf 3408169)) (node (lf 123708011454623) (lf 96718788228420168508112928) (lf 1044961022799544484) (lf 3473749))) (node (node (lf 385055) (lf 1400875) (lf 6510223433) (lf 974965)) (node (lf 1677910035) (lf 3288702993) (lf 48934106603545) (lf 3375365)) (node (lf 121506572181645) (lf 846779546229620890) (lf 14967070935) (lf 3391797)) (node (lf 12013838499) (lf 55530236715013) (lf 9076870067985174806694) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (lf 12013887651) (lf 11953940565911115702276) (lf 7047274569)) (node (lf 11678236816) (lf 58827026554915) (lf 123709085556881) (lf 974947)) (node (lf 5838659603) (lf 97318524526761) (lf 53332287332377) (lf 3547567)) (node (lf 8117414155484147122316) (lf 4094124077) (lf 70925010329693) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3441003) (lf 11074117765) (lf 11074117765)) (lf 6778363941) (lf 14362935495) (lf 109412288176133265261609002)) (node (lf 7674638256168252833928) (lf 59926403964965) (lf 14698569875) (lf 2023543)) (node (lf 84628054252200188107210760) (lf 1387172460662915092) (lf 1008925627771322520) (lf 3358995)) (node (lf 12819095707) (lf 12684992669) (lf 1859683) (lf 3522881))) (node (node (node (lf 9740205152083120300036) (lf 3449251) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 3154452519) (lf 8560262142083443769480) (lf 15906726117)) (node (lf 1677893651) (lf 7449485359) (lf 990909030104334484) (lf 17181671612)) (node (lf 32437539397651) (lf 466985) (lf 53332555767885) (lf 3490077)) (node (lf 53328528777233) (lf 12819325103) (lf 59930162274341) (lf 3195211))) (node (node (node (lf 9887797112474236461060) (lf 125357748158536) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826477860678565896) (lf 14832771277) (lf 131407344877742)) (node (lf 117108257235091) (lf 1450033) (lf 119311441649815) (lf 17248821441)) (node (lf 1286173) (lf 11585104751533025091610) (lf 14832738461) (lf 3195179)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 108203214782563847118798918) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 24741763391523) (lf 125907571875973) (lf 7047258153)) (node (lf 2214731785) (lf 102816082665643) (lf 123159329734800) (lf 811091)) (node (lf 118208171548823) (lf 97318390276241) (lf 123709622509781) (lf 3227913)) (node (lf 4228128799) (lf 4362575901) (lf 106390194929471084095537232) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (lf 125905424130211) (lf 40136939708425) (lf 16040943787)) (node (lf 10109185061857406386195) (lf 90673421238059478307602444) (lf 102762974726248130400632900) (lf 2023655)) (node (lf 119307280490633) (lf 3825524759) (lf 6376087579) (lf 3178773)) (node (lf 14966841503) (lf 35738356244527) (lf 7181492323) (lf 3227973))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (lf 6912598055) (lf 1794253) (lf 15906676909)) (node (lf 5704425491) (lf 7449600047) (lf 48934106488855) (lf 17248936127)) (node (lf 10404368998033204142098) (lf 3825541145) (lf 123709890978005) (lf 3359011)) (node (lf 53330676293657) (lf 35738356260913) (lf 107598678058756990325784612) (lf 3342667))) (node (node (node (lf 95118293049477) (lf 1753174) (lf 95118293049477) (lf 95118293049477)) (lf 128104984289417) (lf 13758931085) (lf 7315529777)) (node (lf 117108257235077) (lf 3288719401) (lf 9076798002144061571222) (lf 3195139)) (node (lf 85837127663781805736230924) (lf 105016045559963) (lf 53332690001951) (lf 3457325)) (node (lf 123708011454609) (lf 9445602263833815416992) (lf 128108608643239) (lf 3342681)))) (node (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (lf 55528357404707) (lf 954875284611965060) (lf 128108608659657)) (node (lf 10805715085) (lf 129205167038635) (lf 5704933395) (lf 2023603)) (node (lf 1253401) (lf 12550824099) (lf 123709622509721) (lf 3244301)) (node (lf 6375596055) (lf 106115557187741) (lf 106390194929471083827036192) (lf 3506491))) (node (node (node (lf 40133852209157) (lf 3441009) (lf 40133852209157) (lf 40133852209157)) (lf 125905424130181) (lf 99135754527527676485877768) (lf 7315742821)) (node (lf 14161191059) (lf 6936768500368374268044) (lf 102762974726246480931749908) (lf 8255135803)) (node (lf 6789122479188201341064) (lf 7986274327) (lf 14967087323) (lf 3408153)) (node (lf 35736342749213) (lf 4228341807) (lf 15369789603) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 1277980) (lf 110512261177481) (lf 110512261177481)) (lf 127005338443943) (lf 1679437) (lf 1957999)) (node (lf 46730922074117) (lf 16040468655) (lf 103367511432038939215151174) (lf 140753999085758)) (node (lf 102814874558611) (lf 35737953443865) (lf 14832853149) (lf 3227943)) (node (lf 106113677910173) (lf 96718788228421268288241696) (lf 130307766132933) (lf 3375445))) (node (node (node (lf 918828892453707908) (lf 1884262) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118005452542083208) (lf 1712209) (lf 13577380159482921353264)) (node (lf 954848892909928580) (lf 3288703017) (lf 1777753) (lf 3293443)) (node (lf 121506572230797) (lf 855787295844221098) (lf 15101321435) (lf 3457327)) (node (lf 2886000675) (lf 42336097181701) (lf 9076870068535266394278) (lf 3277151)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506535) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751766533) (lf 1630279) (lf 128108541542600)) (node (lf 11879456905) (lf 1053937981860438178) (lf 14698586323) (lf 135255098540210)) (node (lf 48930482233353) (lf 4093943829) (lf 119311307448473) (lf 3260687)) (node (lf 10805829783) (lf 12685107357) (lf 9445746397716005191840) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3539313) (lf 40134926016521) (lf 40134926016521)) (lf 1026915284316102788) (lf 128107668906181) (lf 7315693613)) (node (lf 12013756563) (lf 8707709976289488437388) (lf 121510330671253) (lf 17248788669)) (node (lf 7969822190145161576584) (lf 1396180759429300246) (lf 1810525) (lf 3522841)) (node (lf 18143888220177) (lf 106115691405471) (lf 1053968771944571042) (lf 3457353))) (node (node (node (lf 1155085) (lf 1376296) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 5167947789) (lf 1648378493627318318)) (node (lf 5704491029) (lf 12819226791) (lf 103367511432038389123694614) (lf 2105473)) (node (lf 120409073868947) (lf 12416516248) (lf 15101305037) (lf 3424553)) (node (lf 88521223381137) (lf 106115691421881) (lf 1062975421309026468) (lf 3490133))) (node (node (lf 148437157003280) (lf 32438747504683) (lf 53331750363153) (lf 1007733)) (node (lf 47830433718291) (lf 35737416572945) (lf 53332287348809) (lf 3449251)) (node (lf 6936696433977169445004) (lf 1548349) (lf 14967070879) (lf 3424565)) (node (lf 15235063971) (lf 55531042086981) (lf 1908841) (lf 3408225))))) (node (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (lf 15235113123) (lf 125907840344261) (lf 7047274537)) (node (lf 1187857) (lf 58827831894059) (lf 123709085524113) (lf 974931)) (node (lf 5838725143) (lf 106114751783085) (lf 48933972287513) (lf 3383707)) (node (lf 8117414157133615890572) (lf 4094124061) (lf 53332690051105) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 6778298373) (lf 15436677319) (lf 16040960235)) (node (lf 1204243) (lf 90671650296583557193433100) (lf 981902380739747986) (lf 7986798679)) (node (lf 84628054252200188107194376) (lf 1387172460931350548) (lf 1794139) (lf 3391763)) (node (lf 14966579355) (lf 864795044787617948) (lf 6913040483) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (lf 6912548903) (lf 876621) (lf 130307900350637)) (node (lf 46730922074131) (lf 3154468903) (lf 990910679573102740) (lf 140753327849660)) (node (lf 50029725442067) (lf 466969) (lf 53332555767837) (lf 3522845)) (node (lf 53330676293661) (lf 12819325087) (lf 107598678076773038304280644) (lf 3244363))) (node (node (node (lf 9887797121270329483268) (lf 1638472) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121824393) (lf 15906513101) (lf 8657952877)) (node (lf 117108525670547) (lf 35737416622125) (lf 122609976533143) (lf 17248821441)) (node (lf 51129505521677) (lf 11585104750433446215706) (lf 8265136760400524181660) (lf 3309867)) (node (lf 106113677861009) (lf 9445602264933595545760) (lf 108203214782563847118798886) (lf 3473751)))) (node (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (lf 2751766563) (lf 125908377247941) (lf 57731139051561)) (node (lf 3288473609) (lf 129204361732267) (lf 1728595) (lf 13651140118578578866258)) (node (lf 86871620378770) (lf 106114751766673) (lf 119311441764553) (lf 3326217)) (node (lf 2080595991) (lf 35738221912093) (lf 106389051217826615441096736) (lf 3359035))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565667) (lf 57729259986953) (lf 15772442795)) (node (lf 10134659219) (lf 130304007577771) (lf 102762089264516544363790356) (lf 2023639)) (node (lf 119309428007061) (lf 4228177943) (lf 6107586587) (lf 3211543)) (node (lf 8191210140627843104918) (lf 35738356244511) (lf 6913024035) (lf 3342661))) (node (node (node (lf 110512261111941) (lf 3383707) (lf 110512261111941) (lf 110512261111941)) (lf 10847144907794660253730) (lf 1925325) (lf 130307497500845)) (node (lf 1946361877) (lf 91277957943850287122169894) (lf 65427317907527) (lf 17248805055)) (node (lf 10404369013426501148690) (lf 4362543145) (lf 15101305051) (lf 3391779)) (node (lf 53330676293649) (lf 70922862583869) (lf 107598678076771388835266596) (lf 3440973))) (node (node (node (lf 112710479093893) (lf 1835104) (lf 112710479093893) (lf 112710479093893)) (lf 6789194545579406164104) (lf 15906611405) (lf 13577380159482921549904)) (node (lf 117108525670533) (lf 4362477615) (lf 9076770979996205891734) (lf 3227907)) (node (lf 103914654638235) (lf 103916399648923) (lf 52232909938719) (lf 3506477)) (node (lf 8264866511433774596240) (lf 1613893) (lf 128108608413863) (lf 3359067)))) (node (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 6778298403) (lf 1026932878649892996) (lf 128108608659625)) (node (lf 11879456909) (lf 102816082649251) (lf 6107619411) (lf 1859795)) (node (lf 13745439023113) (lf 12550824083) (lf 119311441666201) (lf 3162383)) (node (lf 6375858207) (lf 12953559227) (lf 106390194929469984315408416) (lf 3277119))) (node (node (node (lf 40134925950981) (lf 3457393) (lf 40134925950981) (lf 40134925950981)) (lf 125905692565637) (lf 99135754527527676485861384) (lf 7315742765)) (node (lf 10403111059) (lf 8707709976289488486564) (lf 102762974726248130400518164) (lf 1702428286225432634)) (node (lf 7969714099905612644488) (lf 1396149973103722518) (lf 14832853147) (lf 3424537)) (node (lf 53328528793629) (lf 4228341791) (lf 15772475619) (lf 3375433))) (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 95668787273890) (lf 5436448837) (lf 7449960551)) (node (lf 5704458261) (lf 11745452199) (lf 103367511432038939215151126) (lf 140753998954686)) (node (lf 120407060603027) (lf 106115288604825) (lf 123709890928845) (lf 3309863)) (node (lf 106113677910169) (lf 96718788228421268288176160) (lf 1062977070778040516) (lf 3391829))) (node (node (lf 253969) (lf 8560118009301034123400) (lf 53331750395977) (lf 13577380159482652917808)) (node (lf 1237015) (lf 35737416605713) (lf 53332287348821) (lf 3326211)) (node (lf 103914654638229) (lf 855787295844221082) (lf 15101321431) (lf 3522863)) (node (lf 10699552938607316860963) (lf 55531042054213) (lf 9076843046387410583718) (lf 3318163)))) (node (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 6778331173) (lf 56630687899719) (lf 128108541313192)) (node (lf 11879587985) (lf 1053944579064422562) (lf 14295916691) (lf 7852564565)) (node (lf 84626873552489231146975240) (lf 1387141674337337364) (lf 123709622395033) (lf 3293455)) (node (lf 12819112095) (lf 106115557073053) (lf 9445746397716005126304) (lf 3440961))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (lf 1368103) (lf 128106595131529) (lf 7315497005)) (node (lf 7748434236364146507923) (lf 1433647) (lf 990910679573217476) (lf 15906611389)) (node (lf 7969822190145161560200) (lf 1396180759831953430) (lf 53332555817045) (lf 3195163)) (node (lf 35736342732825) (lf 12953575611) (lf 1876069) (lf 3490121))) (node (node (node (lf 24740957921293) (lf 1409068) (lf 24740957921293) (lf 24740957921293)) (lf 22542605918217) (lf 7315628109) (lf 16040943847)) (node (lf 5704425477) (lf 16040452263) (lf 119311441748119) (lf 8657838145)) (node (lf 837756402579759250) (lf 1531963) (lf 15101304989) (lf 3457321)) (node (lf 106113677893785) (lf 106115691421857) (lf 1062977070777794724) (lf 3539285))) (node (node (lf 1302673) (lf 32438613270563) (lf 6510223377) (lf 958563)) (node (lf 2080579607) (lf 4362477609) (lf 53332287348761) (lf 3482023)) (node (lf 8117288054694580748428) (lf 4362575931) (lf 14967038111) (lf 3473717)) (node (lf 11476983971) (lf 55531042021381) (lf 7047274597) (lf 3440993))))) (node (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 8338730055520019054755) (lf 125908377215173) (lf 57731273269289)) (node (lf 1140957193) (lf 10994736874783114616866) (lf 123159329734856) (lf 1007715)) (node (lf 10256777031044749778962) (lf 106114751783081) (lf 53332287234073) (lf 3178761)) (node (lf 1302559) (lf 33539064438813) (lf 70925010329681) (lf 3473719))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (lf 88255274378863047984037892) (lf 15436792007) (lf 15906726115)) (node (lf 1543675923) (lf 90673421238059478307651620) (lf 1744981) (lf 974951)) (node (lf 88520954929289) (lf 11363716799950965997588) (lf 6376104027) (lf 3490067)) (node (lf 12819095703) (lf 1564735) (lf 7181475939) (lf 3178821))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (lf 3154436131) (lf 876635) (lf 15906726061)) (node (lf 1946329107) (lf 4228243495) (lf 1761367) (lf 15839494332)) (node (lf 50031738724379) (lf 4362543145) (lf 53332555702301) (lf 3440927)) (node (lf 35736342700049) (lf 864796144299262110) (lf 107598678076773038304280612) (lf 3260747))) (node (node (node (lf 86321394720901) (lf 125358553464916) (lf 86321394720901) (lf 86321394720901)) (lf 128104984289445) (lf 14832738501) (lf 8657952817)) (node (lf 86321931657349) (lf 3288719405) (lf 9076798002144061571270) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 105016045559987) (lf 1826911) (lf 3391789)) (node (lf 123705863905425) (lf 9445602264933595480224) (lf 108203214755541699262988326) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3506533) (lf 2483101701) (lf 2483101701)) (lf 55528088969251) (lf 125908377182341) (lf 7047028777)) (node (lf 5435957257) (lf 102815948431523) (lf 5839167571) (lf 2023651)) (node (lf 117658348617879) (lf 106114751733905) (lf 119311441764505) (lf 3178765)) (node (lf 4228112411) (lf 4094009373) (lf 106390194929471084095537184) (lf 3391803))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 44535120437257) (lf 1071986469458690218)) (node (lf 10403094675) (lf 130303739125925) (lf 102762974726248130400632852) (lf 16577781975)) (node (lf 119309428072601) (lf 7986470951) (lf 8255135771) (lf 3277079)) (node (lf 1318945) (lf 4362592303) (lf 15504023779) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 116558433779736) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196643) (lf 1925339) (lf 15906480301)) (node (lf 46731190542357) (lf 11879702695) (lf 52232641372183) (lf 16040845503)) (node (lf 102815008792731) (lf 4362543129) (lf 123709890977949) (lf 3178789)) (node (lf 87046200935750735069642768) (lf 96716463925156082222497824) (lf 107598678076773038304034852) (lf 3244369))) (node (node (node (lf 918820095555379332) (lf 126459138850916) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118009301034123428) (lf 14832738445) (lf 13577380159482921549872)) (node (lf 702645114753925252) (lf 35737416605737) (lf 9076798002144061472918) (lf 3252619)) (node (lf 121506840682651) (lf 105015911276699) (lf 1576312652513886238) (lf 3522861)) (node (lf 1335331) (lf 46734412161093) (lf 131407143297191) (lf 3211615)))) (node (node (node (node (lf 4630683653) (lf 3424615) (lf 4630683653) (lf 4630683653)) (lf 3020234789) (lf 1026937276696404100) (lf 128108608430249)) (node (lf 14026940557) (lf 129205167055019) (lf 5839151123) (lf 1859763)) (node (lf 18143619768329) (lf 102266595197074) (lf 123709622493385) (lf 3211535)) (node (lf 86441664369572614550798358) (lf 103916399599773) (lf 123710025212065) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (lf 1026915284316102818) (lf 114912455614661) (lf 59930565189677)) (node (lf 12013723795) (lf 8707709976289488486540) (lf 119311307530389) (lf 17248919773)) (node (lf 7969822190145161576596) (lf 1396180759832100902) (lf 14967070875) (lf 3473689)) (node (lf 35736342749209) (lf 11732417495893935505438) (lf 15504007331) (lf 3408201))) (node (node (node (lf 900803498022609028) (lf 125355600674856) (lf 900803498022609028) (lf 900803498022609028)) (lf 126455515504802) (lf 7315529805) (lf 7449960495)) (node (lf 1946329093) (lf 12819226795) (lf 103367511405016791359471638) (lf 140753462083774)) (node (lf 120409073885339) (lf 12886417576) (lf 15101305045) (lf 3375401)) (node (lf 123705863954585) (lf 96718788228421268019740704) (lf 1062977070778040484) (lf 3424597))) (node (node (lf 385041) (lf 8560118009301034107016) (lf 6510223437) (lf 13577380158383141290032)) (node (lf 17044108140563) (lf 4362477613) (lf 48934106603593) (lf 3350935)) (node (lf 121506840682637) (lf 855787295844155546) (lf 15101321375) (lf 3375413)) (node (lf 11208532131) (lf 46734143692805) (lf 9076870068535266164902) (lf 3342687)))) (node (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (lf 55528088969221) (lf 179227241136199) (lf 1925227)) (node (lf 14027071633) (lf 1417261) (lf 14698602707) (lf 958565)) (node (lf 84628054252200188107210772) (lf 1387172460931514404) (lf 1008925627905638600) (lf 3326223)) (node (lf 14966595743) (lf 12953559213) (lf 9445746397715736690848) (lf 3473729))) (node (node (node (lf 9740061028098951421956) (lf 3391859) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 2751782947) (lf 8560226109437932765320) (lf 59930162339885)) (node (lf 1220629) (lf 3288719399) (lf 990910679573217428) (lf 17181802716)) (node (lf 1269787) (lf 1515577) (lf 53332555816989) (lf 3244315)) (node (lf 53328528777241) (lf 12953575599) (lf 59930162520101) (lf 3539273))) (node (node (node (lf 24740957888517) (lf 1523770) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826477860678582308) (lf 100344827939109294114897932) (lf 16040943791)) (node (lf 83418980732527781374738436) (lf 16040583343) (lf 122610110881991) (lf 2105569)) (node (lf 981871590655615122) (lf 11584834534455803985946) (lf 14832804045) (lf 3506473)) (node (lf 123705863938201) (lf 106115691389089) (lf 1892455) (lf 3359063))) (node (node (lf 1433745) (lf 58826892337187) (lf 12396644407632368042000) (lf 958547)) (node (lf 47830836387863) (lf 3288670225) (lf 48934106505241) (lf 3490053)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 1008928926708973726) (lf 3506485)) (node (lf 12013854883) (lf 11953868503918762827780) (lf 57731273498697) (lf 3473761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea443ac2f707a1 0x21de42f885d06fe 0x163a43cc4070979 0x165243dc53f0ad2) (w 0x179243ec4770a8e 0x12d243fc24b0cb2 0x1de2256c4ad0cfe 0x1bec3bd44b59096)) (q (w 0x220e2ab86be9103 0x112437688410f89 0x1fc1e348858002 0x156c228488780fa) (w 0x212c3ea48898a9a 0x223607a83389117 0x20323d1c7030f45 0x22463be888f906e))) (q (q (w 0x1bbc37648938b8e 0x1c4c377c0010ddb 0x5ac0b380650286 0x1bac42387168e27) (w 0x1e7244ac00100f6 0x21343c148979086 0x204a44dc7991133 0x128c34d4813909a)) (q (w 0x1f6e38087da913b 0x20a44fc21d063d 0xc7a450c1d903d6 0x85c18f48a38446) (w 0x1ec37b871e914b 0xaea38fc7b30def 0x211438348a780d2 0x22a603d80430e2a)))) (q (q (q (w 0x20a41ec83d0d19 0x127425f48ab83ce 0x1f6c3bf48ad81c6 0x1de44258732915f) (w 0x139a458c1210ef3 0x1c0c3c048b38932 0x19e412285e48f03 0x210c3f148b58cfa)) (q (w 0x22e62b086c6916f 0xf6245dc49909d5 0x2d408648bd837a 0x18542f948bf8342) (w 0x127434d48c18b5e 0x23161a983d69187 0x231e2a281c50b1d 0x205a3c5c7030f15))) (q (q (w 0x126427648179086 0x232e42587fa9193 0x1e84400c8031001 0x233e2ab84be919b) (w 0x1f0a468c5610d85 0x1ec2248717108e 0x1e0c426873091a7 0x57a46ac11f0f07)) (q (w 0x22643ab48d7834a 0x236e28a886a91b3 0x2f2405c8431015 0x38c00440bd893a) (w 0x237e1aa886091bb 0x1d8a470c51b10d1 0xe2c1e74763908e 0x239625a879a91c7))))) (q (q (q (q (w 0xe2c47188e7863a 0x23a632586c091c7 0x1da23eac8cb0fa9 0x1d9a3bdc77b1086) (w 0x232e3cd87679096 0x13aa39ec8470e79 0x23b62ba88eb8d5a 0x1302477c48f0961)) (q (w 0x237634a85b311ba 0x106237dc6fb0ff9 0x1066221844108c2 0x8e2478c49b097d) (w 0x23ce13b827503ee 0x20c4404c84b1011 0x23de183808291eb 0x1daa3b3c7671061))) (q (q (w 0x1c0c3a2476b906e 0x20c637e877c8e8b 0x23e6168819d0105 0x203640688370fb1) (w 0x172a47dc3bb0105 0x23fe19188fd9122 0x13b2480c4070bb1 0xf3a481c4210d5e)) (q (w 0x1a8443349058752 0x119c35f48678d3e 0x14ec35f490788d2 0x1d02485c6311213) (w 0x192c2eb47419096 0x243e2d785d4921b 0x20a488c8e507b1 0x1a84434491385ae)))) (q (q (q (w 0x245e4578324922b 0x9da48cc8af0961 0x20a48dc27503ee 0x1b0a48ec3bf0782) (w 0x24862b0891f8742 0xa9415586210511 0x24961cd86c29247 0xde4489c19d1225)) (q (w 0xee447d492786ea 0x158424c84be8773 0xdd2494c0e911f7 0xa3c1bc492b874e) (w 0x1c143c68362925b 0x15d435686d48e0b 0x20a498c6df125f 0x2412499c3c3078a))) (q (q (w 0x239c1ec493586fa 0x1c063808742926f 0x11223a1c3a906c5 0x23d433b47c38f86) (w 0x24ee21084f09273 0x175249ec6e10d81 0xb6c13a493f880e 0x1f5e42187d685b7)) (q (w 0xc7a4a0c21d10e1 0x25162e589439122 0x251e21386170845 0xc044a4c47d0ced) (w 0x92c12488949297 0x253619c83370206 0x11224a7c37d063d 0x20a374c6e90f82)))))) (q (q (q (q (q (w 0x11023e0c09d05a6 0x13024a8c04b0812 0x16c42ea495381d6 0x255e11585d692ab) (w 0xa624acc49b0979 0x94412983bd0462 0x17cc369862f0bae 0x256e2d7865d0c86)) (q (w 0x2576119840f0bb1 0x16bc20386130bb1 0x258624d84c292bf 0x37c37388450e55) (w 0x8cc13940df8002 0x1c6c41587948e57 0xc3c1aa83e88f2b 0x1411d496383ca))) (q (q (w 0x21343ef4237846e 0x1a8406a83268477 0x25862a889608fbf 0x2596122860704c1) (w 0x259e300824504bd 0x25a63538245066d 0x1abc21086130be9 0x11e4219496b8b5e)) (q (w 0x75c455496d8c1e 0x11a401084129157 0x8cc13985d70bb2 0x18544ab496f92ba) (w 0xa4c15c49578b5e 0xe0c45249718732 0x194c20d85f892e7 0x1cd24bac6750862)))) (q (q (q (w 0x102c2ec4977912e 0x16c444486be92f3 0x1ce6401873892f7 0x25f616a81fd0539) (w 0x1bc622486f10f8d 0x176a1bfc37f07a1 0x11c40c247c7881a 0x11c61d081dd0d8a)) (q (w 0x175a4bfc0d50961 0xf409249818c2a 0xbdc1ec4983837e 0x261e1fa84ac930b) (w 0x16324c4c3f511dd 0x14044c3498b8ace 0x172c34584b0930f 0x263e31d85c6931b))) (q (q (w 0x36c4c3c545130d 0x140c0e5811e9323 0xfd430485ce9327 0x16162c2811e932b) (w 0x1d624cbc5a50b89 0x1f1422449999012 0x266e23c85948f8b 0x1d6a4cec8970f71)) (q (w 0x23342ca4897912e 0x1d6e421875a933f 0x1d7244bc89704c5 0x6940b046fd8dfa) (w 0x268e44883249343 0x1ea4d2c7790249 0x1c0c39d47178e2e 0x1cd642187348e07))))) (q (q (q (q (w 0x20a39dc5071305 0x179a4c1c30d060a 0x1aa419c49a7883a 0x20c43ae49a98202) (w 0x20c61fa89968ebb 0xc8a4cbc34f064d 0x3e444a49ab843a 0x1a2425749ad81fa)) (q (w 0xf3c44d89a8935f 0x22124d8c3490752 0x22124d9c5ab0b5a 0x179c2f182490caa) (w 0x26d630183f71366 0x14e24dbc0550881 0x1a844bf49b98aa2 0x26ee1be832092ff))) (q (q (w 0x26f609287790641 0x18044b389990b8d 0x182c13149998b4a 0x3544de49bf843a) (w 0x226c1e949c18a06 0xc843bc811c9387 0x1f2e3e58448823b 0x14824e2c0cd1379)) (q (w 0x158426184c50932 0xc8445784ae938f 0x270635089c09393 0x1f8a4e5c30907c5) (w 0x8ec3da46fb8df6 0x180c20e843109a6 0x1c2e420870a8fc7 0x4824e6c05504e9)))) (q (q (q (w 0x21043d549cf8202 0x211437380008f57 0x1a40ed818493a3 0x12542b484d293a7) (w 0x275e147820693ab 0xa6a4ecc2330bad 0x159c27549db8c56 0x3d427549dd81ea)) (q (w 0x278634289c893bf 0x17ca395c04d0e55 0x19da4f1c2530cc2 0x123c26b49e588f2) (w 0x27a602780a293cf 0x215a47bc30f11ed 0x20a4f5c223042e 0x123c25749ed834e))) (q (q (w 0x27c608484ea93df 0x27ce191875d04bd 0xf9a4fac42109cd 0x27de48e8083060a) (w 0xdd24fcc06902f5 0x20ac38d49fb8a6a 0xedc3ca807a8e37 0x1abc21084ee876f)) (q (w 0x13a434884ee8f2b 0x13be32e86d289d3 0x1ec38a88450e91 0x20ae34983728e93) (w 0x8044fec1ff0d35 0x18a441586d28403 0xa4c1b9482b8c4a 0x4f2500c39713ff))))))) (q (q (q (q (q (q (w 0x159c2734a0380aa 0x4376873e940b 0xa3c1b9414b8296 0x1cfe426883c8ddb) (w 0x89c37388450e9d 0x27447c42278002 0x1b9e426878c813b 0x23a7c3630eee)) (q (w 0x94c17046eb8dd6 0x1c6e38d807a85c3 0x13523c6c421136d 0x17c241ec48f0202) (w 0x276a47cc6af0842 0x191c4b849b785b2 0x254628d895092e3 0x278a4dcc49b1371))) (q (q (w 0x1a9c43f49db8d56 0x24d61a0893490ff 0x252a238c56308e1 0x1a744ca494b8dba) (w 0x20f627c883c932b 0x256a4f0c67913c1 0x1a744c6495b8d56 0x1f8e35287e2931b)) (q (w 0x26d24a6c6a51299 0x1bd400049b587de 0x637980008deb 0x6a379c6f90035) (w 0x1c6403d401b8dfe 0x1bfe38a807a8df3 0x24203dc71d00f5 0x1c9405540918e42)))) (q (q (q (w 0x1c6639380aa8e2b 0x2aa38ec7230155 0x1d1c0cb40ab8e52 0x1c863a681f4832f) (w 0xb320fac74b03e9 0x1dc416647238ee6 0xb363ba82cc8e4b 0x117a224c7c90891)) (q (w 0x1fb4298445f8f9a 0x1c9e41086228a63 0x1a32311c8230c45 0x212435a468d907e) (w 0x1c76426871c8d6b 0x1c920fac84d03e9 0x21342984725909a 0x1c9e42687268a63))) (q (q (w 0x2062394c8370f75 0x20dc41a4747906e 0x1c8e41b87228e97 0x1f9a3a6c8030f79) (w 0x200c00d47719006 0x24640180908037 0x1e3a38cc8030e31 0x212c38a47739096)) (q (w 0x1c8642587208e2b 0x1ee2346c84b0d19 0x1e943b747759086 0x1d863d287608edf) (w 0xb32055c7a50155 0x211437f42cd8f4a 0x1c4642387108dff 0x1baa3c7c8470f51))))) (q (q (q (q (w 0x211c3e146eb908e 0x1ea642087b08f4b 0x23a9c8410ea5 0x1fd403d40018fea) (w 0x11263fa844880f7 0x1bd2386c7970e19 0x1aa441e46f58f2e 0x1ec630a895a8f2f)) (q (w 0x223dcc6a71369 0x56c00447bb8626 0x1f0e34c84c28f7b 0x4f4099850f0221) (w 0x20c0a783768f93 0xc5405e47cd8772 0x1f9e3498374817b 0x1f323f6c5a70e7d))) (q (q (w 0xc161c88305061a 0x130a1c8c7bd06e9 0x1eea3e6c46d08d2 0x16c434d47bb862a) (w 0x13ac35784248feb 0x12d43c2480389d2 0x208619c83211033 0x208e18a89ff08a1)) (q (w 0x20d624d85730a71 0x20de32e85b50c5d 0x229a41ec6f70fed 0x4a4137483f872e) (w 0x2d4088412984e2 0x19742f840b58342 0x11ec04848418d56 0x1f4188409180ba)))) (q (q (q (w 0x210e4bb81248623 0x17642eb84690825 0x1c7e38f841e908b 0x26b2423c2f30ced) (w 0x14f42b84849847e 0x212612188489097 0x213601e850712d9 0x19da1bfc2ef06fd)) (q (w 0x1a54273495b8c62 0x43b2828692db 0x159c20d84e892ef 0x278e23b88d2936b) (w 0x1cda4ffc6950be1 0x267421a4a078e52 0x13b436489fe933b 0x18ec4ca49ff89d2))) (q (q (w 0x1a8406a83209413 0x1e6c25a88a49417 0x283e3b087be941b 0xaaa508c493095d) (w 0x7d2509c2f100ba 0x98a50ac27d0b5a 0x49250bc03d0c1e 0x1b1250cc0370392)) (q (w 0x20641914a1b8c62 0x1e5c2c284ae943b 0x1dfc11d87390fb6 0x40424785030eee) (w 0x14f42a187ca8b0b 0x172a50fc6f50f2f 0x2e434d4a2187ea 0x33c2a284ae8173)))))) (q (q (q (q (q (w 0x18943314a238a06 0x289e10c85c6944b 0x171a514c8090f6d 0x24da515c5a50c02) (w 0x1d1c3be4a2d842e 0x28c647283d2945f 0x28ce4dd837d1221 0x124c0a180f70e31)) (q (w 0x1f143e586ef0dee 0x35413e827b0502 0xa04374870e81ef 0x28d615582a700c6) (w 0xa9c030805f01ed 0x1dac3bf8a130556 0x85c1a887df0efa 0x28de0a1836481ef))) (q (q (w 0xc7a51cc7810645 0x17843374a3b91ca 0x101430985d4947b 0x124429e84ae947f) (w 0x18cc2d385c69483 0x3c605780f09487 0x1e92522c6390f89 0x291e52185cf07f6)) (q (w 0x29262488527095d 0x292e0db8193023d 0x14c2526c64b0d8d 0x12440a385411492) (w 0x12bc22c84b0949f 0x1c5c32b87c488b3 0xf4a528c6eb0dde 0x29561c08a53838a)))) (q (q (q (w 0x49252bc1c30b29 0x171a52cc037038e 0x2541f54a5b841e 0xdc0dd812494bb) (w 0xbc6178826294bf 0x290c52386390f49 0x2986035802c948f 0x298e018821f04c5)) (q (w 0x1672532c5b30bb5 0x71c37c4a678aea 0x29ae121833694d3 0x212619b88490671) (w 0x29b6105823f04bd 0x1a6a49dc6af1275 0x14442cd4a6f893e 0x16bc30985d694e3))) (q (q (w 0x296e2d48a5a94e7 0x71e17d81c707b1 0x1bba538c57514e1 0x179a53ac7c50b52) (w 0x169c2e24a778d16 0x6240c9858e94f3 0x29f62d38a2694f7 0x229a53fc4930961)) (q (w 0xecc37c48a7861a 0x1b8c5334a81876a 0x2a0e27c89ee94cf 0x23ba45ec2fd1179) (w 0x1a2c25548ef89f2 0xb7412a4a858b8a 0x29041f788d2950f 0x1b4a544c501095a))))) (q (q (q (q (w 0x1a542604a8b8cbe 0x1c22546c4070bb2 0x18ec4cc4a8f8f1e 0x2252548c21905e6) (w 0x1be2549c0ff01f6 0x125c37787c50ada 0x22122b6c4d709b2 0x29f254ac495092e)) (q (w 0x2dc0884a7d8c6e 0x2a660148414952f 0x17a454dc7470f0d 0x23fa54ec24512d2) (w 0x1c5a54fc69d043a 0x5ac0c780650e22 0x24641914aa182ce 0x87454f868b1547))) (q (q (w 0xa6a54fc69d06a2 0x54c1ba4aa583fa 0xc4c3764aa7862a 0x3c0088aa28ddb) (w 0x1a7c11283229547 0xc8c00c897e9553 0x49439984b51116 0x2a92555c0d11546)) (q (w 0x3c4214aa585aa 0x210e068893707b2 0x2702556c74b0f3d 0xc82557c1cb069e) (w 0x6e41e94ab1915e 0x130255ac3b11567 0x103c4b04ab78a36 0x225e44b83d89573)))) (q (q (q (w 0x2255dc5af0be9 0x285a55ec22d046a 0x47a55fc35305fa 0x35454f4ac1837e) (w 0x2b0e3ae8a16953f 0x1dfa562c0d51041 0x222c3f04ac78ee2 0x151424784af09a6)) (q (w 0x2b2e18783ea9593 0x2312566c6530da1 0x154436148c58396 0x2b4631d866e959f) (w 0xf64569c8e50641 0x19d256ac1c501b6 0xce256bc4790c1e 0x104a56cc3d71136))) (q (q (w 0x8745154adb8056 0x1cee066873a9457 0x254a4f1c47d13c5 0x154425f4add8812) (w 0x2b8634585e295bf 0x2912571c4990979 0x123c2694a458c66 0x1f563ea84aa95cb)) (q (w 0x18a573c0ad0221 0x1752574c6ff0e1e 0x23342c94adb95b6 0x49418d826295d7) (w 0xf64576c75b0e6a 0x2bbe40287fd0f46 0x139c0d480ad0219 0x235419c4af189da)))))))) (q (q (q (q (q (q (q (w 0x2bce23c859291ab 0x1b1a57ac5b31089 0x2bde209864908ce 0x2be607a81af0275) (w 0x2bee19080bf097d 0x10ca37dc6fb09a5 0xa7257ec603083a 0x1ac15d82b30c52)) (q (w 0xac1394629845e 0x9c1394aff8042 0x196433a4b01803a 0x24641934b038c0a) (w 0x182c10e825e864f 0x2a7a583c2fd160b 0x1ca457e4b0987ea 0x6f44d289969617))) (q (q (w 0x234a4cbc34f019a 0x162a586c56b0ad2 0x6a408846fb8df6 0xbec0e683d8961f) (w 0xebc0e688d29623 0x2c4e1e883d9156a 0x9144b2842b0bcd 0x96c18f4b158d4e)) (q (w 0x1a44260425b866e 0x16bc2d98256962f 0x171451484309633 0x1e2c12d83d09453) (w 0x96e1a387a30f02 0x1a9c080841d13cd 0x27fe21089fe9637 0x128408681a70da9)))) (q (q (q (w 0x4362ba84e709d2 0x1a9c3f4878b0675 0xcec54d85e68f17 0x1e2e3c584d70d16) (w 0x1a9c08084ff083a 0x2c7612e81209537 0x225258fc23b09b1 0x15ba590c243047e)) (q (w 0x30c3754b238fde 0x3544588a0a964b 0xc82458c4f90202 0x45408b8a319462) (w 0x2c9e0a88538822f 0x2ca6047808b0b25 0x19da595c0110805 0x23e2596c08d011e))) (q (q (w 0x2cbe2d7896b150e 0x2cc60f081d30105 0x1bba599c21d0b9d 0x31c1904b35842a) (w 0x2cde10a82250dd6 0x66e09e819b0271 0x1b4a59cc23d04e1 0xffa59dc661077e)) (q (w 0x2cea3d3c9d10f4e 0x143c4644b3b8d56 0x29d62d38a749193 0x12c459ec68b0b89) (w 0x2c7658e833a967f 0x14e24e4c6a11391 0xd8a5a0c4a3015e 0x1ab45374b43870e))))) (q (q (q (q (w 0x185c21085f694df 0x192422845f78d5e 0xd341e84b458c86 0x1f542c54b4785fa) (w 0x2d2611580088fab 0xd3c1e94b4b8466 0x36c066884e969b 0x9bc04d8272909f)) (q (w 0x14143068b08969f 0xd0c1a088549613 0x4dc00e813a90ab 0x2d462b986d4803b) (w 0x1be2467c50b119d 0x1c9a5a9c7c5050a 0x9da334c9e30cd2 0x17f42e3472780a6))) (q (q (w 0xb5c14d4b558b4a 0x2d66119827696af 0x10fa5adc2110ddd 0x135a5aec04d0816) (w 0x8bc13b4a7794ee 0x10525afc30b008e 0x2d8626084bf08ce 0x5ea418c69d1061)) (q (w 0x268c5aa406780ce 0x188a4d1c63b0446 0x2052311c6550502 0x9f410985e70e42) (w 0x84e2d286a70492 0x104a390c3290bcd 0x1a742e54b638052 0xfe44424b6587ea)))) (q (q (q (w 0xcac2f34b6787e2 0x17fc2d289a696d3 0xe5c0a98182934f 0x2db623d859296d7) (w 0x11ee23d81cd0b29 0x2dbe2db82510be5 0x11e187804704ed 0x2d524e5c39f1395)) (q (w 0x2dc634f82230c76 0x15e5a7805704e5 0x1b025a7c7811009 0x185455d4b738c86) (w 0x2dd62af84509577 0x1b1c2d88b778aa2 0x25525bcc40f0bb6 0x18642ea49558c32))) (q (q (w 0x1cae30c872a96f7 0x21725bec3f50961 0x3b40044b7f8446 0x1c9e187872681db) (w 0x8ec4098ae109ad 0xde2570c603083a 0xc227839116ae 0xe460ad8315000e)) (q (w 0x2d5e434849910d5 0xf5a45ec3531179 0x19ac3344b818f3a 0x19ae3fb856e8cd3) (w 0x12d426b867f0641 0x47c39887330476 0x172a5c1c41d09fe 0x2e1634f83f9044a)))))) (q (q (q (q (q (w 0x1f402781110275 0x270e4e18336970f 0x10c25c4c4790861 0x2b025c5c4790c06) (w 0x1b025c6c10109fa 0xea44104b8f8c8e 0x2e4e20384c09723 0xde25c8c37d1721)) (q (w 0x26402c4b958526 0x2660cd811080b3 0x2e5e13b82cf04ad 0x204c3a687b91715) (w 0x10ca5ccc7770efe 0xc7a507c965141e 0x2e7612f8b9b8eba 0x1a8406a8a1d0675))) (q (q (w 0x181417e825e943b 0xeac0e686f8973f 0x21025d0c3d107b2 0xd4442d48418b6a) (w 0x20d62a588349747 0x28fa453c39d114d 0x18645ae4a3f8b5e 0x20c62ff883096bb)) (q (w 0x29623d8c6e10f61 0xd4c0e34a5986a6 0x26ae1a189aa838f 0x227a597c613165d) (w 0x13dc58d489f8d3e 0x22c61a288b09637 0x25ba581c2eb1605 0x70c048472b8e56)))) (q (q (q (w 0x25be1c589968123 0x27fa314c0050c51 0x1457a49978d56 0x2bd61a08b9093ff) (w 0x293a50ec3451439 0xd3c4214a4f8d66 0x2a8e06e8aa29087 0x2aaa54ec6a71539)) (q (w 0x1a845624aab8d42 0x2b661a08ad8958b 0x105a46ac34511a9 0x1a7459f441795ee) (w 0x2cfe350832295ef 0x2b52523c69d148d 0x181c58a4ad58716 0x45e08c8116962b))) (q (q (w 0x1e2a08cc35115d9 0x181c507478b8d52 0x21261a58848941f 0x2c72576c6a51705) (w 0xe3c07b434b8696 0x2c762808b9881ef 0x26aa467c499119d 0xd0c44f49ab8d3e)) (q (w 0x28ae34f8a2a913f 0x2b12551c6a11545 0x1a8456a4ac5868a 0xd54027813295ab) (w 0x2e462a886be9707 0x14e25ccc6950ba9 0x13d44e44ba582ae 0x2e9e2a280db091e))))) (q (q (q (q (w 0x9144d58a2f0bcd 0x28be30085a50d4e 0x1bf43a38b150b95 0xcec3c287871012) (w 0x1a7c2d286a7048a 0x275a3a3c343043a 0x275e18985b70452 0xce258ac3a70da9)) (q (w 0x1d240e747838f06 0x15d4289859a839f 0x27c625089f08e93 0xf94168809b13d9) (w 0x55c1ba42d187d6 0x1c1609f870493db 0x1f0a5d4c1570301 0x15743614bab881e))) (q (q (w 0x3160628a10975b 0x27da508c0d5095d 0x27de1ce818100d2 0xe5c0ab87bb1259) (w 0x2ebe3bc831c925b 0x2ec6360846d0d85 0xd1c1e888e5113d 0x3340de89369767)) (q (w 0x182c3078862976b 0x215c2fe885890c7 0x182c302886e90af 0x1934228485790ae) (w 0x193c323845090b3 0x2ede034893290df 0x1f1a42cc64510b1 0xae2326c22d0c9a)))) (q (q (q (w 0x109a3e3c22d10b2 0x275a42cc4390be6 0x2edc37649d784a2 0x23644b44bb7872e) (w 0x3544284bb992ce 0x2ef606586ea9777 0x114431786cb0d81 0x7ec002892d0ac6)) (q (w 0x2edc15c831306e6 0xe5c3638397051e 0x2ede341833683f7 0x14496886f03f5) (w 0x1de63bc811e83f7 0x47a496c24513e5 0xd0418f4bbf8322 0x2dc411189429783))) (q (q (w 0x2f0e1c4869f0682 0x24e630484791271 0x2f1610e89431455 0xa9a5e3c3431149) (w 0x26c25e4c2ef042e 0xbd438b49b1837a 0x25a2172c7a505ca 0xd0c13042f58686)) (q (w 0xd0c4cc4261843a 0x1ab408649998d3e 0x2f2e07a84f0821b 0x1be25e6c50f1165) (w 0x294a5e7c0410e16 0xea452a4a538716 0x2f4610b831c94ab 0x19d24e2c1bf1389))))))) (q (q (q (q (q (q (w 0x7f412a4bd3955a 0x7d62d481f483fb 0x183c01e8aef15e5 0x9560e582fd06a2) (w 0x134a577c06b0305 0x4045624bd5883a 0x295e23e8a56958b 0x2f5e0e6830107b1)) (q (w 0x2e2a43ac38910e9 0xe643634b8b883a 0x2f4e5e983d697b3 0x20c641888f50cd9) (w 0x214a47ac3f512fd 0x2f6e1bd838b11a2 0x21a45eec56110a5 0x2f8620384c497bf))) (q (q (w 0x21ac432896b10e1 0x28ec1ec4be390e6 0x22f25f3c67917cb 0x19e4066838b15a6) (w 0x2e6c1314ad386a2 0x293442e4b9b8cf2 0x2fae1bd838917d3 0x2bea5f6c40b0011)) (q (w 0x182c5134bef8cf2 0x182c2e34bf18c76 0x1a0c33c8bf097e7 0x2fd624f8ba497e3) (w 0x21e25fbc53b0d8d 0xfb447f4bf98a1a 0x19e425e84bf017e 0x141450848ff8d06)))) (q (q (q (w 0x282a5fdc6850cf2 0x24461c482f71222 0x16bc5a5872b00ad 0x12fc4838a9897fb) (w 0x23ec4294a99897a 0x12fa47dc0bf019a 0x2bca5ffc4bd0052 0xfaa4eec11f13ba)) (q (w 0xe6c4684c018742 0x3541a789929807 0x27ee4fd84509327 0x5ec0c2853502c1) (w 0x224e449831e82c3 0x15c25fcc49917f1 0x1fdc57985950a4e 0x2f5c1ec82ed0dee))) (q (q (w 0x2204400879d156a 0x278a602c4790efe 0x2bac1e949e38c3e 0xe7c49e4aeb8396) (w 0xe8c4744c078c62 0x23d628288f49813 0xf62605cb450d7d 0x303e0e58c0d8dba)) (q (w 0x18c435f4c1185ee 0x1b0c1ed86d49827 0x30542bc8c0a982b 0x301636e8c049817) (w 0xf4a60ac0bb0a71 0x305e0e586dd0662 0x15e424f81550a71 0x1b1c419895a9833))))) (q (q (q (q (w 0x213208cc37b0232 0x13442668123140e 0x1762091c507007a 0x266a266c5af0462) (w 0x19e44e244d18dba 0x1bac3f78570909b 0x266e3198a1e92b7 0x2d1424d855110f1)) (q (w 0x271630985af127e 0x193c323849b08a1 0x2f7c363885d11fe 0x2f9c569837b0712) (w 0x129c17e86dd0c16 0x1aa443548ff8396 0x2b4e3538872940f 0x23fa60dc50d138a))) (q (q (w 0x21b460d88711282 0x216c503850d10c2 0x1b74091825491ff 0x219428381cb10d6) (w 0xe2c5ef8bea8247 0x11e44ce8c0e84ab 0x141c01e82fd0c1e 0x2fc5ef84c307da)) (q (w 0x126412a89bd109a 0x72c25386790246 0x48e4328507007a 0x11e436e811917cd) (w 0x141c01e81cb05fa 0x2504306896f17be 0xf4283812310e2 0x19e4430886d10ca)))) (q (q (q (w 0x46642d88ff094e 0x2b4a091c4090989 0x192c2288293106e 0x217442f85630aa6) (w 0xe241be8beb10a6 0x64437b42558716 0x19e408b83d90582 0x25fc20087ad0dba)) (q (w 0x1ce43ed879d1326 0x22042a18037007a 0x282c4f08aaf0efe 0x2aac06a85bd04aa) (w 0x45e34285030396 0x19e4363863117e5 0xccc58347ad8d06 0x1ce437e899310b6))) (q (q (w 0x2504191877f0efa 0x21a406a811710e2 0x19e442d886110da 0x1d3c42f41178232) (w 0xe9c09f836b114a 0x2d442b989b910ba 0x220c3618b450c96 0x1a0435186790aae)) (q (w 0xe6c42f41198dbe 0x4c0b28853146a 0xe9c10b82ab079e 0xbf42928b5110ba) (w 0x11643188b450c96 0x1b0c35f8a5912fe 0x1a8c33c89e10a76 0x1ce406a86df0d0a)))))) (q (q (q (q (q (w 0x1df43b5877f0fb6 0x21a450588810f3a 0x4320b2c2550232 0x1d3e36f83338842) (w 0x1414569886510d6 0x59447fc4f309f2 0x44c12a811910d2 0x59608b886110b6)) (q (w 0x18c43be888f17e5 0x19e45ed8883063e 0xdec361496f8d06 0x182c60985c6933b) (w 0x1f6c508853b0d06 0x1df444786850efe 0x25bc43480d50646 0x5944a0867910e2))) (q (q (w 0x216c43081170dbe 0x214c2ae899c94b3 0x26fc08d88e3079e 0x1e743be86fd05fa) (w 0xe9c33c83231102 0x296427c886b125e 0x25044b7886901aa 0x45c36f816510e2)) (q (w 0x3ba08bc86110b6 0x1b0c2cd80ad02ea 0x155c46788eb17fe 0x1b7c2ba84990a16) (w 0x2ec42a884508237 0x301c42e41658d86 0x19e43058bf10b8e 0x1df444781758d06)))) (q (q (q (w 0x21c44a08323119f 0x143433c8c1b11f6 0x2d12471c869022e 0x1b84361893d0aa2) (w 0xe84426885291f7 0xe3c42e496f86f6 0x5944298647109a 0x1b844b788d1127a)) (q (w 0x219401e8507109b 0x45c4348a0711c6 0xe3c42948e390da 0x23a45a2885d0aa6) (w 0x1b841bd86c3127a 0x26761d0885292df 0x14ec2a28a598d86 0x2aae370896f13c2))) (q (q (w 0x247a557c50301aa 0x214c29d891f8dc2 0x1dfc3ed8a231422 0x19e455789410646) (w 0x140c06a81170d0a 0x2482471c86d11c6 0x192435f49218dc2 0x1142511c55f1423)) (q (w 0xe845d6440d881a 0x217c17980f6955f 0x18c4325839510ba 0x14ec2a086bf0d86) (w 0x23fc06a896f13c2 0x4644348aaf10a6 0x46608986e312de 0x57247fc55b1421))))) (q (q (q (q (w 0xccc4394a118176 0x2c2443286a70a22 0x1aa4435811b10d2 0x1b8c08c811310e2) (w 0x14e208bc8e3022e 0x120c2288119893e 0x216a471c57514ce 0x154c3614117822e)) (q (w 0x2abe1cd837494cf 0x2c1e11182f717cd 0x1b1c1f686311451 0x214c5ef83a3138e) (w 0x1a0c33c80bf019a 0x219428384a70226 0x305c08f49c790da 0x1dfc44087390f3a))) (q (q (w 0x2c1c42e89c70642 0x141c36e81cb0cf2 0x2194304886d08f2 0x15e45ba84be938f) (w 0x185c2738af11082 0x2bc624c850d0842 0x1eec18b85791829 0x175c5ef8251168a)) (q (w 0xc8410480cd00ae 0x30144ae869b1782 0x19e430a82550b5e 0x126426381cb094e) (w 0x45c57888650a0e 0x2e92584c6a30226 0x193c32384510af2 0x2f7c42e885f0d8e)))) (q (q (q (w 0xe2c1c4837d10a6 0x8945924b7586f6 0x2f0419087af042a 0x2dd44e38c05083e) (w 0x21942838b0910e2 0x131c24c835915e2 0x44c3518679140e 0x21840e584a7022e)) (q (w 0x271e56985df10da 0x26e436a81a31421 0x1a6c22883950af2 0x1ec42d78a2311f6) (w 0x284649086e10932 0x24f4584c64710b9 0x1b841bd838f02ca 0x171a49ec92110a6))) (q (q (w 0x2d4c31886ef042a 0x14ec2a3853f0d7e 0x159c42f858d06c2 0x19e436986d1077a) (w 0x1b8434186810d46 0x2174111898e964b 0x2c9432e8165073e 0x1a0c33c84790c12)) (q (w 0x24f449088530dc2 0x47c07e80f90662 0x1b9c39c8801111e 0xc843bb877f0efa) (w 0xe45088871127a 0x2194283884d0066 0x214c06681bf15e2 0x44c35186791242))))))))) (q (q (q (q (q (q (q (q (w 0x15e42284331822e 0x271c198886c909b 0x176a198cad3140e 0x1b74488498f8c86) (w 0x25fc1f684cd10ba 0x954505877f0fb6 0x185428186850396 0x2aac43044cd822e)) (q (w 0x133606a8503099a 0x154c488c56308a1 0xddc15686c692ff 0x9cc1678083029e) (w 0x185c0268b5f04ee 0x3d44da42ad845e 0x1ff44c9843115e6 0x1f643eb87030e52))) (q (q (w 0x11e447a83f50fba 0xab443285230c12 0x1ac117897112fe 0x44c55380090dba) (w 0x21b40e588690a06 0x275c1c5885306f6 0xe2442e837d10be 0x24ec36686c4855b)) (q (w 0x54c1bc80ad055e 0x25fc250831516d6 0x2d7c13b88410012 0x275c30b80530842) (w 0xabe49980690616 0x9dc31885fb0b89 0x494104802f107e 0x1e04381888f0646)))) (q (q (q (w 0x23d41fa87dd0fb2 0x24cc18582af10ca 0x214c42e885f055a 0xdec1c5838906fa) (w 0x45c34286830cf2 0x133443880d50a06 0x21ac08983590396 0xcc443488610d52)) (q (w 0x305c4c942ad90da 0x1dfc44087390f3a 0x21a443082ad1416 0x1b12156c86d0662) (w 0x120421f846908ce 0x15e4041845100a6 0x3c40c242af8afa 0x25fc314806913ee))) (q (q (w 0xe0c429885d1662 0x247447b885f070a 0xabc36a83c1077a 0xdec30b84211082) (w 0x1632157c6e11676 0x2cc423c88530a8a 0x1b541f38567035e 0x1712240c6e11676)) (q (w 0x214c45386310c12 0xef448e885f070a 0x88c42e83090902 0x223c3fe83230412) (w 0x1f743ec87d70f02 0xabc43288f507ea 0x44c34286830cf2 0x21ac1bd84cd10e2))))) (q (q (q (q (w 0x21b428182ad0d52 0x45c198886901aa 0x247c42942af8d46 0xabc4f0853b0a8a) (w 0x3544368503055a 0xab6569833110d2 0x21841c58bad10a5 0xabe15686df06f6)) (q (w 0xcc632e85b50bf1 0x17d2072c0e501d9 0x144430b842112da 0x17e44a385f281db) (w 0x1aa408d886a8903 0x1b42266c113055a 0x15d435185238dbe 0x127c5e54629855a))) (q (q (w 0x23fc58a8451066a 0x19742f785750dbe 0x1aa443586a30c52 0x282c3bb8899055a) (w 0x14443a74335847a 0x44c34288f510ca 0x29ba314c6a910d6 0x2ff424f85390176)) (q (w 0x14ec36f88ff08a2 0x3b45f1865d17f6 0x18542d783350be6 0x15d43ed862910e2) (w 0x1aa4505886b0efe 0xab408b86a310d2 0x44c1ac85df055e 0x238a076cad3099a)))) (q (q (q (w 0x15343bb885f0e0a 0x282c1d383bd123a 0x25bc3d8892f08a2 0x21a4371868111fe) (w 0x276c4508a07099a 0x3b408b86150b5e 0x14441994117855a 0x2eb41c28852855f)) (q (w 0x1b8c49783bd10be 0x1f743c08a0b06f6 0x219408b887111ea 0x13344348a07055e) (w 0xab437181130d0a 0x3b61a28ad301da 0x217208bc60d1441 0xab61bd838911d2))) (q (q (w 0x45e3418679022d 0x10c2157c6150e55 0x2f9a199c7d90e52 0x12aa19ac38b038a) (w 0x1a1433c83f50a02 0x18a617e8ad6899b 0x1b8e02881db0279 0x1c1607380450279)) (q (w 0x1ca634186791289 0xf3a395c8cd07b1 0x242c2e2474f91ca 0x20fe28d89c48f63) (w 0x228622d801315d1 0x19e42e2880d0965 0x2d4a406c6850d06 0x50c0a381410dde)))))) (q (q (q (q (q (w 0x229e340836306c2 0x238e07380e10011 0x87417e860b1739 0x6e41eb48ff8cf2) (w 0xcbc121803b0e3e 0x1d3458289bf0862 0x204440787a30ec2 0x183c1fa81170a02)) (q (w 0x1c7e23c821d05fa 0x1d865d9832f11fd 0x20da47fc3990d81 0xcbc1e8491f8406) (w 0x220437e879d04be 0xbf433c831f0efa 0x24ee1498836925f 0x2024258831b0b95))) (q (q (w 0x1a1434186791116 0x25160ed80828637 0x1a1433c89190641 0xebc17683d0928f) (w 0x42c027808292db 0x25fa4c9c137027a 0x2c143d6823d0662 0xd0435186fd111e)) (q (w 0x218417e86a710e6 0x1d6440487ac936b 0xcbc1bb825f02de 0x6bc04183d70516) (w 0x24025813d0336 0x2fc3718933154e 0x26d43cf877d1356 0x214428a83570682)))) (q (q (q (w 0x1aa4435842101da 0x182c0fd86a710e6 0x250442d886105fa 0x217442f825510e2) (w 0xe2c1c4837d10a6 0x216c36d886106f6 0x29bc5a28a728097 0x2cbc4b581ff03ee)) (q (w 0x1d84438416f8b5e 0x21841a082fd02de 0x1aa443586a710e6 0x12e025885b0db6) (w 0x9e442f83a906c1 0x2fbc5bb88371276 0x1e643cd86e7096a 0x24a442981c507b2))) (q (q (w 0x3b442886810932 0x1a9c43988610682 0xcca371c6a910d6 0x14ec3d784ab083e) (w 0xe8c0658a4d0dd6 0x2b542808853128e 0xd0435386850cf2 0xcce43082550d52)) (q (w 0xccc434850f0dc5 0x217432585db07da 0x82410d820d042e 0x21442d78255125e) (w 0x1a9c439834101da 0x218417e86a910d6 0x24a2199c4790c1e 0x21a4371c8530a1e))))) (q (q (q (q (w 0x21c44a0871f066a 0x1b7c43682fd0666 0xd0435380ed10a2 0x1b6c354886b10c2) (w 0x12e025886510b6 0x1104128810917d9 0x108402a896b132e 0x24323b0c6150a2a)) (q (w 0x1adc57d47ad8462 0x8243cd85d7096a 0x214c0e2833507b2 0x214433c84991252) (w 0x1aa4435834101da 0x1b7c43682550db6 0x18543d6885d05ee 0x12c35388730b5e))) (q (q (w 0x15e45fa433590c2 0x24be35b8b45121b 0x24bc4ab89d90011 0x21d41cd83a7154e) (w 0x217436d834110ee 0x265e2d786150f5a 0x105c5378003062d 0x27fc5a286b9125e)) (q (w 0x2f0410485d70bb2 0x214c4cb879b096a 0xd0433c886915aa 0x1aa443587610db6) (w 0x21b412a80ed10a2 0x1eb442e82f70dbe 0x1a9c43985af0c2a 0xcd220bc8610096)))) (q (q (q (w 0x3b442884170a1e 0x114219ac6a910d6 0x1adc3278647121a 0x1ae649d897e882f) (w 0x217442f84170d8e 0xe2c1c4837d10a6 0x20da20bc86106f6 0x1adc5bb80090522)) (q (w 0x130425e80eb01c6 0x10542bc89f48ec3 0x193c3238bff08a2 0x2ddc363490d8d6e) (w 0x12fa497c3991276 0x9e405f883716ee 0x1b9c25a83610642 0xea41e987990f36))) (q (q (w 0x1d84486892f10be 0x214c0e28b0710ba 0x19e44348b571252 0x3b442886810d46) (w 0x21c436d88610682 0x1aa44358417066a 0x28a2340c6a710e6 0x182423c83f50a02)) (q (w 0x139c20d842110ca 0x191c2288579093e 0x1a8c33c86310c9e 0x39c53047618d06) (w 0x20dc14880090092 0x24361d186c712fe 0xf4c22d80131541 0x1f6c3ce816b0966))))))) (q (q (q (q (q (q (w 0xc843bf88810e02 0x36c2a2830105da 0x1a1433c81c515aa 0xfd428087d4925f) (w 0x13ac432856708f2 0x19e408484a11206 0x24323eac6850d46 0x1f5447c890d8822)) (q (w 0x25fc2b1865d0b6a 0x214c1d186c70a76 0x214414f8761125e 0x1b6c430834101da) (w 0x105c19a88710096 0x1a9c43986a910d6 0x22824cbc681094e 0x1e7415585cd12da))) (q (q (w 0x1df4440876b111e 0xc7c0dc81cd038a 0x88c31d8b0705ee 0x17361a086830cf2) (w 0x14ec2b187d51219 0x214c30b83a30d8e 0x21744978761132e 0x214434084a70b9a)) (q (w 0x1b6c430834101da 0x105c19a88710096 0x1a9c43986a910d6 0xe8c5fb87d49143) (w 0x1d8411488530012 0x173442e892f045e 0x214420b86811142 0x21cc430834101da)))) (q (q (q (w 0x1b6c354886b0d4e 0x105e19a88710096 0x105c340c6df10d9 0x11ec4258b28882f) (w 0x1c343f8803f00ea 0x107c55187b30f52 0x1edc3fd8431086a 0x266a03ac0ed0d0a)) (q (w 0x17145c282150196 0xc6c5e083210956 0x1d425a888b1012 0x21b41fa860908f2) (w 0x1454289886910ca 0x21c420b84f30a1e 0x1b6c0258259066a 0x214434286830cf2))) (q (q (w 0x21841a086a701da 0x1b02025c6a910d6 0x1ae4362431b8ec2 0x21a412a88710ec2) (w 0x2f6c429885d10be 0xdec1c5838906fa 0x21ac353887310c2 0x2b3212ac04b0d52)) (q (w 0x18c45a286730af2 0x8243cf85d70e96 0x217417b8be707b2 0x11e442d86150f5a) (w 0x214c43281c50666 0x214435189291836 0x1aa4435834101da 0x218436e82550096))))) (q (q (q (q (w 0xcd635388730b5e 0xa7c604892f10a5 0x218436e804b0682 0x114460c8008882f) (w 0x1e344bf89070816 0x5bc309884104a2 0xf1a23dc42112d6 0x1b545d284eb0342)) (q (w 0x15e424f85530a72 0x27642b184128343 0x6845a286bf121e 0xccc42d861513b6) (w 0x2b54429847b10ca 0x21a420b885d05ee 0x214435185af066a 0x1a9c439834101da))) (q (q (w 0x95402586a910d6 0xf1a0d0c8610dba 0x1b4c368828d0356 0x197432388371276) (w 0x241c42688b28357 0x2ddc54c84bd0842 0x25fc42943358932 0x1d8449786bf08f7)) (q (w 0x21740d5833510d2 0x1b740d088710b9a 0x21cc43083410d46 0x12c354886b0d4e) (w 0x22243a441a184aa 0x148c32e86611156 0x68443681ab8aea 0x21cc07688510d46)))) (q (q (q (w 0x12c354886b0d4e 0x1b4426f85f08343 0x19cc556887684ab 0x1afc36186310736) (w 0x954329865d12fe 0x185417b8ad510a6 0xccc20b885b10ba 0x143c43483410d46)) (q (w 0x144c43684790dba 0x21ac0d0851510ca 0x16bc07688510d52 0x12c15686a710e6) (w 0x1ec426642ad90c2 0x1c7c03a888b1012 0xab4438860907ea 0x1a0c33c86dd08f2))) (q (q (w 0x12c43083410d4e 0x2194287886909e6 0x684289886d0a2a 0x3b442886a910d6) (w 0x1d623984348097 0x6860f281d50105 0x4cc01480270bb5 0x12840048b45008a)) (q (w 0x8d42ed4029893e 0xb740414045881e 0x184c4b588f900a2 0x1b8402542ad8b5e) (w 0x214c04d8c008667 0x105e05f80db0266 0x23ec5bb83db09dd 0xe845b9897e886b)))))) (q (q (q (q (q (w 0x140455580db10a6 0x5bc432843510d2 0xf2419f88df1816 0x21ac0d5886d0096) (w 0x3b442883330d52 0x18415544358d46 0xcbc45384ef8c7a 0x1bf43b5825f14da)) (q (w 0x1df401a803b0dce 0x25cc10b8b9b0eee 0x21741a182f30c1e 0x214c432885b10be) (w 0x20fc5088395073e 0x19e443488fb1242 0x25bc07688510d46 0xcbe354886b0096))) (q (q (w 0x1b5404d857d0105 0xd0c55545cd87d2 0x219442d85010d07 0xf0448e82ad009e) (w 0x4ec09b80bf0b9a 0x6ac436804b1676 0x214419986a910d6 0xcbc21a86a301da)) (q (w 0x2fc341885a855b 0x17342be813311ee 0x12c35183e90daa 0x21ac19980ed10a2) (w 0xa427846838d52 0x9d448d86cf0bde 0x185402788f704aa 0x105c555834310b6)))) (q (q (q (w 0x13cc34183c1123a 0x16bc0258b3b055a 0x1aa443581ab10da 0x1a8c07688510666) (w 0x2aaa014c32f086a 0x5bc1a188650a02 0x6ac436804b10b6 0x214419986a910d6)) (q (w 0x5be19786a301da 0x246c13b80270011 0x2fc0b7861511ee 0x42c21a804b027a) (w 0x3b442880290212 0x214a12ac6a910d6 0x13c1d0816f01b6 0x20c197843505a2))) (q (q (w 0x1aa443580290216 0x12c59d80ed10a2 0x25fc36142ad8666 0x5bc06d88530742) (w 0x197418b81ff1576 0x1b54368869b077a 0x95427084dd09c6 0xcbc0148109055a)) (q (w 0x12c35186a910d6 0x16bc19980ed10a2 0x5be4488bf08053 0x21c449e88cf113d) (w 0xf2446f885b1282 0xccc59d81a10052 0x95602580ed10a2 0x2fc06d847110a5))))) (q (q (q (q (w 0xab446789aa855b 0x1b5432e857908a2 0x21ac43886a30da6 0x237c42d89410d52) (w 0x2cec0d080290792 0x12c07688510666 0x216a197c25510d2 0xc6c42e417582ea)) (q (w 0x19e4408878112e6 0x21ac0d5886d10e2 0x216c19f86a30d52 0x68401483c911be) (w 0x3b442883331676 0x217c1ed825510d2 0x5d4025832f077a 0x237c42d894110e2))) (q (q (w 0x2cec0d080290792 0x12c07688510666 0x19442be898282eb 0x1b4c36a83e70cba) (w 0x274c1c1885c84ab 0x9541de891d10be 0xab4429853b0d8a 0xdec1918991099a)) (q (w 0x203c39487810fb6 0x45c1fa860d1022 0x236c287886510d2 0x216c4a08175025a) (w 0xf2433c833f11be 0x2cec0d0802910e2 0x21ac0d5886d0096 0x3b442883330d52)))) (q (q (q (w 0x1af448f41178d46 0x38c54c83eb0012 0x7409b89030136 0x143c59d81a10276) (w 0xc5c0ff833082eb 0x24740ba810909ca 0x1b4c368869b077a 0x143c19a865d0b6a)) (q (w 0x5d6435886916ae 0x2fc42d816f1355 0x15f409e885d11ee 0xfa436a85cd073e) (w 0xa443886a307ca 0x21441998b3b0342 0x1aa4435804b01da 0xfd44a3416f822e))) (q (q (w 0x21941bd83430a02 0x13c02883eb10b6 0x12c09d84170136 0x14619980ed10a2) (w 0xdec05f82d10279 0x2504467831f0646 0x247402886790686 0x21b408b817502de)) (q (w 0x1a8c354886b0356 0x2cec0d0802910e2 0x12c07688510666 0x1f6c4c888648137) (w 0xc94023877f0c2e 0x214c0798223004e 0xdec1cf83a110ba 0x23dc4c983eb017e)))))))) (q (q (q (q (q (q (q (w 0x144084809b10b6 0x19e40b783c1123a 0x21ac0d5886d10e2 0x1aa408b8175094e) (w 0xccc59d81a10052 0x1a8c02580ed10a2 0x105c2a2880c80a3 0x214c31d86090106)) (q (w 0xe842be84e110ba 0x21b41f286d5073e 0x21941fa886b0356 0x45c0ba805111b6) (w 0xa443886a30d52 0x21441998b3b0342 0xc9204dc04b01da 0xfac1bd839f16fe))) (q (q (w 0x1e044d5885b11ee 0x1a1433c84b10fba 0x5820b7c3330096 0x214c08483a114ba) (w 0x5bc05f80db082e 0x26c1e083bd123a 0x13cc46d886507ea 0x21ac08b817500a2)) (q (w 0x68401488710d52 0x214402586a31676 0xa6569833301da 0x23a2025c40f12a5) (w 0xe2c18e4051873e 0x3b61778a2c8137 0x1a8410e83f5064d 0x158c0368184822f)))) (q (q (q (w 0x5be1cc8a4c82c3 0x23420bac1c316d9 0x36c4f741ab8746 0xbbc1ec41ff8a8a) (w 0xe2417783d084ab 0xb462a9817e855b 0x20a18dc64b14c9 0x2f22193c15313f2)) (q (w 0x22c0e7432f8712 0xcce0e8817a8663 0xcd635084b50641 0x25121d0c4a71229) (w 0x36c564440f83a2 0x29c26b44178d42 0xe2412a40a7892e 0xcce0a7833284ab))) (q (q (w 0x18ba21ac69f129d 0x1a1c44944718b62 0x2cc34d44cd8d3e 0x138e075800889bb) (w 0x15420386190881 0x17be17688d28b9b 0x21a233cc69d1311 0x88c18e468389ea)) (q (w 0x2d8401584c08d0b 0x1c2c1fe80408d47 0x1b3e1fe85ca8d73 0x2a1a386c64b11fd) (w 0x7de2fa85f103ee 0xab2168c15705a1 0x105238fc389141a 0x36c1904729804a))))) (q (q (q (q (w 0x1d8604785948e93 0x1b3a3d8c0e715dd 0xac220421f843e 0x36c51844198832) (w 0x1ac4b846cf8716 0x1f5624989c88f67 0x1ac11a897108a1 0xe6c52685530ac6)) (q (w 0x54c5ca8450901b 0xc5444e483f862a 0x57e0d1815e9083 0x1342367c6a10d9d) (w 0x102c2ee484b8a02 0xdcc0af8378909b 0x21de34f8b3282bf 0x17262e4867d0b9d))) (q (q (w 0x28222e7c211063d 0x222631d82f71272 0x37a168c39b05a1 0x29fa06fc2110442) (w 0xf52449c6a10196 0xf5617b84d1119a 0x1f5244ec0dd1551 0x22bc25647d58196)) (q (w 0x3741fe889d1143 0xff448c889c914f 0x7c4126489d81ba 0x55c2a987b083e3) (w 0x1b3e1a086ce8f63 0x22ae38b8b37063d 0x25c415a830b00dd 0x233e32383990526)))) (q (q (q (w 0x2b7a2ecc6150bb1 0x16c44c748e98936 0x8a4128827091f7 0x6ce0d988aa84e3) (w 0x2e7a486c03b1641 0x23f45e04919848a 0x32c5588892923f 0x3ac46e48938d42)) (q (w 0x15ac58f87989253 0x2c4a497cab5020a 0x2cfa172cab505ca 0x193c3634939896a) (w 0x175a4a2c563127b 0xfec25649478b62 0x254e2a98ba8929f 0x25ae32382930569))) (q (q (w 0x21d24b7ca390fb9 0xc409249898f3a 0x263e32486c68063 0xf4a4cbc55317e9) (w 0x2e3c4bf48cd919a 0x19ec4d7499b8d86 0x26d60068ae8935f 0xc0423e899f07ad)) (q (w 0x20043b0812487af 0x1d863ce87a10e6a 0x286417d87351701 0x158c4c7499f8396) (w 0xc60698030931f 0x532069c0250825 0x2f52296c52d0926 0x4f24dfc48f09ee)))))) (q (q (q (q (q (w 0x42c09d49c5809e 0x274e5cb8afe938f 0x9324edcb3d0965 0x8fc37749e183e6) (w 0x6de0db8a6893df 0x19e24fac55d1249 0xbb40d949f789ee 0x1e041e883d30602)) (q (w 0x189c2dd41b38f46 0xc8445786788c4f 0x1eb233cc4f70d3a 0x224bdc64b12f6) (w 0x47a4fcc18500d6 0xf62503c1bd019e 0x283618081c18382 0x11fa032c01300c9))) (q (q (w 0x115e337867508ae 0x12ca508c0cb0641 0x16bc3d64a218d16 0x7f616a81fc945b) (w 0xcda394c46b0e51 0xa419c4a398052 0x19362d9864c94bb 0x20fa530c1e51705)) (q (w 0x1a944d3483f872e 0x29a628d8adc934f 0x17624dfc6a5137d 0xe644b545d98b5e) (w 0x254e1cd895292d7 0x28424a2c3a31289 0x21642114a118d42 0x28760148a1c90b3)))) (q (q (q (w 0x2bd2303c6070e8d 0x8744cc47478052 0xe061c089b09333 0x2b124d8c6dd17ad) (w 0x16bc1574a6f8d52 0x1e3628a878c855f 0xab2314c6dd0c51 0xd3412a42ad869a)) (q (w 0x7fe35081fe84ab 0x246210fc69d043d 0xe5c3d84919868e 0x266e1d1899a8f63) (w 0x2b62410c0291041 0xa446a4a7f8052 0x188e358862291ab 0x2ed2554c6a515c1))) (q (q (w 0x1a7c5e24aab8716 0xc9e1cb8326955b 0x105a076c38901d9 0xd3438f441789ea) (w 0x26d604389b48e3f 0x2272444c6dd1111 0x1134467489d8d3a 0x96e014825a919f)) (q (w 0x20c24e1c0291385 0x7243b048318c06 0xf5e36e83d68393 0x247a3b0c353133d) (w 0x1b741ea491f8d3e 0x24be354892e87ab 0x6ca455c69f1155 0x119436241b38d3e))))) (q (q (q (q (w 0x8b418d499f88c6 0xc6e30b878c845b 0x188a0ffc4f503fd 0xd3c55546238c6a) (w 0x3b61a680ec8f1b 0x270a20bc029082d 0x7341eb49c38682 0x2aae06e8bbc87af)) (q (w 0x28b20d9c38b0365 0x18e44ed4a2d8c2a 0xe2c19049db87f6 0x238c4fc4ab181b6) (w 0xd243c18a0691c7 0x18b410285ba8f07 0x1540248b60840b 0x227c40c82f48b77))) (q (q (w 0x243601a890c9033 0x27e643a88e51781 0x702015c02b0011 0x3ac09141c185f6) (w 0xbee1c489f88247 0x186448089291519 0x38c2714929880e 0x27e6177889689c7)) (q (w 0x6f406688e707a5 0x12745b048e7869e 0x3341c58a30951b 0xf4a518c34f037a) (w 0x3344104ac58f32 0x2b362d585e29593 0x2b4e27888bf0a71 0x1e324d2c9a50639)))) (q (q (q (w 0x239a56cc2f70446 0x3344d24add8716 0x10d610e8434934b 0x2baa518c69f1461) (w 0x239412a4adf88f2 0x2b86080886a91cb 0x2bae27985110f06 0xbea578c8fb16ed)) (q (w 0x26b257ac69f0446 0xcdc19c824b0492 0x26e06d809a935b 0x37457dc2210639) (w 0x2b6e56d85d695ff 0x249a069c46b01a5 0x11ae0c1817f00d2 0x172a127c24f040d))) (q (q (w 0x14dc46b492794ea 0x2c1e080877891af 0x2c4e06a8a0b09f2 0x59a58ac18b177d) (w 0x1a2c33441678a8a 0x22a400884b10d12 0x4942b8859315e6 0x164e38d87f31482)) (q (w 0x2852334c579132d 0x97a105c20b0482 0x2eb2120c60b0432 0x189422849978dbe) (w 0x198a58fcbb10d82 0x15c2315c62b05b2 0x15c4579483d907a 0x2c960928a411152))))))) (q (q (q (q (q (q (w 0x22a2594c47d0b29 0xbf42c94b3180ba 0x1ddc35080d5069e 0x1dfc40087db0e72) (w 0xe441e45938396 0x24c4436483d95e6 0x164a59bc3a71667 0xd3c505837304f2)) (q (w 0x2c922c9c39b011a 0xc4c004800b05fa 0x214c1cd8aa70b26 0x1cf43fb814d02ce) (w 0x217c04687170dee 0x200438089bd07b2 0x1f6c52088810f3a 0x1ce408f80f90d42))) (q (q (w 0xd3c06a8a0b0efe 0xea41d783b10dba 0x27ca2c9cb37074e 0x8bc49d885b10ae) (w 0x11444b886470412 0xf2c1a7832d128a 0x7ec004880d00d6 0x214c1bd83a7154e)) (q (w 0x21741be885f0716 0x251422848578712 0x12d4191820912e2 0x19a442b811f0e66) (w 0x2a9c0fd800900d6 0xe9c429885d10be 0xe241c5837b069e 0x164c35080d506fa)))) (q (q (q (w 0x2ccc435459390d6 0x72c43648578a06 0x164e1d388570b26 0xe9c2c9893110d5) (w 0x164c1a78b128b27 0x185c51e887290af 0x216c432804d04e6 0x8f410485c30b82)) (q (w 0xc8c4d588ef13ee 0x222c3a5833b13ce 0x1cdc44c823b096a 0x40408f87310e66) (w 0x354014811306b2 0x203443884f90d42 0x217c55381fb0012 0xd3c1e4885310ba))) (q (q (w 0xf2c1c5838906fa 0xe9c42b837b079a 0x27d442f404d8b26 0x214c43686df0752) (w 0x13602681cb037a 0xf2e4838649121d 0x13421e6c50310d9 0x64c2b74593919a)) (q (w 0xe401989ac8b83 0x1cde36e8ade8b87 0x122242bc19d078d 0x15e456948cd88ca) (w 0x23342ce48ef893e 0x24c42ba8a71110e 0x28f6537886a919b 0x67429182df078d))))) (q (q (q (q (w 0x1ab44988575119a 0x253e2a1894e919b 0x28f2538c2231329 0x15744fa86bf119a) (w 0x21b24fac04d0792 0x1e6c4cd885d1822 0x2d32569c0d5066a 0x2b4a56fc1cb0dba)) (q (w 0x282a4fac85313ea 0x21b456f879b096a 0xd244fa86df009a 0x13c407a878293eb) (w 0x23aa569c04d091a 0x1e0c21280f515d6 0x1ab4026848d15a6 0x1e0e43986a70aea))) (q (q (w 0x170e43285c30249 0x127c29c836b0d85 0x233435f4ad38a9a 0x282c17b874e919b) (w 0x2b4c58f839910ba 0x1e0c4e4474f809a 0xc042f74783819e 0x1a341e789db0d66)) (q (w 0x20543d1888b1012 0x17f42d285e3103a 0x12345cc886710e2 0x219420d8439086e) (w 0x1414086859f11d6 0x129c089878309e6 0x194c06781bd009a 0x21cc35685750a46)))) (q (q (q (w 0x189432e88730d4e 0x61c0d384510c3e 0xf1c29d855b0a9a 0x1d3c42f88cd10ae) (w 0x148c16f81bd0792 0x27d449886ad0aea 0xf1e0268a3c821b 0x83c0fa410d821a)) (q (w 0x10040218283048e 0x1c2c37787a50e36 0x1fc43f787f30f56 0x3e4295857103eb) (w 0x163c53d887d001a 0x12b4503812509a2 0x1cd4400816702d6 0x1e743d087411116))) (q (q (w 0xf5c1e987990f36 0x1341e384c70dba 0x15141e680cf037a 0xd3c4fa810d10da) (w 0x15c400981f4801b 0x5ac26884ad0a56 0x7240b380a90326 0x231c43e8545171a)) (q (w 0xf344368a07024a 0x222c39a88010dbe 0x1e6c3ce87a10e82 0x1341a483d30f32) (w 0x27d436d80cf037a 0x15e4275400d801a 0x8bc3d94013893e 0x7ec228883f0012)))))) (q (q (q (q (q (w 0x72608088d4821b 0x4340e5866910d6 0x265c4a2886d079a 0x214c06a837b009a) (w 0x217c1c4885d0716 0x21220fac00d06fa 0x1e7444c87350062 0xbf446287610f32)) (q (w 0x21b41e686db0396 0xdec02689971336 0x7d406a802910b6 0xc6006838910ba) (w 0x34018838b10a5 0x6b444c888c801b 0x14f425489268063 0x15ec593404d8a86))) (q (q (w 0x361a4800c835b 0x23b20fac2251669 0x4044358b570a16 0x2972107c86901ea) (w 0xd261e982839136 0x21d21e3cb070641 0x1eec46142838506 0x9ec0db43cd8012)) (q (w 0xbdc09f83cf06be 0x2d1424d85730a72 0x84411186ef10e2 0x1d1c5e080d10186) (w 0x21a436f8883041e 0x2d120dbc3a9001a 0xd8c438813f106a 0x1e640db867b0d3e)))) (q (q (q (w 0x1e1444c84b50ee6 0x217c43583a91352 0x300c44188cd06f6 0x2f7c1e486df11a2) (w 0x6de006886902c6 0xc4c3dd80e51571 0xe6c3638b4513da 0xf3e1d383a910be)) (q (w 0x1cdc421852712b5 0x2fe4432850707aa 0x72c0068869098e 0x2b841e9c2f70dba) (w 0xbec07c80fd0422 0x21a41e786dd0506 0xf560b1800d17be 0x21b4440879d1821))) (q (q (w 0x88c5e04439836e 0xf3442f44a98d3e 0x21cc1b085af055e 0xf4c0f7824903e6) (w 0x8f4373886b0d5a 0x1e6407c810101fa 0x1b7460882831386 0x21c41e783d50cf6)) (q (w 0x44c1ac84390952 0x21a40b18bdf0792 0x6dc43681cb001a 0x6de42d885d0712) (w 0xaac27f805f1661 0xabe07a88208507 0x21aa1e6c50713b9 0xf2442f88cd0702))))) (q (q (q (w 0x3443485570dbe 0x219457688728703 0x21921e7c6190c2a 0x1ce430b811f09fe) (w 0x12a45e1877f10e6 0x9ba1e7c3cf10e2 0xb7416980090456 0x1a3c355866312ba)) (q (w 0xdac0ad8b510dae 0x2d143218573106a 0x1b7c2ab86c31106 0xec4141811e84df) (w 0x208439c876b075e 0x88c3bf877d023a 0x9bc43884a90d3e 0x46c066886b079e))) (w 0x220c318838106b2 0xf2408986df041e 0x6f41c6800d10d2 0x11d85ee)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222653386473476),(6,5704785945),(9,1108005919353659542),(13,129659803073003585993244677),(14,7969822190145161576581),(20,119),(21,108312969625746),(24,8377184869115462699887753913942072),(34,8707894651364685750405),(35,70124818809616195195641989),(37,8449581680390569140357),(38,484581366410975945239594519969484163399684),(40,140752857866413),(43,574464631308560197744541761668),(44,900812295256481924),(50,9887797135016103903245),(51,56825417187140972093513861),(58,99139628415845147576139784),(61,222654191878160),(72,1062181872851422762905601449992),(76,534854781291724614308432330888),(77,11363577191111296581661),(78,12819243169),(83,103367511405016790553763859),(85,15975249677297043800083),(90,14362566807),(92,1108009765093695635),(94,7859155233203050152083),(98,102762974726248130400165907),(105,116561655931021),(111,25389102585522427514757138),(114,117108861280405),(118,4722659241587187646484),(120,954848343355465860),(123,2190723092093302373044876547956761),(134,8043699253277296500893),(139,2048741273108432201381774860034068),(140,999920078253908122),(141,123709488275608),(142,557124097192628797690307911705),(145,8117540287063193231493),(148,70124191552762045392953493),(165,27202085455049552476389380),(175,65893393987040003075834002),(176,7564011834922329342085),(178,140753193574588),(179,703179261901438377002587602964),(183,125908846862509),(186,871548476862227118710610698257),(203,126940679326662691903455254),(205,7969822189595405746312),(208,106114550341785),(213,140751783960733),(214,990912328638914717),(217,130870942794665778460688413),(219,6346387062235469250585),(224,792320313167218020417991319569),(227,96718788228420167501291537),(228,3247018804227470467092),(231,29015916919841163728584720),(248,10847144907794660253733),(250,218259836411922),(251,74357498236005667501834405),(253,102815948365981),(254,11476992167),(255,1531277205459083293),(256,135254024446115),(258,126459139874987),(261,15237474508084322050083),(265,31435871794161591941177379),(271,107598235323386772274356229),(275,30224768984008544149979140),(278,125907236135075),(283,125355869667493),(285,3383639),(288,89464237146013418689732646),(295,68310876637340193592213667),(298,11806492703663564595232),(301,130870942862219772871278633),(304,10920940921525390065672),(312,70126220726139199461548168),(342,11806492703664705478697),(343,5571439161905947017236),(358,130870278536229392593797158),(360,986391133470040212),(365,70124745022643749386526856),(368,71939609518613187676946601),(370,53171716242298510430349063273033695277),(376,732891937394493123879929782280),(378,170431215026217),(381,38689906165061298604580900),(386,7121285482900595490973),(392,797232803100295327),(397,8523364146487770816665),(403,463042169349179571497212215443),(407,11068532868722635128873),(408,29015916919841163728584713),(409,56826413320329801267052684),(410,1878047777884667924),(420,38688024583653881836470294),(421,6288240259220576134634052308353044),(447,792320313167227029267520266281),(456,986391685037916307),(464,958549),(475,2361467000100271407120),(476,106115691405456),(483,287228688692243461210017832980),(485,1153049063459692749),(486,32156158460481401055048560387659639382640016171028),(491,29319845722916825541836817),(518,1053968221517553861),(519,95668317429913),(523,3579091736499086475293),(524,574473094970082794893888233608),(538,11363649248705536000041),(548,222658218901580),(555,7464758668539899471348813013581840),(556,102762974708232082422341652),(559,126941195970631135958433804),(565,544750443698973227946163257492),(568,1071986469458714794),(573,15705284636),(576,74357719596934553090203814),(596,1387164214929883181),(598,12544200349672429617172),(602,3416373),(614,37178453918299658996088868),(616,106389051208817216156344352),(622,1108009765093679251),(625,117108861247637),(628,999917878962077846),(631,90672277539926908315402269),(662,10404346509174138716187),(664,124826092304153396034289690),(694,3813588059839979251777158209390528901083693060),(706,765082006706194044333961977876),(713,21269615554097774468550931097403719712),(733,564565947767651419570452988041),(736,1576312652513886231),(737,421996662018590272462828342284468344791060),(740,13134568226422339960868),(742,69218973125754597615673497),(743,11363716799950966071331),(748,1040457421158686884),(763,8781690628810659405990),(771,463926291855646742),(785,15495746963707577983021),(787,1067479570826682530),(788,13577299087540454170665),(789,16040902827),(806,1031441426414936227),(820,120410953179293),(821,1837521430901375006),(828,30528587061584316651208724),(832,2105440),(833,116554742833239),(834,11363649245956555513876),(838,15385134061507276718162),(849,68916741670855888258506900),(858,1801507478027583546),(860,982954919705807997295122317321),(871,4722749324576260620317),(881,118211795427356),(883,3383611),(884,213862125879372),(885,216056316706820),(886,855787295844180131),(887,218255339962372),(888,220459195646028),(889,124521868339641412000743429),(890,224852409729028),(891,224853215133712),(892,217706389553168),(893,21270041497080665636292930020198449222),(894,3481897),(895,213858098855952),(896,3514653),(897,3547417),(898,65288783381671362860032133),(901,3252489),(902,140752857817261),(904,3219725),(905,3166831054731258442075770483596567635896172548),(906,15384953866938338148371),(907,215507366297616),(908,15827675724707367387155),(909,220455168622608),(910,15237379914348661735443),(911,4722888936164709212201),(912,886400735277397600362400571449),(913,128452426897000134244384806),(914,124825649438156246720266278),(915,70125113998062017867710609),(916,125357748953229),(917,106692426240240859199438880),(922,3449113),(924,3514649),(925,84628386370167903757770777),(926,3219739),(927,15237560108917600305234),(929,11585104753182292533274),(930,3547421),(931,522453294862483476),(932,11363716813695129944093),(933,3481969),(934,3514697),(937,3252519),(941,3449129),(942,2531625),(945,3219755),(947,3023149),(949,3481901),(951,3547437),(952,3514711),(954,3449161),(956,93392766444406249623830548),(957,2531629),(960,3547445),(965,257522661258232982507394220054),(966,4722659243236119519257),(967,3219781),(970,8523395679932774949014),(971,1837526928593756245),(977,3547457),(978,216061149134924),(979,25390246441303525124358148),(980,3252551),(981,3252549),(982,1044961022799356073),(984,8080516172533395038341),(988,886396201288984132901940011026),(989,12550824068),(990,986391133604241540),(992,131403519107230),(993,990909029164671124),(994,217710416576588),(995,69219046800125506727731340),(996,527418073226944026499817291912),(997,224307486343244),(998,1067470223769706644),(1002,3394597273063037272083),(1003,3449173),(1005,3514709),(1007,11363577188362517512217),(1009,255044061096568095640633548868),(1011,1112493574183149722),(1014,124826092412252982304612434),(1018,1108014716319056050),(1024,3514721),(1025,8191327264458147430550),(1028,3416421),(1029,3449189),(1030,1031427130616160389),(1033,3383655),(1035,3449191),(1036,463926291117604905),(1040,4279923881266620055572),(1041,65893984296366659362726035),(1045,9445800448056345723067),(1048,316945899502057398890404642889),(1051,129758144553130),(1054,3925105395631968277063454785862393397046878217),(1055,8043699253277296402579),(1056,1108009767845453971),(1058,70126147164364328548991108),(1059,111225898257474693447917609),(1061,106389051208815566888902688),(1062,8707908163812029923461),(1063,116558433329173),(1066,12886278201),(1068,74357719574409957548286118),(1073,125357748199465),(1075,15302557813),(1079,15906586797),(1082,11806492703664705568813),(1083,13134568226422339960873),(1084,8449599696438547857609),(1085,871548476862213607912668135453),(1086,106390194929467784553562141),(1087,1612345848116297775),(1088,3449141),(1090,3911115109376611991556),(1091,105565935583377),(1092,30528955996465791177695268),(1093,3416405),(1095,3481957),(1096,2924853),(1097,3247009800328629911571),(1098,1697253593662491852804),(1099,21269757464107774800830190233114116104),(1100,3383607),(1101,2629943),(1102,3726638666391285596165),(1103,169331569164329),(1104,11400502217102437416980),(1105,11363716822491222966317),(1106,11363716799950966071337),(1107,3726656682439263846405),(1108,21762362033678585266511876),(1109,762601591790601034439581736976),(1110,990910679572750483),(1111,2793781),(1112,391859900852150280),(1113,9076798002144061595846),(1114,13208395738412560998441),(1115,3449175),(1116,129756667805853),(1117,9076798002144061595798),(1118,96718788228420167501324313),(1119,10403119255),(1120,9076870067985375895718),(1124,9076766475296261218454),(1125,2629933),(1127,71031291763858686661066884),(1129,3911115109377417396240),(1130,3246906197743642001428),(1131,122606016749714),(1132,2548009),(1133,119310501748822),(1134,69219378967641615043338372),(1135,101716168220736),(1136,119310501748820),(1137,544750443182392329141432295570),(1138,11400664334041954459680),(1139,38688024583653880494268441),(1140,120411020501140),(1143,9076788996594074173592),(1144,990912329042010260),(1145,574473093789329028645026594948),(1146,12544240880419607224345),(1147,106114751733918),(1148,8781695141208057897161),(1149,129207985799332),(1150,93393799678285097522987044),(1151,140753327579309),(1152,8560320698775009566884),(1153,8523368657784919367830),(1154,96716463916148333211942944),(1155,17181548741),(1156,17181802589),(1157,17180762205),(1158,2693409303788806881289),(1159,1062977070912282820),(1160,128657693294749),(1161,105014837387408),(1162,1736821),(1163,1535791248634576916),(1164,1333122118912909348),(1165,8560118009301034098824),(1166,12953575568),(1167,31435797993673399112007716),(1168,14295769245),(1169,49852094148566569341403767552728121356),(1170,140752253837469),(1172,69218973125754595669475481),(1173,846779546229489727),(1174,287233524985799711289470386196),(1175,2596388616234613258316957971054623),(1177,12819325072),(1178,1441187618846277664),(1179,316932297315487604913238966292),(1180,1878047777616068628),(1181,1062978720179380397),(1182,120960037912749),(1183,8707908163813708046537),(1184,15301156901),(1185,1607848842672668708),(1186,13758734493),(1187,1062978720246833316),(1188,111225898257474694588792849),(1189,13577290084191100739601),(1190,767553957406803569929403629572),(1191,102762421346443917250895892),(1192,8560248627436069265541),(1193,986391133470040204),(1194,8707921674610912297129),(1195,1062976521021759651),(1196,990912329042010308),(1198,8560320698775009304709),(1199,1040457422299799716),(1200,120410819035284),(1201,9445602264932320223377),(1202,89464311009555304971272200),(1203,89464311135656095007449124),(1204,1396172513494892585),(1205,1058448728581841060),(1206,11806492703664571351087),(1207,1535791248366141460),(1208,1058448728380440716),(1209,11363716799401210257449),(1210,33618195315699561233697305711845743784661994733616),(1211,32038231518424479794610180),(1212,8560320698774203957381),(1213,9445777926762022674601),(1214,128655344099495),(1215,15705284765),(1216,8707903660214080315556),(1217,106114751766686),(1218,96718788228420168508088352),(1219,102762421346442267177754644),(1220,15495841518406615892013),(1221,106393699810843989130215456),(1222,7221379649562506678158901750562836),(1223,125907840237725),(1224,12544240887016878317597),(1225,534855083523274103454310801556),(1226,13134568224771998818340),(1228,486445391383232553),(1230,12953559068),(1231,140751515787452),(1232,1004422576154566802),(1233,4280108551391599239188),(1234,217895582867718631256053981192),(1235,13208332683068834390054),(1236,1396163717401870361),(1237,169331569008660),(1238,767558491468922935147178885124),(1239,12544339963460102823956),(1240,11806353092076122865681),(1241,3800475185030400983044),(1242,2804112281281264459785),(1243,131403183644834),(1244,122060489269402),(1245,11363716802699946557460),(1246,287228687696101253636583227400),(1247,12618036868861838139465),(1248,29319587342394054225895432),(1249,4722659250934311600160),(1250,65288783422205408773832849),(1251,65289927187891973579284616),(1252,27808540860944496229548052),(1253,9445602264933327020201),(1254,70125113957525223174881433),(1255,84628054391824970695213064),(1256,213857293451268),(1257,4706088540011644592320335716614277),(1258,103367511445551387431854150),(1259,1040434329870999715),(1260,8707908163813707686021),(1261,7221379653189394876017876119691284),(1263,9076798002144061571095),(1264,10847144907794861588519),(1265,8670406613290803642398),(1266,111225898257474694588997680),(1267,103367511405016791560798230),(1268,62870636635070971071570060),(1269,125355600224293),(1270,8080529691580627828893),(1271,1787951594671849476),(1272,9076798002144061104275),(1273,287233523251769735715261546516),(1275,12544240881519320178708),(1276,21269757464107774800816679434232004616),(1277,70730314827175176548343986),(1278,1108009767241310371),(1279,8560320691077555454115),(1280,8670825501388973645981),(1281,65289410679062857581273236),(1282,9076770979996205891679),(1284,13134536690777708666916),(1285,1387155418501283865),(1286,96718788228420168507957265),(1287,2089306090804246212805057210253320),(1288,1387155418501283859),(1289,742796666782169733297973993489),(1290,124825391170226766032961571),(1291,89463204128345290686365721),(1292,693275741697817789794676277265),(1293,140752253845613),(1294,382826861463543830),(1295,32040113307019469654212612),(1296,102762974757775526815367188),(1297,140752858030285),(1298,131407546204334),(1299,881448370804924729788666847273),(1300,19275996696640531701773554442528407620),(1301,1603340847884836905),(1302,127008962355369),(1303,463926291654320148),(1304,4722821382170298523673),(1305,316947711304168647370045915156),(1306,3345258796717459880927393157022775789674954756),(1307,94905178115550791399088147),(1308,170428463513638),(1309,1445719256087330852),(1311,1062976521022054601),(1312,102762974748767778006278164),(1313,13134604256868827963428),(1314,217710617993306),(1315,118790096327347690239860772),(1316,102762974739760578751537172),(1317,693275137234948523123475161108),(1318,125908846870701),(1319,8377477000597060416286307802914836),(1320,274849892356353988269101416452),(1321,96718788372538105765756957),(1322,96718788372538105564430365),(1323,106390194929469984314990609),(1324,140752253886492),(1325,107598678076773038303813667),(1326,170428463513622),(1327,693273020434064475570141560849),(1328,7121204404911619604625),(1329,732891939054749633958316810245),(1330,1062975419295498403),(1331,140752186736797),(1332,959382182840967301),(1333,11437512784544570662953),(1334,89464347826477860947042339),(1335,391859900986654745),(1336,13134568224771998818349),(1337,1062976521022021796),(1338,3726688208735562776580),(1339,59489889687644719326815724927050891286),(1340,107598678076774687773073476),(1341,106390194929469984315006999),(1342,107598678072269438676475945),(1343,4722659250933506244630),(1344,217707530641424),(1345,102762974726247580644352020),(1346,59157542118928731860879056489618776132),(1347,131402915176610),(1348,462803294968590797753475126438383119925264),(1349,1153056760309203119),(1350,68916741670850387210559620),(1351,2662665),(1352,4280108551391330803753),(1353,26295833830209098598187012),(1354,3911101602428839280644),(1355,117659757953175),(1356,77379665161544558309949640),(1357,31435871731112846224048153),(1358,33249297426078882578497577),(1359,31435797948646748888309785),(1360,3166831054731319291781066349023288816226664452),(1361,3247009808024942485509),(1362,128654404575399),(1363,855787295844049043),(1364,124825649622825824359620630),(1365,216059739389973),(1366,3984960646212246503465),(1367,855786745484255386),(1368,11363716813695465488413),(1369,792320314347832162433349648415),(1370,96718788372538105631539231),(1371,7859258841836089974932),(1373,9076838541686392299686),(1374,125905692565650),(1375,10920801290145732263961),(1376,693275741697817783197606526996),(1377,93392213042092835504160793),(1378,124524082079557739306483744),(1379,2810165),(1380,35061136435336151965048854),(1381,77378373745326615426236561),(1382,108203214782565496453390406),(1383,140752186941628),(1384,111225898266481894111969325),(1386,38689205278860139456495645),(1387,111225898266478043942223913),(1388,4722821382169157672985),(1389,71335183677961896250147016),(1390,4722659250932700913689),(1391,11806353092076257116185),(1393,990910679707459780),(1394,103367511432038939215175750),(1395,117658348609685),(1396,22971287808256118655918084),(1398,2089303612808067779309399911350292),(1399,66497856833785376934101125),(1400,1031445824998506660),(1401,106390194929471083826978848),(1402,4722821382170298744877),(1403,7221379650771543236786418746949652),(1404,7969822186295729070103),(1405,11363464596172071665669),(1406,99135717634043377827258376),(1407,11363577188362517585925),(1408,8560118005452541960325),(1409,13577380155632751337513),(1410,10920927385987966115878),(1412,15906725932),(1413,128452168759698135313883144),(1414,32040113316027771239383056),(1415,122609909031058),(1416,792320314347832161333569462289),(1418,84628054283738580041015316),(1419,1112507869512106132),(1420,125909316518055),(1421,12618036865013413126169),(1422,765078077697293807589167513618),(1424,1512808670923533189124),(1425,1765463836863447070),(1428,106390194929469984315015185),(1429,11953940565911115702281),(1430,13577380158383140773897),(1431,8523427204579470934178),(1436,8560081976655388672039),(1440,999920078253367443),(1441,94905178124557990855155738),(1442,15906676954),(1443,11806492703664705601577),(1444,1031417234474549380),(1445,125905424130194),(1447,2892085),(1450,13134604257418516668452),(1451,14160674900),(1452,70126146975193350909526149),(1453,1787953793560887300),(1454,8449545644995675234437),(1457,954875284611965077),(1458,107598235323386772274618404),(1459,32040260867454665727688722),(1460,886400735277397600362400522263),(1463,9076870068535265927331),(1464,195719982784557),(1465,140753260814524),(1467,15705284821),(1468,8707894644216182374533),(1469,8707894651363880632489),(1470,841834289289466077568756686868),(1475,534854781291796676850608128145),(1476,99135754568064471178723396),(1477,99135717674576324699168836),(1478,84628386433218297735618580),(1479,140753260478637),(1480,140753327841493),(1481,8449581680390569533588),(1482,8670816494189718904986),(1488,65803276479368473149804095735186456606),(1489,11274756121),(1491,3579060210200505417757),(1493,8449599694786998206597),(1495,1265544484398333972),(1496,17181548732),(1497,38689352762739087586492457),(1499,1396170314471637030),(1500,31133566376633557022220324),(1501,10201243669),(1504,1387172461267091492),(1505,56631627358253),(1507,1387172460931424297),(1510,9076798001594171441305),(1511,21762361988639290457923588),(1512,11363464596172071837716),(1513,2596420807511079679725942440591392),(1514,846786653983331405525146026057),(1516,129757137559725),(1518,14832803868),(1519,14831747100),(1520,8449599696438547783828),(1521,747653619948109896),(1522,316947711304173150969673318432),(1524,125908846870572),(1529,107598678076771388835045412),(1532,1031445275377049801),(1535,990910679573217413),(1537,140751784075421),(1542,96717644530287598515912736),(1543,96717644530287598515912729),(1544,96717644530287598515888153),(1546,8191345281055679996051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2485729,get4 s2485729 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2485729 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c13f86570e45 0x1fc43f786ef0f4a 0xcc07c8571075e 0x49408f8a4b107a) (w 0x1b742838af305ee 0x9be2038af0841f 0x14fc107427f97f2 0x6f428384d110fa)) (q (w 0x1e84400879f0dba 0x30443ce8735171a 0x9fc432420f871a 0x824438886b041e) (w 0x3343c68ad9171a 0x1b74608879d0e6a 0xe3417b811d10da 0x34434885d10a6))) (q (q (w 0x21e208ec85b036e 0x12641e6886504de 0x5965c78164836f 0x2e4422884b911f5) (w 0x192c51181b70d7e 0x21c410487351002 0x28c4473879d0f42 0x46c43686dd15be)) (q (w 0x3341bd81bd0226 0x217c1d481ab10a6 0x3443481650732 0x21c430c897a8237) (w 0x13fc34f886d10ca 0x4040e4882109fa 0x21ac356811a841f 0x217c06683a9041e)))) (q (q (q (w 0x6f40b2837b0732 0x216c08e81ab10a6 0xc8208dc00d10d2 0x143421241ab8ef2) (w 0x106c3048b88841f 0x14341f688ef10ca 0x130c438886f09e6 0x9be52686c7097e)) (q (w 0x4364a286690219 0x1434092883d10c9 0x4c39c880109e6 0x14e419088bf0efe) (w 0x21bc34f85250af2 0x44c0b786c710e2 0xe6424c86ad098e 0x13ac10784f08027))) (q (q (w 0x24ec1bb88bf11ae 0x2ddc35b88230526 0xec4009855f0aa2 0x1b6c08983a7075e) (w 0x1ab436f886d0396 0xe6400688690932 0x2dda009c8530716 0x192c0b78b79119e)) (q (w 0x239c518820910e2 0xe2c1cc800d10d2 0x334009420f90a6 0x1b6c0868853041e) (w 0x13cc28685c28027 0x21c451681b710e6 0x26ec18e869f0412 0xa40e5800d10d2))))) (q (q (q (q (w 0x1e6c25a87991132 0x1e84400879d0e6a 0x4361d4837d15be 0x214c5ef83a304dd) (w 0x1dd408680bf019a 0xdf41d48adf0f3a 0x1b6c089801310be 0x126435686df10da)) (q (w 0x23ea009c00d10d2 0x2bbc3dd410d8462 0x214c4f680e502ae 0x21bc34f83210716) (w 0xe640b78bd910e2 0x165443d89e2836f 0x6dc29d8bdf16ee 0x12d43fe83990dda))) (q (q (w 0xea4399873510be 0x47c1d383af0762 0x3443481010392 0x21ac36d84fd0396) (w 0x21b408e885b0026 0x220dbc11b0dbe 0x2f60fd8157017a 0x217c1be83a90691)) (q (w 0x44c0878101017a 0x1024435800d10d2 0x6b447489610a42 0xe8c363886f0936) (w 0x2fc066885317be 0x21b40e58013036e 0x21a408d86db0dbe 0x474006811310b6)))) (q (q (q (w 0x2f62f0866c8027 0x2bb2087c645128d 0x874131411b8202 0x64e0c98a5c823b) (w 0x274a04cc0990271 0xbcc12040218042 0x112c2278650835b 0xda416b8298836f)) (q (w 0x9060098850841f 0x9be0e2838d07b1 0x9fe1498305056d 0xa0e1118383063d) (w 0x1bba16bc6551599 0xe5436043058286 0xda63d587ce86b3 0xbae17f82eb11a5))) (q (q (w 0xbfe34f88fd0649 0x172a1b5cac71635 0x169451789650856 0x1bf4306821d0d3e) (w 0xe064d5877d111e 0x65a1e6c69f1145 0x15ac0a084d9116e 0xf3e0668b8c832f)) (q (w 0x1e2a1e9c6530ce1 0x85c12f43d5883a 0x7c612e81f08813 0x18fc155845b0b91) (w 0x112e5e188708873 0x116e1a281011591 0x24a430c895d1691 0x11ac03587ba8a0b)))))) (q (q (q (q (q (w 0xe02235c1570306 0x7941dc43818686 0x13b2291c3eb07c6 0xaaa276c4a10212) (w 0x8cc02345278ef6 0x10743aa81f0808f 0x3c04588a900f6 0x47c58a82c70696)) (q (w 0xcec4f383230242 0x8ec3c087031352 0xa43e987dd1132 0x2682007c10101aa) (w 0x1864426407b8a6e 0x127c2bc84e683e3 0x139e2d789808697 0x2692295c10b0269))) (q (q (w 0xb1c198458f837e 0xe2c1ec418b8316 0x6c408f4331838a 0x143c25f459581fa) (w 0x1245ac45c38932 0x17be1aa85228bc3 0x9da306c2fd181d 0xcc232bc05506aa)) (q (w 0x146c2e646df85fa 0x1bb61d188b88b9b 0x1c0e36e872b09a1 0xaba395c39f171d) (w 0xee2157c4e9074e 0xe5429183e5061e 0x2bc03d43b986aa 0x1cde1c28748815f)))) (q (q (q (w 0x1d061c580db1391 0x1d3e1e6889116e1 0x177c30e4761871e 0x10962ef84248c3b) (w 0x109a30dc5df0c35 0x16bc43944278bbe 0x16d62da88728b5f 0x21ca2f5c5eb10e5)) (q (w 0x17d443945f18be2 0x17ce2f988728beb 0x95a2fcc5f910e5 0x177c33142578bbe) (w 0x184e30988728cc7 0x21ca30bc61710e5 0x1abc43946158c2a 0x1aae35588728d5f))) (q (q (w 0x21ca2dbc5b710e5 0x1984439465d8cba 0x108621088728cc3 0x21ca128c25110e5) (w 0x94c43945ed8bda 0x1dce481887284a7 0x21ca3bcc97510e5 0x255c439477b92be)) (q (w 0xb8617088728f07 0x21ca3c5c83710e5 0x28fc43947b394e6 0x1fc659788728f9f) (w 0x21ca40ac90f10e5 0x2aec439481d91f2 0x17de2fb8872906b 0x21ca41bc9d710e5))))) (q (q (q (q (w 0x120443947958f2a 0xc6e18d88728903 0x21ca41ec93b10e5 0x7dc43948439182) (w 0x9c6138887283ef 0x21ca2ecc5d910e5 0x177c3134849945a 0x21365b788728c4f)) (q (w 0x28921e5c3cb10e5 0x177c01048578bbe 0x139e27388728043 0x812315c5df0c55) (w 0x33456042058bbe 0x21ce1c78bd08bbf 0x220e24c86af0d35 0x1c14781fb02bd))) (q (q (w 0x223618789e882bf 0x93e1898295049d 0x984160808d179d 0xcec17a819112ce) (w 0x23612283430052 0x64611d881314ed 0x17a2130c02701dd 0xd0c54842958656)) (q (w 0x22de1c283249147 0x2f1c3aec75d1231 0xf3245fc2170712 0xbcc20448c18712) (w 0x1a161c786848813 0x22e22f7c3950bdd 0xe1418f48c38736 0x141628d8504918b)))) (q (q (q (w 0xf861f086bb07d1 0x1dca20dc41b0bc5 0x108427646bb8a1a 0x231e10c8a088ee7) (w 0x2732466c5af0d35 0x16cc00448cf86aa 0x126407184c091a3 0x8ac11984270012)) (q (w 0x130620389290b9a 0x25e22e6c1e51389 0xda423f48d78c32 0xae21b4c45507fe) (w 0x20a22ac2930c8a 0x45a181c30b0606 0x146c46e4117891e 0x85c4fc4645880e))) (q (q (w 0x239e323883c91bb 0x19c21e6c38f0799 0x217a475c77d0e96 0x10842fa48ed9806) (w 0x19243e748ef8d5e 0x23e6321893e8f9f 0x21b228bc51710d9 0x78c43646e58dca)) (q (w 0x155e2ab886c83c7 0x21b228cc51910d9 0x77c436455d8aba 0x15662ac886c83bf) (w 0x21b22adc55b10d9 0x15d443645558aaa 0x15ce2b9886c8aeb 0x21b22bbc57710d9))))))) (q (q (q (q (q (q (w 0x121443645978b2e 0x120e241886c890b 0x21b228ec51d10d9 0x144c43645118a22) (w 0x142e285886c8a27 0x21b20f4c1e910d9 0x1534436454b8a96 0x153e2a7886c8a9b)) (q (w 0x21b20ecc1d910d9 0x7ac43641d783ae 0x79e0f3886c83d7 0x21b22d0c5a110d9) (w 0x166c43645998b32 0x16762ce886c8b37 0x15fa2cfc59f10d9 0x1604243457f8b02))) (q (q (w 0x122e2c0848a890f 0x1592290c5810a41 0x16040f645658b02 0x147e2c0851e83db) (w 0x282a091c51b0245 0xd3421a4581868a 0x12a61c484a8886b 0x2232141c69f0505)) (q (w 0x14543b9486d83ca 0x17361aa85cc8ee7 0xf3a446c63b14e1 0xd4439d43cf868a) (w 0x23f63528bd48e77 0x1302481c3411561 0xd4c30644c18a36 0x243e1a08af48c1b)))) (q (q (q (w 0x1d021a4c3410691 0xd3436f47418682 0x249e34f831e8dbf 0xf1a0d5c3450355) (w 0x6d40cb43c7868a 0x3e1a2800e832f 0x1b0a494c6a71359 0x118422849318aae)) (q (w 0x1662220c4430882 0x24fa230c59b013e 0x168249dc6130b5e 0x7ac2cf45558aaa) (w 0xb9c33a493f890a 0x2b0c43949478cb2 0xd461a882f3042e 0xc42077c16301dd))) (q (q (w 0x8f43bc43118102 0x255e5dd88688ef3 0x256e24784f7095d 0x2624afc6dd13c9) (w 0xad24b2c5c3115a 0x1f12323c2910c8e 0xffe1ff89678f56 0x21e21a8c0cd06a1)) (q (w 0x2f024bac49b0a96 0x5241b1475d8eba 0x26d404383ad146a 0x21dc21c801104f6) (w 0x223c08e82a70556 0x1df437386fd0ed6 0xd3426684350eee 0x7ac0414149843a))))) (q (q (q (q (w 0x6641bb497983b2 0xad404989128333 0xeb455942b58576 0x50c0a38884875b) (w 0x25ee2ad86be9227 0x11424c0c0851251 0x265e2a6855b8ab6 0x223c2e483690ced)) (q (w 0xebc1e843698e96 0x2ad458886f905d2 0x266e2ab86be85d3 0x5e00c80170639) (w 0x6644588091509 0x2402167c2cf04ad 0xa419d48098c32 0xff4510821e9203))) (q (q (w 0x196c33840d981b2 0x6ac04583b6843f 0x1dfc39c85950242 0xcb416380cd0642) (w 0x48611188888117 0x4f2163c6f10fe5 0x235a1dbc0550a36 0x146c43c48898466)) (q (w 0x268618381a091af 0x269624b810309a9 0x280a0acc15906ed 0x155c45649ad8a3a) (w 0x94447749c58a32 0x76c19348ef8b6e 0x2a9c49983c3078a 0x1662193c39701c2)))) (q (q (q (w 0x235e28c88d70912 0x16824e6c51d0911 0x12142cf49d3890a 0xa7c1d249d783ce) (w 0x277624e8008874b 0x278e0f381d70105 0x27960de80cd1465 0x21a24d1c3831345)) (q (w 0x14cc2bf49e989c6 0x15428e813a93db 0x27e646d886493eb 0x17fe2d285ff16c9) (w 0xfc61f8863f1451 0xd8a31fc1af15e5 0x5044694a038d0e 0x1e945914a07828e))) (q (q (w 0x17e2504c4591492 0x15342ce4a0b8846 0x1a043614a218ae6 0x268e34f89a2944b) (w 0x28b60ff80db122d 0x1df43ed888f15ed 0xcc00d4a2f8efe 0x2a6200dc05f07ee)) (q (w 0x15444ac4a318aae 0x154424d8a9892b3 0x179c08189b2947b 0x8ec409819113aa) (w 0x71442541918d52 0x1b7e36e86de9097 0x240247ac00f11e9 0x185c47749b3848a)))))) (q (q (q (q (q (w 0x297407a8a6091df 0x16cc189869a947f 0x288e3408a228b67 0x1b62524c7530df1) (w 0x39c3dd4a4b8cba 0x157451242d185a2 0x25b41d888aa944b 0x1e8c1c581b3141a)) (q (w 0x73459441b38f02 0x29c61d88338949b 0xebc5db4a7394f6 0x204c44c887f0496) (w 0x25d628b897494ef 0x69629b81a50afd 0x19421dcc9a10771 0x14de2da86c11762))) (q (q (w 0x21424d0c25304d9 0x24844304a858a0e 0xd840c7814a9243 0x111c14086b106ca) (w 0x63e1a288508297 0x21a2223cba310a1 0xbe44a449219242 0x4dc02c81389293)) (q (w 0x4de4f185a080b3 0x12ac24984911109 0x2a9e29e84aa9523 0x2ac60dc81cd0e2d) (w 0x1be2559c50b1165 0x1be255cc6ef020a 0x14a447e4abb8762 0x125611d84950e7e)))) (q (q (q (w 0x1a12201c9670805 0x1cac5bb4685819a 0xe7c42e49678d86 0x18c431d86c11583) (w 0xa6416a85f29587 0x1a845164299936e 0x12ae27a84aa85ab 0x1e62516c3c306e5)) (q (w 0x2172563c96d14ee 0xef436948ff91fe 0x2b4e49986d8959b 0x1a0445984370b31) (w 0x155c57186ad0aea 0x16662d58622886f 0xd4c0e582fd0e05 0x246c12b43538a0e))) (q (q (w 0x8c6118885c8a0f 0x2eba2d5c385174d 0x2e9a311c3cf019a 0x126c43c48b3871e) (w 0x2b7e2a7855a95b3 0x10ce2198b2b0861 0x19b20acc3bb02b1 0x1b1a161c6770586)) (q (w 0x91c51c43bb8aae 0xb141af42478766 0xecc44c86e71472 0x2b8e36e8ad495c3) (w 0x244a575c6eb1561 0xe0c3a74aef8d62 0x223444882828e9f 0x2bc651789ba9123))))) (q (q (q (q (w 0x2bd65d082ed0df1 0x2b42423c63b108d 0x11d41f84ad185e6 0xe7e1cf896687e3) (w 0x191634a8a690c89 0x2b609d80ad0279 0xa8c31e891306c9 0x209432042a3870e)) (q (w 0x254400446418dd2 0x1dcc210861711de 0xacc42e46e98d5e 0x64e0ca81928567) (w 0x65616482cb1471 0xb2610a822512ed 0x221dcc3b90bdd 0x17be24c88ad17fe))) (q (q (w 0x17ba145c28b10b9 0x2bf432d45ef8a1e 0x1e944698827165a 0x118c24448258cda) (w 0x1be2231c59f0b36 0x135a2cfca81032e 0x30424b80ab0fd2 0x27342ce40ab8286)) (q (w 0xecc55188a88fd3 0x116c45881bb0362 0x123c0678385078e 0x22c616f866288b7) (w 0x2172178c03705e1 0xe7442e4397872e 0xc36186885c873b 0x2172185c30b10b9)))) (q (q (q (w 0x8a442e4235846a 0x8be117885c8453 0x21721ccc39910b9 0xaec42e464b8c96) (w 0x8e614f82388577 0x217211bc29f046d 0xadc42e464f8c9e 0xae615c885c856f)) (q (w 0x1c214dc29f0535 0xc2442e4071853e 0xe8e1d1885c8613 0x2172147c28f10b9) (w 0xa7c328406b80d6 0xa46148885c8ca3 0x1ca149c29310b9 0xac442e4073853e))) (q (q (w 0xa36146885c8563 0x23ca034c06910b9 0x25c442e48f3853e 0x259e14f89b692a3) (w 0x21724b8c98310b9 0x2af442e48239046 0x26de14f8aa49307 0xe424e5c9cb10b9)) (q (w 0x1f1c42e4391853e 0x1936326885c8f8f 0x21720fdc1fb10b9 0x8b442e47ad8f5a) (w 0x20fe41f885c845b 0x2172406c80d10b9 0x25ac42e47b18f62 0x25164a2885c92d7)))))))) (q (q (q (q (q (q (q (w 0x2172424c84910b9 0x238c42e49cd97b2 0x1c36386885c91c7 0x21720b7c16f10b9) (w 0x43c42e4aa3972a 0x436086885c821f 0x2172437c86f10b9 0x11ac42e416582ca)) (q (w 0x83e14f820e88d7 0x217213fc27f10b9 0x1cac42e483d907a 0x20de41b885c8e57) (w 0x2172138c27110b9 0xc0c42e4a019402 0x1bb6376885c8607 0x21720afc15f10b9))) (q (q (w 0x115442e48e791ce 0xc4614f831088ab 0x217215ac2b510b9 0x191c42e4045808a) (w 0x24f649e885c8c8f 0x14da193c32710b9 0xa7c0db4537853e 0xa6614f8298836f)) (q (w 0x217214fc39f10b9 0xd1c482405180a2 0x11a423684bc873f 0x1342d48a9090bb) (w 0x17244c685cb0c72 0x12ba026c69d1486 0x18ba064c4930192 0x23d22d4c5b90522)))) (q (q (q (w 0x23d627f869f091e 0x29c213ac50704e9 0xdac2c04507820a 0x3ec060811e86d7) (w 0x1d61f680748183 0x1832010c0050041 0x160634f821d1476 0x278a460c4b51181)) (q (w 0x1ac43f6490585be 0x1fb65908b048d63 0x1dce47787730011 0x266a35dc4990d75) (w 0x277455b498d8d02 0x1f1e14887c69477 0x83a538c6e51335 0xb0451c4a918406))) (q (q (w 0xafe0ca866f057e 0xb0642f821d1189 0x13ba0f1c1e310a5 0x3b2277c2f3042e) (w 0x13ec5c540ed838a 0x2be057859c918b 0x214a2acc55910a5 0x2a961c789219242)) (q (w 0xd7a55acab50df1 0xa8454087170282 0x1dca55ec2e705f2 0x127455b47738d5e) (w 0x38e203850501c6 0x2a92205c40b0635 0xfd4517449d8712 0x6260c48a5c8a0b))))) (q (q (q (q (w 0x11421cec39d10a5 0x64c4864a2f9612 0x1d6c40084090b22 0x1e8444b80c71132) (w 0x71407687990f3a 0x14ec2b0885304de 0x214a44bc21708f2 0x2b041f540e981d2)) (q (w 0x22d45e34aa58612 0x1d5c3ac8813096a 0x22d6122849d0812 0x2ade02780ad170d) (w 0x1b0a57bc1df10a5 0xdec582c8530aba 0x20443c0831f079a 0xf3610e869d118e))) (q (q (w 0x1102224c4490ec9 0x2df2220c4210696 0xbfc3bf868b0fb6 0xbfe1fa869f064a) (w 0x1d9624c850d1725 0x2182463c65f081d 0x7743218b090896 0xa5c34b88c70c5e)) (q (w 0x9a409c444b881e 0x2b4c17084df09ca 0x12042fc85f31266 0x39c349804904a6) (w 0x1a5c463844b03b6 0x12a209cc40f052e 0x2184438885b11ca 0x4e44998a8b0db6)))) (q (q (q (w 0x6bc34986431612 0x231c31781db03ba 0x4e620782970d2e 0x229214bc2d3056d) (w 0x77443042d391ca 0x2454169885a881f 0x114453386db0712 0x4e40d7898f101a)) (q (w 0x103c1cd81dd10aa 0x1ec44a2845085a7 0x22043ce8c0c8897 0x27ac17b8389063e) (w 0x77c0d782d310ce 0x112c20781dd10aa 0x1f3432842d38272 0xb4c46185611756))) (q (q (w 0x4e407386990896 0xe241a08be485a7 0x1b4234802d0412 0xbdc02480e70ca2) (w 0x1944225406d90ce 0xe6c09c897f0d8e 0xaa446583d8881f 0x9e404c833f0712)) (q (w 0x24cc33483770a3e 0x2584207888905ee 0x55c0c1805b004a 0x39c18a869708a2) (w 0x1240ed81df035e 0x249436d844b05a6 0x4e44bf86c70c62 0x1f3403640998736)))))) (q (q (q (q (q (w 0x39c34c8099131e 0x1b1c22582d3035e 0x25fc49286db0736 0x1b60ee88610272) (w 0x266181822f0565 0xae4236895108a1 0x6140bd853506e2 0xe5c03580e700da)) (q (w 0x1a5c14b862e8273 0x1ac0bd83711612 0x112c03680e7072e 0x21c4303886483bf) (w 0x3d405a851510b6 0xd5c41e87050266 0x20c09c801f046a 0x112c584827f03be))) (q (q (w 0x1b40bd83710132 0xe5c03580e70666 0xd9c1b78066803f 0xdb40be40679266) (w 0x138458740b5830a 0x207209cc13d0266 0x20ac36041df8c2e 0xe4c03386e1046b)) (q (w 0xb440b0845104ff 0x39c03688610726 0x21940908870852f 0x18ec293412190d2) (w 0x21c41c482230952 0x16c011802511f6 0xbdc168816108a2 0x39c0368297003e)))) (q (q (q (w 0xdc431740238736 0x8c0c2817b0d6e 0x1a5c03382350d92 0xb441cd816108a2) (w 0x173a011c0e700da 0x2ac441d86eb0f02 0x1c0c56387d50cea 0x21942fd850108f2)) (q (w 0x216c438888913b2 0xd0417b88bf1786 0x245400588690712 0x194c31286c70a76) (w 0x8d452586d90db6 0x7c349869700ce 0xe6c0b084510046 0x7e03682d101ce))) (q (q (w 0x15843e180250169 0x7e03680e7003e 0x7e00f839b1449 0x114400f827f10c1) (w 0x1b4168839b02c2 0xc54189800901ce 0x2d0c13d8a06803f 0x33c527402386c2)) (q (w 0x169c31b85c680cf 0x9f4140888480db 0xa1c0a38448816b 0x266a0b0c36106c6) (w 0x2b7c429417b968a 0x9fe2a98852846b 0x2192143c1fd0c5d 0x2c413042978c1e))))) (q (q (q (q (w 0x1a12130c1f901ca 0xd0c42d42a99746 0x6160c2885285a3 0x28da031c71100c5) (w 0x1be446986ef0502 0x7fc4c889f885a7 0xd9e1a283208667 0x24821b6c0cd10e5)) (q (w 0x4ea1b7c0cd01aa 0xa2c51643718352 0xe5e1cb88528517 0xeb2207c3a9066d) (w 0x2d6c18f43ad86fa 0x11263508aff1422 0xa9c152863d15d1 0x2ba42228288854b))) (q (q (w 0x1c5c3b18923054a 0x23dc0ea89c68513 0x1544fc88df0cae 0x24ea152c4c70852) (w 0x111614b8605168a 0x7e425389e904c1 0x126c34d896104c3 0x16bc355877b088a)) (q (w 0xa5e14b8605080e 0x33e06781bf02d5 0xd0c10b82f31259 0x143c2718992888b) (w 0x2212225c3550342 0x21c2234c0d7018e 0x11b634f891502f6 0x297226fc3af14d5)))) (q (q (q (w 0x137c08a80371576 0xcea01bc3470052 0xd1c08a803713de 0x133c20f40378052) (w 0x7c4998aae822b 0x20a19dc38b10a6 0xcec0a784cf8516 0x214c00f838906f6)) (q (w 0xcee1be885f0716 0x76c0fd837b11c5 0x214c19d885f064e 0x24441c4837d0716) (w 0x217c0ed806912a6 0xdf41c588530676 0x2ee442d43278712 0x239c42a84df90e2))) (q (q (w 0x260c1d382e30606 0x280441f82b70412 0x11341498b0912a2 0x217c00f8953064e) (w 0xcec03e806903b6 0xdf41c4837b0792 0x214200fc38b10a6 0x22e403ec869001a)) (q (w 0x7ec072846a864f 0x11442a9807d10be 0xdec1938b090c9e 0xe2c429837d0712) (w 0x2514517401f803e 0x157c49e40e58dda 0x82420388fa83f7 0xbf449b887110ca))))))) (q (q (q (q (q (q (w 0x904066858106a6 0x71436d818f10a2 0x27341dd88ff0a76 0xe640fd84511612) (w 0x9060728853003e 0xd3c00982fd13c9 0x244c23b8b02864f 0x9e40a1878b12ee)) (q (w 0x1b9c3a5836106c6 0x83410d87990f3e 0x187c00f8add14a6 0xea41a780131612) (w 0x2c244c683270cf6 0xc9e27d84d08287 0x1b74429814310a1 0x394584885f131a))) (q (q (w 0x9742f241438482 0x286409280ff14a2 0x13cc060887b0bbe 0x16bc5fc887910d6) (w 0x1cec2ed88650d2a 0x1cd4400840d052e 0x824106821b1026 0x1e743d088710cfa)) (q (w 0x1604519878d0f32 0x217c00982fd0c1a 0x6f436d801f0052 0x214c4c6834f019a) (w 0x193c2af88510d7e 0x9040a1845108a6 0x298c1b440e581ca 0xbf4306860b157e)))) (q (q (q (w 0x22043ce81c70dfa 0x7c21a821d0efa 0x18c41a78013094e 0x50e325885110e2) (w 0x2fca0dec64b10e1 0x1b5409f83a71406 0x183424d85730a72 0x2204373888f0f3a)) (q (w 0x87435587770efa 0x6f434f8aad086a 0x154400f81430db6 0x21441a7801301ca) (w 0x1604340413f8c62 0x217c1cc86c310e2 0x154400f864b027e 0x21441a7801301ca))) (q (q (w 0xeac1428722827f 0x3fc5498a5104ba 0x286409280c1110a 0x13cc435887d0bbe) (w 0x1cec4328ad917f2 0x83410d87351002 0x1e743cf87a110e2 0xbf445e85810f1a)) (q (w 0x1b6c42f81cb019a 0x2e444e6898d10a6 0x7c009813f0dda 0xd3c07285510a4a) (w 0x21a408980c190a2 0xdc46e40e5801a 0x3440068869052e 0x85c00f89370186))))) (q (q (q (q (w 0x9543cc889905de 0x3941a780130dba 0x160443840378396 0xdc1a78013003e) (w 0x2a4c0a28718806f 0xb141ff87a7152a 0x21dc0368a5b10d6 0xbc412f832f0872)) (q (w 0x223c28b843714c6 0x1df443286fd0ed6 0x3341b683510efe 0x18c41778217003e) (w 0x263407281b708da 0xdc340800d10d2 0xd3c00988710c16 0x214c0a488ec80db))) (q (q (w 0x7c438860b00da 0xd3c00980e505de 0xdc4c686310d02 0x1d2036c00d10d2) (w 0x166c51084c309e6 0x1d7c0b681710e9a 0xf41a88a1710a6 0x155c10b829710ca)) (q (w 0x25d424d86811262 0x190c22885731372 0xdc4c6806d1446 0x21a400980e505de) (w 0x212a009c00d069e 0x7c2a28749169e 0x25b455a40378d42 0x1b644d8874807b)))) (q (q (q (w 0x111203ac64501c5 0x1814434891501b6 0x1b0458489968187 0x2a5c05c40d18d86) (w 0x190c23840b98222 0x3962ad86be81c7 0x7c207fc2c513c1 0x7c5e041118466)) (q (w 0x50e2d888f8827f 0xad20a4c6a11205 0x14744eb409d813a 0x5c635489a482db) (w 0x26ca0afc31302bd 0x113c3e341b78686 0x71e00f8b46837b 0x1d220e5c01f1385))) (q (q (w 0x7c1a441f18d42 0x86e36e8a4c841b 0x2b42119c491154d 0x182c42342418c16) (w 0x97634f82c084ab 0x141a142c38f09dd 0x1a8439b42b58d52 0x33e2a280ce8583)) (q (w 0x2eca12dc01f04b5 0x7c48f42f1803e 0x3e27c800e865f 0x2aa19dc01f0eb9) (w 0xd1431140ab81f6 0xd2634e89da81f7 0xba206cc69d01b1 0x1a9424a42e9868e)))))) (q (q (q (q (q (w 0xb2611182c8868f 0x16821a7c34d11b9 0xd040d943538d02 0xda61a188b48367) (w 0x2321b6c3871579 0x13e422d408d843a 0xe26354859e86fb 0xa8a011c3870045)) (q (w 0x143445d42a38c6a 0x54e0a988528717 0x214a0aac15510a5 0x544429414f829e) (w 0x5ce0b9885282a3 0x214a0abc15710a5 0x38442943ab8ac6 0xe4e1c9885281c3))) (q (q (w 0x214a1cdc39b10a5 0x76c42941dd83ba 0x7860f0885283b7 0x214a073c0e710a5) (w 0x5e4429406b80d6 0x5de0bb885282f3 0x214a034c06910a5 0x74442941d383a6)) (q (w 0xeee2a7885283a3 0x214a1ffc55d10a5 0x5fc42943a38746 0x60e0c1885282ff) (w 0x214a0bec17d10a5 0x58c0ae41818302 0x1be0b1806e82bb 0x3ca039c16300e5)))) (q (q (q (w 0x58c2b240f382c6 0x7b60b181ec886b 0x20920b1c1630749 0x22c436a42c38586) (w 0x10d435f43a58da2 0x10e624280a2886f 0x108a20dc41b09d1 0x197436885f90aea)) (q (w 0x123c25544458b6a 0x11ae0a98aa288b7 0x2562236c6530dad 0x69436c447187da) (w 0x125627f89ce834b 0x81610286270571 0xa3c0af815706f1 0x1564262428f872e))) (q (q (w 0x15cc1d244ab81d2 0x13962a588f089c3 0x13a610e894310ed 0x602277c0e90b85) (w 0xe2c401450780d2 0x126428586ad0aea 0xd540ee83ea8717 0x261c1c789168a17)) (q (w 0x217a293c22301b6 0x153e434886b0b56 0x5622a9c5b713f9 0x20622780810536) (w 0x5664db89670be5 0x217a2adc005062d 0x1aac369455d8706 0x15d43568ab28ac3))))) (q (q (q (q (w 0x15d435686d08ac7 0x160644089268acb 0x2a322cfc4bb16c5 0xe6c36145a78006) (w 0x1dca2e7cbdd0b57 0x2224004440b8816 0xb3c2f044a18942 0x17e2167c0051602)) (q (w 0x1796355865d050e 0x2192302c5790a41 0x612303c8710c12 0x15d436a4609835e) (w 0x188e2bb88f68c1b 0xdd2034c0690105 0x53e1e28397029e 0x2b2a313c30f1239))) (q (q (w 0x18ac355463583d6 0x18de36b83730daa 0x2a0a237c46f0575 0x15fc36a400f801e) (w 0x19a642c85f88aff 0x3e06a86a1001d 0xa76002829d0131 0x572147c313051d)) (q (w 0x16aa34bc59b03ae 0x234a350c3ff0d02 0x19844f146a58d66 0x1c164bb83608ddb) (w 0x53c14580690309 0x71c0c583d880d3 0x1bf43ce826304be 0xbf400f877d1102)))) (q (q (q (w 0x7c089889f0317 0x13a20e3c60b043a 0x182c34f828b87ea 0x1c6600f889e8e23) (w 0x1b12222c6ab0889 0x17fc11e8445046a 0x1df437e888f04be 0xbf4305821d0e32)) (q (w 0x1b6c43287110c62 0x21c41d1801f038e 0x19c43298668838f 0x16842cd84730aea) (w 0x28ac2d186ab07fe 0x182c10e869f0b8e 0xffc1d186c4846b 0x71c28e82350c62))) (q (q (w 0x62c36d874b111e 0x1bf412f823d0226 0xbf457b87190efa 0x71e438860b043a) (w 0x15662ac83a30d85 0x62c36d81c710d2 0x44c10e860b0e32 0x62e42d887110c2)) (q (w 0x21920e3c7810951 0x71e0e38811111a 0x8d22d0c65d0c5d 0x1d2c12f823d0c76) (w 0xa0c3be86fd111e 0x147434086a110be 0x21c410c8af7038e 0x182c43841c785de))))))))) (q (q (q (q (q (q (q (q (w 0x266c31884e8846b 0x146425583ed0d02 0x62c11a81c710d2 0x218400f88710d3e) (w 0x1a042ac418b90b6 0x12ae0098850838f 0x62e0c5855990c2 0x216c0c5834d10c1)) (q (w 0x166c48286d48317 0x17fe34085750aca 0x10403b808f043d 0x45a03bc709104e) (w 0x45e435886501b6 0xe7a10fc39901a1 0x87c42f874715f2 0xbf408e802f06ae))) (q (q (w 0x22043ce801f0d3a 0x26c3be86fd01b6 0x62c4388235043a 0x1ae437c439f90c2) (w 0xad412184e91426 0x7c006869d0c76 0x27dc3b587771132 0x97c3bf87db01b6)) (q (w 0x1df437e82ef023a 0x21ac1cf821d0136 0x21840c58871046a 0x13cc28e8116873f) (w 0x62c438801f073e 0x87404d411790c2 0x45e08b88688137 0x1a2c259853b0bfd)))) (q (q (q (w 0x144c35683f50b96 0x8743bf87db01b6 0x26c3be869d111e 0x137c3ca409b90ca) (w 0xe9c16f80830216 0x144c35685650daa 0x15d40b68871043a 0x21c411a809b05fa)) (q (w 0x21a408b88610316 0x26e430834d0d02 0x278c041899713a5 0x45e28e86610cba) (w 0x21a4006809b10a1 0x31c38e409b90c2 0x1a2c469890d028a 0x115c31c842f0b96))) (q (q (w 0x20b432d866f0cea 0x70437b832d0fa2 0x1e7412f82631486 0xec437e888f0e96) (w 0x1ddc3be8881075e 0x1a7c19d889f05e2 0x51617e821d003e 0x11420e0c3991261)) (q (w 0x2c2432784e908e2 0x1a7c28c899b0c62 0x182c0a286db003e 0x14642ab84c4828b) (w 0x51431d84e907da 0xb7e34f860b003e 0x12f434c820713b9 0xfb416f80eb0aae))))) (q (q (q (q (w 0x289c27482790b46 0x51411b863b054e 0x1dac447825f047a 0x146444f877d0dfa) (w 0x7c34f82fd0c16 0x26c0c58871043a 0x12ac430834d10c2 0x1a5a04dc85b10c2)) (q (w 0x5162ab8519138a 0x133a0c5c1a713e9 0x2c120a7c397029e 0x392103c6810746) (w 0xcdc11e85f30b6a 0x45c43786d3074e 0xa434085770ae6 0x265c2cd40e58d56))) (q (q (w 0x1b4408b865d03ae 0x1a04355861701ca 0x2f448040e58a3a 0xfec081847f09b6) (w 0x1a742e385c503ea 0x17f42d2848f0052 0x5a403284b2817b 0x18e446985410a5e)) (q (w 0x1f4438780bd0c66 0x283437b86ff0df2 0x1dfc3ed87010476 0x1e743be874b111e) (w 0x7c06d86791102 0x17f453b8899056a 0x1a7424785a50e7e 0x1960a487770052)))) (q (q (q (w 0x1bc426587470d69 0x18e433285410bc6 0x12c42e284b30c66 0x1dfc3ed881301b6) (w 0x1cfc2fe877d111e 0xa434e848f0b4a 0x19aa05ec1490eee 0x283403286f70a52)) (q (w 0xad4440879d003e 0x1cfc2fe8a771132 0xa434e848f0b4a 0x2212032c1490eee) (w 0x1acc0b4c1030492 0x22643a386b1081e 0x8de01485a50e7e 0xff411b821f10bd))) (q (q (w 0x39403280bd07f6 0x21ac247867910ca 0xd0406d801f0d3a 0x81c0a487771132) (w 0x196340800d10a2 0x3d42d285fd0835 0xe9c4cb88210cba 0x159436a85ff0ca6)) (q (w 0x19435685750a26 0xd040a487771026 0xa400f820701b6 0x3442886810d3a) (w 0x26c430886910e2 0x9ec04481ce80cb 0x1e74350885f126a 0x22643884a91102)))))) (q (q (q (q (q (w 0x1b543698577022d 0x225205ec6ab0d02 0xce416281f30206 0x17405e83a7066e) (w 0x2234432808900be 0x223c15a82a70556 0x1ddc3be88990ed6 0x88c1a08bc30952)) (q (w 0x18ec0068851003e 0x22635482f710e2 0x1b4408b81d70315 0x39634086ab017a) (w 0x21a4032808910d5 0x2f0c32e408990c2 0x144c2b285ff132e 0x1a0443880890d5a))) (q (q (w 0x2184434800d10a2 0x5144dc400d80ca 0x304032c4510ae6 0x71c0e08b090c9e) (w 0x166a044c6811336 0x3a42e7817d00f6 0x14644e2855715ee 0x1984232813680f7)) (q (w 0x94422285f90ca2 0x1a541f684c509c6 0x108c3038a310b92 0x1a044cd863110e2) (w 0x17fc04d88610112 0x342ab85190d56 0x21341e28116826f 0x48c30b80bd0012)))) (q (q (q (w 0x16c03d8163026e 0x1aac3b5888f0556 0x88c2548bc30efa 0x266c318855710e2) (w 0xbdc340893106f6 0x344e288610112 0x3643084ab0136 0x193c58481c100c9)) (q (w 0xa2a032c6811336 0x1ee438886510c6 0x3d4080838b10d5 0x26e1d389a88113) (w 0x20c22884850aa9 0x19742bb857312f2 0x1b9436986d50cc2 0x1b4a08bc5170d56))) (q (q (w 0x8a091c6ab0cba 0x1da41b082850502 0x8642c084cd0f22 0xd5442841378c76) (w 0x2ada0a2c8f707d2 0x7d42e5418b86aa 0x10b4215868b1502 0x5c426a84d90072)) (q (w 0x1aa408084ff092a 0x78c1c983e68383 0x3fc0a08a48838f 0x73e1b0836304f6) (w 0xe4c36a86930c6d 0x7643e041e38dca 0x14e20ecc3e507c6 0x126c2728b4102ba))))) (q (q (q (q (w 0x80412b41f38a96 0x97e356860c843f 0xa0637283db1609 0x1b14590853b01b1) (w 0x21ac43781050206 0x24c443485750ae6 0x1ec4cb8a1a8517 0xa2c368816d0cba)) (q (w 0x1f6c44786ab066e 0x4dc41088191132 0xe143bb877f0efa 0x8d412e80db0052) (w 0xcfc42d886710d2 0x24c448e8085074e 0xef442f86e507b6 0xd6c438800d0502))) (q (q (w 0x5b64cf865080f7 0x3463728ac101a1 0xf34434425d801a 0x20c24183530a32) (w 0x15dc2b9866108a2 0x1b543698865132e 0x266435580bd0246 0x21c442d82f30c76)) (q (w 0x340f4825d0dca 0xd645d8865084bb 0xa2e31286508503 0x1ee19f807b04b9) (w 0xd6a16fc72b132d 0x2ec4145407b80f6 0x1f6c033428b8d82 0x13e43bb877f01ee)))) (q (q (q (w 0x21a415482f30c76 0x2192033c85b10d6 0x21a207bc85b06a2 0x14ec154c86b001e) (w 0x1b0c3728ac11262 0x1b94560835510a2 0xb7e37282de86a3 0x3c628380f10309)) (q (w 0x21a443285050581 0xa74078885f019a 0x13cc28880970c0e 0x11842ce86311612) (w 0xefc1ef82df0d8a 0x97c1de83c1123a 0x2b0449883510aea 0x214419f86e510e2))) (q (q (w 0x25e006807b06aa 0x3c64cb89a30cb9 0x14ec154828b0ac9 0x24c404b835510a2) (w 0xb7e006807b0dca 0x21ac434855d14dd 0x1674312816c86a3 0x1b141a885750aca)) (q (w 0xe9c1de83df05be 0x24c404b835510a2 0x5b6006807b0dca 0x1b940f18623038d) (w 0x20840458a1c838f 0x40427c8223071e 0x71c066886b10d2 0xcfc1e4887106ba))))))) (q (q (q (q (q (q (w 0x219c04b835510a2 0x5b412f807b1262 0x2c12045c00d0dca 0x23d41be41c78dca) (w 0x217c0f1c86b10d2 0x5b412f808b038e 0x1b94438893110ce 0xd544288259067e)) (q (w 0x78a045c00d00f6 0xd54428833f10ce 0x1ec12c899d10be 0xf6c12f839510e2) (w 0x5b600686e50116 0x1b5443285670381 0x45c11d8739111e 0x1ddc3bf877d0d56))) (q (q (w 0x334141874f1042 0x97c43580890d3e 0x217c0b681178dca 0xdec4ce839507b6) (w 0xd5442880970116 0x34438833f00f6 0x614057818080f7 0x8d409b408b87fe)) (q (w 0x21c442f838710b6 0xc3404283a7012f 0xfac05080950116 0xef448e81eb00f6) (w 0x22e168800d0dca 0x76436b85970d85 0x22c050c6e507ca 0x25a045c07b001a)))) (q (q (q (w 0x2674560885b0686 0x2141d3808b072a 0x97204bc00d123a 0x2b02057c09705a2) (w 0xe544ce885f00ce 0x1a7c372809704be 0x22c057885110e2 0x21441a28117001a)) (q (w 0x217c560837b015e 0x340458395133a 0x1582033c09710e2 0x2474050408b8cc2) (w 0x2b9a04bc6e50c6a 0x27d44d685770aea 0x223c446886501ca 0x36c45b89a30efa))) (q (q (w 0x2472050c2230d3e 0x15dc2ba81450316 0x21a428c85570b36 0x217c0f48aa50142) (w 0x21441dc8097133a 0x19c03d88710dca 0x14442cd40a1801a 0x159444880f110ca)) (q (w 0xd441a288690aea 0xe5442f8ac10dca 0x25c1d3899d019a 0x1b544d186aa815f) (w 0x2bc1f488f70aee 0xe5442f8ac10dca 0x21c404b899d019a 0x3403d80670142))))) (q (q (q (q (w 0x22434f8ac8815f 0x26741bd83a7068a 0x1ec033809710e2 0x39600680af0142) (w 0x1b5c36a88570d55 0xfa447b83070aee 0x1b940578a7101ca 0x2be033807b001a)) (q (w 0x22c43880cd1345 0x217c057897907ba 0x26740508ac1072a 0x1b9403d8067012e) (w 0x76c0a7400d801a 0x61425c802c80cf 0x282a03dc12f0262 0x1a204bc6950932))) (q (q (w 0x162444e406780ce 0x196c56b86750082 0x1c2c523882d0922 0xba41ec87170dee) (w 0x1e741318a431622 0xec437e888f0e96 0xbc43be8881075e 0x7c1a6869d113e)) (q (w 0xbf430586dd043a 0x21c410e869d0676 0x2192020c00d10c2 0x12fc41988e112be) (w 0x182c17e80e90b02 0x21444a0801f0936 0xd34006887108a2 0x1b1c3188b0917ba)))) (q (q (q (w 0x1a61d18bdd03f6 0x7c36f85810f39 0xd340068871043a 0x2be34c8a688143) (w 0x21a443080a100d1 0x23043ac40418082 0x11dc16589b5023a 0x95412082ab0372)) (q (w 0x20cc3b482ad07b2 0x182c31d85810f3a 0x7c10c82ef0dba 0xd344388041001a) (w 0x10643080a110c2 0x106020801310c1 0x1642034c09f0915 0xad4264894d08fa))) (q (q (w 0x244c43e86dd0a12 0x10442d409f86be 0x7c0fa8af48083 0x1ea408a40a1875a) (w 0xf452e84310b16 0x1e6c3c287b70ff6 0x7c34f801907ae 0x6623c83f50a02)) (q (w 0x7d417f80dd0099 0x1f744088233148a 0x1361fa85010d3e 0x108422180690269) (w 0x145429540698a2a 0x76c0e8808281cb 0x2a54359868c81e3 0x18cc31c85bf148a)))))) (q (q (q (q (q (w 0x15430b8440822b 0x140427a886510d6 0x1ac3dd411789e6 0x19e0ab80670306) (w 0x38607380e10011 0x384033886f1399 0xe8c14788e708f6 0xb642fb8410825f)) (q (w 0x26414e802d12fa 0x2660358049045e 0x1ebc53a841f1451 0x1a7406e80cb0dd6) (w 0x642a18af107ea 0x21940f783f508f2 0x1a7436e87730012 0x4c643583a90682))) (q (q (w 0x4c204cc0e70131 0x54404c87730c0e 0x127c2bc853902aa 0x217c006887110d6) (w 0x185c59c40998a4a 0x74420881cb0606 0x8bc0c2802d035e 0xb6073806b0092)) (q (w 0x854098c6b11109 0x29d42e2832f100e 0xfd400c88930a86 0x7c014869d0dba) (w 0x5161a0889d0752 0x1b3436482e10105 0x60c29c81db0562 0x240aa84a302fe)))) (q (q (q (w 0x185c02a830304e2 0x7440a8817e829f 0x5540a786c282ab 0x2c2423d886f0746) (w 0x40c2a18130829f 0x1d1c4e481ef0eee 0x1a7405f80e11376 0x123c44e801f0052)) (q (w 0x181c0a241318682 0xb4098814f10ca 0x11ec2928099091e 0x193c584886f022e) (w 0x3436e88710c62 0x217c1d488690746 0x218402086ab025e 0x21940ef886a805b))) (q (q (w 0x4fa04cc50109ea 0x1343d187810142 0x1a7436e801907ae 0x7c1fa88930752) (w 0x37453a40198682 0x1f140fa82ff065e 0x224c00c853d0a86 0x21c4432860707ea)) (q (w 0x28200cc341003e 0x12d43cc813f1422 0x103c0e687851132 0xa434e86dd0396) (w 0x1361d48341003e 0x26424085f70031 0x1aac30f85b50cba 0x21c4006804d047a))))) (q (q (q (q (w 0x6423d86c68033 0x104097885f005a 0x1f443483a310c2 0x1084278401990c2) (w 0xb6355849f0af2 0x8bc14e807b1341 0xc0c39484150092 0x130c25f815511c2)) (q (w 0x214424d812f01d2 0x2c240fd84a710de 0x641d18bdd0d8e 0x8bc4a840198082) (w 0xc54235409980d6 0xe8c14780990012 0x1e5c55885928133 0xcbc11286f50dd6))) (q (q (w 0x169428083f51126 0x17f436e801f158e 0x74407240a18682 0xaec34d8303094a) (w 0x1ac1178317040a 0x154001800501ce 0x20c14682b680d7 0x67c0ed81770606)) (q (w 0x21ac08489f1026a 0x29ea072c4f309ea 0x2ac43d0820d1002 0x1bbc375803d0df2) (w 0x29407288a707ae 0x14ec1a0801f0dba 0x5cc0188798814b 0x1b2415c83d103a2)))) (q (q (q (w 0xa4417183030d96 0xe8c11486470b52 0xc65848341003e 0x2b1c03580a50011) (w 0xd042fe86dd003e 0x2844328055089e 0x217c1d4804d0492 0x1ae07088710c3e)) (q (w 0x1be455881050419 0x1f541eb86ef0dd6 0x7c36e8683114e 0xc403540a58682) (w 0x21ac35686a70d82 0x134124853b014a 0x2b1c04c885f0752 0xd042fe86dd003e))) (q (q (w 0xe8c584800d10e2 0x29444e8a1e8063 0x1ae1a08683091e 0xe8c58480310d8d) (w 0xa3c07080668063 0x28432a883080cf 0x1dda04cc6dd08f2 0x7c50880cb046e)) (q (w 0x2b12050c48f0682 0x1ac37586b11562 0x29444e85430142 0x2b1c3538683091e) (w 0xd042fe86dd003e 0x1ae02682490752 0x83406e80cb15d5 0x277a050c3a90e8e)))))))) (q (q (q (q (q (q (q (w 0x127c2bc80a10d5a 0x2194035886b11b6 0xea402682490132 0x193c228806710be) (w 0x7c56383a30c62 0x11ec1a085fd0dba 0x219c018847b0d8e 0xe8c430800d10d2)) (q (w 0x82018c04110e2 0x105430d822f00f6 0x23a44b088e10e52 0x3a425383a310de) (w 0xc45ee81fb0d8e 0x6442883a30082 0xaea00cc8610026 0x8bc012834b10de))) (q (q (w 0xb8c3b984210636 0x2b54199886b10ca 0xb0a010c1ff1322 0x29e423c8af30ad6) (w 0xfb443e860710ca 0x258443584f311c2 0x21c427185ef11d2 0x1052012c525001a)) (q (w 0x2fc474896111c2 0x29543cd84b50642 0x94002883710be 0x714318886f0d6e) (w 0x1efc1a0801f0d3e 0x6cc41d8811100a 0xc600686dd10e2 0x1ba444185a7062d)))) (q (q (q (w 0x72c11e84810a1e 0x16a442f84e30752 0x2ddc2da865d11ce 0x7ec0b280310d8e) (w 0x6cc3ee802110d2 0x1b7402088710d56 0xd040068019038a 0x14b4259402190c2)) (q (w 0x1c5c550873d07fa 0x1f6c44781670692 0x1dfc3be83010e02 0x52456a83a90762) (w 0x1b742a280db0d9e 0xd0400f869f038a 0x246c171895e8063 0x4b409588650c36))) (q (q (w 0xfb44b084bd11c2 0x1adc2e2849b004a 0x71436e863110de 0x17f42d2869f001a) (w 0x2814435402590e2 0xc9c2c884f316ae 0x1094432847909a2 0x664181404d8dba)) (q (w 0x4fc104896b013a 0x1e6c07a84b5026a 0xd040e28a53041a 0x2bc00440678526) (w 0x19c1d3882306e6 0x138c149851b00aa 0x1ae356886a80cf 0x136432804d064e))))) (q (q (q (q (w 0x15440fd815f00cd 0x27a033c6c716ee 0x31c37a89770fd6 0x92409f8321044a) (w 0x72c44c86e7096a 0xea43cc879b041a 0x10a4033885f14aa 0x14ec5bb861f009a)) (q (w 0x204441d80250d8e 0x5940d987bf100a 0x17f4563803110d2 0x1a7c00f83410042) (w 0x1b7402088710226 0x21840068019038a 0x1aac2db869a8043 0x84060807c804b))) (q (q (w 0x252c455402190c2 0x17f40a38141148a 0x1b9c164824d06be 0x7d43cf874b0f32) (w 0x31c10a86eb0ea2 0x1e6c25a89bb01ae 0xc634f86dd14a6 0x16d432e84c70901)) (q (w 0x1e412581070d56 0x4c12c861f0062 0x1bac39681cb047a 0x35c063813f042a) (w 0x294c3cd84b51376 0x1b74106869f0682 0x252a018c1c50752 0x19e12688ab0bfa)))) (q (q (q (w 0x19cc1b0847715dd 0xbb40ca8ae1058a 0x21ac15a811500ce 0x1d440188b770b86) (w 0x31c10a81f50dd6 0x26ec09f80bf01ae 0x226437384b50e96 0x1e643cd879f0182)) (q (w 0x1b3c52981cb10d2 0x964014869f0682 0x217c1d481c50dba 0x64010837b0732) (w 0x2184006804110e2 0x1b5c35689ec8033 0x18b414d40218da6 0x1a6c1ba83790786))) (q (q (w 0x19740d2403182a6 0x3d41d5847b00d2 0x3fc0708901030a 0xdcc1bb87530626) (w 0x9e402d803d035e 0xa9c15589b107b2 0x1e741cd80550c2e 0x217c09088990ed6)) (q (w 0x1aac3bb877d1102 0x2f0c25483a70752 0x88c00f890f0682 0x3436e88710c76) (w 0x64020825905ee 0x16c304403d90c2 0x1e741cd82ab07b2 0x1df4440885f0ed6)))))) (q (q (q (q (q (w 0x243c1a084a90752 0xbdc01e8bdd01d2 0x7c006863b0dba 0x21c400c822310c2) (w 0x4e430801310a2 0xf61a082f715c5 0x22043ce86dd1309 0xe340e28341027e)) (q (w 0x3443882230d3e 0x9d2009c0130032 0x674099401985b6 0x15f436a4041834e) (w 0x15c4047858c80b7 0x19e38487ef0086 0x1a6030847508bd 0xd8451483f90169))) (q (q (w 0x136434484970b0e 0xd1c195832909ae 0x1b9c2d2841d07e2 0x1e640989a70476) (w 0x142a009c01310c1 0x1b844ce83e50c4e 0x8203dc1dd06aa 0x68448e8b770cbe)) (q (w 0xedc2e689650336 0x36c43488e10dc2 0x20443c08325017e 0x1a7c111838f16e2) (w 0x4c03d805506aa 0x16a010c871001a 0x1b8418788f7123a 0x7940c5405b8d5a)))) (q (q (q (w 0x1b844ce83e4811f 0x27634f88a28133 0x86010887110b6 0x173413682610d35) (w 0x112c28782010b72 0xd545ab886b0d5a 0x27e027807f10d2 0x286009807b10b5)) (q (w 0x2962dd86a304ed 0x219427984fb16ae 0x12642bf40af90d2 0xfa40ea80a50d22) (w 0x3451e85cd123a 0x29600983550dc2 0x23141a3821316cd 0x294287886b083a))) (q (q (w 0x17f42d2800d015e 0x2194009835510e2 0x29643480210c36 0x19dc43584fb00f1) (w 0x11e405282e300b6 0x84009800d10ca 0x31c43885fd0c76 0x268c2cc80bf01b6)) (q (w 0xa41dc885f063e 0x1e0440382230d3e 0x20cc407874d1022 0xe3c4388b711016) (w 0x216c00986e10142 0xc8a010c871013a 0x217a03cc18f12ae 0x63c03c874f0b9e))))) (q (q (q (q (w 0x1e0437082230d3e 0x1d8204ecb711022 0x4c438809d031e 0x67c3e040218042) (w 0x2b3436a83e507c6 0x247204ec3bd0726 0x2961f183eb03c2 0xb5a057ca811251)) (q (w 0x216a060c599102e 0x106415240cb86aa 0x13d443580e58842 0x4c1e4800d094e) (w 0x219430b805509e6 0x1a7c010800d0a4e 0xdc404140ff90e2 0x247404586d50342))) (q (q (w 0x1aac02a86e9011e 0x27c48e41098dc2 0x16c54c8b770246 0x13ec435809f96ae) (w 0x3fc434810910ca 0x8400684f310b6 0x4c06580a10dc2 0x15430b80e481ff)) (q (w 0xb54432886b13f2 0xf2400684a70a4e 0x88c34f80210026 0x422072c38f10e2) (w 0x131c04f410991c2 0x27e43480130dc2 0x1a54132826b0be9 0xfa40d48a990276)))) (q (q (q (w 0x1b540d0808316ee 0x108c48e808b0246 0x1b84355809f011e 0x27e00988690212) (w 0x1e4444c81cf1471 0xc7c26685810eee 0x4561c782230d3e 0x45e00180eb0f91)) (q (w 0x7e43e484b70049 0x45c0108239000e 0x138c05c8a60804b 0x9413682510bd6) (w 0x794027811711e6 0x4c1e0891d11ee 0x9628780210d56 0x9f413d805d1129))) (q (q (w 0xc9415382ab01ae 0x8ec3c0876f02e2 0xb8c338882f1076 0x159c32983e9030e) (w 0x1b5436981a10106 0x21ac012808b12c6 0x181c23c809f0a1e 0x394434810910ca)) (q (w 0x88c34f86ab001a 0x18ec01080130dc2 0x3fc42d838f10e2 0x9600980cb0142) (w 0x2b341f283110f81 0xef41dc83950a46 0x1aac065802510be 0x9601080130dc2))))))) (q (q (q (q (w 0x219430b828b1039 0x1614447886b132a 0x129c06a80790efa 0x18ec111869f001a) (w 0x1b84010853710e2 0x94428833f133a 0x2f7c36140798026 0x26743708079013f)) (q (w 0x74c04c40798026 0x29418788f7123a 0x4c4ce86e100f2 0x91c0a6407990b6) (w 0x19c454873d0dd6 0x229c2ca8a4100ba 0x33c0b389c10faa 0x1a7c2a285030a4e))) (q (q (w 0x88c07d80cd037e 0x1ce43bb8899071e 0x1dfc40087db0e02 0x1aec30340998d0a) (w 0xce404280f5022a 0x8400983a7123a 0x286438863b0052 0x171c2c6853f14e9)) (q (w 0x181c01980f908f2 0x14342c781ab10ca 0x1144229885d09e6 0x2ddc2b385790d7e) (w 0x1aac05081230daa 0x84009863b0dc2 0x3ec5ab886b037e 0x340c7809910d2)))) (w 0x1dfc40087771132 0x334192877d111e 0x88c34f802510a2 0x9603c838f10e2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222653386473476),(6,1867872),(7,50583374045209),(9,1867968),(11,1387146622408261637),(12,70124745022643748983603303),(13,8701364191837801703599251132678149),(14,7969822190145161576581),(15,532541),(16,15301664813),(17,6368978704955548550049004781805584),(18,125348285358120),(20,119),(21,108312969625746),(22,986406529384235110),(24,4989992754141224189907424011198492),(27,3579051196404516454429),(30,436895897461563421),(32,7047484985909928165512),(34,8707894651364685422636),(35,70126147015730145602445445),(37,8449581680390569140357),(38,871570237748354623918913888288),(40,140752857866284),(43,574464631308560197744541761668),(44,534850550051423518200377278596),(45,118210453446825),(49,14499483130901624365060),(50,959350839712251933),(51,35810715177806909198573606814418859664270277287940),(52,8518879457902032893578851840794653),(53,2023510),(54,11474451310337933639725),(55,918813498284212253),(56,918813498284212269),(57,918811848412078109),(58,1031441426146467993),(59,533623898010600328759268636039325555957764),(61,106114214731804),(62,14228324417),(64,66195809913892944357875757),(68,117104431013911),(69,140750240473190),(70,6288279869071146570709078424879108),(71,7969957316276998316177),(72,1062181872851422762905601449992),(75,74357719515861512520777830),(77,1396220893684236313),(78,9445840957363046514716),(79,140750105509916),(83,103367511405016790553763859),(85,292180448849430019954954149907),(86,7969822190145161552008),(87,980542206665336333831332036612),(90,27203635112165480195047428),(92,1108009767509672087),(94,905327988974600288),(96,35667259750294325291343917),(97,954819748871610397),(98,102762974726248130400165907),(100,102762974726248130400198675),(101,106115288473640),(103,85837312243827926678839308),(104,12952797228),(105,116561655931021),(108,7221379649562506696173298448048133),(111,25389102585522427514757138),(112,89070710726684),(113,130857656164522),(115,84122639835164),(116,117108257234972),(118,38689205188777150786019348),(119,684629066775560221),(120,95668317397020),(121,954845044417789981),(123,900812287470968857),(125,3579060196454999236633),(134,1058471819668168748),(135,1058473471150161964),(136,1062975419631083653),(139,64382089016960940734742661),(140,999920078253908122),(141,255041944922859836341479481364),(142,89464348029144242426552328),(145,140753260494950),(148,70124191552762045392953493),(151,842257249803272220),(155,17282012622096576102111710999759527952),(156,67404403565994764556976264),(159,169332575838244),(161,1058473471150563529),(164,169330495463453),(165,6368941552851095797199077472616452),(168,120407194820636),(171,120409073868828),(172,609137230049161708793223757869),(174,837756402512576541),(176,427414925729758033690672811785430541549597),(177,864795044786577437),(179,703179261901438377002587602964),(180,262474421489161483199222833156),(183,125908846862380),(184,1540282755513507859),(186,871548476862227118710610698257),(187,121506840551452),(188,121506035245084),(189,1153047413319704672),(190,8117288053044910587932),(191,8117414157133414563868),(192,8117414157133414498332),(193,8117414153834476961820),(196,1396149973103681567),(199,1245241),(200,68623504908040029503315933314414854148),(201,170430678106143),(202,170431751847983),(203,19608080549462806970989249523213377558),(205,7969822189595405746312),(208,106114550341785),(213,35062095666014790453739540),(214,10920927385987764789286),(219,170431214854166),(222,8671001142323190005804),(228,3247018804227470467092),(229,576496490592387104),(231,427414925648593732350466273092788700815376),(235,88521357598816),(237,88520954880028),(243,88520954880096),(244,106113677860960),(246,5940563244048148340765),(248,1387155418501283869),(249,549711574101285551830867902493),(251,74357498213472274188902502),(254,11476992167),(255,1531277205459083293),(256,135254024446115),(259,6442811420),(261,15237474508084322050083),(263,860291444153532461),(269,12986944727638820266001),(271,1108000968732368999),(275,30224768984008544149979140),(278,125907236053036),(280,125905424130092),(285,3383639),(295,8338770590665645785251),(296,92919941062758),(297,96218610196582),(299,95668720124007),(301,15975456892360812118057),(303,140751918317664),(304,117110002196629),(311,792320314347832159134009368605),(314,70124486732196820519288935),(319,14832853020),(320,77379886558489593781903405),(321,1387164214527197229),(322,1351122222429052957),(323,8781713157805590249639),(324,3345193457185531135467289667580350563268820996),(325,1153052911548727341),(326,129204361715756),(330,886400735498763035595321581591),(331,125908376428585),(332,609136625364710828609026965549),(335,140751784124460),(337,6368978705861615648888181506678788),(340,117661972004889),(342,11806492703664705478697),(343,4503229787094710693585857859223572),(345,6936768498718703976492),(346,1396163717603196959),(348,8707709972990349377580),(349,8707709976288884260908),(351,111232612962391716906074159),(352,1387155418434175005),(355,192971404951628),(358,130870278536229392593797158),(359,574473396020752396658226012263),(361,28683330100590361112347419116522316636333254246404),(362,3579060210200505253917),(363,13208400240362920927302),(370,53171716242298510430349063273033695277),(373,3911115109377618812958),(378,170431215026217),(381,38689906165061298604580900),(385,97318121750572),(386,14646980525597042892804),(388,106114751733804),(389,97318121644076),(408,96718788372538105363038237),(410,1878047777884667924),(413,522474185986220068),(420,881516070503235680685217390612),(423,316944084526714301034365452296),(428,140753327628475),(435,1387172460931260436),(436,4058752127207834230825),(437,3800421139085892485145),(438,980566997429164428987895947293),(439,4295172117),(446,2352974941282759689046364759760921),(447,792320313167227029267520266281),(448,463926291855646740),(452,65798753402988633554383026922113384464),(456,986391685037711405),(460,12685107244),(461,12685107228),(462,106115556016156),(464,958549),(465,12683935772),(466,1153056760242356327),(469,14832738332),(476,1153027620029669529),(477,121510732496924),(483,35062095787627374025318420),(485,1153049063325278310),(487,1261061227816394777),(489,13577880057941779415088),(490,257522661258232984156661661718),(496,8154330179773658431648),(511,14831845404),(513,32040223973972566092587012),(516,10920940896786646900774),(517,8449577170191120539750),(518,1053968221517553861),(519,11437512786194039504934),(523,3579091736499086475293),(528,118210990497894),(530,13423403111),(531,14362927207),(537,54504919585414888494128214616442478662),(538,8154442781860312129565),(539,77379960300440338779873309),(540,60755016410204726159802464),(546,9445791421614026178656),(547,11275534393),(548,14648101949943885266989),(554,71032841357924768278478892),(556,102762974708232082422341652),(557,102762974748768327694983236),(560,9445732885817342435424),(561,77379443782592475635515488),(564,3911115109376612081685),(566,140752388079727),(567,71334777741484990445944876),(573,15705284636),(579,114912656949345),(581,114912656490593),(590,5637644333),(592,69219342069648768820912290),(598,12544200349672429617172),(602,3416373),(608,8449568162991865798759),(614,37178453918299658996088868),(622,1108009765093679251),(624,9445840979905181704288),(625,117108861247637),(627,1062975417483559014),(628,287234733948715487045687377961),(630,9076770979995400216723),(631,990910129816936476),(648,119311441666144),(649,119311441272928),(652,119311307055200),(654,119310501748832),(655,977398781112287329),(656,977398780306587745),(664,124826092304153396034289690),(677,121510733455456),(678,14832853088),(679,7896161328929782038557),(681,1108000968262574182),(683,14832803936),(684,1573016),(685,102266595065989),(686,12482748461),(689,118211795796064),(694,3813588059839979251777158209390528901083693060),(697,14967070816),(698,14967038048),(704,1896070972487172132),(714,84628054252199638619856916),(717,9445732885817342558304),(718,9445732885816805687392),(719,995407681258299541),(720,1062978719843696742),(724,1071986469458173996),(725,140752253837340),(727,15369789542),(729,1108011416508915875),(730,15772442726),(736,1576312652513886231),(737,990910129816936596),(742,7969862727489610219665),(748,1031432078150107238),(751,84628386437721897362989078),(752,70126146975193350909665413),(754,8707921672961443299430),(758,128106460668006),(759,990910129817010329),(760,9076870068534930620518),(761,9076870068534930358374),(762,9076843043636752203878),(764,9076870065234516426854),(770,8228234264503288791137),(777,128108474212454),(778,128108473950310),(779,128106594902118),(782,128106527785063),(788,13577299087540454170665),(789,16040419431),(799,106391412554193186776088649),(800,4021867644610805334060),(802,1031449123533430937),(805,15906676780),(806,1031441426414854188),(807,15906480172),(811,70125113998057619821199513),(814,16040943718),(816,16040452198),(817,131407344418919),(832,2105440),(850,37178380005199483907588112),(853,2023526),(855,16577650790),(871,4722749324576260620317),(879,1441205211434917917),(881,118211795427356),(882,17248559200),(883,3383611),(885,216056316706820),(886,1076448831896076384),(887,218255339962372),(888,220459195646028),(889,124521868339641412000743429),(890,224852409729028),(891,224853215133712),(892,217706389553168),(893,21270041497080665636292930020198449222),(894,3481897),(895,213858098855952),(896,3514653),(897,1967621539120502090017033138077728),(898,427414925729723370765072959294376020951044),(901,3252489),(902,140752857817132),(905,3166831054731258442075770483596567635896172548),(906,15384953866938338148371),(907,215507366297616),(909,220455168622608),(911,4722888936164709212201),(912,886400735277397600362400571449),(913,128452426897000134244384806),(914,124825649438156246720266278),(915,70125113998062017867710609),(917,140753260519468),(924,3514649),(928,3394597273064513740829),(929,11585104753182292533274),(930,3547421),(933,3481969),(934,3514697),(941,3449129),(946,1031442526463664276),(947,3023149),(949,3481901),(951,3547437),(952,3514711),(954,3449161),(956,33618195315698728478370286558081930866237215473703),(957,1031441426146426982),(960,3547445),(961,1062975417483550822),(967,3219781),(971,1837526928593756245),(977,3547457),(978,216061149134924),(981,3252549),(982,1044961022799323180),(985,1062975419631042662),(988,886396201288984132901940011026),(989,12550824068),(990,986391133604241540),(994,217710416576588),(997,224307486343244),(999,125907840344166),(1002,3394597273063037272083),(1003,3449173),(1005,3514709),(1007,11363577188362517512217),(1009,255044061096568095640633548868),(1011,1112493574183149722),(1012,5192846570411197221927441277255776),(1014,6003843323495562639003879171293188),(1016,8449577170191053504614),(1018,1108014716319056050),(1024,3514721),(1028,8449626716386238996644),(1033,3383655),(1034,1062977070777794662),(1038,8781695138458540515430),(1050,9076829517442761146470),(1056,1108009767845453971),(1057,9076870066881837711462),(1058,70126147164364328548991108),(1060,125905423613996),(1063,116558433329173),(1066,12886278201),(1067,131407545745511),(1075,15302557813),(1078,7674714822310257369228),(1079,15906586668),(1081,11363446575725979869204),(1082,11806492703664705568813),(1086,106390194929467784553562141),(1087,1612345848116297775),(1088,3449141),(1089,1017931727581364326),(1090,3911115109376611991556),(1091,105565935583377),(1092,1031448572972048517),(1093,3416405),(1095,3481957),(1096,3726625148993790214189),(1099,2464522286284008040050434320396895953845854249),(1100,3383607),(1104,11400502217102437416980),(1106,11363716799950966071337),(1107,3726656682439263846405),(1110,990910679572750483),(1111,2793781),(1113,3579060210200236892189),(1115,11363716799399867949076),(1119,522474185986252841),(1122,12101528036447238037572),(1124,9076766475296261218454),(1126,1108011416508842086),(1127,70125113998057619821215897),(1128,125909316288644),(1129,3911115109377417396240),(1130,3246906197743642001428),(1131,42539941086628420387495399991807180896),(1132,2548009),(1139,129205166456876),(1141,11400583292892121530416),(1143,968384432145981542),(1144,990912329042010260),(1147,106114751733918),(1149,129207985799332),(1150,103366958029716727928602697),(1152,170428060712982),(1155,17181548741),(1156,17181802589),(1157,17180762205),(1158,2693409303788806881289),(1161,32039338390617948640468996),(1162,1736821),(1164,1333122118912909348),(1166,12953575568),(1172,93695551328666910107762692),(1173,846779546229489727),(1175,2596388616234613258316957971054623),(1180,1878047777616068628),(1181,1062975420436652134),(1183,77379443782593027605930080),(1187,111225898239459745182638125),(1188,111225898257474694588768273),(1190,767553957406803569929403629572),(1191,102762421346443917250895892),(1194,8707921674610912297129),(1195,14228324373),(1196,120411020501188),(1197,102762974726247580644745236),(1198,8560320698775009304709),(1199,111225160369693497796075568),(1200,120410819035284),(1204,1396172513494892585),(1205,1058448728581767212),(1207,1535791248366141460),(1208,106114751643692),(1209,11363716799401210257449),(1210,1031444725486919776),(1212,106114550341728),(1213,140753327726688),(1216,93697101039819987047620612),(1220,15495841518406615892013),(1221,106393699810843989130215456),(1224,12544240887016878317597),(1225,534855083523274103454310801556),(1227,15705284704),(1230,12953559068),(1231,140751515787452),(1237,169331569008660),(1238,60755311598650549368684640),(1239,12544339963460102823956),(1244,122060489269402),(1246,287228687696101253636583227400),(1247,12618036868861838139465),(1248,29319587342394054225895432),(1252,27808540860944496229548052),(1253,9445602264933326987308),(1254,129757137559596),(1256,213857293451268),(1258,103367511445551387431854150),(1262,117112149655684),(1265,95668317397088),(1267,103367511405016791560798230),(1273,287233523251769735715261546516),(1277,70730314827175176548343986),(1279,8560320691077555454115),(1284,56494542842845254245630084828641869844),(1287,2089306090804246212805057210253320),(1288,1387155418501283859),(1289,742796666782169733297973993489),(1290,124825391170226766032961571),(1292,693275741697817789794676277265),(1306,3345258796717459880927393157022775789674954756),(1308,170428463513638),(1309,64382716368391232468189316),(1311,767581161263420805325544472632),(1312,102762974748767778006278164),(1313,13134604256868827963428),(1322,96718788372538105564430365),(1323,106390194929469984314990609),(1324,140752253886492),(1327,693273020434064475570141560849),(1328,7121204404911619604625),(1330,1062975419295498403),(1334,89464347826477860947042339),(1336,129756667846752),(1337,58492319678461747373417646083308716063),(1342,107598678072269438676475945),(1343,4722659250933506244630),(1344,217707530641424),(1346,83569393999945),(1347,131402915176610),(1348,462803294968590797753475126438383119925264),(1351,2662665),(1352,860291444690477101),(1357,31435871731112846224048153),(1358,33249297426078882578497577),(1359,31435797948646748888309785),(1362,9445602261633785397292),(1364,124825649622825824359620630),(1365,216059739389973),(1368,1765464384605634593),(1372,26295833830207998751014916),(1376,12953559084),(1377,140750441259109),(1379,38689463614341964951388207),(1382,1153056760510554299),(1383,140752186941628),(1389,71335183677961896250147016),(1393,3579051192005865898013),(1394,103367511432038939215175750),(1398,2089303612808067779309399911350292),(1401,106390194929471083826978848),(1403,88520954478620),(1405,11363464596172071665669),(1406,99135717634043377827258376),(1407,11363577188362517585925),(1413,128452168759698135313883144),(1414,32040113316027771239383056),(1416,792320314347832161333569462289),(1419,1112507869512106132),(1420,125909316518055),(1422,765078077697293807589167513618),(1424,1512808670923533189124),(1442,15906676954),(1445,125905424130194),(1450,13134604257418516668452),(1451,14160674900),(1454,8449545644995675234437),(1460,886400735277397600362400522263),(1465,140753260814524),(1467,15705284821),(1468,8707894644216182374533),(1469,8707894651363880632489),(1480,140753327841493),(1493,8449599694786998206597),(1507,1387172460931424297),(1510,9076798001594171441305),(1513,2596420807511079679725942440591392),(1518,14832803868),(1519,14831747100),(1520,8449599696438547783828),(1521,747653619948109896),(1524,125908846870572),(1529,107598678076771388835045412),(1532,1031445275377049801),(1546,8191345281055679996051)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2485729 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef41ca81230501 0x1b84012885f00f3 0x1da012c0210026 0x47453e808700c6) (w 0xff437e888f0556 0x1df4419876907f6 0xa0c448858109d2 0x18ec111869f0706)) (q (w 0x2b32031c60b05e6 0x1aac031885f0516 0x2674370802510e2 0x4c089833f0042) (w 0x27c012825906b6 0x1de00986e1133a 0x18e089834300c5 0x1f6c50c8a411469))) (q (q (w 0x1da41fd83fd0e72 0x1f7c2c084e90efe 0x214422389570a06 0x27442f855d00c6) (w 0x182c04f84a700ee 0x1aac006863b05e6 0x96443882230d3e 0x267401086e1004a)) (q (w 0x14fc29840638026 0xed436a82d30ace 0x133409b8913074e 0x17c1428a130f22) (w 0x1ddc2c087690556 0x182c53e82f314da 0x1a2c37e81ad0486 0x2f1c3be888f17e6)))) (q (q (q (w 0x18ec34f8223071e 0x4c370807880ef 0x1dc42f40798042 0x18c355800d00f2) (w 0x21c401080130dc2 0x860128343004a 0x1cac012c47b0d85 0x4c3708021073a)) (q (w 0xe9c4c0891c80c7 0x272c0f2891c80ef 0x32c42d86e1154a 0x23203cc0210026) (w 0x1f6c37e888f01b2 0x1ddc3bf877d1132 0x36c30089ab0702 0x3443888690a8a))) (q (q (w 0x1a92043c0790226 0xe143898161036a 0x217c042823f0486 0xe9c1de891d1472) (w 0x2361a1854501b6 0xf9c4b8857d10d5 0x23404586d50342 0x7fc06c83491486)) (q (w 0x1b9c38087db111e 0x1ddc3bf877d1132 0x8743708ac11356 0x182c2a280db0d56) (w 0x21c403c808710d2 0x840318867001a 0x2b0c5aa40798026 0x1b84191877d111e))))) (q (q (q (q (w 0x226403b8850810f 0xef442f82c10eee 0xacc04981ec8117 0x1b4c36a862b033e) (w 0xf9c42882a90d5a 0x21c10482250116 0x15144278ac10dc2 0x14cc1d240878612)) (q (w 0x216c0c780868117 0x267c228408790d2 0x1084016861f087e 0x21941f687a50c2e) (w 0x2904017806701ea 0x16544c884ad129e 0x1fec3ed8125023e 0xc8c49c877f0e66))) (q (q (w 0x140c453800f037e 0x2644021400f8a8a 0x27043bf87070fb6 0x3e41c282c113a2) (w 0x247446a885f010a 0x229c0df83a7077a 0x1b12017c5450a06 0x15e4437845108de)) (q (w 0x85401781230daa 0x2144154800f0412 0x1aac4278ac10dc2 0x216c0c783090a8a) (w 0x1fb2007c08710d2 0x3145208a4305d6 0x1f6c447859514be 0x1df4399875907f6)))) (q (q (q (w 0x24e454f88a70efe 0x111c281860b1356 0x151410e825910a2 0x21a4438884f001a) (w 0x219c0068871001e 0x1e4010801300c6 0x4c370829e801b 0x19742f9400f8042)) (q (w 0x32009c6ab0b6a 0x21448e400d801e 0x1ab42bc86d4801f 0xbe04d886a8043) (w 0x2ae2021c91306c5 0x16f400640638206 0x21e30c800c80f3 0x32046c4070019))) (q (q (w 0x16c40064093880a 0x26e2e8800c8133 0x3204ec0790c21 0x175c00640a18bba) (w 0x316324800c814b 0x3206ac0790801 0x174c00640d98456 0x3fe321800c81cb)) (q (w 0x32084c95d0019 0x1fd400641158bb6 0x47e4ff800c823b 0x32090cb5d0019) (w 0x2de40064125968a 0x4b65bd800c8257 0x32098c9550019 0x1e45f141358c9a)))))) (q (q (q (q (q (w 0x4ee5fc800c826f 0x320a2c40d0019 0x12c00641478f5a 0x536116800c8097) (w 0x320a7c8fb0019 0x2b6c0064153908a 0x43e087800c82ab 0x320afca650019)) (q (w 0x4440064047808e 0x5962ea800c8223 0x320b6c5d90019 0x1fc4006417397c2) (w 0x61e3bd800c830b 0x320c5c6130019 0x1ecc0064199906a 0x67e1e5800c833b))) (q (q (w 0x320d2c7830019 0x16bc00641a7902a 0x6ce273800c835b 0x320e0c8430019) (w 0x1f3c00641c78c2a 0x74e260800c83a3 0x320ecc5e10019 0x50c00641dd9112)) (q (w 0x77e22a800c8287 0x89a0f0c8d70019 0x202400641e380f2 0x7b64ba800c83d7) (w 0x100a0f7cb730019 0x24ec00641f580f2 0x7ee466800c83f3 0x32102c5b30019)))) (q (q (q (w 0x2fa4006420d9696 0x5be0b7800c8427 0x3210ac0790c81 0x11400642198e1a) (w 0x1e603c8432808b 0x32028c0510019 0x192c006421d9092 0x896322800c8447)) (q (w 0x32113c2310019 0x6f4006410d821a 0x8a63b2800c837b 0x3203ac0750019) (w 0x2eac006422b852e 0x38e071800c845b 0x320bdc17b0019 0x1284006422f8816))) (q (q (w 0x8ce468800c8463 0x3211acb190019 0xa1c009400d859e 0x2ec0ae42378cba) (w 0x8fe07f84508473 0x142018c3150061 0x168422842418dc2 0x8e2121c1ad1722)) (q (w 0x68e36a89b90346 0x126c4b0826103f5 0x2340fc8187024a 0x277409281a4830f) (w 0x6b40e381090936 0xd6414c82428473 0x14435581ad034a 0x23c2121c1c7033e))))) (q (q (q (q (w 0x2ec05889b90c0a 0xf6c02b40bb8aa2 0x23c42908021041a 0x2ec18b80ef04a2) (w 0x154456787bb133a 0x8e40fd8243024a 0x1b840d681c70212 0x15e35581870ab2)) (q (w 0x68a04fc99d013d 0x7ec09285730f76 0x42411c824300ae 0x61c04f80f7038e) (w 0x21442ac86e100a2 0x14625381ad0d56 0x6b42fa8a870be1 0x15cc2a5859a80af))) (q (q (w 0x81402580088177 0x4a077c49b1082 0x7020c3c4450316 0x2ddc0b741a384a6) (w 0xe8c10941c191ce 0x16a4228424397ba 0x1642bc84e3026a 0x25c211850f09d6)) (q (w 0x8f407a86530bf2 0x11e40e58a7f17a6 0x8ac36e82fd038a 0x2184432885f0752) (w 0x1aac0e0806510b6 0x144120885506ae 0x88c02281f9043a 0x18ba02cc243035a)))) (q (q (q (w 0x114432e81231522 0x1afc5c886c10abe 0x1b52032c059035a 0x247404184510af6) (w 0x121c16e886d0cba 0x67c2fa80730be2 0x71c084807b0846 0x16402881ad00ea)) (q (w 0x114203ac6e10d56 0x62c0e8814312b2 0x25e028808d0a36 0x15e2fa855300ad) (w 0x572084c0bb02f5 0x22b44dc84eb0216 0x15442bc80ef09de 0xa62085c4990a1e))) (q (q (w 0x4d60d681c7034a 0x15a075c0eb0459 0x3fc2f24057835a 0x7cc57b4143835a) (w 0x2ec2b980ef03ae 0x103a05dc68102f6 0xd0436e83a900da 0x1d40cc8861047a)) (q (w 0x42c211802900b2 0x1eec42f8097035a 0x7ec028855101d6 0xf4a036c6ab0936) (w 0x154c3be85f90e96 0x258405f84e3063a 0x1440d6863101ca 0x126c02c84a7093a))))))) (q (q (q (q (q (q (w 0x1d2c3bc840e80eb 0x1e743cf88990eea 0x258415683ed0f32 0x58c43080e90752) (w 0x2e4436386db0dc2 0x85c1a182f300ea 0x1b442d80570456 0x3ac27d87bb10be)) (q (w 0x42c0fd886b0846 0x1440d6849b0aa2 0x219423c802900b2 0x18ba036c6ab012e) (w 0x51418a865d026a 0x6cc0d381fb041a 0x1640d681c70472 0x19203ac1250d56))) (q (q (w 0x2fc2e140658dc2 0x218436e80ed112e 0x6b444186e300ca 0x129c24e886500a2) (w 0xbcc1a1822b024a 0x25c036807510b6 0x2434204406580b2 0xd3c44c875b056a)) (q (w 0x7143cc879d018e 0xbcc1a1833101da 0x98c054890c81cb 0x1d0c20782b50672) (w 0x19ec44c86e70eb6 0xab438f87990f3a 0x3941cd885f0752 0x1b1c36d86e110c2)))) (q (q (q (w 0x108c0a18b770d7e 0xd0c179806510d6 0x1d442d822b042e 0xa424e806d024a) (w 0x164253809710ca 0x146435580ba80b3 0x14602881ad00b2 0x62c21081f70339)) (q (w 0x156a02cc6af035a 0x5440c040038006 0x7ea032c0710106 0x19840d1406d862a) (w 0x24c05040758d56 0xed40c48af28107 0x6a436a40938326 0x25e37080b90782))) (q (q (w 0x3cc05880b303f5 0x8bc02a80970266 0x1aac02881ad03ba 0x1142050c0750342) (w 0x7bc01240a984fe 0x1b84059c99d004b 0x2e41aa80a08173 0x7bc05486c28143)) (q (w 0x4a2054c1d1133a 0x5fc06c8251012a 0x21040ab80090302 0x55204ac1c7035a) (w 0x1440d681a708ce 0x8c403680088177 0x6b40ee86af11de 0x39635b80ba80db))))) (q (q (q (q (w 0x47c0ec808111ed 0x4941c8820d02a6 0xd541dc80e50d8e 0xe5402881ad038e) (w 0x2ee05d86c68103 0x396357849f03f5 0x8241f688a10649 0x3ae0e381b3034e)) (q (w 0x14ec09f88af08b5 0x4b4363820907da 0x192076c1ad0366 0x3b4092827f012a) (w 0x21ac430855901e2 0x1d40ee806d0172 0x1aac43481ad043a 0xe6c0e88051122a))) (q (q (w 0x1b1c11b847a80cb 0xc4c0ac4095835a 0x1c7c1d3892b06ee 0x1b0c36d86e110c2) (w 0x3fc111827f02ae 0x19442d8095024a 0x245435581ad0736 0x2182032c18b00a2)) (q (w 0x21443a080a18142 0x21ac154848f09ea 0x21a4032854500da 0x25bc0ff406d80a2) (w 0x1640ce886b0412 0x21a403280db122a 0x1b442d834300a2 0x61424f855280b3)))) (q (q (q (w 0x88c459886b026e 0x216c1a18059024a 0x144434806500da 0x21d202cc4290d56) (w 0x196440879d0dba 0x1d2c20782bf0499 0x2743cc879f1132 0x1b743aa881f10ea)) (q (w 0x8440ce80010c62 0x4fc5088aff0412 0x21841a083a900ca 0x96410e855d0172) (w 0xa4028891510d2 0x602c885f0852 0xc7c43083a900c9 0x8241bd899d0746))) (q (q (w 0x14448a819d012a 0xd0c02c885f0316 0x15a032c00110b6 0x15e0c58421093e) (w 0xdfa036c6e10151 0x1b443083a90dba 0x88c4b988810f3a 0x442d834300ca)) (q (w 0x16442f8051122a 0x21ac11788508003 0x14443484f50a06 0x23bc05b800880cb) (w 0x6b40ee802d01ca 0x63c1a080a0805b 0x3ac092802d0a9e 0x36c2a2891500ca)))))) (q (q (q (q (q (w 0x41c2805110d2 0x1142016c05910be 0x153c40e80570cba 0x4016885b0686) (w 0x6b40c581d100b2 0x5f2000c6ab00a2 0x54c07880d301ce 0x2e4106855902da)) (q (w 0x49413f81571082 0x1440d6839b0176 0x1d40e380010d56 0xd041d482fa805b) (w 0x2e448388610db6 0x6cc0d381550412 0x40288915035a 0xb442f81c7043a))) (q (q (w 0x20a40ca865a80b3 0x112433982110296 0x1d2c09f8a1115fe 0x1e7c44c86e7096a) (w 0xbdc43a87990f36 0x21841a083a90dba 0x157402c86310172 0x2454434802d10be)) (q (w 0x4432847900a2 0x204430402d843a 0x1e040f88149031e 0x5b41f684ad0fba) (w 0x1aac0d68841041a 0xe3c06d80eb024a 0x44328501043a 0x21a448a802d0a8a)))) (q (q (q (w 0x2140e7405980a2 0x1b9c1d3891d1472 0x1ddc01086890f0a 0xb042a789c9066a) (w 0x14443480db0a8a 0x21b2032c85f071e 0x84001891d00e6 0xe370821d01ca)) (q (w 0xb5400e820902a5 0xc435851f012e 0x19419f818f0342 0x96435581ad0dc2) (w 0x121c0928075038e 0xe3c06d80eb018a 0x15144328501043a 0x1444348915005a))) (q (q (w 0x2182001c0590002 0x8740168003007a 0x92001c05110d2 0xd4144401d8736) (w 0x1e7453682631622 0xebc1d886fd0ed6 0x85c38f877d1102 0x7c17e812f114a)) (q (w 0x1b6c37088610ab2 0x183c1a1835d003a 0x28e406e8b20804b 0xcd453987d50436) (w 0x1e6c402853b1132 0x96c1d182130f32 0xea436e871f07a2 0x2e4430801f05fa))))) (q (q (q (q (w 0xa448a802510be 0x14443488650a02 0xc42d83430002 0x64c0da858c804b) (w 0x1d643fd8263121a 0x27cc49c87d50f0a 0x90410b82f3071e 0x151406d803710c2)) (q (w 0x216c1a1860f004a 0x219428084790006 0x14443489150002 0x1b941ff8a588003) (w 0x9605680f28007 0x47a016c38f03e1 0x15cc228403d81b2 0x1a0435586d50246))) (q (q (w 0x1cc029843880b3 0x30540fd405383ba 0xf6c02380090946 0x11442a685730d86) (w 0x14c01e815501fe 0x1641e0891d11ee 0x71c03a819f12f2 0x1a043558051035a)) (q (w 0x25ea01ec0030482 0xffc2d54047818a 0x4c0fe80e280a7 0x1bb436840138cba) (w 0x1aac2a685730b36 0x17b400940658d02 0x1b63408143030e 0x1d62b983bb0b35)))) (q (q (q (w 0x19457b85730fd1 0x16403e8125110e 0xc02986bf10c2 0x1a04023805107fe) (w 0xbc36a40538002 0x114444c857300ae 0xb403680f70eee 0x15640c78241007a)) (q (w 0x1aac028886910a2 0x14c0008681008e 0x38c107821c805f 0x67432e801301b2) (w 0x19409284510d82 0x11c0c5851d017a 0x23aa009c0010d02 0xd0c17989730c1e))) (q (q (w 0xf41de885b10be 0x4c4328051122a 0x1afc11186310daa 0x278c2ce84730ca6) (w 0xbc35586d10cc2 0x4340854d0ae6 0x8f42fd85f4807b 0x22643a583370ce2)) (q (w 0xd040a487770efa 0x11cc01e886105ee 0x198421189e30b3a 0x18c411183a70ca6) (w 0x1afc36a86d10a26 0x6b42a6857300ca 0x1a04355805110d2 0x4c01480530002)))))))) (q (q (q (q (q (q (q (w 0x71c036403d805e 0xf4092845102aa 0x1440d6802f0026 0x60008681008e) (w 0x492009c5c113cd 0xbe36086c30a9a 0x89c043864f0105 0x3840bc81bc807b)) (q (w 0x19c3c780d480a3 0x33c256805f00c2 0xd9c42840538922 0x26b4006802480af) (w 0x36043835500aa 0x472012c4e31475 0x1ab45bb814f04c2 0x23424c813b0452))) (q (q (w 0x159c34786d480b3 0x8ec42d84d503d6 0x82410b867f074e 0x3ec1e381c90e62) (w 0xa40df8101079e 0x21ac27e80cd071e 0x904370885100b2 0x1f6c02940598172)) (q (w 0x27244e080fd0e02 0xcd40d5877f0ff6 0x24540c783670186 0x140c1c781bf019a) (w 0x4434854510a2 0x1641208429098e 0x21a42a282a90172 0x14e05c805910a2)))) (q (q (q (w 0x11c0f6823f14e1 0x24fc48e40598dca 0x1b94288857504be 0x63c061837d10d6) (w 0x21a442889150852 0x217c00180d100b2 0x14c372802f072a 0x113c04540538002)) (q (w 0x19629a87e70002 0xe9c05f8b170da5 0x226425a82f510e6 0xda43ab87590ca6) (w 0x8ac12283430812 0x74c28d809f10b6 0x1b8402984a7011a 0x1b4a033c0010482))) (q (q (w 0x233c00c827505ba 0x21c37086ad00b6 0x1b6000805506aa 0x3cc42b81390dad) (w 0x7540038005014a 0xc1c48e8257046a 0x195c393827311ee 0x1b443582d50412)) (q (w 0xd5402a807b071e 0x9043708053010e 0x156000806710d2 0x15442d80c30165) (w 0x4370824100ce 0x1140a6802480ab 0x146c4ac8125044a 0x340014025811a))))) (q (q (q (q (w 0x1540f4851d00b2 0x216a006c00100a6 0xc068800d0186 0x36000805500b2) (w 0x1022013c02701e5 0x1e2022c1b711b2 0x15f436c4053883a 0x159c31f40558d5a)) (q (w 0x1ab402d86d507d2 0x113c21b40598dc2 0x1b441d28857089a 0x80413640678ace) (w 0x1bfc082838880db 0x1ee01f87070e16 0x1f61d38a3f1239 0x492040c221116d))) (q (q (w 0xef41ac86c300ca 0x2032c6e1072a 0x84450a40838236 0x2bc49486ef065a) (w 0x3e401c80331132 0x15c0d589bd0eee 0xe6000818f10a2 0x15e42c681251211)) (q (w 0x177c07a84f10ace 0x1ab40df87391002 0x2bc182836480af 0x194c33882f90542) (w 0x84403b82a30da6 0x20e43bf831d0442 0x126402b87890f26 0x1ab401c867b122a)))) (q (q (q (w 0x19442f808310d6 0xdbc1c781bf031e 0x2a1437082410172 0x180c21283c910a2) (w 0x4006886508f2 0xecc32c8a9c8073 0x2c426e40578002 0x8f4136820d0136)) (q (w 0x641d3807d1472 0x32c42d891d009e 0x143c2e640198002 0xc8401680bf10d2) (w 0x247400c8785096a 0x21a200cc6ad10b6 0x1e0435f802d16ee 0x68440281250cbe))) (q (q (w 0xfa436980590042 0x2194356805b0032 0x1b840598241001a 0x20ea041c0cb10b6) (w 0x19644a3824b059a 0x1bfc54082e704f6 0x6d401f87070e16 0x7d42a3887d14ae)) (q (w 0x2bf446289d50022 0x30423c874d0ee2 0x22e0008603083a 0x2364a4890b14ad) (w 0x31c10886ef0df2 0x251c190831f01ae 0x1e2441c877f0126 0x11e430180290116)))))) (q (q (q (q (q (w 0x114c22840958002 0xfb40fa8961029e 0x231405f80d70412 0x1dd44ea8321063e) (w 0x20143fe823b0f02 0x107406080950ff2 0x20c2a7886b094e 0x3443286030052)) (q (w 0x9042ae80390226 0x1b84059806510be 0x49c03640838002 0x641f4820d0012) (w 0x1ab402d84ed1192 0x21a45ab886b0096 0x20c279850109f6 0x15740068865084a))) (q (q (w 0x1b84059824100ca 0x401c80cb10b6 0x38c32f89928033 0x80c5bb84bb024e) (w 0x1a6c35f815f04da 0x2411981250402 0x12c2768579041a 0x16c28788c9179a)) (q (w 0x10944358b570d5a 0x32c42d86e1001a 0x151c46940098002 0x1bec0ba804b8a7e) (w 0x9b2036c001083a 0x23dc02784e301b2 0x1b5c1e0891d00fa 0x194c11e806d0ace)))) (q (q (q (w 0x24c2f1887f0bce 0x11e404587891036 0x304065885b0226 0x21943018029083a) (w 0x2532036c001001a 0x194c00886d7001e 0x23142b3856b065a 0x135c2f185e715fa)) (q (w 0x8ec409877509a6 0x1b43fc87fd1132 0x107423c86030052 0x13ec000800d10ca) (w 0x19fc48a83a10012 0x3443280190cfa 0x19442f82410072 0x21a2007c6e10166))) (q (q (w 0xefc03340098012 0x1b8423c80590b16 0x19da00cc0010d5a 0xa8c37786eb06da) (w 0x3244d782210422 0x1e04445874b116e 0x20143fd87ff0dce 0x11e430180190ff2)) (q (w 0x36c2a284a70482 0x241d085010002 0x217c006886510d6 0x216c37080b300ca) (w 0x8a00cc0390196 0x19b434383290c7a 0x206c06085e30bd2 0x16600088390f26))))) (q (q (q (q (w 0x14fc2a381b511a5 0x1b5c2b3858b15e6 0x251c06080590ca6 0x430184791072) (w 0x19e082819680b3 0x114c24380730145 0x19c025858b161a 0x23dc02781e5022e)) (q (w 0x1641d383c1123a 0x22c41c8947011a 0x1b840898479001a 0x180c20e80c109f6) (w 0x1ea025c0010482 0x440fa863d1292 0x275457e88c5128e 0x1ffc11d87750e96))) (q (q (w 0x21a402587f90ffa 0x1b84059811308f2 0x30427d80cb10b6 0x344328603083a) (w 0x4032885f0482 0x247404680588097 0x1f6c047874b0ffa 0x7fc28f87d90fae)) (q (w 0x13ec20e804b094e 0xa40078019098e 0xe400688650c06 0x2cc032885f0482) (w 0x3e000885b0dc2 0xfa436a81af1315 0x82410f826c8033 0xd843c88881116e)))) (q (q (q (w 0x12341fb83ef016a 0x26bc52084af095a 0x140406d85450192 0x3cc530404b8002) (w 0xcf4003800501ea 0x824136823d04ae 0x1f7444c8781116e 0xefc027804b0fa6)) (q (w 0x129c01483a7123a 0xb4a002c00101b6 0x884108805d0282 0x59c4d78a4108a6) (w 0x222c21a88b702d6 0xaf437387810e8a 0x1fe440287fb0d7e 0x6409281af0342))) (q (q (w 0x1404002802107d2 0x129c1d0854501b6 0x21ac00486ad00b6 0x217c006886508f2) (w 0x2cc12080650aba 0xe4065885b0dc2 0xc841088468800b 0x1e0447e867f063e)) (q (w 0x1e43da87bf0476 0x151c2c187c50f56 0x420e84fb0a7e 0x92c3918786800f) (w 0x2534173827b0cb2 0x1c2c54080670df2 0xf82004c001007e 0x130c32f82670342))))))) (q (q (q (q (q (q (w 0x494228811502ca 0x1b5c4b0868f0d22 0x5ac2b380bf0daa 0x18400481c30b1a) (w 0x441f681f508a6 0x1dc457e88c513aa 0x44c23c87010e9a 0x32c42d86e10166)) (q (w 0x180c20e80c109f6 0x217c120800d10ca 0x66000886900ca 0x454080671299) (w 0x194c31e86708043 0x159c2b486d708d2 0xdb401081c30b1a 0x31c10886ef0dd6))) (q (q (w 0x304190831f01ae 0x2c2a010c0010052 0x70c3f280170012 0x159c2c688fd0fc6) (w 0x19fc2f186530dae 0x20e43bf80210cfa 0x643c4881b0f26 0x2cc0898479000e)) (q (w 0x107406084fb0dc2 0x3443286030052 0x4032885f0482 0x13643458b688033) (w 0x8611d881309a6 0x1f143d580790f6a 0x13ec29f85470b06 0x19c2025c001083a)))) (q (q (q (w 0x19641258725105e 0x19c37f82e704f6 0x1c1c385863d1502 0x2754008803f03ea) (w 0x1d343b88afd118a 0x107406084fb08f2 0x20202cc0010c06 0xcac2b6405b81ae)) (q (w 0x8ec0c8824b0492 0x2a3c01f406d8002 0x1b43da8afd00f2 0x107427d84790c06) (w 0x1c84011406d8002 0x1b402d867b0cfa 0x206c301841d0182 0xa402c877f0f26))) (q (q (w 0x196433840238002 0x2aa2036c00105ce 0x420e8603052a 0x8440b886ee80f3) (w 0x199c36b82ab0ace 0x1ed411d80790ca6 0x1be4383803f15fa 0xfe00080290dfe)) (q (w 0x2bea033c3b500cd 0x1e243bf894d01ae 0xe9c48e808500b2 0xa427d841d00ce) (w 0x2584228407b8002 0x5ac10480bf029e 0x70c229863d0556 0x240fa82f900ba))))) (q (q (q (q (w 0x2bf446283ed002e 0x1d143b7877513aa 0x20143fe823b0f02 0x1c03d80190ff2) (w 0x1b84059811308f2 0xa420e80c109f6 0x90400688650c06 0x4434806510be)) (q (w 0x23143ba8068800f 0x1ca004c0010c7a 0x13c0f280a3022e 0xfc1e0891d11ee) (w 0x121c036800907e6 0x1db422980610c7a 0x164011881b1072 0x13ec0338113001a))) (q (q (w 0x11e420e80c10096 0x2600080290c06 0x18f415587670ce1 0x2314008831903ea) (w 0x1c043a6809102d6 0x17417c84790c06 0x10a008c0010386 0x16b4194863d00b6)) (q (w 0x17a4338867d0d0e 0x1e4c41c877f0bc6 0x1b5c32980111036 0x30423c85670ad2) (w 0xbe43018029083a 0x843fc40118002 0x70c48e80110b1a 0x1c0258009010a)))) (q (q (q (w 0x1b84059847910d2 0x30427d80cb10b6 0x21943018029083a 0x19442f8241001a) (w 0x11b403c40078002 0x159c0478813123a 0x7fc20b851f0fa6 0x107400384a71166)) (q (w 0x3c00284c709f6 0xa4006886510b6 0x194120855d0072 0x1600086e10166) (w 0xd0c07a82450089 0x1ab406180011192 0x344328603084a 0x1b8405982410072))) (q (q (w 0x18a003c001000a 0xd401d87570416 0x283c02b840907aa 0x85c3018343048a) (w 0x21ac27d8001083a 0x19442f8005000e 0x3443284790482 0x9c2cf814e800b)) (q (w 0x264c23083a509da 0x158c2ba86ad0a26 0x1e0008047084a 0x1bca004c5190211) (w 0x17c1f984d90476 0x1f2c2b782210066 0x2ac06085250dd6 0x194538885f024a)))))) (q (q (q (q (q (w 0x6ec37b87170fee 0x9041c78aed0362 0x13fc54d824b0492 0x158c044886b083a) (w 0x180c0148005084a 0x3340c7800d10ca 0x3e00088510172 0x97c03b82210035)) (q (w 0x1dfc1b5889910d6 0x904016838f0eee 0x2e4066800f10d2 0x1b940068865031e) (w 0x3e0008851000a 0x22008c01315c9 0x1a009c1e90dca 0x144c12f8463077e))) (q (q (w 0x7a4372800d0aea 0x4c06180cb10b6 0x3c00282410006 0xb1c00840078002) (w 0x1ddc2a085490476 0x36c01481f11392 0x16c0314019891e 0x1f742d680850f02)) (q (w 0x1b5c50485e7123a 0x1964082832b0ace 0x1e44f389bf0ca6 0x36c372823b1026) (w 0xa40608019091e 0xe3c20e84f70c06 0x1c543f0401b8002 0x22143f981030022)))) (q (q (q (w 0x8442a086f11226 0xc9402d895b08b2 0x30400d87770fa6 0x123c27b806510be) (w 0x36c003886b083a 0xe3c0098869122a 0x1400186030482 0x3c014800d10ca)) (q (w 0x113c27040038002 0xc43040058002 0x360018558800f 0x32007c0a701bd) (w 0x3c19040118226 0x423c8052801f 0x3428d81728027 0x5406381e28037))) (q (q (w 0x92425a831f0642 0xea452a81cb0f36 0x5600081c5003e 0x77c4b5830b00dd) (w 0xe645bb855f0256 0x89c111824302de 0x1954310866c8043 0xd84026854702c2)) (q (w 0x924373874b1002 0x1e643cf87a10cf6 0xea452a80150396 0xd04563802110be) (w 0x1b7400f84a710b6 0x180c4308243038a 0x4012886508f2 0x852010c003001a))))) (q (q (q (q (w 0x13432a845d0a7e 0x1d2c400862912be 0x1b7c17e879f0f42 0x71443286030042) (w 0x21842538243004a 0x86001800d0002 0x8ec25a800f063d 0x4401487990f36)) (q (w 0x5fc0ab8124801f 0x6bc42f839b0d8e 0x7c43a83d90752 0x34074886105ee) (w 0x18f40b440238006 0x257c2f384d7002e 0x19fc4ea82d7118a 0x12d43ba874b0cfa))) (q (q (w 0x1e7c007823b1026 0x8c3cc879b0f3a 0x1b7400f80290682 0x13ec430802105ee) (w 0x180c371886b083a 0x2f7c074801b10ca 0xc0068001094e 0x17bc3568204801f)) (q (w 0x34253886b16ae 0x5c27d8012802f 0x1b1c3e281630f56 0x18c431e853b0a7e) (w 0x19d44af804d0caa 0x1e843ba874b1002 0x180c23c879d0f3e 0x74c1a0886504de)))) (q (q (q (w 0xbdc36e84a710b6 0x218400781c50042 0x4e00680010006 0x85c3ce875b1231) (w 0x8400780130dbe 0x3e001800110c2 0x242b981e703c1 0x3c2ab868102f6)) (q (w 0x5ec023849b001a 0x21a4004c00f0d02 0x4e2bc8118801f 0x76c245812100e1) (w 0x5e006817f0306 0x36401582310061 0x2640438131014a 0xc1ab401b8d5a))) (q (q (w 0x8e30e80008043 0x41a012c0db001d 0x180c00040118022 0xae20e8000804f) (w 0x3a016c4250001 0x4f400640318966 0xd627b800e8067 0x3201cc0090825)) (q (w 0x1404007403b8092 0x10e27a800e807f 0x2022c2490001 0x123c00740498496) (w 0x136249800e8097 0x3a027c53d001d 0x2448a40538a86 0x1664b4800080af))))))))) (q (q (q (q (q (q (w 0x16e00787b90001 0x3a02ec003110d 0x66c006405f9512 0x1963cb800e80c3) (w 0x19e0078b1d0001 0x3a034caab001d 0x1b3c007406d8faa 0x1c6508800e80df)) (q (w 0x2039c2d70001 0x198c00040778c56 0x1ee213800080f3 0x203ec51d0019) (w 0x2428f4081917e 0x2160a4800e8107 0x2044c5130019 0x24069408b8676))) (q (q (w 0x23657f800e8013 0x32047cac70001 0x2314000409193c6 0x24e571800e8003) (w 0x3a01bc037001d 0xc0b140958892 0x25e57b800c8007 0x3204dc45b001d)) (q (w 0x38400640418082 0x27e078800c813b 0x3a006c0510019 0x154041400f8032) (w 0x9a403b804100c2 0xaec15c803b0606 0x43c04380090072 0x11ec1d5810d001a)))) (q (q (q (w 0x89c11183a30426 0x25ac3dd89fa8013 0xf40888399139a 0x1bc432885f074e) (w 0x71401b801505c6 0x96411380090126 0x88c36e834100ae 0xa3415c4009800e)) (q (w 0x10f4019809f02ee 0x43c0a780230876 0xe8c109847b001a 0xbf404580930412) (w 0x88c004885b0042 0x26003834100ae 0x1b1c09281570025 0x1adc00d400d8736))) (q (q (w 0x4e1cd800d08f6 0xd7c23b86b30169 0x64c0c6859106c6 0x1cb455880650022) (w 0x12437a86eb0296 0xce4038808d008a 0x1b9c25a8801081e 0x1e643cd87a11132)) (q (w 0x7c01483a910ea 0x2417b80930dba 0x7200ac0070682 0x131c00a885f0026) (w 0x24c02b808110b6 0x1c1a0800905ee 0x220449589888027 0x2fc04e83210626))))) (q (q (q (q (w 0x4940628157002e 0x216c36e801f0d8e 0x4c03d80570102 0x2417b80930736) (w 0x4fa00bc0070682 0xfb4104809b115e 0x1adc04c8131014a 0x7400b853b08f6)) (q (w 0x21c1a082f70126 0x15c004808110b6 0x5e003801310d6 0x52c37a80650435) (w 0x234022804900c6 0x2004207833900e2 0x1e8444c86e7096a 0xea443a87990f36))) (q (q (w 0x21ac021801710be 0x1b7400f80290026 0xd0400482f70126 0x1140344013800e) (w 0x22643ed890100be 0x25400887770efe 0x2ac438d86f90e5e 0x1c0c30f81b9039a)) (q (w 0x3429d847b00da 0xbdc0498057098e 0x9c047803f0012 0x1b741a0801310ca) (w 0xb92006c007003e 0x20ec40987a300e6 0x1b1c318895f105e 0xa429d804f00a6)))) (q (q (q (w 0xe6c01386dd003e 0xd0400482f70126 0x2194006886b0056 0x252008c0070026) (w 0x7342b486f900ce 0x4403687030df6 0x21ac025802b125e 0x2417b8029001a)) (q (w 0x9c047803f08f2 0x1b741a0801310ca 0x2006c007003e 0x1dd44ea807100b6) (w 0x1e7411d8813096a 0x21d401587990f36 0x3442f83a9002a 0x240098865007e))) (q (q (w 0xd0400f80290dba 0x2c3824001800e 0xc401c8689009a 0x4340a383ed010e) (w 0x103c42d80450092 0x1f6c04c861f00b2 0x265c1d488990dce 0x217c3bb877f0a76)) (q (w 0x86401280850d7e 0xa402b82070446 0x1a040238341003e 0x93a004c0070002) (w 0x2440ad87bd041a 0x1a442cd853903ba 0x49400285730d1e 0x1603e86810d7e)))))) (q (q (q (w 0x1234025806b0d35 0xfb41068031062a 0x1af404c8131014a 0x21c002853b132e) (w 0x24040885b005e 0x1dfc3ed802500ae 0x4340801d010a 0x1cc0074005800e)) (q (w 0x7c01480350056 0x2143bb88130682 0x9c0008681003a 0x2e003800510ca) (w 0x2242ba82af04bd 0x14016800b10d6 0x7c02b801d004a 0x1c00086810682))) (q (q (w 0x17403c86d6800b 0x167403e848900fe 0x49407f857300ea 0xc04b83ff0d7e) (w 0xbc0238009000a 0x10d02 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
