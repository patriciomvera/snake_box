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
private def s2485116 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1564735) (lf 974965) (lf 141839281831940)) (node (lf 86321931657349) (lf 53331750395977) (lf 3490073) (lf 86321931657349)) (node (lf 6509830161) (lf 14967087323) (lf 3244417) (lf 6509830161)) (node (lf 1417261) (lf 9003056068993060733092) (lf 1417261) (lf 1417261))) (node (node (lf 40133852209157) (lf 117111747322053) (lf 1108019663920054450) (lf 40133852209157)) (node (lf 10330573015638421454856) (lf 14698586323) (lf 3473719) (lf 10330573015638421454856)) (node (lf 3020234789) (lf 15101305037) (lf 3020234789) (lf 3020234789)) (node (lf 3288719405) (lf 57731273498665) (lf 3288719405) (lf 3288719405))) (node (node (lf 918828891648401540) (lf 57729259986953) (lf 16376496348) (lf 918828891648401540)) (node (lf 120409073868947) (lf 103367511432038939215151174) (lf 3244363) (lf 120409073868947)) (node (lf 6912548903) (lf 70925010280481) (lf 6912548903) (lf 6912548903)) (node (lf 169332575797268) (lf 59930565189677) (lf 169332575797268) (lf 169332575797268))) (node (node (lf 14027202705) (lf 8560262142083443753096) (lf 3350935) (lf 14027202705)) (node (lf 4228112407) (lf 48934106505241) (lf 3514795) (lf 4228112407)) (node (lf 10920940892388331913224) (lf 7181492323) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 846779546229620890) (lf 16040943847) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 10872832132) (lf 12819325103) (lf 974947) (lf 10872832132)) (node (lf 1237015) (lf 14027432081) (lf 3375401) (lf 1237015)) (node (lf 88521223381137) (lf 1810525) (lf 1376296) (lf 88521223381137)) (node (lf 8707709974640019669132) (lf 108203214782563847118798918) (lf 8707709974640019669132) (lf 8707709974640019669132))) (node (node (lf 9740205143287027277828) (lf 125908377247941) (lf 958549) (lf 9740205143287027277828)) (node (lf 119309428072601) (lf 1744981) (lf 3391803) (lf 119309428072601)) (node (lf 55528357404677) (lf 14832803997) (lf 55528357404677) (lf 55528357404677)) (node (lf 97318524526761) (lf 128108608659657) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 1433745) (lf 119311039013063) (lf 134156258083004) (lf 1433745)) (node (lf 85835946946058649289785356) (lf 9076798002144061571270) (lf 3375445) (lf 85835946946058649289785356)) (node (lf 127005338443943) (lf 123710025179345) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228177943) (lf 15906726061) (lf 4228177943) (lf 4228177943))) (node (node (lf 15944596496403) (lf 15705260236) (lf 3522821) (lf 15944596496403)) (node (lf 10671579287) (lf 53332287234073) (lf 3457381) (lf 10671579287)) (node (lf 8560081976655523119240) (lf 15772475619) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 4094124061) (lf 16040943847) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 2483200005) (lf 1441185969645944864) (lf 2007267) (lf 2483200005)) (node (lf 5838659603) (lf 1008921229187940496) (lf 3375413) (lf 5838659603)) (node (lf 725166411895472272) (lf 51132995575837) (lf 117661971955796) (lf 725166411895472272)) (node (lf 11879702699) (lf 9076870068535266394310) (lf 11879702699) (lf 11879702699))) (node (node (lf 110512261243017) (lf 56630687899719) (lf 2023543) (lf 110512261243017)) (node (lf 1269787) (lf 102762974708232082422267924) (lf 3440961) (lf 1269787)) (node (lf 125905692565667) (lf 15101321435) (lf 125905692565667) (lf 125905692565667)) (node (lf 11879686313) (lf 128108608430249) (lf 11879686313) (lf 11879686313))) (node (node (lf 3288473613) (lf 128106595147913) (lf 16510730430) (lf 3288473613)) (node (lf 103914386186389) (lf 9076798002144061472918) (lf 3490133) (lf 103914386186389)) (node (lf 22542605918217) (lf 1013431976714764496) (lf 22542605918217) (lf 22542605918217)) (node (lf 1515688) (lf 15906676941) (lf 1515688) (lf 1515688))) (node (node (lf 46731190542357) (lf 14027432133) (lf 3162383) (lf 46731190542357)) (node (lf 14966579351) (lf 123709622509769) (lf 3457383) (lf 14966579351)) (node (lf 32438613270563) (lf 107598678076773038304280612) (lf 32438613270563) (lf 32438613270563)) (node (lf 499741) (lf 16040960209) (lf 499741) (lf 499741)))) (node (node (node (lf 11074117765) (lf 55530505183301) (lf 2023635) (lf 11074117765)) (node (lf 86871620378770) (lf 5704933395) (lf 3506485) (lf 86871620378770)) (node (lf 11476983971) (lf 121510733455517) (lf 1867876) (lf 11476983971)) (node (lf 12819226791) (lf 9076870068535266164902) (lf 12819226791) (lf 12819226791))) (node (node (lf 42334217805837) (lf 15436677319) (lf 2023655) (lf 42334217805837)) (node (lf 120407194837147) (lf 9003002018649834406036) (lf 3375433) (lf 120407194837147)) (node (lf 125905692565637) (lf 14967038111) (lf 125905692565637) (lf 125905692565637)) (node (lf 12550824099) (lf 15638012073) (lf 12550824099) (lf 12550824099))) (node (node (lf 10805715081) (lf 8560262142083443769540) (lf 25770860640) (lf 10805715081)) (node (lf 8117414157133615939724) (lf 48934106603593) (lf 3473751) (lf 8117414157133615939724)) (node (lf 57727112241161) (lf 1013430876934635680) (lf 57727112241161) (lf 57727112241161)) (node (lf 105016045559979) (lf 15906676941) (lf 105016045559979) (lf 105016045559979))) (node (node (lf 5704425477) (lf 15906480325) (lf 3227927) (lf 5704425477)) (node (lf 2214830105) (lf 123709622493337) (lf 3187075) (lf 2214830105)) (node (lf 129205167038635) (lf 107598678076773038304034852) (lf 129205167038635) (lf 129205167038635)) (node (lf 12685107373) (lf 130857723297968) (lf 12685107373) (lf 12685107373))))) (node (node (node (node (lf 1204357) (lf 516155) (lf 958563) (lf 1204357)) (node (lf 117108525703317) (lf 1513262256791060496) (lf 3391773) (lf 117108525703317)) (node (lf 88521357631641) (lf 14832853203) (lf 116558433779736) (lf 88521357631641)) (node (lf 26941055131661) (lf 9003074085041038983332) (lf 26941055131661) (lf 26941055131661))) (node (node (lf 40133852274697) (lf 125907840344261) (lf 2007157) (lf 40133852274697)) (node (lf 10330573015638421438472) (lf 14698602707) (lf 3506487) (lf 10330573015638421438472)) (node (lf 55528357437477) (lf 123709890863261) (lf 55528357437477) (lf 55528357437477)) (node (lf 3288703017) (lf 57731273269289) (lf 3288703017) (lf 3288703017))) (node (node (lf 918828892453707908) (lf 99135754527527676485877828) (lf 16376496316) (lf 918828892453707908)) (node (lf 837756402579759250) (lf 103367511432038939215151126) (lf 3457357) (lf 837756402579759250)) (node (lf 6912532515) (lf 106389051217826615441096736) (lf 6912532515) (lf 6912532515)) (node (lf 169332575600660) (lf 59930162339885) (lf 169332575600660) (lf 169332575600660))) (node (node (lf 7674638256168252833928) (lf 181426532859980) (lf 3449251) (lf 7674638256168252833928)) (node (lf 10805829787) (lf 53332287332425) (lf 3375461) (lf 10805829787)) (node (lf 101716705222821) (lf 15504023779) (lf 101716705222821) (lf 101716705222821)) (node (lf 855786745484361882) (lf 1958123) (lf 855786745484361882) (lf 855786745484361882)))) (node (node (node (lf 872488965) (lf 12819325087) (lf 974931) (lf 872488965)) (node (lf 1677910035) (lf 15101206729) (lf 3408169) (lf 1677910035)) (node (lf 123705863938201) (lf 53332555817045) (lf 1409068) (lf 123705863938201)) (node (lf 8707709976289488437388) (lf 108203214782563847118798886) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 110512261111941) (lf 954875284611965060) (lf 2007269) (lf 110512261111941)) (node (lf 7969714099905612644488) (lf 102762974726248130400632900) (lf 3350935) (lf 7969714099905612644488)) (node (lf 6778298373) (lf 14832738461) (lf 6778298373) (lf 6778298373)) (node (lf 11879702701) (lf 128108608659625) (lf 11879702701) (lf 11879702701))) (node (node (lf 11678236816) (lf 128107132035271) (lf 16577847487) (lf 11678236816)) (node (lf 85837127663781805736280084) (lf 8191327264458147414166) (lf 3391829) (lf 85837127663781805736280084)) (node (lf 95668787273890) (lf 123709890961617) (lf 95668787273890) (lf 95668787273890)) (node (lf 170432221659174) (lf 15906726117) (lf 170432221659174) (lf 170432221659174))) (node (node (lf 5704425491) (lf 1679437) (lf 3547567) (lf 5704425491)) (node (lf 12819095707) (lf 123709622509781) (lf 3506533) (lf 12819095707)) (node (lf 8560118005452542083208) (lf 15504007331) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 4094124061) (lf 16040943791) (lf 4094124061) (lf 4094124061)))) (node (node (node (lf 4630814725) (lf 1441222253663977520) (lf 2007251) (lf 4630814725)) (node (lf 5838725143) (lf 1728595) (lf 3391797) (lf 5838725143)) (node (lf 1008894837821505688) (lf 15101305051) (lf 1736788) (lf 1008894837821505688)) (node (lf 12819243183) (lf 9076870068535266394278) (lf 12819243183) (lf 12819243183))) (node (node (lf 1155085) (lf 179226167279687) (lf 7986798679) (lf 1155085)) (node (lf 32437673631771) (lf 102762974726248130400518164) (lf 3522881) (lf 32437673631771)) (node (lf 95119098552453) (lf 15101321431) (lf 95119098552453) (lf 95119098552453)) (node (lf 11879686289) (lf 15638241481) (lf 11879686289) (lf 11879686289))) (node (node (lf 3288473609) (lf 119311039013061) (lf 16510599358) (lf 3288473609)) (node (lf 121508719763613) (lf 9076798001593970114710) (lf 3539285) (lf 121508719763613)) (node (lf 57727112241189) (lf 1013431976714764448) (lf 57727112241189) (lf 57727112241189)) (node (lf 1515672) (lf 1941709) (lf 1515672) (lf 1515672))) (node (node (lf 1677893637) (lf 14832771277) (lf 3211535) (lf 1677893637)) (node (lf 14966841503) (lf 123709622509721) (lf 3482023) (lf 14966841503)) (node (lf 102816082665643) (lf 107598382910851810972958756) (lf 102816082665643) (lf 102816082665643)) (node (lf 4094009373) (lf 15906709713) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 13221666949) (lf 55531042054213) (lf 2023603) (lf 13221666949)) (node (lf 117658348609682) (lf 6107619411) (lf 3522869) (lf 117658348609682)) (node (lf 12013854883) (lf 14832853149) (lf 1884262) (lf 12013854883)) (node (lf 16040452263) (lf 9076870067985174806694) (lf 16040452263) (lf 16040452263))) (node (node (lf 95118293082253) (lf 15436792007) (lf 2023639) (lf 95118293082253)) (node (lf 102814874558611) (lf 9002984002601856041108) (lf 3408201) (lf 102814874558611)) (node (lf 1368103) (lf 1008928926708973726) (lf 1368103) (lf 1368103)) (node (lf 12550824083) (lf 1049465172316979368) (lf 12550824083) (lf 12550824083))) (node (node (lf 11879456905) (lf 8560226109437932765320) (lf 3195139) (lf 11879456905)) (node (lf 8117414155484147122316) (lf 48934106603545) (lf 3490135) (lf 8117414155484147122316)) (node (lf 10920688686960707141640) (lf 1859683) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 105016045559963) (lf 15906676909) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 86321931657363) (lf 15906611405) (lf 3375385) (lf 86321931657363)) (node (lf 53328528777241) (lf 119311307448473) (lf 3219847) (lf 53328528777241)) (node (lf 129205167055019) (lf 9003074085041039229124) (lf 129205167055019) (lf 129205167055019)) (node (lf 12685107357) (lf 130857723101360) (lf 12685107357) (lf 12685107357))))) (node (node (node (node (lf 1335429) (lf 516143) (lf 958547) (lf 1335429)) (node (lf 117108257235077) (lf 14027432137) (lf 3440925) (lf 117108257235077)) (node (lf 123705863954589) (lf 14967070875) (lf 1245208) (lf 123705863954589)) (node (lf 103915728511147) (lf 1892455) (lf 103915728511147) (lf 103915728511147))) (node (node (lf 40134926082057) (lf 125908377215173) (lf 7852564565) (lf 40134926082057)) (node (lf 101715094446217) (lf 14430134419) (lf 3522871) (lf 101715094446217)) (node (lf 6778331173) (lf 15101304989) (lf 6778331173) (lf 6778331173)) (node (lf 3288702993) (lf 57731139051561) (lf 3288702993) (lf 3288702993))) (node (node (lf 148437157003280) (lf 99135754527523827993837576) (lf 16376365244) (lf 148437157003280)) (node (lf 981871590655615122) (lf 103367511405016791359471638) (lf 3178833) (lf 981871590655615122)) (node (lf 6912598055) (lf 123710025212121) (lf 6912598055) (lf 6912598055)) (node (lf 1387172460931350548) (lf 15906726117) (lf 1387172460931350548) (lf 1387172460931350548))) (node (node (lf 10134659219) (lf 1925325) (lf 3482023) (lf 10134659219)) (node (lf 12819112095) (lf 53332287332377) (lf 3391845) (lf 12819112095)) (node (lf 6789194545579406164104) (lf 15772459235) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1548349) (lf 1958119) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2483101701) (lf 105015844126878) (lf 811091) (lf 2483101701)) (node (lf 2080579607) (lf 14027399313) (lf 3457321) (lf 2080579607)) (node (lf 123705863938193) (lf 53332555767837) (lf 1523770) (lf 123705863938193)) (node (lf 1433647) (lf 108203214755541699262988326) (lf 1433647) (lf 1433647))) (node (node (lf 92919001391241) (lf 1026932878649892996) (lf 2007253) (lf 92919001391241)) (node (lf 7969822190145161576584) (lf 102762089264516544363790356) (lf 3375425) (lf 7969822190145161576584)) (node (lf 95119098552483) (lf 8265136760400524181660) (lf 95119098552483) (lf 95119098552483)) (node (lf 11879702697) (lf 15638257865) (lf 11879702697) (lf 11879702697))) (node (node (lf 1187857) (lf 128107668906183) (lf 16040845503) (lf 1187857)) (node (lf 85837127663781805736230924) (lf 9076798002144061571222) (lf 3424597) (lf 85837127663781805736230924)) (node (lf 126455515504802) (lf 123709890961569) (lf 126455515504802) (lf 126455515504802)) (node (lf 170432221659158) (lf 15906726061) (lf 170432221659158) (lf 170432221659158))) (node (node (lf 15944596496389) (lf 7315628109) (lf 3227913) (lf 15944596496389)) (node (lf 14966579355) (lf 119311441764553) (lf 3539301) (lf 14966579355)) (node (lf 8560118009301034123400) (lf 1876069) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 33539064438813) (lf 16040911023) (lf 33539064438813) (lf 33539064438813)))) (node (node (node (lf 78582687194285503361908741) (lf 1441222253663977504) (lf 2007219) (lf 78582687194285503361908741)) (node (lf 10256777031044749778962) (lf 5839167571) (lf 3424565) (lf 10256777031044749778962)) (node (lf 1008894837687255184) (lf 123709890977949) (lf 1753174) (lf 1008894837687255184)) (node (lf 11745452199) (lf 8781695141208057757862) (lf 11745452199) (lf 11745452199))) (node (node (lf 24740957921293) (lf 127008023060679) (lf 974951) (lf 24740957921293)) (node (lf 32437539397651) (lf 121510330671253) (lf 3547567) (lf 32437539397651)) (node (lf 125905692598437) (lf 15101321375) (lf 125905692598437) (lf 125905692598437)) (node (lf 11879653521) (lf 15638241449) (lf 11879653521) (lf 11879653521))) (node (node (lf 5435957257) (lf 128107132035269) (lf 15973728446) (lf 5435957257)) (node (lf 6936696433977169445004) (lf 1777753) (lf 3359063) (lf 6936696433977169445004)) (node (lf 26940786663433) (lf 1013431976714698912) (lf 26940786663433) (lf 26940786663433)) (node (lf 11584834534455803985946) (lf 1941677) (lf 11584834534455803985946) (lf 11584834534455803985946))) (node (node (lf 5704458261) (lf 15906513101) (lf 3244303) (lf 5704458261)) (node (lf 1318945) (lf 119311441666201) (lf 3252619) (lf 1318945)) (node (lf 129204361732267) (lf 107598678058756990325784612) (lf 129204361732267) (lf 129204361732267)) (node (lf 4094009373) (lf 15906513073) (lf 4094009373) (lf 4094009373)))) (node (node (node (lf 13221798021) (lf 55530236715013) (lf 1859795) (lf 13221798021)) (node (lf 1253401) (lf 5839151123) (lf 3359031) (lf 1253401)) (node (lf 12013887651) (lf 123709890928845) (lf 12013887651) (lf 12013887651)) (node (lf 16040583343) (lf 1908841) (lf 16040583343) (lf 16040583343))) (node (node (lf 95118293049477) (lf 1646665) (lf 16577781975) (lf 95118293049477)) (node (lf 120409073885339) (lf 9003002017000365523092) (lf 3457353) (lf 120409073885339)) (node (lf 2751782947) (lf 1843297) (lf 2751782947) (lf 2751782947)) (node (lf 169328817504276) (lf 1071986469458690218) (lf 169328817504276) (lf 169328817504276))) (node (node (lf 11879587985) (lf 8560262138234951729288) (lf 3227907) (lf 11879587985)) (node (lf 8117414157133615890572) (lf 53332287348809) (lf 3539287) (lf 8117414157133615890572)) (node (lf 10920940892388331929636) (lf 6913040483) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 855787295844221098) (lf 15906480301) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 117108257235091) (lf 14832738445) (lf 3408153) (lf 117108257235091)) (node (lf 6509830173) (lf 123709622395033) (lf 3416479) (lf 6509830173)) (node (lf 837765199746654370) (lf 9003074085041039229092) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12684992669) (lf 130857454665904) (lf 12684992669) (lf 12684992669))))) (node (node (node (node (lf 1335443) (lf 516127) (lf 1007735) (lf 1335443)) (node (lf 117108525670533) (lf 15101206733) (lf 3490077) (lf 117108525670533)) (node (lf 123705863954585) (lf 999920078253867162) (lf 1277980) (lf 123705863954585)) (node (lf 8707709976289488486540) (lf 57731273252903) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 9740061028098951421956) (lf 125907571875973) (lf 958565) (lf 9740061028098951421956)) (node (lf 119307817394313) (lf 14698569875) (lf 3359035) (lf 119307817394313)) (node (lf 6778363941) (lf 14832804045) (lf 6778363941) (lf 6778363941)) (node (lf 11215841098488869093392) (lf 15638257893) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 1302673) (lf 119310502125765) (lf 15839494332) (lf 1302673)) (node (lf 1286173) (lf 122610110881991) (lf 3342673) (lf 1286173)) (node (lf 127004935774371) (lf 123710025212113) (lf 127004935774371) (lf 127004935774371)) (node (lf 1387172460931350548) (lf 1941739) (lf 1387172460931350548) (lf 1387172460931350548))) (node (node (lf 10403111059) (lf 1925339) (lf 3514795) (lf 10403111059)) (node (lf 14966595743) (lf 48933972287513) (lf 3424613) (lf 14966595743)) (node (lf 8560118009301034123428) (lf 15369789603) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 499771) (lf 1958063) (lf 499771) (lf 499771)))) (node (node (node (lf 4630585349) (lf 4228358177) (lf 2023669) (lf 4630585349)) (node (lf 5838675991) (lf 15101206673) (lf 3178801) (lf 5838675991)) (node (lf 123705863905425) (lf 53332555702301) (lf 1638472) (lf 123705863905425)) (node (lf 4228259887) (lf 108203214782563297027211302) (lf 4228259887) (lf 4228259887))) (node (node (lf 110512261177481) (lf 1630279) (lf 16443547861) (lf 110512261177481)) (node (lf 7969822190145161560200) (lf 102762974726248130400632852) (lf 3408193) (lf 7969822190145161560200)) (node (lf 125905424130211) (lf 1826911) (lf 125905424130211) (lf 125905424130211)) (node (lf 97318390276241) (lf 15638257833) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1140957193) (lf 119310502125705) (lf 16510730462) (lf 1140957193)) (node (lf 103914654638235) (lf 9076770979996205891734) (lf 3473749) (lf 103914654638235)) (node (lf 1384489) (lf 123709622460577) (lf 1384489) (lf 1384489)) (node (lf 170432221462550) (lf 1941733) (lf 170432221462550) (lf 170432221462550))) (node (node (lf 1946361877) (lf 100344827939109294114897932) (lf 3326217) (lf 1946361877)) (node (lf 12819095703) (lf 119311441764505) (lf 3359079) (lf 12819095703)) (node (lf 8560118009301034107016) (lf 107598678076773038304280644) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 499757) (lf 16040960233) (lf 499757) (lf 499757)))) (node (node (node (lf 11074084997) (lf 1613893) (lf 2023651) (lf 11074084997)) (node (lf 118207768879251) (lf 6107603027) (lf 3473717) (lf 118207768879251)) (node (lf 11208532131) (lf 14832853205) (lf 1835104) (lf 11208532131)) (node (lf 12819226795) (lf 9076843046387410583718) (lf 12819226795) (lf 12819226795))) (node (node (lf 24740957888517) (lf 14362935495) (lf 974935) (lf 24740957888517)) (node (lf 102815008792731) (lf 9003002018649834406084) (lf 3342663) (lf 102815008792731)) (node (lf 125905424130181) (lf 14967070935) (lf 125905424130181) (lf 125905424130181)) (node (lf 797232803100295312) (lf 128108474212521) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 11879456909) (lf 128107668971721) (lf 135255903944894) (lf 11879456909)) (node (lf 8117414157133615939732) (lf 53332287348821) (lf 3408215) (lf 8117414157133615939732)) (node (lf 57727649128487) (lf 1013431976446263456) (lf 57727649128487) (lf 57727649128487)) (node (lf 11585104751533025091610) (lf 15906480301) (lf 11585104751533025091610) (lf 11585104751533025091610))) (node (node (lf 5704491029) (lf 14832738501) (lf 3326223) (lf 5704491029)) (node (lf 6509830175) (lf 123709622493385) (lf 3449251) (lf 6509830175)) (node (lf 102815948431523) (lf 107598678076771388835266596) (lf 102815948431523) (lf 102815948431523)) (node (lf 103916399599773) (lf 130857723298000) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 1122313) (lf 55531042021381) (lf 1859763) (lf 1122313)) (node (lf 10330573015638421454868) (lf 14430150867) (lf 3408183) (lf 10330573015638421454868)) (node (lf 1351717) (lf 15101305045) (lf 1351717) (lf 1351717)) (node (lf 1450033) (lf 57731273498697) (lf 1450033) (lf 1450033))) (node (node (lf 112710479093893) (lf 40136939708425) (lf 15906611389) (lf 112710479093893)) (node (lf 120407194820755) (lf 1761367) (lf 3195211) (lf 120407194820755)) (node (lf 3154452519) (lf 70925010313249) (lf 3154452519) (lf 3154452519)) (node (lf 169332575797284) (lf 1941613) (lf 169332575797284) (lf 169332575797284))) (node (node (lf 14027071633) (lf 8560262142083443769480) (lf 3252619) (lf 14027071633)) (node (lf 2080595991) (lf 53332287348761) (lf 3440993) (lf 2080595991)) (node (lf 10920940888539839889416) (lf 7181475939) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 855787295844221082) (lf 1957999) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 117108525670547) (lf 1712209) (lf 3424537) (lf 117108525670547)) (node (lf 6509830169) (lf 977398781112287384) (lf 3383707) (lf 6509830169)) (node (lf 1053937981860438178) (lf 8707908163813707907236) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 103916332482716) (lf 129757943038128) (lf 103916332482716) (lf 103916332482716))))))
set_option maxRecDepth 65536 in
private def p2485116 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab615684050565 0x12a159c44d07f5 0x123a28ec10d020a 0x124a247c47109f2) (w 0x118c24a451f89fa 0x125618f844088c7 0x98c22e84f50981 0x12410644c18002)) (q (w 0x13f42654049808e 0x12ce23584b28997 0x125c290c4f309d1 0x422f845c8a47) (w 0x116c27d847288bb 0x2cc22fc001008a 0x3340658037016a 0x149e27f849c8a4b))) (q (q (w 0x8440e58529895a 0x14ae21a81a30282 0x1082277c4ff09dd 0xa3c1aa42a7854e) (w 0x134623384d08a5b 0x6fa297c125037d 0x118423b45318242 0x43c0254461808a)) (q (w 0x14ce268849888ef 0x124e24984fd08f9 0x126a29ac3f106a9 0xca4224449b88d6) (w 0x3a403380988a6f 0xd8c1d5839280cf 0x11ae23584a481d3 0x1112252c29f059d)))) (q (q (q (w 0x13ec25f45398652 0x98e022826308e6 0x127624e84ff08f5 0xbd428a44bf813e) (w 0x139e27b84e68a77 0xb3229ec2fb0a25 0xac229fc3330876 0xa8415c4541852a)) (q (w 0x139627e84e48a87 0x12a2a2c465092d 0x133a2a3c19301ca 0x842267c4e909e6) (w 0xf9422844e98406 0x9e413b84408a93 0x6c41ea83fe84f3 0x15361e7837c8a97))) (q (q (w 0xdf2241c4fd0905 0x65c025454f87b6 0x154e21485128aa3 0xac20e2c5330389) (w 0x45c0b745558a66 0x7ec222416f82da 0x156621d85148aaf 0x77c0f080e50aa1)) (q (w 0x156e10081de8aa3 0x114a2aec17703c1 0x12a2afc3330876 0x13a22b0c2090416) (w 0x119c24344e983ce 0x121e112837a88cf 0x1462266c4f70999 0x148c0df4563824a))))) (q (q (q (q (w 0x7022b3c3750acb 0x154121456980ea 0x11c08a456b848a 0x3ac06141138226) (w 0x4560f381be8187 0xf142b6c36506f5 0x15c60d6804a8adf 0xfda2b9c2a1056d)) (q (w 0xa8415e4575878e 0x39c02e804a8aef 0x135627f84d481cf 0x5722bbc3170aed) (w 0x72a2bcc3a10282 0xe5a2bdc4350282 0xd8c21e82350752 0x11de08384768afb))) (q (q (w 0x6260fc81790311 0x1202113c2270701 0xee41ff448189c2 0xac603a82b08aff) (w 0x28a2c0c3ab06f9 0xab22c1c0fb004a 0x86c2a045858436 0x161617185848a83)) (q (w 0x162603b8587861a 0x160a2c5c35d06dd 0xe9c1be458d80e2 0x1196232848c8b1f) (w 0x1122c8c4930145 0x13dc23f447388e6 0x13de174858288ff 0xe32247c48f0089)))) (q (q (q (w 0x10dc0e645838462 0x15142464593811e 0x151610d858a891b 0x117a2c5c1250385) (w 0x164a045c08d0116 0x23610182110a52 0x164a294c317060d 0x10a415845958406)) (q (w 0x28c24981c08563 0x166617280750b2f 0xaba2cdc06f0b2d 0x16622cec1c10a66) (w 0xf4c22045998852 0xe422d0c40f0b3f 0x11b22d1c43907ca 0xeb41c9446d89ea))) (q (q (w 0x1696207841107ca 0xb122d3c40b0b39 0x10441bf45a9852a 0x103c227437f8706) (w 0x9dc13982588707 0xc0c18082c884b3 0x16b614a82ae8b57 0xfea04bc0970599)) (q (w 0x3522d7c3e30792 0x106416840d58076 0x46c21042cb8596 0x9cc13d83fa8237) (w 0x7dc0bc81dc85a3 0x6cc0d5804a8b63 0x6ce17883508357 0x151a2d9c3330516)))))) (q (q (q (q (q (w 0x13fc253454780ba 0x115a0ebc1d70922 0x116c0004457865e 0xa5404782c28003) (w 0x10f411a83908587 0x129e216857688b7 0x14a20c4c3cd0311 0xb6c16144ff8542)) (q (w 0x14a6171858c8587 0x15a22bbc4010b4d 0x7b429245698852 0x56234801483db) (w 0x112234c4750089 0x130c137404588e2 0x11c627984bc84df 0x9ba23ac4f309e1))) (q (q (w 0x138426d426f89e6 0x12a627e84a8897b 0x11200ac4b50029 0x13ec000404589f2) (w 0x11e627a84788003 0xb0a237c4ab08dd 0xf2413442c3886e 0x30400443c9830e)) (q (w 0xe5420b83988957 0x12ae25581de872b 0x12d60dd81b90011 0x704261c51f093d) (w 0xda41de44db839a 0x2940b344e187d2 0xcbc22940a582d2 0x13c62c982c30402)))) (q (q (q (w 0x9a2279c5270af5 0x13e616684f58546 0x146227dc3d5088d 0xd741c644fd8856) (w 0x11f426585848a4b 0x163627683748b0b 0xdd425dc4e50975 0x161429445a7848a)) (q (w 0xdc2294c071061a 0x70a2c2c35d0742 0xdd427685b58936 0xd6c09d839289db) (w 0xdea2dbc37102ba 0xaba111c2230752 0x112214bc2970616 0xd52185c3db0856))) (q (q (w 0xf3c22045b98516 0xea41be45bb8856 0xf8c22745bd86c6 0x128e25e84a28b7f) (w 0xe222e0c19b0295 0xfac228438987be 0x15e4279848887d7 0xa6c14e84c08913)) (q (w 0x6e00d822c8537 0x13b214ec4750941 0x70a260c425024a 0x130420684ed8aaa) (w 0x15a2260c425024a 0x27c23e84f38a3e 0xb9c03880f903e2 0x15c60da85708b87))))) (q (q (q (q (w 0xb0e2c984a30585 0x128e0dd80bb03bd 0x36006800f09d9 0x3e213812b0385) (w 0x132c0e180130561 0x34051847d0a3e 0x66c228400d80e6 0x3fc2cc40138332)) (q (w 0x66e1da854c80e7 0x4c609881390011 0x110a158c389089d 0x3ec04f4389879e) (w 0x130603a84c089db 0x136a267c4cf0555 0x132c26b454d80ea 0x9140a8838c8b33))) (q (q (w 0x1394238847506ea 0xe7c1ae84d709b2 0x11c600e822a82a3 0x13da26cc1250b09) (w 0x10341bb44f780de 0x171614a82c08b0b 0x262238c47106f5 0xb3c16480f100ca)) (q (w 0x12fe25f81cc8b8f 0xe041be83d90455 0x126c0df436786ce 0xdfe112837e8703) (w 0x71a24dc21b0981 0x71e03780f90b22 0x90a158c32f0561 0x11721b7c36f0976)))) (q (q (q (w 0x6640a5406980d2 0x15242d1839906d6 0x3bc229439987ca 0xb2416582a50132) (w 0x11ac0e742cb8666 0xe3225dc43509ba 0xb1420681cf053a 0x23c17082310976)) (q (w 0x4f422f429d886a 0x6c41fc438d827e 0x113c0798450881b 0x121a22fc3e50872) (w 0xccc2274487885e 0x130621584448977 0x116a1c4c42b0711 0x17261b1857d0b82))) (q (q (w 0x172e1f083690725 0x17361f0836908b5 0xdea2e7c12506f1 0x174e1b185d18856) (w 0x10e42a445d5874e 0x125621684948a93 0x1672252c2ef0949 0xf1c134459d8852)) (q (w 0x9a22ecc3d30baf 0x140a2edc3cb07b2 0x126a281c07700de 0x114a24dc2e7074a) (w 0xf9c22845dd8662 0x17860cb817e8bbf 0x5e0b3801702d9 0x113a0b3c4250a89))))))) (q (q (q (q (q (q (w 0x168c1f28237058e 0x12f625e84ea8a8b 0x13ae10d842506e9 0x160e1cf835d0b05) (w 0x1492116c22d0579 0x51c1c94525873e 0xedc2b645a386d6 0xdee1db837a8adb)) (q (w 0x936169824d0599 0x782043c0870011 0xc13384ab0bc2 0xe06081bb000e) (w 0x3061ae839f06e1 0x99e289829f0a29 0x147c16284050381 0x27c23d847d09aa))) (q (q (w 0xa72162c23105c2 0x4ac1ba429d8746 0x2b2095c427043a 0x50414e409b8136) (w 0x23c16f84ec853b 0x79c10184da85c3 0x13b60bc81e08957 0xef2246c48d037d)) (q (w 0x105c2f0c197033a 0x17561e785d48bc7 0x88a2e6c3ad0b99 0x10ac0cd422386c6) (w 0x163e1b1858e8337 0x59a25dc43b0975 0xea42e44167873e 0x14be213852e8753)))) (q (q (q (w 0xd9a0e3c1f1038d 0x10e41cc4367800a 0x36214800c8733 0x15122a6c4290a99) (w 0x10cc16245458872 0x162e213858a858b 0xd9a26cc42709b1 0xc5c22043678856)) (q (w 0x2f418345c9885a 0xa5416b859c8bcb 0x114a2f3c30d00ee 0x12740e645e98402) (w 0xccc17983528bd7 0x25e15280968bdb 0xdf22f7c3c70885 0xf1c22345f1878a))) (q (q (w 0x17d605e80d88be7 0x9d61fe827507f1 0xaba2fbc3250889 0x12d42ae42af80ea) (w 0x11122aec1f7017a 0xf222fcc44304f6 0x15821e4c18707ae 0x6ac1e443d78076)) (q (w 0x3ac1eb80050aba 0x5dc0fb81dd03c2 0x10b429c43c98372 0x124e249809e87af) (w 0x49426c85230229 0x23607c808c89b3 0xb2a0afc12502bd 0x22416942cb8876))))) (q (q (q (q (w 0xa423684688a47 0x11b609081bc8053 0x52a2aec0fb0b35 0x8c416041198232) (w 0xb06047854c8297 0x7940f883d70a0d 0xc5c19382688a9b 0x17ee19485068b37)) (q (w 0x15f428c45fd8a26 0x15f628d85150a1e 0x586200848d02c1 0x7940f7830b0a15) (w 0x179615185e4891b 0xadc15c82790035 0xf5e0fd83d68037 0xe4a29cc1fd0a71))) (q (q (w 0x68c0b045ff87ca 0x10042ae41618242 0x180621b85148abb 0xe62301c4350a35) (w 0x18043018235075a 0x7c42fe848c8733 0x15742fe85ba8c0b 0xba401282a90c0a)) (q (w 0x584285455d8a1e 0x71c283854d0a72 0x157428c8563074a 0x145c287802505d2) (w 0x14241cc842d0802 0x5e4270860282c3 0xcac18d83db04d2 0x1234283850b0a1a)))) (q (q (q (w 0x71e0f881ef03ce 0x12362bb83090b75 0x15761728075038e 0x146424d83990a1d) (w 0x142428b85130aba 0x75c286416182c2 0x80405881db0a62 0x177419884ff0a16)) (q (w 0x125422285db07b6 0x101c2188401063e 0x1d424641d78856 0xe660e381d70a26) (w 0x143c28a82350595 0xb5416d82e70c06 0x71c0eb85130732 0x71e0b08509013a))) (q (q (w 0x143c17b85730bb1 0xdc41bb83a5042e 0x6fc1df84970a42 0x10b418f854d092a) (w 0x17620ebc4090802 0xf9422783f70662 0xb2e1ce83a10a36 0xb9e1f283ad07ed)) (q (w 0x10cc28a83330365 0xdc41df82e70a36 0xabc184828b0596 0x143c20584090862) (w 0x148424c84d10936 0x144c03a81c3092e 0x158c0b0851903ae 0x6ce2008509038e)))))) (q (q (q (q (q (w 0xabe190831304d1 0x113c14583e306a2 0xb5416d85150666 0x144c24d850f0366) (w 0x71c28c856303ae 0x58628481610862 0x9a20d9c3e50975 0x10b422285f9062e)) (q (w 0x75e1148268838f 0x77a114c2f106ad 0xcdc30042cb83f6 0x113c2b883f90bb2) (w 0x10c41d783e508be 0xaf20b0c60302c2 0x146a123c2b9048e 0x9a215ec5150866))) (q (q (w 0x101e18d83998656 0xaaa03fc07f010d 0x102c200821b05c6 0x10242008566810f) (w 0x1841fc44098436 0x22246c3f70817 0x110a2a6c08100f6 0x5e4270455d83f2)) (q (w 0x10ac09a854e8aef 0x4dc0978008826b 0x111c2bb84068a9f 0x141c285850d07aa) (w 0x7940f881ef03ce 0x8322edc4350a36 0x1144227817501e6 0xfa41e684e10aee)))) (q (q (q (w 0x1806203850682eb 0xfe413c80610521 0xe9c2ea845b07ee 0x7640be460386c6) (w 0x5d42108197023a 0xa7c2cd836909c2 0x9a208ec4430882 0xf940ba81ab05a2)) (q (w 0x964134417588be 0x143c11a85cd075a 0x6fc24c84d1010e 0x144c0ba850b024e) (w 0xc243018519023a 0x113c19b85d90882 0x10c420083e50a92 0x10dc28a84350a36))) (q (q (w 0x102208ec5db067a 0xeb4284850f0ac6 0x10d428d839d075e 0x184025417d8a32) (w 0xe4c1fb83f90026 0x113c19b85d902fa 0x10b428983e508be 0x10c408e84110856)) (q (w 0x10dc28a84350a36 0xcdc22740138bb6 0x4761d7840c80c3 0xfb423b82af0bd9) (w 0x145c199844f07d2 0x58428284310026 0x10dc28a84350a36 0xd8c1d385448027))))) (q (q (q (q (w 0x4c17a84350a36 0x58428284370a2a 0x134c093838087d3 0x5d40f280870a16) (w 0x176422084430612 0xf9403083e90a32 0x10d428d84310802 0xbd428782ef0a26)) (q (w 0x145400982f30a2e 0x21e0b08505086e 0x7bc22381750a15 0x1840be85d903ca) (w 0x10441f483e50a8a 0xbbc17a8513010e 0x10dc28d85150026 0x5842188505086a))) (q (q (w 0x21e13a82688027 0x58621583cf0c05 0x9e122856b004d 0x163a0bac1f10379) (w 0x17541e7822b003a 0xcac01f80dc803b 0x7613b801c807f 0x16b20bec42d0a71)) (q (w 0x84a115c30d00ee 0x35a109c1ef0346 0x35402542458636 0x147c0e040d58176) (w 0x86c0a842f38852 0x86c267837482a3 0x10940a8438186ba 0xfa6213811482a3)))) (q (q (q (w 0x1502042c0850011 0xb5c2894401884a 0x734048838c8813 0xf6c2ae438d8396) (w 0xe4408b85c087b7 0x2f41224117872e 0x10361d1850e848b 0x1672218c03d0311)) (q (w 0x62413444778532 0xc6c195803d0272 0x9a209cc1fb0616 0xc2e0dd80bb09da) (w 0x17e4221831b0bad 0x6ec15344cf888a 0x31607580c4854f 0xaaa27dc1fd09f5))) (q (q (w 0xa6404a44c98992 0xc5c0eb4095852a 0x77406281e083af 0xa6621385ce818b) (w 0xdce1b9840306f1 0x91204bc301012d 0x1e4007424583f6 0x1ae0358476801f)) (q (w 0x87c00785330559 0x155400742ad80f2 0xaaa007c079043e 0x1e627384cd0b0a) (w 0xde619583dd0891 0x69a0b4c14d02d1 0xc6c2fa41a7891e 0x11de2da84d28807)))))))) (q (q (q (q (q (q (q (w 0x762dd801d0ba9 0x1792237c46f098d 0xb640a5448f8636 0xe8c28444c7852a) (w 0x134e20b83bc899b 0x111418985d90885 0x14e6190844089cf 0x16322a0c5d904d2)) (q (w 0xdc0948021002a 0x15161928556802b 0x1572200c2d90801 0xf4004455587aa) (w 0x1c404f40dd81ba 0xd8c09a456381f2 0x4660ca8118826b 0xf6a030c43b00c1))) (q (q (w 0x4c0e541958856 0x161600981cc87b7 0x160a185c1f70615 0x10cc26345838866) (w 0x100e0fd8402898f 0x12aa1bcc1fd06f1 0x7a404644ab8026 0x7a621b82c0811b)) (q (w 0x136a115c4290455 0x4c25f42c18026 0x3560fb80d4897f 0x1e2007c425001d) (w 0x10b400d4079884a 0xe0621283808037 0x5226dc4270acd 0x10dc1c64015843a)))) (q (q (q (w 0x8ae16b822a843b 0xe021c6c42709b1 0x1b400a4381873e 0x4d61d58134802b) (w 0xeae03b81f10381 0x8e206ec54d01b9 0x17ac2b142f185e2 0xc5618a826889b3)) (q (w 0xffc2a6c3d50a15 0x2122b1c19f0346 0x149c1ed407d80fa 0xd942f840858276) (w 0x163629385928acf 0x11602284c50505 0x19e1698067060d 0x131603785910379))) (q (q (w 0x14221f4c12507d1 0x67c0d183ff0772 0x164601785088b1f 0x7340a281430115) (w 0x1dc0ba408b8396 0xdf6238837c82eb 0x36c06b803b0aa1 0x68c2c8806288e3)) (q (w 0xc8c2964551833e 0x23c24943238a3a 0x1d42b482db0927 0xe2c12082328b23) (w 0x16642634233871e 0xc3406542418802 0xe2e19b848e8197 0x123e1e9832b0881))))) (q (q (q (q (w 0x8ca273c4e70a2d 0x157c28b4233896e 0x8ca2c9c201096f 0x134131846106c2) (w 0x9a428d804b04d6 0xf7c1f183e507ce 0x17a422883370672 0x134404f82970392)) (q (w 0x124424c84ef0902 0x81410385690b2e 0x10ec21480750026 0x101a102c5930402) (w 0x8ce22884fb07c6 0x10ec10085070a16 0x145410281ef03e2 0xb9425b8514840b))) (q (q (w 0x81407f851684c7 0x1452102c20104c6 0x81610082050abe 0xee40b542638b22) (w 0x47c284850f0056 0x70c2c584010276 0x149c28f84cb039e 0x23c04f847b08fa)) (q (w 0x1d4009809d03a6 0x4e428c82db0852 0x143425183c90012 0x7bc0f385070a16) (w 0x80413181e503e2 0x103c278402b840a 0x12442a2852709aa 0x145c10185690a1a)))) (q (q (q (w 0x3fc07c82050a0e 0x174a015c02b041e 0x145a09cc27907b2 0xbfc1a9416b85ca) (w 0xecc1fb41c38b72 0x84045420587a2 0x12442cb85270046 0x146c00980750ad2)) (q (w 0xccc11440218a1e 0xbc12d420f8516 0x96e072820c8453 0x19e151833700cd) (w 0xccc131c535089d 0xcc4131426b8876 0x110424783c704d2 0x7a428a4263864a))) (q (q (w 0x113c0ce820c83d3 0xccc13580e504f3 0x1772135c43b0abe 0x9a4082833104f2) (w 0x151424783c704c6 0x70a131c3250882 0x9a41988307019e 0x123c1e382630832)) (q (w 0xc942a2844104d6 0x70e154809d0bee 0xf9c22980b90419 0x1841518337060e) (w 0x110424783c704d2 0x7a4131c43b0aae 0x224255426b8056 0x92c12b850d059e)))))) (q (q (q (q (q (w 0x64c1fd83f90522 0x114419c8049041a 0x10ec13483e30b7e 0x10fc2ce829303d2) (w 0xc2418d84cf03f6 0x70c0b5848f04d6 0x10a403a802b0a0e 0xb4c04484d88387)) (q (w 0x22a12bc02b0526 0x13400684910a4e 0x3621a85610ad2 0xc4c2d9823900cd) (w 0xccc0d985bf0a82 0xac04e81e90876 0x9ae17882cc809b 0x111213cc3d30a71))) (q (q (w 0xc4c151830703b6 0xccc2df855f04d2 0xb4a14bc2790876 0x83c077823909ea) (w 0x9e414b825b041a 0x113c0ce85bf0366 0x83e2af83330876 0x7a213cc3c709c1)) (q (w 0x93411c41e98056 0x9ac169424d85a6 0x30c05f820c84d7 0xf9c183845303b6) (w 0x176403082a3066e 0x2fe21d84450882 0x7c05182f308f9 0xac108819f00c6)))) (q (q (q (w 0x44c0b5807101f2 0x12ba061c0c7013a 0x12c061829789e6 0x30e21d845107ce) (w 0x6ac284852b0a15 0x30c22683fb0ae2 0x1764196827304fa 0xac15483370672)) (q (w 0x1340f480bf01f2 0x82061c1c3018e 0x101412b806304a2 0x3e4015800d0ac2) (w 0x18e28d84350876 0x3bc12682930b39 0x67c1ff8063041a 0x274089816b00e2))) (q (q (w 0x114c28b830d018e 0x18e21d844f07ce 0x9f403182970421 0x3e401583d304e6) (w 0x31c02681e9017e 0x18e28d80c30386 0x1014010828d0b1d 0xac2ae800d0a16)) (q (w 0x114c2b0816b01f2 0x7a421d851b0186 0x5a2006c1c3009a 0x154402180050032) (w 0xb4c1668239049e 0xc2b180990a12 0x10fc1f883ef0a16 0x1584105800d07aa))))) (q (q (q (q (w 0x31c05f809d0226 0xa8c22783e708a6 0x30c2df806304d2 0x1340f4843b0a36) (w 0x1212001c19f0386 0x4a410f81ed00f2 0x1c40e5808b0286 0x50c1c74005886a)) (q (w 0x1284241847503da 0x6941ae8005093e 0xf3c28585190342 0x9241ff83bf07aa) (w 0x934166822f0472 0x143410680ef05a6 0x3e4015819f0006 0x145c186816b00e2))) (q (q (w 0xf9c1ef8453086a 0x18c13482a3089e 0x10ec28d80c30b7e 0xe0e1804d03d2) (w 0x28c005804f0115 0x149c241847f019a 0x84425684af0962 0xac28d84350006)) (q (w 0xc340b5807101f2 0xe0e1804d0a2e 0x15c428785290a11 0xcb413982d105ce) (w 0x58403085190bb2 0x2fc00183e508be 0x7a428b80c70552 0x15fa001c1c3009a)))) (q (q (q (w 0xc542964005851a 0x9aa005c51d0646 0x143a006c413081e 0xabc28385b30b86) (w 0x22420785bf0016 0x3bc25d83e70096 0xccc0d9800d0abe 0xee41d78020801b)) (q (w 0x5540cf850902da 0x7c1ed82110276 0x118c03985270962 0x2740e985690922) (w 0xaca00cc0ff0056 0x145a010c3370bb2 0x34211816b0032 0x15842ef40038006))) (q (q (w 0x2c2b0400d8096 0x16fc227845307ce 0xe00181e88017 0xc2c00481330861) (w 0x133a00cc3c904d2 0x23c25f404383ca 0x3fc1c58515009b 0xde428b816b0032)) (q (w 0x1d40f2802b0bee 0x7bc28581f10a0e 0x13e00181e70a1a 0x6419583dd088d) (w 0x2c28b40198716 0x13416180ff065e 0x7c428380750056 0xb6c00181e70a1a))))))) (q (q (q (q (q (q (w 0x103c00c800b8a2a 0x141c285850d009e 0x7940f881ef03ce 0x10c00140198006) (w 0x6ac14680208057 0x101c10585610b7e 0x7bc28584fb0466 0x103c00181e70a1a)) (q (w 0xac27e849b0a1e 0x103c00580190a12 0x7c4283400b8056 0x14fa001c0030016) (w 0x23c28a826705d6 0x702005c5130112 0x16ec28c40198926 0x14342ca85148043))) (q (q (w 0x124429383d704c6 0x144c21680c70bfa 0x49c0df402b8006 0xac0108043884e) (w 0x7bc00180c70bfa 0x50c22e40218a16 0x140403680688057 0x5c40c184590192)) (q (w 0x12a425681d5042a 0x73424f85270906 0x3e40f9808d0406 0xbdc287404f886e) (w 0x146c1f882c506a2 0x76c2a4845500de 0xc1c058804f0a1a 0x176428a82a10662)))) (q (q (q (w 0x2c24a831f041e 0x144c216851709ce 0x2e07c81f30006 0x16fc1fc83390ae1) (w 0xc5c2cd85d907c6 0x13e216843b017e 0x18621685ef038d 0x22c04f81c90a49)) (q (w 0x13bc2408023047e 0x542cb84db0a4e 0xd7417484910932 0x143c0218427024e) (w 0xebc1dc85190a36 0x3e40f9839d076a 0xdfa00ac06f0026 0x146408f850f079e))) (q (q (w 0x146c02181bd058a 0x80423e85490a3e 0x23c16f804d05c2 0x1bc00a804f0a2a) (w 0x7cc00185130016 0x84285850701f2 0x1564228400b8a12 0xa441748049009a)) (q (w 0x1bc1fc83b90a1e 0x145c2d783e30406 0x1254193859b0a1a 0xf540d884410aba) (w 0x5f428380f9085a 0x142400580030a26 0x56101857a8017 0xff2010c4390bfd))))) (q (q (q (q (w 0xb1c11b4023851a 0x13e03782e0809b 0x18e22881970779 0x12d2034c22104d1) (w 0x2f406d8471007a 0xa8c19b82c880db 0x1ce1b1858080e3 0x1d61df821706e5)) (q (w 0x26a03cc43b08a1 0x121a045c04700b6 0x10b429b408d8766 0xba401284c48133) (w 0xa7c17782b8804b 0x27e0fe80988137 0xfda033c43b00cd 0x1dc2ce40a3878a))) (q (q (w 0xe9c28d40bf83e2 0x3261c282388187 0x146a06dc3850475 0xda428d40ef86c6) (w 0x44e1f2851a81f3 0x146a094c3910a35 0xe4c28d4155872e 0x5a61ca851a82c3)) (q (w 0x5320b5c39b0a35 0xeb428d414d870a 0x5f61c283ba82e3 0x146a0c1c3b10a35) (w 0x10f428d41b3875e 0x70621c851a837b 0x146a0e1c36b0a35 0xfb428d41c787c2)))) (q (q (q (w 0x75611a851a8393 0x146a0a3c1470a35 0x169428d41498292 0x7b62db851a83d3) (w 0x146a107c5bd0a35 0x117c28d42158446 0x88e2ea851a8443 0x146a119c5490a35)) (q (w 0x173428d42358b96 0x8ee1d4851a8473 0x146a11fc45b0a35 0x15dc28d411d823a) (w 0x3a6074851a8493 0x146a126c3850579 0x7428d4117822e 0x4d609a851a803b))) (q (q (w 0x146a127c5a30a35 0x9e428d41398272 0x86010851a84a3 0x8a2039c0730a35) (w 0x11b2114c3b9051a 0xf24062425783ea 0xa2003c00702ee 0x15e40af818f00a6)) (q (w 0x4c0e7857b01c2 0x12f40b340298282 0x14e11884330b52 0x832014c21f0051) (w 0x123407985610326 0x316228844f07f2 0x3860e081130366 0x5a20afc1eb037d)))))) (q (q (q (q (q (w 0x44c227418f8366 0x28623d80a084c7 0x82135c0ef0841 0x98213cc0c301de) (w 0x89a139c27704e6 0x6a40254227876e 0x86c26d41a9835e 0x6be1ae81250746)) (q (w 0x6bc1d0802909b5 0x1244293812506ba 0xa6297849708ca 0x5520d7c3cd0491) (w 0x852124c1bd03aa 0x121a10ac42b07b2 0xbdc28b427d8796 0xa5e18f85168527))) (q (q (w 0x145a14fc2f90a2d 0xc9428b42af868a 0x43608685168567 0x145a085c10b0a2d) (w 0xc7428b42b98642 0xa1e1438516857b 0x145a161c3330a2d 0xcd428b42c58662)) (q (w 0xb261a38516858f 0x145a145c28b0a2d 0xd3c28b428f851e 0xb461a58516859f) (w 0x145a169c3490a2d 0xd3428b42db85fa 0xb96189851685c3 0x145a083c1070a2d)))) (q (q (q (w 0x43c28b4105820a 0xb9e1ac8516821f 0x145a175c3510a2d 0xd5428b42ef86a6) (w 0xbce1ab851685e3 0xa4217bc33d0675 0xcf41964291867a 0x10e0f7804285f3)) (q (w 0x52a102c2850409 0x109c0df414b8866 0xbf614b8444850b 0x9a2189c2c3089d) (w 0xc5612f825d04e2 0xfc400d8419089d 0xa5c175828b079e 0x10ec16185be8037))) (q (q (w 0xbbc02f82ea863b 0xc8614382e6863f 0x98a191c3830885 0x71c05142638382) (w 0x6ae0d583fa8147 0x64c0c884d307d5 0xb9415c82688323 0x98c11082f6864b)) (q (w 0xcc61628262865b 0x972086c10d0095 0x45212fc25f04e2 0x110208ac0150986) (w 0x2aa138c42d052e 0x4c0e740f181e2 0xa1628f8284839f 0xbfa09bc137044d))))) (q (q (q (q (w 0x89e17882ef0516 0x9260e181470491 0x824105810901a9 0x7dc03d84a30ac2) (w 0x6940d0846881ab 0x1d603a8440834b 0x114c2b0819d04b5 0xbfe207819d889e)) (q (w 0x7fa17ec42d05f9 0x41c02541ff8302 0x1f42894107821e 0xc0618082f68667) (w 0x13aa19ac53b0a1d 0x5aa19dc35d073e 0x840898171046e 0xcf618b857282d7))) (q (q (w 0x9aa0e7c141039d 0x60c124426b8856 0x91404084b48307 0xef40ec8450848b) (w 0x81c0e6424987c6 0xc1407682f6839b 0x81e15e82b681db 0x43215bc40b0521)) (q (w 0x44c0624105820a 0x404239410d8382 0x11bc01342bd81ee 0xb5c15540278506) (w 0x64e0c984508507 0x131a0eec20903b9 0x8c426a84ef0562 0x5e410642ab8866)))) (q (q (q (w 0x10441e683bd032e 0xac614582ea832f 0x179a0a6c16f0299 0x9ec173416f83d6) (w 0xb141fe82690a8e 0x8720f5c28b05b6 0x111207bc10101ee 0x55c07b821103ca)) (q (w 0x11ac2728377043e 0x171426e84d70966 0xefc0f5830105ae 0x4341108201065e) (w 0x54c2128451089e 0xd6c0f481c1046a 0x145421b822f0042 0xe74089816903aa))) (q (q (w 0x14641d2850f0276 0x166c12340f78282 0x8d407b85130666 0x70c20e81e90382) (w 0xe7408981690042 0x14641d2850f0276 0x163405040f78282 0x28604782df01fe)) (q (w 0xa4c034820704d1 0xc28980a1058a 0x1414228844f0402 0x5a40ea851501ee) (w 0x44c11a81e9083a 0x14641d2850f0042 0x7040ac839d0276 0x7d42f340218282))))))))) (q (q (q (q (q (q (q (q (w 0x4ec13c802080d3 0x75c00e40218282 0x76111842b0b76 0x10b4050c3270881) (w 0xa4c14b822c81ef 0x5c411f4101885a 0x59c15584e282a7 0x5661da837c82af)) (q (w 0x55a0b3c42d0679 0x194057415786ba 0x5cc2854065815a 0x2be21d8312815b) (w 0x142a0b9c1f70a15 0x4b428541b18362 0x4ce099850a825b 0x142a0ebc1f90a15))) (q (q (w 0xf74285418b8316 0x61e0c3850a83d3 0x6da0bfc18102fd 0x60402041b78302) (w 0x6060fe850a8083 0x142a0bbc1770a15 0xf34285403d807a 0x5e60bc850a83d7)) (q (w 0x142a0c2c1850a15 0x152c285403b8076 0x6260c4850a83ef 0x142a098c1310a15) (w 0xc2c28541f98792 0x81e1bc850a83fb 0x142a09ac1350a15 0x65428540dd81ba)))) (q (q (q (w 0x876276850a832b 0x142a10fc5550a15 0x474285406d80da 0x8862d8850a823b) (w 0x142a0d4c1a90a15 0x1c285409f813e 0x6be0d7850a800f 0x142a06ac0d50a15)) (q (w 0x65c28541ab8356 0x86c15584c8832f 0x159a111c29506ba 0x5340b6422d876a) (w 0x15ac0138242829b 0xaac0ab826d0972 0xd7416c82310446 0x9c2013c39f0436))) (q (q (w 0x3dc13441578a9a 0x21424840f78b92 0x5b604981cc810b 0x48407d81f50049) (w 0x13c24e81ce804b 0x10540ef404f811e 0x8e1dc8022811f 0x3ee286812502bd)) (q (w 0x141a0afc1eb04d1 0x19404540838106 0x75403883148117 0xc41dc8239037a) (w 0x106c006407185ea 0x9a2006c1090206 0x7ec122803f0bde 0x240068081082a))))) (q (q (q (q (w 0x1452006c1bb0372 0xacc0ff403f815e 0xef422081d9030a 0x11541918417081e) (w 0x7361e383fb089e 0x12c208840f00c5 0xf1c164828f0882 0x9241064063858e)) (q (w 0x1104208840f08a2 0xfec16381910be6 0x73e1f183c700c6 0x77e28280030a25) (w 0x74404583c704e2 0x16c0738571063a 0xfec16381910096 0xabc1f183c700c6))) (q (q (w 0xc2405f405b839e 0x103c22082b30a0e 0xa2c28782d9052a 0xfc2f1825b05e6) (w 0x105c1de81d90a26 0x9c422a8323089e 0x18e02d83e3078e 0x110403182d10399)) (q (w 0xf1c02d844f081e 0x24c022405b87c6 0x169c1b7831100aa 0xd7410d80530702) (w 0x14641188295084a 0xe740be8165023e 0x141c01f83fd077e 0x112c1fd818d0332)))) (q (q (q (w 0x96c08580a9014e 0x16ec178819d0a8e 0xb6c287856105aa 0xc9413180030a0a) (w 0x13fc134404580b6 0xf4c0728111019e 0xa5c138829f05e2 0x16c022851305fa)) (q (w 0xbf40ed84fe808b 0xf4c13480490a26 0x144a029c04500b6 0x14e02d805301ee) (w 0x43c02ac32505e1 0x16c02980030a0a 0x140c00c4045808a 0x143a00cc5110aa6))) (q (q (w 0x14e2848515053a 0x6414981d3029a 0x14141f781e50006 0x16422084450a0e) (w 0xb84082810700ba 0xf9c207826301ea 0x11425b845308aa 0x6602d805505aa)) (q (w 0x9a202ac05b00a9 0x38c2d08059860e 0x64025805505c2 0x114c22a841907ce) (w 0x14a00cc05b008a 0x74c0688101002e 0x3ac025819903fe 0xfd41f984550ac2)))))) (q (q (q (q (q (w 0x55c27f82a107e2 0x98c11382fd04e2 0x16ec145828f059e 0xa1c02d826905a2) (w 0x9a403385050032 0x324168828700b6 0x5e13180190516 0x115420783f10881)) (q (w 0x86c1b7404588a6 0x14641ae839f084a 0x110401f83bf0462 0x16ec131840f0896) (w 0x104c075805880a7 0xfc41f384410096 0x1142898053089e 0xb4400b829f0a1e))) (q (q (w 0x9fc143828f0516 0x5e16a805b0032 0x139401380110675 0x8c426384d702a2) (w 0x143c20784230482 0xabc220832f05aa 0xb0c12682db013a 0x13f41388513002e)) (q (w 0x145400b82af0882 0x122a008c0170586 0x49c284815d050a 0x67c27e844703ca) (w 0xb4c08981ab07f6 0x10440b5813b058e 0x384086839d081e 0xb0c15784410022)))) (q (q (q (w 0x176413881df002e 0x14a008c017058a 0xfc40ce803f05b2 0x114289850f04fe) (w 0xac417582ef063e 0x176416282e50036 0xbfc22040178022 0xb1417282ef063e)) (q (w 0xfea00cc0170022 0x9a200dc3e70326 0x77a00cc01900b6 0x1684190801b020e) (w 0x9c400c82b9050e 0xdc2008c011002e 0x142200bc35f0782 0x6608f81210336))) (q (q (w 0x9941b2842b02b1 0xc64283401b878e 0xfe18d8506804f 0x11628783a50a31) (w 0x16ea029c1190779 0x6640b44055862e 0xadc1fb40598392 0x8ac2c4833480b7)) (q (w 0x18e037825680bb 0x141a033c0ad03b9 0xac234406f82e6 0x22e10181ca8057) (w 0x141c00685610595 0x19c025409383e2 0x7bc0f28093016e 0x14340f88507001a))))) (q (q (q (q (w 0x79406e406783ce 0x143406a810903f2 0x79c0f8850700ce 0xec201839903de) (w 0x141c033850d0212 0x24e0f781e703e2 0x6bc28c84890a11 0x4c4100819f0352)) (q (w 0x8840fe8187023e 0x9940bc81eb0312 0x143400684030126 0x19c023803b0212) (w 0x141c0f381ef03ca 0x2640ef400d83e2 0x7e403f806c8077 0x9a418d81df0a1a))) (q (q (w 0x79401d81eb03d2 0x7c428381e703de 0x81c0af400d801a 0x87a01dc42d013e) (w 0x171c15d4067885a 0x3cc0d582550496 0xbb403c85bf018a 0xaa428a82670876)) (q (w 0x13c196406d87c6 0x9fc1a1404f857e 0x3cc23f81ab09be 0x16fc27b82e9065e) (w 0x1b421d80790a1e 0x2c1f1804f0a2a 0x3f422083090a0a 0x141c21681eb04e2)))) (q (q (q (w 0x7a4050403b8076 0xee216803b04d2 0x27401d854d0b91 0xdd201dc0030a26) (w 0x14641ae83a1084e 0x13e10b82250466 0x48411985790a31 0x18c24b84650346)) (q (w 0x1b6100803b0016 0x16ec1d9856f0b35 0x143c027806d085a 0x148425882110402) (w 0x94031849708c6 0xc289800d0a0e 0x2c01d81a30242 0xfa428c402581fe))) (q (q (w 0x80c10884af0a3e 0x2c01d81a3001a 0x144c1eb850d01fe 0xca42dd80250006) (w 0x440018513004a 0x9600681be8017 0x9f2002c1b50009 0x10a41d5403b86ca)) (q (w 0x18e06180a2809f 0x8a003c1b9000d 0x10ac09c4023836a 0x1e621380fa80db) (w 0xa203fc43702d9 0x2ec28340038006 0x24e05c85068053 0x141a04cc0bd0a0d))))))) (q (q (q (q (q (q (w 0x1ec283409d8656 0x27e0fd850680f7 0x141a050c1090a0d 0xf428340818102) (w 0x28e0698506807b 0x141a053c1030a0d 0x35c28340a98302 0x2de06c8506815b)) (q (w 0x7fa05cc0c705f1 0xf8c1fd40bb818e 0x31614a8282817b 0x782014c0290439) (w 0x1bc0bb80070132 0x9e0138542800f 0x1be09285650531 0x36a04dc0830135))) (q (q (w 0x85c114826105ea 0x10c24b852106ee 0xbc14681d3084e 0x53428c812706ba) (w 0x7dc08983bf079e 0xa340178023000a 0x82c2b882090096 0x14541818522805f)) (q (w 0x1dc03482690582 0xffc28985530512 0xf3c2cd81e5013e 0x14642dd8389032a) (w 0x11341f180c9073e 0x12c100844b0226 0x441ce82090416 0x21402140c78a1e)))) (q (q (q (w 0x113c19b8237031e 0x153428c839f0382 0x31c24685d9079e 0x14242b8802f0a1e) (w 0x824105804b0402 0x44c0c74085873a 0x161c0fa81c4818f 0x129a067c12700ee)) (q (w 0x1d6216831700ea 0x30c03681c700b5 0x76008801d079e 0xc3c01c821904dd) (w 0x5bc28640398786 0x46a036c5130a2a 0x96405c40d18386 0xcc413440d38b56))) (q (q (w 0x17ec04f844481ab 0x4dc00440d7885a 0x8da06cc413054a 0xe2057c129015e) (w 0x10ec07640398502 0x1a06ec45508a2 0x8242ef40078372 0x38e005850481c3)) (q (w 0x472072c12502e9 0x6cc1fe40eb8226 0x86c03740ed8226 0x1be28c850f008a) (w 0x3d60e081c708a1 0x110c222803f0bb1 0x65a07dc0a901ef 0x44c228844f01e6))))) (q (q (q (q (w 0x27413480030382 0x3ec2a68447007e 0x3fe28c80a9001a 0x10ec0ea80d30881) (w 0x1454001854d02e2 0x54a069c00d0552 0x104428a80030226 0x141402e800d01a6)) (q (w 0x13442c4822b0a1e 0x146407f80e50932 0x17ec22240d38022 0x832072c42d0152) (w 0x3d422780f30bc2 0x143400a81c101f2 0xc9c134801587c6 0x149c2a685c90882))) (q (q (w 0x146403380790922 0x144c0728513085a 0x149c00a406781a6 0x110c021809f0922) (w 0x27401f85d904d2 0x7b200ac51900ce 0x1bc04581710042 0x4c09181a30226)) (q (w 0xe340e0800d084e 0x148423284910a4e 0x143428c83e9092e 0x110422283bf013e) (w 0x562898067002a 0xcfc03582ad0001 0xd0409e813f057a 0x80410983db0422)))) (q (q (q (w 0x44c29384b108a2 0x14c4001849108c6 0x103c00684270346 0x440338513002a) (w 0x14f402240038a32 0x14842ec8075004e 0x110428683e9092e 0x10b42fd808301ae)) (q (w 0x48c28280030552 0x8ca001c51900ce 0x12c42bc82110402 0x10c24b846308ca) (w 0x3f428c81230346 0x19c00181f30022 0x12a001c5090016 0xbda00ac0a1014e))) (q (q (w 0x8622884550876 0x9e040807b0011 0xf601e81330311 0xf400481bb0051) (w 0xa42003c0a9000e 0xfec22883b90092 0x9a41f1800707f2 0x111c207809d007e)) (q (w 0x6c42a680a901f6 0x2404b80b8800f 0xee4096813304e6 0xcc287818b0062) (w 0x1344066805d0b12 0x179c24c851508ce 0xc24289804f00ee 0x110c2238061081e)))))) (q (q (q (q (q (w 0x3407e81b10a9a 0x69a014c00b0a0a 0x13a40a280b300a2 0x12c404580cb019a) (w 0x1264231852708ce 0xc3402780770922 0xce006843501fa 0x114422a843b0601)) (q (w 0xee414880470092 0x166c1f183f907f6 0x144c2168441064e 0xa40eb850d0066) (w 0x153407581b1029e 0xc0088519000e 0x13401680aa800f 0x9d4063829100be))) (q (q (w 0x15c4044813b01da 0x9c079858507b6 0x8cc127844f0402 0xcec0e081b30226) (w 0x8bc02c40278a1e 0x3cc02584090b8a 0x113c0118515065e 0x704089823300e2)) (q (w 0x8e1dc85130026 0x114420d80dd0ab5 0x2642ec40298402 0x18042228447011e) (w 0x143404f802907c6 0x1712014c2010406 0xcdc1c385150812 0xfe41df85d906e2)))) (q (q (q (w 0x113c19780f30ae2 0x842016c35d08a2 0x117400081a5057a 0xa5403f8091001e) (w 0x118c258800d0812 0x10c24885270b0a 0x1764002804a8003 0x167a002c3370672)) (q (w 0x1416684f90826 0xb41f383e30c02 0x428a83350876 0xee401181450286) (w 0x4c2898027047a 0x148426a8127084e 0x161404483db092e 0x10c24885270052))) (q (q (w 0x8dc1ae80c68003 0x150c10b853d06ee 0x26c1df85d9094e 0x10b42fd80830882) (w 0xf6c09d80010552 0x125c29385210052 0xc00880430922 0x14640038127084e)) (q (w 0x114a000c00b0a0a 0xee401780e1000a 0x68401540058876 0x13a404580b3016a) (w 0xdc01a80050a1a 0x143c28a80cb019a 0x1a429384670962 0x124424c8463019e))))) (q (q (q (q (w 0x4c0f980fd004a 0x1dc1868127084e 0x143c0388514801f 0x109c00780cf00d2) (w 0x15c407380f0801f 0xf8c1fc8455035a 0x17242208269056a 0x97c10b8377077e)) (q (w 0x1401780db04ba 0x10b401882fb0772 0x224252402386ba 0x80410585850602) (w 0x52a013c451089e 0x11540a1832f0536 0x14540ec82dd0b06 0x9c20b843b077a))) (q (q (w 0xefc220859b07c6 0x3040958039002e 0x8c28780c9073e 0x1354293842d06ba) (w 0x125c290849109de 0x1840938427004a 0x15c403a8086802f 0x764105807d04a2)) (q (w 0x44c119824f010a 0x2ec00b81c10366 0x9424b852100c2 0x109c0a7800f0a26) (w 0xc0088519024e 0x2c2828001000e 0x166c14880bc8003 0x82001c441064e)))) (q (q (q (w 0x166c023804907c6 0x1e22085c90006 0x114a007c1c10469 0x200bc43b066e) (w 0x10bc000402186da 0x9e11280008047 0x2014c42b0001 0xed4000402b879e)) (q (w 0xbe1b28000805b 0x201ac12f0001 0xd9c00040378b76 0xf61bd80008073) (w 0x15f2021c56d0001 0xdf400040218042 0x1261028000808b 0x2026c5d10001))) (q (q (w 0x8ec00040518186 0x176107800080b3 0x202fc0ef0001 0x3a4000406780e6) (w 0x1be10a800080d7 0x2039c08d0001 0xec0004075826e 0x18e03180008077)) (q (w 0x203cc26b0001 0x1304000407b8a9e 0x1fe09a800080fb 0x2040c22d0001) (w 0x15400040198032 0x6e00d800080ab 0x2041c0d90001 0x14c0074001803a)))))))) (q (q (q (q (q (w 0x1704094400f838e 0x1aa00ec05f02aa 0x59c13440538292 0xbec0b8806f0076) (w 0x72013c0e3004e 0x7602f815501a2 0x172013c0270001 0x17c0b881d5022e)) (q (w 0x24c05b403b837a 0x1e2020c0410096 0x724029404b8376 0x15c05240538382) (w 0x2dc0568035028e 0x17c15380990012 0x58202bc1b30052 0x70402f811300a2))) (q (q (w 0x1714100845680d7 0x4a409d822f07b6 0x70402f811300d6 0x12c00440138026) (w 0x1d40de81830106 0x312004c02900be 0x85c18480250a66 0x19c01e8449023e)) (q (w 0x10201ec02900be 0xf42ec803f00ae 0x2428a80e3002a 0x17c03f805300ea) (w 0x154c0e080290a26 0x5604f806f004e 0x17c224800f0c01 0xfc03e400f8052)))) (q (q (q (w 0x27c00a800f0bb2 0xb5c05f401582e2 0xc340048515052a 0x260138513002a) (w 0x145408f84770455 0x154c014803b00ba 0x9c289801500ee 0xa8c068403d8012)) (q (w 0x1a428a802100b2 0x2401e85d90a9a 0xa40138513002a 0x4a004c23d0382) (w 0xb5c248852709aa 0x92009c0270a26 0x1c428a80130032 0x154c02f807f01c6))) (q (q (w 0x6fa00ac171004e 0x145408f81e50026 0xa401d805d001e 0x540b880270aa6) (w 0x754151801c801f 0xac007401382e2 0x4c0e38268801f 0x3c00a806d047e)) (q (w 0x17c0b8806f0012 0x260e08029004e 0x3e04f802901ed 0x2ba000c0090001) (w 0x260e0805f0226 0xa2c024806301a9 0x2608980510012 0x22009c0350071))))) (q (q (q (q (w 0x9dc02640018002 0x1a004c029008a 0x184011821f030a 0xbc1f183bd00e6) (w 0x1e01b859b0056 0xbdc02381b70005 0x5ec22884550876 0xb400380bb03b2)) (q (w 0xf8c03983bd00b6 0x17f42cd8327005e 0x18401b802b00aa 0xe00880230552) (w 0x5603b80078a26 0x38a00cc1410001 0xb8c003401d8062 0x8e00185528043))) (q (q (w 0x1a012c57b0001 0x2005c00b012a 0x32c0034027899a 0xc605f8006805f) (w 0x1a01ac40d0001 0x4540004039809e 0xf619a80e28077 0x1a01fc06501c5)) (q (w 0xc05c404180d2 0x6e001801a808b 0x600380330001 0x22003c0030025) (w 0x149c01240038006 0x143424882030002 0x44054821f0072 0x6014802b0886)))) (q (q (q (w 0x1ec1298163007d 0x10c00e857507f2 0x28c00d83e30102 0xac22180370c02) (w 0x692004c02d0052 0x84406f800b08f2 0xc40f182010582 0x2c4010817f083e)) (q (w 0x143c00d80070006 0x10ec002802f01c2 0x118c28a84670962 0x10407e80bb0932) (w 0xb400480150072 0xc24008800d0046 0xa40158443006e 0x5c02240038002))) (q (w 0x10401e82730a2a 0xe740138035003e 0x5740ad800f0402 0x149c232850d004a) (w 0x68c24884970076 0x142400c85310242 0xdc00880010006 0xd0046)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2485116 : (runProg 5 (evenMask 217) (s2485116,get4 s2485116 0) p2485116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h32 h56 h60 h63 h90 h91 h124 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u28 := (R u32 (R u27 (R u26 Z1395 26) 27) 32)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have good : Claims4 f s2485116 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1553,(R u57 Z2914 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z477,Z2022,Z3437,Z477⟩,⟨(R u32 Z778 32),(R u101 Z2304 101),Z3889,(R u32 Z778 32)⟩,⟨Z1076,Z2591,Z1076,Z1076⟩⟩,⟨⟨Z156,Z1749,(R (R u121 Z2945 121) u125 125),Z156⟩,⟨(R Z571 u28 28),(R u121 Z2096 121),Z3577,(R Z571 u28 28)⟩,⟨(R u26 Z875 26),(R u126 Z2369 126),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u32 Z1184 32),Z2651,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R Z296 u69 69),Z1828,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z296 u69 69)⟩,⟨Z644,Z2191,Z3665,Z644⟩,⟨(R u27 Z926 27),Z2454,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R u26 (R Z1311 u25 25) 26) u28 28),Z2760,(R (R u26 (R Z1311 u25 25) 26) u28 28),(R (R u26 (R Z1311 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u71 Z370 71),Z1870,Z3328,(R u71 Z370 71)⟩,⟨(R u7 Z722 7),Z2232,Z3763,(R u7 Z722 7)⟩,⟨(R Z996 u28 28),(R u57 Z2499 57),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1498 u125 125),(R u120 Z2833 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u127 Z1594 127),(R u57 Z2920 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z493,(R u120 Z2053 120),Z3508,Z493⟩,⟨Z795,Z2329,(R (R Z3996 u60 60) u124 124),Z795⟩,⟨Z1127,Z2615,Z1127,Z1127⟩⟩,⟨⟨(R Z163 u3 3),Z1755,(R u57 (R u26 Z2956 26) 57),(R Z163 u3 3)⟩,⟨Z591,Z2117,Z3591,Z591⟩,⟨Z883,(R u126 Z2374 126),Z883,Z883⟩,⟨Z1209,Z2676,Z1209,Z1209⟩⟩,⟨⟨(R u71 Z321 71),Z1849,(R u126 (R Z3209 u125 125) 126),(R u71 Z321 71)⟩,⟨Z673,Z2217,Z3707,Z673⟩,⟨Z950,Z2466,Z950,Z950⟩,⟨(R u27 Z1358 27),(R u120 Z2783 120),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨Z441,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3338,Z441⟩,⟨(R u71 Z742 71),Z2241,Z3780,(R u71 Z742 71)⟩,⟨Z1019,(R u121 Z2525 121),Z1019,Z1019⟩,⟨(R u32 Z1503 32),(R u127 Z2843 127),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 (R Z1627 u28 28) 32),(R u121 Z2932 121),(R u1 Z43 1)⟩,⟨(R u27 Z509 27),(R Z2059 u103 103),Z3563,(R u27 Z509 27)⟩,⟨(R Z805 u96 96),Z2347,Z4132,(R Z805 u96 96)⟩,⟨(R u71 Z1158 71),Z2641,(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨Z187,Z1773,Z2999,Z187⟩,⟨Z599,Z2141,Z3616,Z599⟩,⟨Z897,(R u127 Z2411 127),Z897,Z897⟩,⟨(R u120 Z1221 120),Z2683,(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u7 Z337 7),Z1854,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R u7 Z337 7)⟩,⟨Z684,Z2221,Z3713,Z684⟩,⟨Z973,(R Z2482 u128 128),Z973,Z973⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R u120 Z2791 120),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩⟩,⟨⟨Z453,(R u101 Z1932 101),Z3382,Z453⟩,⟨(R u71 Z749 71),Z2254,Z3789,(R u71 Z749 71)⟩,⟨Z1028,Z2563,Z1028,Z1028⟩,⟨(R u32 (R u26 Z1512 26) 32),(R u120 Z2888 120),(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1724,(R u121 Z2937 121),(R u65 Z67 65)⟩,⟨(R (R Z540 u67 67) u91 91),(R u57 Z2074 57),Z3569,(R (R Z540 u67 67) u91 91)⟩,⟨(R u65 Z849 65),Z2362,(R (R Z4155 u60 60) u124 124),(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),Z2645,(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨Z267,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u127 (R u121 Z3036 121) 127),Z267⟩,⟨Z629,Z2166,Z3652,Z629⟩,⟨Z909,(R u127 Z2427 127),Z909,Z909⟩,⟨(R u121 Z1279 121),(R u120 Z2692 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u71 Z365 71),Z1865,(R (R (R (R Z3285 u56 56) u60 60) u62 62) u63 63),(R u71 Z365 71)⟩,⟨Z702,Z2225,Z3721,Z702⟩,⟨Z980,(R Z2487 u128 128),Z980,Z980⟩,⟨Z1475,(R u126 Z2796 126),Z1475,Z1475⟩⟩,⟨⟨(R u26 Z460 26),(R u101 Z1937 101),Z3425,(R u26 Z460 26)⟩,⟨(R u32 Z770 32),Z2262,Z3866,(R u32 Z770 32)⟩,⟨Z1058,Z2567,Z1058,Z1058⟩,⟨(R u126 Z1535 126),(R (R u120 Z2907 120) u128 128),(R u126 Z1535 126),(R u126 Z1535 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 (R u27 Z1554 27) 32),(R u57 Z2916 57),(R u65 Z21 65)⟩,⟨Z479,(R (R Z2035 u39 39) u56 56),Z3452,Z479⟩,⟨Z785,(R u101 Z2307 101),Z3951,Z785⟩,⟨Z1079,Z2593,Z1079,Z1079⟩⟩,⟨⟨Z159,Z1750,Z2946,Z159⟩,⟨(R Z572 u28 28),(R u121 Z2102 121),Z3578,(R Z572 u28 28)⟩,⟨Z877,Z2370,Z877,Z877⟩,⟨(R u32 Z1193 32),Z2657,(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R Z298 u69 69),Z1839,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z298 u69 69)⟩,⟨(R Z646 u69 69),Z2193,Z3675,(R Z646 u69 69)⟩,⟨(R u27 Z932 27),Z2457,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R (R u26 (R Z1312 u25 25) 26) u28 28),Z2772,(R (R u26 (R Z1312 u25 25) 26) u28 28),(R (R u26 (R Z1312 u25 25) 26) u28 28)⟩⟩,⟨⟨Z386,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3333,Z386⟩,⟨(R u71 Z733 71),Z2234,Z3775,(R u71 Z733 71)⟩,⟨Z1007,(R u121 Z2516 121),Z1007,Z1007⟩,⟨(R Z1499 u125 125),(R u127 (R u120 Z2834 120) 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z1595 127),(R u57 Z2921 57),(R u1 Z36 1)⟩,⟨(R u27 Z496 27),(R u120 Z2054 120),Z3509,(R u27 Z496 27)⟩,⟨Z797,Z2330,(R (R Z4014 u60 60) u124 124),Z797⟩,⟨Z1128,Z2616,Z1128,Z1128⟩⟩,⟨⟨Z183,(R Z1760 u97 97),(R u126 (R u121 Z2977 121) 126),Z183⟩,⟨Z594,Z2138,Z3613,Z594⟩,⟨(R u26 Z884 26),(R u126 Z2375 126),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u120 Z1212 120),Z2677,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1850,(R u127 Z3255 127),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z675,Z2218,Z3708,Z675⟩,⟨(R (R Z964 u67 67) u91 91),Z2472,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u28 28),(R u126 Z2784 126),(R (R u27 (R Z1363 u25 25) 27) u28 28),(R (R u27 (R Z1363 u25 25) 27) u28 28)⟩⟩,⟨⟨(R u26 Z450 26),Z1905,Z3339,(R u26 Z450 26)⟩,⟨(R u71 Z745 71),Z2250,Z3782,(R u71 Z745 71)⟩,⟨Z1020,(R u121 Z2529 121),Z1020,Z1020⟩,⟨(R u26 Z1506 26),(R u127 Z2847 127),(R u26 Z1506 26),(R u26 Z1506 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 (R Z1628 u28 28) 32),(R u121 Z2933 121),(R u1 Z45 1)⟩,⟨(R u27 Z512 27),Z2064,Z3564,(R u27 Z512 27)⟩,⟨(R Z807 u96 96),(R u126 Z2358 126),(R (R Z4137 u60 60) u124 124),(R Z807 u96 96)⟩,⟨(R u71 Z1163 71),Z2642,(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z247,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z3013 57),Z247⟩,⟨Z602,Z2143,Z3619,Z602⟩,⟨Z902,(R u127 Z2414 127),Z902,Z902⟩,⟨(R u120 Z1224 120),(R u120 Z2685 120),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨(R u7 Z340 7),Z1855,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R u7 Z340 7)⟩,⟨Z694,Z2222,Z3715,Z694⟩,⟨Z974,(R Z2484 u128 128),Z974,Z974⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R u126 (R u120 Z2793 120) 126),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩⟩,⟨⟨(R u26 Z454 26),(R u101 Z1933 101),Z3384,(R u26 Z454 26)⟩,⟨(R u71 Z751 71),Z2256,Z3830,(R u71 Z751 71)⟩,⟨Z1051,Z2564,Z1051,Z1051⟩,⟨(R u32 Z1514 32),(R u120 Z2897 120),(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1726,(R u121 Z2938 121),(R u65 Z70 65)⟩,⟨(R (R Z545 u67 67) u91 91),(R u57 Z2076 57),Z3570,(R (R Z545 u67 67) u91 91)⟩,⟨(R u65 Z851 65),(R u126 Z2365 126),(R (R Z4159 u60 60) u124 124),(R u65 Z851 65)⟩,⟨(R u71 Z1174 71),Z2646,(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z287,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u127 (R u121 Z3037 121) 127),Z287⟩,⟨Z631,Z2167,Z3653,Z631⟩,⟨Z917,(R Z2430 u103 103),Z917,Z917⟩,⟨(R u121 Z1280 121),(R Z2697 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u71 Z366 71),Z1867,Z3319,(R u71 Z366 71)⟩,⟨Z703,Z2227,Z3722,Z703⟩,⟨(R Z991 u28 28),Z2488,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨Z1476,(R u126 Z2797 126),Z1476,Z1476⟩⟩,⟨⟨Z467,(R u101 Z1939 101),Z3432,Z467⟩,⟨Z771,Z2264,Z3868,Z771⟩,⟨Z1064,Z2588,Z1064,Z1064⟩,⟨(R u126 Z1536 126),(R (R u120 Z2909 120) u128 128),(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 (R u27 Z1558 27) 32),(R u57 Z2917 57),(R u65 Z22 65)⟩,⟨Z481,(R u120 Z2049 120),Z3454,Z481⟩,⟨Z788,(R u101 Z2317 101),(R (R Z3957 u60 60) u124 124),Z788⟩,⟨Z1104,Z2594,Z1104,Z1104⟩⟩,⟨⟨Z161,Z1752,(R u57 Z2954 57),Z161⟩,⟨Z586,(R u121 Z2106 121),Z3579,Z586⟩,⟨(R u26 Z879 26),(R u126 Z2371 126),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u32 Z1196 32),Z2663,(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1842,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z647 u69 69),Z2194,Z3689,(R Z647 u69 69)⟩,⟨(R u27 Z935 27),Z2462,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u26 (R Z1313 u25 25) 26),(R u120 Z2780 120),(R u26 (R Z1313 u25 25) 26),(R u26 (R Z1313 u25 25) 26)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1892 101),Z3335,(R u65 Z415 65)⟩,⟨(R u71 Z739 71),Z2236,Z3776,(R u71 Z739 71)⟩,⟨Z1017,(R u121 Z2519 121),Z1017,Z1017⟩,⟨Z1500,(R u127 (R u120 Z2837 120) 127),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1600 u91 91) u96 96),(R u57 Z2926 57),(R u1 Z38 1)⟩,⟨(R u27 Z499 27),(R u120 Z2056 120),Z3512,(R u27 Z499 27)⟩,⟨Z799,Z2342,(R (R Z4062 u60 60) u124 124),Z799⟩,⟨Z1129,Z2618,Z1129,Z1129⟩⟩,⟨⟨Z184,(R Z1761 u97 97),(R u126 (R u121 Z2978 121) 126),Z184⟩,⟨Z597,Z2139,Z3614,Z597⟩,⟨Z891,Z2377,Z891,Z891⟩,⟨(R u120 Z1215 120),(R u120 Z2679 120),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨Z334,Z1852,(R u127 Z3257 127),Z334⟩,⟨Z678,Z2219,Z3710,Z678⟩,⟨(R (R Z969 u67 67) u91 91),Z2474,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u28 28),(R u126 Z2788 126),(R (R u27 (R Z1364 u25 25) 27) u28 28),(R (R u27 (R Z1364 u25 25) 27) u28 28)⟩⟩,⟨⟨Z451,(R u37 Z1913 37),Z3353,Z451⟩,⟨(R u71 Z746 71),Z2251,Z3783,(R u71 Z746 71)⟩,⟨Z1021,Z2541,Z1021,Z1021⟩,⟨Z1508,(R u127 Z2850 127),Z1508,Z1508⟩⟩⟩,⟨⟨⟨Z61,(R u32 (R Z1629 u28 28) 32),(R u121 Z2934 121),Z61⟩,⟨(R Z515 u3 3),(R u57 Z2067 57),Z3566,(R Z515 u3 3)⟩,⟨(R Z810 u96 96),Z2359,(R (R Z4144 u60 60) u124 124),(R Z810 u96 96)⟩,⟨(R u71 Z1167 71),Z2643,(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z261,Z1799,(R u57 (R u27 Z3014 27) 57),Z261⟩,⟨Z605,Z2161,Z3620,Z605⟩,⟨Z903,(R u127 Z2418 127),Z903,Z903⟩,⟨(R u120 Z1227 120),(R u120 Z2686 120),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u7 Z341 7),Z1856,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u7 Z341 7)⟩,⟨Z699,Z2223,Z3716,Z699⟩,⟨Z976,(R Z2485 u128 128),Z976,Z976⟩,⟨(R Z1468 u25 25),(R u126 (R u120 Z2794 120) 126),(R Z1468 u25 25),(R Z1468 u25 25)⟩⟩,⟨⟨(R u26 Z456 26),(R u101 Z1934 101),Z3385,(R u26 Z456 26)⟩,⟨Z758,Z2258,Z3854,Z758⟩,⟨Z1053,Z2565,Z1053,Z1053⟩,⟨(R u26 Z1517 26),(R u120 Z2901 120),(R u26 Z1517 26),(R u26 Z1517 26)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1728,(R u121 Z2942 121),(R u65 Z71 65)⟩,⟨Z546,(R u57 Z2080 57),Z3572,Z546⟩,⟨(R u65 Z854 65),Z2366,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z1175 71),Z2647,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z290,Z1818,(R u121 Z3039 121),Z290⟩,⟨Z635,Z2168,Z3656,Z635⟩,⟨(R u27 Z919 27),Z2435,(R u27 Z919 27),(R u27 Z919 27)⟩,⟨(R (R u26 (R Z1309 u25 25) 26) u28 28),(R Z2748 u125 125),(R (R u26 (R Z1309 u25 25) 26) u28 28),(R (R u26 (R Z1309 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u71 Z368 71),Z1868,Z3321,(R u71 Z368 71)⟩,⟨Z704,Z2228,Z3724,Z704⟩,⟨(R Z992 u28 28),(R u57 Z2490 57),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1495 u125 125),(R u126 Z2799 126),(R Z1495 u125 125),(R Z1495 u125 125)⟩⟩,⟨⟨Z470,(R u101 Z1940 101),Z3433,Z470⟩,⟨(R u32 Z774 32),Z2267,Z3875,(R u32 Z774 32)⟩,⟨(R Z1070 u69 69),Z2589,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u126 Z1546 126),(R (R u120 Z2910 120) u128 128),(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u32 (R u27 Z1559 27) 32),(R u57 Z2919 57),(R u65 Z31 65)⟩,⟨Z484,(R u120 Z2051 120),Z3456,Z484⟩,⟨Z791,(R Z2325 u125 125),(R (R Z3977 u60 60) u124 124),Z791⟩,⟨Z1126,Z2604,Z1126,Z1126⟩⟩,⟨⟨(R Z162 u3 3),Z1754,(R u57 (R u26 Z2955 26) 57),(R Z162 u3 3)⟩,⟨Z590,(R u121 Z2109 121),Z3589,Z590⟩,⟨(R u26 Z882 26),(R u126 Z2372 126),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1205 u56 56),(R u120 Z2674 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z1846,(R (R u126 (R Z3208 u125 125) 126) u128 128),(R u71 Z320 71)⟩,⟨Z652,Z2201,Z3696,Z652⟩,⟨Z947,Z2463,Z947,Z947⟩,⟨(R (R u26 Z1314 26) u28 28),(R u126 (R u120 Z2781 120) 126),(R (R u26 Z1314 26) u28 28),(R (R u26 Z1314 26) u28 28)⟩⟩,⟨⟨(R u65 Z424 65),(R u101 Z1901 101),Z3337,(R u65 Z424 65)⟩,⟨(R u71 Z740 71),Z2238,Z3778,(R u71 Z740 71)⟩,⟨Z1018,(R u121 Z2523 121),Z1018,Z1018⟩,⟨(R u32 (R u26 Z1501 26) 32),(R u127 (R u120 Z2841 120) 127),(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1609 32),(R u121 Z2930 121),(R u1 Z39 1)⟩,⟨(R u27 Z503 27),(R u120 Z2057 120),Z3545,(R u27 Z503 27)⟩,⟨Z802,Z2344,(R (R Z4111 u60 60) u124 124),Z802⟩,⟨(R u7 Z1137 7),Z2620,(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨Z186,Z1765,(R u121 Z2980 121),Z186⟩,⟨Z598,Z2140,Z3615,Z598⟩,⟨Z894,Z2382,Z894,Z894⟩,⟨Z1220,(R u120 Z2680 120),Z1220,Z1220⟩⟩,⟨⟨(R u7 Z335 7),Z1853,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R u7 Z335 7)⟩,⟨Z681,Z2220,Z3712,Z681⟩,⟨Z970,Z2479,Z970,Z970⟩,⟨(R (R u27 (R Z1365 u25 25) 27) u28 28),(R u126 (R u120 Z2790 120) 126),(R (R u27 (R Z1365 u25 25) 27) u28 28),(R (R u27 (R Z1365 u25 25) 27) u28 28)⟩⟩,⟨⟨(R u26 Z452 26),Z1931,Z3359,(R u26 Z452 26)⟩,⟨(R u71 Z748 71),Z2253,Z3784,(R u71 Z748 71)⟩,⟨Z1022,Z2562,Z1022,Z1022⟩,⟨(R u32 (R u26 Z1511 26) 32),(R u120 Z2886 120),(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1712,(R u121 Z2936 121),(R u65 Z64 65)⟩,⟨Z523,(R u57 Z2070 57),Z3568,Z523⟩,⟨(R u65 Z840 65),(R u126 Z2361 126),(R (R Z4150 u60 60) u124 124),(R u65 Z840 65)⟩,⟨(R u71 Z1169 71),Z2644,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨Z264,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 (R u27 Z3015 27) 57),Z264⟩,⟨Z628,Z2164,Z3651,Z628⟩,⟨Z906,(R u127 Z2420 127),Z906,Z906⟩,⟨(R Z1229 u96 96),Z2689,(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u71 Z363 71),Z1861,(R u127 (R Z3263 u125 125) 127),(R u71 Z363 71)⟩,⟨Z701,Z2224,Z3718,Z701⟩,⟨Z977,(R Z2486 u128 128),Z977,Z977⟩,⟨(R Z1470 u25 25),(R u120 Z2795 120),(R Z1470 u25 25),(R Z1470 u25 25)⟩⟩,⟨⟨(R u26 Z459 26),(R u101 Z1936 101),Z3390,(R u26 Z459 26)⟩,⟨(R u32 Z768 32),Z2260,Z3861,(R u32 Z768 32)⟩,⟨Z1054,Z2566,Z1054,Z1054⟩,⟨Z1534,(R (R u120 Z2906 120) u128 128),Z1534,Z1534⟩⟩⟩,⟨⟨⟨Z141,Z1732,(R u121 Z2943 121),Z141⟩,⟨(R Z569 u28 28),(R u121 Z2093 121),Z3574,(R Z569 u28 28)⟩,⟨Z864,(R u126 Z2367 126),Z864,Z864⟩,⟨Z1182,Z2650,Z1182,Z1182⟩⟩,⟨⟨Z291,Z1822,(R u126 Z3204 126),Z291⟩,⟨Z638,Z2170,Z3663,Z638⟩,⟨(R u27 Z922 27),Z2451,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R (R u26 (R Z1310 u25 25) 26) u28 28),Z2753,(R (R u26 (R Z1310 u25 25) 26) u28 28),(R (R u26 (R Z1310 u25 25) 26) u28 28)⟩⟩,⟨⟨(R u71 Z369 71),Z1869,Z3322,(R u71 Z369 71)⟩,⟨(R u7 Z716 7),Z2230,Z3760,(R u7 Z716 7)⟩,⟨(R Z994 u28 28),(R u57 Z2493 57),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1496 u125 125),Z2806,(R Z1496 u125 125),(R Z1496 u125 125)⟩⟩,⟨⟨Z473,Z2011,Z3434,Z473⟩,⟨(R u32 Z777 32),(R Z2273 u124 124),Z3881,(R u32 Z777 32)⟩,⟨(R Z1072 u69 69),Z2590,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R u120 Z2911 120) u128 128),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2485116 ok2485116)
