import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2487485 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 103367511432038939215151174) (lf 3391845) (lf 9518817198302440767492)) (node (lf 972865490711134356) (lf 107598678076773038304280612) (lf 10201194520) (lf 972865490711134356)) (node (lf 1044928033423917192) (lf 1657385143260479568) (lf 17046683720) (lf 1044928033423917192)) (node (lf 56630687899719) (lf 3350935) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 22541666164741) (lf 14564360344) (lf 3457393) (lf 22541666164741)) (node (lf 12819095703) (lf 1071983720075411622) (lf 126454307012636) (lf 12819095703)) (node (lf 1343636) (lf 679987) (lf 15435874390) (lf 1343636)) (node (lf 1679555) (lf 3391773) (lf 1679555) (lf 1679555))) (node (node (lf 927837191354318982) (lf 121510330736797) (lf 3359103) (lf 927837191354318982)) (node (lf 15235063971) (lf 7449960491) (lf 589882) (lf 15235063971)) (node (lf 8389107741) (lf 8523849851) (lf 8389107741) (lf 8389107741)) (node (lf 778319) (lf 3547567) (lf 778319) (lf 778319))) (node (node (lf 14295441557) (lf 1585318752055590944) (lf 1695879) (lf 14295441557)) (node (lf 11745435815) (lf 7315693645) (lf 704579) (lf 11745435815)) (node (lf 811075) (lf 14093884496544902398014) (lf 811075) (lf 811075)) (node (lf 14698586323) (lf 3473749) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 872488965) (lf 1777753) (lf 3359079) (lf 872488965)) (node (lf 32437673631771) (lf 107598678076773038304034852) (lf 125354526933016) (lf 32437673631771)) (node (lf 10994736881380318601250) (lf 202317388120144) (lf 15301640271) (lf 10994736881380318601250)) (node (lf 44535120453701) (lf 3514795) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 40134926016521) (lf 6241869909) (lf 3359091) (lf 40134926016521)) (node (lf 270367) (lf 57731273498665) (lf 13087604776) (lf 270367)) (node (lf 12752044182) (lf 16779067602) (lf 15301836900) (lf 12752044182)) (node (lf 1925327) (lf 3162411) (lf 1925327) (lf 1925327))) (node (node (lf 9731940489) (lf 8523604059) (lf 3506559) (lf 9731940489)) (node (lf 55528088969251) (lf 1941613) (lf 704570) (lf 55528088969251)) (node (lf 4228341791) (lf 8523833403) (lf 4228341791) (lf 4228341791)) (node (lf 5436448841) (lf 3375433) (lf 5436448841) (lf 5436448841))) (node (node (lf 10256524826167014998022) (lf 6913040483) (lf 1106006) (lf 10256524826167014998022)) (node (lf 8486285992611741450374) (lf 7449960551) (lf 15435874371) (lf 8486285992611741450374)) (node (lf 1859779) (lf 141304358985919) (lf 1859779) (lf 1859779)) (node (lf 102762974726248130400632900) (lf 3424599) (lf 102762974726248130400632900) (lf 102762974726248130400632900)))) (node (node (node (lf 73735) (lf 5973401673) (lf 3506535) (lf 73735)) (node (lf 85837127663781805736280084) (lf 1044961022799544484) (lf 92369446043676) (lf 85837127663781805736280084)) (node (lf 1351139265865875468) (lf 958547) (lf 1695868) (lf 1351139265865875468)) (node (lf 99135754527527676485877828) (lf 3162383) (lf 99135754527527676485877828) (lf 99135754527527676485877828))) (node (node (lf 9887797112474236461060) (lf 6241820749) (lf 3219847) (lf 9887797112474236461060)) (node (lf 2214797329) (lf 7047258185) (lf 116559507521576) (lf 2214797329)) (node (lf 1548349) (lf 8523800679) (lf 17046683772) (lf 1548349)) (node (lf 5167947789) (lf 3359035) (lf 5167947789) (lf 5167947789))) (node (node (lf 1543675923) (lf 8523603999) (lf 11274616839) (lf 1543675923)) (node (lf 11342749859) (lf 68726792478821) (lf 17046683706) (lf 11342749859)) (node (lf 17114325151) (lf 14020088513050675347516) (lf 17114325151) (lf 17114325151)) (node (lf 5436416017) (lf 3490121) (lf 5436416017) (lf 5436416017))) (node (node (lf 18143619768329) (lf 6913024035) (lf 1015815) (lf 18143619768329)) (node (lf 10920940888539839889416) (lf 8523735087) (lf 17047249022) (lf 10920940888539839889416)) (node (lf 55531042086981) (lf 1148555359906676926) (lf 55531042086981) (lf 55531042086981)) (node (lf 102762974726248130400518164) (lf 3539291) (lf 102762974726248130400518164) (lf 102762974726248130400518164)))) (node (node (node (lf 1237127) (lf 5973385241) (lf 3342703) (lf 1237127)) (node (lf 4228112407) (lf 108203214755541699262988326) (lf 13892812828) (lf 4228112407)) (node (lf 16040452263) (lf 974931) (lf 126458065109076) (lf 16040452263)) (node (lf 745551) (lf 3227927) (lf 745551) (lf 745551))) (node (node (lf 9961593105864873607174) (lf 6241755165) (lf 3441021) (lf 9961593105864873607174)) (node (lf 88521223381137) (lf 15638257893) (lf 11275305000) (lf 88521223381137)) (node (lf 68723570860061) (lf 2097384) (lf 68723570860061) (lf 68723570860061)) (node (lf 13758931085) (lf 3440961) (lf 13758931085) (lf 13758931085))) (node (node (lf 46731190542357) (lf 6376103969) (lf 1597575) (lf 46731190542357)) (node (lf 125355601207458) (lf 8389501005) (lf 1597519) (lf 125355601207458)) (node (lf 175926021685280) (lf 14020088509751603462204) (lf 175926021685280) (lf 175926021685280)) (node (lf 5839167571) (lf 3342667) (lf 5839167571) (lf 5839167571))) (node (node (lf 84628054252200188107194376) (lf 15504007331) (lf 92369177608216) (lf 84628054252200188107194376)) (node (lf 97318121824421) (lf 1076488969238724782) (lf 704584) (lf 97318121824421)) (node (lf 125908377247941) (lf 3195139) (lf 125908377247941) (lf 125908377247941)) (node (lf 990910679573217428) (lf 3473761) (lf 990910679573217428) (lf 990910679573217428))))) (node (node (node (node (lf 1335431) (lf 103367511432038939215151126) (lf 3424613) (lf 1335431)) (node (lf 972861642219094152) (lf 107598382910851810972958756) (lf 13892780056) (lf 972861642219094152)) (node (lf 3959808043) (lf 202317522370664) (lf 14227767375) (lf 3959808043)) (node (lf 98531217785703672605851654) (lf 3416479) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 40133852209157) (lf 6376104027) (lf 3482023) (lf 40133852209157)) (node (lf 14966579351) (lf 1908841) (lf 10469998620) (lf 14966579351)) (node (lf 1556646) (lf 111830139851395718072385586) (lf 1015894) (lf 1556646)) (node (lf 1794253) (lf 3424553) (lf 1794253) (lf 1794253))) (node (node (lf 1187857) (lf 121510666272924) (lf 3383707) (lf 1187857)) (node (lf 1017906985415508131) (lf 16040960235) (lf 647226) (lf 1017906985415508131)) (node (lf 1548444) (lf 8389615723) (lf 1548444) (lf 1548444)) (node (lf 909391) (lf 3178821) (lf 909391) (lf 909391))) (node (node (lf 14295474325) (lf 1585318751787155488) (lf 14227767303) (lf 14295474325)) (node (lf 15503532199) (lf 15906717924) (lf 1597526) (lf 15503532199)) (node (lf 1614019) (lf 14093884496544365527102) (lf 1614019) (lf 1614019)) (node (lf 1744981) (lf 3490133) (lf 1744981) (lf 1744981)))) (node (node (node (lf 4630585349) (lf 5973401685) (lf 3408231) (lf 4630585349)) (node (lf 50031738707987) (lf 128108474179749) (lf 126454038577176) (lf 50031738707987)) (node (lf 15704899755) (lf 974965) (lf 15302516836) (lf 15704899755)) (node (lf 40136939708425) (lf 3547567) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 40134926082057) (lf 8389369947) (lf 3252619) (lf 40134926082057)) (node (lf 2214830105) (lf 7047274569) (lf 11274879016) (lf 2214830105)) (node (lf 3825541145) (lf 8389566565) (lf 139653278580836) (lf 3825541145)) (node (lf 1794243) (lf 3391789) (lf 1794243) (lf 1794243))) (node (node (lf 10805715081) (lf 6376087583) (lf 3539327) (lf 10805715081)) (node (lf 2751766533) (lf 7315742821) (lf 15301640250) (lf 2751766533)) (node (lf 8523341883) (lf 17114816747) (lf 8523341883) (lf 8523341883)) (node (lf 5436448841) (lf 3408201) (lf 5436448841) (lf 5436448841))) (node (node (lf 10671562903) (lf 7181475939) (lf 15301640199) (lf 10671562903)) (node (lf 1384489) (lf 8523735147) (lf 15436636262) (lf 1384489)) (node (lf 1613893) (lf 141304358887615) (lf 1613893) (lf 1613893)) (node (lf 102762089264516544363790356) (lf 3473751) (lf 102762089264516544363790356) (lf 102762089264516544363790356)))) (node (node (node (lf 188423) (lf 5973401625) (lf 3162479) (lf 188423)) (node (lf 121508719763613) (lf 1892455) (lf 10469457948) (lf 121508719763613)) (node (lf 7449468967) (lf 958515) (lf 17046683727) (lf 7449468967)) (node (lf 99135754527527676485877768) (lf 3211535) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 647185) (lf 8389369941) (lf 3375485) (lf 647185)) (node (lf 270361) (lf 7047258153) (lf 11274993704) (lf 270361)) (node (lf 499771) (lf 8523800663) (lf 499771) (lf 499771)) (node (lf 14027432133) (lf 3350935) (lf 14027432133) (lf 14027432133))) (node (node (lf 1220629) (lf 69825364451415) (lf 11275395112) (lf 1220629)) (node (lf 125905424130211) (lf 8389501029) (lf 589891) (lf 125905424130211)) (node (lf 1441185969646010400) (lf 14020088513050675216444) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 5436416017) (lf 3162443) (lf 5436416017) (lf 5436416017))) (node (node (lf 84628054252200188107210772) (lf 15504023779) (lf 1106044) (lf 84628054252200188107210772)) (node (lf 89464347826474012186542088) (lf 69826438324327) (lf 647240) (lf 89464347826474012186542088)) (node (lf 55531042021381) (lf 2105598) (lf 55531042021381) (lf 55531042021381)) (node (lf 121510599237843) (lf 3375457) (lf 121510599237843) (lf 121510599237843)))) (node (node (node (lf 1368199) (lf 48933972287513) (lf 3375473) (lf 1368199)) (node (lf 10805829783) (lf 1071984270166999238) (lf 116558702215196) (lf 10805829783)) (node (lf 11879694480) (lf 1007715) (lf 14228095060) (lf 11879694480)) (node (lf 876623) (lf 3424537) (lf 876623) (lf 876623))) (node (node (lf 1302673) (lf 8389369885) (lf 3473789) (lf 1302673)) (node (lf 2886000675) (lf 15638257833) (lf 139649252048936) (lf 2886000675)) (node (lf 499741) (lf 2097368) (lf 499741) (lf 499741)) (node (lf 1695823) (lf 3473729) (lf 1695823) (lf 1695823))) (node (node (lf 46730922074117) (lf 6241853473) (lf 589831) (lf 46730922074117)) (node (lf 1368103) (lf 1024109) (lf 1695939) (lf 1368103)) (node (lf 175925887434784) (lf 2089087) (lf 175925887434784) (lf 175925887434784)) (node (lf 6107603027) (lf 3375445) (lf 6107603027) (lf 6107603027))) (node (node (lf 119307280507029) (lf 15772442787) (lf 10201022488) (lf 119307280507029)) (node (lf 92919941079177) (lf 1144045712696787118) (lf 15301640264) (lf 92919941079177)) (node (lf 116561924366530) (lf 3227907) (lf 116561924366530) (lf 116561924366530)) (node (lf 972894631594852500) (lf 3490145) (lf 972894631594852500) (lf 972894631594852500))))) (node (node (node (node (lf 1597603) (lf 103367511405016791359471638) (lf 3457381) (lf 1597603)) (node (lf 972865490711134344) (lf 107598678058756990325784612) (lf 116558433779736) (lf 972865490711134344)) (node (lf 3959775267) (lf 202317522370640) (lf 14228774996) (lf 3959775267)) (node (lf 113263053914246) (lf 3449251) (lf 113263053914246) (lf 113263053914246))) (node (node (lf 22541666230281) (lf 104576584825608357357961242) (lf 3506545) (lf 22541666230281)) (node (lf 1318945) (lf 7047274597) (lf 139648446742556) (lf 1318945)) (node (lf 1556630) (lf 2056403) (lf 17046683734) (lf 1556630)) (node (lf 1925325) (lf 3457321) (lf 1925325) (lf 1925325))) (node (node (lf 1140957193) (lf 1826911) (lf 3408255) (lf 1140957193)) (node (lf 1351717) (lf 16846282987) (lf 1695802) (lf 1351717)) (node (lf 1564735) (lf 8389615707) (lf 1564735) (lf 1564735)) (node (lf 1695943) (lf 3227973) (lf 1695943) (lf 1695943))) (node (node (lf 1237015) (lf 1585317652275527712) (lf 14228185172) (lf 1237015)) (node (lf 15503515811) (lf 15906668748) (lf 15301640259) (lf 15503515811)) (node (lf 1630403) (lf 14093884494345342271550) (lf 1630403) (lf 1630403)) (node (lf 46734814781461) (lf 3359063) (lf 46734814781461) (lf 46734814781461)))) (node (node (node (lf 4630618117) (lf 48934106603593) (lf 3424615) (lf 4630618117)) (node (lf 14631026843) (lf 1062977070778040516) (lf 10201563160) (lf 14631026843)) (node (lf 1351112876378849292) (lf 1007733) (lf 15436734566) (lf 1351112876378849292)) (node (lf 44535120437257) (lf 3178765) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 92368641532038) (lf 6241869853) (lf 3449251) (lf 92368641532038)) (node (lf 2214830105) (lf 7047274537) (lf 11274936360) (lf 2214830105)) (node (lf 34638576050203) (lf 8389566549) (lf 15436054630) (lf 34638576050203)) (node (lf 1053962173398220994) (lf 3457325) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 11879456905) (lf 8523604055) (lf 10201653272) (lf 11879456905)) (node (lf 6778331173) (lf 8389501035) (lf 15435874362) (lf 6778331173)) (node (lf 8523341871) (lf 17114816731) (lf 8523341871) (lf 8523341871)) (node (lf 663629) (lf 3424585) (lf 663629) (lf 663629))) (node (node (lf 86871620378758) (lf 6778806307) (lf 15301927012) (lf 86871620378758)) (node (lf 10920724715757726105608) (lf 8523735143) (lf 1015875) (lf 10920724715757726105608)) (node (lf 46734412161093) (lf 1153061709118423230) (lf 46734412161093) (lf 46734412161093)) (node (lf 102762974726248130400632852) (lf 3490135) (lf 102762974726248130400632852) (lf 102762974726248130400632852)))) (node (node (node (lf 581639) (lf 48934106505241) (lf 3211631) (lf 581639)) (node (lf 8117288054694580748428) (lf 108203214782563847118798918) (lf 13087506460) (lf 8117288054694580748428)) (node (lf 7449600047) (lf 1007735) (lf 14227783764) (lf 7449600047)) (node (lf 99135754527527676485861384) (lf 3244303) (lf 99135754527527676485861384) (lf 99135754527527676485861384))) (node (node (lf 647199) (lf 6241820701) (lf 3391869) (lf 647199)) (node (lf 270353) (lf 57731139051561) (lf 125355600674856) (lf 270353)) (node (lf 8389107771) (lf 7986798679) (lf 8389107771) (lf 8389107771)) (node (lf 14832738501) (lf 3375425) (lf 14832738501) (lf 14832738501))) (node (node (lf 15944596496403) (lf 69825364418591) (lf 475143) (lf 15944596496403)) (node (lf 15369281699) (lf 7315693645) (lf 1597512) (lf 15369281699)) (node (lf 175926021685304) (lf 14020088513050138345532) (lf 175926021685304) (lf 175926021685304)) (node (lf 663569) (lf 3195211) (lf 663569) (lf 663569))) (node (node (lf 84628054252196339615170568) (lf 15772459235) (lf 17046757502) (lf 84628054252196339615170568)) (node (lf 10920940896786378440712) (lf 69826438291503) (lf 1695816) (lf 10920940896786378440712)) (node (lf 97926090784102505085681668) (lf 3162371) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 119311307530437) (lf 3408225) (lf 119311307530437) (lf 119311307530437)))) (node (node (node (lf 1630343) (lf 5973286937) (lf 3408241) (lf 1630343)) (node (lf 12819112095) (lf 1044962122311188646) (lf 10469687324) (lf 12819112095)) (node (lf 1540260) (lf 1007699) (lf 139652204838996) (lf 1540260)) (node (lf 12175328519692063703106) (lf 3473689) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 1433759) (lf 68725718556701) (lf 3506557) (lf 1433759)) (node (lf 11208532131) (lf 15638241449) (lf 548922) (lf 11208532131)) (node (lf 1024061) (lf 1900760) (lf 1024061) (lf 1024061)) (node (lf 663631) (lf 3506497) (lf 663631) (lf 663631))) (node (node (lf 10537345173) (lf 1585318752055656528) (lf 1105992) (lf 10537345173)) (node (lf 56627600613411) (lf 68726792429645) (lf 14227767363) (lf 56627600613411)) (node (lf 565315) (lf 14093884496544902529118) (lf 565315) (lf 565315)) (node (lf 5704933395) (lf 3391829) (lf 5704933395) (lf 5704933395))) (node (node (lf 119307280507017) (lf 1876069) (lf 13087473688) (lf 119307280507017)) (node (lf 128104447402149) (lf 7449976913) (lf 15435874376) (lf 128104447402149)) (node (lf 125358017388738) (lf 3252619) (lf 125358017388738) (lf 125358017388738)) (node (lf 990909030104334484) (lf 3514795) (lf 990909030104334484) (lf 990909030104334484))))) (node (node (node (node (lf 13020446854) (lf 103367511432038939215052822) (lf 3506533) (lf 13020446854)) (node (lf 972865490711117960) (lf 107598678076771388835266596) (lf 10201251864) (lf 972865490711117960)) (node (lf 7181131819) (lf 202317522337872) (lf 704591) (lf 7181131819)) (node (lf 1035941177349128326) (lf 3482023) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 40133852274697) (lf 1810525) (lf 3539313) (lf 40133852274697)) (node (lf 18144022470681) (lf 57731273498697) (lf 11274764328) (lf 18144022470681)) (node (lf 1360022) (lf 1859795) (lf 126459138850916) (lf 1360022)) (node (lf 1794255) (lf 3522857) (lf 1794255) (lf 1794255))) (node (node (lf 5436088337) (lf 6376087639) (lf 3441023) (lf 5436088337)) (node (lf 2751766563) (lf 9224444023324234498218) (lf 14227767354) (lf 2751766563)) (node (lf 4228341807) (lf 8389615675) (lf 4228341807) (lf 4228341807)) (node (lf 1958095) (lf 3227975) (lf 1958095) (lf 1958095))) (node (node (lf 47830836387863) (lf 1859683) (lf 704519) (lf 47830836387863)) (node (lf 15503581351) (lf 1957999) (lf 15302418532) (lf 15503581351)) (node (lf 1728707) (lf 141304358985967) (lf 1728707) (lf 1728707)) (node (lf 51132995510293) (lf 3408215) (lf 51132995510293) (lf 51132995510293)))) (node (node (node (lf 4630683653) (lf 48934106603545) (lf 3457383) (lf 4630683653)) (node (lf 1286173) (lf 1062977070778040484) (lf 139648178307096) (lf 1286173)) (node (lf 1351139265865924644) (lf 958563) (lf 1015887) (lf 1351139265865924644)) (node (lf 57729259970569) (lf 3244301) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 1946296333) (lf 68725718605909) (lf 3187075) (lf 1946296333)) (node (lf 270365) (lf 57731273269289) (lf 13892911144) (lf 270365)) (node (lf 94905178124558541550665754) (lf 7852564565) (lf 139653412798566) (lf 94905178124558541550665754)) (node (lf 1679437) (lf 3522861) (lf 1679437) (lf 1679437))) (node (node (lf 7674638256168252833928) (lf 6376054815) (lf 10470088732) (lf 7674638256168252833928)) (node (lf 55528088969221) (lf 893035) (lf 1015866) (lf 55528088969221)) (node (lf 17114325167) (lf 14020088513050675347548) (lf 17114325167) (lf 17114325167)) (node (lf 663625) (lf 3457353) (lf 663625) (lf 663625))) (node (node (lf 1253401) (lf 7181492323) (lf 15436144742) (lf 1253401)) (node (lf 10920940896786378440740) (lf 7449927727) (lf 1597564) (lf 10920940896786378440740)) (node (lf 55531042054213) (lf 1153061708313116862) (lf 55531042054213) (lf 55531042054213)) (node (lf 102762974708232082422267924) (lf 3490139) (lf 102762974708232082422267924) (lf 102762974708232082422267924)))) (node (node (node (lf 1122439) (lf 5973385289) (lf 3244399) (lf 1122439)) (node (lf 6375596059) (lf 108203214782563847118798886) (lf 10469572636) (lf 6375596059)) (node (lf 12819226791) (lf 974947) (lf 125358553464916) (lf 12819226791)) (node (lf 647245) (lf 3326223) (lf 647245) (lf 647245))) (node (node (lf 647215) (lf 8389369933) (lf 3416479) (lf 647215)) (node (lf 88521357631641) (lf 7047028777) (lf 126455112319016) (lf 88521357631641)) (node (lf 8389107771) (lf 17248887001) (lf 8389107771) (lf 8389107771)) (node (lf 15906480325) (lf 3408193) (lf 15906480325) (lf 15906480325))) (node (node (lf 46730922074131) (lf 6376104017) (lf 1105978) (lf 46730922074131)) (node (lf 15369314469) (lf 893029) (lf 1695811) (lf 15369314469)) (node (lf 1441185969646010400) (lf 114852565098911132447113276) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1728595) (lf 3244363) (lf 1728595) (lf 1728595))) (node (node (lf 84628054252200188107210760) (lf 15369789603) (lf 85772107743256) (lf 84628054252200188107210760)) (node (lf 10920940896786378424328) (lf 110621361574202983892762670) (lf 14227767368) (lf 10920940896786378424328)) (node (lf 97926681115943859833552900) (lf 3187075) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 119311307415701) (lf 3440993) (lf 119311307415701) (lf 119311307415701)))) (node (node (node (lf 1122313) (lf 14564368537) (lf 3441009) (lf 1122313)) (node (lf 10671579287) (lf 1071984270166769830) (lf 125354795368476) (lf 10671579287)) (node (lf 1540244) (lf 811091) (lf 15301640278) (lf 1540244)) (node (lf 1695949) (lf 3522841) (lf 1695949) (lf 1695949))) (node (node (lf 1695919) (lf 121510733455517) (lf 3539325) (lf 1695919)) (node (lf 11476967587) (lf 128108541542568) (lf 1597498) (lf 11476967587)) (node (lf 8389107741) (lf 2056315) (lf 8389107741) (lf 8389107741)) (node (lf 647239) (lf 3522881) (lf 647239) (lf 647239))) (node (node (lf 117108525703317) (lf 1585318752055656480) (lf 1105999) (lf 117108525703317)) (node (lf 11342766243) (lf 8389501029) (lf 14228676692) (lf 11342766243)) (node (lf 581699) (lf 14093884496544902529086) (lf 581699) (lf 581699)) (node (lf 6107619411) (lf 3424597) (lf 6107619411) (lf 6107619411))) (node (node (lf 720660063086346376) (lf 107598678076773038304280644) (lf 10201137176) (lf 720660063086346376)) (node (lf 1044931881915957412) (lf 7315726417) (lf 1015880) (lf 1044931881915957412)) (node (lf 1630279) (lf 3326211) (lf 1630279) (lf 1630279)) (node (lf 990910679573102740) (lf 3539297) (lf 990910679573102740) (lf 990910679573102740))))))
set_option maxRecDepth 65536 in
private def p2487485 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x73411cc23904c9 0x7c618881f08473 0x5bc0f441eb83d6 0x132c0f8c4c703e3) (w 0xd420f8c4c103e3 0x10ac1eb4533868e 0x67429ac37b0a6b 0xf7229ac0010a6b)) (q (w 0xe2c1df4537886e 0x14e62118404877f 0x41bdc37d06f5 0xdf621683b886f7) (w 0xcea29dc4430811 0x10dc21a453d843e 0xd4c2a0c3b70a7f 0x2cc2a1c1570a87))) (q (q (w 0xe261c483e28a87 0xe5a1f1c23b04bd 0xe0601c83818702 0xfa2191c4290645) (w 0x10a62238397885a 0x56a2a2c0d5000d 0x110c22045478156 0x1526057825e8883)) (q (w 0x10b42064549846a 0x152e220841a881b 0x10d42a6c23b06a9 0xedc1c1c3830a9b) (w 0x4ac1c1c15b0707 0xc341c1c0ab0707 0xaf41c1c4ab0707 0xcac1c1c4fb0707)))) (q (q (q (w 0x10721c1c4ff0707 0xb6c1c1454d8a7e 0x4741c1c1310707 0x1841c1c47f0707) (w 0x18c1c1c4970707 0x13dc1c1c1210707 0x13fc1c1c32d0707 0x153e0fb833c8707)) (q (w 0xe0e1c1854f8522 0xe0e003838384ee 0xe0e27b83838242 0xe0e27d8383865a) (w 0xe0e27f83838656 0xe0e26a838388ba 0x10d42a8c43707e9 0x155610f833c8aa7))) (q (q (w 0xcdc145c28b03f5 0xfee1fe83fa8517 0x15141c14557877a 0xcac1c1c4fb0707) (w 0x13541c1c4ff0707 0x56a1c1c45d0707 0xae419c45458a82 0x7d60fa82908ab3)) (q (w 0x28403641f5864e 0x48c2adc1270ab7 0x157621883d48ab7 0x15760ce855d8726) (w 0x110c20d455d8072 0x158622083f28abf 0x12fc2b1c457000d 0x100e2168402897f))))) (q (q (q (q (w 0xf7226fc4df000d 0x10dc1d543dd8aa2 0xfda2a8c3b70757 0x7840fc4385870a) (w 0x158e068811c83c3 0x10742b2c4370801 0xc242b4c2890acf 0xeb621183ac8ad3)) (q (w 0x27402043ad8876 0x15b621183e08ad7 0x37c093456d880a 0x15c6211843a8adf) (w 0x4441d6c3ad06a1 0x15ce16f8350875b 0x38c08045758682 0x15e60a881248aef))) (q (q (w 0x4021d0c4370741 0x17c041457b81a6 0x1022bec21f0afb 0x157c204457f81c2) (w 0x157e11982648813 0xd822c0c4410865 0x35c0904583849a 0x161e09984ce8b0b)) (q (w 0xc221eac3d50339 0x10b41ef45898ace 0xd8a2c5c43907bf 0xd8e1b28363862a) (w 0xd421b2c1d90405 0x754184458d8682 0xf4e1e9819c8b1f 0x110c1f2437786ee)))) (q (q (q (w 0xf962a2835087a7 0xcac2ba43e58166 0x164618d83508aeb 0x10d621a85918502) (w 0x100619584018802 0xadc21ac1cf0325 0x164e1be839a886b 0x3da04fc09f0119)) (q (w 0x37c09140cb8196 0x165e01580788b2b 0x51409145978436 0x7ae0b781ea8b33) (w 0x2cc03941eb842e 0xa222cdc2190b37 0x16760b7859d8562 0xe722cfc26904fd))) (q (q (w 0x16861d285a18846 0x168607b85a180f2 0x168609585a18056 0x9921ebc3d70339) (w 0xdf41d145a3839e 0xe8e21683a286fb 0x48a2d2c37d01ed 0xe1c1d245a781c6)) (q (w 0xe96031811e870f 0xe22d4c061023d 0xe2c1cf43938726 0xe6e216839a8717) (w 0x10121cfc32b0ae5 0x101613f84058ae2 0x156a2b8c1810531 0x1534184457381be)))))) (q (q (q (q (q (w 0x73c2d6c3510b57 0x167e0b7859e8b5f 0xcb42d8c23303d9 0x9c613885348b63) (w 0xba429a427184de 0x14ce09a85328b67 0x16c42dac58b06a5 0x15ae08b856a8b6b)) (q (w 0x15ae093856b824a 0x10022dbc1d10325 0x164c0ad4401886e 0x67221bc077086f) (w 0x8ec1a9419d87b2 0xfa21ecc34707b3 0xfa612f8385870a 0x8042c9c3d30791))) (q (q (w 0x6042c9c1910b27 0xf122dcc2ab0b73 0xdd400043c58856 0xd821bac42f06eb) (w 0x91c10045bb8682 0xa6a2dec1df0b7b 0x73c18445bf84e6 0x170e0ec82048b83)) (q (w 0x53c2e2c1510081 0xbe607182f88b8b 0xb1616282f98246 0xb161b682c5838e) (w 0x19410142c586de 0xdb6035857e85f3 0xdb6092836d8246 0x71c1b7c1c5053d)))) (q (q (q (w 0x7960f2828486df 0xd041a941e5863e 0x6260c482008aff 0x5fc21a418984ba) (w 0x94e129855c8b8f 0x6c094425384aa 0xc8a094c0190253 0x9dc06142558886)) (q (w 0xc8e22183b08187 0x61a1bcc3790001 0x5940c2418782ca 0xbee0e382fa830b) (w 0x3a20bec16302f9 0x6403640e98036 0xb600b802c80db 0x60a0bdc16302f5))) (q (q (w 0x5740ba4015802a 0x5de0ae817682eb 0x1a20c1c1c305ed 0xcbc2ce40698026) (w 0x79618881e485ef 0x1682138c16104e1 0xcd42dc43b1856e 0x62610881888887)) (q (w 0xe2000c37f0001 0xe4401c437f872a 0xe461f782248073 0xf3a112c3f10449) (w 0x108c20743958846 0xfbe2118420879f 0xfb21e8c3fd07a1 0xff41c843ed87fa))))) (q (q (q (q (w 0xf3621683cc8723 0xe9a1d7c3c1075d 0x10bc1d443a78782 0xf0621784128753) (w 0xde201cc42f0071 0x10c41ea43798862 0xf1e21583c687ab 0x21ccc42b0731)) (q (w 0x5a400340018766 0x58e0b1800682d3 0x1a0d0c1a1000d 0x594003416782ce) (w 0x6ae0d5800682cb 0x1a1d9c4d9000d 0x135400343f189b6 0x103e254800687fb))) (q (q (w 0x1a209c4f1000d 0x1254003442189ce 0x10ae27580068847 0x1a216c4e3000d) (w 0x13bc003442f88fa 0x1600281ac800f 0x520d6c4590359 0x560df801582be)) (q (w 0x61a1f8c46107e1 0x7140c24187838a 0x59600e8164830b 0x6b21d9c45f0765) (w 0x11741fe41ad88c2 0x103e229840e87fb 0x1082209c4750825 0x113c211442188da)))) (q (q (q (w 0x10ae237842a8847 0x137a216c4690859 0x1134217443188ca 0x1e2398006885f) (w 0xca2226c16303f9 0x6dc0bd427584ea 0xa440dbc28f036f 0x113e1d1841e836f)) (q (w 0x87421a444f8612 0x108a21ac02b086b 0x1425f4453800a 0x79e0f3826488b3) (w 0x6562cb8195832a 0x65615b8195839e 0x65610c81958056 0x7342ae41958166))) (q (q (w 0xbde16b82f683cf 0x3da017c02f0221 0x1176015845d856e 0x924128c2510ab9) (w 0x94619985828493 0x5ac0bfc17f0321 0xa340bfc29b02ff 0xb240bfc2e702ff)) (q (w 0xc240bfc30702ff 0xe540bfc3ef02ff 0x9220bfc27302ff 0x7260e881c98392) (w 0xb5c124c1cf0ad1 0x10a621482008493 0x46417d442986ba 0xa6c08cc29d0233))))))) (q (q (q (q (q (q (w 0x65609581948233 0x6561e681958736 0x6561fd81958772 0xae41474195877a) (w 0x1092147c273051f 0x28403642fb87f6 0x48c22fc12708bf 0x1d6032807488bf)) (q (w 0x1d6093807580a6 0x1d606d80758242 0x1d607a8075818a 0x334140407581ee) (w 0x11960a5825081eb 0x15941e544658692 0x11be150850c88d3 0xe321c7c3c5071d))) (q (q (w 0xdde083837786ee 0xdde08783778062 0x152c18143778222 0x9ae135828088eb) (w 0xd6c1b9426b8596 0x11f606680ee8597 0x56c0cac19509fd 0x4cc0cac0b3032b)) (q (w 0x146c0cac12b032b 0x133c0cac48d032b 0x1256002840e832b 0x5c41ea4495895e) (w 0x9ac0b8c28902e3 0x9560f2825482e3 0x326064825584da 0x6f412ac1c104c5)))) (q (q (q (w 0x9b60b4832884ab 0x4403b426d82ce 0xa5a254c0130953 0x2cc0ab44d581b6) (w 0x136e002800689b3 0xb541ea44db8a22 0x9ac0b8c17105ab 0x3de06780f682e3)) (q (w 0x8406540f78042 0x9ae235855c8197 0x9ae284826b89ca 0x6f416ac1c104b9) (w 0xf5606d812285ab 0x432235c31f0531 0xf7c0f440c7818e 0xd4a26fc43909bf))) (q (q (w 0x138e05984e38a8a 0x138e1a384e3826a 0xcb4273c2330a85 0x138e11984e289cf) (w 0x138e09584e3865a 0x224048c0a70121 0x246058855e8113 0x24610c809183aa)) (q (w 0xd4a053c2db0b59 0x2c611780b189be 0x2c619680b183b6 0x9fc26fc31f03d1) (w 0x5bc275c2b509bf 0x13be16f80f489d7 0x324000c0cf0001 0x794000c19d0003))))) (q (q (q (q (w 0xc64000c1dd0003 0xb44000c3210003 0x7a4000c2dd0003 0x13ac000c0b10003) (w 0xad4000c1eb0003 0x10cc000c16f0003 0x100c000c3df0003 0xd4c000c4390003)) (q (w 0x8cc000c32d0003 0x3b2000c2170003 0x2c606d80b1818a 0x2c609380b18242) (w 0x2c603280b180a6 0x2c603b80b180f2 0xd44064c54d0601 0x776126835c8193))) (q (q (w 0x171c14d41dd8666 0xb9c0f2c3cd03cb 0x3240f2c43903cb 0xadc0f2c35103cb) (w 0xd420f2c1cf03cb 0x7ae29c81eb8876 0xb4627782d185be 0x163416ec54d0605)) (q (w 0x37606e85b28643 0x37614c80dd852a 0x3721aec0db0b31 0xefc0ac40dd84e2) (w 0x13ae2a0835084e3 0x13ae16d84eb82b2 0xc24278c3ef0775 0xb6c278c15909e3)))) (q (q (q (w 0x152e2d2815a8a87 0xa622afc0d5097d 0x157c09045698a76 0xbee17d83088abf) (w 0xcac26742fb84ca 0x157c2c1c4cb0b07 0x153e13b854e8abf 0x153e263854f897e)) (q (w 0x153e267854f865a 0x153e2af854f81ae 0xaf42c1454f8b06 0xbea2a7c54f0b07) (w 0xbee10b82fb815e 0xbee11a82fb839e 0x1e42c1c2150991 0xee42c1c39b0b07))) (q (q (w 0x2ac2a3c5470b07 0x4fc2a3c12b0a8f 0x124c2a3c0530a8f 0xac2a3c0630a8f) (w 0x1842a3c47b0a8f 0x131c2a3c55f0a8f 0x129c2a3c32d0a8f 0x13042a3c54f0a8f)) (q (w 0x7c22a3c4cf0a8f 0x153e260854f841a 0x153e0f1854f8a8e 0x15b40f4454f83b2) (w 0x15b618e81dc8abf 0x15b6223856d8402 0x1036206856d87da 0x103614a840d8822)))))) (q (q (q (q (q (w 0x2c2204c4090529 0x15b61c5856d874e 0x15b6184856d884e 0x15b610e856d8056) (w 0x15b6059856d839e 0x14dc0f6456d8256 0x160e16b830283db 0x73c2cbc2b7060d)) (q (w 0x166620483068b2f 0x9422cec2bb0671 0x168610185a1863a 0x16861e985a18882) (w 0x168626c85a1876a 0xc7c14345a18426 0x79e0ea81e68b4b 0xa542d9c53b0791))) (q (q (w 0x8022d9c1910b67 0xf740f445b983b2 0xe361c6803087bb 0x5ec146438d8072) (w 0x155e2ab826282f7 0x5522e3c1cf04c5 0x3742534155827a 0x5b4007c00f01bb)) (q (w 0xaf4007c051001f 0x16c4007c1e9001f 0x16f4007c1f1001f 0x14dc007c5c3001f) (w 0xf4c007c53b001f 0xf24007c3cb001f 0x12f4007c4c3001f 0x151c007c455001f)))) (q (q (q (w 0xcd4007c2a3001f 0x1304007c181001f 0x8cc007c1d9001f 0x133c007c4c7001f) (w 0x37614784ca801f 0x1302042c0a50109 0x7c626481f18422 0x7e4147c05f0925)) (q (w 0x89c1e5c23b0797 0x12e02585c48797 0x12e092804b8102 0x12e032804b8afa) (w 0x12e1e9804b840a 0x12e1b9804b8792 0x12e0c0804b8322 0x12e22b804b839e))) (q (q (w 0x12e0f8804b898a 0x12e19a804b8546 0x12e0b5804b83ae 0x12e02f804b83fe) (w 0x12e11d804b8926 0x12e113804b899e 0x194042c01f0109 0x64c042c265010b)) (q (w 0xfec042c205010b 0xf4c042c3cd010b 0x10e4042c43d010b 0xd4c042c433010b) (w 0x12e02584c68afb 0x12e2be804b8466 0x12e2a3804b83ae 0x12e0f8804b899e))))) (q (q (q (q (w 0x12e19a804b8546 0x12e0c0804b839e 0x7642be404b8982 0x7ea2bec2330afb) (w 0xa3e057828f851e 0xa3e132828f82d6 0xa3e1fd828f8322 0xa3e21e828f879a)) (q (w 0xa3e1a9828f8872 0xa3e263828f8796 0x12e025828f8afa 0x12e0e7804b8302) (w 0x12e2a3804b8982 0x12e0f8804b899e 0x12e19e804b8546 0xb6c267404b866a))) (q (q (w 0x2160428358851f 0xe041e5c0430b89 0xbbc1b8c3710797 0x93c1b8c2e706e3) (w 0x16cc122c24506e3 0x5ac122c443048b 0x17c122c1ff048b 0x67402fc49300bf)) (q (w 0x8dc02fc23b00bf 0x21402fc22700bf 0x130c02fc28f00bf 0x115402fc4bd00bf) (w 0x131402fc45700bf 0x133c02fc54700bf 0xa8c02fc1f100bf 0xcd402fc33d00bf)))) (q (q (q (w 0x73c02fc4d100bf 0x80202fc18100bf 0x6761308085870a 0x676054819d849e) (w 0x676177819d8aba 0x676014819d8b32 0x67615e819d894e 0x6760b6819d8996)) (q (w 0x6760c9819d82de 0x676119819d8322 0x3e263800f801e 0x3e0c0800f80be) (w 0x3e261800f839e 0x3e22a800f897a 0x3e0f8800f899e 0x3e19e800f8546))) (q (q (w 0x1594277400f866a 0x130202fc41d00bf 0x3e1a2800f801e 0x3e1a0800f8686) (w 0x3e18d800f863a 0x3e025800f867e 0x3e09e800f899e 0x3e264800f899e)) (q (w 0xc6c025c05f0611 0xb4c025c5470097 0x16b2025c4cf0097 0x17e267805f8a8e) (w 0x17e09e805f839e 0x12e169804b8096 0x12e253804b839e 0x12e260804b8996)))))))) (q (q (q (q (q (q (q (w 0x12e15c804b8576 0x3e007804b899a 0x3e151800f899e 0x6240f4400f867a) (w 0x64a025c3fb0097 0x17e155805f8302 0xb240cec1e5094d 0xa340cec0e3033b)) (q (w 0x9cc0cec29d033b 0x17c0cec4cd033b 0x73c0cec547033b 0x7962df84cc833b) (w 0x7962e181e5866a 0x79603281e585ce 0x79603f81e5860e 0x62e0c5818f831e))) (q (q (w 0x7e0ce801f803e 0x7e0b5801f814a 0x7e132801f80a6 0x7e2d8801f83d2) (w 0x7e1fd801f8a9e 0x7e1ef801f87de 0x7e1e9801f879a 0x7e21d801f887a)) (q (w 0x7e219801f8872 0x7e2a3801f86a6 0x7e0ec801f8466 0x7e260801f839e) (w 0xadc0bfc17f0875 0x129c0bfc35902ff 0x38c0bfc2c902ff 0xa740bfc28d02ff)))) (q (q (q (w 0x151c0bfc27302ff 0x146028806882ff 0x1461028051849e 0x1460c080518402) (w 0x1460bf8051899a 0x1461eb80518732 0x1460b5805182da 0x1462d8805183d2)) (q (w 0x1461cb80518a9e 0x146261805187be 0x1462a38051897a 0x1460ec80518466) (w 0x1462608051839e 0x10e4034c2db06b1 0xd14028c05100d3 0xc54028c34300a3))) (q (q (w 0x4f400fc01f00a3 0x7c400fc547003f 0xcdc00fc06f003f 0x115c00fc185003f) (w 0x8cc00fc4c9003f 0x87c00fc4c7003f 0x133c007c00f003f 0x7e15885ac801f)) (q (w 0x7b41fa401f85a6 0x1a62b984be80a3 0x5b6007806988ae 0x5b6095816d894e) (w 0x5b6007816d88f6 0x156a0bfc2bb053d 0x62e007818b88ae 0x16ea0c7c2a50501))))) (q (q (q (q (w 0x8cc2da419d8882 0x3720f2c1d903cb 0x37616980dd818a 0x37607780dd8592) (w 0x37626780dd8606 0x4f4077c0b302b5 0x11ec0f6c4cf03db 0x5b40f6c00f03db)) (q (w 0x9162e384c083db 0xd42130c3bf02b5 0xa36166828d8686 0x151c14fc13d06b1) (w 0x99214fc4cf053f 0xb261fd82c98166 0xa7e14f82c9887a 0xa7e16c829f839a))) (q (q (w 0xa7e267829f846e 0xa7e23d829f83e2 0x5b42a2429f801e 0x133c164c13d0593) (w 0x11ec164c0b30593 0x129a164c00f0593 0x37607180dd81ba 0x37614b80dd899a)) (q (w 0x3761d180dd87de 0x3761dd80dd8a76 0x3761da80dd8772 0x37617e80dd82b6) (w 0x37613280dd85fe 0x3760b680dd83e2 0x3760c580dd81b6 0x37623d80dd8166)))) (q (q (q (w 0x3761ac80dd801e 0x37618d80dd862a 0x37616480dd86a6 0x37609e80dd8a8e) (w 0x19c10140dd899e 0x80e13083fe80cf 0x3760b680dd81ba 0x37626780dd827a)) (q (w 0x37623d80dd8166 0x7c412240dd801e 0x11ec101c0b30407 0xfec101c00f0407) (w 0x7b4101c3bd0407 0x91617783068407 0x39425f4261855a 0x984164c4cd0593))) (q (q (w 0x916155824484c3 0x91626682458982 0x916253824581c6 0x9c02f424584c2) (w 0x1334013c4c1004f 0x2c2013c0e3004f 0x9862538261804a 0x9e2ae8027804e)) (q (w 0x9e12b8027848a 0x9e1018027849e 0x9e1f78027851a 0x9e1d18027879a) (w 0x9e29f80278736 0x9e1dc80278776 0x9e0f68027876e 0x9e25e80278986)))))) (q (q (q (q (q (w 0x9e2a3802788aa 0x9e264802783e2 0x9e0c5802782da 0x9e0598027827a) (w 0x3e007802788f6 0x3e14f800f8456 0x3e267800f81ba 0xce2013c5ab06b1)) (q (w 0x2cc2a140dd857a 0x1a20b6c13d02db 0x1a600780698a7a 0x13240c5c2330a9d) (w 0x101c0c5c3890317 0x131c0c5c59f0317 0xb4c034c0690317 0x1334034c4cb00d3))) (q (q (w 0x374034c4c100d3 0x151c034c59d00d3 0xa8c034c4cf00d3 0x3c034c33900d3) (w 0x62e098802680d3 0x62e2a3818b823e 0x62e19c818b8546 0x62e0e7818b8466)) (q (w 0x62e29e818b898e 0x62e007818b8982 0xbec249418b899e 0x62c0f6c05d03db) (w 0xce40c5c2a30317 0x14f40c5c4c70317 0x3c0c5c4c10317 0x133c0c5c2db0317)))) (q (q (q (w 0x7b60e780268317 0xce40f8c2a30ad9 0x129c007c00f03e3 0x11ec007c069001f) (w 0xa3c007c18b001f 0xf82007c4c1001f 0x91c2ae4069879e 0x9720c5c24f0317)) (q (w 0xae419e4085810a 0x80e15e833c83e3 0x9fc122c4690321 0x93e02d8378848b) (w 0x11d41af424f80ae 0xa362b0825e84c3 0xb7c265428d86c2 0xa7e1e18174851f))) (q (q (w 0x91c0c4429f86ea 0xbf618f827e8593 0x35408e42fd83de 0x1e610e807885ff) (w 0xc7c21440798056 0x10341b8c31b06e3 0x8441b8c24d06e3 0x6041b8c33306e3)) (q (w 0x94e129836086e3 0x74e0e982538882 0x72e21981cb8396 0x72e1a881cb803e) (w 0x72e17881cb8656 0x72e13081cb85d6 0x72e16981cb8562 0x72e1a081cb8666))))) (q (q (q (q (w 0x5a20e9c49908a5 0x94e14e825381a2 0x94e0c282538aee 0x94e2ad825380fa) (w 0x94e15d8253867a 0x94e09382538032 0x134080425381c6 0x49a026c0ff009b)) (q (w 0x4ac03c42eb81ca 0x121a03cc0b300f3 0xbc624282f18416 0x8641b0c2130a29) (w 0xa32178c2f106c3 0xcb40f2428d846a 0x146028825e83cb 0xb4c0c7c269031d))) (q (q (w 0x16d20c7c32b031f 0x4f42ba4361865a 0xde62b9800686eb 0xc821c2c2e70609) (w 0xe26195838985a6 0x4721ccc347001d 0x8d402843cb81ae 0xd7a028c0af00a3)) (q (w 0x5360a6840785ea 0xc341aa414d8662 0x812186c359061b 0x7ac0c7435588d6) (w 0x8120c7c2d3031f 0x8161a88205863a 0x81629f820587da 0x81620582058822)))) (q (q (q (w 0x81613482058532 0x81619a820585a6 0x48a1acc0c50241 0x3860708407829e) (w 0x3fc08dc04d0235 0x46e110833c81ff 0x156c203c0170201 0x8161958204880f)) (q (w 0x816210820580ca 0x8161558205824a 0x81614882058302 0x816216820586d2) (w 0x8161fe8205800e 0x8160b482058856 0x81606f820584da 0x81606d82058036))) (q (q (w 0x8160fb8205880e 0x81612982058236 0x81609082058262 0x8161048205823a) (w 0x4f400f4205867a 0x73c1b4c32b06d3 0x10841b4c33f06d3 0xff41b4c00706d3)) (q (w 0x16ba1b4c26d06d3 0x102e169840b8562 0xb6c206c2ab0b59 0x149c206c1cf081b) (w 0x13f2205c40b081b 0x6c1b4440d831e 0x35c208c0d10823 0x5b6155816c8823))))))) (q (q (q (q (q (q (w 0x5b6293816d839e 0x5b6205816d8656 0x49c205c01906d1 0x35c205c4110817) (w 0x814205c0d10817 0x104609e8542840b 0x994214c5530619 0x2b4221c23b0853)) (q (w 0xda62b98368815b 0x6c0934369857a 0xda400dc0190037 0x5f2102c20506d3) (w 0x6d60fc81b5836a 0xe641a841b583f6 0x110e119802686d3 0x2bc2144443839e))) (q (q (w 0x59a214c23b0853 0x1156090845381a2 0x7a22bc211090d 0x11a60078469868e) (w 0x11a60e784698656 0x11a609e846988fe 0x1214235c0630241 0x16b4235c32d08d7)) (q (w 0x50c235c2db08d7 0x35c235c48d08d7 0x11d6129848a88d7 0x11ae23584758556) (w 0x11ae007846b868e 0xf2e24483cb8796 0xf2e09e83cb88d2 0xf2e24683cb839e)))) (q (q (q (w 0xb4c2d543cb88fe 0x73c234c36908d3 0xa8c234c47f08d3 0xcac234c33908d3) (w 0x1224234c2d308d3 0x814234c0dd08d3 0x11ae197859e88d3 0x1232204c4090601)) (q (w 0x14c08f446988d2 0x11a223ac13108eb 0x11a62468469827a 0xf7c23dc40309bd) (w 0xd5c23dc43908f7 0x2b60e780ac86af 0x2cc23dc1cf09e1 0xde6239837888f7))) (q (q (w 0xb14051c0a300d9 0x384051c1250147 0xb1609883688147 0x49c1b4c15100d9) (w 0x3f41b4c0a306d3 0xce41b4c11d06d3 0x11ce110833a86d3 0x2b41fe4473840a)) (q (w 0x37c056c423015b 0x1b4056c127015b 0x18c056c151015b 0x1032051c0a3015b) (w 0x2b61a380ad82da 0x2b60a280ad801e 0x2b607e80ad8246 0x2b609080ad818a))))) (q (q (q (q (w 0x28e06e80a38146 0x28e2ce80a38672 0x28e19580a38412 0x28e19d80a385a6) (w 0x28e23980a388d2 0x28e1bc80a3840a 0x8141b440a38262 0x1082051c0a3015b)) (q (w 0x2b623680ad8ae6 0x28e06e80a38146 0x28409140a3840a 0x15c2056c127015b) (w 0x546153815184d2 0x74405ac0b504c9 0x5b61768370816b 0x1354091416d8556))) (q (q (w 0x171a0e8c53b03a3 0x740c24205849a 0x5ee161817a830b 0x46608c817b834a) (w 0x46613981198536 0x13ec0bdc16d0a3d 0x646155819082f7 0x1a40f74191839e)) (q (w 0x5bc034c29900d3 0x604034c20d00d3 0xcbc034c1d900d3 0x61a034c26900d3) (w 0x131422c401d803a 0x7be0318430830f 0xf62161c2a708d5 0xc2b941398272)))) (q (q (q (w 0xda600d856a8007 0x79214fc15d053d 0x4fc21441e58416 0x63e195818e86f3) (w 0x62a168c32b05a1 0xcac00f418b8382 0x79e0de81e6803f 0x72217ec32f05f9)) (q (w 0xadc12441c98382 0x5c619781708493 0xd5a1ecc24d0b41 0x77c1644357865a) (w 0x6960d282e483bf 0xbb400a41a585c6 0xdfc00ac3c7002b 0x97400ac047002b))) (q (q (w 0x4c00ac25f002b 0x264009c1c30027 0x454009c3650027 0x624009c2510027) (w 0x10f4009c3fb0027 0xf7c009c1e90027 0x804009c4390027 0xccc009c24d0027)) (q (w 0xf4c009c1d90027 0x774009c20b0027 0x10cc009c4410027 0xd04009c3530027) (w 0x8cc009c32d0027 0x561a681868027 0x4f427540158696 0x2660668248808f)))))) (q (q (q (q (q (w 0x110a08ac33307b1 0x2f40034189865a 0x836106836083bb 0x83611e820d83b2) (w 0x13640cec19d0769 0x8f606683ac833b 0x8f6195823d85be 0xcbc04cc16f0131)) (q (w 0xa601485b68133 0xc2c124c31506a1 0x97616982888493 0xacc164c2b709f5) (w 0x5b60b6852c8593 0x97200fc1cf003d 0x33e067817382e6 0x33e15980cf8656))) (q (q (w 0xcb40b9c32b0a2d 0xb8e2a0857482e7 0x55609e815582aa 0x16220bdc17b0a4d) (w 0xb8e15882e3839e 0x714172c1c70b7d 0x61e1a3818685cb 0x61e0d48187833e)) (q (w 0x4f41684187834e 0xb9615c82e486cb 0x13d40c4c2db0311 0x14f40c4c5050313) (w 0x4cc0c4c4830313 0x4ac0c4c5110313 0xa8c0c4c4c50313 0xd3a0c4c3390313)))) (q (q (q (w 0xdfe0f4837f8b16 0xdfe0b7837f85a6 0x14c1d8437f865a 0x47c1d6c0c5075b) (w 0x152a1d6c11d075b 0xec609083b1818a 0xec603183b18262 0xec601583b1875a)) (q (w 0x88627a82218442 0x88610482218312 0x88619c82218546 0x88624182218166) (w 0xcb41d8c187014d 0x73c1d8c5110763 0x13d41d8c1310763 0x14141d8c11f0763))) (q (q (w 0x14f41d8c05d0763 0xa8c110c2210763 0xcec110c3390443 0x4fe09f85108443) (w 0x4fe1df813f82b6 0x4fe132813f87fe 0x4fe11a813f839e 0x4fe27a813f815e)) (q (w 0x4fe29e813f8a0a 0x4fe0d4813f83a6 0x4fe0cf813f834e 0x4fe19d813f8412) (w 0x8241d6c3ad09e9 0x2ac1d6c33b075b 0x4fc1d6c483075b 0x74c1d6c189075b))))) (q (q (q (q (w 0x6a41d6c221075b 0x67c1d6c1a7075b 0xec601584f4875b 0x1d61d1807580ea) (w 0x1d61dc80758736 0x1d6098807582b6 0x1d61518075875a 0x1d610480758672)) (q (w 0x1d605580758676 0x1d609f80758906 0x1d60e980758312 0x1d60d480758442) (w 0x1d60cf8075834e 0x11ba09fc0c5031d 0x30605e80c18182 0x30606c80c1831e))) (q (q (w 0x3060e380c18a16 0x30606280c1838a 0x3040c4c2ff07e1 0x474060c1870183) (w 0x1444060c13d0183 0x13d2060c0eb0183 0x3c60788189831a 0x3c614480f181b6)) (q (w 0x3c620180f18542 0x3c613380f1874e 0x3c621f80f18872 0x3c616880f1814e) (w 0x3c60c380f186a2 0x3c60e380f18656 0x3c609880f1838a 0x3c615980f18182)))) (q (q (q (w 0x3c606680f185ae 0x3c617280f18a16 0xd1c16840f18a22 0x9a40c4c4c50313) (w 0x3040c4c1310313 0x14340c4c2ad0313 0x13d20c4c0f10313 0x636053818d839e)) (q (w 0x636060818d8262 0x636286818d855a 0x6361a3818d81e2 0x3540b3418d898a) (w 0x4840d3c28b033f 0xdda0d3c555034f 0x74e11b81d38456 0x74e2c781d3818a))) (q (q (w 0x32e18680cb8196 0x32e1f780cb8242 0x32e29f80cb8746 0x32e1dd80cb8756) (w 0x32e1db80cb8772 0x32e09580cb81de 0x32e0d380cb8906 0x32e04780cb80c6)) (q (w 0x32e0a180cb85b6 0x32e19680cb8a0a 0x32e26280cb831a 0x32e23080cb8376) (w 0x1d603a80cb89ae 0x1d606080758262 0x1d62868075855a 0x1d6285807581e2))))))))) (q (q (q (q (q (q (q (q (w 0x1840d340758312 0x1d603a85108183 0xd42065c05d023d 0xaec1b740f185b6) (w 0x12bc0c4c0e30313 0xa020c4c0750313 0x636133818d86b2 0x636150818d8546)) (q (w 0x636071818d86de 0x6360e2818d838e 0x63603a818d895e 0x61c0d3c359031d) (w 0x6360c6850c834f 0x636201818d834e 0x6361a8818d8872 0x6360c3818d85a6))) (q (q (w 0xc1f8418d8656 0x12bc0d3c061034f 0x13d20d3c075034f 0x6ee28281bb82de) (w 0x69e13f81a7834e 0x69e15281a784d2 0x6260c481a78a1a 0x6262018189831a)) (q (w 0x6261a881898872 0x61e0c3818985a6 0x30c1f841878656 0x6a4061c10b0187) (w 0x35c01fc03f0187 0x1d401fc4af007f 0x30e06f83f0807f 0xfe257803f807e)))) (q (q (q (w 0xfe285803f80ea 0xb6c190403f830e 0xfe09e803e80eb 0x1442061c1810321) (w 0x159c180403f807e 0x136a085c2c30217 0x61e1208187847e 0xacc07a41878946)) (q (w 0xa020c4c2d70313 0xc2c0c4418d8566 0x3ca0c4c3170313 0xb4c06441a7870e) (w 0x9fa064c2b10193 0xfc02041a98a72 0x6ee01f83688083 0x17120e2c03f06d9))) (q (q (w 0xfc00241c7807e 0xfe2ab8156800b 0xcd4293403f8166 0x7fa0e9c51f03a7) (w 0xcd42924221844e 0x882133c52f04cf 0x39422f416b82d6 0xa0600281628443)) (q (w 0x5e60bc8281835a 0x5d213ac34b04e9 0xccc2904281871e 0x99c145c3310517) (w 0xa2e16e835084cf 0x712150c0df0af5 0x71600d81c5838e 0x91214ec0e50539))))) (q (q (q (q (w 0x8fc0bc4245839e 0xb46002842082f3 0x15e216ec0b90081 0x1421742e580d6) (w 0x9e613c829c8603 0x46214ec3730675 0xfb402541198572 0x1124025c5370097)) (q (w 0x764025c4450097 0xc8604c85288097 0xc8600983218972 0x146c0e5c1cb0a2d) (w 0x13740e5c4630397 0xc840e5c5030397 0xd6600984fe8397 0x72e0e5835989ee))) (q (q (w 0x148c1acc0010a3d 0x13e41acc51506b3 0x13841acc4b306b3 0x119c1acc50706b3) (w 0x52c0e5c1cb06b3 0x14aa0e5c3490397 0xd2628e83498132 0xd2625d83498a02)) (q (w 0x72e08c81cb8396 0x72e09881cb801e 0x72e0c281cb8196 0x12c12841cb843e) (w 0x8d4025c24d0097 0xcfc025c32f0097 0x108c025c42d0097 0x9b4025c4210097)))) (q (q (q (w 0x394025c1450097 0x49c025c1250097 0x824025c07b0097 0xc82025c01b0097) (w 0xd0400042518262 0x148c190c51f0643 0x1384190c4b30643 0x119c190c5070643)) (q (w 0x4c4128c2510643 0x12c128c11f04a3 0x87c025c1190097 0x3a025c1850097) (w 0xc86220825188ca 0xc862e3832187e6 0xc861268321815e 0xc8628a83218936))) (q (q (w 0x12e104804b8096 0x15fc27f404b843e 0x14fc190c1310643 0xfd4190c11f0643) (w 0x97c190c0530643 0x8d4028c0510643 0x764028c0af00a3 0x125c028c24d00a3)) (q (w 0x13e4028c4f700a3 0x12c028c38300a3 0x87c025c2090097 0x1461ee85a28097) (w 0x146197805182de 0x1460578051846a 0x146295805183b2 0x14628e8051894a)))))) (q (q (q (q (q (w 0x14629280518a02 0x12e104804b8096 0x12e10f804b8232 0x12e0e5804b830a) (w 0x5bc028c3dd04bd 0x8d4028c32f00a3 0x14a4028c0af00a3 0x128c028c4ff00a3)) (q (w 0x764028c01300a3 0x1fa028c24d00a3 0x1fe04e807f805a 0x94c025407f8076) (w 0x27623284ce8097 0x9342dc409d8a46 0x97e12685228397 0x97e1b1825f8682))) (q (q (w 0x87c28a425f86be 0xd2610f849a8643 0x10c41acc0bd024d 0x1841afc07b06bf) (w 0x47c1afc11d06bf 0xd8e11b857e86bf 0xd8e2ae83638622 0x2a610080a98152)) (q (w 0xa601480a98b7a 0xa61f6802982b2 0xa629f802987a2 0xa62248029877e) (w 0xa62258029888a 0xa60a5802988ca 0x1ec054c3590859 0x47c054c11d0153)))) (q (q (q (w 0xa36057828c8153 0x4841acc0d50859 0xa5a1acc05d06b3 0x97e12f829786ba) (w 0x97e137825f85e6 0x72613281c98392 0x72605781c987c6 0x7261ac81c9893a)) (q (w 0x5361fd814d829a 0x53629d814d8882 0x53621e814d8a3e 0x6000814d8866) (w 0x609880018afe 0x61198001855e 0x61a08001865a 0x627c80018152))) (q (q (w 0x627080018a42 0x623380018a0e 0x610480018a46 0xfb4054c1810395) (w 0x14b4054c4ff0153 0x4c054c4490153 0x4c4054c4650153 0x32c054c00f0153)) (q (w 0x32e099800e8153 0x8d40a6c3e90395 0x6040a6c0af029b 0x13fc0a6c4a3029b) (w 0x4c0a6c52d029b 0x2a40a6c0cb029b 0x40a6c24d029b 0x3a000c2090003))))) (q (q (q (q (w 0xa628180298052 0xa626e802988c6 0xa628d8029849a 0xa6179802985ea) (w 0xa61b880298302 0xa60988029855e 0xa627b80298a32 0xa6190802986be)) (q (w 0x610f80018002 0x602580018412 0xe5c014c44704a1 0x604014c2010053) (w 0x934014c1d90053 0x12ac014c4b10053 0x87c014c4b30053 0x4014c4b70053))) (q (q (w 0x12c000c2090003 0xa62af82848003 0xa6134802982de 0x14ac0a6c0d50825) (w 0x314014c0290393 0xabc014c1210053 0x12ec014c52f0053 0x14c4014c32d0053)) (q (w 0x72606d85688053 0x72618d81c987b6 0x7262d881c9824e 0x72603d81c986c2) (w 0xa601481c980a6 0xa629880298466 0xa60c080298196 0xa60ec8029855e)))) (q (q (q (w 0xa628080298a3a 0xa610f80298a4a 0xa625d80298a5e 0x610480018002) (w 0x31408040018096 0x2de05b82dc8053 0xdd2080c1670899 0x34421641678b02)) (q (w 0x72e06884308393 0x10b20e4c1c90241 0x94603d82518ade 0x59c23241c98392) (w 0x145c128c51b02cf 0x2a4128c00f04a3 0x14610480508153 0x14605480518396))) (q (q (w 0x14606b80518262 0x1460908051823e 0x14610f80518412 0x108c054c33f0519) (w 0x10c4054c26d0153 0x15bc054c1450153 0x1ec054c1250153 0x824054c05d0153)) (q (w 0x6c054c21f0153 0x934028c0510153 0x12c028c1c900a3 0x104a028c00100a3) (w 0x5bc0c840a98ade 0xaf40e4c52b0393 0x72e15084128393 0xa14014c0db0051))))))) (q (q (q (q (q (q (w 0x5bc014c1510053 0x9a4014c2a70053 0x72c014c52b0053 0xf3c014c1c90053) (w 0x1594014c3950053 0xf9c014c3eb0053 0x1f4014c5c30053 0x2a4014c0650053)) (q (w 0x1474014c2090053 0x604014c21f0053 0xcbc014c5010053 0x35c014c52b0053) (w 0x1474014c1210053 0x2a2014c21f0053 0xa6014807d80f6 0xa629780298a4a))) (q (q (w 0x6000802980a2 0x82c2a440018096 0x6000829c8053 0x114c025c16303f5) (w 0x64025c0d10097 0x20c00cc1210033 0x48200cc0610033 0x12e030804b8096)) (q (w 0x5e00c8017802e 0x6a200cc0d5081d 0x12e1f0804b8636 0x482028c2170b45) (w 0xc3c14440198032 0xbda03ec28300fb 0x20e16b808385c6 0xac4054c2d70b81)))) (q (q (q (w 0x6a62d281e88153 0x6a620181a987be 0x35c0da41a98872 0x1a0e4c1210393) (w 0x72e09e81cb8ac6 0x73413241cb8262 0x1392105c2310417 0x8c60ae8231850e)) (q (w 0x241c6416182c2 0x6a60d4834e8013 0x52c00741a982de 0x4e00984868463) (w 0x9c421f4013827a 0x4f4128c35304a3 0x2cc118c23104a3 0xd04118c32d0463))) (q (q (w 0x4c118c2330463 0xd6c009c0010027 0x6560f181948027 0x6561ad81958002) (w 0xb5c08541958026 0x73c085c2ed0217 0x14a4085c52d0217 0x13fc085c2a30217)) (q (w 0x374085c59d0217 0xdcc085c3390217 0xd6c085c4b90217 0x654009c0130217) (w 0x3d615480f48027 0xa941c440f584d2 0x1a2085c2ed0217 0x7ac12e4069854e))))) (q (q (q (q (w 0x5bc0cac2d3032b 0xbf20cac32d032b 0x7ae1ef81eb8806 0x7ae1a881eb8872) (w 0x7ae16981eb82de 0xac40ca41eb865a 0x7ae02981ea832b 0x7ae09e81eb8242)) (q (w 0x4f403a41eb8562 0x8c6134836480eb 0x7ac0cac0c50329 0x4f40cac21b032b) (w 0x7ae06b8406832b 0x16403941eb857a 0x5f202cc0ab00b3 0xcd40a840738372))) (q (q (w 0x1a619a806882a3 0x1642004c0450011 0x28403f40458656 0x26008800880ff) (w 0x1672008c1db0721 0xdcc2ac40a186e6 0x76e1b2851e8373 0x76e18a81db8a46)) (q (w 0x76e0dc81db862e 0x6e60dc81db8592 0x6e61ad81b984ce 0x6e600981b98666) (w 0x99c0edc2530965 0xd6c0dcc1b903b7 0x4c0dcc3330373 0x6e6002826c8027)))) (q (q (q (w 0x106c0e8c14503a1 0xc0c0e8c26103a3 0xb6c0e8c30f03a3 0xd0403ac07503a3) (w 0xbb403ac33100eb 0x8c203ac2ad00eb 0x7c24441d18552 0x156400fc47f003f)) (q (w 0xd6c00fc373003f 0x4f400fc341003f 0x1d400fc48b003f 0x1d60d282c6803f) (w 0xccc0d2c3210675 0x40d2c373034b 0x4c0d2c35b034b 0x123400fc01f034b))) (q (q (w 0x61988000834b 0x146c0edc3730a79 0x69410dc35b0437 0x4c00fc01f034b) (w 0x6961e58478803f 0x428c41a5803e 0x12c4000c2530003 0x76c000c35b0003)) (q (w 0x7c000c35b0003 0x4c000c1a50003 0x4e06d81508003 0x55c00fc37d01e5) (w 0x51400fc0db003f 0x49400fc127003f 0x3ce0d3839c803f 0x3c0a8c14b02a9)))))) (q (q (q (q (q (w 0x40a8c12b02a3 0x5560b3800e82a3 0x2cc10241558a42 0x12cc0b3c3fb02cf) (w 0x16740b3c43d02cf 0xdcc0b3c58d02cf 0xd6c0b3c2d302cf 0x8740b3c32b02cf)) (q (w 0x42c0aac15502cf 0x5440aac00102ab 0x59e12984fc82ab 0x42e255810b8216) (w 0x42e0a8810b82aa 0x42c0a8c135001d 0x54603284368217 0x5460a28151824a))) (q (q (w 0x5461268151833a 0x54619981518166 0x54628f8151842a 0x54601581518256) (w 0x54627d81518002 0x2840bd4151827a 0x12d40aac35b02ab 0x42c0a8c15102ab)) (q (w 0x1de07980768217 0x1de066807781b6 0x1de091807780ca 0x1de10a8077824a) (w 0x1de01580778256 0x1de0598077856a 0x33400f40778002 0x45400fc065003f)))) (q (q (q (w 0x1dc00fc145003f 0xac00fc12b003f 0x2cc00fc2b5003f 0x148c00fc001003f) (w 0x117a00fc4ff003f 0x1de08e807783ba 0x7e00f80778262 0x7e000801f80de)) (q (w 0x7e085801f8a52 0xd6c03bc0a102d9 0x148c03bc4ff00ef 0x7c03bc4b900ef) (w 0x125200fc10b003f 0xdcc06e40778482 0x12aa06ec35b0143 0x3ce15580f3855a))) (q (q (w 0x2c2085c26f0529 0x45627c81158056 0x4561d1811588ca 0x45622081158736) (w 0x4561da81158772 0x456059811589b2 0x45609581158296 0x9c42254115826a)) (q (w 0x2cc0a8c46502a3 0x4540a8c4b302a3 0x4d408ac14b022b 0x52e10984f8822b) (w 0x45608a814b843a 0x4560008115801e 0x7dc0a8c1690521 0x35c0a8c12102a3))))) (q (q (q (q (w 0xaf40a8c33d02a3 0x37606e811482a3 0xfec2e3401f803e 0x93406ec44901bb) (w 0x148c04ec09d01bb 0x87404ec0b3013b 0x7c04ec4ff013b 0x542000c001003f)) (q (w 0x73c01f401f8006 0x2760368124807f 0xf601e809d822e 0x1544087403d88be) (w 0x4204ec0ef013b 0x461a28011845e 0x138406ec4670ab9 0x45609580ee81bb))) (q (q (w 0x4a408bc59504d9 0x4a6105838c822f 0x24608880918122 0x2461d7809187f6) (w 0x24621e8091818a 0x2460908091887e 0x24602d809186a6 0x24616d809180a6)) (q (w 0x24605980918466 0x246228809183ca 0x2462598091895a 0x2460478091822e) (w 0x2461788091865a 0x2460f1809180de 0x2f4094c1e50859 0x474094c0530253)))) (q (q (q (w 0x50c094c11f0253 0x4d4048c0910253 0x3c048c3470123 0x138c048c1230123) (w 0x51c048c1450123 0x3c048c1490123 0x3f607e811a8123 0x3f608a80fd8976)) (q (w 0x3f602980fd8242 0x3f629280fd83ca 0x3f621f80fd877e 0x3f611980fd86a6) (w 0x12aa08dc06f0145 0x1461fd805180a2 0x1461a98051887a 0x14605980518466))) (q (q (w 0x14609a8051865a 0x14608d805189c6 0x1460488051867e 0x3f40914051801e) (w 0x78c07ec06f01fb 0x4d407ec32d01fb 0x407ec4d101fb 0xcfc028c05101fb)) (q (w 0x514028c09100a3 0x24628380dc80a3 0x148a06ec0db00d1 0xacc23e40fd80a2) (w 0x4d61dc80ee8253 0x16602c81358736 0x41406340598946 0x93c063c009018f)))))))) (q (q (q (q (q (q (q (w 0x166c063c20b018f 0xfec063c393018f 0xeac063c39b018f 0xef4063c025018f) (w 0xedc063c3b9018f 0x3bc063c437018f 0x45c063c4b9018f 0x11c4063c08f018f)) (q (w 0x13b4063c50f018f 0x51c063c0b3018f 0x133c063c149018f 0x494063c065018f) (w 0x144063c145018f 0x194063c059018f 0x514063c125018f 0x892063c051018f))) (q (q (w 0x4d61148135848e 0x4d608281358a6a 0x4b6083812d825a 0x436062810d821a) (w 0x16e02d810d8242 0x15e029805780ae 0x2600480578b36 0x261d580098736)) (q (w 0x261df8009886e 0x261db80098772 0x26047800981de 0x26107800983b2) (w 0x26287800988e2 0x26028800989da 0x26092800980ca 0x260a38009828a)))) (q (q (q (w 0x2605980098292 0x260d7800980b2 0x26267800989b6 0x261a680098696) (w 0x260638009867e 0x26092800980ca 0x261078009828a 0x26028800981fa)) (q (w 0x2202bc1ad0371 0x2602880098b0e 0x4ac02cc0a30971 0x144004c00900b7) (w 0x14c4004c06f0013 0x4004c0510013 0x1461a384e68013 0x1460048051801e))) (q (q (w 0x1a01ec03d01d1 0x16e0f5805b81be 0x16e054805b8a52 0x31e1f7805b89fe) (w 0x31e07780c78776 0x31e03780c78972 0xac27f40c780a2 0xe8c058c0b101d3)) (q (w 0xee4058c39b0163 0x864058c1530163 0x31c058c0b30163 0x24028c0510163) (w 0x11e1a3804680a3 0x11e0598047801e 0x260048047865a 0x26037800980b2))))) (q (q (q (q (w 0x2602880098256 0x654023c34709a1 0x4023c501008f 0x14aa023c009008f) (w 0x11e02380598142 0x11e25d80478a62 0x11e02880478256 0x2600080098012)) (q (w 0x22023c31b0319 0x31404140098196 0x1661b5807480a3 0xd4403ac32b0a3d) (w 0x20e155830880eb 0x37c0f74083839e 0x484050c0ff0143 0x35c050c0e10143))) (q (q (w 0x24050c2bd0143 0x31e1cc83e48163 0x3860b980c7827a 0x38628d80e18162) (w 0x64427440e18012 0x574074c4d301d3 0x14b2074c15f01d3 0x3f627f80fd8106)) (q (w 0x9ac01fc097007d 0x8dc01fc22b007f 0xe0c01fc12f007f 0xc4c01fc32b007f) (w 0x41c01fc103007f 0xd1c01fc30d007f 0x27401fc2c5007f 0xfbc01fc05b007f)))) (q (q (q (w 0xc8c01fc53f007f 0xedc01fc3bb007f 0x10c01fc3b5007f 0x71c01fc157007f) (w 0x45c01fc145007f 0x82401fc0c5007f 0x32c01fc121007f 0x72401fc00f007f)) (q (w 0xe9401fc455007f 0x6c01fc063007f 0x2c401fc06f007f 0x38401fc0b3007f) (w 0x10e1cf8420807f 0x10e1f7804380b6 0x10e1dd80438a7e 0x10e0778043876e))) (q (q (w 0x10e090804381a2 0x10e037804380c6 0x10e19f80438196 0xfe058803f807e) (w 0xb5c294403f81c2 0x2c4021c2db0087 0x6201fc03f0087 0x66258801980c6)) (q (w 0xb7c06340198012 0x12d4021c32b0087 0x12e400cc0190087 0x128200cc03f0033) (w 0xfe0c2803f8b7e 0xfe155803f85ce 0xfe24f803f8546 0xfe184803f860a)))))) (q (q (q (q (q (w 0xfe0e7803f8152 0xfe1f7803f892e 0xfe077803f8776 0xfe09e803f85b6) (w 0x1504186403f8946 0xb6c021c0ef0087 0x146c02dc23b0087 0x126c04bc13b012f)) (q (w 0x6404bc009012f 0x16e09d805a812f 0x14a404ec2d701f9 0xfbc04ec05b013b) (w 0x3bc04ec3bb013b 0xfc04ec13b013b 0x6c00fc01f007f 0x25c00fc253003f))) (q (q (w 0x1bc00fc019003f 0xfe02d84b8803f 0x7e00f803f8922 0x5e40fc40198032) (w 0x48a00fc1fb003f 0x3ec027403f817a 0x364027c0f9009f 0x71c027c0bd009f)) (q (w 0x49c027c01b009f 0x27c027c125009f 0x682027c095009f 0x25e0938097817a) (w 0x34408040978036 0x484049c093013b 0x47c049c01b0127 0x1da049c0630127)))) (q (q (q (w 0xd1c1474077847e 0xd4c04ec30d013b 0x27e1be80ec813b 0x27e095809f822a) (w 0x27e015809f81b6 0x27e062809f8602 0x1de03b809f88be 0x1de10f807787fa)) (q (w 0x1de05080778242 0x7e002801f803e 0x7e0f1801f84ea 0x7e11f801f80c6) (w 0x7e098801f8482 0x2a41fe401f874a 0x10ec03bc3ef00ef 0xcac03bc09d00ef))) (q (q (w 0x1403bc2d100ef 0x89c002c187000b 0x1de00d8168800b 0x1de194807784f6) (w 0x1600280778696 0x160478005803e 0x161208005847e 0x161d280058262)) (q (w 0x16200fc01b04d9 0x16605f805981aa 0x16619d8059807e 0x16600f80598242) (w 0x166193805980c6 0x15e02b805983e6 0x160028057864a 0x161208005847e))))) (q (q (q (q (w 0x1b402bc14f016d 0xfc02bc09b00af 0x36402bc09700af 0x13c02bc09300af) (w 0x68c027c1b3009f 0x1cc027c17d009f 0x6c027c005009f 0x18c027c121009f)) (q (w 0x15e06a8162809f 0x13e090804f809e 0x13e00d804f80c6 0x67c02bc45501b1) (w 0x13c02bc1fd00af 0x6c02bc00500af 0x18c02bc12100af 0x16610f845e80af))) (q (q (w 0x15e02b8059817a 0x13e027805783fe 0x16002804f8242 0xb7c022400580c6) (w 0x13e10f81b4808b 0x56a01ec03d08bd 0x15e05780578276 0x6a202cc2e90215)) (q (w 0x1b6196806d85be 0xb6c039c1410619 0x24e202834e80ef 0x44404bc1b100f9) (w 0x1da04bc2e1012f 0xac413f40778476 0xcac04ec2d3013b 0x1160668044813b)))) (q (q (q (w 0x11629f80458aca 0x146404fc0090915 0x18c04fc05d013f 0x2860f28520813f) (w 0x28626680a1868e 0x2c603080b18a32 0x2c609880b180a6 0x2c609080b1823a)) (q (w 0x35421540b18a5a 0x122c058c0b1016f 0x272058c0090163 0x27618d809d8806) (w 0x2761ab809d8872 0x276169809d861a 0x2760b7809d8562 0x27627e809d842e))) (q (q (w 0x276293809d8466 0x276098809d8162 0x140a1409d8a5a 0x405bc52f0163) (w 0x2fe10f8016816f 0x2dc04ec09d0a31 0x2de05e845e813b 0x2f603080bd8856)) (q (w 0x2f608e80bd823e 0x28429640bd813a 0x1284050c13b0143 0x146404fc09f0143) (w 0x14c04fc0bd013f 0x27404fc11f013f 0x27e09b80f0813b 0x14f2050c2db0611))))))) (q (q (q (q (q (q (w 0xd1c04f40bd8182 0x12e02581e8813f 0x12e119804b86fe 0x12e197804b842e) (w 0x156404e404b82de 0x76149801c818f 0x272070c2730139 0xaec04e40ed8536)) (q (w 0x3c615c809c81df 0x27207cc293057d 0x39404e40e381c6 0x39e073809c81cb) (w 0x27207dc1f10139 0x5fc04e40fd8b3a 0x42e129809c81ff 0x99a086c2790139))) (q (q (w 0x88404e41178526 0x4be14981d2825b 0x27209ac2eb0139 0x169c04e41198232) (w 0x3a614980e8813b 0x24a01ec2930079 0x24e18e8093863e 0x12e169804b8096)) (q (w 0x12e158804b82de 0x12e119804b865a 0xe2c03cc07907f9 0x10fc03cc05300f3) (w 0x4e403cc10100f3 0x108c03cc24300f3 0x1400ac01500f3 0x6ac002c01f000b)))) (q (q (q (w 0x10c4002c1a1000b 0x104c002c009000b 0x6c002c001000b 0x104c002c019000b) (w 0x3b2002c001000b 0x1e6063801586ce 0xf601e807981e2 0xf6210803d803e)) (q (w 0x16002803d8656 0x1600c800581d6 0x160b4800582ca 0x16209800580de) (w 0x1600d80058002 0x4ac00cc0a3081d 0x104c002c0050033 0x1bc002c001000b))) (q (q (w 0x202002c007000b 0x6c0204019843e 0x10600d80c0807b 0x54203cc01b08a9) (w 0x6c0cf40938036 0x6e00d80bc8147 0xf4c05ec53b06a9 0x3060fb8120817b)) (q (w 0xa62051c0a303e9 0x61408c41018636 0x4de10a805e8233 0xa52023c565008d) (w 0x4e60df81398386 0x4e61008139863e 0x4e61e981398a76 0xb4c0a0c2690811))))) (q (q (q (q (w 0xaf40a0c5090283 0x6f40a0c2a30283 0x70c0a0c1bf0283 0x51e0ec80848283) (w 0x51e28381478466 0x51e10f81478a06 0x51e0de81478412 0x51e0e08147837e)) (q (w 0xfcc0a4c0b304a9 0x49a0a8c3d302a3 0x54e032815381c6 0x54e0a88153840e) (w 0x54e28381538296 0x54e0e08153837e 0x5220aac1bf0869 0x5261e6814987ee))) (q (q (w 0x3ba0abc13d0229 0x4f402141418282 0x4e60df81388087 0x4e619a81398382) (w 0x70c064c1bd0191 0xc2c064c50f0193 0x13cc064c3150193 0x24619a80908193)) (q (w 0x24601a80918066 0x2460cb8091806e 0x2460cd80918332 0x28c0afc3670651) (w 0xcf40afc33902bf 0x3b40afc51302bf 0x6140afc33302bf 0x3c40afc50702bf)))) (q (q (q (w 0x2440afc0e102bf 0x3240afc26b02bf 0xd4019c0330193 0x65c019c0370067) (w 0x66c019c1990067 0xd609683b28067 0xd604880358b52 0xce01980358262)) (q (w 0x21201ac061009d 0xde2c9803782d6 0xd601a803783ae 0xd600d80358546) (w 0xd603080358aaa 0xd60de8035843e 0xd60e08035837e 0xd610880358066))) (q (q (w 0xd627980358a0e 0x54c01bc13907e5 0x12b401bc255006f 0xac01bc071006f) (w 0x6f401bc193006f 0x81c01bc149006f 0x120401bc151006f 0x84401bc035006f)) (q (w 0x13cc01bc507006f 0x6fc01bc033006f 0x142201bc1c1006f 0x1c60498071854e) (w 0x1c60a980718006 0x55425640718902 0xdc038c071010b 0x120401bc149006f)))))) (q (q (q (q (q (w 0x84401ac035006f 0xcc01ac507006b 0xcf2019c4f30067 0xd62408035828e) (w 0xd628780358012 0xd601980358a06 0xd4c01bc4750b61 0xc54038c319006f)) (q (w 0x14fc01ac03500e3 0xfd401ac537006b 0x85c01ac2d5006b 0xcb401ac233006b) (w 0xcc01ac503006b 0x13cc01ac50f006b 0xde29f8036806b 0xde1fa80378a6e))) (q (q (w 0xde10b803785aa 0xde19680378466 0xde01980378a06 0xde27980378a1e) (w 0xde18c8037862a 0xfe4038c3ef0b2d 0xb54038c4ad00e3 0x85c038c14100e3)) (q (w 0xdc038c23300e3 0x13cc01ac035006f 0x143c01ac1c3006b 0xcc01ac503006b) (w 0xe201ac3d70067 0xcc1c040378066 0x1c601983768073 0xd2019c03302e1)))) (q (q (q (w 0x2160ba8035878a 0xa8c048c53b0201 0x36c048c20d0123 0x6dc048c3db0123) (w 0x1294048c1270123 0x9dc048c5b10123 0x4c4048c5310123 0x174048c07b0123)) (q (w 0x104c048c0530123 0x484048c11d0123 0x604048c14d0123 0x45c048c1d90123) (w 0xa74048c5250123 0x1474048c2170123 0x1404048c01b0123 0x6c048c1190123))) (q (q (w 0x24e0b9809e8123 0x24e29f80938a36 0x24e0548093883a 0x24e263809389ee) (w 0x35421840938a2e 0x3260308120813f 0x104c080c277036d 0x78c080c2bd0203)) (q (w 0x1472080c0d70203 0x32608080c98192 0x1e402740c981ae 0x32403cc061009f) (w 0x35e16b824480f3 0x35e13480d78302 0x35e10480d7854a 0x35e07e80d78a4a))))) (q (q (q (q (w 0x35e1b980d78676 0x35e0b780d7865e 0x35e28e80d78a02 0x1e6295807980f2) (w 0xb7c18640798192 0xe00180048193 0xe03c8003891e 0x13203cc0010a49)) (q (w 0x1360e2804d857a 0x13606f804d81a6 0x13603c804d885a 0x148c03cc04b0a29) (w 0x147c03cc55500f3 0x13e403cc04d00f3 0x5e190801680f3 0x5e16180178a2a))) (q (q (w 0x100c069c41f0151 0xb5c00bc01701a7 0x13400bc51f002f 0x13e400bc0ef002f) (w 0x4d200bc079002f 0x136292804d80d2 0x136029804d8826 0x136280804d80fe)) (q (w 0x136035804d824a 0x136056804d81b6 0x136048804d8a56 0x136172804d8002) (w 0x147400cc0610031 0x6ec00cc04d0033 0xb9400cc0010033 0xec00cc06b0033)))) (q (q (q (w 0xa60c580288033 0x49c01dc0dd0269 0x14c01dc07b0077 0x48401dc4130077) (w 0x149401dc0510077 0xdcc01dc33b0077 0x147401dc5010077 0x14ac01dc1db0077)) (q (w 0xa2a01dc0910077 0x1361a1804d85d2 0x1172034c09b0079 0x88c131406b889e) (w 0x5da03cc26500f3 0xd60ae8035806a 0x38403fc0f101d9 0x2462a6830c80ff))) (q (q (w 0x24616d80918142 0x125a04dc0090911 0xcdc00a40ad856e 0x11e02383b6802b) (w 0x11e08a804787ca 0x26c28b40478256 0xee000803a81a7 0x11fc06bc00909ed)) (q (w 0x376004851a81af 0x85c03640dd891a 0x306060829080db 0x1fa06fc2b10955) (w 0x1fe1f7807f870a 0x1fe21d807f8556 0x1fe186807f804e 0x1fe09e807f85b6)))))))))) (q (q (q (q (q (q (q (w 0x3be19680ef8466 0x45e2518101839e 0x45e0c281178936 0x45e2aa8117892e) (w 0x45e08d811788ee 0x45e0008117894a 0x12c2514117857a 0x126c08cc4970233)) (q (w 0x45c08cc49f0233 0x11dc05fc0bf022f 0x129405fc11b017f 0x11a05fc001017f) (w 0x11e1698047819a 0x11e09e80478656 0x11408bc41d0b81 0x125c022c13d008b))) (q (q (w 0xacc022c2db008b 0x2fc022c491008b 0x40600e8100808b 0x40624d8101892e) (w 0x10624f80418082 0x170424b4041808a 0xeec080c3ef0203 0x11dc080c1570203)) (q (w 0xb6c020c041022f 0x1244020c2ad0083 0x55a020c0bf0083 0x45e2138117877e) (w 0xab408041178b82 0x1244080c2db0203 0xd22080c0bf0203 0x3be23b80ef81de)))) (q (q (q (w 0x3be0e780ef8202 0x7600e80ef892e 0x76020801d8676 0x76022801d893e) (w 0x74020c373018d 0x114020c49f0083 0x3be1f785c08083 0x2b624b80ad815a)) (q (w 0x2b618680ad8876 0x2b624880ad8466 0x2b616d80ad817e 0x5419440ad827a) (w 0x28c00ac185002b 0x2b400ac49b002b 0x31c00ac041002b 0x3c400ac0fb002b))) (q (q (w 0x7400ac0e1002b 0x11400ac49f002b 0x10ba00ac4a3002b 0x160308005800a) (w 0x170200ec13d0191 0x2240844041856e 0x154022c22d008b 0xea401bc037008b)) (q (w 0xa7c01bc085006f 0xb0401bc3c3006f 0x44c01bc0bb006f 0xbc01bc175006f) (w 0x160c017c10f005f 0x1f4017c129005f 0x3dc017c097005f 0xb5c017c0a9005f))))) (q (q (q (q (w 0x334017c2b3005f 0x4ec017c009005f 0xeac017c3a1005f 0xedc017c565005f) (w 0xee4017c3a3005f 0xeec017c3ef005f 0x4ac017c057005f 0xde16d8116805f)) (q (w 0xde15b80378a62 0xde25d80378a02 0xec24740038006 0x30a001c003006f) (w 0xb6c02040378422 0x10611b830c8077 0x8cc036404185b2 0x156119830c808b))) (q (q (w 0xcb402bc18500fd 0x73c02bc23300af 0x12c02bc4b500af 0x12ac02bc4b900af) (w 0x1b60c080bc80af 0x15c03fc0b10961 0x403fc00300ff 0x21605b800480ff)) (q (w 0x21608f8085823a 0x1fe03f80858b52 0x1fc02bc0570961 0x18e031801480af) (w 0x494034c0e700d1 0x52034c12300d3 0x3ac079407f847e 0x226082810e810b)))) (q (q (q (w 0x100420e4089819a 0x2a4051c2b10147 0x4f4051c2d70147 0x2b602e85848147) (w 0x2b61bc80ad802a 0x2b627b80ad839e 0x2b610480ad85b6 0x2b624280ad8406)) (q (w 0x2b600180ad8236 0x2b604980ad8002 0x1074058c03b09ed 0x2b4058c4b10163) (w 0x27e04f81208163 0x27e242809f80ba 0x27e1df809f82ae 0x27e01d809f884e))) (q (q (w 0x27e00a809f89ee 0x27e29f809f80ee 0x27e258809f8162 0x24e049809f815a) (w 0xf040c140938a36 0x79a04fc3c3013f 0x2b617480ad85de 0x73c058c2db09fd)) (q (w 0xc1c058c3030163 0x2de15985828163 0x132036c33500d9 0xd9c001404d859a) (w 0x2f61b580028177 0x52001c14f0005 0x2e400a405d80ba 0x5604a80148173)))))) (q (q (q (q (q (w 0x48a047c08f0285 0x2f407f40138026 0x27404ac2cb012b 0x3f404ac0e3012b) (w 0x1fe03f81e0812b 0x34a05ec5630009 0x2fe02e80bf80c6 0x1d4040c2f90101)) (q (w 0x14fc03ac21f00eb 0x96403ac3d300eb 0x5cc03ac25b00eb 0xc2c03ac31100eb) (w 0x107403ac0a500eb 0x24403ac41b00eb 0x104403ac0a700eb 0x73c03ac03b00eb))) (q (q (w 0x13ec03ac2db00eb 0x4cc03ac4b500eb 0x14a403ac34700eb 0x3c03ac0bf00eb) (w 0x20601f80d880eb 0x1d603a8081828a 0x1d605f80758242 0x1d625a80758592)) (q (w 0xf4001c00300d1 0x1082001c0b90007 0xf6090803d81a2 0xf605f803d80ea) (w 0x14ec034c3d50531 0xc3c034c14500d3 0x11ec034c41b00d3 0x1704034c5ad00d3)))) (q (q (q (w 0xaac034c18100d3 0x254034c12f00d3 0x147c034c18500d3 0x13ec034c1cf00d3) (w 0xd1c034c2db00d3 0x4c4034c4cb00d3 0x47c034c52900d3 0x1224034c0bf00d3)) (q (w 0x13ea034c03d00d3 0x1d61f780758076 0x1d60ab80758776 0xf601e80758912) (w 0xf6034803d896a 0x1654210403d8a52 0x1d607c833c80d3 0x1d6090807580f6))) (q (q (w 0xfe01f807581ca 0xfe091803f824a 0xfe210803f80d2 0xfe0ac803f828a) (w 0xfe09d803f815e 0x8c01a403f807a 0x8e4011c2cf0047 0x64c011c0370047)) (q (w 0xc24011c0790047 0xfcc011c41b0047 0x73c011c3c90047 0x604011c06d0047) (w 0x36c011c2150047 0xaac011c0650047 0x48c011c4fb0047 0x274011c1250047))))) (q (q (q (q (w 0x12d4011c1450047 0x4ac011c1590047 0x26c011c0ab0047 0xfc011c4890047) (w 0xf4011c13b0047 0x19603b85288047 0x1a629f8069807a 0x8e0118069876e)) (q (w 0xedc032c53f00c9 0xf401fc03f00cb 0x196034815a807f 0x19624480658156) (w 0x8e011803f807e 0x8e01e80238276 0x73c03540238a3e 0xfe16480de807b))) (q (q (w 0x2f408f403f8046 0x1a604c84fe80cb 0x22c008c24b0021 0xcc008c0390023) (w 0x1064008c37b0023 0x105c008c4150023 0x2dc008c1830023 0x33c008c58f0023)) (q (w 0xfc008c45b0023 0xfbc008c43d0023 0x3d4008c43b0023 0x224008c1610023) (w 0x100c008c32f0023 0x41c008c4390023 0x43c008c1030023 0x10fc008c3af0023)))) (q (q (q (w 0x8cc008c01d0023 0x4f4008c2df0023 0xd1c008c0450023 0x8c008c0cd0023) (w 0x24c008c00f0023 0x24c008c0690023 0x15c008c0230023 0x7605a80708023)) (q (w 0x760ef801d8422 0x5d4019c09f0515 0x34019c0a90067 0x25c019c07d0067) (w 0x40c019c2c90067 0x43c019c1070067 0x100c019c3ef0067 0x10ec019c3af0067))) (q (q (w 0x10fc019c4390067 0x744019c23d0067 0xd1c019c5330067 0xb7c019c00f0067) (w 0xcac019c1e30067 0x4f4019c0230067 0x484019c0c50067 0x44019c0610067)) (q (w 0xe6051847e8067 0xce0198039819a 0x89c00e40338046 0x54006c00d003b) (w 0x1f4006c097001b 0x444006c189001b 0xb4006c049001b 0x1594006c3fb001b))))))) (q (q (q (q (q (q (w 0xf4c006c3af001b 0x1094006c087001b 0x109c006c41d001b 0xc006c41b001b) (w 0x3e4001c0a90007 0x234001c4ff0007 0x1fc001c00f0007 0x334001c4ed0007)) (q (w 0x4c4001c21f0007 0xa8c001c5a90007 0xb5c001c5550007 0x8c001c0190007) (w 0x23c001c0610007 0x16a4001c5230007 0x1234001c0110007 0x15c001c0330007))) (q (q (w 0x3602380228007 0xa04018400d8006 0x1f4008c0970023 0x1594008c1110023) (w 0x84008c3ab0023 0xedc008c0250023 0x454008c54b0023 0x47c008c1310023)) (q (w 0xb5c008c03d0023 0x24008c2b30023 0x4ac004c0b30013 0x334004c0630013) (w 0x374004c0230013 0xc004c06f0013 0xbc004c00d0013 0x11c4004c4ed0013)))) (q (q (q (w 0x8c004c00d0013 0x15c001c0030013 0x2611d80728007 0xc006c063009d) (w 0x4609f810a801b 0x461a380118242 0x13fc00ac0510241 0x3c008c011002b)) (q (w 0x32c008c0930023 0x174006c00d0023 0xc006c023001b 0x4602580d6801b) (w 0x46049801181ba 0x51400ac18f0139 0x56400ac0c5002b 0x2cc00ac121002b))) (q (q (w 0x2a400ac47f002b 0xefc00ac3ef002b 0x10fc00ac43b002b 0x14cc00ac347002b) (w 0xb5c00ac32b002b 0x4e009809c802b 0x4e29d80138a46 0x4e20d8013828a)) (q (w 0x4e054801388f6 0x4e27f80138562 0x4e00a8013891a 0x4e0e58013801e) (w 0x46008801380c6 0x3616b800d801a 0x36001800d8046 0x35c008c2b105f5))))) (q (q (q (q (w 0x5a008c1e30023 0x4e17780138052 0x4e1fd80138b06 0x4e0e6801387de) (w 0x4e21e801383aa 0x4e01380138876 0x260048013809a 0x2622d800989a6)) (q (w 0x2617d800989fe 0x2609d8009854a 0x26197800985ae 0x260858009846a) (w 0x24c009c08f0b51 0x192004c0090027 0x4e0498013811e 0x4616b80118022))) (q (q (w 0x2601180098012 0xe00680038006 0x2613e80038002 0xa006c2bd0005) (w 0x354001401184ee 0x5610180028027 0xa00bc2ff0005 0x3c400140198b0a)) (q (w 0x6e00d8002803b 0xd2010c0e10005 0x30400140098012 0x8e05d801e8007) (w 0x8e086802381da 0x60008023830a 0x601080018672 0xc740334001803a)))) (q (q (q (w 0xd4400ec4f9003b 0x95c00ec0ad003b 0x8ac00ec383003b 0x2c400ec249003b) (w 0xec00ec0a1003b 0xb6c00ec043003b 0x12a400ec0e9003b 0xf3400ec3ef003b)) (q (w 0x14fc00ec39b003b 0xeec00ec3d3003b 0xedc00ec3b9003b 0x55c00ec3b5003b) (w 0x2cc00ec13d003b 0x21400ec12b003b 0x6400ec057003b 0x400ec063003b))) (q (q (w 0x8609b8522803b 0x861dc8021879a 0x86059802182b6 0x8601580218256) (w 0x860008021839e 0x8e27f80238196 0x7602b801d803a 0x76031801d8032)) (q (w 0xc002c0110009 0x34001c0190007 0x102c001c0150007 0x1602d801c8007) (w 0x1602b80058256 0x8427f40058006 0x74006c13b001b 0xc006c057001b)))))) (q (q (q (q (w 0x52c001c0050007 0x1600580088007 0x1601b800580b2 0x160c0800580be) (w 0x161158005890e 0x1618680058492 0x161e680058082 0x1629d80058a7e)) (q (w 0x1620e8005883e 0x162e080058836 0x1609e800585b6 0x160e7800583c6) (w 0x1623f80058556 0x1600080058006 0x16246800588ae 0xe001800588fe))) (q (q (w 0xfbc002c08301ad 0x154002c43b000b 0x4f4002c2db000b 0xc002c093000b) (w 0x374002c001000b 0x6c001c003000b 0xcb4002c093000b 0x2e11980048013)) (q (w 0x2002c20d0009 0x174001400181e6 0x2e00581ec8007 0x2616d80098012) (w 0x26003800987fa 0x600980018002 0x609080018032 0x600780018266)))) (q (w 0xcfc00240018006 0xff4001c42d0007 0x7c001c0070007 0x5c001c0530007) (w 0x23c001c11f0007 0x4001c13b0007 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2487485 : (runProg 5 (evenMask 217) (s2487485,get4 s2487485 0) p2487485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h22 h32 h48 h56 h66 h73 h89 h90 h91 h92 h93 h100 h107 h122 h123 h124 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u56 (R u32 (R u22 Z1197 22) 32) 56)
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s2487485 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2191,Z3776,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z595 u92 92),Z2563,Z3949,(R Z595 u92 92)⟩,⟨(R Z1020 u92 92),(R (R u56 Z2880 56) u64 64),(R Z4113 u100 100),(R Z1020 u92 92)⟩,⟨Z1773,Z3328,Z1773,Z1773⟩⟩,⟨⟨Z155,(R (R (R Z2271 u100 100) u107 107) u112 112),Z3829,Z155⟩,⟨(R u71 Z748 71),(R Z2646 u123 123),Z3975,(R u71 Z748 71)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u57 Z2928 57),(R Z4142 u107 107),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨(R u101 Z1890 101),Z3452,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2373,Z3880,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u65 Z847 65),(R u37 Z2716 37),(R (R Z4053 u93 93) u100 100),(R u65 Z847 65)⟩,⟨(R u22 Z1520 22),(R u57 Z3106 57),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3620,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R u90 Z482 90),(R (R u48 Z2459 48) u64 64),Z3920,(R u90 Z482 90)⟩,⟨(R u91 Z948 91),(R u22 Z2772 22),(R Z4087 u107 107),(R u91 Z948 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z3234 u64 64),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2096 121),Z3712,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2223,Z3784,(R u1 Z36 1)⟩,⟨Z602,Z2567,Z3954,Z602⟩,⟨(R Z1049 u5 5),(R (R u56 (R Z2885 u24 24) 56) u64 64),Z4120,(R Z1049 u5 5)⟩,⟨Z1819,Z3337,Z1819,Z1819⟩⟩,⟨⟨Z160,(R u48 Z2330 48),Z3833,Z160⟩,⟨(R u48 (R u32 Z768 32) 48),Z2651,Z3986,(R u48 (R u32 Z768 32) 48)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4156 u126 126),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z1896 101),Z3517,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨(R u71 Z361 71),(R u48 Z2385 48),Z3885,(R u71 Z361 71)⟩,⟨Z868,Z2753,(R (R Z4057 u93 93) u107 107),Z868⟩,⟨(R u32 Z1556 32),(R u57 Z3118 57),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u48 Z2022 48),Z3652,(R u48 Z2022 48),(R u48 Z2022 48)⟩⟩,⟨⟨(R Z514 u27 27),(R u57 Z2490 57),(R Z3924 u107 107),(R Z514 u27 27)⟩,⟨Z966,(R u56 Z2807 56),Z4093,Z966⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3241,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2138,Z3719,Z2138,Z2138⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u48 Z2228 48),Z3791,(R u7 (R u1 Z89 1) 7)⟩,⟨Z675,(R Z2591 u122 122),Z3960,Z675⟩,⟨(R (R u22 Z1102 22) u24 24),(R u57 Z2917 57),(R Z4129 u126 126),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1839,Z3382,Z1839,Z1839⟩⟩,⟨⟨(R Z269 u5 5),(R u48 Z2340 48),Z3868,(R Z269 u5 5)⟩,⟨(R u48 Z776 48),(R u56 Z2659 56),Z3990,(R u48 Z776 48)⟩,⟨Z1500,(R u57 Z3010 57),(R Z4167 u126 126),Z1500⟩,⟨(R u37 Z1912 37),Z3589,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨(R u1 Z389 1),(R u48 Z2392 48),Z3899,(R u1 Z389 1)⟩,⟨(R u90 Z892 90),Z2758,(R Z4064 u93 93),(R u90 Z892 90)⟩,⟨(R u91 Z1598 91),(R Z3180 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u48 Z2029 48),Z3658,(R u48 Z2029 48),(R u48 Z2029 48)⟩⟩,⟨⟨Z551,(R u57 Z2503 57),(R Z3935 u126 126),Z551⟩,⟨(R Z993 u24 24),(R u56 Z2815 56),Z4102,(R Z993 u24 24)⟩,⟨Z1729,(R Z3263 u123 123),Z1729,Z1729⟩,⟨Z2143,Z3741,Z2143,Z2143⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u48 Z2236 48),Z3825,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z722 7),Z2618,Z3970,(R u7 Z722 7)⟩,⟨(R u71 Z1174 71),(R u57 Z2921 57),Z4135,(R u71 Z1174 71)⟩,⟨(R u37 Z1879 37),Z3425,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u48 Z2344 48),Z3876,(R u7 (R Z317 u5 5) 7)⟩,⟨Z795,(R u124 Z2675 124),(R Z3997 u126 126),Z795⟩,⟨Z1510,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z1510,Z1510⟩,⟨(R u101 Z1938 101),Z3616,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨Z453,(R u48 Z2439 48),Z3914,Z453⟩,⟨(R (R Z913 u66 66) u86 86),(R u56 Z2767 56),Z4083,(R (R Z913 u66 66) u86 86)⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),(R Z3184 u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,⟨(R u57 Z2067 57),Z3670,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z572,(R u121 Z2529 121),Z3940,Z572⟩,⟨Z997,(R Z2855 u120 120),(R (R Z4106 u100 100) u107 107),Z997⟩,⟨Z1755,Z3319,Z1755,Z1755⟩,⟨(R Z2166 u122 122),Z3761,(R Z2166 u122 122),(R Z2166 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2193,Z3778,(R u65 Z26 65)⟩,⟨(R Z596 u92 92),Z2564,Z3950,(R Z596 u92 92)⟩,⟨(R u22 Z1025 22),(R (R u56 (R Z2881 u24 24) 56) u64 64),Z4114,(R u22 Z1025 22)⟩,⟨Z1788,Z3331,Z1788,Z1788⟩⟩,⟨⟨Z156,(R u37 Z2278 37),Z3830,Z156⟩,⟨(R u71 Z749 71),Z2647,(R Z3978 u126 126),(R u71 Z749 71)⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u57 Z2929 57),(R (R Z4145 u107 107) u126 126),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩,⟨(R u101 Z1891 101),Z3510,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z334,(R (R Z2379 u112 112) u126 126),Z3881,Z334⟩,⟨(R Z859 u89 89),(R u101 Z2729 101),(R Z4054 u93 93),(R Z859 u89 89)⟩,⟨(R (R (R (R Z1550 u86 86) u93 93) u96 96) u126 126),(R u57 Z3110 57),(R (R (R (R Z1550 u86 86) u93 93) u96 96) u126 126),(R (R (R (R Z1550 u86 86) u93 93) u96 96) u126 126)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3632,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R u90 Z485 90),(R (R u48 Z2460 48) u64 64),Z3921,(R u90 Z485 90)⟩,⟨(R u91 Z952 91),(R (R (R Z2801 u86 86) u120 120) u126 126),(R Z4088 u107 107),(R u91 Z952 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z3235 u64 64),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2117,Z3713,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u48 Z2224 48),Z3786,(R u1 Z39 1)⟩,⟨Z618,Z2583,Z3955,Z618⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),(R u57 Z2914 57),Z4121,(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨Z1822,Z3339,Z1822,Z1822⟩⟩,⟨⟨Z161,(R u48 Z2332 48),Z3854,Z161⟩,⟨(R u32 Z770 32),(R u56 Z2653 56),(R Z3987 u100 100),(R u32 Z770 32)⟩,⟨(R u32 Z1411 32),(R u57 Z2951 57),Z4157,(R u32 Z1411 32)⟩,⟨(R u101 Z1898 101),Z3528,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨(R u71 Z365 71),(R u48 Z2386 48),Z3886,(R u71 Z365 71)⟩,⟨(R u22 Z876 22),(R u56 Z2754 56),(R Z4059 u93 93),(R u22 Z876 22)⟩,⟨(R u32 Z1557 32),(R u121 Z3142 121),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u56 Z2023 56),Z3653,(R u56 Z2023 56),(R u56 Z2023 56)⟩⟩,⟨⟨(R u91 Z525 91),(R u57 Z2493 57),Z3927,(R u91 Z525 91)⟩,⟨Z970,(R u56 Z2808 56),Z4094,Z970⟩,⟨Z1712,Z3246,Z1712,Z1712⟩,⟨Z2139,Z3721,Z2139,Z2139⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u48 Z2230 48),Z3818,(R u7 (R u1 Z99 1) 7)⟩,⟨Z694,Z2594,(R Z3964 u93 93),Z694⟩,⟨(R u7 Z1148 7),(R u57 Z2918 57),Z4130,(R u7 Z1148 7)⟩,⟨Z1843,Z3384,Z1843,Z1843⟩⟩,⟨⟨(R u7 Z306 7),(R u48 Z2341 48),Z3873,(R u7 Z306 7)⟩,⟨(R u48 (R u32 Z777 32) 48),(R u56 Z2660 56),(R Z3991 u107 107),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R u57 Z3011 57),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u101 Z1932 101),Z3613,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z440,Z2394,Z3900,Z440⟩,⟨Z894,(R u56 Z2764 56),(R Z4079 u100 100),Z894⟩,⟨(R u32 (R Z1627 u24 24) 32),(R Z3181 u64 64),(R u32 (R Z1627 u24 24) 32),(R u32 (R Z1627 u24 24) 32)⟩,⟨(R u56 Z2030 56),Z3661,(R u56 Z2030 56),(R u56 Z2030 56)⟩⟩,⟨⟨Z569,(R u121 Z2516 121),(R Z3936 u126 126),Z569⟩,⟨Z994,Z2817,(R Z4103 u100 100),Z994⟩,⟨Z1732,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),Z1732,Z1732⟩,⟨Z2144,Z3758,Z2144,Z2144⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2238,Z3826,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z736 71),(R Z2641 u123 123),Z3971,(R u71 Z736 71)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R u57 Z2923 57),(R Z4138 u126 126),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u37 Z1880 37),Z3434,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R u71 Z320 71),(R u48 Z2345 48),Z3877,(R u71 Z320 71)⟩,⟨(R u1 Z823 1),(R u124 Z2682 124),Z3998,(R u1 Z823 1)⟩,⟨(R u32 (R u22 Z1514 22) 32),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u32 (R u22 Z1514 22) 32),(R u32 (R u22 Z1514 22) 32)⟩,⟨Z1958,Z3617,Z1958,Z1958⟩⟩,⟨⟨Z455,(R u48 Z2448 48),(R Z3915 u100 100),Z455⟩,⟨Z917,(R u56 (R u22 Z2768 22) 56),Z4084,Z917⟩,⟨(R (R u32 (R Z1632 u24 24) 32) u64 64),Z3211,(R (R u32 (R Z1632 u24 24) 32) u64 64),(R (R u32 (R Z1632 u24 24) 32) u64 64)⟩,⟨(R u57 Z2070 57),Z3707,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z576,(R u121 Z2532 121),(R Z3944 u93 93),Z576⟩,⟨Z999,(R Z2856 u120 120),(R Z4108 u100 100),Z999⟩,⟨(R (R Z1760 u66 66) u100 100),Z3321,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨(R Z2167 u122 122),Z3762,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2194,Z3780,(R u65 Z33 65)⟩,⟨(R Z597 u92 92),Z2565,Z3951,(R Z597 u92 92)⟩,⟨(R u22 Z1028 22),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z4115,(R u22 Z1028 22)⟩,⟨(R (R Z1813 u100 100) u107 107),Z3333,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩⟩,⟨⟨Z158,Z2299,Z3831,Z158⟩,⟨Z758,(R u56 Z2648 56),Z3979,Z758⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R u121 Z2940 121),(R Z4146 u107 107),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩,⟨(R u101 Z1892 101),Z3512,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R u7 Z335 7),Z2382,Z3882,(R u7 Z335 7)⟩,⟨Z864,(R u101 Z2740 101),(R Z4055 u93 93),Z864⟩,⟨Z1553,(R u57 Z3111 57),Z1553,Z1553⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3635,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z493,(R (R u48 Z2461 48) u64 64),Z3922,Z493⟩,⟨(R u91 Z958 91),(R (R (R Z2805 u86 86) u120 120) u126 126),Z4091,(R u91 Z958 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z3236 u64 64),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2126,Z3716,Z2126,Z2126⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2225,Z3787,(R u1 Z42 1)⟩,⟨(R (R (R Z651 u69 69) u73 73) u93 93),(R Z2588 u122 122),(R Z3958 u126 126),(R (R (R Z651 u69 69) u73 73) u93 93)⟩,⟨(R (R u22 Z1097 22) u24 24),(R u57 Z2915 57),Z4123,(R (R u22 Z1097 22) u24 24)⟩,⟨Z1831,Z3372,Z1831,Z1831⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u48 Z2333 48),Z3861,(R (R Z190 u66 66) u100 100)⟩,⟨(R u48 Z771 48),(R u56 Z2654 56),Z3988,(R u48 Z771 48)⟩,⟨Z1461,(R u57 Z2952 57),(R Z4160 u126 126),Z1461⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3531,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R u71 Z366 71),(R u48 Z2388 48),Z3896,(R u71 Z366 71)⟩,⟨(R u22 Z877 22),(R u56 Z2755 56),(R Z4060 u93 93),(R u22 Z877 22)⟩,⟨(R u32 Z1562 32),(R u121 Z3143 121),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u56 (R u48 Z2025 48) 56),Z3654,(R u56 (R u48 Z2025 48) 56),(R u56 (R u48 Z2025 48) 56)⟩⟩,⟨⟨(R (R Z541 u73 73) u107 107),(R u57 Z2497 57),Z3928,(R (R Z541 u73 73) u107 107)⟩,⟨(R Z991 u24 24),(R u56 Z2811 56),(R Z4099 u126 126),(R Z991 u24 24)⟩,⟨Z1723,(R Z3260 u123 123),Z1723,Z1723⟩,⟨Z2140,Z3722,Z2140,Z2140⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2232,Z3820,(R u7 (R u1 Z101 1) 7)⟩,⟨Z700,Z2615,Z3967,Z700⟩,⟨(R u7 Z1149 7),(R u57 Z2919 57),(R Z4132 u107 107),(R u7 Z1149 7)⟩,⟨Z1844,Z3385,Z1844,Z1844⟩⟩,⟨⟨(R u7 Z315 7),(R u48 Z2342 48),Z3874,(R u7 Z315 7)⟩,⟨(R u48 (R u32 Z778 32) 48),Z2663,Z3993,(R u48 (R u32 Z778 32) 48)⟩,⟨(R u32 Z1504 32),(R u57 Z3013 57),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u101 Z1936 101),Z3614,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨Z441,Z2401,(R Z3907 u93 93),Z441⟩,⟨(R u90 Z899 90),(R u56 Z2765 56),(R Z4080 u100 100),(R u90 Z899 90)⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),(R Z3182 u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,⟨(R u56 (R u48 Z2031 48) 56),Z3663,(R u56 (R u48 Z2031 48) 56),(R u56 (R u48 Z2031 48) 56)⟩⟩,⟨⟨Z570,(R u121 Z2519 121),Z3938,Z570⟩,⟨(R Z995 u24 24),Z2824,(R Z4104 u100 100),(R Z995 u24 24)⟩,⟨Z1734,Z3317,Z1734,Z1734⟩,⟨Z2145,Z3759,Z2145,Z2145⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u48 Z2241 48),Z3827,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z739 71),(R Z2644 u123 123),(R Z3972 u107 107),(R u71 Z739 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u57 Z2924 57),Z4139,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3436,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u71 Z330 71),Z2348,Z3878,(R u71 Z330 71)⟩,⟨(R u65 Z840 65),(R u124 Z2688 124),(R Z4051 u93 93),(R u65 Z840 65)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3618,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R u90 Z478 90),(R (R u48 Z2456 48) u64 64),(R Z3916 u100 100),(R u90 Z478 90)⟩,⟨Z921,Z2770,Z4085,Z921⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z3232 u64 64),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2074 57),Z3708,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨Z581,Z2541,Z3947,Z581⟩,⟨Z1000,(R u56 Z2862 56),(R Z4109 u100 100),Z1000⟩,⟨(R (R Z1761 u66 66) u100 100),Z3322,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R Z2168 u122 122),Z3763,(R Z2168 u122 122),(R Z2168 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z2195,Z3782,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,⟨(R Z598 u92 92),Z2566,(R Z3952 u107 107),(R Z598 u92 92)⟩,⟨(R u22 Z1032 22),(R (R u56 (R Z2884 u24 24) 56) u64 64),(R Z4116 u107 107),(R u22 Z1032 22)⟩,⟨(R Z1814 u100 100),Z3335,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z159,Z2329,Z3832,Z159⟩,⟨Z759,Z2650,(R Z3983 u93 93),Z759⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u121 Z2942 121),Z4153,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩,⟨(R u101 Z1895 101),Z3515,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u7 Z343 7),(R u48 Z2383 48),Z3883,(R u7 Z343 7)⟩,⟨(R u22 Z865 22),Z2748,(R Z4056 u93 93),(R u22 Z865 22)⟩,⟨(R u32 Z1555 32),(R u57 Z3112 57),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3645,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨Z500,Z2488,(R Z3923 u107 107),Z500⟩,⟨(R u91 Z961 91),Z2806,Z4092,(R u91 Z961 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3239,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2135,Z3718,Z2135,Z2135⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2227,Z3789,(R u1 Z44 1)⟩,⟨Z652,(R Z2589 u122 122),Z3959,Z652⟩,⟨(R (R u22 Z1098 22) u24 24),(R u57 Z2916 57),(R Z4128 u126 126),(R (R u22 Z1098 22) u24 24)⟩,⟨Z1834,Z3375,Z1834,Z1834⟩⟩,⟨⟨(R u22 Z261 22),Z2335,Z3866,(R u22 Z261 22)⟩,⟨(R u48 (R u32 Z774 32) 48),Z2657,Z3989,(R u48 (R u32 Z774 32) 48)⟩,⟨Z1470,(R u57 Z2954 57),Z4161,Z1470⟩,⟨Z1905,Z3534,Z1905,Z1905⟩⟩,⟨⟨Z386,(R u48 Z2389 48),Z3898,Z386⟩,⟨Z880,(R u56 (R u22 Z2757 22) 56),(R (R Z4063 u93 93) u126 126),Z880⟩,⟨(R u91 Z1597 91),(R Z3179 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 (R u48 Z2028 48) 56),Z3656,(R u56 (R u48 Z2028 48) 56),(R u56 (R u48 Z2028 48) 56)⟩⟩,⟨⟨Z546,(R u57 Z2499 57),Z3930,Z546⟩,⟨(R Z992 u24 24),(R u56 Z2813 56),(R Z4100 u126 126),(R Z992 u24 24)⟩,⟨Z1726,(R Z3262 u123 123),Z1726,Z1726⟩,⟨Z2141,Z3739,Z2141,Z2141⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u48 Z2234 48),Z3821,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z720 7),Z2616,(R Z3968 u100 100),(R u7 Z720 7)⟩,⟨(R u71 Z1172 71),(R u57 Z2920 57),Z4134,(R u71 Z1172 71)⟩,⟨(R u37 Z1873 37),Z3390,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u7 Z316 7),(R u48 Z2343 48),Z3875,(R u7 Z316 7)⟩,⟨Z785,(R u56 Z2666 56),Z3994,Z785⟩,⟨(R u22 Z1509 22),(R u124 Z3095 124),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u101 Z1937 101),Z3615,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z444,(R u48 Z2437 48),(R Z3908 u93 93),Z444⟩,⟨(R u90 Z905 90),(R u56 (R u22 Z2766 22) 56),Z4082,(R u90 Z905 90)⟩,⟨(R (R u32 Z1629 32) u64 64),Z3183,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2064,Z3665,Z2064,Z2064⟩⟩,⟨⟨Z571,(R u121 Z2523 121),Z3939,Z571⟩,⟨(R Z996 u24 24),Z2832,(R Z4105 u100 100),(R Z996 u24 24)⟩,⟨Z1737,Z3318,Z1737,Z1737⟩,⟨Z2158,Z3760,Z2158,Z2158⟩⟩⟩,⟨⟨⟨Z141,(R u124 Z2265 124),Z3828,Z141⟩,⟨(R u71 Z742 71),(R Z2645 u123 123),Z3974,(R u71 Z742 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u57 Z2926 57),(R Z4141 u107 107),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨(R u101 Z1889 101),Z3439,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u71 Z332 71),Z2362,Z3879,(R u71 Z332 71)⟩,⟨(R u65 Z843 65),(R (R Z2696 u100 100) u120 120),(R Z4052 u93 93),(R u65 Z843 65)⟩,⟨(R u32 Z1516 32),Z3105,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3619,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨Z479,(R (R u48 Z2458 48) u64 64),Z3919,Z479⟩,⟨(R u91 Z945 91),(R u22 Z2771 22),Z4086,(R u91 Z945 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z3233 u64 64),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u57 Z2076 57),Z3710,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨(R Z593 u92 92),Z2562,(R Z3948 u100 100),(R Z593 u92 92)⟩,⟨(R Z1018 u92 92),(R u56 Z2871 56),(R (R Z4112 u100 100) u126 126),(R Z1018 u92 92)⟩,⟨Z1765,Z3327,Z1765,Z1765⟩,⟨(R Z2169 u122 122),Z3764,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2487485 ok2487485)
