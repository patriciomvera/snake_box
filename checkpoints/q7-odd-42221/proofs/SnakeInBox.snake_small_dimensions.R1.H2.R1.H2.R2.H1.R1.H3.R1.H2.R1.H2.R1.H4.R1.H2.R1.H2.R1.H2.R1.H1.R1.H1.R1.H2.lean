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
private def s2486737 : Store4 := (node (node (node (node (node (lf 1335429) (lf 8389501035) (lf 1335429) (lf 1335429)) (node (lf 20133003276) (lf 16980599003) (lf 20133003276) (lf 20133003276)) (node (lf 1794253) (lf 3514795) (lf 1794253) (lf 1794253)) (lf 14832853205)) (node (node (lf 11879587985) (lf 16040943791) (lf 11879587985) (lf 11879587985)) (node (lf 2523252) (lf 15973728446) (lf 2523252) (lf 2523252)) (node (lf 14027399313) (lf 3391869) (lf 14027399313) (lf 14027399313)) (lf 122060556402896)) (node (node (lf 101715631349897) (lf 811091) (lf 101715631349897) (lf 101715631349897)) (node (lf 2064573) (lf 3490073) (lf 2064573) (lf 2064573)) (lf 9003002018649834406084) (lf 13134604255219359170628)) (node (node (lf 270361) (lf 8389566549) (lf 270361) (lf 270361)) (node (lf 125908377247941) (lf 3408193) (lf 125908377247941) (lf 125908377247941)) (lf 48933972287513) (lf 7047274597))) (node (node (node (lf 11074084997) (lf 16980484331) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 16846119099) (lf 11745452199) (lf 11745452199)) (node (lf 1679437) (lf 3457381) (lf 1679437) (lf 1679437)) (lf 16980353237)) (node (node (lf 117108257235091) (lf 130857723297968) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465954128038) (lf 3449251) (lf 104465954128038) (lf 104465954128038)) (node (lf 5704933395) (lf 3383707) (lf 5704933395) (lf 5704933395)) (lf 120960776274080)) (node (node (lf 119857371898002) (lf 2056437) (lf 119857371898002) (lf 119857371898002)) (node (lf 1432179320012783646) (lf 3408169) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 9003002018649834291348) (lf 9003074085041039229124)) (node (node (lf 11476967587) (lf 958549) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 3244363) (lf 56630687899719) (lf 56630687899719)) (lf 14564368585) (lf 128108608659657))) (node (node (node (lf 83572548509828) (lf 16980484301) (lf 83572548509828) (lf 83572548509828)) (node (lf 483379) (lf 1139548161054703836) (lf 483379) (lf 483379)) (node (lf 14832771277) (lf 3408231) (lf 14832771277) (lf 14832771277)) (lf 14967070935)) (node (node (lf 1252047977422446610) (lf 974965) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 67624193450027) (lf 3211535) (lf 67624193450027) (lf 67624193450027)) (node (lf 14698602707) (lf 1638472) (lf 14698602707) (lf 14698602707)) (lf 15504023779)) (node (node (lf 4228128799) (lf 2056419) (lf 4228128799) (lf 4228128799)) (node (lf 8657559585) (lf 3391797) (lf 8657559585) (lf 8657559585)) (lf 999917878962176198) (lf 108203214782563847118798918)) (node (node (lf 15503515811) (lf 7986798679) (lf 15503515811) (lf 15503515811)) (node (lf 15436792007) (lf 3424597) (lf 15436792007) (lf 15436792007)) (lf 14967087323) (lf 16040960235))) (node (node (node (lf 1187857) (lf 1958123) (lf 1187857) (lf 1187857)) (node (lf 2523186) (lf 1139544861982818492) (lf 2523186) (lf 2523186)) (node (lf 14027432137) (lf 3359091) (lf 14027432137) (lf 14027432137)) (lf 14967070935)) (node (node (lf 1253401) (lf 974931) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 3227927) (lf 105016045559963) (lf 105016045559963)) (node (lf 12544308436063486623812) (lf 1884262) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 15772442787)) (node (node (lf 12819112095) (lf 1859763) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 3522869) (lf 55531042054213) (lf 55531042054213)) (lf 1777753) (lf 1071984270166999206)) (node (node (lf 19865075720) (lf 8255266875) (lf 19865075720) (lf 19865075720)) (node (lf 7969930299079227113608) (lf 3359063) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9224371956933029675162) (lf 16846250155)))) (node (node (node (node (lf 1335443) (lf 8389501029) (lf 1335443) (lf 1335443)) (node (lf 20133543948) (lf 2056427) (lf 20133543948) (lf 20133543948)) (node (lf 1925325) (lf 3375461) (lf 1925325) (lf 1925325)) (lf 16980353243)) (node (node (lf 14027071633) (lf 16040911023) (lf 14027071633) (lf 14027071633)) (node (lf 12819259559) (lf 137454927200446) (lf 12819259559) (lf 12819259559)) (node (lf 1712273) (lf 3416479) (lf 1712273) (lf 1712273)) (lf 122060556402848)) (node (node (lf 1269787) (lf 811059) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 3375389) (lf 1564735) (lf 1564735)) (lf 8117540287063797563540) (lf 13134604257418382426180)) (node (node (lf 10805829785) (lf 1024117) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182341) (lf 3440961) (lf 125908377182341) (lf 125908377182341)) (lf 14564384981) (lf 7047274569))) (node (node (node (lf 1122313) (lf 139104127639781) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 2072701) (lf 12819226795) (lf 12819226795)) (node (lf 6241755205) (lf 3506533) (lf 6241755205) (lf 6241755205)) (lf 16980353229)) (node (node (lf 117108257235077) (lf 130857723101360) (lf 117108257235077) (lf 117108257235077)) (node (lf 104465954128022) (lf 3482023) (lf 104465954128022) (lf 104465954128022)) (node (lf 14430150867) (lf 3211649) (lf 14430150867) (lf 14430150867)) (lf 1859683)) (node (node (lf 2214813709) (lf 2007267) (lf 2214813709) (lf 2214813709)) (node (lf 1564859) (lf 3457321) (lf 1564859) (lf 1564859)) (lf 1761367) (lf 9003056068993060733092)) (node (node (lf 11476983971) (lf 16980549861) (lf 11476983971) (lf 11476983971)) (node (lf 127008023060679) (lf 3342667) (lf 127008023060679) (lf 127008023060679)) (lf 14564368537) (lf 15638257865))) (node (node (node (lf 148437157003280) (lf 139104127590605) (lf 148437157003280) (lf 148437157003280)) (node (lf 1532083) (lf 1139548161054703804) (lf 1532083) (lf 1532083)) (node (lf 14832738501) (lf 3539303) (lf 14832738501) (lf 14832738501)) (lf 1827035)) (node (node (lf 10268893331) (lf 958515) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909034) (lf 3244303) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 981902380739747986) (lf 1736788) (lf 981902380739747986) (lf 981902380739747986)) (lf 15772459235)) (node (node (lf 4228112407) (lf 2056403) (lf 4228112407) (lf 4228112407)) (node (lf 21475344416) (lf 3424565) (lf 21475344416) (lf 21475344416)) (lf 999917878962176150) (lf 108203214782563847118798886)) (node (node (lf 15503581351) (lf 2056315) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 3473749) (lf 1646665) (lf 1646665)) (lf 16846135515) (lf 15906726115))) (node (node (node (lf 1140957193) (lf 1958119) (lf 1140957193) (lf 1140957193)) (node (lf 20670480434) (lf 16779165918) (lf 20670480434) (lf 20670480434)) (node (lf 1712333) (lf 3252619) (lf 1712333) (lf 1712333)) (lf 14967038111)) (node (node (lf 1261056276323049494) (lf 974899) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 9224227824150620029098) (lf 3375385) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12544308438262509879364) (lf 2064508) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1053968771944571042)) (node (node (lf 14966595743) (lf 1126034062429536434) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 3359035) (lf 55531042086981) (lf 55531042086981)) (lf 48934106603593) (lf 1071983720075411622)) (node (node (lf 58827831894059) (lf 8255135803) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262142083443769480) (lf 3408215) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1810525) (lf 9224444023324234498218)))) (node (node (node (node (lf 10872832132) (lf 8389501005) (lf 10872832132) (lf 10872832132)) (node (lf 12819243183) (lf 2056411) (lf 12819243183) (lf 12819243183)) (node (lf 1925339) (lf 3391845) (lf 1925339) (lf 1925339)) (lf 139103053766869)) (node (node (lf 14027202705) (lf 16040960233) (lf 14027202705) (lf 14027202705)) (node (lf 12819259543) (lf 25770860668) (lf 12819259543) (lf 12819259543)) (node (lf 5839167571) (lf 3441021) (lf 5839167571) (lf 5839167571)) (lf 122060556337312)) (node (node (lf 3959676955) (lf 679987) (lf 3959676955) (lf 3959676955)) (node (lf 4228341807) (lf 3391773) (lf 4228341807) (lf 4228341807)) (lf 9003002018649834406036) (lf 13134604257418583777348)) (node (node (lf 10805780625) (lf 7852564565) (lf 10805780625) (lf 10805780625)) (node (lf 1026937276964839556) (lf 3522881) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 14564384969) (lf 7047258185))) (node (node (node (lf 4899151881) (lf 16980484325) (lf 4899151881) (lf 4899151881)) (node (lf 16040583343) (lf 14020102025499227619420) (lf 16040583343) (lf 16040583343)) (node (lf 7315496973) (lf 3539301) (lf 7315496973) (lf 7315496973)) (lf 1826911)) (node (node (lf 83572884127876) (lf 130857454665904) (lf 83572884127876) (lf 83572884127876)) (node (lf 104465551376534) (lf 3514795) (lf 104465551376534) (lf 104465551376534)) (node (lf 14698586323) (lf 1245208) (lf 14698586323) (lf 14698586323)) (lf 6913040483)) (node (node (lf 156136825421850) (lf 2007251) (lf 156136825421850) (lf 156136825421850)) (node (lf 1564847) (lf 3457325) (lf 1564847) (lf 1564847)) (lf 103367511432038939215151174) (lf 9003074083391570215076)) (node (node (lf 8338730055520019054755) (lf 16980549845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14362935495) (lf 3375445) (lf 14362935495) (lf 14362935495)) (lf 14564270233) (lf 15638241481))) (node (node (node (lf 1433759) (lf 1957999) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 1139548161054572732) (lf 1466531) (lf 1466531)) (node (lf 15906480325) (lf 3285391) (lf 15906480325) (lf 15906480325)) (lf 1827031)) (node (node (lf 14429659287) (lf 1007735) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957909018) (lf 3260687) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1744981) (lf 1753174) (lf 1744981) (lf 1744981)) (lf 15369789603)) (node (node (lf 6375858207) (lf 2056371) (lf 6375858207) (lf 6375858207)) (node (lf 175930450886688) (lf 3473717) (lf 175930450886688) (lf 175930450886688)) (lf 999917878962077846) (lf 108203214755541699262988326)) (node (node (lf 126455515504802) (lf 8389615723) (lf 126455515504802) (lf 126455515504802)) (node (lf 128106595147913) (lf 3490133) (lf 128106595147913) (lf 128106595147913)) (lf 14698569883) (lf 16040943843))) (node (node (node (lf 10805715081) (lf 1958063) (lf 10805715081) (lf 10805715081)) (node (lf 20670480434) (lf 16779165886) (lf 20670480434) (lf 20670480434)) (node (lf 14027432081) (lf 3449251) (lf 14027432081) (lf 14027432081)) (lf 14967087321)) (node (node (lf 1261056276323049480) (lf 1007699) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 9224227824150620029082) (lf 3408153) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 121510330785989) (lf 1876069)) (node (node (lf 1318945) (lf 2007157) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 3277119) (lf 125907840344261) (lf 125907840344261)) (lf 48934106603545) (lf 1908841)) (node (node (lf 129204361715875) (lf 2072827) (lf 129204361715875) (lf 129204361715875)) (node (lf 8560262142083443753096) (lf 3359067) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68725718605909) (lf 1941613)))) (node (node (node (node (lf 10000343173) (lf 15906726117) (lf 10000343173) (lf 10000343173)) (node (lf 16040468655) (lf 2056379) (lf 16040468655) (lf 16040468655)) (node (lf 15705260236) (lf 3424613) (lf 15705260236) (lf 15705260236)) (lf 14832804045)) (node (node (lf 10134659219) (lf 130857723298000) (lf 10134659219) (lf 10134659219)) (node (lf 12819161239) (lf 3350935) (lf 12819161239) (lf 12819161239)) (node (lf 6107603027) (lf 3539325) (lf 6107603027) (lf 6107603027)) (lf 122060287901856)) (node (node (lf 6107389979) (lf 111830139851395718072385586) (lf 6107389979) (lf 6107389979)) (node (lf 4228341791) (lf 3375401) (lf 4228341791) (lf 4228341791)) (lf 9002984002601856041108) (lf 130307497681093)) (node (node (lf 88521290481808) (lf 958565) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 3195211) (lf 1630279) (lf 1630279)) (lf 14564384921) (lf 15638257893))) (node (node (node (lf 110511187435657) (lf 15906676941) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879694480) (lf 14020088513050675347548) (lf 11879694480) (lf 11879694480)) (node (lf 14027432133) (lf 3359079) (lf 14027432133) (lf 14027432133)) (lf 192420910907422)) (node (node (lf 1237015) (lf 129757943038128) (lf 1237015) (lf 1237015)) (node (lf 1515672) (lf 3547567) (lf 1515672) (lf 1515672)) (node (lf 14295916691) (lf 1523770) (lf 14295916691) (lf 14295916691)) (lf 7181492323)) (node (node (lf 156136825421836) (lf 2007219) (lf 156136825421836) (lf 156136825421836)) (node (lf 1564831) (lf 3375413) (lf 1564831) (lf 1564831)) (lf 103367511432038939215151126) (lf 1892455)) (node (node (lf 1368103) (lf 16443547861) (lf 1368103) (lf 1368103)) (node (lf 15436677319) (lf 3391829) (lf 15436677319) (lf 15436677319)) (lf 104576584825608357357961242) (lf 128108541542600))) (node (node (node (lf 11678236816) (lf 16040943847) (lf 11678236816) (lf 11678236816)) (node (lf 1466515) (lf 1139548160517701820) (lf 1466515) (lf 1466515)) (node (lf 15906611405) (lf 3482023) (lf 15906611405) (lf 15906611405)) (lf 1826975)) (node (node (lf 14429708439) (lf 974947) (lf 14429708439) (lf 14429708439)) (node (lf 105016045559979) (lf 3326223) (lf 105016045559979) (lf 105016045559979)) (node (lf 12544308438262711230546) (lf 1867876) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 15504007331)) (node (node (lf 10805829783) (lf 1859795) (lf 10805829783) (lf 10805829783)) (node (lf 1613893) (lf 3506485) (lf 1613893) (lf 1613893)) (lf 999917328870719638) (lf 1071984270166999238)) (node (node (lf 19865075750) (lf 8389615675) (lf 19865075750) (lf 19865075750)) (node (lf 8560262142083443769540) (lf 3539285) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846119067) (lf 15772442795))) (node (node (node (lf 11879456905) (lf 16040943847) (lf 11879456905) (lf 11879456905)) (node (lf 20670480434) (lf 16779034814) (lf 20670480434) (lf 20670480434)) (node (lf 1712329) (lf 3219847) (lf 1712329) (lf 1712329)) (lf 14967087313)) (node (node (lf 88520954912905) (lf 1007667) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548474) (lf 3424537) (lf 1548474) (lf 1548474)) (lf 121510330785941) (lf 13134604257418583777378)) (node (node (lf 2214846489) (lf 8389566565) (lf 2214846489) (lf 2214846489)) (node (lf 125908377215173) (lf 3375425) (lf 125908377215173) (lf 125908377215173)) (lf 48934106505241) (lf 57731273498697)) (node (node (lf 102266259726498) (lf 16980599019) (lf 102266259726498) (lf 102266259726498)) (node (lf 181426532859980) (lf 3277151) (lf 181426532859980) (lf 181426532859980)) (lf 8389369941) (lf 68726792478821)))))
set_option maxRecDepth 65536 in
private def p2486737 : Prog := (q (q (q (q (q (q (q (q (w 0xb4219ec0df0281 0xaa4169433f8646 0xd060c482908553 0xd0e0c1818b020d) (w 0x2fa1a2c32305dd 0xabc17243478196 0xc2618b830885cb 0xca4187434985aa)) (q (w 0x692181c303061f 0xc8c190434b8246 0xd36048809c8643 0xc92156c2ad05e9) (w 0x244147809d0552 0x4c15382b685eb 0x91e18c8246854f 0xb5a15bc065002d))) (q (q (w 0xc8c15e4319855a 0xb62168c2d1069f 0xc7c17342af855e 0xac600980ff0562) (w 0x6a216cc31d060d 0x5fc1474307823e 0xd4e092813886a3 0xb32182c3230609)) (q (w 0xaac16a42cd862e 0x21402c80168557 0xc5e10d829c80b3 0xb121aac27d0521) (w 0x9a419942c58646 0xd5e18c81388647 0x2aa1acc281020d 0x94c0a9435b8196)))) (q (q (q (w 0xd7e0ca829e86bb 0xa32173c2e701fd 0x92414c423f847e 0xc741784297852e) (w 0x27412281388533 0x824108835885e3 0xc921acc297052a 0x21c00b4361863a)) (q (w 0x9f418b40878042 0xd8e0158146862f 0xd9610381b30391 0x5421b3c12d0281) (w 0x89a1b4c1910262 0x72a1b5c2190412 0x72e0d880df03d2 0xb720a0c0e10281))) (q (q (w 0x4c06482b5062a 0x7a6131809a8193 0xada16ec32905f1 0xc04160406380c6) (w 0xb0606c8352856f 0x352177c34f05dd 0xba407f40d580c2 0xbe6168803c85d3)) (q (w 0xb2a15fc31d057d 0x91409b42ab8556 0x50c12681488597 0x5260c281788287) (w 0x2720c2c2690271 0x8fa01ec03d05a2 0xbac07f423f8466 0xb4618c813681ff))))) (q (q (q (q (w 0xfc00842eb813a 0x75a01fc01d000e 0xd8414643018436 0x6c418042d385a6) (w 0xb4e169809c8603 0xc7611d823905d5 0x5a1a7c1ed0391 0x41a1a9c0cd019e)) (q (w 0x8b4117811703e2 0xd86092813683e3 0x6540b2835d053d 0x7ac10d822c86db) (w 0xad618a82b4845b 0x8aa169c26305a5 0xa72088c111022e 0x94c0fd43158432))) (q (q (w 0xd40aa436f84ae 0xdce165809c86e3 0x91a1bac255053d 0x5940d042478652) (w 0xde60da806c86ef 0xb6a02cc02100b1 0x2d416782db8652 0xb4e0bf82d2816b)) (q (w 0x72a15ac2b50025 0x98c1a641cb84de 0x526096814886f7 0x4a18ec2310639) (w 0xbf40b740138566 0xc7c173416f8652 0xae618d82b88567 0xcf20a4c2810291)))) (q (q (q (w 0x6cc12d428184de 0x7f40df42e784de 0x276134809c85fb 0xcda094c129026d) (w 0x3640e0431b84d6 0xaee16e82ba863f 0xca60d681e1037d 0xcf6037802f0159)) (q (w 0xc2c15782ad05e1 0xd3a178c1c1061a 0x42c09c40dd81ba 0x834148410b826e) (w 0x6d40e6413984d6 0xc36098825a8617 0x7ac0db807103b1 0x864141829a869f))) (q (q (w 0x11402f804c86fb 0x17e0ae8360808b 0x7421b0c203037d 0x88414e437f842a) (w 0x25404b80048443 0xe0e08f80fc8703 0x27a178c26505e1 0xbc4121824106ae)) (q (w 0x9f409c42f184ca 0xdfe1bf829a86af 0xaee0a782bb0075 0xea1c2c247059d) (w 0xbbe030813705de 0xa4a17dc34505f5 0x9040e1427f84fe 0xe2608980e4870f)))))) (q (q (q (q (q (w 0xbc21bac3750155 0x8f4168438b81b2 0x8f611f828d013a 0xc94157829906e5) (w 0xdd211ec23d064e 0x28202bc05700b6 0xdfa11fc06105f2 0x65414d428d831a)) (q (w 0xb460f383008533 0xc0604d82430381 0xc1a193c26d0681 0x9a4175434182d2) (w 0xc36142830c85d7 0x8461088209020d 0x82e1058213020d 0x24413b80b503d1))) (q (q (w 0x5840f2838a8427 0x64c142829e86e7 0xba403d801286eb 0x1ee08a80e48027) (w 0xa72072c1f504b5 0x7420fac2870196 0x8cc05042e98606 0x4ac19a40998132)) (q (w 0xaac04d42338666 0xbbe0bf82ee8557 0x372181c06b00e9 0x9a41a640dd841e) (w 0xd8612f836086ff 0x8f202bc0cf00ad 0x984177423d84c2 0xca6133832885df)))) (q (q (q (w 0x80c13b826305e9 0xc5614183148717 0x55a14bc209052d 0x7c008438d81de) (w 0xca41a4834c8023 0x536074814c871f 0xc20c2c0d90309 0xaac03c40318572)) (q (w 0xf2155c23b0462 0x7e403642b980c2 0x95c09e81cc80db 0x8ec11882b8839b) (w 0x6160b0818483f3 0x61215cc21b03b1 0x87400b43198632 0xa7c14e819b0723))) (q (q (w 0x2d4197419b86a6 0x30c02180b90136 0x82c1ba81930292 0x8c40c48327052a) (w 0x9ac13e82350476 0xc740bd81388087 0x2d6021833304fa 0x69c1178021011d)) (q (w 0x23408f820d03da 0xcc40ca835f0536 0x5640ae8161066a 0x9f40218333016a) (w 0x5a41b382108087 0x70c0f280d70662 0x7f416a8309037e 0x9b40c483270136))))) (q (q (q (q (w 0x23611b823b0462 0xa6c11381930421 0x7740f083390436 0x7ac113408f84fa) (w 0x6541bb40b58436 0x2d419c8271066a 0x47c04781bf03fa 0x8e411b813702f6)) (q (w 0xb5c15683730662 0xccc04f82d50612 0x10c13e8337011a 0x68204fc23b0462) (w 0xa6c08f82190686 0x5640ae8335032a 0xccc1b98331013e 0x9f40218337011a))) (q (q (w 0x6540b181508087 0x3bc13883350466 0x7e204fc3330672 0x5a406f83830016) (w 0xcc400681f88017 0x2e40f6800a8173 0x5fc18e400b8666 0x10c19d800b0173)) (q (w 0x50c01f80fc8017 0x70c0bd80d70682 0xce405a81fd051e 0x8d411881dd03c2) (w 0xfe08f8169046e 0x4e6199823706c2 0xcc400681e50555 0xb5418483370272)))) (q (q (q (w 0x4e604d82a9064a 0xcec118823b0016 0x10c19d80b90086 0x8b400480108017) (w 0x9c01640098396 0x6540a38153000e 0x3dc00480f10256 0x37c08f81ed01fa)) (q (w 0x29c150400784de 0x8cc0ec819502a6 0x6c410d81e7066a 0x1c198809f02be) (w 0x4e419981590072 0x10c19d823b0462 0x21c11340078016 0x80c19b4009845e))) (q (q (w 0x7f402b800903da 0x6840d3817b051e 0xcc41928195023e 0x5740b082a9066a) (w 0x2c0ac8007013a 0x8ec11880430676 0x1e01c80af046a 0xd6a005c11f0169)) (q (w 0x86c14c40118126 0xb60da825a804f 0x70a021c0e1020d 0x9c419c40578692) (w 0x9f414d409d866a 0x8c40f2831e813f 0x3c00b40a7846e 0x38617380428173))))))) (q (q (q (q (q (q (w 0x83c1038193020d 0x47c03180b5034e 0x764076807302da 0x6c410d81e705a2) (w 0x3de04e8007065a 0x47c04782fd0169 0xb5418480a70662 0x9f404683330136)) (q (w 0x27411b823b0462 0x2a046c0f7066e 0x8dc118803f05fa 0xcc40f28360807f) (w 0xb541848237007e 0x8ec04d82a9064a 0x7f41a8403f8462 0xccc05383310016))) (q (q (w 0xaa41848325007e 0x23419d809b05aa 0x8c404e80f7066e 0x8a201fc2350476) (w 0x69a012c227004a 0x87c0318107023a 0xd7c14d80cd06a6 0x59c0a982530262)) (q (w 0xcb401f8035032a 0x1940d3408d800e 0x94c0cd808f823e 0x6540aa80ef02a6) (w 0xfc046803502ce 0x41a003c007065a 0xa8a01fc20f040e 0xd8a046c2850332)))) (q (q (q (w 0x1d204ec26f01c6 0x1d605680bb0112 0x1d4056806b0175 0x1d6044830280d7) (w 0xcda044c3850699 0x24c03540a7835a 0x6b40f0836080d7 0x2ee133834c815b)) (q (w 0x12044c0910111 0x99416040f78056 0x4e60f18330823b 0x91a0a4c2670389) (w 0x56c0a64155824a 0x84413f414d824a 0xd640c58183020e 0x41c0c582908333))) (q (q (w 0x56c08e41bf8422 0x6ee0f981ba823b 0x5a0e2c0610075 0x9340e641cb806e) (w 0x536138814c839b 0xe3a044c0070111 0x2e407c41d984ce 0x5960b280ee83e7)) (q (w 0x7740f680a703a1 0x754121809a814f 0xb1c164830f067e 0x26e131800700ee) (w 0x38e071802b0285 0x72207bc02901ed 0x80407f41d1841e 0xbe404c40ff840a))))) (q (q (q (q (w 0x49418c837e83ab 0x70e12181c283f3 0x806048838506f5 0xbba102c35f0669) (w 0x65c1c8420b805e 0xe32106c29f053a 0x87e0ca825306da 0x49c19080ff051d)) (q (w 0x9840e282ef057a 0xb6405640ff82fe 0xb0c02640ad864a 0xac4093804702de) (w 0xcdc056828f03fe 0x3fc0b0833101ba 0xa9c17f817f031e 0xbc0e58019056a))) (q (q (w 0x87410d8339043e 0x30c0a581950542 0x9cc124825104c2 0x41c08480c7018a) (w 0xac2023c2850506 0xaea026c1070212 0x8f2028c05100a6 0x30c102815d02fe)) (q (w 0x47417d814c80a7 0x9d40d78200815b 0x404003804d0192 0x154028404d8206) (w 0x46057801080a3 0xa1c197809105a5 0xbaa029c05304e6 0x324026809102fa)))) (q (q (q (w 0x44197404d84c2 0xce4083804d018a 0x83410d82190032 0x14414e83750072) (w 0x57409282bb005e 0x63400380d1040a 0x1360618053053e 0xcbc06880470669)) (q (w 0x11e029804d050e 0xbc02ac0af0155 0xadc023815d0076 0xa1c197837f05ae) (w 0x14c068804d04aa 0xee19d80c30072 0x30c01d827d06bd 0xe40084047866a))) (q (q (w 0xac400d80808023 0x91c13c827b0162 0xd5c19c8337035a 0x24400380c3062e) (w 0xab4166817b0216 0xb5c16a803d05d6 0x3141bf8091059e 0xaec0178011065e)) (q (w 0x9a4061829f031a 0x494028803b04fa 0x184023815d000e 0x6e04882ea8023) (w 0xee10781ed044d 0x71c03d80010375 0x11e0b28152807b 0xbdc026c2e501a5)))))) (q (q (q (q (q (w 0x49c018801280a3 0x7141a281370252 0xb1415f80b3008a 0xb7c17082e305b6) (w 0x9dc0bf82610022 0x18400880d30027 0xcbc0cd80190296 0x42419d835f0196)) (q (w 0x91402881368063 0x98403080110062 0xa3a018c33b02fe 0xb14190804f021a) (w 0x98403082e10026 0x34c009c27702fe 0x52c0308011008b 0x13e19d832f0032))) (q (q (w 0xbbc017804702ad 0x41c098804f048a 0x6541be833b0062 0x66c1af80cb004e) (w 0x29c02683128063 0x44c0f880f901ce 0x11e03080110202 0xcdc188830506c1)) (q (w 0x8bc0ee81ed014e 0xe0a026c1ab0672 0xc340268225007a 0xda40a980e7014a) (w 0x7402381070262 0x69c0d0833100b2 0x48c018815902c2 0x9c0cd82150672)))) (q (q (q (w 0xcec09a835f0532 0x112013c19506fa 0xbbc00b82450032 0xa840178037043a) (w 0x52c0308011043e 0xbe143832f032a 0xb8400983450595 0x4e1a9801901a6)) (q (w 0x9840308011005e 0xcbc0a5833b02fe 0x4c1504019850e 0x18400880190436) (w 0x52c19d817f04c2 0x4e0ca8287065e 0x840888215008d 0x24033833901ea))) (q (q (w 0xcc408b803701d6 0x69c0d0815302a2 0x46c009815902c2 0x9c1298285020e) (w 0x1c0ca837d0072 0xcd4028805e8013 0xcec130817f0012 0xdd2004c0610022)) (q (w 0xd1c14e4013868e 0x4c13e81bf0432 0xa72004c0090332 0x4e00b83530446) (w 0xdfc15482e301a5 0x4403080cb065e 0x66004824906be 0x152013c31b0675))))) (q (q (q (q (w 0x57409280390416 0x5fc00d402f866a 0x57401780cb065e 0x241278335024a) (w 0xcf40e9401b8032 0x93c16e830f029e 0xa7c14e818d042a 0xcac152402f8492)) (q (w 0x9e413d82b301aa 0xbc065832f0112 0xb3c15480db05c6 0x6b40f080a105e2) (w 0x9c003825d0672 0x49400d80110012 0x4600c833502ba 0x8440fc800b0661))) (q (q (w 0x27c0658193065e 0x9c008821b062e 0xcd400d833b0012 0x10c0e840098032) (w 0x2dc045807e8017 0x78417483288023 0x7d200cc007035a 0x22c0fd401b8436)) (q (w 0xa0c110402f853a 0xa0c072829c8063 0xf61038226806f 0x3ba022c1e70671) (w 0x73c0784047839e 0x13e0d88338809b 0xce2028c21b0671 0x76c19c405383ae)))) (q (q (q (w 0x17e0f5833880ab 0xce2030c1cf03dd 0x85c19c407b836e 0x1c603883388103) (w 0xce2039c0730671 0xd3c19c4089845a 0x27e16883388117 0xce203ac1cf00e9)) (q (w 0x73c03540a5816a 0x4e009833880d7 0xce2053c2b90671 0x941a9401b8036) (w 0x14414d4025853a 0x2be0da80048157 0xea052c1190149 0x404005403b8232))) (q (q (w 0x2c613383008017 0xdc2059c1890529 0x6541be40b5832a 0x68c01181a0818b) (w 0x46c0c381a08047 0x5d40bb825a818f 0x34608d81a88193 0x356092815b026d)) (q (w 0xa0201ec0810079 0xbd2040c12d0302 0x6540a840db84ee 0xc6042803081bb) (w 0x89a072c1930155 0x2a2073c1c9021e 0x4c00b825500e6 0xcfc18280b08027)))))))) (q (q (q (q (q (q (q (w 0x2a61a9829e80e7 0xd4a058c26d0165 0x2ce0b3835f0046 0x3760b1812b01b9) (w 0x6a2075c0f70665 0x59c05a40ef8246 0x3c60b58142816b 0x17c02ac0ed00a9)) (q (w 0x5e207ac0a700a2 0x1b412d40c98192 0x254016406d8372 0x3be0778016805b) (w 0x8640fd80b70539 0x2060b48080816f 0x1ec038808b00a9 0x96028802480ab))) (q (q (w 0x53203dc0850539 0x3a416e830f051a 0x18c0d3408584e2 0x3fe08f81a08117) (w 0x22a059c1950165 0x3c07e408b823e 0x654055400f8242 0x4060ca82a08157)) (q (w 0x342073c20f01cd 0x7b4117410980c6 0x4cc036410b823e 0x43612f81c080db) (w 0x1e4164833f0131 0x3ec026808880f3 0xcba087c01d0042 0x432088c1fd03b2)))) (q (q (q (w 0x70c0f4410d8692 0xbdc17982af0612 0x15c0f441198406 0x4640c282450482) (w 0x15e10180d904c2 0xba044c11f0111 0x48c1aa80170496 0x65c104827d033e)) (q (w 0x92c05b80be805f 0x82413e829706aa 0x4860fa807e816f 0x18407c83890002) (w 0xdac19380c5009a 0x9f40188017003e 0x824017822b032e 0x9ac05b819d0432))) (q (q (w 0x3d403881208003 0x254034806c802f 0x414980110006 0x41414e801700ea) (w 0x9f40188327018a 0x864104802f0456 0xd1c149400183ee 0xdbc1258259006e)) (q (w 0x82410c800103f6 0x9f410c829b04fa 0xccc05f80b08003 0x692001c0cb04fa) (w 0x2419680650686 0xa7c1a980010006 0x48c054400384fa 0xcc2001c27d0006))))) (q (q (q (q (w 0xc0b6818d015a 0x9c13e83270666 0xc0ce83550516 0x460018195066a) (w 0x36403b80730591 0x5b419383330662 0x92c07a806f004e 0xd54008802503ba)) (q (w 0xc0ca827d033a 0x2419940118516 0xc9c0088017865a 0xc0c9821104fa) (w 0x4601180a88007 0x84400fc1930306 0x7a011c00304fa 0x8aa00fc00304fa))) (q (q (w 0x41a012c21d00f6 0x5a000c01f0002 0x46c068802500c6 0x8c19380010316) (w 0x422000c27d0006 0xa14072400382d6 0x6b40aa8334802f 0x24414280170166)) (q (w 0x419d825f04ee 0x1e1b9832d000e 0x77c0d680850669 0xcbc14480170166) (w 0x1e1b9832d000e 0xb5409d8309070d 0x97c10180990232 0x419d800702f6)))) (q (q (q (w 0x54a003c33101b2 0x4c40c88167006a 0x7c02b832c803f 0x419d811d066a) (w 0x1e00382ed0662 0x6040c982850021 0x1741a580a88023 0xcb40af800d03aa)) (q (w 0xcd40c08193050a 0x1c199804701ba 0x4200bc0170662 0x1c199801702d6) (w 0x5b404780a8800f 0x3fa008c193050a 0x24199818102d2 0x64c0038011065a))) (q (q (w 0x28406b810c800f 0x7740d6804d01f2 0x84087801d0112 0x6840ca805b00ce) (w 0x97c08f81690682 0x2419980010676 0x57c11f4011865a 0x97c0ca8017866a)) (q (w 0xcb400680010676 0x41a00ec0110662 0x5c0628163018e 0x44198800d003a) (w 0x1c000833b04be 0x4619680090666 0x8640fa838b065d 0x440bd8187020e)))))) (q (q (q (q (q (w 0xcec19680090666 0x34a008c0070002 0xb3417180830096 0x2ec10982d50552) (w 0xc5419782030186 0x864000833b03ea 0xcbc10181d8802f 0x76000833b03ea)) (q (w 0x3440cb811303e5 0x7410e80630116 0x41c08d801102da 0x760268007002e) (w 0x6607482030031 0x8540fa8111044d 0x7419880610032 0xcd4000833b037a))) (q (q (w 0x1c00b81070236 0xccc07580f08033 0xa3c06b80d902f6 0x760f2825f0292) (w 0x7e0cb80cf0541 0x29419882030039 0x4a010c0010676 0x3f400780590082)) (q (w 0x5b402f808901a2 0x45c08a801d0662 0xc9400f802103fa 0x2ec16a82a90612) (w 0x6c02a832f04ee 0x41c08d801900a2 0x1c000833b002e 0x164080400f8022)))) (q (q (q (w 0x18c08b821d0456 0x41c08d81a70342 0x3c0628167032a 0x502003c0070022) (w 0xcd2007c26f030e 0xcc402380d5016a 0x5ac0c081448027 0x95c0074017825a)) (q (w 0x7b41b281070016 0x9bc040816901be 0x9bc081800a8033 0xc34051808c8017) (w 0x6c06281068037 0x14404f800b01da 0x77409c804f014e 0xd72005c01904de))) (q (q (w 0x2ac0ca803502ce 0x5fc06a8013066a 0x2419680010676 0xcbc1a682d7055a) (w 0x1e2009c0f304d2 0x640058331001a 0xccc01c8011066e 0x5ec06d40098012)) (q (w 0x11401e400b84c6 0x460b6808a801b 0xa1400dc283020d 0x740728106803b) (w 0x32c005832e803f 0x419d81fd053e 0xcda005c17302e2 0x8601f8007800e))))) (q (q (q (q (w 0x33414e400b8016 0x14c14c80ec8047 0x9e10c81fa804b 0xcb2017c1970021) (w 0x33415040098012 0xd610e80228063 0xba01bc16d060d 0x8740184015802a)) (q (w 0x61c0a140118022 0xccc0098330805f 0x60409680c88027 0x1c13782850326) (w 0xe613780068063 0x1a01ec1b3000d 0x10c003403f83da 0x10e0e680068083))) (q (q (w 0x1a025c09d000d 0xc2c003405381c6 0xee01d800680ab 0x1a02bc0e1000d) (w 0x114003405986f2 0x13e0278006808b 0x1a006c00d000d 0xb4003405b81ce)) (q (w 0x1760858006805b 0x1a00cc019000d 0x2bc003400f801e 0x13c0288024800f) (w 0x14402d801c804b 0x960128249009e 0x47c01d800d003d 0x360288045004a)))) (q (q (q (w 0x51a00fc06900fd 0x6c016402580ae 0x5ac00780390062 0x74012401b8012) (w 0x65c077400f801e 0x1f409e837d00c6 0x15402c801b0082 0xe41c08005000e)) (q (w 0x16004802102d6 0x14025804300a5 0x16004802102d6 0x5ac0838041005d) (w 0x760048039002e 0x7d40fd8023003d 0x7401e82190506 0x2401c80170042))) (q (q (w 0x4bc04b800e803b 0x26c037801d000a 0x37419a80e903c6 0x5ac00c80470662) (w 0x240068039002e 0xd4001400f8676 0x140348027020e 0xc4129813f0042)) (q (w 0x26c03783810036 0x37419a80e903c6 0xcec00c80470662 0xac014800701ee) (w 0x40068009001e 0x160bf83330007 0xc8a003c0330011 0x1ac006400f8006))))))) (q (q (q (w 0x6605c8008802f 0x22006c04d0019 0x44004401b82da 0xe00180128023) (w 0x22009c0370011 0x8741134009802a 0x2407d800b0032 0xfc08f801b0026)) (q (w 0x65c00380488017 0xa7c00b80bd0326 0x30414380cb0126 0x21c00540078002) (w 0x65402e8227001a 0x47c004801103fa 0xcbc00180db007e 0x419d8005000e))) (w 0x1e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2486737 : (runProg 5 (evenMask 217) (s2486737,get4 s2486737 0) p2486737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h10 h14 h20 h22 h26 h32 h48 h56 h60 h63 h90 h91 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u18 := (R u26 (R u22 (R u20 Z875 20) 22) 26)
  have u84 := (R u20 Z970 20)
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u32 (R u26 (R u20 Z1405 20) 26) 32)
  have u30 := (R u32 (R u26 (R u22 Z1511 22) 26) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u112 := (R (R (R Z4150 u48 48) u60 60) u124 124)
  have u120 := (R (R (R Z4162 u56 56) u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u128 := (R u127 (R u120 (R u112 Z3298 112) 120) 127)
  have good : Claims4 f s2486737 := ⟨⟨⟨⟨⟨(R u65 Z22 65),(R u22 Z2762 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),(R u121 Z3137 121),(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1097 u18 18) 22) u24 24) u30 30)⟩,⟨(R u101 Z1891 101),Z3763,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u112 Z2356 112)⟩,⟨⟨(R u71 Z368 71),(R u127 Z2847 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30),(R (R u127 (R Z3262 u123 123) 127) u128 128),(R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30),(R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30)⟩,⟨(R u120 Z2056 120),Z3874,(R u120 Z2056 120),(R u120 Z2056 120)⟩,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z589,(R u57 Z2926 57),Z589,Z589⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),Z3437,(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,Z2164,(R Z2565 u18 18)⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R u57 Z2952 57),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨Z1755,Z3615,Z1755,Z1755⟩,Z2238,(R u20 Z2651 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z2781 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),(R u121 Z3150 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1905,Z3780,Z1905,Z1905⟩,(R u112 Z2367 112)⟩,⟨⟨Z470,(R (R u120 Z2907 120) u128 128),Z470,Z470⟩,⟨(R (R u91 Z1389 91) u123 123),Z3333,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u57 Z2074 57),Z3881,(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R u121 Z2931 121),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R (R Z1579 u27 27) u63 63),Z3509,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,Z2169,Z2588⟩,⟨⟨(R u65 Z843 65),(R u57 (R u26 Z2956 26) 57),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z3665,Z1773,Z1773⟩,(R u112 Z2260 112),Z2676⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R u120 Z2793 120),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z3205 u128 128),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u101 Z1933 101),Z3786,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u112 Z2409 112)⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R u57 Z2914 57),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1462,Z3384,Z1462,Z1462⟩,⟨(R u121 Z2102 121),(R (R Z4111 u60 60) u124 124),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z713 7),(R u121 Z2939 121),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1616 32),Z3564,(R u32 Z1616 32),(R u32 Z1616 32)⟩,(R Z2217 u123 123),Z2615⟩,⟨⟨(R u91 Z958 91),(R u57 Z3013 57),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z3710,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,(R u101 Z2304 101),(R u101 Z2729 101)⟩⟩,⟨⟨⟨Z334,(R u127 (R u120 Z2834 120) 127),Z334,Z334⟩,⟨(R (R (R u26 (R (R Z1309 u10 10) u18 18) 26) u28 28) u30 30),(R Z3210 u128 128),(R (R (R u26 (R (R Z1309 u10 10) u18 18) 26) u28 28) u30 30),(R (R (R u26 (R (R Z1309 u10 10) u18 18) 26) u28 28) u30 30)⟩,⟨(R u120 Z2049 120),Z3833,(R u120 Z2049 120),(R u120 Z2049 120)⟩,(R u127 Z2420 127)⟩,⟨⟨Z546,(R u57 Z2921 57),Z546,Z546⟩,⟨Z1476,Z3425,Z1476,Z1476⟩,⟨(R Z2141 u10 10),(R (R Z4159 u60 60) u124 124),(R Z2141 u10 10),(R Z2141 u10 10)⟩,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z739 71),(R u121 Z2943 121),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,Z3570,Z1726,Z1726⟩,Z2223,(R Z2642 u123 123)⟩,⟨⟨(R (R (R u20 (R Z996 u18 18) 20) u24 24) u28 28),(R u57 Z3123 57),(R (R (R u20 (R Z996 u18 18) 20) u24 24) u28 28),(R (R (R u20 (R Z996 u18 18) 20) u24 24) u28 28)⟩,⟨Z1866,Z3716,Z1866,Z1866⟩,Z2325,(R u101 Z2746 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u22 Z2771 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),(R u127 (R u121 Z3142 121) 127),(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30),(R (R (R u22 (R Z1102 u18 18) 22) u24 24) u30 30)⟩,⟨(R u101 Z1892 101),Z3775,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u112 Z2358 112)⟩,⟨⟨(R u71 Z369 71),(R u127 Z2850 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1378 91),(R u127 (R Z3263 u123 123) 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u120 (R u112 Z2057 112) 120),Z3875,(R u120 (R u112 Z2057 112) 120),(R u120 (R u112 Z2057 112) 120)⟩,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z599,(R u57 Z2927 57),Z599,Z599⟩,⟨Z1553,Z3451,Z1553,Z1553⟩,Z2165,(R Z2566 u18 18)⟩,⟨⟨(R u112 Z791 112),(R u57 (R u26 Z2953 26) 57),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1758,Z3616,Z1758,Z1758⟩,(R u112 Z2250 112),(R u20 Z2657 20)⟩⟩,⟨⟨⟨Z141,Z2784,Z141,Z141⟩,⟨(R u71 Z1169 71),Z3158,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u37 Z1910 37),Z3782,(R u37 Z1910 37),(R u37 Z1910 37)⟩,(R u112 Z2369 112)⟩,⟨⟨Z481,(R (R u120 Z2909 120) u128 128),Z481,Z481⟩,⟨(R (R u91 Z1390 91) u123 123),Z3335,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u121 Z2093 121),Z3888,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2488⟩,⟨⟨(R u14 Z654 14),(R u121 Z2932 121),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u127 (R u91 Z1592 91) 127),Z3512,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,Z2170,Z2591⟩,⟨⟨(R u65 Z849 65),(R u121 Z2977 121),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1799,Z3670,Z1799,Z1799⟩,(R u112 Z2262 112),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2796,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z3206 u128 128),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u101 Z1936 101),Z3792,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u127 (R u112 Z2411 112) 127)⟩,⟨⟨(R u91 Z522 91),(R u57 Z2918 57),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1469 u30 30),Z3385,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2112 u97 97),(R (R Z4137 u60 60) u124 124),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z722 7),(R u121 Z2940 121),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),Z3566,(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u30 30) 32)⟩,(R Z2219 u123 123),Z2616⟩,⟨⟨(R u91 Z961 91),Z3105,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1818,Z3712,Z1818,Z1818⟩,(R u101 Z2310 101),(R u101 Z2732 101)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R u127 (R u120 Z2837 120) 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30),(R (R u127 (R Z3258 u123 123) 127) u128 128),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30)⟩,⟨(R u120 (R u112 Z2051 112) 120),Z3854,(R u120 (R u112 Z2051 112) 120),(R u120 (R u112 Z2051 112) 120)⟩,(R u127 Z2427 127)⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R u57 Z2922 57),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1495,Z3432,Z1495,Z1495⟩,⟨(R Z2142 u10 10),(R (R Z4165 u60 60) u124 124),(R Z2142 u10 10),(R Z2142 u10 10)⟩,(R Z2537 u97 97)⟩,⟨⟨(R u71 Z740 71),(R (R u121 Z2945 121) u123 123),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z3589,Z1729,Z1729⟩,Z2225,(R Z2646 u123 123)⟩,⟨⟨Z1038,(R u57 Z3124 57),Z1038,Z1038⟩,⟨Z1869,Z3718,Z1869,Z1869⟩,Z2329,Z2748⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u22 Z2773 22),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u71 Z1163 71),(R u127 (R u121 Z3143 121) 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u101 Z1901 101),Z3776,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2361⟩,⟨⟨(R u71 Z370 71),(R u120 Z2886 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1379 91),(R (R (R (R Z3285 u48 48) u56 56) u60 60) u63 63),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2067 57),Z3876,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u14 Z602 14),(R u57 Z2928 57),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u32 Z1555 32),Z3452,(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2166,(R Z2567 u18 18)⟩,⟨⟨(R u112 Z802 112),(R u57 Z2954 57),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R Z1763 u97 97),Z3619,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u112 Z2254 112),(R u20 Z2663 20)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R u120 Z2790 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u71 Z1175 71),(R Z3181 u30 30),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u37 Z1915 37),Z3783,(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2382⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R u120 Z2910 120) u128 128),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u91 Z1393 91) u123 123),Z3337,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u121 Z2096 121),(R (R Z3957 u60 60) u124 124),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2490 57)⟩,⟨⟨(R (R u14 (R Z675 u10 10) 14) u30 30),(R u121 Z2933 121),(R (R u14 (R Z675 u10 10) 14) u30 30),(R (R u14 (R Z675 u10 10) 14) u30 30)⟩,⟨(R u127 (R u91 Z1597 91) 127),Z3531,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,Z2191,Z2592⟩,⟨⟨Z859,(R u121 Z2978 121),Z859,Z859⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3707,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,(R u112 Z2267 112),(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z2806,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z3207 u128 128),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u101 Z1937 101),Z3823,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u127 (R u112 Z2414 112) 127)⟩,⟨⟨(R u91 Z529 91),(R u57 Z2919 57),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1470 u30 30),Z3386,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2117,(R (R Z4144 u60 60) u124 124),Z2117,Z2117⟩,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z725 7),(R u121 Z2941 121),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 (R (R Z1629 u28 28) u30 30) 32),Z3568,(R u32 (R (R Z1629 u28 28) u30 30) 32),(R u32 (R (R Z1629 u28 28) u30 30) 32)⟩,(R Z2221 u123 123),Z2618⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R u57 Z3110 57),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1854,Z3713,Z1854,Z1854⟩,(R u101 Z2320 101),(R u101 Z2738 101)⟩⟩,⟨⟨⟨(R u71 Z365 71),(R u127 (R u120 Z2841 120) 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30),(R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30)⟩,⟨(R u112 Z2052 112),Z3861,(R u112 Z2052 112),(R u112 Z2052 112)⟩,(R u112 Z2462 112)⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R u57 Z2924 57),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1496,Z3433,Z1496,Z1496⟩,Z2148,Z2541⟩,⟨⟨Z758,Z2946,Z758,Z758⟩,⟨Z1750,Z3610,Z1750,Z1750⟩,Z2227,Z2647⟩,⟨⟨Z1062,(R u127 (R u121 Z3132 121) 127),Z1062,Z1062⟩,⟨Z1870,Z3733,Z1870,Z1870⟩,Z2335,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u120 Z2780 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1165 71),(R u127 (R u121 Z3144 121) 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3778,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,(R u112 Z2366 112)⟩,⟨⟨(R u65 Z415 65),(R (R u120 Z2906 120) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1384 91),Z3328,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2070 57),Z3879,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u14 Z609 14),(R u57 Z2929 57),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u32 Z1556 32),Z3508,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2167,Z2573⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R u57 (R u26 Z2955 26) 57),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1765,Z3663,Z1765,Z1765⟩,(R u112 Z2256 112),(R u120 Z2674 120)⟩⟩,⟨⟨⟨Z185,(R u120 Z2791 120),Z185,Z185⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z3183 u30 30),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u101 Z1932 101),Z3784,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R (R Z2407 u39 39) u48 48) u63 63)⟩,⟨⟨Z493,(R (R u120 Z2911 120) u128 128),Z493,Z493⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z3339,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u121 Z2100 121),(R (R Z4062 u60 60) u124 124),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2499 57)⟩,⟨⟨(R (R u14 (R Z678 u10 10) 14) u30 30),(R u121 Z2934 121),(R (R u14 (R Z678 u10 10) 14) u30 30),(R (R u14 (R Z678 u10 10) 14) u30 30)⟩,⟨(R u127 (R u91 Z1598 91) 127),Z3563,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,Z2193,Z2594⟩,⟨⟨Z917,(R u121 Z2980 121),Z917,Z917⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z3708,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,Z2299,(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u120 Z2833 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z3208 u128 128),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u101 Z1939 101),Z3830,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u127 (R u112 Z2418 112) 127)⟩,⟨⟨(R u91 Z538 91),(R u57 Z2920 57),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1475,Z3390,Z1475,Z1475⟩,⟨(R Z2140 u10 10),(R (R Z4155 u60 60) u124 124),(R Z2140 u10 10),(R Z2140 u10 10)⟩,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z736 71),(R u121 Z2942 121),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1712,Z3569,Z1712,Z1712⟩,(R Z2222 u123 123),(R Z2641 u123 123)⟩,⟨⟨(R (R (R u20 (R Z992 u18 18) 20) u24 24) u28 28),(R u57 Z3112 57),(R (R (R u20 (R Z992 u18 18) 20) u24 24) u28 28),(R (R (R u20 (R Z992 u18 18) 20) u24 24) u28 28)⟩,⟨Z1865,Z3715,Z1865,Z1865⟩,(R u101 Z2322 101),(R u101 Z2745 101)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R u127 Z2843 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u26 (R (R Z1312 u10 10) u18 18) 26) u28 28),(R (R u127 (R Z3260 u123 123) 127) u128 128),(R (R u26 (R (R Z1312 u10 10) u18 18) 26) u28 28),(R (R u26 (R (R Z1312 u10 10) u18 18) 26) u28 28)⟩,⟨(R u120 (R u112 Z2054 112) 120),Z3868,(R u120 (R u112 Z2054 112) 120),(R u120 (R u112 Z2054 112) 120)⟩,(R u112 Z2463 112)⟩,⟨⟨Z583,(R u57 Z2925 57),Z583,Z583⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),Z3434,(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,Z2150,(R Z2563 u18 18)⟩,⟨⟨(R u14 Z759 14),(R u57 Z2951 57),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1752,Z3614,Z1752,Z1752⟩,Z2232,Z2650⟩,⟨⟨(R (R Z1070 u69 69) u86 86),(R u121 Z3136 121),(R (R Z1070 u69 69) u86 86),(R (R Z1070 u69 69) u86 86)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3754,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,(R u14 Z2348 14),Z2758⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2486737 ok2486737)
