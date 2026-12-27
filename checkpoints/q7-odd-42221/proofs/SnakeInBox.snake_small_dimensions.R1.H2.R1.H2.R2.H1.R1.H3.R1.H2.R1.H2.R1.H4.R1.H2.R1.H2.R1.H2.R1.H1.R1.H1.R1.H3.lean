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
private def s2483649 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4094124061) (lf 123710025212121) (lf 3424633)) (node (lf 1220629) (lf 44535120453701) (lf 893029) (lf 12482797626)) (node (lf 8117414157133615939732) (lf 5839151123) (lf 1711436586065690716) (lf 17047486560)) (node (lf 1892519) (lf 6241869907) (lf 3440943) (lf 1892519))) (node (node (lf 1368199) (lf 1432179320012783646) (lf 15772475619) (lf 10469212167)) (node (lf 954848893111279762) (lf 8560262142083443753096) (lf 140203773452463) (lf 14362001475)) (node (lf 14966841503) (lf 121510599237829) (lf 141304358985919) (lf 14966841503)) (node (lf 128654538793122) (lf 68725987057749) (lf 3490121) (lf 128654538793122))) (node (node (lf 9961593105864873607174) (lf 175925887434784) (lf 1892455) (lf 15436144742)) (node (lf 88520954929301) (lf 1679437) (lf 2023635) (lf 125357748158536)) (node (lf 88521223381137) (lf 9076770979996205891734) (lf 3252619) (lf 88521223381137)) (node (lf 12819226795) (lf 123709890928845) (lf 3244381) (lf 12819226795))) (node (node (lf 14026940553) (lf 97926681079912863791333380) (lf 128108541542600) (lf 126454038577176)) (node (lf 120409073885339) (lf 1695943) (lf 2056315) (lf 2080847)) (node (lf 1017906985415508131) (lf 6510288921) (lf 3293455) (lf 1017906985415508131)) (node (lf 16510337190) (lf 12913153249393756454942) (lf 3539301) (lf 16510337190)))) (node (node (node (lf 1597603) (lf 499741) (lf 141302345474209) (lf 3539321)) (node (lf 46730922074117) (lf 114912455614661) (lf 7315693645) (lf 13893058618)) (node (lf 4228112407) (lf 14698602707) (lf 1711436585126035516) (lf 138553901154406)) (node (lf 15637733541) (lf 16846135515) (lf 3350935) (lf 15637733541))) (node (node (lf 10268844169) (lf 140200551866543) (lf 1876069) (lf 1597575)) (node (lf 10268893331) (lf 876623) (lf 202317522370640) (lf 15301640259)) (node (lf 6509830175) (lf 972894631594852500) (lf 9445881521099734106334) (lf 6509830175)) (node (lf 1351139265865924620) (lf 51132995575837) (lf 3342667) (lf 1351139265865924620))) (node (node (lf 1433759) (lf 811075) (lf 1612349146650951718) (lf 2080903)) (node (lf 88520954912905) (lf 6241755149) (lf 137455464104146) (lf 14227767375)) (node (lf 725166411895472272) (lf 53332287348821) (lf 3416479) (lf 725166411895472272)) (node (lf 16040583343) (lf 123709890863261) (lf 3277151) (lf 16040583343))) (node (node (lf 7674638256168252833928) (lf 954875284611965122) (lf 15906726059) (lf 10469531676)) (node (lf 981886983952629915) (lf 5436448785) (lf 8255135803) (lf 125358553464916)) (node (lf 1315106069256880132) (lf 119311441764505) (lf 3227927) (lf 1315106069256880132)) (node (lf 466969) (lf 140202699612375) (lf 3285391) (lf 466969)))) (node (node (node (lf 4630683653) (lf 12685107357) (lf 9445746396616225063072) (lf 3391869)) (node (lf 10268876947) (lf 119311039013061) (lf 130307833233612) (lf 125356808634426)) (node (lf 10805829783) (lf 48933972369477) (lf 139105067049149) (lf 10805829783)) (node (lf 127554490237064) (lf 14698569883) (lf 3506497) (lf 127554490237064))) (node (node (lf 900803498022609030) (lf 1144019321196232862) (lf 1603340847750348836) (lf 14227767303)) (node (lf 10671546515) (lf 1794253) (lf 24696946768) (lf 16913031292)) (node (lf 6509830173) (lf 12617996333166656897094) (lf 9445881518900173848766) (lf 6509830173)) (node (lf 4228243495) (lf 105181121531399715726917660) (lf 3424597) (lf 4228243495))) (node (node (lf 1187857) (lf 1859779) (lf 8781695141208057757862) (lf 13087473688)) (node (lf 972865490711134344) (lf 13758931085) (lf 16577781975) (lf 15033172047)) (node (lf 2617548835) (lf 6510288983) (lf 3547567) (lf 2617548835)) (node (lf 12684927125) (lf 139103053717661) (lf 3408225) (lf 12684927125))) (node (node (lf 5570256915) (lf 1630279) (lf 15772442795) (lf 13892812828)) (node (lf 85837127663780156267462668) (lf 101553310987325458780586000) (lf 16980598971) (lf 123159664394326)) (node (lf 1876133) (lf 123709622493385) (lf 3391773) (lf 1876133)) (node (lf 105016045559979) (lf 53332689952801) (lf 3457393) (lf 105016045559979)))) (node (node (node (lf 319495) (lf 138551150198940) (lf 6778806307) (lf 3539325)) (node (lf 10537345173) (lf 7969930299079227113608) (lf 7449960495) (lf 1597519)) (node (lf 12819095707) (lf 12544182333624451366932) (lf 1153060609606910140) (lf 12819095707)) (node (lf 3959808043) (lf 68725987057755) (lf 3227973) (lf 3959808043))) (node (node (lf 10470162573) (lf 175926021685304) (lf 130307497435301) (lf 15033171975)) (node (lf 1253401) (lf 1794243) (lf 679987) (lf 13893173320)) (node (lf 87046200935750735069642768) (lf 119311441748167) (lf 17249042656) (lf 87046200935750735069642768)) (node (lf 11879702699) (lf 139103322218715) (lf 3473751) (lf 11879702699))) (node (node (lf 10805715085) (lf 55530236715013) (lf 128108608659657) (lf 116558433779736)) (node (lf 50031738724379) (lf 647239) (lf 3080248) (lf 15435874383)) (node (lf 15235063971) (lf 53332287332377) (lf 3162383) (lf 15235063971)) (node (lf 1343636) (lf 1826911) (lf 3375461) (lf 1343636))) (node (node (lf 10403111059) (lf 7896134315035445444742) (lf 8389501035) (lf 125354795368476)) (node (lf 103914386186381) (lf 1728595) (lf 16846250171) (lf 17047404630)) (node (lf 11745419427) (lf 1008925627905638600) (lf 3211559) (lf 11745419427)) (node (lf 1126003273486385306) (lf 12986944728738600517712) (lf 3424627) (lf 1126003273486385306))))) (node (node (node (node (lf 1335431) (lf 8389107771) (lf 123710025212113) (lf 3449251)) (node (lf 46730922074131) (lf 48933166964805) (lf 8389501005) (lf 13087752250)) (node (lf 8117414155484147122316) (lf 14430150867) (lf 1711436586065690684) (lf 126459138850916)) (node (lf 15503515811) (lf 8255152219) (lf 3359035) (lf 15503515811))) (node (node (lf 1630343) (lf 12819325103) (lf 15504007331) (lf 10470088732)) (node (lf 1237015) (lf 647245) (lf 1076488969238724782) (lf 14362894422)) (node (lf 1318945) (lf 121510330671253) (lf 141304358756543) (lf 1318945)) (node (lf 128655344124075) (lf 53332555767837) (lf 3195211) (lf 128655344124075))) (node (node (lf 1302673) (lf 565315) (lf 1612349146651181126) (lf 16912449543)) (node (lf 84122774184073) (lf 5436448837) (lf 2056419) (lf 126457259802696)) (node (lf 123705863938201) (lf 9076798002144061472918) (lf 3285391) (lf 123705863938201)) (node (lf 16040452267) (lf 139103322218709) (lf 3277149) (lf 16040452267))) (node (node (lf 11879587985) (lf 117111747322053) (lf 1925227) (lf 138548666662936)) (node (lf 120409073868947) (lf 1827023) (lf 8389615723) (lf 2080975)) (node (lf 1351717) (lf 5973286937) (lf 3326223) (lf 1351717)) (node (lf 16510337174) (lf 140202833862875) (lf 3359079) (lf 16510337174)))) (node (node (node (lf 106663500726406) (lf 1024061) (lf 9445746397716005191888) (lf 3187075)) (node (lf 46731190509573) (lf 128106595147973) (lf 139104127639781) (lf 116560715481146)) (node (lf 6375596055) (lf 14430134419) (lf 141304224768237) (lf 17047535718)) (node (lf 15637717129) (lf 14832853147) (lf 3408193) (lf 15637717129))) (node (node (lf 110511187435657) (lf 140200551866527) (lf 1603340847750594628) (lf 13422878792)) (node (lf 118207768879251) (lf 12175328519692063703106) (lf 24696963180) (lf 15302418532)) (node (lf 2214830105) (lf 990909030104334484) (lf 9445881521099734106302) (lf 2214830105)) (node (lf 1351139265865875468) (lf 68725718556701) (lf 3178833) (lf 1351139265865875468))) (node (node (lf 1695903) (lf 1614019) (lf 13208364209366475784230) (lf 85772107743256)) (node (lf 720660063086346376) (lf 14027432133) (lf 17114783975) (lf 14228774996)) (node (lf 1008894837821505680) (lf 48934106603593) (lf 3449251) (lf 1008894837821505680)) (node (lf 11879694480) (lf 139103322218653) (lf 3318163) (lf 11879694480))) (node (node (lf 1204243) (lf 1026932878649893058) (lf 16040943843) (lf 13087506460)) (node (lf 981886983952621714) (lf 6510223433) (lf 17114833147) (lf 126458065109076)) (node (lf 1351843) (lf 123709622509769) (lf 3424537) (lf 1351843)) (node (lf 1531963) (lf 8265145767599913156766) (lf 3375473) (lf 1531963)))) (node (node (node (lf 4630814725) (lf 16980091067) (lf 1859683) (lf 3416479)) (node (lf 117108257235091) (lf 128107132035269) (lf 138554371768524) (lf 138550948364346)) (node (lf 12819112095) (lf 51132995625029) (lf 141304224653501) (lf 12819112095)) (node (lf 127555161342088) (lf 9224371956933029675162) (lf 3522881) (lf 127555161342088))) (node (node (lf 1946263557) (lf 4228358177) (lf 130307497681093) (lf 14228185172)) (node (lf 14429642899) (lf 1925325) (lf 1007715) (lf 2080835)) (node (lf 2214797329) (lf 12617996333166656897046) (lf 9408965512754617893054) (lf 2214797329)) (node (lf 7449468967) (lf 105181121517887267174711324) (lf 3473749) (lf 7449468967))) (node (node (lf 5435957261) (lf 1613893) (lf 9076843046387410583718) (lf 109961363914776)) (node (lf 972865490711117960) (lf 15906611405) (lf 2023655) (lf 15034081376)) (node (lf 6644129827) (lf 5973401673) (lf 3383707) (lf 6644129827)) (node (lf 12617810068) (lf 9298167940976811344076) (lf 3440993) (lf 12617810068))) (node (node (lf 10134659219) (lf 56630687899719) (lf 9224444023324234498218) (lf 116558702215196)) (node (lf 85837127663781805736230924) (lf 123709085556937) (lf 17114816747) (lf 125358687682646)) (node (lf 1368103) (lf 123709622493337) (lf 3522845) (lf 1368103)) (node (lf 138001528627387) (lf 53332555800657) (lf 3482023) (lf 138001528627387)))) (node (node (node (lf 581639) (lf 1564735) (lf 15504023779) (lf 3383707)) (node (lf 117108525703317) (lf 8560226109437932765320) (lf 7449927727) (lf 1695939)) (node (lf 14966579355) (lf 12544200349672429617172) (lf 1153060609606779068) (lf 14966579355)) (node (lf 3959775267) (lf 68725718605909) (lf 3211591) (lf 3959775267))) (node (node (lf 647185) (lf 1441185969646010400) (lf 1062977070778040484) (lf 15033491552)) (node (lf 84628054252200188107210772) (lf 1925315) (lf 1666398938913718322) (lf 116561655005256)) (node (lf 88521357631641) (lf 9076798002144061571270) (lf 3162371) (lf 88521357631641)) (node (lf 12819243183) (lf 123709890977949) (lf 3490135) (lf 12819243183))) (node (node (lf 11879456909) (lf 55531042086981) (lf 15638257893) (lf 117657945423896)) (node (lf 87421711769747) (lf 778319) (lf 25233653816) (lf 15436734566)) (node (lf 11476983971) (lf 5973385289) (lf 3211535) (lf 11476983971)) (node (lf 12617810068) (lf 53332690034775) (lf 3391845) (lf 12617810068))) (node (node (lf 14161207443) (lf 8486430125394151096454) (lf 7315742821) (lf 126454307012636)) (node (lf 121508719730843) (lf 5839167571) (lf 16846119099) (lf 125359358771296)) (node (lf 1368227) (lf 1008925627905540248) (lf 3227943) (lf 1368227)) (node (lf 1126004372998013082) (lf 12986944728738600517664) (lf 3252619) (lf 1126004372998013082))))) (node (node (node (node (lf 1335443) (lf 4094124061) (lf 123710025212065) (lf 3473785)) (node (lf 46731190509587) (lf 12101460473106039095364) (lf 1024109) (lf 109963645616186)) (node (lf 8117414157133615890572) (lf 14698586323) (lf 1711436586065559612) (lf 138553766936676)) (node (lf 11879637157) (lf 6376087579) (lf 3244351) (lf 11879637157))) (node (node (lf 1122313) (lf 12819325087) (lf 15772442787) (lf 12482723847)) (node (lf 10256524826167014998022) (lf 745549) (lf 1144045712696787118) (lf 15033172035)) (node (lf 2214846493) (lf 990910679573217476) (lf 140204578824383) (lf 2214846493)) (node (lf 7315169293) (lf 68725987057693) (lf 3244363) (lf 7315169293))) (node (node (lf 1433745) (lf 581699) (lf 1612349146651181094) (lf 16912539772)) (node (lf 119307280507029) (lf 6241787981) (lf 2056403) (lf 138551887888456)) (node (lf 123705863938193) (lf 9076798001593970114710) (lf 3326211) (lf 123705863938193)) (node (lf 12819226791) (lf 123709890928797) (lf 3211615) (lf 12819226791))) (node (node (lf 14027071633) (lf 125908377215173) (lf 16040960235) (lf 17046896664)) (node (lf 837756402579759250) (lf 1958095) (lf 8389615707) (lf 117661971955796)) (node (lf 6778298403) (lf 123709622509781) (lf 3195157) (lf 6778298403)) (node (lf 16510140566) (lf 140202833862871) (lf 3408231) (lf 16510140566)))) (node (node (node (lf 2483134469) (lf 8389107741) (lf 8302034753247350751392) (lf 3219847)) (node (lf 10182728842672787832836) (lf 110514274869385) (lf 139104127590605) (lf 117660227125306)) (node (lf 6375858207) (lf 8043744303020015894674) (lf 141304224768189) (lf 17047715964)) (node (lf 96768164659336) (lf 16846151899) (lf 3440961) (lf 96768164659336))) (node (node (lf 13490069641) (lf 17114325167) (lf 1603340847750594596) (lf 1105999)) (node (lf 10671562903) (lf 1695949) (lf 202317522370640) (lf 15436636262)) (node (lf 2214830097) (lf 990910679573102740) (lf 9445881521099733975230) (lf 2214830097)) (node (lf 1433647) (lf 68725718491165) (lf 3244369) (lf 1433647))) (node (node (lf 1695919) (lf 1630403) (lf 9076870068535266394310) (lf 102264782405656)) (node (lf 972865490711134356) (lf 14832738501) (lf 17114783959) (lf 14362001487)) (node (lf 1008894837821472912) (lf 5973401685) (lf 3482023) (lf 1008894837821472912)) (node (lf 3959840803) (lf 139103053717709) (lf 3342687) (lf 3959840803))) (node (node (lf 1543675923) (lf 1026937276696404162) (lf 16846282987) (lf 109961632350236)) (node (lf 1286173) (lf 5436416017) (lf 16980599019) (lf 138552693194836)) (node (lf 15369281699) (lf 123709622509721) (lf 3490073) (lf 15369281699)) (node (lf 94905178124558541550665754) (lf 9371954918371161129118) (lf 3408241) (lf 94905178124558541550665754)))) (node (node (node (lf 73735) (lf 139100906021021) (lf 6913040483) (lf 3441021)) (node (lf 10537312403) (lf 128107668906181) (lf 1957999) (lf 17047175226)) (node (lf 14966595743) (lf 12544200349672429731908) (lf 141304224522429) (lf 14966595743)) (node (lf 127555161325704) (lf 1810525) (lf 3547567) (lf 127555161325704))) (node (node (lf 9887797112474236461060) (lf 4228325409) (lf 125909316706469) (lf 14362001415)) (node (lf 14429708439) (lf 1794255) (lf 1007699) (lf 2080963)) (node (lf 6509830169) (lf 12617969311018801217558) (lf 141304359002337) (lf 6509830169)) (node (lf 7449600047) (lf 105181121531399715324264476) (lf 3539285) (lf 7449600047))) (node (node (lf 5435957257) (lf 55531042054213) (lf 9076870068535266164902) (lf 10201194520)) (node (lf 32437673631771) (lf 8707854109071898083468) (lf 2023639) (lf 15301640271)) (node (lf 11208532131) (lf 5973401625) (lf 3293449) (lf 11208532131)) (node (lf 1540260) (lf 8265136760400524181660) (lf 3490145) (lf 1540260))) (node (node (lf 10403094675) (lf 98530627489893313900199942) (lf 1941613) (lf 117658213859356)) (node (lf 103914654638235) (lf 123709085556881) (lf 17114816731) (lf 126458199326806)) (node (lf 1324083581831888902) (lf 119311307448473) (lf 3178785) (lf 1324083581831888902)) (node (lf 1126004373065261226) (lf 53332555735073) (lf 3359091) (lf 1126004373065261226)))) (node (node (node (lf 1122439) (lf 4228341807) (lf 15772459235) (lf 10200743943)) (node (lf 14295441557) (lf 8560262138234951729288) (lf 140203773485287) (lf 14227767363)) (node (lf 12819095703) (lf 119311307530437) (lf 1139548160517701820) (lf 12819095703)) (node (lf 7181131819) (lf 51133398294557) (lf 3342663) (lf 7181131819))) (node (node (lf 647199) (lf 175926021685280) (lf 1044961022799544484) (lf 15301640199)) (node (lf 84628054252200188107210760) (lf 1925339) (lf 2056439) (lf 117661166649416)) (node (lf 123705863954589) (lf 8191327264458147414166) (lf 3195139) (lf 123705863954589)) (node (lf 16040468655) (lf 139103053766869) (lf 3359067) (lf 16040468655))) (node (node (lf 10805715081) (lf 55531042021381) (lf 15638257865) (lf 123155503644696)) (node (lf 102815008792731) (lf 909391) (lf 25233653816) (lf 16912449615)) (node (lf 15235080355) (lf 5973385241) (lf 3244303) (lf 15235080355)) (node (lf 12819161239) (lf 53332690034719) (lf 3424613) (lf 12819161239))) (node (node (lf 14161240211) (lf 8486466157489704943750) (lf 8389501029) (lf 138548935098396)) (node (lf 121508719763613) (lf 6107603027) (lf 2072701) (lf 126458870415456)) (node (lf 1433767) (lf 1794139) (lf 3309863) (lf 1433767)) (node (lf 1548349) (lf 12986944728738332016672) (lf 3375481) (lf 1548349))))) (node (node (node (node (lf 1597587) (lf 8389107771) (lf 123710025113761) (lf 3506553)) (node (lf 46731190542357) (lf 12101460469257547055112) (lf 8389501029) (lf 12482895930)) (node (lf 4228128799) (lf 14295916691) (lf 14020088513050138345532) (lf 17047519332)) (node (lf 11208532105) (lf 104576584825608357357961242) (lf 3277119) (lf 11208532105))) (node (node (lf 9739988966106397196292) (lf 17114325179) (lf 8634112179769926238370) (lf 12483354682)) (node (lf 10256777031044682629126) (lf 745551) (lf 7449976913) (lf 15033983072)) (node (lf 2214846489) (lf 990910679573217428) (lf 140203773386943) (lf 2214846489)) (node (lf 1351139265865924644) (lf 68725718556749) (lf 3260747) (lf 1351139265865924644))) (node (node (lf 1302663) (lf 680003) (lf 1612345298024710182) (lf 2080775)) (node (lf 119307817394327) (lf 6241755205) (lf 1859795) (lf 17047289928)) (node (lf 123705863905425) (lf 1777753) (lf 3350935) (lf 123705863905425)) (node (lf 16040452263) (lf 139103322218701) (lf 3244383) (lf 16040452263))) (node (node (lf 14027202705) (lf 125908377247941) (lf 15906726115) (lf 102265050841116)) (node (lf 981871590655615122) (lf 1712209) (lf 8389615675) (lf 123159530176596)) (node (lf 6778298373) (lf 119311441764553) (lf 3211543) (lf 6778298373)) (node (lf 135252682260630) (lf 140202833862815) (lf 3506535) (lf 135252682260630)))) (node (node (node (lf 2483200005) (lf 8389107741) (lf 9445746397715736690848) (lf 3375485)) (node (lf 86321931657363) (lf 119310502125705) (lf 138554371817700) (lf 123157785346106)) (node (lf 10805829787) (lf 1744981) (lf 139105067180221) (lf 10805829787)) (node (lf 127555161342116) (lf 14967070875) (lf 3473729) (lf 127555161342116))) (node (node (lf 13490135177) (lf 17114325151) (lf 1603336999258325028) (lf 1695879)) (node (lf 14429659287) (lf 1679555) (lf 24696963152) (lf 16912449603)) (node (lf 53328528777233) (lf 1761367) (lf 9445881521099197104318) (lf 53328528777233)) (node (lf 4228243499) (lf 105180088500219139439820828) (lf 3391829) (lf 4228243499))) (node (node (lf 927837191354318982) (lf 1728707) (lf 9076870068535266394278) (lf 10201096216)) (node (lf 972861642219094152) (lf 15906480325) (lf 2089207) (lf 14362992726)) (node (lf 1335331) (lf 48934106603545) (lf 3514795) (lf 1335331)) (node (lf 3959840787) (lf 121510330736797) (lf 3375457) (lf 3959840787))) (node (node (lf 3422740499) (lf 1026937276964839618) (lf 16040943787) (lf 10469629980)) (node (lf 85837127663781805736280084) (lf 6510223377) (lf 16980599003) (lf 17047388244)) (node (lf 15369281699) (lf 119311441666201) (lf 3522841) (lf 15369281699)) (node (lf 94905178115550791936065562) (lf 1843297) (lf 3441009) (lf 94905178115550791936065562)))) (node (node (node (lf 188423) (lf 16980091037) (lf 7181475939) (lf 3473789)) (node (lf 14295408787) (lf 119310502109321) (lf 7449960551) (lf 13423370312)) (node (lf 10671579287) (lf 12544200349672429731860) (lf 1153060609606910172) (lf 10671579287)) (node (lf 1400875) (lf 53332555817045) (lf 3178821) (lf 1400875))) (node (node (lf 112710479126669) (lf 1441185969646010400) (lf 128108474179749) (lf 14362402902)) (node (lf 7895918115861830975622) (lf 1925327) (lf 811091) (lf 13422420040)) (node (lf 6509830161) (lf 12617996333166656798742) (lf 17249059040) (lf 6509830161)) (node (lf 11142328850567594852390) (lf 123709890978005) (lf 3359063) (lf 11142328850567594852390))) (node (node (lf 5436088337) (lf 46734143692805) (lf 9076870067985174806694) (lf 13892780056)) (node (lf 32437539397651) (lf 663631) (lf 3080280) (lf 15302516836)) (node (lf 11476967587) (lf 6510288981) (lf 3326221) (lf 11476967587)) (node (lf 1540244) (lf 9298154428528259072156) (lf 3514795) (lf 1540244))) (node (node (lf 14161191059) (lf 127008023060679) (lf 7315742821) (lf 123155772080156)) (node (lf 121506572230805) (lf 123709085524113) (lf 17114816699) (lf 138552827412566)) (node (lf 1324114368157466630) (lf 123709622395033) (lf 3326245) (lf 1324114368157466630)) (node (lf 1126004373065261210) (lf 53332287299617) (lf 3391859) (lf 1126004373065261210)))) (node (node (node (lf 1237127) (lf 4228341791) (lf 15369789603) (lf 10201653272)) (node (lf 14295474325) (lf 8560262142083443769480) (lf 140203773485231) (lf 14228676692)) (node (lf 14966579351) (lf 117112149942421) (lf 1153060608667254972) (lf 14966579351)) (node (lf 129205167022243) (lf 68725718605853) (lf 3457353) (lf 129205167022243))) (node (node (lf 647215) (lf 175926021652512) (lf 1062975421309026468) (lf 15301927012)) (node (lf 84628054252200188107194376) (lf 1053962173398220994) (lf 2023651) (lf 123158724870216)) (node (lf 123705863954585) (lf 9076798002144061571222) (lf 3227907) (lf 123705863954585)) (node (lf 11745452199) (lf 121510733455517) (lf 3178845) (lf 11745452199))) (node (node (lf 11879456905) (lf 97926090784102505085681668) (lf 15638241481) (lf 125354526933016)) (node (lf 102814874558611) (lf 1712335) (lf 25233653816) (lf 16913129596)) (node (lf 15235113123) (lf 6510288969) (lf 3260687) (lf 15235113123)) (node (lf 12752044182) (lf 105784551419033653416149022) (lf 3457381) (lf 12752044182))) (node (node (lf 945840594210685075) (lf 1646665) (lf 7315693645) (lf 17046929436)) (node (lf 8117288054694580748428) (lf 5704933395) (lf 68726792364093) (lf 138553498501216)) (node (lf 15503581351) (lf 6376104027) (lf 3522861) (lf 15503581351)) (node (lf 499771) (lf 12986944727638820388896) (lf 3408249) (lf 499771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9a387c2650649 0x196a388c6e506a2 0x2a389c35106c2 0x2a38ac1d70122) (w 0x4f4027471782d6 0x184c2ff4719828a 0x136438ec6110e37 0x140a390c5030e3f)) (q (w 0xf0c28b472389ce 0x14fc2fd85a48e4b 0xafa393c0010556 0x16ba394c3b9078e) (w 0xf3415f472b8c26 0x15442c9472d877a 0x1cc62f985de8e5f 0x1cce00085410a7d))) (q (q (w 0x10429e860d0ab5 0xcc06b80d50002 0x163206ac0f301de 0x3ce30080ef8c06) (w 0x178a39ac159084d 0x184c30847378c36 0xc6239dc58b0e73 0x1544304473d84a6)) (q (w 0x1042a385628e7f 0x158e04f81da8a8f 0x12ea3a0c0dd03ed 0x51c02747438bea) (w 0x24c18383268e8b 0x1d26181833a8e8f 0x2a3a5c3550d79 0x1cdc2fe474d82de)))) (q (q (q (w 0x116c227474f888a 0x180c30047518836 0x1d5627884c88ea7 0x7540eb80970e2d) (w 0xe8c09883fa8eaf 0x1d6e04b81d68eb3 0xd023aec7390bd9 0x184c2e8475f8606)) (q (w 0x175c2ea47618c22 0x16461fd85910bab 0xc9a3b1c73b0481 0xf4428d47658786) (w 0x1da61e283268ecf 0x7840f2811d016d 0x156c30685a28ed7 0x17aa3b6c0410556))) (q (q (w 0x2740eb476f8c36 0x1dce08d80e68ee3 0x1dd622f81710321 0x189e34186270015) (w 0x1fa2eec6030bb9 0xd3426d4683860e 0x1a7e34f800a8eef 0x33a3bcc72b0bfd)) (q (w 0x75a3bdc3750126 0x25c341477d8122 0xe8c1ab831a8eff 0x164c39f84d88f03) (w 0xd3417d83188b27 0x147c276872c8e7f 0x5ac0ea47838a32 0x176a38ac7150f0b))))) (q (q (q (q (w 0x17b62f687878c26 0x15ca3c4c71b0bb5 0x44c02745738aa2 0x77a3c6c1bb0f17) (w 0x17cc2d9478f82f6 0x153c30347918bbe 0x92c126829c8a9f 0x133c29547938016)) (q (w 0x1e5e20a842e8f2b 0x10f23ccc17b03c9 0x17cc30b479b84ca 0x164e2c982408f3b) (w 0xd023cfc0f30481 0x7ea3d0c27709a2 0x17fc26b47a389ee 0x18123d3c5490f4b))) (q (q (w 0x15362ef84d90a9a 0x6423d4c4eb0a2d 0xb3428b47ab8302 0x8bc0f147ad859e) (w 0x4540a447af899e 0x15c23d8c40b0822 0x5b40c845718c26 0x1ed60be804e8f67)) (q (w 0x1e5a2f1c76f0bc5 0x13bc15f476f8a9a 0xbcc20847b789da 0x1eee10d823c8f73) (w 0x75c0ea80950e2d 0x1efe11381e28f7b 0x14b23e0c17d03bd 0x14d43e1c3e5099a)))) (q (q (q (w 0x8a4115804e8f8b 0x1f1e3cf84da8457 0x1bfa3e4c17103b1 0x7fc34947cb8416) (w 0x1ef610b87bc8f9b 0x78a2d1c5a30555 0x8940fb47cf89aa 0x180c2d8422581ba)) (q (w 0xa123e8c6150b63 0xcca3e9c28700aa 0xe3c1f647d585f6 0x46407247d78236) (w 0x9f422e82788fb3 0x1f7617784b08fb7 0xd023efc4150859 0x10aa3f0c0af04ee))) (q (q (w 0xc92189c4bb0626 0x113a3f1c72d04c6 0x116421e47e58302 0xcaa3f3c41b04ca) (w 0x1c7428147e9860a 0x161a3f5c47d09ae 0x104110855f0bd2 0x1d41c580e68b0f)) (q (w 0x16de30d85b68fdb 0x140a3f4c3bd0fd1 0x9a23f7c42d0966 0x116c0c747f1863e) (w 0x9dc22c84528fe7 0x137a22cc41b09a2 0x2bc0f247f586c6 0x1d1609f87448fef)))))) (q (q (q (q (q (w 0x63c0dd805f009d 0x15aa3fcc7170322 0x86c05d823701de 0x3be0f281e10146) (w 0x181c11bc5d70ad9 0x3aa2b5c4df0176 0x150c2d347fb822e 0x7822a1c5c30556)) (q (w 0x13143f145a782f6 0x1ad437187b709da 0xddc3dc45c389d6 0x1f8e22d843a8f73) (w 0x10ea3fec0af03c5 0x200626187ff88be 0x200e21784b70631 0x10c23fdc0790ff5))) (q (q (w 0x2bc1a0480584aa 0x202620a842a900f 0x200e2d785db1005 0x59c0b2847b0e4d) (w 0x12e417e82ff0626 0xc4e18c831b096e 0xaaa23dc12b0475 0xe742a084b98b4a)) (q (w 0x106400083150a7e 0x22c04284b7082e 0x176c2d78803085e 0x14fe0b181d88117) (w 0x78c03f811901d1 0x12f40e887170152 0x1ef427884ef098a 0x13ac32486b50e2a)))) (q (q (q (w 0x16961ad84d68a83 0x58c0ec80810625 0x17d42d785db0116 0x17f42ff85530a92) (w 0x13843de867f0b4a 0x192435986470dc2 0x1ad437187b70582 0x22e1ad825509d6)) (q (w 0x10fa189c0b303c9 0x130c28f82cd02e2 0x1edc0458707091a 0x147e27586b50dc6) (w 0x4ac208836d0cc9 0x2bc33245538246 0x8f40f4821b03c6 0x1c0437c85530f8e))) (q (q (w 0x16bc2c687810e7e 0x17fc30085490a96 0x94c165808109ae 0x12f40b8843f03b2) (w 0x85c288867f0986 0x12341ad851f03fa 0x1b8c3db808b0e0e 0x752288c4eb0d6a)) (q (w 0x22c383851f82e2 0x22e288850d09d6 0x144626b87890fbd 0x12f425584950fc9) (w 0x1f7c385845d0986 0x1204275808b0d8e 0x15242a585db0bde 0x152626f85ff0c02))))) (q (q (q (q (w 0x7822a5c1310f8d 0x6ec11845538302 0x7840c681bb815a 0x244005817b03ca) (w 0x19942a0802f03b2 0x1ad427884bd03d2 0x13ac04586c70c92 0x7940dd81e08b5f)) (q (w 0x13c427584bd02f6 0x176e0dc81a28377 0x2c0dd817b0319 0x1ad401781d90122) (w 0x13ac04586c70c92 0x6ee2d7854902c6 0x7f42fac12b0f8d 0x19243de81d50cfe))) (q (q (w 0x16bc2a481630d6a 0x6ee27581bb0cca 0x152624681711001 0x1c5c0e880ab00fd) (w 0x6422d7c715098a 0xd040bc82d50516 0x244060800b0072 0x51c07485af03b2)) (q (w 0x143c3dc813f0e8a 0xbc38a82170a1a 0x199437c872905e6 0xd5c1ae834d0e02) (w 0x131425e81bb068e 0x192427884ef09da 0x22c36385490e0e 0x13ac35a86e30f6e)))) (q (q (q (w 0x16ac30585588073 0xb2c192408b8082 0x5e626283730822 0x85c0ddc09f03ad) (w 0x1bbc095867f0a1f 0x1e0a2a4c4eb0072 0x26c19582cf042e 0x1cb42a48665098a)) (q (w 0x1edc01c86ef09da 0x26e27586b50dc6 0x1c0404d81310cfd 0x48c2a4866502f2) (w 0xe4377872d0f6e 0x13ac37184ed0d6a 0x2742a081d88137 0x5e627580390dde))) (q (q (w 0x152a2a0c4150885 0x1022a4c36103d2 0x170c363454b8ab6 0x7a43e3834706c6) (w 0x199404d80390dde 0x1f1a04dc4eb02f2 0x15442b7417983d2 0x81404f867e8aa3)) (q (w 0x7f43c182cf0656 0x13c434a84c50136 0xe4377872d0f6e 0x13ac37184ed0d6a) (w 0xcac04b874c8137 0x13142618267087e 0x1bbc39687b70c92 0x1b8c27686b50072))))))) (q (q (q (q (q (q (w 0x142e04d850b09d6 0x156e32486b50ead 0x1bbc04d850d0ead 0x13ac35a86490072) (w 0x15be23e85028a1b 0x111a2d5c79d0bbd 0x5ec3b545af84e6 0x177e3ae84b08b87)) (q (w 0x10fa38ac7d1062d 0x202238bc25308ea 0x12d418b472984aa 0x1d3610881d48e5b) (w 0x1d5e324805d0061 0x1c8a0c5c18b03b1 0x7a405f47818406 0x19940c587838102))) (q (q (w 0x19920c5c123004a 0x1e0e09180250f06 0x1e760ef818703b1 0x19923dbc04f0226) (w 0x3d403f47b983d2 0x1fe40f284c103ae 0x1243e0817d0292 0xd120a4c05d0f6e)) (q (w 0x522147c33f051e 0x28c32486b50dc6 0x9433287b9017a 0x963c1818b0246) (w 0x52627382030a09 0x62e308871b09b5 0x7940f181c50f15 0x1e0e1de83928e37)))) (q (q (q (w 0x1e2e0f4802f0cc9 0x1472147c303051d 0x153c26d47b788ea 0xa3a012c0250ada) (w 0xd5437786f909aa 0x44408a802506ba 0xaaa012c6650f16 0xbc01241158b52)) (q (w 0xa3e104867e804b 0x1e72012c0250ead 0x44c08880250192 0xd0c18483ec804b) (w 0x108c26441118682 0x1de418a41138996 0x180430185ee8557 0x15b62fd85988a9f))) (q (q (w 0x14ee305853b0001 0xcfa2ccc46f0341 0x12c22d4c0a307b2 0xaf41e9460185d6) (w 0x1d5e17d833487a7 0x14be29884bd0a5d 0xcd4298c5b70bf9 0x2bc068477989ae)) (q (w 0x1e7617b840e8f17 0x1ee6116822f009d 0x11b40f081810945 0x133c297852d05ca) (w 0x1ef605480ca88db 0x78c0f080ad0f69 0x18463d386108f6b 0xbec1a682ab09b5))))) (q (q (q (q (w 0x9be125826e8557 0xe261c4838b03ed 0x1e9e1ab834d0de1 0x1f061ab835d0cb9) (w 0x3322afc5e90abd 0xad41eb45e98146 0x13041a143d7855a 0x182c2ba433d867a)) (q (w 0x7d21a1c0410ab2 0x14022bac4f908d2 0xbc06947d18e3a 0x1fe6057833c8fcb) (w 0x78238ac7150a09 0x79a400c46d02fa 0x7c0108649099e 0x135405a81e29007))) (q (q (w 0xd341ae865a816b 0x202e17b840c9013 0x78a3a1c61b0e85 0x107c0b0480d8166) (w 0x1e36031878c901f 0x14ca2c1c61b0b05 0x1034369481187b2 0x14f629e80009027)) (q (w 0x205626784f70a65 0x14122afc55f0081 0x105422248178e5a 0xb8c16f88129033) (w 0x1f5e17187d69027 0x16623f6c0f70fd9 0x93413d45998386 0x9e6126827884f7)))) (q (q (q (w 0xfaa13ec24d04f9 0x94421343eb85c6 0x1cd61288734884f 0x9b2252c2e50949) (w 0x92c135426d8496 0xc36127830c84d7 0x1c421f6c2e307d9 0xb9425147118f4e)) (q (w 0x2de00f80b68947 0x9a2018c01d0061 0x89c40a42698496 0x29e00b80a68f4f) (w 0x9d2178c2d705e1 0x5401342758036 0x9e121825e802b 0xf7a12fc2db07c1))) (q (q (w 0x90c13043df85b6 0x5de00c817684c3 0x5d2052c0170149 0xbc3ba41758032) (w 0x1dd612687da87c3 0x1e0a3edc24b0fe1 0xd4426b4783860a 0x152610485488fe3)) (q (w 0x206ac20501a9 0x157402040018a8a 0x15162ac8040840b 0x6da020c5610081) (w 0x16f41c341b78b02 0x15662fb84ba870f 0xe1a25dc5f90975 0x17cc2cf43878c36)))))) (q (q (q (q (q (w 0x15862f985f08abb 0x16ea2c0c5d70b41 0x184c2ac459f8bae 0x12ee30184ba8ab3) (w 0x15122bfc5950afd 0x18342b245458c16 0x14f6306853c8acb 0x15a22cac60d0b45)) (q (w 0x17ec2bd45698bf6 0x15562e585548af7 0x155a020c5cb0081 0x16242bb45578b12) (w 0x62c480008aef 0x2a128c2510015 0xabc005424b8496 0x93e127800a855f))) (q (q (w 0x2a15dc2bb0015 0xae4005424d849a 0x162634c800a8573 0x2a2d0c69b0015) (w 0x1ad400545a38d2e 0x16f6355800a8b77 0x2a2e5c66b0015 0x1a8c00545d78d5a)) (q (w 0x17ce328800a8be3 0x2a2fbc6b10015 0x1c15f400b8d4e 0x2600482be800f) (w 0x9d215fc629057d 0x168213ac2d9048a 0xb8413d45a18c5e 0x9e6170827884f7)))) (q (q (q (w 0x93213ec2e104f9 0x18b42c4424d8046 0xafe31782be8b13 0x1e0a2fcc2e10ee9) (w 0x18ac2d145fb89de 0x16ee32485ba8b47 0x172a2dec63f0b79 0x19042eb45cb8c46)) (q (w 0x17c631b85f08baf 0x17ca301c6330d3d 0x19142fb45f38c3e 0x2e31d800a8bef) (w 0x180a305c24b0655 0x38c15c460d800e 0x114425f845481c7 0x1156262832888a3))) (q (q (w 0xe7c1d684e30971 0xcaa309c5090a06 0x1e8a30dc2d3059e 0x1074264461f844e) (w 0xd841af86528c47 0x19741b186be8c53 0xd8c32d462b8c52 0x1d2c329462d86a6)) (q (w 0x13ec1c9462d8c5a 0x2c1b085f28727 0x17cc1aa85f08c5f 0x1b4c1b086568c67) (w 0x132c24e844c8c6f 0x10ec1678268889b 0x7fc333463b887a 0xf641fd463f8412))))) (q (q (q (q (w 0x1836004860c8ca3 0x19ae00480070b95 0x1a5e00480070c4d 0x201234cc09503ad) (w 0xbfc18b469b8902 0xfc61f884b08d3f 0x1322351c2e70961 0x1054223415982b2)) (q (w 0x1aae24a84aa8d4f 0xc5a050c0050141 0x1ab61ac80870746 0x1ac609a812b0ced) (w 0x47435ac073016d 0x128a3a5c1e103ca 0x85c28d477588ca 0x11dc20b842c8f07))) (q (q (w 0x10c412d859488ef 0xdfc18b47a388ee 0x90c18c480585fa 0x20141c34815848e) (w 0xe1e17e80d9073a 0x1cfc18b82c70761 0x16fc2e483df05f6 0xec640285450abe)) (q (w 0xf7e18b82c70631 0x151616b82db07f9 0x16fe12782510991 0x206e16b82dd095d) (w 0x17ca40ec3dd07f5 0x4bc1ff481f812a 0x208609a87c6825f 0x17da306c6cb0c19)))) (q (q (q (w 0x208e36f8009000e 0x12c40d9808b05e1 0x73c399408b8956 0x1e8c23f8594904b) (w 0x107c21f447788ee 0x1e8e095817888ff 0x8e2413c3090991 0x18f43b640f381e6)) (q (w 0x1cf2414c6d50d52 0xb74254473d8102 0x90c18a482b85ae 0xb6c1fc482d848e) (w 0x254005482f85ae 0x150c1d748318cee 0x20ce1b186ba8a87 0x1db241ac1330481))) (q (q (w 0x1b6241bc6210cd2 0xb64209841b0886 0x12dc22346d985ba 0x105e20b842a9073) (w 0x6a241dc0950c05 0xc2c3d0483d835e 0x12dc18a47a18166 0x185c281483f8856)) (q (w 0x1d7425548418e62 0x1d8e3b185088ebb 0x1d22421c4c70651 0x210c21e484587ca) (w 0x16a41fd484384ca 0x8de11b85d50176 0x7da2d4c15b0341 0x6fc2d4484781be)))))))) (q (q (q (q (q (q (q (w 0x7140e3852a837f 0x16a620d8452838f 0x1e8a424c16b0c4d 0x1e4418a47a38c7e) (w 0x72425147918856 0x178e2f184429097 0x12aa426c72b062d 0x178c257484f8902)) (q (w 0x214e1de832690a3 0x75a42ac4210991 0xc0c19248578132 0x216e17d833090b3) (w 0xcf408881210169 0x2176166826e8223 0x1eea42fc20b0471 0x94c21548618246))) (q (q (w 0x762432c29910c7 0x1f4426b4867813a 0x1b405247d18966 0x174642685d0814b) (w 0x11e623c84e30a05 0x1422271c2530655 0x12cc21545df8bbe 0x21a62728504909b)) (q (w 0x21ae04180890a79 0xfea3b4c09f0ed1 0x21b609a83590742 0x1a42437c5c504bd) (w 0x4d41204871890e 0x2136426850290e7 0x21d61f284cd0675 0x10b243bc0ad01a1)))) (q (q (q (w 0x165c01348798f12 0xe7c434453b8a76 0x13541b4875e873f 0x12dc2154597815e) (w 0x1cb4280475f8632 0x1cb60b781d48a03 0x209e27a84cd104d 0x21a627884fb1045)) (q (w 0x862335c6710cd5 0x934229487b844e 0x64243ec41b02da 0x14b202fc18f00be) (w 0x1d9243fc3e309ea 0x45c05b476586ca 0xb941718528822f 0x17462e883fa9103))) (q (q (w 0x92a441c47d0fbd 0x22161938325012e 0x7da443c5990c3d 0x75a444c4f10426) (w 0x17b4216488b8422 0x22360b585ba8bdb 0x174609883a30ba1 0x79208bc079022d)) (q (w 0x20e419a488f8302 0x224623584c89073 0x210623e88411105 0x220e0be822d03c1) (w 0x63e0c7805f0395 0x1d861ff87610a11 0x792449c09503b1 0x9aa44ac01f0042))))) (q (q (q (q (w 0xb361948327059a 0xe5421585ab0a11 0x225e194832704a6 0x1d861d281310ec1) (w 0x76444cc16b049d 0x178c254489b860e 0x16c42ee883e8bc7 0x14aa283c5070c2a)) (q (w 0x1e4241fc4f7044e 0xd123c8c4b3096a 0x4740f0489d8242 0x10542d7489f83ca) (w 0xc2c05983449143 0x229639c85089147 0x7822e1c0050b85 0x642111c17d0446))) (q (q (w 0x9e2018c05f0062 0x22543b542798046 0x229e24287048ed7 0x218a2d4c45b0b51) (w 0x134c2d4486388ea 0x1c2dd48a98302 0x52a455c6e30012 0x7242394025804a)) (q (w 0x11ce25e84bf0382 0x9f213dc02304f5 0x8c2fc427d8046 0x21a627c88688bf3) (w 0x113234bc6890d2d 0x26440f444d8842 0x20ee04f883a903f 0xc4a451c4d51145)))) (q (q (q (w 0xd343ea431389aa 0x201e26a8806915b 0x170a441c4cf1105 0x116c43e45c38006) (w 0x1f861b787e090fb 0x1c6a012c05d0049 0x19bc41b471b912a 0x14ee121853a906f)) (q (w 0xe1a3b0c20d0ec1 0x3b43d1438789d2 0xec616d83b08f47 0x124a045c81b0115) (w 0x1d92247c48f0566 0x13543f044938606 0x22e00c808a8ecb 0xa121c9c0e10725))) (q (q (w 0xf643d347e18b02 0x4e61a18138915f 0x8c21a1c0991115 0x227c0f081610382) (w 0x13ec07081f69117 0x22c627c81f889f7 0x140639587390a01 0x141e24382550a0d)) (q (w 0x1d7e12a835b0ebd 0xc5a0cfc19f1161 0xe428d48b185f2 0x20c34f48b38796) (w 0xf4e15983d28107 0xb4e28c82d30a35 0x15aa34fc1bd0949 0x204280456b8146)))))) (q (q (q (q (q (w 0x227c111804e8a03 0x220626788808447 0x1f1a44fc1e90471 0x22d60f4812b06aa) (w 0x1b8a2a6c54d0fbd 0x139c45bc6970f4e 0xadc17182ad05ca 0x1cec42f48b9856a)) (q (w 0x22f63a984da9177 0xc9c21b829504d5 0x4dc2a344378656 0x22fe10981d6826f) (w 0x6843f6815703b5 0x12c15b81f503ee 0x13543fe4157809a 0x1ff605481e48fdb))) (q (q (w 0x23062db80a3066d 0x93a461c1631081 0x231e0b788c5860e 0x2326181809d0651) (w 0xb9427584cf0a65 0xb8c3fc48cb85c6 0xe543db48cd85c2 0x233e24285028f6f)) (q (w 0x234624183ad0a11 0x1422466c8cd0d9d 0x9cc19844838906 0x104c29f842c91a7) (w 0xb84172818108ae 0x11f445c872091ab 0x204c3f886ce91af 0x30606280c1015e)))) (q (q (q (w 0x7940ef84cf0461 0xf5c2d0817b0182 0x12c04c8091013a 0x1b6a025c4fd009a) (w 0x134c060c1d91186 0x235406043d79172 0x7a432b804b07ae 0x18542ee875311ae)) (q (w 0x7ac45c847d0a06 0x30604c82188097 0xf5e0b881d903aa 0x1cc0d1880f0b41) (w 0x76402682b703ca 0x224c2d0404d82e2 0xd3c17d87148db7 0x228c36586cf0756))) (q (q (w 0x22e417082e3012e 0x1b6c33585a10102 0xadc156804d02f6 0x195c0b881d9056a) (w 0x7ac02586d707ae 0x133c371404b89fa 0xab417288b70096 0x82c15a82b705c6)) (q (w 0x136177812e8097 0x4be10d88cb0dc5 0x5e2172c2530535 0x8243dd43d7826a) (w 0x4bc11e415782ae 0x804097c04b0dbe 0x55a36bc6710d12 0x4c436b88690426))))) (q (q (q (q (w 0xf441e186710da6 0x55e02586df055a 0x1b5e02580390dbd 0x1e140eb80950b41) (w 0x220429a851507aa 0x55c36586d70dc6 0x182439782b5055a 0x215a0abc04b0dbe)) (q (w 0x19c432b82b5842e 0x14d43698131026a 0x4bc37184eb1102 0x1b7c304872f03fe) (w 0x5c4248412f8096 0x21a4109851d03aa 0xadc156812f0d12 0x4be0ab804b0dbe))) (q (q (w 0x102c1a3815789ae 0x1b7c16f82e30786 0x4bc3f842ad8096 0x165c36742b78da6) (w 0x55a15bc2e1056e 0x1b8a0abc2b70c6e 0x1b7c0ab82ad0a6a 0xd34466404b8096)) (q (w 0x1b2c097837709ae 0x169435c41578096 0x12c365812f02ae 0xab61ae84d682af) (w 0x1b2c09781570cae 0xd5c26b41578096 0x12c36581570da6 0xf34335404b825e)))) (q (q (q (w 0x208a097c3d1077a 0x1bb433e83cf077e 0xeec184839282af 0x1840338192856f) (w 0x116c43e803080c3 0xb7e43e87f28063 0x1c62170c4f70225 0x12c02742e38096)) (q (w 0xc260258744809f 0x1ed21c9c04b0e35 0x12c11545a18096 0x18de02587b88457) (w 0x2232bc04b0f19 0x12c00340098096 0x4460258110800f 0x16fa025c04b0445))) (q (q (w 0x45c0fb422381be 0x1c041e5867e8ce3 0x1b9c1e586728d13 0x1ae604d87668797) (w 0x1322365c0090b45 0x107c26446cf89ee 0x1b5e24687a88da7 0x242eb46db879a)) (q (w 0x2412546df800e 0x99c371c2bf000e 0x1c004800a84cf 0x1c00485f08e2b) (w 0x1b5e1e386d68e33 0x55a38dc17d009d 0x1c52097c30f025e 0x106c2644745879a))))))) (q (q (q (q (q (q (w 0x1e3627986228ecf 0x115a3dac48b087d 0x113a3dcc49d0842 0x20ca227c4570bf2) (w 0x14d429447bb86ba 0x1d74281481389d6 0x20ce1f585328ebb 0x13a434c14101a5)) (q (w 0xac43448818056 0x188e311826690d3 0x16823d9c17b0f65 0x2d22d0c8950c6e) (w 0x114a449c04f0c6e 0x13d413344538306 0x1e76184879c916f 0x99a250c4a1089d))) (q (q (w 0x242de4267877e 0x50402748b9800e 0x232e00385f29187 0x1eba02dc05b01fd) (w 0x60c12748cd815a 0x1d943d084590042 0x13cc27a80088043 0x13d600488ca8307)) (q (w 0xdbc0104765879a 0xa1c3e980148043 0x1dec3cc85d6802b 0x2bc2cb827b005e) (w 0x7243ce8636850f 0x8c29a88130f86 0xdb419f84c5067a 0x16fa011c3e5015e)))) (q (q (q (w 0x108c229479d812e 0x108c0b5888a88a7 0x1f5c45147a18302 0x1f0e18580b300fe) (w 0x1f5e06381410725 0x18d2465c0910c05 0x5e00b801b0eae 0x22b246ac75309ad)) (q (w 0x2442df48d78146 0x236610984f103ae 0x7f40e948db912a 0x237e211825091bb) (w 0x794470c0c503b1 0xaea471c4d30302 0x72425288e302d6 0x2bc05488df089e))) (q (q (w 0x22540c081e503c2 0x56c0fa44a589a6 0x74440415b83ce 0x238e139866c9103) (w 0xa4127889d009d 0x1f0c0bd81c50196 0x22540f181e50fae 0x77a0e2c0af09aa)) (q (w 0x136a38dc8030e36 0x230a298c8ad0a62 0x504065413b8276 0x93c30547c38052) (w 0x71604c81c48c17 0x17c23ebc5d50c0d 0x5ac301489d82d6 0x239639587a49187))))) (q (q (q (q (w 0x15e40ba48e7862e 0x5ac005453d8a7a 0xf6445185ba8af3 0x17540e2867f0eb2) (w 0x1bbc13d84d70c0e 0x2bc1b4836f0f32 0x716380834709aa 0x17fc3c384810fbd)) (q (w 0x58c0b8870709ae 0xde404e88e983b2 0x184428248eb868e 0xe8410584e711db) (w 0xad41a1870d0d2a 0x17fc23e88a48687 0x1c2c1a388e8914b 0x22340ec48e9894a))) (q (q (w 0x19fc1d188e691df 0xbec47480810132 0xd1c47583750dde 0x71437c870b0e02) (w 0x1741c941c5894a 0x2bc252c0cf019a 0x84c0ea48e989aa 0x23c617d88e691d7)) (q (w 0x4421c8c3910619 0x1941c94111815e 0xa7c3c980a901a2 0x23ce017845f0f66) (w 0x23d619b82730d75 0x134c22d887d0f55 0x1f5c26b48f78302 0x93247cc3fb0faf)))) (q (q (q (w 0x1f5447a477b8ef6 0x24405480ce91eb 0x222c0f8816091f7 0x7c60bd85a7083e) (w 0x2bc08887990499 0x226412583288223 0x33c0ec801f02d6 0x1574302401f813a)) (q (w 0x5c446282cc9117 0x7404e81d902d6 0x23ec00f401d805e 0x2a42dd48c5803a) (w 0xcfc04088b091fb 0x22c626a80af11d2 0x264477c8fb11dd 0x2342b2856691ff))) (q (q (w 0x42c0368011014a 0xcd41988317062a 0x17f42ff85b70e56 0x4617d827309ae) (w 0x12c0f287a111f9 0x12e38584d30302 0xa401786c70022 0x1c3437c83a111fe)) (q (w 0x3b404c82b511d2 0x461ab86490172 0x23ba036c4d50221 0x204473408d838a) (w 0x1b437c82fb011a 0x4433f83a306ae 0x1b60e288fb0e02 0xc5c3ab80810bd1)))))) (q (q (q (q (q (w 0x22c437c82fb04e6 0x1cac2ea83fb07b2 0x17f42ff86070b6e 0x1b1c025835709ae) (w 0x1b4014802f004a 0x4433f81310746 0x1bbc3808649038a 0x1e5a008c1c5118a)) (q (w 0x15c09c402584aa 0x15e09481368097 0x180a036c3bd0e89 0x2963c2808d8efa) (w 0x17da088c4810c01 0x5c416641298efa 0x7400f413783b2 0x1d6c3c285f6803b))) (q (q (w 0x214a00fc1fd0416 0x10743da4139860a 0x15963be800a838b 0x2c2b3c09103b1) (w 0x1d162bc81d28bd3 0x9943f388c70651 0x1e143be85ba8f6b 0xd843e086588fcf)) (q (w 0x107620e843a8f83 0x146c169838907a9 0xf562b680268713 0x1a8a0d8c1b10889) (w 0x5ac2f9443b8bde 0x85c3c2881e8d47 0x214e23881be903f 0x20c63c2883103ad)))) (q (q (q (w 0xcfe18580b3067d 0x1932458c1e90cc5 0x231e45888eb03d2 0xc5a2a9c4d30aa5) (w 0x1412473c2fb069a 0xd2c46948ef8736 0x4b411e434b85f6 0x5ac2fb48fd8412)) (q (w 0x24060b888ea91ff 0x33406980ad1101 0x1de2066c3770612 0x1fa3bcc45704e2) (w 0x9ba058c0b101b6 0x92421540db8f5a 0x2542fb42438486 0x1c36542498cfa))) (q (q (w 0x1b2e233842684df 0x1d5a481c4d50fed 0x21c05d49058146 0x4b412049078256) (w 0x2426014818c825b 0x9aa485c81f117d 0x134c22942d185a2 0x1ee626587b888a7)) (q (w 0x1b5a3dfc4cf0f7d 0xf0c03646d78a6a 0x1f061f787c080db 0x1b3a19fc4d5067d) (w 0x135414346cf899e 0x8e2678022850f 0x1e823b3c4d30ecd 0xb5c02547a189a6))))) (q (q (q (q (w 0x168626785a08097 0x7c2447c4d3111d 0x1fdc22741f182da 0x1fde0c084d30986) (w 0x74a10ac21510ad 0x220414c48499092 0x243600485be90af 0x9ea03ec07d0721)) (q (w 0x6fc0ef439186d6 0x200c03a82ba921f 0x222448781d70f0a 0x243e278821303ea) (w 0x2446238815f084d 0x200c489c0b30b7d 0x24563e784d50f0a 0x6e00d8019088d))) (q (q (w 0xb3248bc0970be5 0x25c2eb4919805e 0x247610881ba9237 0x2a48fc3070599) (w 0x8442b14921812e 0x249605187ce9247 0x22123a6c1710e99 0x1b8a493c4c70846)) (q (w 0x24a619286e384c6 0x12fc261841f0f39 0x117c0b8843d1086 0x84c28e484384ca) (w 0x2b407344f189e2 0x1df43c280e3121e 0x200c15a82131112 0x85404c884881c7)))) (q (q (q (w 0x8563be87850b96 0x198a424c35309ad 0x82c3e6492b8416 0x23be27288ee8f9b) (w 0x1c1a1d3c3a70905 0x140c33f84870e9a 0x1f1a241c4e109ee 0x11bc0df474d86ba)) (q (w 0x24be0f4874c925b 0x6a40d3800d0069 0x1a8431a876c801b 0x155c242800c8353) (w 0x23bc23c8931822a 0x15fc3958739102a 0x20426f86090bfe 0xb041e48037020a))) (q (q (w 0x16640018009009e 0xf9429981c308de 0x13ec0fa819706ba 0xe26681f701ba) (w 0x23bc23c83a71261 0x18242ff857f0e72 0x1a94160c4db020b 0x7d40cb835d0006)) (q (w 0x56c2f840038436 0x211c0018117099e 0xe10d81f70172 0x3608a85570019) (w 0xc334810509b1 0x4d4099812b0246 0x7d40cb892f046a 0x1acc16040038436))))))))) (q (q (q (q (q (q (q (q (w 0x86c0fa81970006 0x24bc11a81330256 0xe9c006400386ba 0x15fc39c88ef08f2) (w 0x161c30485ff035e 0x19a431084d9090a 0x4ac0f580030422 0x24bc11a8133024e)) (q (w 0x56c15d81a08007 0x45c0fa8803099e 0x7dc42380b9065e 0x4163348930801b) (w 0x15fc099812b001a 0xe9c23c88ef0c12 0xd7426d85ff0e72 0x343598930801b))) (q (q (w 0x18242bf81330256 0x1ce41d3847911de 0x361ae84db0bfe 0x6bc00682110209) (w 0x11e41d38587035a 0x15fc39c801711de 0x17f430485ff0b6e 0x86c001832f09b6)) (q (w 0x4cc093812b03d6 0xe1ae892f046a 0x136c2ff87390905 0x24bc11a812b0006) (w 0x1dca001c20b06ba 0x22f42f7400d871e 0xb7416b8485095a 0x174a082c35d03d2)))) (q (q (q (w 0x414001415b917a 0xe9c41a876c8007 0x1cbc39c88ef08f2 0x4160f486090bfe) (w 0x1a1c312835d09ae 0x20c05341978d02 0x12ac02a84ff017a 0xf942998495095e)) (q (w 0x5f40f34083865e 0xf9c298804f0146 0x982053c4cf07b2 0x11f405f82ab0112) (w 0xba402a82ed09fe 0x14cc24a84af0956 0x1584041868d014e 0x17fc30285510e56))) (q (q (w 0x15a40cb84df0c12 0x14409985850ada 0x7a41ae85870442 0x1894267821b1006) (w 0x189a02ac0030d0e 0x133c2d387cf0166 0x42408685310d1a 0x7a41ae80030436)) (q (w 0x158424284aa8107 0x7a41ae84df0c0a 0x29e05181e28113 0x6d404440bd8a62) (w 0x14b202ac08300aa 0x21b41ec80838a72 0x1a3c26f86070baa 0xc27e821b00aa))))) (q (q (q (q (w 0x15626781e906ba 0xab42ff8739119d 0x15427380898406 0x1b84323810480ab) (w 0x136c34a82030d66 0x15434a821d043e 0x156001835d03d2 0x41439781070481)) (q (w 0x7a41ae84df0c12 0xc34086870c4a 0x6d4242875c817f 0x1f3402a84e1017e) (w 0x1384044800309fa 0x1b340d4400380aa 0x424086853080ab 0x187c03e86ce8113))) (q (q (w 0xfaa05fc46f08d6 0x1a4a082c11b071e 0x1c62084c4eb09ee 0x146c0fa84690772) (w 0x14d410982d30a32 0x154c251411b8dee 0x65e0fa846f0386 0x22240d4c117121d)) (q (w 0x169c05985f6835b 0x1bdc10d84cd0f9e 0x169c48941af8006 0x200c01c84cd0f9e) (w 0x886003890c843f 0x87a11ac75309b1 0xbf418b421f8436 0x87e10f81ae84c3)))) (q (q (q (w 0x1bc2155c5351165 0xab610b82ab1042 0x87c15685f50ce9 0x65a0d7c35d035e) (w 0x7ba0cbc6930422 0x13a41c2855902a6 0x21ac2e681cd04be 0x1cac2a585470762)) (q (w 0x4ce09987c682a7 0x54e001821d02a5 0x54c08481970a65 0x1abc36e86430436) (w 0xf64001867d099e 0x241c29888210266 0x2242c18551014e 0x1ddc2fe86090bfe))) (q (q (w 0xd3c17d821b099e 0x85c4594109835e 0x73615f8220832f 0x7be23781c30945) (w 0x68210ec2130711 0x11bc0e1875502be 0x85c44481f500fa 0x29e10d80a6843f)) (q (w 0x21cc16d81530d1d 0xf641228533043e 0x4cc05385310eae 0x160c2db872f002e) (w 0x2242fe86090bfe 0x3b410b82ab09b6 0xd3c17d832f061e 0x29e10d84cf0072)))))) (q (q (q (q (q (w 0x14d429683d90179 0x2f62678039069e 0x29c05e86b10f8d 0x213a053c34f0436) (w 0x42205ec6050ac2 0x2452053c1af014e 0x86c00186f703fa 0x109c2644109814e)) (q (w 0x6be10d891482a7 0x1f32110c2090cf9 0x29c08482ad89ee 0x79c42986ce8213) (w 0x7d40fb811700fa 0xc3c05c87cd099e 0x29c19781fd0436 0x1f605382ad0212))) (q (q (w 0x46c33a82010d19 0xe429a87c5032e 0x1f743db83fe8213 0xe448a411b85de) (w 0x86c05381fd00fa 0x87e10f883283cf 0xc3c27d822503ce 0x1f4084803903fa)) (q (w 0x133c10d8003014e 0x42448a868c8213 0x29c03e803903fa 0x42605381ff0436) (w 0x29c0f382090ce9 0x133c10f41098212 0xc3c44484fb01ba 0x79e155832f0072)))) (q (q (q (w 0x86c0f381ff0d1d 0x75a0f3c1fd0556 0xe5410fc8e70102 0x6d425584750a3a) (w 0x1cac044811b0b0e 0x5c30285610bfe 0x8cc2a285fd0b6e 0xcbc26d86070baa)) (q (w 0xd3c0ff81fd0072 0x29c03e810903ce 0x199c2ba866a802f 0xe541dc88e7010e) (w 0x14d428d851905a6 0x21c1048676810f 0x18fa043c03903fa 0x17fc395808703d6))) (q (q (w 0x199a043c34f09b6 0x1ab419780b9035a 0xd3c26d85ff0e56 0x7fc10d808705f6) (w 0x1f408480a7002e 0x14d41f5401783d2 0x21e2ba88aa80fb 0x146c16985190772)) (q (w 0x21c28c40898426 0x84c10e80e105a6 0x4ac3a640879112 0xe404486950402) (w 0x1c340cb867f0436 0x2260f480170006 0x22438083591041 0x21c34a81ff002e))))) (q (q (q (q (w 0xe4187821b0112 0x7a400b80030e1a 0x1a2410b851c810f 0x249448340898cfe) (w 0x136c30485510112 0xc38680390436 0x5c0f4835d0df2 0x2241f785368113)) (q (w 0x6ba044c087002e 0x22428986f90072 0x5c001870d010e 0x25444681d4810f) (w 0x19fc044c21703ae 0xe00b80030e1a 0x21c0f4834f0f8d 0xa00bc0030256))) (q (q (w 0x1632001c0170412 0x21e11c8017917a 0x1362053c35d0006 0x89c0f040e181e6) (w 0x4261b5880a81e7 0xa62053c1e9014d 0x8ea08dc2a10bf2 0x84407341978b22)) (q (w 0x1912073c61f03ea 0x9b416a41ad8416 0x103419c85a9091e 0x128c17a803705c2) (w 0x1664171804f039a 0x70c49680dd08de 0xadc0fa81f70a66 0x1e142df403787ca)))) (q (q (q (w 0x5ac11140dd812a 0x3740d7c1db0202 0xde01b822905c6 0x8a40fa81c30a65) (w 0x8ac3a0804e8387 0xdc0e182e30212 0xabc0e6403787ca 0xc34264847102be)) (q (w 0x7f442381f509f6 0x6b406e4109835a 0xb8c0d780a703fa 0x6b401b81090452) (w 0xde05381fd061e 0x25407b819f0b7d 0xf241dd81cd03ae 0x29c0fe81ad006e))) (q (q (w 0x2561058248806f 0xda06ec20b11fd 0x1e1404a4037899e 0x25605380ed03fa) (w 0x16608180590201 0x8ac02c83d30341 0x37c42381f90452 0x2540ed816b01ba)) (q (w 0x29c0d681fd061e 0xde05387cd006e 0x88402cc20b014d 0x29c15680a7006e) (w 0x7dc48a81a8806f 0x7f411380b9012b 0x37601b8039014e 0xd740018017047d))))))) (q (q (q (q (q (q (w 0xc09a88308007 0xdc05381fd0556 0x29c06e863f01da 0x224386400383d2) (w 0x29c147800300b2 0x229c25540038006 0xd944224017909e 0x1661628542806f)) (q (w 0x17ea053c117110d 0x99c19340dd87d2 0x223c1c840df8652 0x3de059833f1146) (w 0x7841f4892d01cd 0x89c296852b101a 0x62a080c4cf09ee 0x22ec281410386c2))) (q (q (w 0xf9423684850436 0x40434584e70416 0x1bb444188930086 0x40c46741098006) (w 0x1a2c27381090dce 0x220c44980430202 0xc376820b112a 0x29c3454101899e)) (q (w 0x138427381e30a56 0x121404385030436 0x133c10580b90b86 0xd5426d85ff0e72) (w 0xc37681010dca 0x166415e80e6814f 0x1e9c2a985a70946 0x1384273868b044e)))) (q (q (q (w 0x224c021871f0a06 0x82c44a80f71106 0xc1f28485099e 0x161c164883c81cf) (w 0x142427284e70a86 0x15fc39c84790a06 0x21c30485ff024e 0x22d426d87c70266)) (q (w 0x121407386e506aa 0x1a7431886c907de 0x29c29c80030416 0xcd2043c0030dda) (w 0x9ea053c245048e 0x13341b280371086 0x3de0a3801081cf 0x3aa080c15503c1))) (q (q (w 0x9aa075c307060a 0x1daa075c0eb0c46 0x61c034410382aa 0x79444a8637030a) (w 0x133c07f87fb03c6 0xe3415e81528213 0x14e4236412787d6 0x7740c081270267)) (q (w 0x18c02e82950326 0x2c4059814d06f6 0xc9c195860b0d06 0x4ec171889b02d6) (w 0x76410b80f501fa 0x133c0eb8883112a 0x13cc42a405d813e 0x11c058824a8277))))) (q (q (q (q (w 0x14b41e88538808f 0xfac29c8528829b 0xf141e8832906ce 0x133c27984c908d6) (w 0xcac1e783bf000e 0xdea0a9c09f060e 0x27c07d86830152 0x57e04f81d7078a)) (q (w 0x2cc34180fb0d31 0xcac194815302be 0x54e117809f060e 0x5320acc18302b1) (w 0x11ac294414d878a 0x23b20cfc53902bf 0x229434841a1868e 0xd1c0d084e709ae))) (q (q (w 0x2cc093814c8353 0x27c058868302a6 0x6ec07d83c5099e 0x13cc26484250b7e) (w 0xc840d486451046 0xf3c0dd81fd0422 0xf442678395077e 0x1324093819e829b)) (q (w 0x1c34184f30166 0x56444a80470496 0xefc1e283d1099e 0xca40dd80fb079e) (w 0x139c4384047813e 0x76207dc5050a12 0x11e04f814d008e 0x1c640f483690be5)))) (q (q (q (w 0x1d4c1a387f109be 0x3ec125861508aa 0x4bc38a82bf0012 0x11c09d8007039a) (w 0x6ec0fe821101da 0x133c1ca83bf079e 0x682023c3c5013e 0x73409780df09c2)) (q (w 0x27c07680470f1a 0xf3c1df8395099e 0x226a023c1bb03fa 0x11c04f80df912a) (w 0x5bc1274047899e 0x1e3445b84c8829b 0x17408441538656 0xb4413582b10596))) (q (q (w 0x7640eb8211008e 0x21a405b4109813e 0x18dc0f28303063a 0x4040aa8159045e) (w 0x225404f81d9000a 0x16a080c263099e 0x16e0f28193022e 0x3e434181dd0265)) (q (w 0x6040c2812700d2 0xa5c1b8829100b6 0x10dc027836706ea 0x17444d80b1064e) (w 0x98c080824b1106 0x133c44a80470212 0x27c0ec81d7042e 0x92c183815280b7)))))) (q (q (q (q (q (w 0x11c02d816f086a 0x133c44a809f03b2 0x16c44d832a80b7 0x27c2678047112a) (w 0x16e0bf84a0808f 0x208202ec4870fdd 0x1a61b081e9041a 0x204a07cc3a511d9)) (q (w 0xef43b2410187c6 0x45e2a784d68213 0x406080884b10fd 0x12ac258849b0095) (w 0x3ce26780f28097 0xc9c18183070c65 0xc0c2644133868e 0x13e4264415389a2))) (q (q (w 0x7d40f7852a82ab 0x1ce440b415989ee 0x15b42d6416f8e56 0x616107850882ff) (w 0x1d40fb4193890a 0xc9c26081cc80eb 0x93c192419f8272 0xafc00480070496)) (q (w 0x143424887248343 0xc1438782bd0562 0x13c20d4c3c306e2 0xaf415883c30922) (w 0x1a541008592835b 0x19fc0f4812b035a 0x14d404e87690cca 0xdc4182870f0352)))) (q (q (q (w 0x8242c941a98786 0x19fc0f4812b035b 0x6be04e8665013e 0x68402282f30f61) (w 0xf0c1b884690346 0x131c21289288343 0x6ec0bd81608377 0x16fa0e1c3710786)) (q (w 0x79e26781cd912a 0x84c0e881a10386 0x6bc29a87250a36 0x143404e809f012e) (w 0x226a0d0c1a90786 0xf0c0d083270c92 0x130406f41a986e2 0x334081860a81bf))) (q (q (w 0xc1c26081d9112a 0x124c1168371064e 0x67c39284650a56 0x130429a832d04c6) (w 0x6a41e18371064e 0xa62066c50d0342 0x4b43b64103805a 0x4b623c839f11a2)) (q (w 0x67e27988910a55 0x163209bc097026d 0xd020d0c23d11aa 0x1dea055c30b0156) (w 0x135405785970f32 0x106c3f141a9805e 0xbc22e8190835f 0x7de3e8842c8387))))) (q (q (q (q (w 0x1620fcc71d0a11 0x142425884e507ea 0x1ce424284790e42 0x136430285610bfe) (w 0x8062fe84de80b3 0x87605487c30b41 0x8860bd89090b41 0x1df4111c16b0bad)) (q (w 0x874111422583aa 0x89433042298132 0x13f429c42258006 0x86c0d0423387de) (w 0x88c05481e30473 0x4c4001866106ae 0x175c11c85a68477 0x4c411d8567047f))) (q (q (w 0x8cc38482b50cf6 0xc330822503fa 0x3ba119c4cf06ae 0x19840bd81e906c2) (w 0x1904040809d0f3a 0xdd43d780ea81df 0x2a434182b3057a 0x152412884270cc2)) (q (w 0x1324193832b02d6 0x226c0ec88bf0a2a 0x82407781d70f92 0x4c4267864109d6) (w 0x8cc37580470cf6 0x1e4488861e81d7 0xc1c10c87bf0d9e 0x5c40b585d70eb6)))) (q (q (q (w 0x1a433040ef808e 0x1c2407781d9013a 0x1bac023867b01d6 0x21ec2d340eb8466) (w 0x133c28f85670bae 0x8f439d80fa8467 0x133c2d3821b044e 0xe9407682330bae)) (q (w 0x159c3848131041a 0x18542ee81f68477 0x1bac24383570a12 0x58c0b880ef0e06) (w 0x1c2410683a50476 0x26411481d88477 0x8ee11d867b0453 0x1bac03480470cf5))) (q (q (w 0x1c2411d86610006 0xf6410d81968477 0x109c00280e4832f 0x396264822f0bf6) (w 0x1bac02385490cf5 0x91638586610006 0x1324093815f084d 0x226c3e4816b0086)) (q (w 0x133c32085a1050e 0x49e1f7809d03b2 0x82409884cf047d 0x57e15a867b06ae) (w 0x8fe13e829b06f1 0x9ec074838f0689 0x8fc185836f00fe 0x32c06d818900ca)))))))) (q (q (q (q (q (q (q (w 0x23ec46c87c903ca 0x1404885670152 0x1684021802902be 0x91415a81270dd6) (w 0x133c075823b0136 0x10e1f786410e16 0x39c11985c31235 0x1bf432087c902e2)) (q (w 0x1c2c02384cf0086 0x122c08086de81cf 0x14d427586d70a2e 0x10c37e80e70786) (w 0x392073c70b099e 0x133c1f1887f060a 0xcb2072c4eb0a6a 0x1e8c330809d06e6))) (q (q (w 0x1b7a075c3c3059e 0x27444d40e581ca 0x119c26487a30cc2 0x1bd41a980eb01ca) (w 0x9ec3618213006e 0x334275851b0a2e 0x1bf432083c30a6a 0x11c33d84cf0086)) (q (w 0x86201bc0e70e16 0x25c2eb817b01e6 0xdc07781d503b2 0x1baa01bc70b008e) (w 0x33610c8037044a 0x3962d886150325 0x239c040822303b1 0x1fb405486f501ca)))) (q (q (q (w 0xeac06682270f7e 0xc330870b0cf6 0x8a438480370dd6 0x1bac00186610e16) (w 0xe5447840cd806e 0x20406280670822 0x175c0ec82210f32 0x33429a84cf0446)) (q (w 0xc242d086f5069a 0xc330870b1106 0x10c37e80370dd6 0x2443de40e58c82) (w 0xc2401480e501cf 0x1bf432088830b42 0xc330870b0086 0x9ea072c0370dd6))) (q (q (w 0xdb41f2833d0046 0x36c14c4023815e 0x33401180e481d7 0x198438580430dfa) (w 0x8e01b86eb0006 0xde10584871099 0x233a021c3ab11cd 0x5bc2ff40cd840e)) (q (w 0x3be1b7878a81cb 0x15ba080c4e70199 0x133c32441278b56 0x11f4254415f912a) (w 0x1534009842a840f 0x8961cd82608447 0x1182114c44104f5 0x110413e42338882))))) (q (q (q (q (w 0x8fe20d80228477 0x109a122c4210045 0x110439a42498882 0x98e228802284c3) (w 0x128a133c4570045 0x134c011426d8882 0x9f622e802284f7 0x8a143c45b0045)) (q (w 0x604011428f8996 0xa4621180228303 0x8a14ac49d0045 0x1164011427784ee) (w 0xaae3f98022852f 0x8a089c1130045 0x1eac01142ad889a 0xafe43e8022856f))) (q (q (w 0x8a160c5a90045 0xb7c01140318062 0xb262278022858b 0x8a167c88f0045) (w 0x1d9c01142d588a6 0xb863dc802285bf 0x8a171c7510045 0x1e8401140218042)) (q (w 0xbb647b802285d3 0x8a177c8df0045 0x22a401142f38f6a 0xbf62a9802285eb) (w 0x8a184c4410d95 0x1fdc01143218ef2 0xcf649380228673 0x8a1a0c4410ee9)))) (q (q (q (w 0x70c011413b8276 0x56622081588387 0x8a0a9c1530045 0x16c01141af835e) (w 0x16e22081ee8047 0x24320f7c4411221 0xabc15c82bb099e 0x18ca1a7c15f09d6)) (q (w 0x1b3c34b435990ea 0x94415782b90576 0xabe0af85bb049e 0x18ba15dc34f0b75) (w 0x93c126834706b2 0xd3e05c85bb02be 0x182c15783950291 0x5260af80030c06))) (q (q (w 0x172c095820d0481 0x1cbc39c81491076 0x7a400186090bfe 0x5260f4834f09b6) (w 0x5260a482bb0bed 0x13a157c35309b9 0x57c115404f82be 0xaee0af86368457)) (q (w 0x93a1a7c15f0cad 0x57c3c9424f82be 0xae60af82b886b3 0x92a128c15f04a1) (w 0x57c442424b82be 0xe160af889886f7 0xbba1c4c15f0f39 0x57c47942ef82be)))))) (q (q (q (q (q (w 0xbce0af82f2871b 0x210a19ec15f0679 0x57c0a6439182be 0x16dc39b8838829b) (w 0xe6e0c081c282bf 0x165a1d8c4cf107d 0x13221ddc1a90452 0xf2614883bf84f6)) (q (w 0xb121e7c16d0389 0x9ec0c082df060e 0x1b60368928858b 0x5e21e9c36710b1) (w 0x19dc35883e98412 0x1b9c28786fe87d7 0x6b21fac65d0006 0x7a41fa86770d62))) (q (q (w 0x1a643a241ad8cba 0xfd637f8217103e 0x6da20dc7850ac9 0x9cc0bb819d0932) (w 0x1afc2bd85950abe 0xa642e385c50b92 0xf7c092825304be 0x1d5c11e83870e7e)) (q (w 0x16dc397872b115a 0x17f430485ff0ea6 0x1c442fc82fb09ae 0x2bc06280670de2) (w 0xa402f821b0146 0x169c3cc822100a2 0x1c040bd84cf0b42 0x27400586e7029e)))) (q (q (q (w 0x1b442b381d90102 0xfd433b86390d4a 0x84c34781fd0172 0x2e37f81ad0836) (w 0x32c1a381230341 0x78c014821b11f6 0x2a400884cf0b42 0x106c2bc81d103fa)) (q (w 0x23a2005c00b035a 0x85c35c417786d2 0x6b61d58506833b 0x9420dbc23f0991) (w 0xaf4419425f883e 0x20a0dfc1bf125a 0x2b40df861f020a 0x89c3df80f30fda))) (q (q (w 0x139c008868f099e 0x4600584fd09c2 0x3ba041c1710bd1 0x231414c871100ca) (w 0x94c14183470d7e 0x111c21584d704e2 0x17743a984150052 0x140c30786150e6e)) (q (w 0x5ec04186fb090e 0x82c0b981810b42 0x1c42041c0110016 0x1d4c26b8347118a) (w 0x4400580cd0c2a 0x79405780f30d1e 0x4638084cf0106 0x334041c71d0b49))))) (q (q (q (q (w 0xc37340ad89ce 0x4432e879b019b 0x1e7a082c45f083e 0x7a40dfc4d90256) (w 0x4c1d583d48507 0x10b428488d10c26 0x12cc3c387390856 0xe1e26c87210bfe)) (q (w 0x83c08286fb03d2 0x4432e86d10d4a 0x41613f800b090a 0x83e00881e90cb9) (w 0x139c3478923010d 0x197427e87210e02 0xfd600584850022 0x106e00584fd0f95))) (q (q (w 0x41433b820f07ea 0x1a3a082c0050af2 0x158c49181fd0e46 0x3b41f543f58016) (w 0x332210c0110cba 0x1fd42ff873907ea 0x15e42108677041e 0x1408286bf0c56)) (q (w 0x2c24280110cba 0x44001865c819b 0x1d8c1ca8132820b 0x135a099c12b07d6) (w 0xbc2107c4b310f2 0x5fe161802702fe 0x41437380470e01 0x19740f4813287d7)))) (q (q (q (w 0x248400584850022 0x106c06681050dce 0x1efa005c3eb0cee 0x133c0ac40118152) (w 0xd1c14f40cd844e 0xb6416e8442820b 0x5661a988d28267 0xa7e1b081350a89)) (q (w 0x4ca1f5c35f09ad 0x1cdc19883f5896e 0x1054099441b8b6e 0x108e20a85e28843) (w 0x20aa213c3a1105d 0xa1221ac35f022e 0x1b221bc4d71116 0x1b626284ed09de))) (q (q (w 0x56e14f836102b5 0xa7e00480070b11 0x2a1b8c3710015 0xf0c00544418a6a) (w 0xdce1b9800a8787 0x2a200c4010015 0x50c0054145828a 0xf161e2800a8287)) (q (w 0x2a1e3c3c70015 0xf9400543c18782 0xf8e1f1800a87cb 0x2a1f3c3e70015) (w 0x101400544038806 0xbde17b800a880b 0x2a203c4070015 0xdac005437786ee))))))) (q (q (q (q (q (q (w 0xdb61b6800a86d7 0x2a1b2c3650015 0x102400543b7876e 0xee61dc800a8813) (w 0x2a09fc13f0015 0x51c005413d827a 0x1046208800a828f 0x2a205c40b0015)) (q (w 0x103c005440d881a 0xfb61f783ec8017 0x52a207c3ef0a71 0xfbc1bc414b87de) (w 0xf2e1e183ca86f3 0x252036c37100d9 0x6429e409581c6 0x38e10588208033))) (q (q (w 0x20ba1c3c47d070d 0x146a1f7c5d5072a 0x1b6036844d8786 0x146c16983b9053d) (w 0x56e0f4815a853f 0xdd41b882d38caa 0x11463718328889f 0x20dc0a988b50d99)) (q (w 0x1b40ce833d03fa 0x19540ad84410786 0xa8c01f803d0076 0x1b8427582a9054e) (w 0x1d1c00e406d889e 0x676227815b8786 0xbe40518919019d 0x173c2db8331066e)))) (q (q (q (w 0x20dc0ce813107fa 0xb6c16c82d7042e 0xa8c01f803d0076 0x27417982a9054e) (w 0x67604e81d7089e 0x9dc18182ad08a1 0x6741a8815a855b 0x27409c82ad0d9a)) (q (w 0x1b6370844f00da 0x76416780a90709 0x67616e884e8273 0x4e600181390ca9) (w 0x58c0ce84810bd9 0x104c11f86d503b2 0x1b2409c84eb0992 0xb5209cc6e100da))) (q (q (w 0x5ec0c742ad84ee 0x110414f81d10046 0xc341a682bd0ba2 0x44c17c82ad0d9a) (w 0x26441b85890522 0xec16d80810122 0xa9c151803f007a 0x195437084eb0552)) (q (w 0x8e03686c90006 0x4e2036c2b50cdd 0x8e13d827d0046 0x1692089c8c50ca9) (w 0x1adc364881b0a9e 0xfbc28e41398046 0x10d426b84750c0e 0x8c35b844106be))))) (q (q (q (q (w 0xf0a14fc6e109d6 0x146428d8475086a 0x8c35b8139053e 0x5e209cc6e109d6) (w 0x20dc0fe812b06c6 0x8c35b8139042e 0xfc01e82a3054e 0xcda09cc2a90076)) (q (w 0x240c05186cd06a6 0xb6c16c8181059e 0x1adc40d85eb0b6e 0x8e09c86550046) (w 0x16dc39b83f511a5 0x17f426b413985b6 0x1b341a98139053f 0xf8432a41398046))) (q (q (w 0x10540b9882903d2 0xb6426e81330892 0xfc01e803b05ba 0x8c15482a70546) (w 0xc9443186d48267 0xdc41e1870f0a2e 0xcc436482f9096e 0x179c3c3859f10b6)) (q (w 0xb6c16c81330bca 0x1952099c44109d6 0xd341aa86c902b6 0xb6420d415b868e) (w 0x17f409942d585b6 0x4e435b815b05aa 0x44a099c0230d9a 0xb54100411383d2)))) (q (q (q (w 0x4ce09986e08273 0xd3419885b7053d 0x806364815b85f6 0x151432a813100d9) (w 0xb5409c85cf03d2 0x4cc36683510046 0x1b241dd865480db 0x1b4011835706c2)) (q (w 0x162209cc4df0267 0x19bc10b86990f0a 0x181c2ea85450262 0x112a09cc1330272) (w 0x173c26487370826 0x16243ac830b0072 0x1e64364883702e6 0xeec05782b51206))) (q (q (w 0x4e40f4865509aa 0xb6c16e82d90266 0xa8c01f803d0076 0x1b401182a9054e) (w 0x5cc1f086b68267 0x1d4c41484490b4a 0x17ac2f784150e6e 0xc32a84af10a2)) (q (w 0xd043d483c30d92 0xf9429685290392 0x1b8427584cd0882 0xec16e82d905ae) (w 0xa9c151803f007a 0x8c099806d0552 0xb5c23e84228047 0x8c36e82dd05b2)))))) (q (q (q (q (q (w 0x18142b0881a80db 0x12a2089c11309b2 0x158436c82850e2e 0x181c30287370b02) (w 0xb6416b84d70bfa 0x219c32a413385ba 0x4ce0b8813306c6 0x1b5209cc3e50dc1)) (q (w 0x18140998561040e 0x195435b81e909b2 0xb7416b837306e2 0x44e08980230dba) (w 0x99435b835f086d 0x44c16c82d704a6 0xc0c19886cc8267 0x19bc04f832b05f2))) (q (q (w 0x17541fc8395074a 0x135c2fe86070b6e 0x44c16d82d905ae 0x1952103c0230dba) (w 0xd441b080551192 0xfc01e803b068e 0x44c15482a70546 0x4ce0998265840e)) (q (w 0xc9a08bc1170339 0xe94337809f089e 0x44c01186dd072a 0xc0c09d86e2833b) (w 0x1b8402a828f104e 0x10d403683510d6e 0xec132847d022e 0xa9c151803f007a)))) (q (q (q (w 0x8c36e81130552 0x45a036c1330daa 0x44c0d4865506c2 0x81a09dc1330daa) (w 0x44c09d86cd06a2 0x1a0c46085ce8353 0x1d1c1ca838b105e 0xb6c16c83750126)) (q (w 0x6741fc42658226 0x131c16d82d70b9e 0x4ec366835100da 0x994169419d8226) (w 0xa4412285890dc6 0x6a40ce87370842 0x44c09d86cd06a2 0x1b603681330daa))) (q (q (w 0x81c30382530fc1 0x1b435b835f09ae 0x1b608982d905ae 0x1b3416c82db0402) (w 0x5c42b340218042 0x4ce00186548227 0x8603686c90042 0x1b414381710c75)) (q (w 0x109a010c021047e 0x1b7403686c90fae 0xd5c09c40238046 0x1b4364834d00aa) (w 0xfc01e82a3054e 0x9dc3fc82a90076 0xd6c02a86550d6e 0xec1a3834d06ba))))) (q (q (q (q (w 0xa9c151803f007a 0x45c03686c90552 0x1622010c0210daa 0x4cc26a80af0f32) (w 0xdac03686c9067e 0x19541b687f88077 0x1b2401d82290006 0x8609c802100da)) (q (w 0x1b24010815b0d99 0x8616c82db00da 0x1b2401083570045 0x58c46e402180da) (w 0x39426b40238a12 0x3e201dc3570742 0x14c01a403d89ce 0x95c0b481ab0962))) (q (q (w 0x121428184b50632 0xe9c08a85770aae 0x7f423c8815044a 0x7f40b783ab0042) (w 0x15fc0a784290a3e 0x17fc39c872b0c12 0x20426b86050ac2 0xfe17b8298806b)) (q (w 0x1cfc1d1825306ee 0x604171405391ce 0x604189827880ab 0x8406a406d85ea) (w 0x396010820481ab 0x10207cc0210971 0x842a340418042 0x4560108114822f)))) (q (q (w 0x11da099c0210b29 0x842a141398042 0x15e01080568277 0x4b20a7c0210e4d) (w 0x8402c412d8042 0x86010838680b3 0x4b20adc73301c9 0x15842558059036a)) (q (w 0x12142ff86050e72 0x1661058241020e 0x3e2096c33d02a5 0x1c3a07cc0270ada) (w 0xa9c305076e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,696345),(3,128657491853459),(4,128657491853475),(5,9445732883617782431840),(6,122606016749714),(8,140200283152531),(10,812168458122259784092505800708),(11,202327052812398),(12,2435177404755278446596),(13,196819494387719),(14,118761551241362),(15,16913178685),(16,37782658429555512120377373),(17,14020192097490835308581),(18,13134545706773861965860),(19,11953868503918762827780),(24,74357387415896648360018022),(26,69217017482610619426971721),(27,1711563579859968068),(28,16980598869),(29,563003285440004116),(30,4612122915973781479453),(31,65289410742128094764662880),(32,1823983139865886726),(33,12544348967910376710164),(35,17114505373),(37,7464194160325682136726102423568390),(38,12986944727638819971089),(39,11678236816),(41,56496267075459760903946180644961493012),(42,135255904002150),(43,1842025576995758086),(44,933503508298810254692115218438),(45,16040419431),(46,14021128846212858347556),(47,127554490237073),(48,127557375934609),(52,68725986533401),(54,125907504357478),(58,9224227824150619791507),(62,77682892889250832248914078),(65,25569173577),(67,1148556457672114201),(68,17047724189),(69,911156513453286652622422654992),(70,954866485968445524),(74,1139548157430431931),(77,17181942011),(80,954852741670437013),(82,116560850264148),(83,1540279456911351830),(85,9076770979995400216723),(86,68725181587515),(88,945843343459516563),(90,14429962399),(91,963857191877664914),(94,25300942949),(95,9408915967109792170171),(96,1135011022429692053),(102,1153061704957386855),(106,386576056282922745696479318973018689110022),(109,9445872513899271192773),(110,9408979008708549451930),(111,14295916692),(112,4161241144),(113,563003285641297945),(114,1783450743219552262),(115,87971199082632),(117,42540427933785968189895573222295388296),(119,968384431541919880),(121,17114292390),(123,139648782508177),(124,262470492258837264976979705860),(125,14020552418997270446140),(128,25502392379),(129,7969930299079227113617),(130,8560226109437932273753),(132,9335106465120168116248),(136,202316918300745),(137,15369183379),(138,1837526928123854914),(139,1841997538375368710),(141,7969957324525483360392),(147,1607853794636111932),(148,1135010471063265404),(150,9224362947534483267686),(151,1053963823134769180),(153,1769972933713297474),(155,972894631594885267),(156,118790096313830843708096548),(157,262472305979671137239836409884),(158,88521357631584),(159,88521357598816),(161,88521223381088),(162,88521223315552),(163,88520954880096),(164,10872832025),(165,725166411895406689),(166,125908242702482),(167,262470491963644302907209203716),(169,8449595192838920413280),(170,1108014716117729467),(171,9298212976966775767068),(172,12618036868861838114889),(173,163421989087109479419942584324),(175,124825391300854247118389270),(183,126035128795223068785475604),(186,161631296610338),(187,118211795427476),(188,48382538416153),(191,29017319088586640263872516),(192,1368166),(193,140204578537635),(194,1711436585126035485),(197,25569198136),(199,127555027124388),(201,208915598639133),(203,552178987308248930996011335712),(207,9445881518899972423870),(208,48382672863264),(214,309521885785481981305291243549),(215,129757741351014),(216,13208364209366475726895),(219,1126035162142490726),(221,68614657812426118185689251),(223,32989107167257),(225,905314795573682278),(226,1139539913710534820),(227,9445881521099733590183),(230,137455463579794),(243,140204511084690),(247,125359560679527),(248,1144049560651800739),(251,107599010118164715204706340),(252,1697925786243924028),(263,554002134573187108),(266,1139514070085877788),(270,1148504226911125651),(271,1531327233573707861),(272,1148514673009909913),(273,107598382906348211345489925),(276,13423403111),(277,140200551866512),(281,128108407095399),(282,3448888),(283,4783844718827385991529109553223353022906834964),(284,105009266524192),(285,14362927207),(287,15369789542),(289,195720318328899),(290,15772442726),(292,1053967672365301863),(293,13221773458),(294,13355991186),(295,14161297554),(296,15235039378),(303,15369789586),(304,1053967672365326439),(305,1071984267951915110),(307,9076870065234516426854),(308,116561924391109),(309,125358017413317),(310,131407344418919),(311,1053962173263970376),(314,179226167279687),(316,14362935495),(317,2023526),(318,15638012006),(321,4026769433),(323,15638241382),(327,17114783846),(328,15235047526),(330,140203773485158),(331,1031442525658071142),(335,3375192),(341,1031421082832502886),(342,1044953324540158054),(343,206714025091128),(347,127554355789926),(348,14698168466),(349,17114325136),(351,9076829499850306502758),(352,1108011415703437414),(354,1126025815219634278),(356,9076870065235590168678),(358,8412688192243150422164),(359,1228902),(360,125357748953229),(367,137454323122278),(368,1148547110884655206),(370,8560226109437932273733),(372,139650460311654),(374,125903880388710),(375,15234908262),(376,12396644407632368042000),(378,15369551974),(379,114912455172192),(382,1556582),(388,1067478471247413351),(393,14429765779),(400,4990062090267444351976442084081686),(412,138004682448998),(415,122060287959187),(416,131407545745511),(417,9371653138705099194453),(421,12618036868861838139465),(423,12819243169),(428,8560262138232535400584),(434,119311441764448),(437,119311441666144),(438,119311441272928),(440,119311307448416),(441,119311307055200),(443,119310501748832),(444,977398781112287329),(445,990910679573217442),(450,14161322130),(452,1126035161068355733),(454,9076829527340513542297),(456,125908578640073),(457,135250735972496),(461,110511925698662),(463,1711436583984922653),(472,140754603065531),(475,121510733455456),(476,139103053766752),(479,137454121795686),(480,121510330736736),(481,139103053717600),(482,121510330343520),(483,139103053652064),(484,137453047668838),(485,1139532208202743836),(487,1139539913710534819),(489,990910129817329860),(490,14647093138680357363716),(491,53332220018713),(495,12544182333624451440660),(496,125907571622041),(497,140202699612256),(498,140202699579488),(499,140202699120736),(500,48380659343385),(501,25233727561),(502,1144036915529629793),(504,1657384043010580513),(512,122610379333728),(513,122610379268192),(514,122610378874976),(515,122609573568608),(516,141302076547168),(517,9445732885817342951520),(518,8191345279406278180960),(519,17249042529),(520,9445723876418527690848),(523,1603340848153272388),(526,1062978720246833316),(541,28187435116),(544,141304359002208),(550,9445872513898264363104),(569,1112518866104737967),(572,208915598762044),(573,11806195463340117172249),(575,1062975419295498403),(583,16913375460),(594,1108004265857826964),(605,1896082519909613618),(625,990909030103941189),(634,1053962173263577112),(640,126036014387568390133448789),(645,16980599013),(646,2072827),(648,486445391383560228),(663,1153061708313116862),(669,207996898847158477818741964804),(671,1212453),(672,1612349146651205702),(676,6509797401),(678,486445391383298084),(679,3088753),(680,3547417),(682,3318025),(685,17047396540),(686,3481929),(688,3481969),(691,11007107219),(693,5571313057815966457876),(694,3252549),(695,1711436586065633340),(696,3416349),(697,3547421),(701,3252519),(703,3547437),(704,3514697),(705,3383611),(713,4026990624),(720,17114013840),(721,109962035609672),(722,25233629257),(723,16510337187),(727,13208332681419566948390),(728,3449173),(731,3383639),(733,17046978706),(734,125355198398564),(737,135254292848792),(741,89070912028700),(746,3514721),(749,128655344148651),(750,3449189),(751,563009333223882812),(760,117658617004118),(761,89070643593240),(762,396349756315770905),(764,15638118599),(768,202317388062793),(769,116559105376340),(774,1053962173800874068),(776,3121240),(781,1067470223769706644),(783,140200283291802),(788,109961364119641),(790,117661167190105),(797,8560320698774942449828),(799,12483526717),(808,12987512183940916641824),(821,1053962173263609884),(824,75565759788165166951235735),(833,959351393092796563),(844,12617752723),(845,1603336998385950756),(847,139654017663153),(849,90719911034904),(851,1612345298226036774),(853,24698019948),(858,963857191877664917),(873,1126035162142490787),(877,9445881522747860492493),(905,117657945514073),(909,104464209068176),(912,563017030878855224),(916,13134568225872584286281),(917,3416405),(918,15369470115),(919,3547457),(920,3481957),(921,14647012050793696116740),(923,3383655),(924,3416445),(926,12544673261168609632338),(929,1860053722890649650),(931,990910679572750483),(932,9076798002144061595846),(933,1108003167218630805),(935,1697917539571220518),(937,3449209),(939,12617969311019002544150),(941,14295728275),(942,563017031013466172),(943,107606942218116409842016276),(944,4612172460519364100125),(949,1108003167218630802),(951,463926291520225316),(952,14295728281),(958,12617719955),(959,117108324352147),(960,208915598770235),(961,1153060609606779037),(962,1540259),(963,3416421),(964,3088741),(966,1148553160682152146),(967,12752019606),(968,37178453904783914190938180),(970,1153061709118554302),(971,1603338098971279396),(972,16510115990),(973,8560320698775009566884),(977,102260487200793),(978,3407960),(982,1153060609606656197),(985,127558718087304),(989,116561655046169),(991,17114292374),(992,116558433886297),(993,707149264204234897),(995,48382538612768),(996,1876116),(1001,12101460469257547055121),(1002,12617996333166656921622),(1004,860289793879400594),(1005,950371684984594581),(1007,1603340847884836900),(1010,972888031169290388),(1011,17047191705),(1012,1139531116543770772),(1013,563017030409322556),(1014,14429962393),(1016,25233727575),(1020,999917878962077849),(1021,119859250946199),(1022,135251071541395),(1023,1062975421309067428),(1024,1153061708849987774),(1026,12544213862120780636180),(1027,972895731106496665),(1028,117657945448533),(1030,135254360178835),(1031,1031417784297619619),(1032,9408965512754617630815),(1034,1531272257522393108),(1036,1612349146651205670),(1038,106389051208818866430148639),(1039,139098758225944),(1040,436897546393550873),(1042,119988322832710093093519364),(1046,1531274456747122755),(1056,4612235514213554421796),(1060,25233645641),(1063,24696963173),(1067,534852968530387177594783252633),(1068,990910679707459780),(1069,12617996333166656921670),(1070,125359158362309),(1071,175930249560120),(1072,175934679556156),(1074,7221072671868525058069826462589026),(1075,14295531673),(1079,1765463836863447070),(1083,972865491113812104),(1088,905319193217540233),(1089,2089135),(1094,17047003282),(1099,4381527900319562712592896832061500),(1102,117658818330710),(1103,175926021685273),(1104,13208332683068834390054),(1105,122060220711059),(1110,1540282755446382614),(1111,140203705983071),(1112,138548666662969),(1114,47832782577689),(1116,1053967671761666148),(1118,28253552696),(1119,16980074644),(1121,116559306702932),(1122,14497259673),(1123,738673910094446649),(1125,954852191713271892),(1126,17114063001),(1129,103366958029716727928602697),(1130,3448920),(1131,1540314091997552725),(1133,1139545958205636761),(1136,119308018720919),(1137,7379400247656378327068),(1138,2793560),(1139,1531274456680013844),(1140,118761685459092),(1141,16980074660),(1146,846815067318801235305653002262),(1148,436900847076180000),(1149,118757524660360),(1150,175926021431313),(1151,138549539258492),(1152,16980418747),(1153,14429765785),(1154,12618253038345417039942),(1157,139100771557400),(1163,959355791273533464),(1164,68916741670855885104251017),(1166,14295720093),(1167,8412688192242478907539),(1173,138548666146840),(1174,16040419495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2483649,get4 s2483649 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2483649 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146a0b4c38f07d9 0x85c339419d8796 0x15613d80548353 0x80626683e50a59) (w 0x230c0e188490d75 0x79448180a90dca 0x9ec0c081e90cb2 0x81e13d87fc840b)) (q (w 0xefa112c20d08f5 0x95e21687df0826 0x14b2132c3e50675 0xf5a13bc22f07ce) (w 0x19643e082a383fe 0x74c10e88c2854f 0xa9a154c6730132 0x7fc14142b5814a))) (q (q (w 0xb563f686e485a7 0xb5e16980a50cb1 0x672154c2a90ddd 0x185408086ed0136) (w 0xaa432c81e9046a 0x53a0cec2b505ae 0x230a06bc0d701b2 0x21a06cc1d50d32)) (q (w 0x21e0f482d30352 0xb2410284950179 0x60405480af05de 0x5cc02f414f859e) (w 0xa0413f86a70466 0x12c40b1816702fe 0x1e1c2b087df0856 0x17f42ff86050e6e)))) (q (q (q (w 0x5fe20a80510902 0x8cc033809b01d5 0x63c0c6823b0432 0x77405788c30132) (w 0xd1c06888fb01a6 0xa40a7817f09ae 0x133c15d822d028e 0x1bbc043865901c2)) (q (w 0x7f40f586e90436 0x2a430141a9833a 0x1bbc26781e30b4e 0x1362102c1e90cb2) (w 0x196417e85a102fe 0x1ba410286ef010e 0xb52043c1a9033a 0x1e520bfc7c106a2))) (q (q (w 0x213c377809b092a 0x1ce42b081010dda 0x5fc26b85ff0c0a 0x76404080d482ff) (w 0x58c0b2849b07e6 0x1f7c26b884f0962 0x1e1c3a98561029e 0x16342c780510ae2)) (q (w 0xaec26780e10b16 0x4c43778659047a 0x1bb410b86730a92 0x1ba424086310d3a) (w 0x232a06ac21b03fa 0x1f0405788e90f32 0x1b9426b84d5068e 0x40430a87530fe2))))) (q (q (q (q (w 0x674374817f01aa 0x1e40064087810e 0x1efc400805b0c3e 0xbf437783b1099e) (w 0x3411386ee801b 0x36043868b0422 0x1bbc11380cd05f9 0x3600680870d16)) (q (w 0x16e0b38259085d 0xf941af813111f1 0xf1c306408787b2 0x1f0441040cd8772) (w 0x1cb404640d58172 0xa1c13f863a811b 0xaaa070c171047e 0x98c14784650d3e))) (q (q (w 0x6040c8828d0582 0x8fc143843d035e 0x3407086bb02e2 0x142c1e5878281c3) (w 0x514027414f81da 0x15843558528828b 0x1b942c783e5099a 0x1e8c09583550482)) (q (w 0x1c6a0bfc6ef01aa 0x11402481c10186 0x1262ed81a3031a 0x30e15982690389) (w 0x5ec1f0880f0092 0x23410987c90c06 0x23600681710ace 0x145c22f841d0199)))) (q (q (q (w 0x5fc3d184750f76 0x7fc06a814f0ce6 0x142c0b888eb0d16 0x23432c81e9001a) (w 0x2bc05f826c811b 0x19643df88830762 0x2fe07086ef03d2 0x1824397805910bd)) (q (w 0x304052405989b2 0x2fc052c6590f92 0x234376805903d2 0x36318869d001a) (w 0x23616780a905d9 0x13a05fc3c30a2d 0x2a404787c30162 0x2c60b88866811f))) (q (q (w 0x1241598269079d 0x1c34480817b02c2 0x5c420f81d9006a 0x117c363835b061e) (w 0x18ea01ac1130b76 0x16ec20f87b3005e 0x44c0b8830f006a 0xd443386ee806b)) (q (w 0x1584088403582e2 0x1b1c42480498c0a 0x5dc1b983750df2 0x27401a8707118a) (w 0x6b424387908183 0xd438382550756 0x7f406086ef06b6 0x20c28140cd8fce)))))) (q (q (q (q (q (w 0x84434a84e7090e 0xd438380cd0cfe 0x1f9c0fe80c10dde 0x60410385ba8107) (w 0x169437740cd85d2 0x95401b40e18182 0x30437780350e0e 0x4462ff87390f0e)) (q (w 0x41ce83a90229 0x10640078085062a 0x1d7c2188417096e 0x12041ad82550856) (w 0x1c343f382170cfe 0x17fc39587870222 0x1c1c359864701c2 0x606086ef006a))) (q (q (w 0x3e01a84810e0d 0xada070c7870f49 0x10c420a816304fa 0xbc01a87070856) (w 0x4363800f01c2 0x3041a186ee8223 0x8e01181f6822b 0x32c0a7c0f70725)) (q (w 0x2040ec888d0152 0x45433f83a311ce 0x1bbc1bb836f0df2 0x4363802f0182) (w 0x3bc057814e82ef 0x12c4173811b01df 0x135c3028561001e 0xbc088825302ee)))) (q (q (q (w 0x3e47280010d8e 0x4363802f01dd 0x1bbc007834d0df2 0x129c43240018182) (w 0x1354000400f85ce 0x6e402981ca81df 0x2640c681610cfe 0x7640bd872b0102)) (q (w 0x135c44685bb0bfe 0x425f823b11f6 0x3bc37c834d005e 0x413d80c10dde) (w 0x58c240825680a7 0x1e1c473808103b2 0x19fc2ff83a30e56 0xdbc37c811509ae))) (q (q (w 0x1bbc029834706ee 0x130401a87070182 0xa12029c001097a 0x16042218729094e) (w 0x17fc30387370f0e 0x9cc20a82550bfa 0x33426a86f909ae 0x1bbc1ad80350e0e)) (q (w 0x1c343f382130182 0x402986c70106 0xd60c587808003 0x1e3a029c4870a11) (w 0x1634112821b0ad6 0x20e0f4812b117a 0x7a404183630041 0x2042ad81fd0d66))))) (q (q (q (q (w 0x25c0a4809f0cfe 0x199400186ef03b2 0x22d437c40218002 0x8438381f109aa) (w 0x27c04b867f0292 0x1bbc2ad81fd03b2 0x8600086650006 0x1cbc48e82250cfd)) (q (w 0x136c01a86090d2a 0xc4c10d86f906aa 0x7a42a6818105fa 0x433280030dde) (w 0x1c1c243888d02c6 0x164a010c02102e2 0x19fc09581fd03d2 0x156c010870d0112))) (q (q (w 0x433280030dde 0x6f415f818e8003 0x15414382c5060e 0x8613d818105be) (w 0x231201ac45f0f35 0x20e325805586e6 0x226017837501a5 0x854325890b0c99)) (q (w 0x193448e864a8183 0xddc3f240cd8cb2 0xdcc1e1874681df 0x456183824e8223) (w 0x13a08dc23b0119 0x99209fc147027e 0x53e1b28303099a 0xd4c139815f053d)))) (q (q (q (w 0xbc1bb80d082bf 0x135c259874e82ef 0x5ec0b5819082ff 0x51c01e86848317) (w 0x32c3df866d068e 0x34a01ec7c3019e 0x1e3423f87db063a 0xd3c2ed82b308d2)) (q (w 0x168c2d3880f01e6 0x133c0c681910466 0x5ec2d1418f8d8e 0x5ac2d1418f831e) (w 0x6a601485a0833b 0x1b1c0d4819d031d 0x4040e286c4831f 0x17fc159873904d2))) (q (q (w 0xd3440784d70bb6 0x3cc35e82330d0a 0x5ec11089030322 0x63c35d819d0b46) (w 0x3a20c7c6c70352 0x4436282530fd2 0x58c07b803d0f2e 0x7f407a81d90296)) (q (w 0x135c2ff87870eb6 0x33c087834706e6 0x2a404986830196 0xf60c781130d82) (w 0xe8c2ea86511145 0x51c336860706f2 0x32c10e84d70246 0x8a447d8091068e))))))) (q (q (q (q (q (q (w 0x1b1c2d086bb0152 0x1b1a01ec18f007a 0xf601e80290b42 0x89c00885a70be1) (w 0x17c2067c6f9099e 0xf3c37b40f58226 0x1af418780ad04d2 0xc7c06940ad8566)) (q (w 0x1b943c6843f063a 0x68c0318469015a 0x1684441880f031a 0x5ec0b6841f0352) (w 0x1a3437c84cf01ea 0x1ecc07a4063819e 0x18e031802f08be 0x45c02b83dd07f9))) (q (q (w 0x9d42cd859d0272 0x175422284470936 0x181c0b187370f0e 0x6540b985fd0bfe) (w 0x19c03084d70dca 0xd1c1ba837705ce 0x8ec20a829d0536 0xbc13f86a10c6a)) (q (w 0x1ff444e406180a2 0x133c03081810386 0x168403186f30df2 0x1241f540618df2) (w 0x1684014818a815b 0x51c07340cf8df2 0xa435e80ad0be2 0x33c37c85a10de6)))) (q (q (q (w 0x18603080cf80c6 0x149444e816103cd 0x68c17780f58592 0x1ff444182fd01e6) (w 0x1be4267818105c2 0xa6207bc0610bf2 0x22740c6806711c2 0xbc2fc85a103ca)) (q (w 0x18403180f70466 0x43e37c84cf0ffa 0x15c37283971039 0xdd41bb8133022e) (w 0xb0c2cd859d068e 0x125c24d8275001e 0x2064223842b0962 0x1cdc3c385d50ac2))) (q (q (w 0x17f42ff86070c0a 0x9fc20a86a10c6a 0xd1c47d85f080af 0x5cc0bd805709ae) (w 0xbc2d0810f00a2 0x1be424080f70466 0x18c37980610bf2 0x139c093842a80c3)) (q (w 0x135a07bc41508fa 0x23ec1a3848100ae 0x5cc3798189019e 0xa402881810476) (w 0x15e03186f90b42 0x159a049c0930d05 0x15e030824b00ae 0x133c3fe824b00c1))))) (q (q (q (q (w 0x3d202bc6f900ae 0xa4416482950346 0x133c44185a7000a 0x15c0bd86f901e6) (w 0x3ac1fb8440819f 0x8f425884d70526 0x17fc11980c5013a 0x5ac0ec872f0bde)) (q (w 0x17743c384eb0316 0x3dc21586f70bc2 0x86c3cc82530902 0x1a3420a823b0b4e) (w 0x5ec0d484cf01e6 0x33c37c806100ae 0x1a3202bc0630de6 0x1be40bd80f303fe))) (q (q (w 0x236c37b406180ae 0x1840ff868d0416 0x15e37c84cf00ae 0xe3c0b487bf01d1) (w 0x23c03f88a30232 0x23a41b680af0616 0x18e3f6805680c3 0x1fe014814701a1)) (q (w 0x23e09082290ff1 0x1fc1c9804f02ee 0xdb4481817d0302 0x18c02b84d5015e) (w 0x604047804e80ff 0xbc014890302fa 0x18c02b80af01a2 0x1e6447d824c811f)))) (q (q (q (w 0x135405788e90192 0x93a047c057011e 0x1e6404788070156 0x23e02b84d5015e) (w 0x1e64262830b0399 0x2ae02b84d5015e 0x2ac1a280870001 0xe8c02b80af09aa)) (q (w 0xf4167408780fe 0x23c1b780af010e 0x2643e1408780ae 0x21c1f685cb0576) (w 0x1fc3cc86030572 0xd14090808f06d2 0x15c05784d50156 0x244030408780c6))) (q (q (w 0x18c043831302fa 0x604481406180ae 0x23c1b780610452 0xfc43ea405780ae) (w 0x18140d085b70ac2 0xd2426b84810bfa 0x2014099886e80c3 0x9c4482406387be)) (q (w 0x22040a3803f01a2 0xd940964087809e 0x67c03e8532811f 0x3a43bf81dd0166) (w 0x132413082bd08d6 0x11c26784eb117e 0x9140aa4047860e 0x2ae20f803480fb)))))) (q (q (q (q (q (w 0x1daa057c27d0559 0xcaa002c00502ba 0x141c483090866 0x13241e18441017e) (w 0x170c1c44005899e 0x13041c281d9013a 0x5d2059c303060e 0x32622184470366)) (q (w 0x602067c36510b1 0x34a068c1731032 0x11401580870e7a 0x76a015c2fb06ee) (w 0x110436d4045829a 0x3d6129876e810f 0x54a044c09d0111 0xd94193410f86e2))) (q (q (w 0x148c20641178606 0x5b405541218822 0x49e09e81448157 0x12240d280d701e1) (w 0x94394816702ca 0x16d42d985730e62 0x9612a835b0636 0x32400a85550af9)) (q (w 0x35e0da81b0802b 0x10419a810b02b1 0x32400c857d0602 0x9cc22181b30036) (w 0x1a8c181813681e3 0x4b603f86590cb6 0x1e02099c3650e91 0x42c4694137890e)))) (q (q (q (w 0x15f412380a70082 0x6c1a980c901e2 0x59413984430366 0x135a020c8a1082a) (w 0x1043e985810c0e 0xa7a020c27306a6 0x52053c3530e6e 0x15742fe82af03d2)) (q (w 0x29c02085b90b6e 0x9cc1a9841502ca 0x54070842e802b 0x16a00ac353082a) (w 0xd4c20a801501c2 0x1e143ad85ca802b 0x1b40c080308083 0x1d24144840a80b7))) (q (q (w 0x216426683e50882 0x153c300406d8786 0xc37240a787d6 0xc32f40e18cb6) (w 0xbac23e876081e3 0x2bc18985f28273 0xf1c27a40af8302 0x11f43ae413d8772)) (q (w 0x60413e805e828b 0x1cdc2f5884e828f 0x110429484950a82 0x1c40f6414b89d6) (w 0x54400c81cf0e86 0x1cdc0a284470936 0x15bc009860f0b06 0x139c10180f71082))))) (q (q (q (q (w 0x193c20a814b0cc6 0x89c326821b099e 0xd62009c2bb028e 0x4c32f845f0f66) (w 0x51c11d83e5067e 0x4e15d802d04e2 0x111c26b82710209 0x17643c387370bfe)) (q (w 0xa841b5823a8033 0x643cb82530536 0x1c60b98181082a 0x1692082c4410cc9) (w 0x87a0a2c69b0f12 0x202426b85ff0e56 0x133c29483e50cb6 0xe5409e865908ca))) (q (q (w 0x199428c851b089a 0x245a0a5c1050136 0x53605987c90da6 0x186c06785c3122d) (w 0x119c0a684910f5a 0xf0c05f80b30992 0x40a0a6c1050136 0x194c20184010026)) (q (w 0x11ac1ca80250a52 0xc24124851708c6 0x36c2f98073059e 0x7f404d861d0c9e) (w 0xaec109864d0c96 0x20432f86590cca 0x85c0a680a103a2 0x56a009c1050296)))) (q (q (q (w 0x4940cc819b0066 0x15fc11e81a70356 0x95c03585e10e5e 0x4c0ec81630d46) (w 0x26c30e864f0992 0x193410b864b03fa 0x86c15d80510426 0x120433281050296)) (q (w 0x62403840138cbe 0x194c0f282f7005a 0x58c351814500f6 0x28403b85f2804b) (w 0x940ec82170067 0x53432c865f0026 0x4e0a586650576 0x85c0a680330f91))) (q (q (w 0xf8c27a40258296 0x9b428b8529091a 0x943c681b7027a 0x26c332822d0026) (w 0x1ec0cf4013820a 0x220c17e80b704da 0x80429683e703c6 0x26c26780130a56)) (q (w 0x11a009c1050cca 0x1ad432c81d90f92 0xf6408f87d5016e 0x1ffa012c65b0146) (w 0x344235865f02e2 0x14cc24a826d0682 0x17f42db8737004a 0x1c4c0af84d70ca6)))))))) (q (q (q (q (q (q (q (w 0x220c27580130cb6 0x78c05181e102e6 0x17ca012c2fd0cca 0x962d38025101a) (w 0x1f6408480dd0375 0x25c32984c9084a 0x1f041af80b3122e 0x192c09881a1068e)) (q (w 0x13ac00981d9103e 0x86c0ff81eb0cca 0x10ec00c4033804a 0x105424087df0bba) (w 0x5cc0c481870ca6 0x1a8c32f8313015a 0x4c019816302e2 0x197c02484d68067))) (q (q (w 0xc4c329803106be 0x4c0198181015e 0x192c09881a08063 0x86c0ff881f0067) (w 0x4c0188713004a 0x75c10b8032808f 0x9410d81ff008e 0x9600980310e26)) (q (w 0x22fc11380750d45 0x9432688c70426 0x9633284eb09fa 0x13ac10982270129) (w 0x85c40f81d68063 0x4c40ff85928067 0xc432680330c96 0x9600980250cca)))) (q (q (q (w 0x10ba019c24b0651 0x66032801905ca 0x8a023c22705f9 0x1ba2011c7870a02) (w 0x21418b404981e2 0xe2429f406585fe 0x9ec05983c904ae 0x1c6191885c80d7)) (q (w 0x1ce0ec84cf0711 0x1d632980030d75 0x1de33180030dd9 0x192c03dc32f00ad) (w 0x125445740858006 0x5cc051817f115a 0x140c33380f30f7e 0x17fc2db87390f02))) (q (q (w 0xd3424284d70bfa 0x21433a820b0cfe 0x2563088508810b 0xac027409b890a) (w 0x17fc39585fd0b6e 0x2be26782768143 0x14b40ef83d911ad 0xac05082bb038e)) (q (w 0x1cac2fe85b7099e 0xae1a680af0bfe 0x16dc1f088e30ead 0x135c03085fd0cf2) (w 0x169c3cc821b0146 0xe42b381e702f6 0x19f402b8357099e 0xc325867f010a))))) (q (q (q (q (w 0x5cc0c4801880c3 0x2a43fe866d0196 0x172c20a80ad0122 0x58c0b8816b0cf2) (w 0x168411d802900c2 0x19fc2678057065e 0x23d200cc0030c96 0x17f401583d90b6e)) (q (w 0x28c06284d70016 0x8843cc81d900ce 0xa407381e702d6 0x220c2d0834d027e) (w 0x133c01c830f00ae 0x19f422080030c96 0x6633f8019010a 0xc0f582130181))) (q (q (w 0x6431f80850cfa 0x58414a85da8033 0x172c164816b0442 0x15c3fe832f05de) (w 0x192c33f828f0302 0x19fa015c0190006 0xac00c8039808e 0x10401c82188033)) (q (w 0xae27e80190ce6 0xac33e850b0041 0xce2010c0190ce6 0x7a411880250392) (w 0x1d4c03584d909d6 0x9ec00c86730bba 0xb2201cc2cf023a 0x1254103890305de)))) (q (q (q (w 0x17bc44f84ab004a 0x60410d80390b1a 0x84c240827b05fa 0x19cc02081fd0cfa) (w 0xac01086790032 0x25c0a489168043 0x110405f402b813a 0x142c05880048073)) (q (w 0xc140878229029e 0xe4043848b0cd6 0x8428580190ce6 0x19cc0f48082800b) (w 0x1433f40398032 0x19a43108058800b 0xe4002867d0032 0x7a4058864a800b))) (q (q (w 0x19fa020c0190ce6 0x2ec0518799099e 0xac325813506c2 0x19cc3e48081013a) (w 0x18242a880050032 0x4ea002c04109b2 0xf542154041858e 0x59c1da87870b82)) (q (w 0x13642a680590bfe 0x19a431084810072 0x19e401084150032 0x14ea030c2a5000a) (w 0x10b4215816702ca 0x17fc03787870902 0x1841a884d70666 0x64310867502b2)))))) (q (q (q (q (q (w 0x1d0c2db837f054a 0x840028679082a 0xe2030c3810706 0x19a431080590732) (w 0x1b4114406f8032 0xdea036c14f06ca 0x2b433683670376 0xc0c26684c900da)) (q (w 0x841be839500c2 0x6433980050cf2 0x186037867d09d6 0x136426b83f30071) (w 0x1842f585fd0962 0x18600286790902 0x7a41a388c50c95 0x6433984d909ae))) (q (q (w 0x20e1ba88c480df 0x6433981e90c96 0xcb40b180f4810b 0x19e2043c09d03b2) (w 0xaa048c0050902 0x133c04381d90b86 0xecc1058478810f 0x9c07c856d0b82)) (q (w 0x10ac0b38027858e 0x17fc3c38739085a 0x6433480ad00de 0x1433c8021082a) (w 0x238c2bd80c8812f 0xebc13f86750b82 0x94c1638027019e 0x10b4215822302ca)))) (q (q (q (w 0x1cdc3c387390072 0x19a403785fd0bfe 0x8420a80190ce6 0x25c1ca80050cf2) (w 0x1d2a013c0610122 0x133c04381d906e6 0x24421681630072 0x5cc2ff8787082a)) (q (w 0x8a40a786751142 0x1cdc00c867304fe 0x19e4010806f0bfa 0x82c0294039800a) (w 0xdc4042808680a7 0xe4216866d02c6 0x19f41e5806d0122 0x17fc3c3873900a6))) (q (q (w 0x105400c867300de 0x9c00286790042 0x1cc1ba85c28073 0x6433984cf010e) (w 0x1ce4029867d09d6 0x1e1c2168163004e 0x21420a806f0bfe 0x8401c80ad0cda)) (q (w 0x19b41e980050cf2 0x94c00c8673015a 0x1bc2ff87870856 0x19e401084150072) (w 0x4d411b4061800a 0x20404e864b06c2 0x19cc18184cd0652 0xf6c07c406d8032))))) (q (q (q (q (w 0x1ce1ff83fb0586 0x48c09a80890c95 0x1b2043c0190ce6 0xd84039867506ce) (w 0x118c04388670c96 0x94c0428061025e 0x10b4215816302ce 0x2b433684150cd2)) (q (w 0x181c2ea87870042 0x1bc2ff873900a6 0x1433c80270072 0x19e424080190ce6) (w 0x1e02002c67f000a 0xe3200cc4870c22 0xcbc1bb802f0236 0xf14002402180fe))) (q (q (w 0xbc43b80a0804f 0x50c002403986ee 0x239c1d1800480c3 0x10aa036c0810132) (w 0xeb40b384b301f2 0x121c029805d0a06 0x1ce41cf84790f0e 0x1be308810080bb)) (q (w 0x2039c09f0009 0x2e4316807f87ca 0x148417e408586c2 0x23c19282cb0816) (w 0xf04000814f0452 0xc0c1a3808506c2 0x21605c862d0f76 0xdea043c4410001)))) (q (q (q (w 0x18b43dd8303068e 0x8a41e4408f8172 0x23c000814f0306 0x18b43dd830306c2) (w 0x1322047c0850172 0x53c2798229048a 0x18b41818001099a 0x2141db826f0172)) (q (w 0x2161b087bb011e 0x79a047c0a90b79 0x86c0f185a70152 0x13ac09883510342) (w 0x15c00084cf0412 0x25e220800c8123 0x25a048c0010122 0x24432c81e901aa))) (q (q (w 0x362048c0010412 0x2460488005042e 0x25e34e863100b1 0x2640ec409f8dda) (w 0x168401480e71186 0x16ba050c883027e 0x174079804702e6 0x17f42ff868b0e6e)) (q (w 0x1fac26b84b309ce 0x1402b820b0d3a 0x27c0f486590142 0x3404886ed081e) (w 0x215a023c0010dd2 0x169c11d812100e2 0x1aec30182f70736 0x11c1a3835301a6))))))) (q (q (q (q (q (q (w 0x4fc01480e71186 0x2334441832f0b42 0x7a432c84cf00ae 0x34048840f013e) (w 0x84400240478002 0x25c0f480a480bb 0x400684410dda 0x169c3014071808e)) (q (w 0x4426782270123 0x16400081e90cb2 0x18c400684410dda 0x1c603880010d3a) (w 0x35410580310dd9 0xc60f4800100e2 0xc432c80110121 0x4600084cf044e))) (q (q (w 0x117c0d180c3081d 0x5ec0b687b3101e 0xc62d080291106 0x11c01881130c05) (w 0x1c4008800d0002 0x1c4008868b054e 0x461158000801b 0xc6354863d00b1)) (q (w 0x11e24a88110001 0x9e2038c1270009 0x24602b82f5065e 0x2ca042c3630109) (w 0x80c07b4097898a 0x2860f480e2813f 0xa8a052c12b07d1 0x24402d40af86c2)))) (q (q (q (w 0x18e40a806280b7 0x2011c7390045 0x133c00040b189ee 0x2de26680008167) (w 0x205cc4f30001 0x149c00040bb844e 0x3061178000817f 0x2061c22d0001)) (q (w 0x14bc00040c9893e 0x34629580008197 0x206ac5290001 0x26400240018a66) (w 0x36610b80048133 0x1206ec3d10009 0x3f400240e38282 0x1607f800481e7))) (q (q (w 0x862074c0ed01d1 0x2ec00040ed81da 0x2ec06840f58162 0x3e605d80ec81ef) (w 0x197a011c0230f49 0x3b40ea40fd83d2 0x1c127803281ff 0xedc1b9809d0012)) (q (w 0x1eec1ad8652800f 0xce05980f68013 0x3de03f80b70265 0x32080c1f909b1) (w 0x20c45841038006 0x4263c2802a820b 0xb32087c16b03b5 0x46e1a3891f070a))))) (q (q (q (q (w 0x476068819701a9 0x31e06380e30725 0x38e04c80730091 0x3d40fa892d03c1) (w 0x3d602e80b10176 0x75a08fc0c303c1 0x39a090c70501b2 0x1ff42528187018e)) (q (w 0x7640b585bd0152 0x49e0b585bc818f 0x31e07180b3018d 0x38c09080f10061) (w 0x3a2063c0c701fa 0x1a0c06880e38232 0x49c28a846b0152 0x7640eb80b30992))) (q (q (w 0x27445f850d01be 0x1c141de83cd1172 0x2ec0f140d1818e 0x3b405480e98166) (w 0x13f40ec81d7024e 0x346063809d01a2 0xac0eb85150239 0x2cc264842508d6)) (q (w 0x22e42868395012e 0xd8438283bd079a 0x34432f80fd00d2 0x1a606382090262) (w 0x1c1407e830f0061 0x1a402a80690786 0x3a407181e28063 0x49c15880a90126)))) (q (q (q (w 0x2cc0ec832b04d6 0x27406380970106 0xa340c540558062 0x3dc067802b0516) (w 0xd541b086f3022e 0x15432f8031010a 0x154052865e8063 0xbf2018c031018e)) (q (w 0x169c04740558176 0x2352047c1e300d3 0x8f2049c057069a 0x163410d82090262) (w 0xc400680490126 0x2fc1904093818e 0x19c119800b05de 0x28c0c685f9007e))) (q (q (w 0x1e640bd818b018a 0x39c09385bd03b2 0x24c043813f01b6 0x304061804f0052) (w 0xd3419780b30a1a 0x34024805705f6 0x124059808f0062 0x1df409340298062)) (q (w 0x2ec03480e8807f 0x19e01880490166 0x1a601880570091 0x10c040803f03a5) (w 0x3ec30a85b100d2 0x1c141d5806701da 0xc400680490052 0x75a014c0c70412)))))) (q (q (q (q (q (w 0x2c4019403180e6 0x1e1c39c80368067 0x4c331403f8bfe 0xd3423e80228087) (w 0xf0400340498756 0xce24a8032800f 0x3aa033c17d023d 0x9c40518177080e)) (q (w 0xddc1ec885b0666 0x2034c2fb005e 0xbdc25484950022 0x1fc05b80b105ce) (w 0x19e05980668023 0x3a2047c0c10169 0xe402b40938ce2 0xfc2d24039827e))) (q (q (w 0x154342403f84aa 0x1fac01c84e7007a 0x19c02b834d09ae 0x156014820b007e) (w 0x99c24a80bd09ad 0x540c087fd05de 0xd3413f825504f2 0x1b1401c84d6814b)) (q (w 0xd340598067014a 0xe601480550dee 0x156030809901dd 0x8f447e81250115) (w 0x4138821b088e 0x5c12d8495001e 0x1cbc2ee85610856 0x186430a86170e6e)))) (q (q (q (w 0x121c0c985df0c1e 0xeac01484150416 0x3e05880fe8003 0x5e006807b0071) (w 0x193405d805d0125 0x1fac02484e109ce 0x10c10580e11012 0x5c014800d0006)) (q (w 0x12ec41285ac8073 0x97418882f102ca 0x177c30a884104b6 0x4dc2738019013e) (w 0x3d4206864d072a 0x121c30e864f00e2 0xc021803f0416 0x3c0004019882a))) (q (q (w 0xbdc0a3802d0032 0x23c351804f00a2 0x1fc1b5833f00ce 0xfc03a8039016e) (w 0xc01480170086 0x56401e4001801a 0xf6445680a3059e 0x3e17d80b301aa)) (q (w 0x2c065820910c1 0x3c034805506ee 0x12c442782e7092a 0x18142db872f0ac2) (w 0xd3426b85fd0c12 0x4c043850d00ae 0xa4240800d0006 0x123c23940018002))))) (q (q (q (q (w 0x2e406480cb01aa 0x1c09f8409080a 0x37c48c832701a6 0x1e0008373013a) (w 0x76409b811b0c21 0xa41878073019a 0x1fac29f820e8017 0x3e2e1862d0056)) (q (w 0x8a40ea80f905f9 0xcbc07b8365025a 0x2cc005800f061e 0xa4000820b090e) (w 0xc9a005c0070cc6 0x75a007c02700e6 0xac44b40178212 0x2ec26485a70826))) (q (q (w 0x3c00b80ed0162 0x82c04b800b06e2 0x1c33180b3090e 0xda003c0010052) (w 0x11e43c382430082 0x1ce428184e500a6 0xc2005c20b090e 0x17fc26c401980ba)) (q (w 0xc3c0f480290016 0x6fa005c0070002 0x1c0f4800b041a 0xac43fd82ce800f) (w 0x9ac3628015000a 0xdc437b825305a2 0x17403881170656 0xa40138073001e)))) (q (q (q (w 0x7ea002c017012e 0x169c0f7825100f2 0x2ec07484c905fa 0x19c00280ed0162) (w 0x1c0598097002e 0x36422640058002 0x72003c50d010e 0x4a005c11106e6)) (q (w 0x7f4003800b0506 0x142868087089a 0x10541df40018002 0x138c21740058826) (w 0xc3c03e800502ae 0x92002c0b104f6 0x1cc0ec40078166 0x3e1d281848017))) (q (q (w 0xd5c24083a10045 0x6043fe4015801a 0x760b188ff0fbe 0x17fc3c380b303b2) (w 0x341ab801509ae 0x1aa011c0990902 0x17fc270803d0f0e 0xd4426b87eb014e)) (q (w 0x1dc2012c02900ae 0x2241ba832701e6 0x9604c80df004a 0x72013c05d03ad) (w 0x7641a884d70f12 0x7c01280b300ae 0xa424080990046 0xe8404a401d8002))))))))) (q (q (q (q (q (q (w 0x7e105800d0f82 0x1c4a011c3610141 0x21043f581810626 0x19340b186a309ce) (w 0x1cc01380230016 0x2e240820b003e 0x58c08a87df0009 0x17fc0ed810f0f0e)) (q (w 0x5e426f869303fa 0x4d41b080af00e6 0x2c33180771162 0xa40008481003a) (w 0x36404c81d6800b 0xc003400b800a 0x1406c8017001a 0x7a400340038016))) (q (q (w 0x1ccc08680e4800b 0x20b4032804d07f6 0x1cac2ea801b01ae 0x181c0b281670e6e) (w 0x68428885fd0bfe 0x4c41d1835709ae 0x2e20a84810412 0x2c00dc0830019)) (q (w 0x11c427401d8052 0x18142ea856107f6 0x68426b821b0c0e 0x82409883a306ae) (w 0x7400d802584f6 0xc00080290a1a 0x41406f8896803b 0x164c006809d06ea)))) (q (q (q (w 0x82409884150016 0x62c094400b8902 0x9400a80b101da 0x2c13e802f061e) (w 0x4014801d0036 0xcc076400b8006 0x185c2b08017109e 0x103c331800f003e)) (q (w 0x12042a4800b000e 0x2e00080290006 0x8e2007c0ad0079 0x3c02b82fd06a2) (w 0x198a007c2090262 0x194c003835f0272 0xa40058549001e 0x117c000c0030002))) (q (q (w 0x2e0b880008007 0x2007c43f0001 0xe4400040158872 0x6e3e48000802f) (w 0x200ec2970001 0x44c000401f811a 0x9e01a8000804b 0x2014c0ab0001)) (q (w 0x1b4c0004031808a 0xd602d80008067 0x2010c0210001 0x97c00040378122) (w 0xd613d80348003 0x7a007c253001d 0x1d2a00fc037005e 0x60401a801b003a))))) (q (q (q (q (w 0xc6200ec01f04f6 0x3e04081d1001e 0x9a00fc3070061 0xe240ec40278016) (w 0xa401384bf0986 0x2432c40278016 0x541954009810a 0x3740ed851d003e)) (q (w 0x5606c850d00e6 0x8c05780190d25 0xc3c02c4019802a 0x6400fc61d0c9e) (w 0x8c00a86628047 0x18a43e340158032 0x541048131004e 0x66039801a802b))) (q (q (w 0x6600c82090be9 0x641a380170109 0x5400f8042802f 0x20400d4015802e) (w 0x24ac00683a102de 0x17fc00a810309fa 0x41c025401789b6 0x1cbc24287c710be)) (q (w 0x136c30285610c12 0x13f4495861d003a 0x5e00b80150206 0x3400b83ab0325) (w 0x136c2ff8739002a 0x5c0038076802f 0x1932003c0150206 0x139c2b0840d0022)))) (q (q (q (w 0x1c843028123072a 0x121426c85930202 0x202403f8009068e 0x4c4958043001a) (w 0x5408180070f82 0xcc0f980ec800f 0x25c01580730b4e 0x75400d80b3000a)) (q (w 0xea008c0070016 0x1445881e91256 0x34003801b0102 0x1bc32640138022) (w 0x1445881e900ba 0x56003800b03aa 0x24ac00a83ab0135 0x1c00288b103d2))) (q (q (w 0xd62002c011001a 0x13c02f802d02f6 0x1fc0478003067e 0x141a388090012) (w 0x19c008800d0026 0xf400e40038016 0x27400d40058006 0x72003c00d0006)) (q (w 0x125c00e400984e6 0x461a68006801b 0x1a009c2fb000d 0xd2c00340158eae) (w 0x940014017803a 0x7603180068033 0xa00fc0570005 0x1b400140218042)))))) (q (q (w 0x3c0034003800e 0x740858014800f 0x140068009002e 0xc23a80210956) (w 0x16dc3958561000e 0x135c2fe85ff0c0a 0x404080130022 0x6c0ea801f0166)) (w 0x190016 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h32 h52 h56 h58 h59 h60 h63 h66 h84 h90 h91 h122
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u24 := (R u56 (R u32 (R u22 Z1197 22) 32) 56)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u84 Z1422 84) 90) 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u64 := (R u60 (R u56 (R u32 Z3282 32) 56) 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2483649 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1503 32),Z2462,Z3860⟩,⟨Z440,Z1819,(R u56 (R u22 Z2766 22) 56),Z4051⟩,⟨Z701,(R u57 Z2080 57),(R (R Z3179 u58 58) u64 64),(R Z4152 u63 63)⟩,⟨(R u91 (R u84 Z952 84) 91),(R u37 Z2281 37),Z3539,(R u91 (R u84 Z952 84) 91)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1579 u27 27) u63 63),(R u121 Z2525 121),Z3897⟩,⟨(R Z488 u66 66),Z1870,Z2850,Z4087⟩,⟨(R u71 Z751 71),Z2154,Z3241,(R u71 Z751 71)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2341,Z3658,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R u32 (R Z1632 u24 24) 32) u64 64),Z2594,Z3930⟩,⟨Z573,Z1905,(R u121 Z2937 121),Z4108⟩,⟨Z795,Z2220,Z3322,Z795⟩,⟨(R u71 Z1169 71),Z2366,Z3745,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1735,(R (R Z2694 u120 120) u124 124),Z3955⟩,⟨Z635,(R u101 (R u71 Z1997 71) 101),Z3105,(R Z4130 u63 63)⟩,⟨(R Z859 u89 89),(R u60 Z2242 60),Z3388,(R Z859 u89 89)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),(R Z2406 u63 63),Z3783,(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 (R u22 Z1514 22) 32),Z2477,Z3864⟩,⟨Z455,Z1845,(R u22 Z2772 22),Z4055⟩,⟨(R u7 Z722 7),(R u121 Z2102 121),(R (R Z3184 u58 58) u64 64),Z4160⟩,⟨(R u84 Z1000 84),(R u101 Z2310 101),Z3613,(R u84 Z1000 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1594,Z2541,Z3914⟩,⟨(R u91 Z522 91),(R u37 Z1880 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4091⟩,⟨(R u32 Z768 32),(R Z2167 u122 122),Z3258,(R u32 Z768 32)⟩,⟨(R (R u22 Z1100 22) u24 24),Z2347,Z3670,(R (R u22 Z1100 22) u24 24)⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u1 Z1678 1) 37),(R (R Z2619 u52 52) u59 59),(R Z3938 u63 63)⟩,⟨Z583,(R u37 Z1914 37),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4114⟩,⟨(R Z805 u96 96),Z2224,Z3331,(R Z805 u96 96)⟩,⟨(R u71 Z1175 71),Z2370,Z3754,(R u71 Z1175 71)⟩⟩,⟨⟨Z386,(R Z1760 u66 66),(R u101 Z2736 101),Z3966⟩,⟨(R Z649 u69 69),(R u56 Z2027 56),(R u57 Z3124 57),Z4134⟩,⟨(R (R Z888 u20 20) u26 26),Z2253,Z3425,(R (R Z888 u20 20) u26 26)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z2420,Z3823,(R u60 (R u32 Z1413 32) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u90 Z1532 90),Z2487,Z3874⟩,⟨(R u90 Z469 90),Z1855,(R (R Z2802 u86 86) u120 120),Z4059⟩,⟨(R u71 Z736 71),Z2119,Z3194,(R u71 Z736 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R u101 Z2320 101),Z3618,(R (R u84 Z1020 84) u92 92)⟩⟩,⟨⟨(R Z189 u66 66),(R Z1603 u96 96),(R (R Z2567 u52 52) u58 58),Z3921⟩,⟨(R u91 Z531 91),(R u101 Z1891 101),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z4100⟩,⟨(R u32 Z774 32),(R Z2191 u59 59),Z3262,(R u32 Z774 32)⟩,⟨(R u7 Z1146 7),Z2353,Z3710,(R u7 Z1146 7)⟩⟩,⟨⟨Z334,(R u101 (R u65 Z1704 65) 101),Z2643,Z3947⟩,⟨(R Z597 u92 92),(R u101 Z1938 101),(R u121 Z3039 121),Z4118⟩,⟨(R u1 Z814 1),(R u60 Z2229 60),Z3339,(R u1 Z814 1)⟩,⟨(R u90 Z1331 90),Z2374,Z3759,(R u90 Z1331 90)⟩⟩,⟨⟨(R u1 Z405 1),Z1765,(R u101 Z2745 101),Z3970⟩,⟨Z677,Z2033,(R u121 Z3138 121),Z4140⟩,⟨(R u90 (R u84 Z905 84) 90),Z2260,Z3452,(R u90 (R u84 Z905 84) 90)⟩,⟨Z1475,Z2444,Z3829,Z1475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1550 u86 86) u96 96),(R u57 Z2497 57),Z3879⟩,⟨(R u90 Z478 90),Z1866,(R u56 Z2810 56),Z4083⟩,⟨(R u71 Z745 71),(R Z2141 u58 58),(R Z3206 u122 122),(R u71 Z745 71)⟩,⟨(R u22 Z1025 22),Z2332,Z3635,(R u22 Z1025 22)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R (R u32 (R Z1628 u24 24) 32) u64 64),Z2586,Z3925⟩,⟨Z546,(R u101 Z1898 101),(R u57 Z2928 57),Z4104⟩,⟨Z780,Z2198,(R (R (R Z3316 u96 96) u120 120) u124 124),Z780⟩,⟨(R u71 Z1158 71),Z2358,Z3721,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1728,Z2676,Z3951⟩,⟨Z609,(R u37 (R u7 Z1971 7) 37),(R (R u60 (R (R (R Z3074 u52 52) u58 58) u59 59) 60) u64 64),Z4122⟩,⟨(R u65 Z847 65),Z2236,Z3382,(R u65 Z847 65)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2382,Z3775,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z1813,(R u56 Z2755 56),Z3974⟩,⟨Z686,Z2064,(R u121 Z3149 121),(R Z4146 u63 63)⟩,⟨(R u84 Z944 84),(R Z2270 u124 124),Z3500,(R u84 Z944 84)⟩,⟨(R Z1498 u89 89),(R Z2456 u64 64),Z3837,(R Z1498 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1504 32),Z2463,Z3861⟩,⟨Z444,Z1820,(R u56 Z2767 56),Z4052⟩,⟨Z703,(R u121 Z2093 121),(R (R Z3180 u58 58) u64 64),Z4153⟩,⟨(R u91 Z958 91),(R u37 Z2284 37),Z3589,(R u91 Z958 91)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u91 Z1590 91),(R u121 Z2529 121),Z3898⟩,⟨Z493,(R u37 Z1873 37),(R Z2855 u120 120),Z4088⟩,⟨Z758,Z2161,Z3247,Z758⟩,⟨(R (R Z1073 u69 69) u86 86),Z2342,Z3663,(R (R Z1073 u69 69) u86 86)⟩⟩,⟨⟨(R u71 Z320 71),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u52 52) u59 59),Z3935⟩,⟨Z574,(R u37 Z1906 37),(R u121 Z2939 121),Z4109⟩,⟨Z797,Z2221,Z3324,Z797⟩,⟨(R u71 Z1171 71),Z2367,Z3746,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1749,Z2700,Z3958⟩,⟨Z644,(R u101 (R u71 Z1999 71) 101),(R u57 Z3110 57),(R Z4131 u63 63)⟩,⟨Z864,(R u60 Z2243 60),Z3390,Z864⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2411,Z3784,(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R u32 (R u22 Z1515 22) 32),Z2482,Z3866⟩,⟨Z458,Z1847,Z2784,Z4056⟩,⟨(R u7 Z723 7),(R u121 Z2106 121),Z3186,(R Z4161 u63 63)⟩,⟨(R u84 Z1012 84),(R u101 Z2311 101),Z3615,(R u84 Z1012 84)⟩⟩,⟨⟨Z185,Z1595,(R (R Z2562 u52 52) u58 58),Z3916⟩,⟨Z523,(R u37 (R Z1888 u5 5) 37),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z4092⟩,⟨(R u32 Z770 32),(R Z2168 u122 122),Z3259,(R u32 Z770 32)⟩,⟨(R (R u22 Z1102 22) u24 24),Z2348,Z3689,(R (R u22 Z1102 22) u24 24)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 (R u65 Z1692 65) 101),(R Z2620 u59 59),Z3939⟩,⟨(R Z593 u92 92),(R u101 Z1932 101),(R u121 Z3036 121),Z4115⟩,⟨(R Z808 u96 96),Z2225,Z3333,(R Z808 u96 96)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z2371,Z3756,(R (R (R Z1232 u86 86) u96 96) u120 120)⟩⟩,⟨⟨Z387,(R Z1761 u66 66),(R u101 Z2738 101),Z3967⟩,⟨(R Z651 u69 69),(R u56 Z2028 56),(R u121 Z3132 121),Z4135⟩,⟨(R u90 (R u84 Z892 84) 90),Z2254,Z3434,(R u90 (R u84 Z892 84) 90)⟩,⟨Z1447,Z2430,Z3826,Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u90 Z1533 90),Z2488,Z3875⟩,⟨Z470,Z1856,(R (R Z2805 u86 86) u120 120),Z4063⟩,⟨(R u71 Z739 71),Z2122,Z3199,(R u71 Z739 71)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2325,Z3619,(R (R u84 Z1021 84) u92 92)⟩⟩,⟨⟨(R u22 Z264 22),(R u32 Z1609 32),Z2573,Z3922⟩,⟨(R u91 Z535 91),(R u101 Z1892 101),(R u57 Z2923 57),(R Z4101 u63 63)⟩,⟨(R u32 Z775 32),(R Z2193 u59 59),Z3263,(R u32 Z775 32)⟩,⟨(R u7 Z1148 7),Z2354,Z3712,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z338 7),Z1712,Z2644,Z3948⟩,⟨(R Z598 u92 92),(R u101 Z1939 101),(R u121 (R u91 Z3040 91) 121),Z4119⟩,⟨(R u1 Z830 1),(R u60 Z2231 60),Z3341,(R u1 Z830 1)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2376,Z3760,(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩⟩,⟨⟨(R u65 Z415 65),Z1773,Z2748,Z3971⟩,⟨Z678,Z2048,(R u121 Z3142 121),Z4141⟩,⟨Z917,Z2262,Z3458,Z917⟩,⟨Z1477,Z2446,Z3830,Z1477⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1553,(R u121 Z2516 121),Z3881⟩,⟨Z479,Z1867,(R u56 Z2813 56),Z4084⟩,⟨(R u71 Z746 71),(R Z2143 u58 58),(R Z3207 u122 122),(R u71 Z746 71)⟩,⟨(R u22 Z1028 22),Z2335,Z3644,(R u22 Z1028 22)⟩⟩,⟨⟨(R u7 Z306 7),(R (R u32 Z1629 32) u64 64),(R Z2589 u122 122),Z3926⟩,⟨Z569,(R u101 Z1899 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4105⟩,⟨Z785,Z2217,Z3317,Z785⟩,⟨(R u71 Z1163 71),Z2359,Z3722,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z363 71),Z1729,(R u84 Z2677 84),Z3952⟩,⟨Z626,(R u37 (R u7 Z1973 7) 37),(R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64),Z4123⟩,⟨(R u65 Z849 65),(R u60 Z2237 60),Z3384,(R u65 Z849 65)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2383,Z3776,(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u65 Z428 65),Z1814,(R u22 Z2760 22),Z3975⟩,⟨Z688,(R u57 Z2067 57),(R u121 Z3150 121),Z4147⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z2274 u124 124),Z3501,(R u91 (R u84 Z945 84) 91)⟩,⟨(R Z1499 u89 89),(R Z2458 u64 64),Z3854,(R Z1499 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u22 Z1508 22),Z2465,Z3862⟩,⟨Z447,(R Z1839 u52 52),(R u56 (R u22 Z2768 22) 56),Z4053⟩,⟨Z704,(R u121 Z2096 121),(R (R Z3181 u58 58) u64 64),Z4156⟩,⟨(R u84 Z997 84),(R u37 Z2291 37),Z3609,(R u84 Z997 84)⟩⟩,⟨⟨Z141,(R u91 Z1591 91),(R u121 Z2532 121),Z3907⟩,⟨(R Z514 u27 27),(R u37 Z1875 37),(R Z2856 u120 120),Z4089⟩,⟨(R u32 Z761 32),(R Z2164 u122 122),Z3252,(R u32 Z761 32)⟩,⟨(R u22 Z1095 22),Z2345,Z3665,(R u22 Z1095 22)⟩⟩,⟨⟨(R u71 Z321 71),(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u52 52) u59 59),Z3936⟩,⟨Z576,(R u37 Z1907 37),(R u121 Z2940 121),Z4112⟩,⟨Z799,Z2222,Z3327,Z799⟩,⟨(R u71 Z1172 71),Z2368,Z3752,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1752,(R u101 Z2729 101),(R Z3959 u63 63)⟩,⟨(R Z646 u69 69),(R u101 (R u71 Z2000 71) 101),(R u57 Z3111 57),Z4132⟩,⟨(R u22 Z871 22),Z2250,Z3413,(R u22 Z871 22)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2414,Z3786,(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1516 32),Z2483,Z3868⟩,⟨(R Z461 u26 26),Z1848,Z2796,Z4057⟩,⟨(R u7 Z725 7),Z2112,Z3188,(R Z4167 u63 63)⟩,⟨(R (R u84 Z1017 84) u92 92),(R u101 Z2316 101),Z3616,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u84 Z186 84),(R u91 Z1597 91),(R (R Z2563 u52 52) u58 58),Z3919⟩,⟨(R u91 Z525 91),(R u101 Z1889 101),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z4094⟩,⟨(R u32 Z772 32),(R Z2169 u122 122),Z3260,(R u32 Z772 32)⟩,⟨Z1129,Z2349,Z3691,Z1129⟩⟩,⟨⟨(R u71 Z332 71),(R u101 (R u65 Z1698 65) 101),Z2641,Z3944⟩,⟨(R Z595 u92 92),(R u101 Z1936 101),(R u121 Z3037 121),Z4116⟩,⟨(R Z809 u96 96),(R u60 Z2226 60),Z3335,(R Z809 u96 96)⟩,⟨(R u57 Z1253 57),Z2372,Z3757,(R u57 Z1253 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1762 u66 66),(R u101 Z2740 101),Z3968⟩,⟨Z652,(R u56 Z2030 56),(R u121 Z3136 121),Z4138⟩,⟨(R u84 Z894 84),Z2256,Z3437,(R u84 Z894 84)⟩,⟨Z1470,Z2432,Z3827,Z1470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1536,(R u57 Z2490 57),Z3876⟩,⟨(R u90 Z472 90),Z1858,Z2806,(R Z4064 u63 63)⟩,⟨(R u71 Z740 71),(R Z2138 u58 58),Z3200,(R u71 Z740 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z2329,Z3620,(R (R u84 Z1022 84) u92 92)⟩⟩,⟨⟨(R Z269 u5 5),(R u32 Z1612 32),Z2577,Z3923⟩,⟨(R u91 Z538 91),(R u101 Z1895 101),(R u57 Z2924 57),(R Z4102 u63 63)⟩,⟨(R u32 Z777 32),(R Z2194 u59 59),Z3293,(R u32 Z777 32)⟩,⟨(R u7 Z1149 7),Z2355,Z3715,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1726,Z2645,Z3949⟩,⟨Z602,Z1957,(R u121 (R u91 Z3041 91) 121),Z4120⟩,⟨(R u65 Z840 65),(R u60 Z2233 60),Z3357,(R u65 Z840 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2377,Z3762,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z418 65),Z1787,Z2753,Z3972⟩,⟨Z681,Z2052,(R u121 Z3143 121),Z4142⟩,⟨(R (R Z938 u20 20) u27 27),Z2264,Z3469,(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1495 u89 89),Z2450,Z3833,(R Z1495 u89 89)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1555 32),(R u121 Z2519 121),Z3895⟩,⟨(R u90 Z482 90),Z1868,Z2843,Z4085⟩,⟨(R u71 Z748 71),Z2145,(R Z3209 u122 122),(R u71 Z748 71)⟩,⟨(R u22 Z1032 22),Z2336,Z3651,(R u22 Z1032 22)⟩⟩,⟨⟨(R u7 Z315 7),(R (R u32 (R Z1630 u24 24) 32) u64 64),(R Z2591 u122 122),Z3927⟩,⟨Z571,(R u101 Z1901 101),(R u121 Z2935 121),Z4106⟩,⟨Z788,Z2218,Z3319,Z788⟩,⟨(R u71 Z1165 71),Z2361,Z3733,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1732,(R u84 Z2683 84),Z3953⟩,⟨Z628,(R u37 (R u7 Z1974 7) 37),(R u60 (R (R (R Z3076 u52 52) u58 58) u59 59) 60),Z4128⟩,⟨(R u65 Z853 65),(R u60 Z2239 60),Z3385,(R u65 Z853 65)⟩,⟨(R u91 Z1384 91),Z2386,Z3778,(R u91 Z1384 91)⟩⟩,⟨⟨(R u65 Z431 65),Z1817,(R u56 Z2764 56),Z3978⟩,⟨Z694,(R u57 Z2070 57),Z3158,Z4148⟩,⟨(R u91 (R u84 Z948 84) 91),Z2276,Z3505,(R u91 (R u84 Z948 84) 91)⟩,⟨Z1500,(R Z2460 u64 64),Z3858,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u22 Z1509 22),Z2470,Z3863⟩,⟨Z453,(R Z1842 u52 52),(R u22 Z2771 22),Z4054⟩,⟨(R u7 Z713 7),(R u121 Z2100 121),(R Z3183 u58 58),(R Z4157 u63 63)⟩,⟨(R u84 Z999 84),Z2299,Z3610,(R u84 Z999 84)⟩⟩,⟨⟨(R Z162 u20 20),(R u91 Z1592 91),Z2537,Z3908⟩,⟨(R Z519 u27 27),(R u37 Z1879 37),(R u56 Z2862 56),Z4090⟩,⟨(R u32 Z764 32),(R Z2166 u122 122),Z3257,(R u32 Z764 32)⟩,⟨(R (R u22 Z1098 22) u24 24),Z2346,Z3666,(R (R u22 Z1098 22) u24 24)⟩⟩,⟨⟨(R u71 Z327 71),(R u37 (R u1 Z1677 1) 37),(R (R Z2618 u52 52) u59 59),(R Z3937 u63 63)⟩,⟨Z579,(R u37 Z1910 37),(R u121 Z2942 121),(R Z4113 u63 63)⟩,⟨Z802,Z2223,Z3328,Z802⟩,⟨(R u71 Z1174 71),Z2369,Z3753,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1755,(R u101 Z2732 101),Z3964⟩,⟨(R Z647 u69 69),Z2011,(R u57 Z3112 57),Z4133⟩,⟨(R u22 Z883 22),Z2251,Z3424,(R u22 Z883 22)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z2418,Z3791,(R u91 (R Z1393 u89 89) 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u22 Z1520 22),Z2486,Z3873⟩,⟨Z467,Z1853,(R (R Z2801 u86 86) u120 120),Z4058⟩,⟨(R u71 Z733 71),Z2117,Z3193,(R u71 Z733 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R u101 Z2317 101),Z3617,(R (R u84 Z1018 84) u92 92)⟩⟩,⟨⟨(R u84 Z187 84),(R u91 Z1598 91),(R (R Z2565 u52 52) u58 58),Z3920⟩,⟨(R u91 Z529 91),(R u101 Z1890 101),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z4099⟩,⟨Z773,Z2170,Z3261,Z773⟩,⟨(R u7 Z1143 7),Z2351,Z3708,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 (R u65 Z1703 65) 101),Z2642,Z3946⟩,⟨(R Z596 u92 92),(R u101 Z1937 101),(R u121 (R u91 Z3038 91) 121),Z4117⟩,⟨Z811,Z2227,Z3337,Z811⟩,⟨(R u57 Z1254 57),Z2373,Z3758,(R u57 Z1254 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z1763 u66 66),(R u101 Z2742 101),Z3969⟩,⟨Z675,(R u56 Z2031 56),(R u121 Z3137 121),(R Z4139 u63 63)⟩,⟨(R u90 Z899 90),Z2258,Z3439,(R u90 Z899 90)⟩,⟨Z1472,Z2435,Z3828,Z1472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u90 Z1545 90),(R u57 Z2493 57),Z3877⟩,⟨(R u90 Z476 90),Z1859,(R u56 Z2807 56),Z4080⟩,⟨(R u71 Z742 71),(R Z2140 u58 58),(R Z3205 u122 122),(R u71 Z742 71)⟩,⟨Z1023,Z2330,Z3632,Z1023⟩⟩,⟨⟨Z288,(R u32 (R Z1627 u24 24) 32),Z2583,Z3924⟩,⟨Z541,(R u101 Z1896 101),(R u57 Z2926 57),Z4103⟩,⟨(R u32 Z778 32),(R Z2195 u59 59),(R (R (R Z3315 u96 96) u120 120) u124 124),(R u32 Z778 32)⟩,⟨(R Z1151 u24 24),Z2356,Z3716,(R Z1151 u24 24)⟩⟩,⟨⟨(R u7 Z343 7),Z1727,Z2646,Z3950⟩,⟨Z605,(R u37 (R u7 Z1962 7) 37),(R (R u60 (R (R (R Z3073 u52 52) u58 58) u59 59) 60) u64 64),Z4121⟩,⟨(R u65 Z843 65),(R u60 Z2235 60),Z3380,(R u65 Z843 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2380,Z3763,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z422 65),Z1799,(R u56 Z2754 56),Z3973⟩,⟨Z685,Z2055,(R u121 Z3144 121),Z4145⟩,⟨(R (R Z941 u20 20) u27 27),Z2267,Z3496,(R (R Z941 u20 20) u27 27)⟩,⟨(R Z1496 u89 89),Z2453,Z3835,(R Z1496 u89 89)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1556 32),(R u121 Z2523 121),Z3896⟩,⟨(R u90 Z485 90),Z1869,Z2847,Z4086⟩,⟨(R u71 Z749 71),Z2152,(R Z3210 u122 122),(R u71 Z749 71)⟩,⟨Z1067,Z2339,Z3656,Z1067⟩⟩,⟨⟨(R u7 Z316 7),(R (R u32 (R Z1631 u24 24) 32) u64 64),(R Z2592 u122 122),Z3928⟩,⟨Z572,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),Z4107⟩,⟨Z791,Z2219,Z3321,Z791⟩,⟨(R u71 Z1167 71),Z2362,Z3742,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1734,(R u84 Z2689 84),Z3954⟩,⟨Z631,(R u101 (R u71 Z1988 71) 101),(R (R u60 (R (R Z3077 u52 52) u59 59) 60) u64 64),Z4129⟩,⟨(R u65 Z856 65),(R u60 Z2240 60),Z3386,(R u65 Z856 65)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2404,Z3780,(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩,⟨⟨(R Z436 u89 89),Z1818,(R u56 Z2765 56),(R Z3979 u63 63)⟩,⟨Z700,(R u57 Z2074 57),Z3178,Z4151⟩,⟨(R u84 Z950 84),(R u37 Z2278 37),Z3534,(R u84 Z950 84)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z2461 u64 64),Z3859,(R u32 (R u22 Z1502 22) 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
