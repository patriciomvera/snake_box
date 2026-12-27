import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2743903 : Store4 := (node (node (node (node (node (lf 57349) (lf 132503030833321) (lf 6376087635) (lf 572024230805094494)) (node (lf 1269907) (lf 864792845495992488) (lf 59930162274341) (lf 3342703)) (node (lf 15100813471) (lf 140200686117051) (lf 132507057823949) (lf 16912769148)) (node (lf 57728186064937) (lf 1925327) (lf 2056439) (lf 15435874376))) (node (node (lf 4630618117) (lf 12550856883) (lf 121510733455517) (lf 141304358772929)) (node (lf 14295408773) (lf 35738221977629) (lf 4353927054535982596134) (lf 131951059927056)) (node (lf 1368227) (lf 35738221944865) (lf 69826572574767) (lf 13087703092)) (node (lf 1925295) (lf 15906611405) (lf 8389566517) (lf 15301640278))) (node (node (lf 1122439) (lf 1499191) (lf 69825364418639) (lf 3293461)) (node (lf 10805747849) (lf 106115557138589) (lf 62129454227529) (lf 131951865233436)) (node (lf 99517413499013) (lf 9445602264933595545776) (lf 9372026984762365821102) (lf 126456051843126)) (node (lf 15906218125) (lf 62128917192777) (lf 7986798647) (lf 138553766936676))) (node (node (lf 112710479126669) (lf 4362543159) (lf 123710025212065) (lf 3342663)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 1007723) (lf 138549069316126)) (node (lf 88859811120685952352403462) (lf 117111747289221) (lf 9445818464106941382832) (lf 589891)) (node (lf 62125695688745) (lf 990909030104334484) (lf 9372081034554964132026) (lf 62125695688745)))) (node (node (node (lf 1204357) (lf 132504104607913) (lf 9224371956933029675162) (lf 572022031244836926)) (node (lf 29139004465171) (lf 12819341499) (lf 4280131071041755185188) (lf 85771570872336)) (node (lf 12953329821) (lf 106115691307167) (lf 132507057627309) (lf 105564391079976)) (node (lf 3837174995301750308872) (lf 6241787981) (lf 2056419) (lf 16912449608))) (node (node (lf 10000343173) (lf 4279914871868140961828) (lf 139103322218701) (lf 141303419248833)) (node (lf 117110136348821) (lf 68723839311901) (lf 9076843046387410583718) (lf 10940022812)) (node (lf 29140078370853) (lf 292768064666468384) (lf 110621361574202983892762670) (lf 123157382692916)) (node (lf 7315267629) (lf 5436465223) (lf 16980549813) (lf 16107044950))) (node (node (lf 13356032135) (lf 531458844648726578) (lf 105784551419033653416149022) (lf 3211559)) (node (lf 120407194837147) (lf 139101174472861) (lf 7584161865) (lf 92369580261406)) (node (lf 6641602578041397330052) (lf 9445602263833815416992) (lf 508967238281003088) (lf 139650191573046)) (node (lf 7449468967) (lf 123709085573265) (lf 16577781943) (lf 139653412798566))) (node (node (lf 96216999387271) (lf 3825639465) (lf 141302345474209) (lf 3293515)) (node (lf 8191210140627843104910) (lf 35738356146207) (lf 2056427) (lf 12215148598)) (node (lf 127005875314855) (lf 56630687948871) (lf 1007735) (lf 1597526)) (node (lf 62126769446957) (lf 1098999269653250196) (lf 563017031416119356) (lf 62126769446957)))) (node (node (node (lf 1335431) (lf 3691421747) (lf 68725987057693) (lf 9445881521099197104318)) (node (lf 12147925139) (lf 16845889723) (lf 9003074085041039229124) (lf 100065222246416)) (node (lf 12953329809) (lf 140200551866527) (lf 8855504637150434525356) (lf 11274993704)) (node (lf 8560118005452542083208) (lf 7315628109) (lf 1859763) (lf 125358553464916))) (node (node (lf 13221601413) (lf 103915996995733) (lf 139103053717661) (lf 3187075)) (node (lf 1302663) (lf 68723570745373) (lf 7047274597) (lf 105563585773596)) (node (lf 55528894341157) (lf 106115691421857) (lf 140203907735759) (lf 139650057355316)) (node (lf 11879686309) (lf 14027448519) (lf 1040503) (lf 126458870415456))) (node (node (lf 9731907719) (lf 16577454263) (lf 123710025097375) (lf 3244331)) (node (lf 51129505521691) (lf 139100905906333) (lf 128108608659625) (lf 10603790366)) (node (lf 30239724216359) (lf 1614019) (lf 132507192107185) (lf 12885606464)) (node (lf 12819226791) (lf 1008921229322190992) (lf 8389615675) (lf 138554572243056))) (node (node (lf 1771031555610981269512) (lf 12416639157) (lf 9445746397716005126304) (lf 3211615)) (node (lf 53330676293663) (lf 69823216705591) (lf 62129722662957) (lf 1335368)) (node (lf 127005875298439) (lf 876635) (lf 811059) (lf 1925315)) (node (lf 62126769446929) (lf 6510272585) (lf 139104127525053) (lf 62126769446929)))) (node (node (node (lf 873787397950718084) (lf 3691405331) (lf 105180088500219139439820828) (lf 141304359002337)) (node (lf 10537312389) (lf 68723839311931) (lf 9003074083391570215076) (lf 9664380944)) (node (lf 303139) (lf 9371806279240076607646) (lf 69826572574823) (lf 131952670539816)) (node (lf 1433773) (lf 15906513101) (lf 958565) (lf 131955623329876))) (node (node (lf 7231862348606289805445) (lf 9002857885867424759956) (lf 69825498701911) (lf 3326211)) (node (lf 1319061) (lf 103916399665309) (lf 62129454243881) (lf 10469687324)) (node (lf 125905692598437) (lf 106115557105825) (lf 140203773452463) (lf 116560447045686)) (node (lf 11611185293) (lf 16040714439) (lf 8523800679) (lf 139653010145376))) (node (node (lf 11342585993) (lf 35737953558581) (lf 1008928926708908190) (lf 3178801)) (node (lf 51131384602653) (lf 9298010295745849426076) (lf 131957033566376) (lf 125354929586206)) (node (lf 56628540203047) (lf 1613893) (lf 132506789224625) (lf 15772155968)) (node (lf 16040583343) (lf 14295916691) (lf 16980599003) (lf 16040583343))) (node (node (lf 7674638256168252850312) (lf 106115288703145) (lf 106993846205060452603936802) (lf 3178861)) (node (lf 10805829789) (lf 69823216607263) (lf 68726792429613) (lf 15033720928)) (node (lf 26940786663461) (lf 1794253) (lf 2056437) (lf 14227767368)) (node (lf 132503030849705) (lf 696393) (lf 9445872513899808129212) (lf 132503030849705))))) (node (node (node (node (lf 155655) (lf 106114751766673) (lf 8255168603) (lf 572024230805094462)) (node (lf 1466515) (lf 1531963) (lf 4280131071041755430980) (lf 3252619)) (node (lf 123705863954577) (lf 106115691372719) (lf 132507057823917) (lf 17046986878)) (node (lf 3837174995301750325284) (lf 1794243) (lf 2023651) (lf 876616))) (node (node (lf 2483200005) (lf 12282388627) (lf 123709890928845) (lf 141304224686305)) (node (lf 14295670933) (lf 68723839311925) (lf 4353900032388126785574) (lf 138548129792016)) (node (lf 1466531) (lf 2398355985748246003744) (lf 69826438291535) (lf 12080185396)) (node (lf 1053944579064430754) (lf 15906480269) (lf 7852564533) (lf 15435874390))) (node (node (lf 1171591) (lf 34638307680295) (lf 52232641437727) (lf 3178789)) (node (lf 12416458901) (lf 139101174472885) (lf 62129454227497) (lf 138548935098396)) (node (lf 125906229502117) (lf 9445602264933595545760) (lf 1974385) (lf 15772074038)) (node (lf 4228259887) (lf 62127843385361) (lf 7986667575) (lf 139653278580836))) (node (node (lf 918828891648401540) (lf 3825655849) (lf 123710025113761) (lf 3162443)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 1941739) (lf 139648580960286)) (node (lf 100617059377319) (lf 125908377182341) (lf 9445818463007429755056) (lf 1597512)) (node (lf 35737416622097) (lf 1098999269653364884) (lf 2072701) (lf 35737416622097)))) (node (node (node (lf 1335429) (lf 132503030800529) (lf 1810525) (lf 9445881521099734106334)) (node (lf 29139004465157) (lf 12685107379) (lf 130307766132933) (lf 86871082516496)) (node (lf 15100813469) (lf 140200686117039) (lf 139104127590605) (lf 13087604776)) (node (lf 128104984289445) (lf 7315529805) (lf 2056403) (lf 17046683720))) (node (node (lf 11074084997) (lf 4279914871868140961812) (lf 139103322218653) (lf 1157564759124345056)) (node (lf 117110136283269) (lf 33538661785629) (lf 9076870067985174806694) (lf 92369446043676)) (node (lf 29139809902597) (lf 292768064398032928) (lf 140203907735783) (lf 125356405981236)) (node (lf 4094009381) (lf 6376005711) (lf 16443547861) (lf 16912449622))) (node (node (lf 1122313) (lf 531455546046693414) (lf 140202833862875) (lf 3227943)) (node (lf 981886983818403986) (lf 103915996946589) (lf 7584161833) (lf 100066161770526)) (node (lf 8412490009117514285188) (lf 565315) (lf 508967238281003056) (lf 13087801408)) (node (lf 11879702695) (lf 132506252353741) (lf 2056315) (lf 16912449643))) (node (node (lf 113810124972175) (lf 4362543145) (lf 1153045214564942032) (lf 3342667)) (node (lf 1318945) (lf 69823350956079) (lf 1941613) (lf 12886237248)) (node (lf 127004935774343) (lf 98531217785703672605851654) (lf 974899) (lf 15033983072)) (node (lf 35737416572945) (lf 6376054855) (lf 563017031415988284) (lf 35737416572945)))) (node (node (node (lf 1597575) (lf 3959857203) (lf 68725718556749) (lf 9445881518900173848766)) (node (lf 14295408787) (lf 9224227824150620029082) (lf 9003074085041039229092) (lf 13087408144)) (node (lf 15100813457) (lf 140200551833775) (lf 9298240007368015970476) (lf 123156577386536)) (node (lf 8560118009301034123400) (lf 3984911095072614285324) (lf 1728691) (lf 126458065109076))) (node (node (lf 11074183301) (lf 134702859460773) (lf 9298167940976811278492) (lf 3227907)) (node (lf 1499295) (lf 106115557187765) (lf 57731273498697) (lf 13087506460)) (node (lf 88253503491431971867082756) (lf 141300197744829) (lf 140203907735727) (lf 105565330604086)) (node (lf 12685025453) (lf 14966989007) (lf 974951) (lf 15772418144))) (node (node (lf 11342520455) (lf 16577388711) (lf 140202833862815) (lf 3260715)) (node (lf 51129237069845) (lf 7084401006900703232156) (lf 132506789404841) (lf 116558836432926)) (node (lf 56628003282983) (lf 1630403) (lf 132507191877809) (lf 123158187999296)) (node (lf 11745419407) (lf 1080978823360118928) (lf 8523833435) (lf 139654083887216))) (node (node (lf 6493974569610265067656) (lf 106115288719529) (lf 1153045214564843680) (lf 3318163)) (node (lf 35736342732817) (lf 34638307647519) (lf 68727060930637) (lf 14228414548)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 679987) (lf 16912449603)) (node (lf 91882494582086001678942224) (lf 794711) (lf 9445872513900345131228) (lf 91882494582086001678942224)))) (node (node (node (lf 1089541) (lf 12282405043) (lf 123709890978005) (lf 141304359002305)) (node (lf 12147990677) (lf 33539064504349) (lf 9003074085041038983332) (lf 123154966773776)) (node (lf 319523) (lf 1581121) (lf 62129856897103) (lf 139649252048936)) (node (lf 1532077) (lf 14832738501) (lf 958517) (lf 138552693194836))) (node (node (lf 1105927) (lf 9002839869819446395028) (lf 69825364451415) (lf 3350935)) (node (lf 1220745) (lf 139100906021045) (lf 7047274569) (lf 123155772080156)) (node (lf 99517145063557) (lf 141300197728433) (lf 131407143362735) (lf 12214517814)) (node (lf 15906218149) (lf 16040845519) (lf 8523800663) (lf 126459138850916))) (node (node (lf 756683911430455428) (lf 31339772813353) (lf 1144036915530023070) (lf 3277119)) (node (lf 121508719730843) (lf 1564735) (lf 893035) (lf 126454441230366)) (node (lf 56628540137479) (lf 55530505183301) (lf 9445818464107210014928) (lf 131954281152576)) (node (lf 8781505959783715618958) (lf 1744981) (lf 16980598971) (lf 8781505959783715618958))) (node (node (lf 1204243) (lf 12953526453) (lf 15504023779) (lf 3309933)) (node (lf 123705863954589) (lf 96114251527134608856825886) (lf 110016382146554406048989228) (lf 15302156388)) (node (lf 31338833174565) (lf 1925325) (lf 2007267) (lf 704584)) (node (lf 106114751783057) (lf 794697) (lf 9335178535360133824700) (lf 106114751783057))))) (node (node (node (node (lf 9518817198302440767492) (lf 132504104607917) (lf 14967087323) (lf 572024230804963390)) (node (lf 1728659) (lf 4228358203) (lf 4280131071041755430948) (lf 3187075)) (node (lf 123708011454623) (lf 106115691372703) (lf 139104396091597) (lf 98967321215016)) (node (lf 3837138962656239321096) (lf 1925339) (lf 2023635) (lf 1925192))) (node (node (lf 4630683653) (lf 1482805) (lf 139103322218709) (lf 141304224686273)) (node (lf 99516339626117) (lf 35738221912093) (lf 9076870068535266394310) (lf 139647641436176)) (node (lf 1859747) (lf 292768064666533936) (lf 69826438291503) (lf 116560312827956)) (node (lf 1417261) (lf 8707854109071898083468) (lf 16980549861) (lf 876630))) (node (node (lf 1368199) (lf 279253966913945638) (lf 69825364418591) (lf 3227941)) (node (lf 101165808386184) (lf 106115557073053) (lf 7047258185) (lf 139648446742556)) (node (lf 125905692565637) (lf 9445602264933595480224) (lf 62129856946257) (lf 131953610063926)) (node (lf 7449485359) (lf 101553310987325458780586000) (lf 17114783975) (lf 131956831289446))) (node (node (lf 918828892453707908) (lf 35737953542185) (lf 141302345474257) (lf 3195211)) (node (lf 8117414157133615890572) (lf 35738356211743) (lf 1958123) (lf 11275624488)) (node (lf 127005338443943) (lf 1026932878448541828) (lf 1007733) (lf 14228676692)) (node (lf 35737416605737) (lf 1098995421161226388) (lf 68726792364093) (lf 35737416605737)))) (node (node (node (lf 1597573) (lf 8855234388183685070992) (lf 68725718605909) (lf 9445881521099734106302)) (node (lf 46732801187861) (lf 12685107355) (lf 128108474179749) (lf 10939924496)) (node (lf 123705863938193) (lf 140200686117023) (lf 139104127590573) (lf 11274879016)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 2056371) (lf 14227783764))) (node (node (lf 13221568645) (lf 4279896855820162596884) (lf 139103053717709) (lf 1157564759124345024)) (node (lf 1302675) (lf 68723570810925) (lf 1908841) (lf 98966515908636)) (node (lf 55528894308389) (lf 292766964886405152) (lf 132507192058063) (lf 126455917625396)) (node (lf 7315234853) (lf 7449731143) (lf 16443547829) (lf 17046683734))) (node (node (lf 40134925950983) (lf 531458844648726566) (lf 123710025195679) (lf 3162411)) (node (lf 981886983952621714) (lf 139100905971885) (lf 7047028777) (lf 105563719991326)) (node (lf 8412526040113556504708) (lf 581699) (lf 508967238012370992) (lf 12885491776)) (node (lf 12819243183) (lf 123709085556881) (lf 8523849851) (lf 16913358972))) (node (node (lf 113811198713999) (lf 106115288719541) (lf 1013431976714698912) (lf 3342673)) (node (lf 35736342749213) (lf 69823350956063) (lf 68727060930661) (lf 1597603)) (node (lf 127005875364007) (lf 127007486173319) (lf 1007715) (lf 15301640259)) (node (lf 62126769446953) (lf 531476438915366982) (lf 563017030879117372) (lf 62126769446953)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 117108525670547) (lf 1548349) (lf 8707908163813707907236) (lf 9664266256)) (node (lf 15101075617) (lf 140200551833759) (lf 9298226494919463764140) (lf 125355600674856)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 9224480056518695862450) (lf 14227955796))) (node (node (lf 13221666949) (lf 6936804533563976614036) (lf 9298154428528259072156) (lf 3252619)) (node (lf 1499271) (lf 106115557187741) (lf 57731273498665) (lf 10469572636)) (node (lf 88255274378863047984037892) (lf 141300197744801) (lf 132507191861423) (lf 13087719478)) (node (lf 15906250925) (lf 16040730831) (lf 974935) (lf 131956428636256))) (node (node (lf 9731907717) (lf 9076653869361651925158) (lf 140202699612319) (lf 3309867)) (node (lf 51129505521685) (lf 9298023808194401697964) (lf 132506789388457) (lf 10603905054)) (node (lf 30239321546759) (lf 1728707) (lf 132507057856721) (lf 125357211287616)) (node (lf 16040452263) (lf 1728595) (lf 8523833403) (lf 139654889193596))) (node (node (lf 7674566190327676371080) (lf 12953526455) (lf 1153045214430625952) (lf 3228003)) (node (lf 53330676293661) (lf 69823216672815) (lf 68727060930605) (lf 704547)) (node (lf 8486285992611741450374) (lf 1695949) (lf 4501537042519412064306) (lf 16913031292)) (node (lf 106114751783081) (lf 712777) (lf 9445872513900345131196) (lf 106114751783081)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 139103322218715) (lf 141304358904033)) (node (lf 14295474325) (lf 68723570860085) (lf 1892455) (lf 125353990062096)) (node (lf 811043) (lf 35738356260913) (lf 62129856897071) (lf 100067638165556)) (node (lf 1925293) (lf 15906480325) (lf 8389566565) (lf 139652204838996))) (node (node (lf 2617319431) (lf 9002857884217955877012) (lf 52232909938719) (lf 3293455)) (node (lf 1319049) (lf 139100906021021) (lf 7047274537) (lf 125354795368476)) (node (lf 125906229469349) (lf 141300197728417) (lf 140203773255855) (lf 123157516910646)) (node (lf 12684992653) (lf 1712209) (lf 8523800631) (lf 15772450916))) (node (node (lf 86321394720901) (lf 3825655861) (lf 1843297) (lf 3293509)) (node (lf 103914654638229) (lf 35738356244535) (lf 909419) (lf 10604077086)) (node (lf 88858040197222780681601030) (lf 97926090784102505085681668) (lf 9445818464107210014896) (lf 138551351017536)) (node (lf 1450033) (lf 117112149942421) (lf 17114816731) (lf 1450033))) (node (node (lf 1812111379) (lf 12416622761) (lf 8634112179769926238370) (lf 3211631)) (node (lf 10805829777) (lf 106115691405495) (lf 110016824868412175078228012) (lf 1925283)) (node (lf 22542605918217) (lf 1695939) (lf 2007251) (lf 15033172040)) (node (lf 132504104607919) (lf 1794139) (lf 9445872510601273245884) (lf 132504104607919))))) (node (node (node (node (lf 1106053) (lf 106114751733905) (lf 14832853147) (lf 572024230268092478)) (node (lf 1220629) (lf 4501284810151336230938) (lf 4280113054993776934948) (lf 3219847)) (node (lf 10805813393) (lf 140200686117047) (lf 139104396091565) (lf 100066832859176)) (node (lf 3837174995301750325256) (lf 1053962173398220994) (lf 2023603) (lf 16107044936))) (node (node (lf 9463472261) (lf 2213861519564692815892) (lf 123709890928797) (lf 141304224555201)) (node (lf 117108525670533) (lf 68723839311917) (lf 9076870068535266394278) (lf 86871887822876)) (node (lf 1351717) (lf 292768064666533920) (lf 110620845065368920025317422) (lf 12080300084)) (node (lf 3288703013) (lf 1695823) (lf 16980549845) (lf 1925206))) (node (node (lf 1630343) (lf 4353710855362368127014) (lf 69825364353055) (lf 3309861)) (node (lf 102815008792731) (lf 139101174472877) (lf 7047258153) (lf 10940039198)) (node (lf 125906229436549) (lf 9445602264933327044768) (lf 62129856946225) (lf 138550679928886)) (node (lf 4228243495) (lf 132506252353743) (lf 17114783927) (lf 138553901154406))) (node (node (lf 9961593105864873598982) (lf 4362543157) (lf 123709890896033) (lf 3244363)) (node (lf 1302559) (lf 69823350956087) (lf 1925347) (lf 12080930868)) (node (lf 100616656707719) (lf 56630687899719) (lf 958515) (lf 704579)) (node (lf 35737416605713) (lf 9003002017000365523092) (lf 563017031416119388) (lf 35737416605713)))) (node (node (node (lf 1204359) (lf 1466419) (lf 68725718605853) (lf 9445881521099733975230)) (node (lf 10182981046450943836164) (lf 16845873339) (lf 130307497435301) (lf 98965710602256)) (node (lf 123708011454621) (lf 140200551866551) (lf 9298240007368016167084) (lf 116559507521576)) (node (lf 8560118009301034123428) (lf 7315497029) (lf 1859795) (lf 123159530176596))) (node (node (lf 11074117765) (lf 4279914871868140847124) (lf 121510330736797) (lf 3162371)) (node (lf 1499283) (lf 68723570810909) (lf 62129454243941) (lf 100066027552796)) (node (lf 55528088969221) (lf 106115691421873) (lf 132507192058031) (lf 12080472116)) (node (lf 7315365933) (lf 7449862223) (lf 16443416757) (lf 125359358771296))) (node (node (lf 40134926016521) (lf 12819292327) (lf 140202833862863) (lf 3195179)) (node (lf 1286173) (lf 139100905971869) (lf 132506789404901) (lf 13087522846)) (node (lf 1368103) (lf 811075) (lf 508966138500743216) (lf 116561118134336)) (node (lf 16040468655) (lf 132506252353681) (lf 8389615707) (lf 17046683755))) (node (node (lf 113811198828687) (lf 101717107974313) (lf 1153045214564941984) (lf 3178845)) (node (lf 35736342749201) (lf 34638576148511) (lf 62129722662989) (lf 589859)) (node (lf 127005338427527) (lf 113263053914246) (lf 1007667) (lf 15302418532)) (node (lf 62125695639569) (lf 712789) (lf 563013732344234044) (lf 62125695639569)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 68725718491165) (lf 141304359002353)) (node (lf 117110136283283) (lf 35738222026805) (lf 9003056068993060733092) (lf 116557896908816)) (node (lf 123708011454609) (lf 140200551768223) (lf 1957999) (lf 126455112319016)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 1024117) (lf 15772319828))) (node (node (lf 13221798021) (lf 9002857885867424759972) (lf 1826911) (lf 3293443)) (node (lf 100066162524294) (lf 139101174472891) (lf 7584161895) (lf 116558702215196)) (node (lf 99517413531813) (lf 141300197728441) (lf 140203773452495) (lf 12214403126)) (node (lf 12684992677) (lf 14966972615) (lf 974903) (lf 138553498501216))) (node (node (lf 11342520453) (lf 1515577) (lf 140202699514015) (lf 3326251)) (node (lf 33537319477261) (lf 9298023808194401632412) (lf 131957033582760) (lf 123155906297886)) (node (lf 56628540153895) (lf 1859779) (lf 132507057660081) (lf 12885778496)) (node (lf 12819226767) (lf 14698586323) (lf 17114833147) (lf 12819226767))) (node (node (lf 7674638256168252850316) (lf 12416639145) (lf 6913040483) (lf 3342691)) (node (lf 53330676293649) (lf 69823216672799) (lf 68726792429645) (lf 1335382)) (node (lf 1384489) (lf 1679555) (lf 2023669) (lf 17047249022)) (node (lf 97318524493969) (lf 794709) (lf 9445872513900345000124) (lf 97318524493969)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 139103053766869) (lf 141304358904001)) (node (lf 12147925125) (lf 68723570860061) (lf 4353927054535982596166) (lf 126453501706256)) (node (lf 1351843) (lf 35738356260897) (lf 69826572574799) (lf 105565196386356)) (node (lf 1532079) (lf 13758931085) (lf 8389566549) (lf 15033172054))) (node (node (lf 4765048839) (lf 9002857885867424645268) (lf 69825364451359) (lf 3178773)) (node (lf 1515657) (lf 106115557138605) (lf 7584161893) (lf 126454307012636)) (node (lf 125905424130181) (lf 7121298999747529801888) (lf 8855513644349823500462) (lf 125356540198966)) (node (lf 15906349229) (lf 62127843418185) (lf 7986798679) (lf 131956697071716))) (node (node (lf 95118293082253) (lf 35737953558569) (lf 53332690051105) (lf 3342661)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 876643) (lf 131951999451166)) (node (lf 88859811084653856798556166) (lf 125908377247941) (lf 9445818464107209818288) (lf 139650862661696)) (node (lf 35737416622121) (lf 1098999269653364932) (lf 17114816699) (lf 35737416622121))) (node (node (lf 1220755) (lf 12953526441) (lf 1876069) (lf 3285391)) (node (lf 12953329823) (lf 106115691405471) (lf 139104396091621) (lf 16107462768)) (node (lf 31339370061863) (lf 1794255) (lf 2007219) (lf 15301640264)) (node (lf 106114751766697) (lf 6376104027) (lf 2089087) (lf 106114751766697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x3b43ebc2e5064d 0x1f6e1f987528fb3 0x1f7639d83f30e79 0x1f7e3c683f30f1d) (w 0x1f7c1fb83ef0f3d 0x14402a80188fbf 0x8d42bf823e8fc3 0x2940a082cb046b)) (q (w 0x29409d82348fc7 0x1f9e2e686048fcb 0x68a3f4c5bd05ee 0x11d23f5c3010616) (w 0xe7c03147ed8c42 0x17f42bc85f88fdf 0x17f613d82388bf3 0x125624a857b0935))) (q (q (w 0x65c17a8151048d 0x18d43218651026a 0x1431786330c62 0x1644253449b8b7a) (w 0x146430147f18b0e 0x16142c5860a8fe7 0x13fc01a83648feb 0x17642f983df07c6)) (q (w 0x3323fbc3d70b4e 0x1fe607080e5051a 0x1fee227844b070d 0xf861f4857d07c1) (w 0x17cc1f4c58b07c5 0x84412447fd8b4e 0x169c2eb85f28fff 0x24404f80189003)))) (q (q (q (w 0x20162e685ea9007 0x201e05680b10031 0x202613e827b0e11 0xbfe17f83090345) (w 0x17da184c477093d 0xf8a405c5d70c36 0x13fc400480d8146 0x1d743af875b0eaa)) (q (w 0x1a1c332480f8e9e 0x20462eb85f68ccb 0x204e16185a91015 0x68a40ac62108dd) (w 0x9dc3994817862e 0x9fc38348198e12 0x8b2383c81904ea 0x1734300481984ba))) (q (q (w 0x20762eb85f49037 0x1812406c5af1019 0x1864408481f85ce 0x208e2d886029043) (w 0x1ab635680a30d6d 0x68a412c5870471 0x84440c482783fe 0xb6c19548198b36)) (q (w 0x8bc2b382269053 0x1de40518722844f 0x1c740518738845f 0x20ae27f85f88acf) (w 0x202438f827f0e09 0x20b62d886049013 0xdcc32a86730cd1 0x87c11c482f832e))))) (q (q (q (q (w 0xb0c2fb4831812e 0x20d614a85f69067 0x195e0cb863b0cad 0x17da41bc571090d) (w 0x68a41cc2cf0b52 0x274392483b8bb6 0xf8a356c6ad0136 0x68a392c4310b4e)) (q (w 0xb3c11c483d8362 0x210618781a2907f 0x1c7e39481150e3d 0x210e3cf81150ea1) (w 0x211608581090ea5 0x211e08580f90dad 0x212608f81210321 0x1ad2425c4eb0bf1))) (q (q (w 0x19540cb484d8542 0x169c21288208cab 0x214628c8608909f 0x214e14481d10631) (w 0x17ca41cc42b1071 0x146424f48558afe 0x4dc0ca485788ee 0x7d40c9485983fe)) (q (w 0x87405b81a3008a 0x20e42c88490106 0x2166084809b0189 0x1b1e36386cf0031) (w 0x1bdc3b488070da9 0x86c2d4883e8d9f 0x2d40578018900f 0x216e3bb8749107f)))) (q (q (q (w 0x17aa42ec0eb0659 0xb9c123485f8816 0x7440e5833e90c3 0x21862de886090c7) (w 0x19f204cc0990189 0x149c33ec3730cca 0x219e176832a90cb 0x18ca434c5d70c15)) (q (w 0x21ae00286510d06 0x68a436c5e10b29 0x8ea437c2bb059a 0x84411441418282) (w 0x21ce2b6848490e3 0x91a43ac2950471 0xb440d148778422 0x18ec31c42d1857a))) (q (q (w 0x130c09681828c73 0x18ee2e685e68987 0x21e639f84ed0e89 0x15741d88509070d) (w 0x156a43dc3530ac2 0x1ffa43ec561036a 0x21f428a487f8b86 0x177c0d148818ab6)) (q (w 0x221627a85e89107 0x12443c5470bd1 0x1e1a319c6350c66 0x179a31ac77f09da) (w 0x86c11b4889871e 0x223610f80189117 0x65a447c1650345 0x19440cb486b90d6)))))) (q (q (q (q (q (w 0x22462b684828ca3 0x68a333c66706e5 0xae40d148938566 0x32420442b98596) (w 0x130a22ac5dd08aa 0x6dc11c44c383da 0x225e2868492912b 0x1244cc56f0c09)) (q (w 0x220a317c6310c5e 0xb94126463189d2 0x175c30648838b86 0x9342b582449137) (w 0x936108824a848b 0x125a44ec02d0031 0xdc00c489f86c6 0x167427685e69143))) (q (q (w 0x22962b785ea9147 0xd8c1f048a78456 0x22ae18886149153 0xf8a40fc5bd103d) (w 0x32407148ad8862 0x1a9402c871a8193 0x199433848af818a 0x74c039466586e6)) (q (w 0xb5614682d48ce3 0x1ac22efc5df1155 0x2b406548ab855e 0xafc44940cb81d2) (w 0x22c60db82d69127 0xc9a459c35907c1 0xbb430248b581d6 0x15c424248b7888a)))) (q (q (q (w 0x157245dc22d1173 0x224a45ec5610732 0x22fe1a3834303f6 0xd0c1a482030fd5) (w 0x16340d882369183 0x3a2461c1b50bea 0x1464300406f80de 0x231629c81a281d3)) (q (w 0xd0c0e781b30419 0x6c411a48c7868e 0x1f3444948c98692 0xb140d148cb8586) (w 0x114c30742b5856a 0x233623b84a0858b 0x167c2e684150bd5 0x233e09382348b3f))) (q (q (w 0x23322a0c3b90a81 0xac11d48d18a32 0x1fa2469c09f018a 0x7f41a347e9888a) (w 0x13b40bd848491ab 0x5ee23b88d10b3a 0xd0c1a4820505fd 0x23661e3847291af)) (q (w 0x72c46dc0b502e9 0x5ea46ec2550242 0x13b42f4417b8b72 0x2386276848891bf) (w 0x8ec11c82891161 0x238e0e583469163 0x1fac44982030691 0x239608b88bf0616))))) (q (q (q (q (w 0xbf418182050345 0x952473c3430692 0xd9c25148e982da 0x165c40244a388ee) (w 0x2282476c40b11d7 0x22861f183e1010a 0x23c611d88ef91da 0xa4a479c2fd0345)) (q (w 0x16c43f340c7818e 0x171c18382548527 0xa4015823491eb 0x1d941f787688053) (w 0x28c46d81711006 0x5c60bb821b0472 0x5c446dc04502e5 0x45412b817710c6))) (q (q (w 0x218e1f787a682e3 0xd1c2ca86210bc1 0x224c39a81cb04a6 0xd541ab838304c6) (w 0x8c402288030ee2 0xacc161811504ae 0xe0c436423182e2 0x1e022f0c35506ae)) (q (w 0x20fa436c4cd097a 0x6842f088f791a6 0x686129821b022a 0x684449877111ed) (w 0x86c15982c3022a 0x18c4272860c8343 0x18841a381cb1126 0xafc08a82530342)))) (q (q (q (w 0x87c44e83e48343 0x49c0c2489d8b26 0x167c39c889d0476 0x132c06280450096) (w 0x18a431087450e92 0x1abc44981cb068e 0x68439a87430e8e 0x53c08a825704c6)) (q (w 0x8c416082c3052a 0x93c46d417182e2 0x13fc2fa418583a2 0x138c2fa87cc8343) (w 0xd240d881a309d2 0x1e4a118c8cb1116 0x2142274c7990a32 0x6140b847cd8b62))) (q (q (w 0x167c35e417182ee 0x1e4a0c2c7910f82 0x1afe3e386bf0b3e 0x20e23a1c2630e85) (w 0x73441e47c78c4e 0xd240d8823e9073 0x87441c483d857e 0x8fe1a48239047e)) (q (w 0x20fa428c2c30e8d 0x189c11848cb8ed2 0x8c618182fd0bc6 0x178246dc3ef0ec9) (w 0x8c441f82510ee2 0x86c46988f505fa 0xf92118c257022a 0xd4446d82518146))))))) (q (q (q (q (q (q (w 0x8c412a883f0b0a 0x95c10d88d31196 0xf2403a4231822a 0x19402184ff041a) (w 0x2ec401814b070e 0x10a420e81cd036a 0xd241a1823f046e 0xb0c3e385f70bea)) (q (w 0x1cea03ac1150c4e 0x146440d420d87de 0x87414880748bc3 0x27c0e688c30346) (w 0xb0c1a1823f0692 0x98c08a87350e8e 0x1d63a1825702ee 0x189c148c2630e8d))) (q (q (w 0xa4446407580ea 0x216402087c78472 0x159a42cc2c10136 0x45411280c5041a) (w 0x8ec469814a911b 0x1ce42d788c3913a 0xb0415f86af0b3e 0x10405d8735052a)) (q (w 0x1cec1f7873891f3 0x1cd43e385af11f7 0x23c23e3c0410176 0x16b42cf8739113a) (w 0xa5416088f90d5e 0x1cd405d80410f8e 0x98c3a4888d0f8f 0x45412b81770c42)))) (q (q (q (w 0x15ec2c8823a91e3 0x23e60e7860c8b23 0x11cc23a84050869 0x11d221ac5010aaa) (w 0x144c1d085558732 0x126424b889d086a 0xac01688d30b22 0x18e400244358b5a)) (q (w 0x20f402088c2892f 0x83439c85670b5e 0x1cd408a822502ee 0x239402d420d911a) (w 0x216421a87c70e92 0x4540bb883d0082 0x16b444687350bc6 0xb6c1a1420d841a))) (q (q (w 0x7f44494435852a 0x223405d820c8acf 0x18e61e1854e841b 0x95c47882630419) (w 0x16a414847398e86 0x95203ac73900ea 0x8c2148c30311c6 0x94e03a857704a6)) (q (w 0xd2411a82fd1071 0x94c14888930686 0x1d410d811504ae 0x1d40b8823084a7) (w 0x20fc46d88ca82e3 0x94c39cc09f0463 0x94e03a81710b5e 0x94c41ec8630f2d))))) (q (q (q (q (w 0x1b02129c1710b5e 0x61435f859f02f6 0xfbc3d641858bc6 0x131c3df4185830a) (w 0x23a40c246bf8996 0xa5416083331126 0x61635f821b04ae 0x61401483ef1195)) (q (w 0x23a4449418584ae 0x5ec01487930666 0x1e743c88799107e 0x95c06281850eca) (w 0x1ce441e86bf0436 0x16bc12986290c42 0x4540b885770b5a 0xfbc3d5407580ea))) (q (q (w 0x5c42d7817b8f36 0x1d603a82530c4e 0x2bc40187e10189 0xc0c4494171816a) (w 0x20f20c2c349068e 0x1dc447b82538b5e 0x1dc610d8115030a 0x1a72360c59f0d81)) (q (w 0x1b040f7869f11a2 0x7bc352469f8b62 0x23443c946c18fa6 0x16c434f87910f32) (w 0x94c0b688928d3f 0xccc12a86c10d3e 0xa402a82950582 0x16bc39c80c50462)))) (q (q (q (w 0x94e10d85770b5a 0x28c1aa835107c9 0x94c4698231107e 0x18a410d817f022a) (w 0x7740c087710c42 0x1a8a0bfc25700ea 0x1dd43e881ef02e2 0x1dc4313862902fe)) (q (w 0x1d40ee811504ae 0xd24106885082e3 0x1f1c3a4417f822a 0x189c310888d0e8e) (w 0x77408a817702fe 0x1d40b882630e86 0x16ec45b407584ae 0x14cc295817482e3))) (q (q (w 0xa3c2e3860d04aa 0xc4c420417f861e 0x8360cf82d68303 0x8c62d681470475) (w 0x952129c4251141 0x175c189860d03aa 0x167c3a743338b8e 0x1a7e2d485af0eba)) (q (w 0x1d2c2cf88ef0e9d 0x1d3a360c2950d62 0x1d74129873987de 0xa5434f823b0d82) (w 0x1d44358821b0e96 0x1a7e2d7873884a7 0x1d4412986c18472 0x9ac34f42538436)))))) (q (q (q (q (q (w 0x11841d287fa8e73 0x5fc307850f08c6 0x171c16b830f051e 0xaec19981a282ff) (w 0x504017803702fe 0x1d2c0bb87390476 0x1ccc10d82310eb2 0x1b0412b826b04c6)) (q (w 0x95c13187330436 0x1724474414184d6 0x504129875e82ff 0x200c41f87510216) (w 0x98c399874b016a 0x506135807504ae 0x1d440a0869f11a5 0x86c3a58257107e))) (q (q (w 0x1d413582630e66 0x94e1f787508283 0x2da147c8950475 0xca215dc009000e) (w 0x11a4450432985da 0x1d3c2d788d30476 0x20fc401875107de 0xe963a5821b016a)) (q (w 0x233a231c5190a95 0x94c3a7450f852a 0x95c13583a48d3f 0x1cca0a0c14100ea) (w 0x5041d2c26b04c6 0xbc072407580ea 0x16ec2e688b68283 0x128e2df84a28d83)))) (q (q (q (w 0x21ba39cc4450fcd 0x1832199c21b0666 0x7bc3cc47438c62 0xbfc1a347718d2e) (w 0xfbc3794775820a 0x48c11d80a30f8f 0x167c37947e1823e 0x1c0435487e10b5e)) (q (w 0x1c0c14a82c30582 0x1bdc090812311ea 0x222c2d787c68b3f 0x167e37b811f0b3e) (w 0x95c2cf82630dd1 0x1d613580750dd6 0x11ba2cfc42507c5 0xadc0d14701886e))) (q (q (w 0xfd439147c7858e 0x9a4393807504d2 0x73c44d407580ea 0x163430641cf8f8e) (w 0x1fee01683e48fc3 0x16142bb80a1018a 0x122e24585f29007 0x20f63a382a90d5d)) (q (w 0x184c30785330c61 0x1e2415486b4907f 0x133426587869083 0x177c40b883e90a3) (w 0x239a40bc5c50a56 0xd220c2c1850ace 0x12622b3c2bf040a 0x17d242cc5f30b12))))) (q (q (q (q (w 0x8e411f858d09c6 0x184a11fc2c30686 0x2da2c0c6110b02 0x52a308c21b043e) (w 0x1fba017c02f0372 0x47c01746138062 0x14fe272853e805f 0xdba23ec35708f9)) (q (w 0xd441b2436f86a6 0x5ce090817286cb 0x14420bac12102e9 0x138c289451189c6) (w 0x145627185148a27 0x5220a5c11f0295 0x47c0a64149823e 0x1fbe08f8838829b))) (q (q (w 0x13f22a0c4e50a81 0x136c27d44fd89b6 0x57608d815c89f7 0x57a0b0c11b02c1) (w 0xd341b5411b8236 0x4ce08c813282bf 0x14a21aec34b06b9 0x1374293436b89ba)) (q (w 0x11e626f84788a4f 0x216a09ac1190269 0x169444b45298e06 0x216e2d5889e9073) (w 0x128a128c5af04a1 0x99426144a38966 0x130e2d288588967 0x1fda0cec19d10f5)))) (q (q (q (w 0x16f430247f78706 0x73e19d81ce90b3 0x126a041c2790105 0x18dc00241198232) (w 0x126e3268196800b 0x65a31bc64f032d 0x198c1b941978ca6 0x193e33483728c9b)) (q (w 0x11e21b9c66b06e5 0x19dc23c46538cea 0x126e342849a88f3 0x18da326c6850c99) (w 0x1a0c32246378d0e 0x192e341864a8c8b 0x65a329c6830ca5 0x19cc31e41978cfe))) (q (q (w 0x190633986408c7b 0x1232ec6730cb9 0x19cc32740058ce6 0xdf61be80188c9f) (w 0x621aac3550031 0xd4c00c435186a2 0xd5e1ab801886a7 0x621bbc3770031)) (q (w 0x1c2c00c43838706 0x19a63b780188cc7 0x62335c7630031 0x1d2c00c46738eca) (w 0x19de3bb80188ceb 0x6233fc7690031 0x1dac00c46838e6a 0x1a1e39080188d0b)))))))) (q (q (q (q (q (q (q (w 0x62349c6930031 0x5c1c340198d66 0x1ace3768386802f 0xe1a006c00d070d) (w 0x1bf435940138026 0x11f6092847c870f 0x11e21abc12506ad 0x4743294479823a)) (q (w 0x194e3728662823b 0x19aa331c6fb0cd1 0x1bcc33946698de2 0x19ce37586748cd7) (w 0x19fa33ac7030ced 0x1ba434146778dee 0x1a0e37c86848cff 0x1a4a342c6e70d0d))) (q (q (w 0x1aa400c46878d1a 0x1a361bc87f68033 0x20a0e7c32f039d 0x4b445d40838436) (w 0x4c0068354865f 0xf643fa85310d27 0x2d405786728d53 0x17bc27584988d67)) (q (w 0xf841f2840b0b1e 0xb9443f46e78b56 0x1bb609684888dd3 0x1bee09688370451) (w 0x1414354844f0d25 0x1ff41ec83d709c6 0x138e2d3842507c6 0x1a4e15082a30d85)))) (q (q (q (w 0x1aa626684c70efd 0x4ac10a821310d5 0x1bea10ac2270456 0x2bc1a846fb8b46) (w 0xa8419646fd816a 0x1c862d088de8e17 0x237a39ac2e50491 0x1724254474b8b3a)) (q (w 0x4a3b2c1690ec7 0x17da3b4c44b089e 0x1dbe288876b837e 0xf8c1f0839d0b16) (w 0x1dde21287fd0b4e 0xbdc3fbc25d10fd 0x218e108822a906f 0x87c11d486b84ba))) (q (q (w 0xbb4193487b827a 0x1c2a44ac267111b 0x13b431c470b84ce 0xfd43bc489783e2) (w 0x225244fc3ef113b 0x10f432748958542 0x84439a443d8886 0x22de0f8832a9143)) (q (w 0x8ea45dc2610fb1 0x16a410d88c38276 0x1cfc25f87449197 0x1e2c26287c2919f) (w 0x1b6426286d091a3 0x12fc264877e91b7 0x1cfc262873691bf 0x1e44262877891c7))))) (q (q (q (q (w 0x12c425f87c491cb 0x1dbe3b785f291d3 0x23be22783c708d5 0x2034478c3d906a1) (w 0xb9439b48f787c2 0x166c39548fd8da2 0xe743b748ff8b32 0x169c40085d707be)) (q (w 0x13143954901884a 0x96437449038e46 0x241615487d88dd3 0x8a231cc4c90c71) (w 0xd1a483c12d0b46 0x1f1c0e789098616 0x7ec10188f2839f 0xd1a479c3490686))) (q (q (w 0x1f1c0fd890b8606 0xd641f348f391e6 0x73e0e78342921b 0x1c86390856f120d) (w 0x392487c20f0491 0x179a017c235005e 0x24462ce84850ada 0x244e1d081bb0a21)) (q (w 0x17e42fb81b51075 0x20ee2eb860e836b 0x80e10181fb0345 0x31a48ac1571199) (w 0x7b419640c7843a 0x136c26e854a922f 0x193c33d84fc9233 0x19ee10c824889fb)))) (q (q (q (w 0xcb248dc1b10295 0xdc1b242a5854a 0x247e05583e2923b 0x3400980170ce5) (w 0x248e0aa824a9243 0x249626d84dd0a91 0x1db43b984ed0905 0x1f2a493c34b069e)) (q (w 0x24a626d84e10bd2 0x196a495c5cd0e95 0x65e14282fb032e 0xa161cf803106c9) (w 0x16bc05480e507ce 0x196e27085e685f7 0x1282496c5d10bd5 0x180a28ec51d02a6))) (q (q (w 0x2072497c1c3038a 0x145c2af49318c36 0x9424449338c06 0xc5618a883a804b) (w 0x91a26fc4df0909 0x136c32d41c38386 0x196e14c892c848f 0x1582496c4770909)) (q (w 0x11dc24145618a56 0x960978024926b 0x4be1c683910911 0x122627084dd0c01) (w 0x24de30b861b0eb5 0x24dc3af86250fa5 0x1d7430f87d4926f 0x1e6a49bc9370fa2)))))) (q (q (q (q (q (w 0x13ac2f949398b5e 0x137e26d84de9277 0x17a249ec2e1064d 0xdc1a848919122) (w 0xa6416f8326927f 0x5c00986629283 0x16cc4664663801a 0x24e62d489389287)) (q (w 0x248249fc11f127d 0x19c03847598eb2 0x1c6174832a80cf 0x10ca490c5d50c05) (w 0x2072219c3e50736 0x25162d482cd0a0e 0x149a408c6171021 0xa6449e49478d02))) (q (q (w 0x2526175832a927b 0x5b6297816d094d 0x19da297c5b71229 0x1e9c00b800d0026) (w 0x24562c983e28f4f 0x181e30485690c0d 0x1826124856f103d 0x8140fe87eb0e85)) (q (w 0xe6c1b247438c3e 0x25c4a5c3e307ca 0x176c2fa494d8012 0x25460068364929f) (w 0x254e30585890949 0x181a4aac5bd0c05 0x7f40d149578a2e 0x47c11b41fd840a)))) (q (q (q (w 0x25143f542378246 0x25662c6823a928b 0x224c3f585390b01 0x16f4304495b857e) (w 0x7540b9460985ce 0x11f20eac4a9094a 0x25c1f2447d89ce 0x2206298888089cf)) (q (w 0x20024aec06101c9 0x1c24afc505085a 0xe741b2407183c6 0x25860ad824a83c7) (w 0xdba4b1c2a30bd1 0x1924b2c047076e 0x9e03b8079004e 0x8e203cc2e7064d))) (q (q (w 0x16e42f049678136 0x1fac15f88c88bc3 0x16a411f48c98c42 0x171c44d423f8c4e) (w 0x25ae31185f292d3 0x17ca4b6c42507c1 0x171c0e7496f89fe 0x7f448541cf860e)) (q (w 0x25c647382b70f8e 0x1d0a448c59d1121 0x1c423a1c5c50a56 0x1c624b9c70d07ea) (w 0x24c24bac715097e 0x14cc3e383410aa2 0x186c0e745519136 0x25de30d889a839f))))) (q (q (q (q (w 0x3124b8c62512e1 0x1fac1a1497980aa 0x564466497b8ace 0x1c3425d871682b3) (w 0x25f602080c4919b 0x8ec4bfc28f0295 0x118e25b84629303 0x8e24c1c5d50c09)) (q (w 0x132438c49858b5e 0x261e23d84928e33 0x15424c4c5bb0fcd 0x1140ba4551928a) (w 0xf061e0854e928b 0x2442074c5b901d1 0x10942fc498b824e 0x45e08b88f2931b))) (q (q (w 0x23ce23b84af0909 0x922411c5cd1045 0xf8a4c7c2110b6e 0x24fa4c8c3df006a) (w 0x24fe11a8239043e 0x1602443c8870c05 0x12fc24149938a66 0xd2e1a7834b0b32)) (q (w 0x8d24cac2a91175 0x182a4cbc27d027a 0x11b24ccc5c50a56 0x3bc433499b877a) (w 0x1d9c1fa8760933b 0x267e22785808ec3 0x16b443d49a18a62 0x4f413c823490f7)))) (q (q (q (w 0x14c422b85809347 0x169c21885fa934b 0x175c16385f4934f 0x167a4d4c50d0b4a) (w 0xe6c1f249ab8b4e 0x10cc1f149ad87c6 0x26be0f5832a8867 0x249a4d8c5cd103d)) (q (w 0xf823b6c76d0b3a 0x3ec23749278846 0x10e621c89b09367 0x8442d082590455) (w 0x49c04386e6936b 0x8aa4dbc2290456 0x27445649b9810e 0x16944b748ad8b4e))) (q (q (w 0x26ee2c585f692df 0x11ba4dec5550bf1 0x208a4dfc627022a 0xf641f149c18a32) (w 0x63c0e883469387 0x271e079832c938b 0x144a4a7c4ff129d 0x189c41949c98382)) (q (w 0x6862d281a09067 0x10224e5c2e70649 0x1602204c44b0bba 0x17ca4e6c3b3076a) (w 0xe541cc83df0b16 0x45423949cf8b4e 0x274e080845a93a3 0x922442c2a71109))))))) (q (q (q (q (q (q (w 0xf0c2a649d585ce 0x1db43b949d783e2 0x1dce0f6854c8edb 0x27662b183b50ab9) (w 0x216229ac5350ab9 0xbdc367485985ee 0x2776311882a93b7 0x175c27f86170be5)) (q (w 0xa8444649df8b4a 0x10942d383de93c3 0x109430c880093c7 0x28c2d7823a93cb) (w 0x27a601b86fc93cf 0x22524f5c1eb0e15 0x24411d489581da 0x22024f6c5ad027a))) (q (q (w 0x220630e8375078e 0x4c00680170cd5 0xc4406347978f2e 0xc460fa8826818f) (w 0x1292413c5c904a9 0xdc0a449ef8b8a 0x12ec26487c48293 0x25a60c089688f8b)) (q (w 0x17cc0df82890345 0x248c09a49f18bee 0x195432880050c8a 0x8a40d685ee93e7) (w 0xea40af49f5855a 0x27a64f483e08753 0x1bbe37a83f50ddd 0x1bd62d780ab1185)))) (q (q (q (w 0xaa4461c0ed064d 0x9bc04f88ca93ef 0x27e615483269197 0x8ea4fdc4ed1221) (w 0x3fc1a149fd8b26 0x14ac2e2889a93ff 0x13ac14a85fa9403 0x281608a83469407)) (q (w 0x159c44987eb11a9 0xa5442548d592f6 0xe8c0e085109097 0x25ee21585f68383) (w 0x27fa459c0871165 0x26ec2cf49ff84fe 0x11d22cfc5a7084a 0x10a44de49bb8766))) (q (q (w 0x44c1e78472937b 0xf842d58284940f 0x282e1f18a0981ca 0x11e208ec34f0239) (w 0xe8c4e4434f869e 0x26a630d89a888f3 0x23ba4e4c6171401 0x12c44a148ef8c3a)) (q (w 0xe5e1cb89ce9287 0x20ca4a7c5a5129d 0x16bc48f48338b52 0x273e13e89ec923f) (w 0x215a346c41f0d19 0x170c39a44af895e 0x1bb62d186ec90af 0x2532260c4c1112d))))) (q (q (q (q (w 0x3bc03848978b5e 0x22061c0888080e3 0x612407c937101d 0x1874271418584da) (w 0x240630c890089c7 0x13f247bc0a311ed 0x187c46a44fd89b6 0x24de0fa89c491ab)) (q (w 0x263a08bc627022d 0x168c197494d84c2 0x154630f8550865f 0x273a135c26b12e5) (w 0x12d429749c5843e 0x12be2dc84ae8a5f 0x21aa44bc3d9112d 0x16a42a8486b8b36))) (q (q (w 0x12f426387ba8aa3 0x233643688cc939f 0x9320e0c1c101c9 0x21a2126c1570b82) (w 0x55c12549ed8c32 0x28361ce85f89403 0xd9218ac5c70629 0x9444d68037091a)) (q (w 0x198a246c0a30b5e 0x9f44b346638f7a 0x259e263871a8f7b 0x264a4bcc09f12f1) (w 0x264e15f88930fd6 0x28c2d7897f13cd 0x283e08a80c492ff 0x15c06280ff0575)))) (q (q (q (w 0x9ec37a80a30436 0x1efc26287869423 0x16dc39d47bf91be 0x13b44794a138b6a) (w 0x285629c861491e7 0x225a439c8730e95 0x28c4be8683138a 0x1ed447488e0942f)) (q (w 0x23ac3dc899312b6 0x1edc2198597080a 0xa54161833d06b2 0xf943d7840b024e) (w 0x271447b89e70472 0x16bc007821f07b2 0x42437c87b30146 0x3e13d8a11142e))) (q (q (w 0x1ed43d888f30f5d 0x14cc29c8127027a 0x1edc0ed818d0b2e 0xb0c44983310672) (w 0x20a0edc6f90f66 0x8e411a8593091a 0x1ecc2d781db0107 0x1140218a1701fe)) (q (w 0x1a0c13d80a300a6 0x20a021ca11001e 0x285c07f87b30b5e 0x1a0c13d80a300a6) (w 0x1eda041ca11001e 0x1ee404182c30fd2 0x285c07f86d70086 0x9ec05a873d0f3e)))))) (q (q (q (q (q (w 0x3e508800f0d06 0x252a021c3f30f55 0xfec3bd40838b26 0x3c198c3f303b7) (w 0x12ac27288c4801f 0x26ec23743398b8a 0xb1618682c4867b 0x225a037c31700dd)) (q (w 0x20ba04bc09710f6 0x121c242838f09e2 0x10ec300430d8dde 0x1104417438f8ba6) (w 0x32202c6ef0876 0xc52219c3cd0792 0x1bbc10a43158c32 0x121e377862e842b))) (q (q (w 0x18ca246c6ef092d 0x1bbc00244978dde 0x13963778654800b 0x1942317c6ef0cad) (w 0x1bbc24d46338dde 0x18de37786368937 0x65a328c6ef105d 0x1bbc4f941978dde)) (q (w 0x15ae2b588988cab 0x1c4232bc00509c9 0x191a377c7a1025a 0x572417c135000a) (w 0x1a0a0aec6330c96 0x1ecc00b800d0026 0xe6e1cd8a0c8f67 0x215243dc12d0459)))) (q (q (q (w 0x48444748558b1a 0x19343378418911f 0x8ac011882e8833 0xeac2a4464d8452) (w 0xb4a300c51f0c02 0x149a0cfc199033e 0x2344534527838a 0x9c4118408d882a)) (q (w 0xfe43c64415813e 0x20be44f866f8ef6 0xf9a44cc26f0de9 0x263a453c5af0156) (w 0x9743ff48c584ba 0x23ce26784a691d3 0x8e449f859304a1 0x24fe2d780a312fa))) (q (q (w 0x256e25380490949 0x61a251c1570945 0x1fc062498f82ae 0x1fce2e687f29327) (w 0xdec4ddc3f50f4d 0xdee3c283850702 0x263a1c0c4f50ca1 0x251412a438584c6)) (q (w 0x25160508a0e8f0b 0x18324c7c0a10189 0xa5449549f38b8a 0x124c0a48490941b) (w 0x2846043886a8293 0xdba4bbc5c512ed 0x1d44b94a17816a 0x286e07688669433))))) (q (q (q (q (w 0x287610d827112fd 0x12124e5c2611395 0x9520d5c1ab035e 0xb9c12241af8afe) (w 0x18bc3404a1f82ae 0x28862e685e88d03 0x89a3f9c2e70fe5 0xd941ef4a23824e)) (q (w 0x13c42778650944b 0x28a61df854e944f 0x8a23f9c5b90fe5 0x126c33c4a2b8426) (w 0xb861708920945b 0x125a2a2c5451045 0xc92490c63302aa 0x7a41924a2f83da))) (q (q (w 0x18dc32441e9854e 0x179c1c485488c6f 0x18dc08d438989e6 0x179e22286088237) (w 0x22a2304c02d07c1 0xc40724637814e 0x1ffe13387fe8c93 0x18ca518c56d0941)) (q (w 0x5e41144a3385ba 0x253251ac32510ee 0xeac2a6494d85ca 0x114c18a43ab875e) (w 0x188c167897a862b 0x13e627c85e892f7 0x153a1c7c5b5071d 0xa841134a3783e2)))) (q (q (q (w 0xa9c27c4a39825a 0x28ee05986d689f3 0x201e04d8271100d 0x246251dca3b0e79) (w 0x54c328491983da 0xbc44c14a3d86d2 0x84409481189307 0x11ec4f74119825a)) (q (w 0x199a4f7c4cf0a56 0x28aa206c413081a 0x7941524413853a 0x16942f88498854b) (w 0x28fe13d82349457 0x20ac14a8a230985 0x40435344c389fe 0x188c31287529447))) (q (q (w 0x290631387b88c4b 0x290e091812104a9 0x291630d86190ea5 0x29065228a410ebd) (w 0x291609482ab044d 0x23ca523c52b13e5 0x23ce2e2847b0a56 0x29262e383070c1d)) (q (w 0x124247ac27511e9 0x23241a14a4b8b12 0x29361bd827b022a 0x1faa527c1ed0a9d) (w 0xdec0d147eb86f6 0xbfe1bd82fe8347 0xae2168c37b05a1 0xdec44942b986f6))))))))) (q (q (q (q (q (q (q (q (w 0xad61bd82b49127 0x205a46bc37b11ad 0xdec0c2481786f6 0x1fbe1bd87ee830b) (w 0x239a0c0c37b0301 0xdec3ba48e786f6 0x1f1e1bd87c68eeb 0xcca437c37b10dd)) (q (w 0xdec45f433386f6 0x361bd800c917f 0x6d2460c37b1181 0xdec10141b586f6) (w 0x4e1bd80128407 0x1da200bc37b002d 0xdec4a8476986f6 0x23261bd88c892a3))) (q (q (w 0x7f22a8c37b0aa1 0xdec46a41fd86f6 0x1d0e1bd874291ab 0x73a4b8c37b12e1) (w 0xdec08b41cf86f6 0x27c61bd89f0822f 0xc424b4c37b12d1 0xdec219431186f6)) (q (w 0xdee1bd888e8867 0x171c18382910f09 0x18a40c2488f8436 0x1a16006868494a3) (w 0x294e35780b30d4d 0x19fa52ac2e309c9 0x143c2f748f591ea 0x17a2287c4ed1222)))) (q (q (q (w 0xafc3f54a578ade 0x296e1a3834914b3 0x7fc44987eb0685 0x1a1252dca5b03ea) (w 0x1faa342c0170026 0x29761a1834903fe 0x2c008812111e9 0xc42090c0150246)) (q (w 0x5c32948f5856e 0xc441a34653801a 0x297416382b70fd6 0xbf41884a5d8c36) (w 0x242a17ec3490686 0xbf415b87c70622 0x20962bb882485fb 0xd3a485c05d0071))) (q (q (w 0x47c11d434f8c5e 0x1842884a5f8246 0x18607285fb00be 0xc5e2e283171429) (w 0x14464238a230d75 0x211e0fc82010345 0x1b32090c121039d 0x4d20e7c0fb021e)) (q (w 0x42c3584a158c86 0xe8c0314a23822a 0x4dc4bd80610bf6 0x265c07282350b1a) (w 0xb3c04d87e50f7a 0x1162030c5a904fa 0x18e41d889b0776 0x1a221d1c1dd1051))))) (q (q (q (q (w 0x194a3dec10b0226 0x13ac24246538026 0xbfa414c1270fcb 0xbfe4ff834903fe) (w 0xb1c15b83110ee9 0x180a17fc62705fe 0x40417f497b8a42 0x180c293832485ff)) (q (w 0x188c1e384708a4f 0x27fe4978324932f 0x292a2a5c5210a95 0x25bc26a84ff0b4a) (w 0x15062a084a69497 0xe624a84790071 0x9540c681b30301 0x4e441c44798b8e))) (q (q (w 0x68c31880c69073 0x2986311896e818f 0x298e27f84d50925 0x8d233fc0ad0cfd) (w 0x11aa532c09b0572 0xde41cc847513a6 0x274e3b785f306ea 0x68a2a5c92f0a95)) (q (w 0x8e411a821d026e 0xe06279838094cf 0x27b20e4c1c90c05 0x27fa4f6c5370b8a) (w 0xd9c25749ff85d6 0x29a629b836e86cf 0x19d233fc0b10cfd 0x65a33ac0b1015a)))) (q (q (q (w 0x13ea0cbc24b038e 0xf2c23a4a2d945a 0x2bc05a866894d7 0x26ce22989b294db) (w 0x29be08482b50691 0x27520adc15b0cad 0x1f1a12cc21104b2 0xb7452a42918522)) (q (w 0x275617687cc8caf 0xaf416888470a69 0x253c42389d8857b 0xaf626a84ff057a) (w 0x19ce05680b10ce5 0x1bfa168c2d10bed 0x46237fc11f14c6 0x7340da41198256))) (q (q (w 0x253e4d487ea836b 0x175c30683bb1075 0x85652282149077 0x212e113884b065d) (w 0x25ca4ecc57b0949 0x1afc4ba4a4584d2 0x25d6428870c8d7f 0x2f60b480bd0325)) (q (w 0xc4642483110325 0x25da424c9670f85 0xdec18845398a72 0xdee2a084a88623) (w 0x1f1c16387eb0a71 0x340098668858f 0xa244134539802e 0x68a2a0c8470516)))))) (q (q (q (q (q (w 0x176c0b685f90a0e 0x15720b6c5f70b12 0x24b22aec5070366 0x133c4c3492d896a) (w 0x14fe29f889a92cf 0x15562f985550edd 0x25de2f985890291 0x1dba1c5c38b09f9)) (q (w 0x20ec29f44fd8732 0x20ee14482d28a7f 0x20d227ec4fd0be5 0x42c38048358b96) (w 0x261e09482288e03 0x2262026c04d030d 0x86c20a48998436 0x19fe059867e882b))) (q (q (w 0xb12037c45700dd 0x16c440d42c58c42 0x18ee2cb863a88af 0x246233dc5c30cf5) (w 0x16f412c481b8996 0x1bfe09286fe84b3 0x23821c2c4bd0709 0xae406344bd8b3a)) (q (w 0x9e613c8a5a818f 0x182090c2410241 0x16844b140618216 0xbf613982fc91c3) (w 0x27d211bc23714cd 0x168404649198b42 0x258e3108a4c811b 0xe02136c26d111d)))) (q (q (q (w 0x136c513438189b6 0x27d612f8a1e911f 0x4621a6c34d1479 0x1664287411984b6) (w 0xc3626f830c8a1f 0x8e232ac5c30ca9 0x2a42d48431122a 0x169437f4915859e)) (q (w 0x48613a81208dff 0xbfa030c42b00c1 0x12fc2874a1f84fe 0x289e1d884a48a1f) (w 0x274a4eac44513a9 0x60a51ec5d9083a 0x1a041b54a4d8972 0x1a0613a897086d7))) (q (q (w 0x8da4b8c3c908e1 0x1aa4386423790de 0x1c54258871694ab 0x131438a4717939e) (w 0x25d238ac6a914aa 0x52238cc8510e32 0x25d623d8967036e 0x14a612088cb0a51)) (q (w 0x1e0211bc5a9046d 0x1eea465c4c50962 0x1eee465877f0976 0x12de3c384b70f01) (w 0x582425c12d1095 0x17642f9403d807a 0x13fc4ba89dc82c3 0xf2423648cb899e))))) (q (q (q (q (w 0x2541ec8724939f 0x202e163880a8e4b 0x2002019c03307c1 0x1dae2d385d70ed6) (w 0x1ee20efc1df1291 0x1e5a4a4c6230c2e 0x153a3cbc41d0852 0xd2252ac1ad034e)) (q (w 0x68a0dac343036a 0x4fc42d41cd839a 0xd4c3b24a5b88f6 0xefc1c9435386ae) (w 0x13921adc4ef06b6 0x8aa14dc29b0556 0x168c43d42138426 0x169c21882d08557))) (q (q (w 0xf4c219836485a3 0xd421c9c3950762 0xd7c1c38013002e 0xd541f3439586c6) (w 0x4c0068951002e 0x4a432a43b1870e 0xf5c1ca4129825a 0x1d841088128877f)) (q (w 0xdd41bc84588253 0x116614682d28867 0x1d84243863f011d 0xbd40a88876890f) (w 0x13ac1de8a4e8c7f 0x1fe23b2c5f308ea 0x123fcc0310166 0x1a4039487b8112)))) (q (q (q (w 0x6d631381b480d3 0x248c08c82f10491 0x341a941198422 0x1a341e583870026) (w 0x188c2128475067a 0x1b221a9c0af09a6 0x2f2355c6ab112a 0x9dc1a9816d0a82)) (q (w 0x10942d384d302d2 0x278a05ec5c90c46 0x5c1c3835506a2 0x1a341e58013001a) (w 0x188c2128475067a 0x1ccc37580bc82db 0x5b408a826704ba 0x22e448340bd9432))) (q (q (w 0x24322a0c12d06a7 0x169c42586fb010e 0x1bec45982268d93 0x18bc4a346eb825a) (w 0x22404580049167 0x24361b289e29173 0x241a14dc8b90535 0xf5c1ef48b98422)) (q (w 0x28024a3c5a7083e 0x280612e89518422 0x9524bac4cf12e9 0xc62531c5850b26) (w 0x165218cc1990336 0x48c092838707ae 0xb4c1458594824b 0xf5c4ef876b08fa))))))) (q (q (q (q (q (q (w 0x169c4e48063083e 0x6cc2af428b8bae 0xb4414542d38a0e 0x226c20f85330bee) (w 0x18e2eb85a700c6 0xe52145c3b305a5 0xb464b78a4b0bb2 0x1dbc169c39d07c1)) (q (w 0x11f62eb85a71002 0x1bb2283c11502d9 0x13ac1f3853386b2 0xfd43be45958b16) (w 0x15c43f2896a8edf 0x169c36489070b16 0x17da3f2c12d084a 0x1f9414a898d0b2a))) (q (q (w 0x10942d3884b010e 0x1f962c583de8b2b 0x130a425c4c70b29 0x130e2d383e7010e) (w 0xf1c4cb83bb0abd 0x25a414588688777 0x1b5a145c5310b8e 0x266244dc9a50dd2)) (q (w 0x212c32949698896 0x23ba329ca190cc6 0x28642ca4663884a 0x198c3e188490e36) (w 0x23fc282868d0ca6 0x1f0c42485948ca7 0x286421288010e36 0x1652329c65311fe)))) (q (q (q (w 0x44c0b645a38b46 0x21261fa878a8cc7 0x17f2425c42513be 0x28c27145fd8146) (w 0x492372c6e50e36 0x10942d384e311de 0x7ac1728322824b 0x4943af86a50dc6)) (q (w 0x16142c5839d052a 0x1ff407581130202 0x5b4406896d0b3e 0xc8e50c84250146) (w 0xdc4f346a58dca 0x1d241388a1d0dcb 0x162c2c9839d024a 0x20344b687fd0b0a))) (q (q (w 0x25b2092c4250146 0x86c1388a1d0dca 0x247411d439d8146 0x1ff44b685930a0a) (w 0x1b9621285a71356 0xb4420f842d0f65 0x211c29a81a28e37 0x13fc2c485db1072)) (q (w 0x14d43e345db89aa 0xc2c4cf45358412 0x1ff428283b08f67 0x1e2a423c68d0b4e) (w 0x2476346853912be 0x10940b680b9108d 0x25be1fa874c908f 0x23be21288ef1091))))) (q (q (q (q (w 0x25b42c986f506c9 0x109440680a304fa 0x169c4c8890c8deb 0x176c168490d884a) (w 0x1fb608a87ec8bb7 0x10942d385d709fa 0x1094051847c932f 0x28761aa89e2934b)) (q (w 0xe541c3800d002e 0x10944df844b0ed2 0x11623b4c9e50a16 0xf5c204880d115a) (w 0x10262d384251042 0xe1c009835107bd 0x162c0508093072e 0x274c3bb8475147a))) (q (q (w 0x116621285a7022a 0x1a61c1805100d1 0x1eca456c1150679 0x1094456453d8a7a) (w 0x1fd4406883a8f67 0x11ac08583b5139a 0x12aa3fac44f067a 0x14ec0b7836d86da)) (q (w 0x1fb43b484fc82df 0x274e2eb84250b4e 0x11d225bc7c5096d 0x175c27e847d0172) (w 0x11623e2c4250b4e 0xf4a22cc425115a 0xa544dc4a3d822e 0x26e62d385f707c6)))) (q (q (q (w 0xaf637c82bd0e35 0xe5c486c58b1219 0x292e21285a709fa 0x169c2ec848b128d) (w 0x299e1c383548917 0x37441d819f0a7d 0x10942d388210ed6 0x1a0608a868081bb)) (q (w 0x1dba4f6c44f13d9 0x13ac1a9476f87e6 0x169c2fb8801052a 0x250a1a9c5d7025a) (w 0x20062cc892d02f2 0x1de03b81bd004d 0x60a496c3f50e19 0x200201ec189007a))) (q (q (w 0x28aa400c4630a32 0x341ca801706ae 0xd5e216841f0026 0x107e0888275068d) (w 0x17da216c5cb1275 0x118a3f2c5a70fca 0x25da074c0e9085a 0x127423184eb09ae)) (q (w 0x162c49d442d8b4e 0x15062d386c90a82 0x11dc0a9838f0619 0x9ec49f41538a32) (w 0x10c40e089a6861b 0x146c1b483088383 0xda602a86688613 0x146e06c80d510d5)))))) (q (q (q (q (q (w 0x2452364c081016d 0x24ee39186b504fa 0x1d324a1c4c90f15 0x1f4a4bbc755098a) (w 0x6dc41d49439286 0x10c4031828b06ae 0x185c4ef80b3103a 0x1bfc27f85a70b8e)) (q (w 0x12ec3c540638a86 0x12fc3aa43578f92 0x16543aa44318eb6 0x5b4283871f0e12) (w 0x189647f8a190c4a 0x1dbc384c50712dd 0x1cf412687288e3f 0x1c8a126c7b10e26))) (q (q (w 0x1c74396872b0946 0x16543bf44a38e0a 0x128c1fa86230e1a 0x1c5c1f988ff049a) (w 0x27d4191424d84d6 0xfd438687810e6e 0xc6c126876f0c46 0x1e4352424d8e3e)) (q (w 0x1e618d86231432 0x1e4092888d0d95 0x28c080859f052a 0x1e631180eb1432) (w 0xe541e584c30d09 0x77421b83bb08e2 0xc9c07589cb103e 0x188c4c6829505ce)))) (q (q (q (w 0x25ac2c585d90b96 0x49621285a709fe 0x494191c3f50e6d 0x1dbc1268a191096) (w 0x25ac2c5880d0e3e 0x93427f876f084a 0x2e43fe41258b4e 0x5b4312824d89fe)) (q (w 0xfcc4668623084a 0x123c3fe43bb8ede 0x28c4f3896d0dca 0x86c311842504e2) (w 0x1dbc09283bb0947 0x1c1435586528777 0x5b408581010c46 0x1a3c2d1869c8987))) (q (q (w 0x2841b245958c46 0x26342cf87e50a0a 0x16540f5832d052a 0x188c50c84250986) (w 0x9340b6811301d6 0x1dbc311842502da 0x49425183bb119a 0x20d40b841258ede)) (q (w 0x265c22c424d911a 0x4941fa874d0777 0x1ecc3b444598ede 0x14e427581608947) (w 0x11d41de83970a92 0x1e1c28c8115115a 0x1c642d383f50f16 0x1d620b0c4a3084a))))) (q (q (q (q (w 0x1dac28587f50812 0x10942d389e51042 0x5860b0896e8947 0x584261c3f50f01) (w 0x5863b7812508b2 0x1dbc0b0862712dd 0x11662c5880c82c3 0xc2414b81530f15)) (q (w 0x12cc096854106a6 0xfd43c387230efe 0x16d447f84250ec2 0x28640928719125a) (w 0x1dda0a9c1610ede 0x4940a982978146 0xa5442e41538ede 0x175c41087650613))) (q (q (w 0x6941c5435383da 0x118c3b9838f0882 0x1e2c28c80e9085a 0x1c343c381ed06a6) (w 0x169c2f1876107ea 0x11fc50c84250e32 0x54c0b0876f024a 0x40419486d081d3)) (q (w 0x1fd419e878b01d6 0xf5c14a82cd072a 0x28c406859f12da 0x1e1c0f6831b084a) (w 0x54c07483f50e1a 0x3a60b0876f024a 0x12841c782e10699 0x200427884ef095e)))) (q (q (q (w 0x1dfc3c584770a32 0xfd438687870f06 0x58409287190b6a 0x54e3b780e90c32) (w 0xe54248858f13c5 0x4042368451089a 0x1dcc36884eb077a 0x10942d389d508c6)) (q (w 0x1e1c3c5851903da 0x18640a983f50e1a 0x49426b871901d2 0x3a626181610ede) (w 0x13f42c280dd08e9 0x1864480847d134a 0x37621285a70bae 0xeea092c3d708a9))) (q (q (w 0xd9c3af41538c4e 0x1d6c3aa80dd0e9a 0x5863b7871f02a6 0xb3639b83670e89) (w 0x12194c2a11185 0x1b421a6c65712c2 0xd4e36f86e306ce 0xd9e31188ef108d)) (q (w 0x188c1fa88ef1239 0xe2c2f386d08717 0xfd4130816d0202 0x12bc1f587cc8717) (w 0xb9c1c7c3f50f0e 0xe2c06e878b0efe 0xfd43b781610636 0xeee28286f48717)))))))) (q (q (q (q (q (q (q (w 0x172c133896b0e46 0x10942d38171049a 0x1b440b680eb0c46 0x3a40b6810107ea) (w 0x9363b7836702c2 0x21221f5c5290e61 0x1dbc0b0831b01ba 0x2cc16640dd849a)) (q (w 0xe3c17685ff06a6 0xd4e1fa877e859b 0xe2c12680dd059a 0x14d440740dd82c2) (w 0x178c21289dd05a2 0x1bfc27f84d508fe 0x14d449841618a86 0x5843a987b90e36))) (q (q (w 0x252427f84d50b4e 0x1cf20b0c5430dfe 0x1ee438d80631136 0x58418d8949044a) (w 0x176c530406387de 0x9362a186ff084a 0x2074298855d1075 0x1ee415e871b00c6)) (q (w 0x25240b0831b049a 0x169c1f784d509fe 0x1ecc4e94063844a 0x23d41a341618946) (w 0x454381827f036a 0x1dbc21281610ebe 0xfcc52080630b4e 0x1d4c4a787b8857b)))) (q (q (q (w 0x123c2f942cd8df2 0x17642458947126e 0x26fc0da845b0f8e 0x9fc17f8115115a) (w 0x10940b0875f0e06 0x169c52082bd059a 0x25b2031c3f300c6 0x18643fa8409072a)) (q (w 0x143421285a71042 0xe1c50e416193ca 0x24c0508013072a 0x18640b087f50812) (w 0x142c21285a71042 0x21240b0c9e50a1a 0x3a406e80630636 0x287c36840638ede))) (q (q (w 0xaf61fa874d0de2 0x1bc4313811505f9 0xb361fa874d0e6e 0x3a416688370579) (w 0x93215ec0630ede 0x2cc368424d8c46 0x1e1c39b89d5059b 0xaf403183f504b2)) (q (w 0x3a406e876f049a 0x203413e89fc80c7 0xaf6391822f027a 0x18c2d383ef07ea) (w 0x3a406e876f084a 0x18643e240638986 0xbb419440dd86ce 0x129c024836e81d3))))) (q (q (q (q (w 0x83c43a42d1894a 0x25ba17fc8571176 0xfcc312815382a6 0x96439143678ede) (w 0x1bb21c3c3f50f16 0x162c1ac86fb1406 0x10942d389ab12da 0x27451c86b48717)) (q (w 0x1dfc391838b010e 0xd9c1fa8a190e1a 0x1c240a943678ede 0x17fc06e41538ede) (w 0x54c1c380dd8ede 0xca408586b4870f 0x15c05082ed018a 0x9dc0598a6d0da2))) (q (q (w 0x1c8c39b878b04ce 0xd9c3b780dd07ea 0x25ba0a9c38702a6 0x1094406858b1066) (w 0x5b2194c76f02a6 0x1dbc0a9839d00f2 0x186442440798652 0x1dbc0a98079052e)) (q (w 0xa5445a846c852f 0xec411e8393076e 0x1c1b0803703aa 0x164c2c280a31432) (w 0x136440683d70b1e 0x7b44e5400785ce 0xa541fa870d0f0e 0xa5c00381e30bf6)))) (q (q (q (w 0x25b41ce80630b4e 0x1094406858b0146 0x1e4194876f02a6 0x1dbc0a9839d0646) (w 0x1e62c581c0800f 0x10942d383bb12d5 0x1b8a0e0c42508b2 0x1d24080826105fe)) (q (w 0xddc1f586c512fa 0x225c4b68a5f06c2 0x9f403086f501ba 0x8943b785a70146) (w 0x756194800702a6 0xbfc4be81010da1 0x1bd44b6836106ee 0x1bc449d80a304fa))) (q (q (w 0x169c13083f5112e 0x1c0a982250ede 0x11144ab41e38652 0x11c36584ab05da) (w 0x5944be80b50202 0x16142c7836106ee 0x225c4b68a5f046e 0x169c13e880d0dea)) (q (w 0x54c3b78063084a 0x78c0ea8329000e 0xc9a003c1530146 0x234417683f5109a) (w 0x40446d896f01ba 0x5b405e80eb0216 0x1dbc03189030a0e 0x1dbc0e080070f7e)))))) (q (q (q (q (q (w 0x1e00387150f7e 0x17ec05ec48f0479 0x54e1b1849881bb 0x5961a8816f10dd) (w 0x107a0a9c14702a5 0x15ac101873705b6 0x17dc4dc82b70422 0x14e41e985d907ae)) (q (w 0x1e2c23a8437072e 0x202c08a89bf115a 0x1bc421285a70c4e 0x1cdc17682cc8383) (w 0x1d340f68259064a 0x5843c5870d0f0e 0x232c391859b0382 0x18c50c84250b4e))) (q (q (w 0x7561fa80070ede 0xd544be8a6d0501 0x42c31b8a0b0e4a 0xa5415086b5013a) (w 0x166c0e0874d03aa 0x18c2d388cb0e46 0x1dbc50c8425000e 0x3720e0c3f50de2)) (q (w 0x25b41ca836302ca 0x162c2c983d907ae 0x70440680a30b0a 0x11ec2d383f50de2) (w 0x1dbc2128063000e 0xadc02c831081bb 0x11d40da839707a6 0x189c13f8115115a)))) (q (q (q (w 0x1cda0b2c4250b4e 0x5843c5825914da 0x1bc415e81650e9a 0x10942d383ef07ea) (w 0x20e452d876f049a 0x18c003847b09a2 0x126c32c400781ba 0xb4334406383e6)) (q (w 0x63206ec0c512fa 0x4ec53281f70ce2 0x164083800b00ba 0x2ac118410784fa) (w 0x1cbc470875682c3 0x6d60a8892082cb 0x199c206840f090d 0x218a0e0c761092e))) (q (q (w 0x4a411441d58b42 0x106c23641e38422 0x11444e741f3889a 0x5662de815883ef) (w 0x235c3ba82b303f9 0x1a341e942318ace 0x20ba11bc37906fe 0x8dc417424d87b6)) (q (w 0x1074235846f0226 0x1d3c0038750846f 0x1a0413a8a3c852f 0x27aa15ec37906fe) (w 0x15dc0d742ff81e6 0xc462258a48835f 0x189c20e82bd08e9 0xa4215ec1150dee))))) (q (q (q (q (w 0x13a42fc88550b92 0xef42a7854d09d6 0x45c265877108ea 0x1c3c34082750f32) (w 0x1c379879d05fa 0x107408a82bd07de 0x45e31385d90622 0x116a148c5b10f59)) (q (w 0x189c237833d0166 0x45e08a8121022e 0x45e08b8425105d 0x17ba090c2f711d1) (w 0x49215ec5ed0aca 0xa6420241258842 0x2b41b442fd854e 0x3144be86d10d2a))) (q (q (w 0x27bc02488f28653 0xd4615689868093 0x36e06d828d05ad 0x8e2129c253052d) (w 0x89414a82a90d5a 0x88611081fc851b 0xd562e885cf0701 0xad608782b50685)) (q (w 0xd9e1f780070f1d 0x4400583f50cd1 0x1062005c6f7002a 0x199422440118722) (w 0xf8420582bc86d3 0xda21bcc3590902 0xa54476437f8a46 0xe2e4ed8248870f)))) (q (q (q (w 0xf821c7ca450e41 0x106c2374393884e 0x48c13d89e6873b 0x221c4e54123823e) (w 0xec62cb85cd05ce 0xd221dbc5cd1145 0x19421ddc3430fde 0x103c14f82b10a96)) (q (w 0xdf44dd429f882e 0x19a4005838306ee 0xdde08a88148563 0x115a1bec619046d) (w 0x1d2a1c1c3ab0a3e 0x173431d8601053e 0x2bc33b429f89da 0x28c4c243eb816a))) (q (q (w 0x9ac09d83ea8813 0x98439d82670e4e 0x9ac4f3882e84d7 0x99c393821b04ae) (w 0x26ca135c2610e76 0x241a206c61d084e 0x3bc196441f914a 0xce01b8032885b)) (q (w 0x3201bc1ed1499 0x32224c42f0842 0x115601984230836 0x29aa22bc5af09cd) (w 0x11ec3b144598846 0x1fc04080de88b7 0x33620380cc80ff 0x1eb2203c3d908ad))))))) (q (q (q (q (q (q (w 0xb5407244579092 0x65c12440e181c2 0x5f60be824a832f 0x1b1216ac2a9138d) (w 0x10841f14463813a 0x11f61b1890a88d7 0x23c21c9c09d0725 0x25f406283e3005a)) (q (w 0x120608584270726 0x1582243c0ef135d 0xd7c493448b8c3a 0x125e463860c891f) (w 0x2022251c1eb030d 0x11c2252c1770636 0x273423944ab91da 0x4244848a6e895f))) (q (q (w 0x27bc024836e8213 0x1c8c1fa872686df 0x136617389548967 0xa1a273c1f11339) (w 0x6f40324287842e 0x6f605087fa80cb 0x116205dc0bb0c11 0x165c51044e98c52)) (q (w 0x13c630b895e89df 0x183c4f881d910d1 0x43423641d98bae 0x2d4057866a821b) (w 0xa240d981cc89fb 0x22142b78350839b 0x16d414845058b42 0x7e00f835c8523)))) (q (q (q (w 0x126a286c0070f11 0x1ada294c2e905be 0x1e3a29ac74f0552 0xfbc3ce454187de) (w 0x1e1a2a6c7ad0a93 0x1054158455d87ea 0x12422b0c0af016a 0x21922b3c5ab072a)) (q (w 0x7142a383af07fe 0x16c4192882d0c06 0x23841c885e31252 0x165c15188050b9a) (w 0x15ae0f582d48a8f 0x19f20f9c10103e5 0x23ac2f485270722 0xffc2e685b10b2e))) (q (q (w 0xebc2cb85cd0bd6 0xac2293c8230526 0x16b40a38239043e 0x2c3f54595846a) (w 0xc940d485e88b47 0x10943cb41a9854e 0x14f6310853c8ba3 0xdf22edc5af1061)) (q (w 0x16bc2fe437d8896 0x54e2d681528bdb 0x260a188c5dd0621 0x96c31f45ef8b7a) (w 0x17ee2e189228bf3 0xd42145c6170515 0x29c23e43518b42 0x9961328504814f))))) (q (q (q (q (w 0x8c223ec4dd1165 0x5dc1c742318c52 0x141612d88b8871f 0x258220fc59d083d) (w 0x99c2a345c18b82 0xd601a87f88a8f 0xec214fc4bf053d 0x96c09443b18b62)) (q (w 0x170e2e187fe8253 0xd320f1c25b03c5 0x16f408c434d8b7e 0x1cec4e587508233) (w 0x12ec3a045bf8f5a 0x184c07045fd8e6e 0x59626d816481c3 0x182630e85dd12d1))) (q (q (w 0x184e2e38181107d 0x129a30bc00b0301 0x17142c486310396 0x189600682b08397) (w 0xab427781ad10e1 0x66410646318b2e 0x173c1ff85ea8333 0x18fe1f78790841b)) (q (w 0x14e20e1c1c30305 0x18b2329c41b0846 0x195e19e846d078e 0x6d204ac0951385) (w 0x85c2b782430352 0xb9c12482450432 0x97431842438ec2 0x92421a822a8cb3)))) (q (q (q (w 0x11341ce44358422 0x82413f8346873b 0x19961fa8788889b 0x199e0de859311a5) (w 0x166c438829b1031 0x19943d5429b84ba 0xf5c20d880c8cd7 0x9160ab82448cfb)) (q (w 0x28c0de802b13f9 0x15e44ac41bd8b5e 0x1a162be89fc8d03 0x24d2243c2e5090d) (w 0xb52346c5990962 0xd6425e42d583e2 0xd861b083e08d1f 0x259a27cc59d09f1))) (q (q (w 0x188418846a58b56 0x1b9622285e08d57 0xa1a376c2e30935 0x1132143c5d505e2) (w 0x109c08642f18c3e 0xfde1fb879e821b 0x1e7a2eac0a30cdd 0x199c47b466f8662)) (q (w 0x1bd620a83ea8ccf 0x70a2b0c5611425 0x113c46c41c382a2 0x1bee13d88d48df3) (w 0xf1c2c081cd0abd 0x10a43d3844f0a62 0x298427f81a1083a 0x12ca0e6c5d70dee)))))) (q (q (q (q (q (w 0xabc43546fb8df6 0xd1c11088dc8dff 0x112c1bb422184ea 0x12ca381c41b06ef) (w 0x10a43d347059126 0x112c11b441d883a 0x10a61358326846f 0x2222384c2c30965)) (q (w 0x113c3d3438d871a 0xf1c3d3470d8896 0x116423784730836 0x17142ee860e8e1f) (w 0x183e003863e8bbb 0x23c33d82e31465 0x4d432386450c82 0xfcc3d7408f8046))) (q (q (w 0x32621080c88c7f 0x1d421b0c42306c1 0x9c44f3442187ea 0x2b415846418436) (w 0x11ba33dc0b10c8b 0x107a389c10f084e 0xfcc3d4441f8816 0x179429983e08e2b)) (q (w 0x71c0ad45338816 0x9742db88e90496 0x25f4158415b8422 0x92e1f987b4838f) (w 0x24c440989130469 0x1c543da42c38586 0x1c5605782b08bcb 0x13ba1d0c3a10a29)))) (q (q (q (w 0x16cc3d14717855e 0xfbc35b47198b6a 0x45422c46b78d72 0x1e2a38dc7870c52) (w 0xc1418386d10e72 0x268429c430585b6 0x289238ec6290622 0x15dc2c188030292)) (q (w 0x45c18287888293 0x27644c843058b6a 0x5241108a6d12ca 0x154c2ac855707ae) (w 0x22b423a846f0a72 0x81422686f1030a 0x217c3148275068e 0xc1438e878b0b9a))) (q (q (w 0x45413a88e7052a 0x1e1c314877b0e36 0x45c3c485970de2 0x1de41f7877a8293) (w 0x1df20a4c149030b 0x6b411342058662 0x8861b3879e835b 0x2382113c60f0f41)) (q (w 0x112c2ee43058ade 0xcbc0438532889b 0x18ba197c12d1222 0xc141154533854e) (w 0x107e20f86ea860b 0x5fa189c31302fd 0xe341ae417f8606 0x16744394303897a))))) (q (q (q (q (w 0x33406f455389da 0x14ac2c489f2819b 0x14560df851481bf 0x1b4a2acc537133d) (w 0x28d22c1c3ef000e 0x28a22cec21104be 0x147c0d58651111e 0x15942b685d30a42)) (q (w 0x1d842f786050c0e 0x292c23a41ab8b7a 0x16f42ce451f884a 0x22fa2b2c5a10546) (w 0x11aa2e9c8c114b2 0xde42a9446b87ae 0x15921bcc4ed1122 0x25e4322456585ce))) (q (q (w 0x252a07ec0fd0162 0x3453345dd8b1e 0x252c2c989808bdf 0x164c1ee80bc8c0b) (w 0x2ac01989fc817b 0xaa435c43dd923e 0x4c31246078ea2 0x4c2f74017802e)) (q (w 0x17be20886b88027 0xda04ac4270129 0xb74376403782ae 0xb0616084b28c1f) (w 0xf92312c93f0965 0x1bfa2c5c5790b16 0x2a4259462f810e 0x26e04d84b28153)))) (q (q (q (w 0xd8210fc21f0965 0x9ec25943618142 0x1ae42138a0a84f7 0xa5418684b3055e) (w 0x165c12185eb0ea2 0x16c403a89ab0f56 0x109c32483928487 0xc3425982af0d72)) (q (w 0x2842cb85eb052a 0x1eac21289be8c8b 0x8f414046498c8a 0xcc51780c5052a) (w 0x5b421287a90176 0x1d44050807502ee 0x23ac21386068ca3 0xb9c32887ab0cae))) (q (q (w 0x343a8857d0b26 0x2841b086490486 0x2cc367873b0036 0x100c21b83fd06e2) (w 0x1b5408085ff07fe 0x12ca006c43b087e 0xb2c259401b861a 0x4de09b84b28487)) (q (w 0x12ca11dc23b0965 0x8e425942cb8fc6 0xace15984b28473 0x12ca15fc2bf0965) (w 0x8f425940a38146 0x8d611a84b2847b 0x12ca052c0a50965 0x27c25940918122)))))))))) (q (q (q (q (q (q (w 0x2ae05584b2813f 0x12ca186c5a90965 0x16b425943718b5e 0x9f613e84b287fb) (w 0x12ca09dc13b0965 0x9c4259426f84de 0x86e10d84b284e3 0x12ca16cc22505b1)) (q (w 0x4f4259421d843a 0x50e0a184b2827b 0xa020a3c1470965 0x8940a64281844a) (w 0x8ce11984b2829b 0x12ca167c2cf0965 0x222c2594403901a 0xae615c84b28afb))) (q (q (w 0x12ca014c0290965 0xa3c259425184a2 0x16a645884b2851f 0x12ca199c3330965) (w 0x22fc25945ad91a6 0x16462c884b28b5f 0x12ca324c8f70965 0x24e425946118c22)) (q (w 0xbee17d84b28ca3 0x12ca376c8970965 0x154425946f19192 0xbe01784b28aa3) (w 0x12ca38dc8d50965 0x279c259471d9346 0x1c864e284b28e3f 0x12ca007c00f0965)))) (q (q (q (w 0x25c259472392f2 0x1c964bf84b2812f 0x12ca393c8990965 0x10542594729914e) (w 0x67e112819e882b 0x12ca395c8070965 0x143c259472d92c6 0x9b613684b28a1f)) (q (w 0x12ca063c0c70965 0x8fc259427984f2 0x1cbe52884b2847f 0x12ca030c0610965) (w 0x29942594731904a 0x1d2e48a84b28e73 0x25d22f6c5ed0965 0x89441d4753844a))) (q (q (w 0x54e0a984b28eb3 0x12ca083c1070965 0x8c4259428d851a 0x48e09184b28463) (w 0x12ca3b1ca3f0965 0x101c25944098812 0x176e2ed84b2880f 0x3820b2c22502c9)) (q (w 0x165425940e1844a 0x5860b084b2844b 0x12ca2cac67d0965 0x1a14259467d8d02) (w 0x6f60de84b28d03 0x12ca342c6f50965 0x175425946418c82 0x15862b084b28bab))))) (q (q (q (q (w 0x12ca333c6670965 0x174c25942c38586 0x3f607e84b28ba7 0x12ca302c6050965) (w 0xf7425940bd817a 0x132c0f7818887bb 0x173442c86d483df 0x7860f0804c8967)) (q (w 0x180c3f383af06d1 0x23ac3d646038b9a 0x1c4409e87a08deb 0x12ba3b2c4cb097e) (w 0xc1e22783070c42 0x283c05d840b0c89 0x173441783eb0142 0x9d43d681170f56))) (q (q (w 0x12be18d88430f3e 0xfaa322c0b30da9 0xc1c188801706c2 0x210c41784af0c42) (w 0xf8a188c79f0636 0x12be1eb85951422 0xf6419b897d0ced 0xf841f1833d06c6)) (q (w 0x16ac22e831b1086 0x4d40aa81e0866f 0x193c1b98647091a 0x2242e784f306aa) (w 0x1ae448c85eb057a 0x109421387ab026b 0x5c1d383370816 0x1d9c3d2847f091e)))) (q (q (q (w 0x8a40118087105e 0x21ac108825d0b36 0x78622e83110e76 0xde43d586270a3d) (w 0x20bc18d88430f42 0x1cec43580870a86 0x167a19bc45d0622 0x109c09a448d8c4e)) (q (w 0x8443b387a50816 0x12741a741358046 0x17e403e84d7050e 0x13cc38881c10926) (w 0x9fc2ba85eb09d6 0x25f42e6863109de 0x188433b87ad0076 0xcf41ea858f07b2))) (q (q (w 0x1b9c1b1813507c6 0x5c1d3848d0f56 0x11fc2d5848f03c2 0x8a40938023066e) (w 0x974435859b010e 0xc6c42187a50422 0xc44509873b105e 0x1da03ec54308ba)) (q (w 0xe541e4806d03f6 0x1c84203842300b6 0x6f433b86670dda 0x1c14507897d0902) (w 0xdc4051827b0c4a 0xc6c42186f700fa 0xcda03ec82f08ba 0x106c2ca84af0b56)))))) (q (q (q (q (q (w 0xc4439d882f00fa 0xcf400b407d88ba 0x1b5209ac627137a 0x262a0e0c6d307de) (w 0xbe01782350816 0x13b401782950aa5 0x7862b48a30805f 0x1219bc2990a65)) (q (w 0x22a2002c1b5009a 0x1684182404d8142 0xa4c207837e836b 0x2012182c8eb1046) (w 0x105c475434f8816 0x23ea182c2a9060a 0x22743c6437f8166 0x27c13e8234880f))) (q (q (w 0x182c19a8614881f 0x123608886fa866b 0x23ec08bc117052d 0x1d1a1b3c367000e) (w 0xd9e1b386e10166 0x1eac3cf81170e75 0xbe417a824d06ce 0x44c391411785d6)) (q (w 0x15dc2c3823a85f3 0x12be13d85d286cf 0x13ea066c0cd01c9 0x16842f588e10722) (w 0x1cb433744f38546 0x14f43d344fb8dee 0x19bc0518595091e 0xcfa299c6f70e0a)))) (q (q (q (w 0x13ea0fdc1fb0222 0x210a27dc0a30a66 0x1d4400d853387f6 0x102c201401b8ef6) (w 0x1eac14a84fb0dea 0x210c4be453d8e12 0x58433b86f50822 0x28c29e859307b2)) (q (w 0x1ae414a84fb04f6 0x6c38487ab0582 0x28043d1401b8ea2 0x13ee198884282c3) (w 0x132403e453d92fa 0x188438787a90aa7 0xabc09087ad0e1a 0x284c35c87ab0d9e))) (q (q (w 0xc4424084250e76 0x1d4437b879f1086 0xf641f189ad0ef6 0x16ac00d853d0cee) (w 0xabc37a41218662 0xaec35c87ab058a 0x1e7c188839312da 0x102c00d87510662)) (q (w 0xf942c2858b009a 0x4862d5812106c6 0x252a15dc2e50da9 0x183c50a42c587b2) (w 0xbc2f789108a7b 0x186c3d5802f89da 0x50c3b283490f42 0x1e7c09381370fde))))) (w 0x1c6c37887630f52 0xc0618085a30dee 0xc0618082db1189 0x2b4c9a90ddd))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36995442276003597423411863691861632971538744623108),(3,16980287575),(5,163),(6,8301994169715292594217),(7,1008923427472744500),(8,2211045119104011747347490360803356),(9,981900731069595794),(11,14631420108),(12,702641815212294172),(13,1031441418428088372),(15,11953868503918762827785),(18,35062833733974056664997893),(19,515044718053547161499015979150),(20,846777894210412596),(23,20828450229219969534624016423394278625127627653156),(25,120960574595205),(26,544759511011577729990475792517),(27,34155954726157224149065764),(28,5111761501465224958596606862622853),(30,5963285945831437142467741565132836),(33,16912449633),(36,1148550411634647175),(38,125908847075461),(48,1139534412125544500),(49,277330607474187983474303238160),(50,918838238302544004),(51,44863027004546143139845368848773611526),(52,4442283510990026350577335271522436),(55,9408771818932743168154),(56,292764765259030545),(58,15099961385),(59,515044718533180521813973803150),(60,5132043909859360581162755589120148),(62,68009198305499281233616956),(63,846764701413171340),(65,9003038045795303719044),(70,4612068857384821760029),(71,1182075622925949739403577374351918246461145109),(72,10000425012),(74,1099002018432000147),(75,959367887042273332),(76,828750302903599237),(77,10537312308),(79,10000310324),(81,14295408692),(82,86321663090740),(83,69218862224589580804358277),(84,117108525670452),(85,117107988668468),(93,120960574365829),(94,604186376475645909420677234740),(99,77075441242078467832651828),(100,66196547783641049131622548),(101,549711270910478344857154977934),(102,465521675725584822268471689356),(109,9298154414233064145051),(110,7268845915343863038024),(111,9445881516150925058238),(112,41875144485144063628145144922815725621),(116,4685765759487887794205),(126,101165741252660),(131,761194658420269108),(132,77380661164109754017267869),(134,8302034749398522765457),(139,572025328839942191),(140,2576128482901432951164335695372306),(141,262474118076930293647676858374),(142,218259904036963),(144,8449568153644607127616),(145,117110941704244),(146,1148538315798208669),(148,17614035657403322253988199937570127876),(151,4280113054993441464356),(153,10773132750418941878276),(154,76472860116370242340880544),(155,95119098552372),(157,92919806599220),(158,125905424130100),(160,66497856797758229383905413),(161,125905692565556),(163,125905155432500),(164,1013416031312281672),(165,1026915284316102788),(166,1026915284114505781),(169,8707894651364685422644),(172,38387453524891685272084527),(173,2150190453584585946956089062998020),(174,262460819745340580137078677510),(175,12027736546106405347334),(176,8486033745945114877993),(178,864759856120029237),(182,1139543211977121952),(183,9076838540037728886919),(184,572024228724351007),(185,819750800968704134),(186,1035923583082487942),(189,16913170556),(190,35665377961693286171451401),(191,8523265057949247488175),(192,1148522920622260386),(194,1736776),(203,20937734520408289287714448132100423710),(204,1135012671898640540),(206,633898146676441616215547707565),(207,864795044049289269),(208,9445872513900143747260),(209,102266259734690),(212,37783433390964441904250925),(213,172882219891470141420192752837758175076400),(214,4021660454836207198228),(215,1103486374659940518),(218,37782916652444047859163156),(222,959367884894674996),(224,14228373534),(225,292185283408942786960655982628),(227,828750302299701380),(228,4686022498752112484391),(229,631425288912419899384035377314),(230,77380661434357071298175062),(231,1013398437381013534),(234,4611956265195047133204),(236,633902378470275654318923940002),(237,794710),(239,4685765759487485222944),(240,554003234286264358),(241,157908632286977803036185130784590775074820),(244,4612194960923569881133),(247,4169216384779895840776),(249,1013430326977495199),(251,8302025738897511932049),(253,7121298999747529793681),(254,1085473625552068770),(257,869296994543485073),(258,1835080),(262,563013731471810620),(265,4279914873517609754644),(266,157908631861047200754963323570142096556038),(269,12282388532),(270,12550823988),(271,12013690932),(272,16980377696),(274,8449455563653923258420),(275,16980410468),(279,81919254003764),(280,596755108134178579246958764084),(281,134702859329588),(282,846777896022474804),(283,1153061709319774427),(284,9002857885867223187508),(285,9002839868169239298100),(286,9002857882567748780084),(287,626465669077027705844537655348),(289,103915459944500),(290,463904850238169129),(291,68727262240860),(293,131956428636247),(294,85),(296,117112082825268),(297,16980115520),(300,69823350890549),(306,4612194960922965811241),(309,5771894841),(310,633902377621486702609304911924),(311,101717107875892),(312,12416639028),(316,77380661164101506740518964),(317,12953526324),(318,12416524340),(320,864792845495894069),(322,15302434957),(323,571990141984759834),(325,77078356138415229255475362),(326,604170356326571733470681735220),(327,9002839868169843277876),(328,2080887),(329,69827377741886),(331,139101106503744),(333,262463237633904823839481896966),(335,314474553264290113420328976413),(338,2398328955903137808413),(341,3726494533608876089364),(344,9798992004),(345,106115557187636),(346,633893309312767021187264168093),(348,851275997957562420),(349,711616024487125047),(350,68726725247036),(351,106115557072948),(352,106115556941876),(353,5172640920344384821100238538440756),(354,9003038045793223336068),(355,9408979015304142626978),(357,828757449729155124),(358,12281511966),(359,139100905775156),(360,9076870068535266394318),(361,1067474072261730452),(362,4612194960923167006737),(364,9298010295745312423989),(368,572022031244599355),(376,9408924951217691762848),(380,1013411080959991860),(381,564567156693471044645457993780),(382,21104029996757999467943174895263260718),(383,292763115588919313),(384,5172492351519484806013220322721847),(385,441026719191711595849657394952582193250308),(386,172884213733461341402471083840784918888477),(387,9408852901320436670624),(388,851268844621594672),(390,16980549684),(392,106115153789014),(393,9408879910273146044591),(394,1148557008301383839),(395,9408965504507206557855),(396,1144019320927789214),(401,12214526006),(404,6789122476434186813456),(407,4320462763232461652628909836378153),(408,97),(409,633902378470018916152197267508),(410,77078245480485829779923105),(411,15089999660526313381934),(412,631419243840446821342454792354),(414,1153045214430617760),(421,62129655554115),(422,1182079706313987707294388861906935219560267780),(423,995365345026801724),(424,4611938249146934599721),(425,15301640279),(426,37783470270965980770877486),(427,139653412798569),(429,4169419074803425943564),(430,11953868503918762827780),(432,123709353992325),(434,125358017388676),(435,1112490274037334068),(436,2150173131189928875084353894891550),(437,311994441502579288907440308268),(438,74357719596934552620417159),(439,1148550411634647246),(440,16443416628),(441,15053020595190753755202),(443,1148541614803345601),(444,64380760693736904388812860),(445,628947897750361596845895303334),(446,140204712927451),(447,14228381750),(448,309519165997544756919495245870),(449,4686036006805034360880),(450,463901001410486280),(451,121508719485053),(452,37783433390990833404936269),(453,39899238051749523779674162),(454,563017031415865413),(455,4612194980714644938793),(457,123709353918621),(458,1031444175731146949),(459,1153060607123661005),(461,1153060606586691772),(462,9445746396066267529375),(464,1135037413527888044),(465,860284839969357856),(466,105565330546729),(468,12027736547755672788998),(469,508963938873499696),(472,4686036006802416959543),(475,572025879736918108),(477,77378373745327715944538272),(479,1031441426817859781),(480,4169450606599229481008),(494,9003002016998620176436),(496,120960574849172),(500,1130537661654278292),(501,12282003542),(507,15033090133),(510,16443547700),(513,120960574963764),(514,2576128491667288936085707345477676),(515,1736788),(516,959370087072415796),(518,9408924968811421229213),(519,846769649685143604),(521,4612208468423514431524),(522,125906363392052),(524,2150173130585465956269840052797468),(526,1139534415615606870),(527,527400239504812618151795007529),(528,12885499968),(532,387345306243006496),(534,2398346976349430997009),(536,1080989267780247616),(537,123160269267102),(538,42539210825781108549072223820581347348),(540,4686035998007800373303),(542,122407650373614628820762655),(548,995412629462950021),(550,9445881510652964200638),(554,1013427027972497541),(555,2080894),(556,9445818456958840709280),(557,8560329707622524969126),(561,1144031413340717084),(565,1098998719897116820),(572,42372976196676532995588376372647837832),(574,33854018585804027250196524),(576,73752776990693435527897236),(579,2398328961400695939089),(580,69826908086366),(581,77077913376038260135559344),(582,9408924951215812517940),(583,1031448024021835924),(586,1062977070777794724),(587,348491517940618170734860895817538190180496),(589,1751958533056086060),(593,31434469638934062455463944),(594,106115288604724),(597,633893310382759229058416877628),(599,77380661164097658315481140),(601,5829743153170680037431),(603,16108011625),(606,4612194982366663966756),(608,4612194980715517452305),(609,15435874391),(620,572024230267854903),(623,522476387627212836),(625,77078356138425126470566036),(626,1819512527466643500),(627,4685981937218005229585),(628,8892344070555909496992),(631,69827377856572),(632,1148557009375371469),(633,901258132033129809411611992108),(636,563017030409134125),(637,10805231680),(638,116560514547796),(642,454896551404675113),(643,1139543211977121985),(646,117106310570056),(647,55616048501530842670792756),(648,88517128732700),(649,1135039063399170220),(650,1135037413527748797),(653,418865005472260125),(654,35667481111223211684913193),(655,77380587588826834210037920),(659,21104030011616605038728964089338888248),(660,14352044306644888551455),(663,495452590638030889),(665,88516457996352),(666,7822284264151601283133),(668,119860593524808),(670,2150183025642303247206571399487492),(671,633902378470275652120437309614),(672,123159530176599),(674,4686036006805369921598),(675,38388006918186353922916405),(676,139652204838999),(677,38387896309805347112812591),(678,17047388286),(680,631425893670518123384370642996),(681,8301904090025559662652),(682,5192923331761572848961158962184352),(684,9445881510652964102334),(686,16107044951),(688,15368904756),(690,4686035980413466746921),(691,71335183677961896652873934),(692,631425891714856993046024069157),(693,4611978783192244264977),(702,9002857885867558862900),(704,1153061708313116862),(705,139098824826910),(712,1022418281489924148),(714,123709756710964),(718,292188910518474554870438731817),(721,140200686117036),(724,5111771392894879038907413972549684),(726,9002839868168970739764),(727,633883637795502606018277417012),(735,9371810780634237337648),(736,463901551636135943),(737,391848905870336053),(744,1139534415615606868),(746,9999925300),(749,959370087072161844),(750,9003038053494166814852),(751,9408947493956987871391),(752,572025879736934494),(754,16107962480),(755,4685864843627693793311),(758,959372836119920692),(764,4686004449718382747689),(765,3209985700644520271879),(766,126456051867702),(768,38387896309805347112812623),(769,172884213976857684286674505240431135539230),(770,604183655802125338114345959476),(771,864776898751414333),(772,1148550411634614491),(776,98416894984244),(777,77380661380303427321823394),(779,140200551833772),(791,671105067646361629),(793,1783483730447679532),(794,1080989263283986504),(795,1031445275242373253),(796,508966136420106257),(797,69827377856604),(798,3318031),(799,125359358771287),(800,117110270623796),(802,12281626654),(804,8117526748222268145716),(805,3252519),(806,157907634940050362068058663730895401402374),(808,134698496589876),(809,1013431426489106504),(810,9683563503006389360226722564636575695824484450308),(811,628949710585643654533508235424),(812,572025875844210733),(813,563013731270271035),(814,3318085),(817,1139543211977121937),(818,16912449623),(820,80273342496840),(821,2064508),(823,1835094),(824,53199193175658590463164552),(825,105563787657280),(826,139648648118398),(827,80273342496854),(829,1302660),(830,1130504672546816052),(831,10671390774),(832,950360687451996212),(833,1008886589873487968),(834,125906363007028),(835,657604719426961424),(838,59380540940356),(839,7268580177124371767332),(841,1134992872366907445),(847,14228652096),(850,8892393620049025999012),(852,15301681193),(853,1148541614736023735),(854,81919253839900),(857,105565398270016),(859,14228357148),(863,131956697530473),(864,572025877991792671),(867,711649014467035166),(868,100066162598022),(871,8859074590),(882,4686036006804967317535),(883,567040920524460993512635007036),(884,391848905400557599),(885,544757996422839463842226282537),(887,1026913079789002789),(890,1143983031003562044),(892,9445881516150522241184),(893,9408924951215812640820),(894,108314177585284),(895,562980193548083220),(896,1153045214430208095),(897,1148541614736187585),(898,869298643609600052),(899,101709120978984),(900,139101174472756),(901,292763116058705949),(902,1148541615004549206),(905,9445746397715535241373),(906,12282019972),(907,572025879400980509),(908,1884279),(909,77077913200372031916605492),(910,8449478083852492767284),(911,959367887646392372),(913,828750302098268212),(914,68916630859769462473654324),(915,959367337286344756),(916,8117526774614707970100),(917,139100503121972),(918,77077322904563872234111028),(919,72846082535909921343668276),(920,1112492474402766900),(922,4353724366161250238495),(924,6789185535631103860788),(929,9408924972108614082722),(933,1139527816062410804),(937,604187585659801015770145947701),(940,7084410015748688412725),(944,67),(945,869298093182582836),(949,9445881522747256512685),(950,1135032458007085123),(951,1835095),(953,4169459613797343305769),(955,77380587588826834210037908),(962,609136019573626447386241253544),(979,119860593524822),(985,9445872500154369171649),(989,15436906601),(990,123705862881296),(991,16107995241),(995,1139516821281816738),(1003,2398346976349900767263),(1004,2398346976349900759069),(1005,123158187925568),(1006,15033876534),(1007,1835220),(1008,9445881518900173586611),(1010,9445872497405590012092),(1012,572025877991710751),(1013,1148524020670759074),(1014,1148541614803255489),(1016,1071984270166614182),(1017,4686036006804967137335),(1019,47832917008437),(1026,572025879938170940),(1028,101709120962600),(1032,9408979022454189686972),(1035,633902378027486230457500319903),(1037,62129588150313),(1041,69827377872958),(1043,8523251547150365376678),(1044,8744499848655498158178),(1045,9445872508951536042172),(1047,212),(1051,572004985123282975),(1054,9297978754048064987190),(1056,1134992872836702269),(1057,88517129191488),(1058,88521222914112),(1060,17046683735),(1063,1148557008301629628),(1064,16106987561),(1065,9371806280889343991966),(1067,3210026233591258038303),(1069,8560320698775009263749),(1071,995364245313847356),(1072,4685765759488022167590),(1075,4685765759487552258079),(1077,32989040254996),(1078,15435898921),(1080,4279914871868275204132),(1083,4353710855362368151590),(1084,8855464076159572877366),(1085,122406174444905658178387972),(1086,9445818464106941382829),(1087,391847256200241205),(1088,77078319244940828349309135),(1089,3210026233591257939999),(1090,4612235521361185349677),(1094,4685765761687112384543),(1098,571992890360979485),(1102,14227791956),(1103,1736791),(1104,4353724366161250263071),(1105,563017031214735452),(1109,7084252354570109820981),(1111,76773578668005390404616208),(1115,4169256928722756567057),(1117,292766964819157021),(1118,9445818464106941358256),(1122,4161200181),(1127,1080989267109158966),(1128,139653278580841),(1133,125354929627166),(1134,609136019573626447386241278120),(1135,15301746793),(1136,563017030878896181),(1137,125356540239926),(1138,125358553505876),(1140,64875347238965),(1141,69827377725500),(1142,121504558719036),(1145,1148550411634647206),(1148,77380661420849018577494191),(1149,14228570166),(1150,819741998432395327),(1154,4611978783193183805469),(1158,9335183030162929918156),(1159,806209208646565943),(1163,4169256927623245013024),(1164,4612100380382988746797),(1165,1026918033095172228),(1170,62129588469840),(1172,138546250604604),(1173,572025879736918076),(1175,572024230804594735),(1177,5192893616968061177324143782051902),(1182,4686035980413735206944),(1184,4611978784842518364191),(1185,139654083887209),(1186,8301994206005149368453),(1190,35737819324447),(1192,4353895502947090341929),(1193,633902378211985201893505482950),(1197,9076870068535266394247),(1198,66498484090639526938181777),(1206,1139534415078654100),(1207,12885614656),(1208,77379554490089513927573649),(1209,1376296),(1211,125357211328576),(1213,4686022498755535159343),(1214,101165808386183),(1220,572025878461734974),(1223,959367886438203525),(1224,1098999269653364869),(1225,101165808377992),(1226,562985691240456221),(1228,9445881521099398504670),(1229,1013431976714305617),(1230,4685765759487552249873),(1232,9445881516150522241214),(1235,9335178530960543547549),(1237,1139534415078768788),(1238,1098995421161300116),(1240,572025878461554743),(1242,4611978785392207241236),(1243,4645199220934945468666830402265138),(1248,572025879736934462),(1251,2398346976349430980625),(1252,1148557009375518910),(1253,571992890830938160),(1256,1153045214564843713),(1259,4169459613796873543697),(1262,9335137994716412084412),(1263,1148557009375502556),(1264,38385793101724776877252637),(1266,1148557009039925461),(1268,8117526759769220858004),(1270,1148557008704381135),(1273,9445881521099197178046),(1274,572013781887410217),(1275,4611978786491785797661),(1276,4611978786491785805853),(1277,4612194982366664163364),(1279,38387896309778955612127279),(1280,531481384569970729),(1282,9445746381771073061040),(1283,1153054010859307153),(1284,74054823978158554615095444),(1285,66498779337639291457347732),(1286,851250156950921317),(1287,1013416031379685512),(1289,1491063),(1291,13826056375),(1292,15100870713),(1293,4685765759487552249885),(1297,123705863176220),(1299,74357719601440902302277839),(1302,277331515939669825596911108140),(1303,4169256928723025199145),(1307,4169450606598088564753),(1309,123151745204254),(1313,1107989974287311011),(1315,9445881521099398504638),(1319,4169450606598088564777),(1321,85765531090972),(1322,508963937866588197),(1323,563013732343971891),(1326,77078355922229801415622816),(1329,950363987329343654),(1332,1148549312122773638),(1334,12282003528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743903,get4 s2743903 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743903 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc52e86ff0f55 0x1eac2b4822c8aef 0x1ae42bb886b055e 0x2742cd821104ba) (w 0xc0404385a30146 0x23a4382422d905e 0x1bdc16d830b045a 0x1f4337422d8b6e)) (q (w 0x19ba180c2950ef6 0x1ea418083430c42 0xc063d6822d05e2 0xc04185c4c90ef5) (w 0x1eb411682f10f52 0x27437f86b885e3 0x1e340908301810e 0x48618d87a1049a))) (q (q (w 0x77418183c10f3d 0xcfc126865d0c42 0x94272856d0686 0x70c2098485052a) (w 0x4b41c782ab09da 0x1e9426583510242 0x98c3d6822d0b6e 0x8442cd82f10e22)) (q (w 0xd1c3a18160804b 0x8b42db86f70c3e 0xb1c0b041218e22 0x943d5861b0686) (w 0x16dc37b81210f52 0xbc438887ad045a 0x19f41b38496804b 0x624027877a8243)))) (q (q (q (w 0x77434c8121024e 0x98c1168347095e 0x1c4438d87a90996 0xfdc3c641218dee) (w 0xaf427687a10036 0x484310879f0822 0xb0438486b90f56 0x87419c4121852a)) (q (w 0xff423d80470472 0xbc3d0412d844a 0x53c0ab87a3025a 0x6c43cf87ab0306) (w 0x1cb430d81dd024e 0x8b41a1833f0ec6 0x1c6c3d484cb04c6 0xc6c09087110dee))) (q (q (w 0xbe37b871b0f52 0x9401780a3105d 0x29a012c2f10f5a 0x1a64367814700aa) (w 0x1e7c00d80f701e2 0x1bdc1fe80a30902 0xbe00d80ed0d72 0x9ac32087d70e75)) (q (w 0x120433740a78036 0x48605183fd0dee 0x1cea096c6850e75 0x1ae400d83eb1176) (w 0x51c05341218242 0x1cea017c02f0242 0x8e4107821b0e6a 0xff42b0802f052a))))) (q (q (q (q (w 0xbe00d826b0146 0x176c0a380b10ced 0x1b3a053c0a3046a 0x1bc2244121828e) (w 0xb5c06d86f501f2 0x17c420581a30f56 0xd8c0a98729037e 0x1a0411d821d0d9e)) (q (w 0x29c14a81210b22 0xc6c05183fd0dee 0x20bc01786d50036 0xb9c122847c8037) (w 0x1be0ed8310805f 0x13ac3a940a78ea2 0xa5411485e90dde 0xd143d585790b96))) (q (q (w 0x1d0c29589c913e6 0x187c37b8a010f46 0x1c4412e82110b36 0x36c16d824881b7) (w 0x94108825d04fe 0x1cec2ff86f70df6 0x36e3a884fb1426 0x36a090c4cd0ef5)) (q (w 0x8c206dc7a9014e 0x109c3db4105820a 0x1d1a0a3c2a30d26 0x144a0b0c6af055e) (w 0x109411041898732 0xf641eb80128363 0x8960c0860c8027 0x8f2116c61d1341)))) (q (q (q (w 0x10bc4ae42318286 0xfe01f815c848b 0x57621f844706e5 0x1eca155c45112e1) (w 0x9fc4b942c78c4e 0xb1e163882e84ff 0x4d2178c507105d 0x189c2d385f70bb2)) (q (w 0x9342e8882f022a 0x24c0344135858e 0x5c00982031356 0x1341cb83d300ca) (w 0x1f1c417851f08ea 0x174409a82b70592 0xbc40058115049a 0x289a032c627058e))) (q (q (w 0x4ec11a4069876a 0x1b40d14135894a 0x1392013c375004e 0x100a002c761000a) (w 0x1b613e84090b26 0x1e215bc10102d9 0x10ac04e8a0b02da 0xe6c48640798216)) (q (w 0x169c21287e50bee 0xa8403c86b8858f 0x1b414a83f5052e 0xa54032882f084a) (w 0x1b5444687ac80db 0x5b415b84e301d6 0x1eb2164c26b0dee 0xb243bb861904b2)))))) (q (q (q (q (q (w 0x1943a8886b010e 0x1f6405886d48593 0x1841ee86b90c92 0x169c13582c904fa) (w 0x1bdc3a8878d084a 0xfd403283f900da 0x1ea4331869880c3 0xb1a036c1ed03d6)) (q (w 0xb1e311816d0612 0x3ac08082bb0655 0x35c1ad83688577 0xeac35c80ed01b2) (w 0x6ac03c832b001a 0x16fc3d6829505ce 0x1ea415d851f0c32 0x1c3d2806d058e))) (q (q (w 0x11741208761105e 0x133412982271432 0x36032806112e6 0x18632080a313d1) (w 0x17da036c51913ad 0x1e62eb853f033e 0x21da06bc2ef10fd 0x36617a85bd0392)) (q (w 0xe2417082eb0809 0x221428c89c10bc2 0x217c1f0419f8b9a 0x34c14386548357) (w 0x3640ea88710116 0x166c2e688eb0cb2 0x151a069c2af0422 0x29a425441c985ce)))) (q (q (q (w 0xfbc34c41d5894e 0xf0c51b42c78d2e 0x175c30c85f28593 0xbae032866e85c3) (w 0x1b52178c26b1119 0x1eb414a82f1056e 0x109407589df1056 0xa2c3d342f58c46)) (q (w 0x1bdc11b881109e2 0x8de31185a7084a 0x1cec145c00d0ef5 0xc0c17a816c8607) (w 0x20ba17ac0650ea2 0xa54178430382da 0x1943a8830301d6 0xbc631181cd0f5a))) (q (q (w 0xc0c17881010da9 0x1144080847285e3 0x188c4ee841d078e 0x774433430385e2) (w 0x1b5407682ed1266 0x172c35c83c70606 0x27740d0842b083a 0x13fc3d6829105e2)) (q (w 0x1d441358623039a 0x278435c41a180ca 0x1b54075810b0f5a 0xadc0b6823700c2) (w 0x117413586f70362 0x20bc0d0800d0e76 0x9439d416d8ef6 0x3140de86ce839b))))) (q (q (q (q (w 0x25c39242378146 0x6f40738611016e 0x20bc507823712fa 0x1e7c42183110baa) (w 0x9ec18d801b0662 0xc342a882c2846f 0x6560ca8972856f 0x8ea09ec13d12e5)) (q (w 0xac2161c091043e 0x3fc0e342f180a6 0x3120e3c0ad04f6 0x9ec07f81c70052) (w 0x15e42c682388053 0xc0e1f98236838f 0x47c39682370a82 0xc2613d84090ec6))) (q (q (w 0x1fac0d188f90681 0x10cc1d983d0861b 0x1ec219ac3350abe 0x14ac181873d0a5e) (w 0x4dc4b9863f0a2e 0x87430f830d0286 0x86c13d8731038e 0x1d8c08f872d0612)) (q (w 0xc340dd8335046e 0x123430f81fd01fe 0x9ec0e387310df6 0x8743b1811f0e5a) (w 0x1a3c1f340ff8612 0x7f628781bb8816 0x92c3ef81bb13f5 0x50c09b86bf0c7e)))) (q (q (q (w 0x13c3be4137824e 0x6ee093826303de 0x47c396800f0fbd 0x6ec34d41ef8ec6) (w 0x7ec0ddc3f30e7a 0x3fc09b85a30346 0x1cb42bf85930436 0x47c184821d046e)) (q (w 0x7bc4b9827b0ec6 0xc3430d866b0496 0x1cb413d81c70e62 0x87411b8763023e) (w 0x19aa0e3c0ff0612 0x71c0a182b7026e 0x1cb413d8731046e 0x164c2bf8763023e))) (q (q (w 0x101a07fc0ff0612 0xfbc11b8137800e 0x1f7a0a1c2370cd6 0x71e13d821b0812) (w 0x1afc2c981fd0c7d 0x1f7c1b8800f0bda 0x17943b1812704f6 0x6ea007c2370286)) (q (w 0x25cc10e83bb0222 0x3c1fe871d0472 0x178c31581c70bca 0x1d8c13d82370286) (w 0x1fa4369400f81fe 0x8dc1f7854d11f6 0x50e05a87148223 0x246c0a58319067d))))))) (q (q (q (q (q (q (w 0xac411c80af07fa 0x25f4062802b0c22 0x45407f876304f6 0x102408841bb801e) (w 0x47c11f866b01fe 0x3fe08a827b0ec6 0x87c1588053141d 0x6ec09a814301fe)) (q (w 0x3e014827b001e 0x25f4062802b0561 0x4463b782368053 0x4141dd821d01fd) (w 0x44408a86290e5e 0x9ec3b1811f001e 0xe541e48076801f 0x8cc0a583e5135a))) (q (q (w 0x1de17c85950e3e 0x3fe1f7889d046d 0x80c2d781d700ee 0x184400a80850e0a) (w 0xafc1608237016e 0x9ec4be800f0566 0x5613d80fd022a 0x283c0de897d00b5)) (q (w 0x8da02dc11504f6 0x5402dc05b01fe 0x11940138016802b 0x1443028649091e) (w 0xdc4507859500aa 0x2c02d83ef113a 0x9ec11b80150676 0x3c15982bf0582)))) (q (q (q (w 0x6f41784015822a 0x227c13d8a0f012e 0x1bca00ac015046e 0x543b740278246) (w 0x9e41364015846e 0x6f450740518c42 0x2bc05a82b104f6 0x1b4a02dc111002a)) (q (w 0x19ac059805b0dca 0xfbc00a800f0e12 0x1e4c3cc879d046e 0x1cbc0bf805100b6) (w 0x4541f780270e0a 0x3c00a821b0222 0x8ba007c27b046e 0x3c11b83ef07ea))) (q (q (w 0x560298972801f 0x25ca013c09d0901 0x1dbc3cf40518322 0x18341d188bc80a7) (w 0x1de1d7847c80b7 0x45c4bd408589b2 0x9540b182b8812f 0x3f6137821b1486)) (q (w 0x1ca07fc0b30db5 0x74c363805d00aa 0x237412a80b5015e 0x90c15c861701fa) (w 0x9c405985c70436 0x1b4c1fc832880e7 0x9c410d80730812 0x294c04d80b30d16))))) (q (q (q (q (w 0x3c407b800b0482 0x332039c0eb01ea 0x66c121805f00fe 0x1fe39186c680bf) (w 0x2bc05a80eb01da 0x1ada066c2710166 0x3341588727020e 0x1ada066c0b5015e)) (q (w 0x103c23c824f01fa 0x86c09d872700ae 0x1b1a07bc2710b8e 0x3dc057868701de) (w 0x1a2a07bc0b50166 0x33407b80f301da 0x1fa066c0b30016 0x3b434580b5015e))) (q (q (w 0x9c405980eb01e6 0x1a2c02584a280ff 0x9540a78723018a 0xb2c36c8181096a) (w 0x2d405786c7082a 0x3fc3538a190136 0x2c2e3821b0dae 0x3de4b982710166)) (q (w 0x6437e839309f9 0x1a5a07ec0af016a 0x31407e8723037a 0x19da07fc2710d5a) (w 0x3fc1f786990e46 0x3fe05780b504e2 0x1fc07b80ef0016 0x4160758073019a)))) (q (q (q (w 0x237412a86710f09 0x17402f80550302 0x1aec34d86830136 0x86c05a80af020a) (w 0x9c4059800b0b8e 0x33403f80f701de 0x1ce202ec0eb00e6 0x9c404d83130052)) (q (w 0x174075821b0016 0x3bc07f4029815e 0x1a2a02ec0eb01da 0x294c36380f30e46) (w 0x2c02e405f81d6 0x9c405a80af00be 0x17605982410052 0x17e07a80f10d4d))) (q (q (w 0x17c51d80ed0d75 0xa402e82410166 0x6407686c68053 0x1a2a02ec09f0122) (w 0x1a9c36380f300aa 0x6402a868880bf 0x2bc02f80ed01de 0x66075897d018a)) (q (w 0x9c400c80b500b9 0xfbc07e40198166 0x3bc0e0405d87d6 0x17402a81bd058e) (w 0x64067800b04e2 0x26c07580c50166 0x19aa00cc2710032 0x88422282ed0526)))))) (q (q (q (q (q (w 0xa407887b90f3e 0xfcc36a40298032 0x6405980290dae 0x13dc1c6868c8033) (w 0x151431d40298b2e 0x11c4255840b063e 0x23ea02fc0eb077a 0xc62039c73b000e)) (q (w 0x106c08a8377073a 0x2462de85f880ff 0x6f204dc4e102c9 0x40c0fb40bf817e) (w 0x33e08182aa819b 0xdaa078c4b90a39 0x97c01b40f589ba 0x2f61b880bc806f))) (q (q (w 0x28b207bc5c70449 0xa8c14640fd89b6 0x40e292815881ff 0x752082c2a30369) (w 0x2401a41078b8a 0x4462d8829e806b 0x27fa08bc261090d 0x4ac094411f8b9a)) (q (w 0x4a6197841e8247 0x25ca095c1ff12e5 0x7d44b941358402 0x58e103897282b3) (w 0x25ca0b2c20912e5 0x13444b9417f89aa 0x64626989728303 0x25ca0cdc27312e5)))) (q (q (q (w 0x7e44b941b58416 0x62e0c589728377 0x25ca02cc05912e5 0x4ec4b9405780ae) (w 0x6f613b89728277 0x25ca0b5c16b12e5 0x4e44b9416982d2 0x4fe09f89728273)) (q (w 0x25ca0b3c16712e5 0x63c4b941c184fa 0x6360c68972831f 0x5ca0c9c19312e5) (w 0x5dc0ba417382ee 0x52e0bb814a82eb 0xa020e3c17709ad 0x16e40cf417782ee))) (q (q (w 0x46612d8118833f 0x64a017c217005d 0x30c0ca41d382ca 0x1f8412a40c18182) (w 0xa2416c40c38b8e 0x7562668668832b 0x10220b9c1d102e5 0x12620e8c21b04e2)) (q (w 0x24bc03141d78b56 0x74e0cd81d280c7 0x8f20c4c5570311 0x6ec0d141ef86e2) (w 0xa8c4da41a3826a 0x6f40b380c28377 0xb9c2de82488187 0x14041af849482cf))))) (q (q (q (q (w 0x140418587a883eb 0xd7c1ef858f0922 0x7de21184ad0b56 0x7e63d584ef0f59) (w 0x19920fdc25d001d 0x22406941fd8fd2 0x1b7c157811110d6 0x34e0fe86e10dba)) (q (w 0x1dec3d482af0aa5 0x7fe31386290f56 0x69c27a8639115d 0x15243e783790caa) (w 0xbcc43881e304fe 0x21c045808905de 0x1b8c157886b0fee 0x1f4c3ea878b0f9e))) (q (q (w 0x1d840ff80d31286 0x3c108859b022a 0x1884314862703f6 0x34e31084568117) (w 0xd942ba847f0239 0x18cc1cf803107aa 0xa5414e80e51416 0x4761fa86d08063)) (q (w 0x196401841e383fa 0x208c03e85190a42 0x13241c98427013a 0x1ea435c85cd05ee) (w 0x1eac3bd882f0daa 0x22c06981e30f4a 0x454007859b0422 0x22e50986270c52)))) (q (q (q (w 0x22c069c3230e75 0x28406e81aa8117 0x15c4a240098012 0x264c05a82b081bb) (w 0x6ac02082b08357 0x78e1fa86b48083 0x1044a2802d0726 0x7ee08a80af04ea)) (q (w 0x274062802d00b9 0x7fe13a81150726 0x7ec53682af0011 0xbb43a68275022a) (w 0x1cdc222859b0526 0x1c3c485cd03fa 0x1b443b783ef0ef2 0x1c3bc400987ea))) (q (q (w 0x4a6276812883f7 0x9743a883110e75 0x10843a641fd84ce 0xf8c04982b08403) (w 0x211407142039322 0x107a071c2950546 0x81e26382690546 0x826217835f07c1)) (q (w 0x5161b181450dcd 0x16a40cc817504a9 0x9c410d81d1016a 0xdc4051800f0b8e) (w 0x66609d864082eb 0x82e435808706f1 0x60423d813f10b5 0x87e2768716827f)))))))) (q (q (q (q (q (q (q (w 0x8d20d5c98f0355 0x149a04fc09f0276 0x170a112c2e70762 0x6440c9422f85c6) (w 0xa74109419382d2 0x3d607a83888427 0x8ce0b4818108b5 0x9c410d80ff122d)) (q (w 0x49c0c642378032 0x5360db814c847f 0x7ae02781eb0709 0x158a124c0650e9d) (w 0x5fe0bf8503026a 0x14ac245887d0395 0x37405780408397 0x5a0cdc19b022a))) (q (q (w 0x2bc183804106c2 0x1063558275022a 0x92e13f81150691 0x93e2ac844d002d) (w 0x5a12dc27f1409 0xb6403f825f8df2 0x92c12d84590512 0x9fc08a800b0212)) (q (w 0x5a03fc165001e 0x9b608a84590e06 0x9be20d844b08e1 0x157a139c3c7002d) (w 0x5a13ac3cb0a12 0x116423783c70836 0x5a13bc11513a2 0x96a13cc39d08a2)))) (q (q (q (w 0x92c0cd818f10a6 0x9e40c8816504fe 0x63e08a827708b2 0x9ee09c85030d49) (w 0xac2136c44f04d9 0x1f2a13ec01500ae 0x70400d42818136 0x4ac2d183428513)) (q (w 0x5642d182b4851b 0x9fc31081090256 0x84c07e81048213 0x16cc2db87408427) (w 0xd1c0ac82b4853b 0x14f4462410f821e 0x9f40d1819282b3 0x6f441380af061e))) (q (q (w 0x14ac0c881690fe2 0x1c3409a8274853f 0x129c2c4860b01ee 0x64429585c502d2) (w 0x2b413e40f78c3a 0x17144a940ad818a 0x116c023810684eb 0x41e0b4847b0302)) (q (w 0x205c13a81a30339 0x14ac2e284530bbe 0x67630e86090322 0x1c2a0d1c2eb0ea1) (w 0x142c17040ed81da 0x50411e42758b4a 0x210445d40a5814a 0xff412182308283))))) (q (q (q (q (w 0x8f61d687728463 0x98c10881c30535 0x6448b41c38b6e 0x57a121c265054e) (w 0x10f20afc3a9047a 0x57c1f6844301ea 0x55419b84e50cc2 0x15bc2b9815102ae)) (q (w 0x3d614c88571106 0x5ca0aac00f0e65 0xd42024c8f30092 0x3c3aa415f8422) (w 0x8f6151859c82e7 0x98e133825d0e65 0xac2082c0870209 0xa8c45540a18142))) (q (q (w 0x7160e2847c84cb 0x5a14dc1810925 0xf3400b42ab8a16 0x2c15c42b38792) (w 0xade0058332856b 0x762063c00b018d 0x2c30941d98016 0xafe00586488573)) (q (w 0x172013c00b004d 0x2c030405d8016 0x426005810880c3 0x7fa14fc00b053d) (w 0x2c08741ff8016 0x72e00581ca821f 0x67207bc00b01ed 0x15e41f4400b8016)))) (q (q (q (w 0x11ec2d5829a833b 0x129a160c4eb0537 0xb2e23d81690302 0x173440280110bd1) (w 0x28604980a08023 0x9f4022c0450319 0x159a049c0930142 0xf7c2c781d70316)) (q (w 0x6dc2d1418b8b56 0x24e12d824b0126 0xcf40c483950315 0x4ac08a87ed06ee) (w 0x2be057827c8313 0x1d32009c01307c5 0x1640d5418b87e2 0x3e405640598226))) (q (q (w 0x14c443e861681f3 0x27407c418d845a 0x6de16282b081f3 0x14a0ebc2c109dd) (w 0x172416542c187f6 0x1b0c00386b8858b 0xb8603287508597 0x1282124c2490f35)) (q (w 0x1eaa01fc49f007e 0x15bc04b42e185c2 0x25e2cd822b042a 0x8562a680070fa9) (w 0x8ae2cd8a570455 0x1eb20b3c21102cd 0xb6c06f42eb81b6 0x9ce1e5827281bf)))))) (q (q (q (q (q (w 0x1d72039c0730e8d 0x6b411542ef852e 0x63402441ad855a 0xdbc26783c70ab2) (w 0xb843cf40498c3a 0xfbc0038248831b 0x1ea2110c221031a 0x7ec3bd41a18342)) (q (w 0x1e63ac807883f7 0x8ae3a681490e6d 0x1e2c368800b0f0d 0x6b4109400b8f02) (w 0x4141bc41ad8b36 0x26da082c2a309da 0x13143d042138b36 0xee450b42498ef6))) (q (q (w 0x1e8c156c2c50466 0x5b40c642f18492 0x75a0b6c0530f56 0x166c1518229024e) (w 0x65412541d78422 0x594314802704b6 0x72c4cc419584fe 0x7dc38683c705ef)) (q (w 0x75c3d6836f0c3a 0x16ac13d81950ea2 0x1cec0b6882f095a 0x14c0fe87a90342) (w 0xc2c3d182f10492 0x149c17686d483af 0x1d8407b87ad0166 0xa8c3d487a30f4a)))) (q (q (q (w 0xd842bd85dc81ef 0x14ac440801705a2 0x1eb441786090b8a 0x1cec43580870392) (w 0x6443b082a301ee 0x3de3d485e30f46 0x374125814d031d 0x9fc0a6c1650c52)) (q (w 0x36c3a8882f02cb 0x1e8c3d4816d01ee 0x282206dc05303fa 0x20bc13f8027013a) (w 0x288c20582950ea2 0x228c49588e10d72 0x3de2e684ed043e 0x262074c0e90c89))) (q (q (w 0x42c0de83eb00ae 0x3dc0c680e90d72 0x26602981fd0f42 0x63404c82590e75) (w 0x2663d0805301ee 0x6c42d380b90aa9 0x1eac30c85d70eee 0x1e840fe8543020a)) (q (w 0x14c04c87ad105e 0x66c13f81cc8173 0x20bc05c87511086 0x36c0eb80530132) (w 0x1d5410f86b08133 0x16ac13d81948173 0xbda06dc751105e 0xdbc30e83c7089e))))) (q (q (q (q (w 0x36c0e487ad01d3 0x5b40c082ad0e76 0x1d843d187a90342 0x14ec50b40db8132) (w 0x5a4162823306f6 0x3de23d81810b92 0x3dc39d81fd02cd 0x36c2a187a30bfe)) (q (w 0xabc03e41678132 0x16ac013877b0d72 0x1d44417818d04fe 0x144c0d28158831f) (w 0x21c409380230536 0xa8c4358087091e 0x56623f859b0bc6 0x27944f6837d0555))) (q (q (w 0x41c39d81590f56 0x63c0b387ad105e 0x75c3d281fd0f46 0x14c06d85430132) (w 0x6bc05a82028133 0xc8c0de816914c6 0x151c47582db0816 0x199404c87610546)) (q (w 0xb1a06dc099000e 0x64c0ee81b5133a 0x13f405980570da6 0x36c3cc88fb037a) (w 0x36e04c83ef04ce 0xcc0b3c26511d9 0x15c0d58051108a 0x5a40cd86b30eba)))) (q (q (q (w 0x64402980070e0e 0xcc0a687328067 0xce38385ff00a6 0x1463a2819b0eb5) (w 0x74a019c0530066 0x1a7c0c88169015e 0x36c019879911f6 0x9da019c09907de)) (q (w 0x45431484e904f2 0x5944b7809880af 0xcc2ff805304b2 0x262019c0990aba) (w 0x1b62019c033113e 0x2cc36c40db8d82 0x151c276887905da 0x150c3b082a309de))) (q (q (w 0x1a8c27386e0829b 0x1d1c0de80590166 0x2640298007029a 0xb9c2e1414d84ce) (w 0x10c20a6c099029a 0x1b320c7c8cf0336 0x19fa0c9c19b0166 0x64c39986cb01ba)) (q (w 0x39c00441938e0e 0xc20c9c0530326 0x109c1c9809d01b2 0x2e432c820b0b9a) (w 0x10c43aa87570eba 0x97410885430b36 0x37433d40b98202 0x1c2da80b904fe))))))) (q (q (q (q (q (q (w 0x240a6809900a6 0x2640a681930132 0x2cc00440338066 0x264019889e8173) (w 0x238c14f88d08067 0x53614f845681b3 0x11640e580eb00b5 0x14ac44080170796)) (q (w 0x1d24304861d0b8a 0x99c4178191029a 0x8a413e823e80b7 0xb6c12a820f0446) (w 0x3bc196832703ba 0x2cc02c86df0d42 0x171415181bd02d2 0x16c3e987d10e8a))) (q (q (w 0x16e133882f0b36 0x84442b83f50015 0x20bc003826700b6 0x2e04c80530066) (w 0x1cc39f88cf0209 0x1b4202dc54304ce 0x1a2c37086d90982 0x1a740f8842c8327)) (q (w 0x68613382a3020a 0xb6c16581af004d 0x7c407788b701da 0x1efc0c981a10d46) (w 0x6f40b480590166 0x150c133882f000e 0xa8c105835281df 0x21aa0b4c099105e)))) (q (q (q (w 0x64e043809d0d26 0x16c46f81690cc9 0x20bc003800b01de 0x63a005c09900a6) (w 0x188403f405b81b2 0x20bc0a687330e92 0x2c0cd820080ff 0x1a4206cc053105e)) (q (w 0x24c0ee81630c72 0x21e40b0873706f2 0x1d2439f81090c42 0x14406c873300e6) (w 0x1c383805b00fe 0x2640298033105e 0x5943af40518016 0xb4406f887e80b7))) (q (q (w 0x18742e2852b1102 0x20bc003819100b6 0x1b24071405b84ba 0x118c21380f912fa) (w 0x45413f82af0d8a 0x1f4c10a875f0416 0x20bc3df82410f86 0xa14072407f80a6)) (q (w 0x288c2138393013a 0x82c14a82af04ca 0x92a049c7550eba 0x188413f8115051a) (w 0xd4c1bc866481b3 0x36414a886b010e 0x1efc03f855d0126 0x1c005805100b6))))) (q (q (q (q (w 0x2640298033105e 0x4fc33d80088017 0x1b8a004c0990016 0x1d2410888570cea) (w 0x4fc0c0814d01d2 0x41c07b403384ce 0x24019832300a3 0x16e04c800b00a6)) (q (w 0xc6c003828102b1 0x2402d803304ce 0xce04c80530016 0x199202dc6e90da1) (w 0xce04c80070066 0x9ec07481950ebd 0x12a203fc5ab0302 0x1ac2023c16b008e))) (q (q (w 0x24e043809d0dfe 0x28402385c508ad 0x113c03489d0808f 0x106c00b88490b8a) (w 0x283c13e83d907c6 0x19ec0458047091e 0x1fc028820104fe 0x16ac09f80090066)) (q (w 0x60404c8053000e 0x130c417800b08f6 0xd8c33d40098132 0xce19880088017) (w 0x12fc1054047893a 0x1934044808e80a3 0x18743c3805114aa 0x166c236846f077a)))) (q (q (q (w 0x84412e83db0ec2 0x114c08081bb0546 0x1392028c6e90da2 0x109c32d86b510f6) (w 0x1e0c11780510816 0x97443880230ec2 0x1e24151886b0b36 0xd344624069800e)) (q (w 0x8443b080690006 0x97443880230f06 0x1e24151886b0b36 0x17040284003800e) (w 0x21c400189190816 0x1e0c108825d0b36 0xe00387890546 0xe7422c86f90a71))) (q (q (w 0x16c028c61d0202 0x1d343c58003096e 0xcc4004805307ea 0x6243bf4003808e) (w 0xfd4098840b0f16 0x1ec011815b1232 0x9f449488710506 0x283c095829505b2)) (q (w 0x21c087825b0686 0x166c462843505b6 0x1c108825d0ec2 0x22c332827f022a) (w 0x2402980dd0cf6 0x1c001827f0662 0xe12080470e32 0x3843d081450cf5)))))) (q (q (q (q (q (w 0x11b43d482b3020a 0xe4c213840d024a 0x1d4415185e30b36 0x263d684530202) (w 0x1a6202dc25d1141 0x1c34164846f0226 0x18644f2827509d6 0x1eac3d481b1001a)) (q (w 0x1a63cf87ad02da 0x24640d3851b0659 0x22446282dd02b6 0x1b5401180090d72) (w 0xa8c0dd805b10e2 0xcc43cf80690602 0x1e9410887610ea2 0xc3d1877b0976))) (q (q (w 0x11c38c825d0b36 0x9fc29980248013 0xc3bd80090636 0x2605781aa8007) (w 0x4041ce845904bd 0x2840ce40238c3a 0x962e3860d0186 0xfc2b6847709e5)) (q (w 0x194c012803f8a2e 0x14a430e822d0cf2 0xb6c0f881e70f0e 0x1c44a08327065a) (w 0x2434a86d101d6 0x1e2c0de80590166 0x1c14083f50e6e 0x29b203fc2a304ce)))) (q (q (q (w 0x22e1168653009a 0x30423383c70025 0x4e409a817f03ea 0x6f4004808b0c2e) (w 0x12ec1ab85ab0c3a 0x12b43dd84b70bfa 0xcc198805300fe 0xc023871912de)) (q (w 0xc8a009c0070cca 0x66c3b740338006 0x4e009803300ff 0xfc2c084610049) (w 0x1ea4294861d0cf2 0xcb416d81f103ce 0x3ac03889410852 0x2cc00486990daa))) (q (q (w 0xa8c198879f00b2 0x1cec0de87a50f5a 0x1e8c3bd84bb0006 0x11c38c82670026) (w 0x9c3b58078804b 0x5b40d88619109e 0x1eac2d383310f3e 0x1eb42e38047004a)) (q (w 0x1d44001873b037a 0x1bc39d40258026 0x4c01280030067 0x10ec28d84188007) (w 0xc9c26d83910882 0x1d8427788eb0526 0x98c1ed82e70546 0xc1f9832312de))))) (q (q (q (q (w 0x472009c0070cca 0x37433d83230fd2 0x9fc00183f300a6 0x4e00386650026) (w 0x2cc4b786c10239 0x4c03f80130006 0x180a009c0070cca 0xa4c1c883ff08be)) (q (w 0x16c21484ef11d6 0xb9c15187a50ec2 0x1b54075888c804b 0xa8c13380b30012) (w 0xc012873b037a 0x2600980470e32 0xcc43cf80dd0715 0x9fc02380030e32))) (q (q (w 0x97400980090ea2 0x243a880330422 0x9643a840098026 0xb02012c0130006) (w 0x1eac3bd802500ca 0x1a62012c0130012 0x5b402c87a900da 0x6f400183310f3e)) (q (w 0x12ec004802500e6 0x11c00987a30ef6 0xc17082c08007 0x20bc00480130ef6) (w 0x1b82004c2ff0007 0x1f42009c6d5000e 0x1ea2012c7d50046 0x94003803385ea)))) (q (q (q (w 0x1a8c4e382ca804b 0x2ec02a8427028e 0x9a40c980c50cf6 0x4c02981010006) (w 0x1a40fd403f929a 0x940f6803f000e 0x4c198805304b2 0xc0bb82ef129a)) (q (w 0x68a012c07307b6 0x9418d8043000e 0x6341108664807f 0x9418d803f0087) (w 0x84c1b186ce804b 0xa8c10382e50f42 0x9a42cd8751047a 0x1af201fc2110006))) (q (q (w 0xac401683930dce 0x224288897d018a 0x21c4093812300f6 0x64c10382e305ba) (w 0x8f442b82a30376 0x178c00182690b36 0x59a023c21100a6 0x19cc01680bb0726)) (q (w 0x20dc3668101018a 0x204071850480ab 0x25f42d580b70eaa 0x1ac45118427004e) (w 0x24c029800302ee 0x70c044812280b3 0x35c17980590dfe 0x17ec3b080e710fe))))))))) (q (q (q (q (q (q (q (q (w 0xcc401f80470422 0xc0bb82690136 0x1d5202cca13004a 0x65c015802d0dce) (w 0x3143ad86730252 0x16436681010046 0x11c04980550ebe 0x5dc108815f007e)) (q (w 0x9a42cd8a130136 0xcc402980250006 0x10dc259402b81a6 0xb6314827700ae) (w 0xe4c21389510061 0x1ea403e82af0d72 0x84404885cd005a 0xcc4029811502be))) (q (q (w 0x9a42cd83010f4a 0x1c4a016c77b0006 0x1e8435c82090e1a 0x188403e8129055e) (w 0x1dec01687ad05d6 0xc6c00182690602 0x1b42016c33100a6 0xfd43c3803180ae)) (q (w 0xb441b833100a6 0x1dfc0058392807f 0x462005c6d10d6a 0x1d8437f81c30112) (w 0xc10882690bf6 0x11c1fa800a808f 0xc1348129106e 0x10dc4cd400b80a6)))) (q (q (q (w 0x91c24489250816 0x4542cd803f0016 0x2e016833100a6 0x18a413b826d0f15) (w 0xfd4016403f8f0e 0xfc50980250056 0xac005833100a6 0x82201fca13004a)) (q (w 0x18bc35a4047813a 0x1e041278047091e 0xfd43c586210efe 0xb443f82db12a2) (w 0x9a401f81290016 0xac19880530006 0x2e06980251426 0x20ba012c16d0f51))) (q (q (w 0xcc4029400b8016 0x11ac01a83ea8057 0x2c085809d0726 0x1e343d584250b4e) (w 0xefc4d5402d8056 0xec04b403592da 0x89c01a80870142 0x4c34c80cd0dd6)) (q (w 0x1d842d888950012 0x10943d2800304d2 0x1174012878d0f56 0xb8401686b90542) (w 0x3b400940358056 0x1ae401a87ad062a 0xb8401281ed005a 0xc3c6802b08ba))))) (q (q (q (q (w 0x4e12687ab0016 0xa016c36307d5 0xb43d04035840e 0x1ae40098393006a) (w 0xac22e83110ea2 0x1e82016c82f0016 0x12438c4035840e 0x1e9a01dc0030522)) (q (w 0x3340f98087091e 0x102c20b86d5035a 0xabc4758895023e 0xc134847f0026) (w 0xec0048699079e 0x1ea41988053005a 0x1c3408984588077 0xec3d6861d140e))) (q (q (w 0x14c01680090d32 0xc01a87a90662 0x3b432240098026 0xc0f6802d0016) (w 0x2600580a70012 0xabc004808d0f19 0xc1348013005a 0x32412280168013)) (q (w 0xb63b780088027 0xd600480070cc9 0x2c1c9836300b9 0xfd4004403b805a) (w 0x5a01dc03b0d6a 0x187437c845904de 0x81c01d8352807f 0xd601a80030012)))) (q (q (q (w 0xb400581ff0e99 0x78c00483f5006a 0x143400440358012 0xa9449e80fc8077) (w 0x47c20b81ad01aa 0x242da871711d6 0x11e157800304d2 0x5e428b81e10f01)) (q (w 0x172c1148a470c1a 0x126c33c84f30ade 0xb7c16d82e903ca 0x8c36889f701da) (w 0x171c00382810c3a 0x5243a680470f16 0xec157802d083e 0x9a42cd8009006a))) (q (q (w 0xee3c3800b0006 0x2c0f680ed0599 0xd600180350076 0x1d3402080b90f15) (w 0xb4004800b006a 0x44c1e7803e8017 0x241fa800a805b 0x13340fd4009905e)) (q (w 0x2e1ed80030012 0xd600181210011 0xc43a6403b87e6 0x1243c585650fd2) (w 0x2c3c4885110da 0xd40018009099a 0x24354803b00a6 0x1b0401a40318006)))))) (q (q (q (q (q (w 0xc439b81490e9a 0x1e2c00587890996 0x14c43688510092 0xc00484cd0076) (w 0xc405987368017 0x24266800b0da2 0xc00486a90006 0xbd41604003905e)) (q (w 0xf6c0fd801b04e2 0x26001866b000e 0x2e00182cf134d 0xc00582cf0179) (w 0x186438681d88017 0x2c436a8a1b0f5a 0x1614247800b0d72 0x1340ce83e1057e))) (q (q (w 0xcc402981b10806 0x9ac00487a903da 0xff400382970512 0x19ac00780a307b6) (w 0x8c406340098006 0x6e00182888017 0x6c00484390315 0xac400a80448037)) (q (w 0x87416b83630366 0x8ec01382c304a2 0x28c0e082350d02 0x4f400485e307fa) (w 0x6c02980158006 0xd3a00dc003001e 0x44c086846d0c0e 0x7ac3d48699078e)))) (q (q (q (w 0xb9c14984371382 0x109c32b40318b2e 0xc411286070216 0x123c00b8293086e) (w 0x1e943cf877b0b2a 0x1d8400485e305ce 0xcc4051801b0bfe 0x1dba018c7510006)) (q (w 0x49c0f7403588ba 0x5444308183041e 0xa5414c81c508fa 0x13744fa85270352) (w 0xb9c2e687611046 0x256a01dc0030b2e 0x18dc0ea84030b0a 0x12b41fe8095084e))) (q (q (w 0x106001886d08f6 0x404228834f08d9 0x10442086c10da2 0xec266886d0a5a) (w 0xe9c2f18543078e 0x28c2478595002e 0x10600180090b2e 0x17c14c83810a9d)) (q (w 0x14840f6832b1396 0x208c01d84370876 0x10431688510526 0xe9c2ff87610bc6) (w 0x28c2478595002e 0xb9c004803500a6 0x6c018896f0006 0x1f6a00dc003001e))))) (q (q (q (q (w 0xe9400a828904c2 0xc018c241001e 0x1dbc144401b8036 0x56001800f002a) (w 0xd63de803f0f59 0x10636a80230f59 0x1d4401a82a91176 0x165400b83c7001e)) (q (w 0x45c02040358006 0x76c3cf848f006a 0x2400787510146 0x3c400240358006) (w 0x15c410b8219110a 0xe1400e817d0ade 0x165c26687a5006e 0x1d443d481ed0b6e))) (q (q (w 0xafa002c003001e 0x109c0a7815306da 0xb2435c818709d6 0x133400482d5009e) (w 0x3c3a881ed0ef6 0x123c00b853708f6 0x1eb42e285950146 0xb8c1aa401d8006)) (q (w 0x102c51785eb057a 0xacc086846d0c0e 0xaec386801d0d32 0xe9c00287a30f5a) (w 0x1e7c2ca848f002e 0xd43d481ed03b6 0x28c3b087510ef6 0xc0048597001e)))) (q (q (q (w 0x6c00a83f3000b 0x1b4408b8694803b 0x3c3a68023005a 0xd8c01c40358006) (w 0x49c02586d10cf6 0xdc1c281c71106 0x28c2f1849d02ae 0x3c3a6878703da)) (q (w 0x28ba01bc0030012 0x1d8417281e901ea 0x164c0b7800a8073 0x109c201804d057e) (w 0x1654051848f002e 0x2e00185c508f6 0x1a5416d806b0195 0x1ad4420856b145e))) (q (q (w 0x1b4408085df0016 0x1e042e285370072 0xd44288787006e 0x1e2c3c1874d089e) (w 0x242cb800f0bc6 0x123c00b80050b6e 0xfd400185950146 0x6c002801d00a6)) (q (w 0x160018031002a 0x77c49e80851361 0x105453640098b9a 0x14001812c8017) (w 0x5e1c08a4e802b 0x1600a80050645 0x141fa80030015 0xc0e04005802a))))))) (q (q (q (q (q (q (w 0xc00787508017 0x16002882e802b 0x8e200dc0030475 0xc11a401d8006) (w 0xd600180a88063 0x4ca01bc0030155 0xc1b840398006 0x116001821a8083)) (q (w 0x2022023c0030d59 0xc2be40498006 0x13600182b48097 0xada027c003051d) (w 0xc2d640558006 0x166001865080af 0x3a02dc00305f5 0xc395400f8006))) (q (q (w 0x196001840880bb 0x2fa034c0030c81 0xc3a5406b8006 0x1be001859480db) (w 0x28a038c00304e1 0xc09d40798006 0x66001801880f7 0x742030c00300c1)) (q (w 0xc04f407d8006 0x206001823680ff 0x7ba042c00302e9 0xc0cc40878006) (w 0x22e00181728113 0x292046c00302a9 0xa9c03b40038006 0x149c14988230532)))) (q (q (q (w 0x23e007874c80ef 0x6a048c00f0e9d 0xde020803700f6 0xa5448b808907d5) (w 0x1ee135801900fa 0x1f02049c04f0295 0x1e8204ac005044e 0x4040564097800a)) (q (w 0x22c00586c10db2 0x26600280790056 0x1aa401d84410525 0x26403c808b05ce) (w 0x25404b83ef0f22 0x2cc06d409b800a 0x22c04a809b0e7e 0xd3a04dc005012e))) (q (q (w 0x1cfc35e80610552 0x26c12b8261004e 0x10404a85970116 0x25c01583ef0f22) (w 0xcdc0084095800a 0x11744fb843f02ba 0x208c26e82930056 0xd4005801c8023)) (q (w 0x15d410786b90082 0x180c1068401052a 0x148c0148011060a 0x40c411829309ba) (w 0xac22e84770962 0xf6c2cc85b10ec2 0x9a008c5cd05ce 0x149a00ec0410016))))) (q (q (q (q (w 0x7435c82a90f4a 0xcc33587610022 0xac04a824105ce 0x40c01788608023) (w 0xa4c41183af02ae 0x173426384f905ce 0x83c0434029812a 0x1ae44308127006a)) (q (w 0xa5415481510306 0x2429380770642 0x208c26e84f90052 0x19ac2e68011098e) (w 0xac12082e70066 0x92004c0950ec2 0x3fc476401188ba 0x1cec022807100c2))) (q (q (w 0xf6c02080090022 0x2600a882f0056 0x26004826b0029 0x20bc008c041004d) (w 0xca2012c00b0056 0xc9c07580f307ea 0x1a9c37080790552 0xb9c2f385830da6)) (q (w 0x1ca014c00907de 0x19aa017c6cb0d82 0x1c030807d070e 0x17d4414804a8067) (w 0x172c2b682950c46 0x5c4446817b00b2 0x6401986d30d82 0xac1f78029005e)))) (q (q (q (w 0xa600480950b32 0xce08080790159 0x3cc068828700c5 0x6a44fc88eb064a) (w 0x4dc33585cd0a6a 0x16ec04a859905ce 0x1adc1f787950636 0xdfc01580090066)) (q (w 0xac01280290066 0x22435940258016 0xcc36687e9011a 0x3c129869f0cd6) (w 0x24012804b8056 0x1446d40258016 0x2394003866b0d82 0x239202cc00507de))) (q (q (w 0xac1f780590066 0x940078977000a 0x9600280090016 0x612021c45d0085) (w 0xac3358007001a 0x2cc0144059800a 0x164039807100ba 0x2404a84c70cd6)) (q (w 0x26c4220803a80b3 0xc8c0048095098e 0x164038800900f2 0x44014403b804a) (w 0x1ac0db40298056 0x1e408080c512fa 0xa402cc0050082 0x94263802b0076)))))) (q (q (q (q (q (w 0x1b32012c82f012a 0x3c3584029801e 0x17600787568077 0x9400483f5011d) (w 0x21c0dc814a804b 0xd402080e50006 0xe02d8593000a 0x6e00280930035)) (q (w 0xba02dc26111f5 0x95c019800904c2 0x16c012802b00ea 0x2d40db4063804a) (w 0x11401b804100f2 0x94002825700ea 0x22031c0630056 0xa2031c063113e))) (q (q (w 0x95c01580330fd2 0x10c046802b00ea 0x18c1f780910056 0x8aa012c009004a) (w 0x18c012824107ea 0xd3a012c02b0012 0x22014c06101fe 0xa2a004c0250aba)) (q (w 0x19ac012c02b000a 0x102c38040438e76 0x7e431d82930c0e 0x18b417387a109da) (w 0x242a180430bc6 0x1401585ff0636 0x1ec41740438e76 0x24aa021c0430012)))) (q (q (q (w 0x190c01c4063907a 0x10c00a40398936 0x19ac1f781368087 0x2643c8406b8086) (w 0x14035804307de 0x408d886080ef 0x4bc24180390ae2 0x13742908405071a)) (q (w 0x208c1498299054e 0x13b425f863b09de 0x1fcc2cb85cd0086 0x1dc173806b0012) (w 0xa6402f80168073 0x10dc21d8a2f0656 0x208c14983830a42 0xb9c01c84cb03da))) (q (q (w 0xc6c31680430056 0x1ac2f180090a86 0x33c00940178bfe 0x3ec39b84c10d22) (w 0xa5441e8035005e 0x23ec31d84ef0816 0x1d8400b873f10f2 0xc6c31680430056)) (q (w 0x1ac2f180090a86 0xc2009c0050bfe 0x840334017808e 0xf141ae801f0002) (w 0x262418e854f07ea 0xbf432f866d0c7a 0x137c097833709ca 0xac1f7845d097a))))) (q (q (q (q (w 0x1b0415382990b2e 0x1ac27685cd0a96 0x2425f80430b76 0x409380168003) (w 0x13bc30082950552 0x13b425f863b0696 0x16ec00481bd00ee 0x1ac2e6804307de)) (q (w 0x5a000c0130032 0x192c01e812700e2 0x1db440d819f0c66 0xa54154829903be) (w 0x132c0f68243065a 0x4c12080190002 0x178c02183ef0012 0x6002806b0b2e))) (q (q (w 0x12a009c0050116 0x400bc0430092 0xec0e780028033 0x23404881110fd2) (w 0x10c01583ef00ba 0x102c49582950ec2 0x14004806b076e 0x6600080190026)) (q (w 0x24ac14a807d0121 0x6403580090026 0x602183ef0002 0x1cfc020802700c5) (w 0x1ac2f1800900b6 0x4130802b04ae 0x1040144013800a 0x165c02183ef0f22)))) (q (q (q (w 0x114000825700d6 0x24aa00cc0050026 0xfbc004804101fe 0x4c02282570086) (w 0x7e000806b0032 0x7c27e8a0d00fd 0xfbc00480130032 0x1d412b806b0086)) (q (w 0x5a004c02b0002 0x24000802b00ea 0x98448780648003 0x127414e800b0e76) (w 0x1ae417288bb052a 0x2c036873b0daa 0xaa004c66b000e 0x20a009c00b00b2))) (q (q (w 0x14005806500fe 0x20bc0098008802f 0x1b5448286b88013 0x9840208033004e) (w 0x76c3cf882f0027 0x6600580090e76 0x20bc00580110edd 0xcc36840118032)) (q (w 0x210435a800b0fb2 0xfcc02985e307ea 0x6441780090022 0x10401387dc8023) (w 0x7e008800b105e 0x1b2c4fb83f511f9 0x1abc1f980530066 0x24008800b003e)))))))) (q (q (q (q (q (w 0xc8a004c019105e 0x2600c800904c2 0x14540df83a105a5 0xdc0a14011800a) (w 0x6641781bd008a 0x43d640098012 0x7c0008848803f 0x96012873a8043)) (q (w 0x1eac3bd80130581 0x20bc39d800b004a 0x78a012c3f30027 0x4c0128053003a) (w 0x9cc2ad401d905e 0x1b7c30e81910a56 0x1b6436d88db06f2 0xcc00b8011132a))) (q (q (w 0x104005807900de 0x20bc003866b0552 0x241f98053000a 0xc8c0108013003a) (w 0x1d34003c0190026 0x1c2104009801e 0x1e2a003c00f0012 0x9cc01f40098002)) (q (w 0x2e037810b0f0e 0x1ad402881410da1 0x1d343c381fb0e6e 0x24102800b001e) (w 0x21423485588023 0x6c422a80570c2e 0x1a4030801b009e 0x104008804500e2)))) (q (q (q (w 0x2422e800b00f2 0x2e4178007040a 0x1400140118582 0xfd400f4003800e) (w 0x45c36a40138016 0x1cec01680230d32 0x4c41783f5000e 0xfa009c0110016)) (q (w 0x9cc03082b908c2 0x1e40378071009e 0x20bc020861d008a 0x4600880130042) (w 0x2c008800f0841 0x67418b804c801f 0x4622984270006 0x2c00783f50f51))) (q (q (w 0x3e26580068017 0x210434683590725 0x1e433583790c6a 0x3c2a1877f03f6) (w 0x4e00282050016 0x3d428880110da1 0xa9c15488410e6e 0x16d433583790102)) (q (w 0x7ec3c0859900f2 0x243bf87830ef6 0x1d84005800f0026 0x104102807508ba) (w 0x20bc0028001000e 0x1ca004c2c10003 0x163358005001a 0xa5430384270005))))) (q (q (w 0x1cec03c83790576 0x1d40f6831b001e 0x20bc0028097000e 0xe00580010012) (w 0x600183f50001 0x1864427807100a9 0x1d404040038cd6 0x84001800b0082)) (q (w 0x1c004882f0002 0x541fa808f0003 0x41783db0002 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h75 h76 h100 h107 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743903 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1221,(R u37 Z2287 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u75 (R u65 Z443 65) 75),(R Z1442 u124 124),Z2560,Z3825⟩,⟨(R u76 Z810 76),Z1583,Z2791,Z4014⟩,⟨Z1007,(R u101 Z1896 101),(R u121 Z2935 121),(R Z4107 u100 100)⟩⟩,⟨⟨(R u1 Z42 1),(R u121 Z1274 121),Z2362,Z3300⟩,⟨(R u76 Z500 76),Z1512,(R Z2616 u179 179),Z3914⟩,⟨(R u85 (R u65 Z868 65) 85),Z1620,Z2815,Z4037⟩,⟨(R u85 Z1068 85),(R u101 Z1939 101),(R u57 Z2953 57),(R Z4125 u107 107)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1341,Z2399,Z3418⟩,⟨(R u76 Z602 76),Z1538,Z2659,Z3957⟩,⟨Z926,Z1654,Z2856,Z4058⟩,⟨(R u85 Z1112 85),Z2028,(R u57 Z3014 57),Z4146⟩⟩,⟨⟨Z288,(R u60 Z1401 60),Z2465,Z3651⟩,⟨Z719,Z1557,(R u37 (R u21 Z2720 21) 37),Z3979⟩,⟨Z962,Z1756,Z2910,(R Z4079 u100 100)⟩,⟨Z1189,(R Z2165 u108 108),Z3155,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1226,Z2325,(R (R Z3236 u64 64) u191 191)⟩,⟨Z465,(R u85 Z1475 85),(R Z2567 u178 178),Z3896⟩,⟨(R u76 Z815 76),Z1587,Z2795,Z4019⟩,⟨(R Z1015 u148 148),(R u37 Z1907 37),(R u121 Z2939 121),(R Z4112 u100 100)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1310 u154 154),Z2369,Z3310⟩,⟨Z504,Z1516,Z2644,Z3942⟩,⟨Z894,(R (R Z1630 u64 64) u160 160),Z2832,Z4041⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z2979 121),(R Z4129 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1364 u11 11) u155 155),Z2404,Z3500⟩,⟨Z648,Z1542,(R u60 Z2664 60),Z3963⟩,⟨Z930,Z1658,(R (R Z2880 u64 64) u184 184),Z4064⟩,⟨(R u21 Z1142 21),Z2046,(R u121 Z3040 121),Z4153⟩⟩,⟨⟨Z332,(R u60 Z1409 60),Z2477,Z3668⟩,⟨Z774,Z1561,(R u101 (R u85 Z2746 85) 101),Z3986⟩,⟨Z971,Z1782,(R u57 Z2919 57),(R Z4084 u107 107)⟩,⟨Z1197,(R Z2169 u108 108),(R (R Z3180 u64 64) u190 190),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1239 57),Z2345,Z3261⟩,⟨(R u76 Z488 76),(R u85 Z1488 85),Z2588,Z3902⟩,⟨(R u76 Z820 76),Z1595,Z2802,(R Z4024 u107 107)⟩,⟨Z1039,(R u37 Z1913 37),(R u121 Z2943 121),Z4116⟩⟩,⟨⟨(R u65 Z68 65),Z1320,Z2374,Z3318⟩,⟨(R u76 (R u75 Z543 75) 76),Z1520,(R u60 Z2649 60),Z3946⟩,⟨Z901,Z1635,Z2840,Z4049⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),(R u60 (R u57 Z3000 57) 60),Z4134⟩⟩,⟨⟨(R u76 Z172 76),(R u75 Z1386 75),Z2417,Z3521⟩,⟨Z675,Z1546,Z2677,(R Z3969 u100 100)⟩,⟨Z941,(R u101 (R u65 Z1692 65) 101),Z2889,(R Z4069 u107 107)⟩,⟨(R u85 Z1166 85),(R Z2059 u100 100),(R u57 Z3112 57),Z4163⟩⟩,⟨⟨(R Z374 u136 136),(R u76 Z1423 76),Z2485,Z3752⟩,⟨Z787,Z1566,Z2766,(R Z3994 u100 100)⟩,⟨Z982,(R u37 Z1885 37),(R u57 Z2927 57),Z4094⟩,⟨Z1202,(R u44 Z2228 44),Z3204,Z1202⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1251 57),Z2351,Z3293⟩,⟨(R u76 Z496 76),Z1504,Z2592,(R Z3908 u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1605,Z2811,Z4030⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R u60 (R u57 Z2948 57) 60),Z4120⟩⟩,⟨⟨Z87,Z1337,Z2388,Z3327⟩,⟨(R u76 (R u75 Z592 75) 76),Z1532,Z2654,(R Z3951 u107 107)⟩,⟨Z922,Z1646,Z2850,Z4054⟩,⟨(R u85 Z1108 85),(R u101 Z1996 101),(R u57 Z3010 57),Z4140⟩⟩,⟨⟨(R u76 Z184 76),Z1395,(R Z2430 u107 107),Z3545⟩,⟨Z687,Z1551,(R (R Z2699 u100 100) u124 124),Z3973⟩,⟨Z954,Z1712,Z2904,Z4074⟩,⟨(R u85 Z1170 85),(R u121 Z2100 121),(R u121 Z3137 121),(R u85 Z1170 85)⟩⟩,⟨⟨Z404,Z1431,Z2511,Z3810⟩,⟨(R u76 Z804 76),Z1573,Z2771,Z4000⟩,⟨Z990,(R u101 Z1891 101),(R u121 Z2931 121),(R Z4103 u100 100)⟩,⟨Z1215,(R u60 (R u44 Z2237 44) 60),Z3208,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1222,(R u37 Z2290 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u75 (R u65 Z446 65) 75),Z1447,(R Z2562 u178 178),Z3854⟩,⟨Z812,Z1584,Z2792,Z4016⟩,⟨(R Z1011 u148 148),(R u101 Z1898 101),(R u121 Z2936 121),(R Z4108 u100 100)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1277 121),Z2366,Z3304⟩,⟨(R u76 Z501 76),Z1513,(R Z2618 u179 179),Z3916⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1627 u160 160),Z2823,(R Z4038 u100 100)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R u57 Z2955 57),(R Z4126 u107 107)⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1352,Z2400,Z3488⟩,⟨(R u76 Z603 76),Z1539,Z2660,Z3959⟩,⟨Z927,Z1655,Z2859,Z4060⟩,⟨(R u21 Z1131 21),Z2030,(R u57 Z3015 57),Z4147⟩⟩,⟨⟨(R Z296 u69 69),(R u60 Z1403 60),Z2470,Z3661⟩,⟨Z720,Z1558,(R u101 (R u85 Z2736 85) 101),Z3980⟩,⟨Z967,Z1758,Z2911,(R Z4080 u100 100)⟩,⟨Z1190,(R Z2166 u108 108),Z3158,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1227,Z2329,Z3258⟩,⟨Z476,(R u85 Z1478 85),Z2579,Z3897⟩,⟨(R u76 Z816 76),Z1588,Z2796,Z4021⟩,⟨Z1028,(R u37 Z1908 37),(R u121 Z2940 121),(R Z4113 u100 100)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1311 u154 154),Z2371,(R Z3311 u124 124)⟩,⟨Z505,Z1517,Z2646,Z3943⟩,⟨Z897,(R (R Z1631 u64 64) u160 160),Z2837,Z4042⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),(R u121 Z2980 121),(R Z4131 u107 107)⟩⟩,⟨⟨Z141,(R (R Z1365 u11 11) u155 155),Z2411,Z3501⟩,⟨(R Z669 u69 69),Z1543,(R u60 Z2665 60),Z3965⟩,⟨Z932,(R u37 (R u1 Z1666 1) 37),(R (R Z2881 u64 64) u184 184),Z4066⟩,⟨(R u85 Z1156 85),Z2051,Z3105,Z4158⟩⟩,⟨⟨Z335,(R u60 Z1412 60),(R Z2482 u108 108),Z3670⟩,⟨Z777,Z1562,Z2753,Z3988⟩,⟨Z972,Z1788,(R u57 Z2922 57),Z4086⟩,⟨Z1199,(R u44 Z2175 44),(R (R Z3181 u64 64) u190 190),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1242 57),Z2346,Z3262⟩,⟨(R u76 Z489 76),Z1496,Z2589,Z3905⟩,⟨(R u76 Z821 76),Z1597,Z2803,Z4025⟩,⟨Z1040,(R Z1931 u166 166),(R u121 Z2944 121),Z4117⟩⟩,⟨⟨(R u65 Z69 65),Z1332,Z2379,Z3321⟩,⟨(R u76 (R u75 Z544 75) 76),Z1527,Z2650,Z3948⟩,⟨Z904,Z1636,Z2841,Z4050⟩,⟨(R u85 Z1104 85),(R u101 Z1986 101),(R u60 (R u57 Z3001 57) 60),Z4136⟩⟩,⟨⟨(R u76 Z175 76),(R u75 Z1387 75),Z2418,Z3522⟩,⟨Z678,Z1547,Z2680,Z3970⟩,⟨Z943,(R u101 (R u65 Z1698 65) 101),Z2895,Z4070⟩,⟨(R u85 Z1167 85),(R Z2060 u100 100),(R u57 Z3117 57),Z4164⟩⟩,⟨⟨Z400,Z1425,(R Z2486 u108 108),Z3756⟩,⟨Z791,Z1570,Z2767,Z3996⟩,⟨Z983,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4099⟩,⟨Z1205,(R u60 (R u44 Z2229 44) 60),Z3205,Z1205⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1265 121),Z2356,Z3294⟩,⟨(R u76 Z497 76),Z1506,Z2593,Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),Z1606,Z2812,Z4033⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),(R u60 (R u57 Z2950 57) 60),Z4122⟩⟩,⟨⟨Z88,Z1338,Z2394,Z3328⟩,⟨(R u76 (R u75 Z593 75) 76),Z1533,(R u60 Z2655 60),Z3952⟩,⟨Z923,Z1647,Z2851,(R Z4055 u107 107)⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),(R u57 Z3011 57),Z4141⟩⟩,⟨⟨(R Z190 u100 100),Z1396,(R Z2434 u107 107),Z3610⟩,⟨Z707,Z1553,(R u37 (R u21 Z2710 21) 37),Z3974⟩,⟨Z956,Z1724,Z2906,Z4075⟩,⟨Z1180,Z2117,(R u121 Z3138 121),Z1180⟩⟩,⟨⟨Z406,(R u76 Z1432 76),(R u121 Z2516 121),Z3816⟩,⟨Z807,Z1577,Z2776,Z4002⟩,⟨Z991,(R u101 Z1892 101),(R u121 Z2932 121),(R (R Z4104 u100 100) u107 107)⟩,⟨Z1216,(R u60 (R u44 Z2240 44) 60),Z3209,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1223,(R u101 Z2304 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u75 (R u65 Z447 65) 75),(R u21 Z1449 21),(R Z2563 u178 178),Z3866⟩,⟨Z813,Z1585,Z2793,Z4017⟩,⟨(R Z1012 u148 148),(R u101 Z1901 101),(R u121 Z2937 121),(R Z4109 u100 100)⟩⟩,⟨⟨(R u1 Z44 1),Z1288,Z2367,Z3305⟩,⟨Z502,Z1514,Z2641,Z3917⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1628 u64 64) u160 160),Z2824,Z4039⟩,⟨Z1076,Z1957,(R u121 Z2977 121),(R Z4127 u107 107)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z1362 u11 11) u155 155),Z2401,Z3491⟩,⟨(R (R u76 Z617 76) u108 108),Z1540,(R u60 Z2661 60),Z3960⟩,⟨Z928,Z1656,Z2862,Z4061⟩,⟨(R u21 Z1133 21),Z2033,(R u121 Z3036 121),Z4150⟩⟩,⟨⟨(R Z298 u69 69),Z1405,Z2475,Z3663⟩,⟨Z723,Z1559,(R u101 (R u85 Z2742 85) 101),Z3982⟩,⟨Z969,(R Z1761 u100 100),(R u57 Z2915 57),Z4082⟩,⟨Z1193,(R Z2167 u108 108),Z3178,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1231,Z2335,Z3259⟩,⟨Z478,(R u85 Z1481 85),Z2583,Z3899⟩,⟨Z818,Z1589,Z2797,(R Z4022 u100 100)⟩,⟨Z1036,(R u37 Z1910 37),(R u121 Z2941 121),(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1312 u154 154),Z2372,(R Z3312 u124 124)⟩,⟨(R u76 (R u75 Z539 75) 76),Z1518,Z2647,Z3944⟩,⟨Z898,(R (R Z1632 u64 64) u160 160),Z2838,Z4043⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),(R u121 Z2981 121),(R Z4132 u107 107)⟩⟩,⟨⟨Z151,(R (R Z1366 u11 11) u155 155),Z2412,Z3517⟩,⟨(R Z670 u69 69),Z1544,(R u60 Z2667 60),Z3966⟩,⟨Z934,(R u37 (R u1 Z1672 1) 37),(R (R Z2884 u64 64) u184 184),(R Z4067 u100 100)⟩,⟨(R u85 Z1157 85),Z2052,(R u57 Z3106 57),Z4159⟩⟩,⟨⟨Z336,Z1421,(R Z2483 u108 108),Z3696⟩,⟨Z780,Z1563,Z2764,Z3992⟩,⟨Z980,Z1810,(R u57 Z2923 57),Z4087⟩,⟨Z1200,(R (R Z2196 u11 11) u171 171),(R (R Z3182 u64 64) u190 190),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),Z2348,Z3263⟩,⟨Z492,Z1500,Z2590,(R Z3906 u100 100)⟩,⟨(R u76 Z822 76),Z1598,Z2804,Z4026⟩,⟨Z1041,(R u101 Z1932 101),(R u121 Z2945 121),Z4118⟩⟩,⟨⟨(R u65 Z70 65),Z1335,Z2380,Z3322⟩,⟨(R u76 (R u75 Z546 75) 76),Z1529,Z2651,(R Z3949 u100 100)⟩,⟨Z906,Z1642,Z2842,Z4052⟩,⟨(R u85 Z1106 85),(R u101 Z1987 101),(R u60 (R u57 Z3002 57) 60),Z4137⟩⟩,⟨⟨(R u76 Z178 76),Z1389,Z2424,Z3524⟩,⟨Z684,Z1548,Z2686,(R Z3971 u107 107)⟩,⟨Z944,(R u101 (R u65 Z1703 65) 101),Z2897,Z4071⟩,⟨(R u85 Z1168 85),Z2064,(R u57 Z3118 57),Z4167⟩⟩,⟨⟨Z401,(R u76 Z1426 76),(R Z2487 u108 108),Z3769⟩,⟨Z793,Z1571,Z2768,(R Z3997 u107 107)⟩,⟨Z985,(R u101 Z1889 101),(R (R u57 Z2929 57) u185 185),Z4100⟩,⟨Z1213,(R u60 (R u44 Z2231 44) 60),Z3206,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),Z2358,Z3298⟩,⟨(R u76 Z498 76),Z1507,Z2594,Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),Z1608,Z2813,Z4034⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),(R u57 Z2951 57),Z4123⟩⟩,⟨⟨(R u1 Z91 1),Z1339,Z2395,Z3388⟩,⟨(R u76 (R u75 Z596 75) 76),Z1536,(R u60 Z2656 60),Z3953⟩,⟨Z924,Z1648,Z2852,Z4056⟩,⟨(R u85 Z1110 85),Z2011,(R u57 Z3012 57),Z4143⟩⟩,⟨⟨Z284,(R u60 Z1398 60),Z2435,Z3639⟩,⟨Z709,Z1554,(R u37 (R u21 Z2716 21) 37),Z3975⟩,⟨Z957,Z1734,Z2907,Z4077⟩,⟨Z1182,Z2152,(R u121 Z3143 121),Z1182⟩⟩,⟨⟨(R u1 Z411 1),(R u76 Z1434 76),Z2537,Z3820⟩,⟨(R u76 Z808 76),Z1580,Z2778,Z4008⟩,⟨Z992,(R u101 Z1894 101),(R u121 Z2933 121),(R Z4105 u100 100)⟩,⟨Z1217,Z2276,Z3210,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1225,(R u101 Z2311 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z459,(R Z1470 u157 157),(R Z2565 u178 178),Z3868⟩,⟨(R u76 Z814 76),Z1586,Z2794,Z4018⟩,⟨(R Z1014 u148 148),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),(R Z4110 u100 100)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1309 u154 154),Z2368,Z3306⟩,⟨Z503,Z1515,Z2642,Z3940⟩,⟨Z883,(R (R Z1629 u64 64) u160 160),Z2829,(R Z4040 u107 107)⟩,⟨(R u21 Z1077 21),Z1958,(R u121 Z2978 121),(R Z4128 u107 107)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R Z1363 u155 155),Z2402,Z3495⟩,⟨Z647,Z1541,(R u60 Z2662 60),Z3962⟩,⟨Z929,Z1657,Z2863,Z4063⟩,⟨(R u21 Z1140 21),Z2045,(R u121 Z3038 121),Z4152⟩⟩,⟨⟨(R Z326 u5 5),(R u60 Z1407 60),Z2476,Z3665⟩,⟨Z724,Z1560,(R u101 (R u85 Z2745 85) 101),Z3984⟩,⟨Z970,Z1773,(R u57 Z2918 57),(R Z4083 u107 107)⟩,⟨Z1196,Z2168,(R (R Z3179 u64 64) u190 190),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,Z2339,Z3260⟩,⟨(R Z481 u12 12),(R u85 Z1482 85),Z2586,Z3901⟩,⟨Z819,Z1592,Z2801,Z4023⟩,⟨Z1037,(R u37 Z1911 37),(R u121 Z2942 121),Z4115⟩⟩,⟨⟨(R u65 Z67 65),(R Z1314 u154 154),Z2373,Z3317⟩,⟨(R u76 (R u75 Z541 75) 76),Z1519,Z2648,Z3945⟩,⟨Z899,Z1634,Z2839,Z4044⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),(R u121 Z2982 121),Z4133⟩⟩,⟨⟨Z160,(R u75 Z1384 75),Z2416,Z3519⟩,⟨Z671,Z1545,Z2674,Z3968⟩,⟨Z936,(R u37 (R u1 Z1678 1) 37),(R (R Z2885 u64 64) u184 184),Z4068⟩,⟨(R u85 Z1159 85),Z2057,(R u57 Z3111 57),Z4160⟩⟩,⟨⟨Z346,Z1422,(R Z2484 u108 108),Z3742⟩,⟨Z785,Z1565,Z2765,(R Z3993 u100 100)⟩,⟨Z981,(R (R Z1813 u100 100) u107 107),(R u57 Z2925 57),Z4088⟩,⟨Z1201,(R u60 (R u44 Z2226 44) 60),(R (R Z3184 u64 64) u190 190),Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),Z2349,Z3292⟩,⟨Z495,Z1501,Z2591,Z3907⟩,⟨Z823,Z1599,Z2806,Z4027⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u60 (R u57 Z2947 57) 60),Z4119⟩⟩,⟨⟨(R u65 Z71 65),Z1336,Z2382,Z3325⟩,⟨(R (R u75 Z564 75) u107 107),Z1530,(R u60 Z2652 60),Z3950⟩,⟨Z920,Z1645,Z2849,(R Z4053 u100 100)⟩,⟨(R u85 Z1107 85),(R u101 Z1995 101),(R u60 (R u57 Z3003 57) 60),Z4139⟩⟩,⟨⟨(R u76 Z181 76),Z1394,Z2428,Z3525⟩,⟨Z685,Z1550,(R (R Z2698 u100 100) u124 124),Z3972⟩,⟨Z945,(R u101 (R u65 Z1704 65) 101),Z2901,Z4073⟩,⟨(R u85 Z1169 85),(R u121 Z2096 121),(R u121 Z3132 121),(R u85 Z1169 85)⟩⟩,⟨⟨Z403,(R u76 Z1428 76),(R u57 Z2490 57),Z3774⟩,⟨Z797,Z1572,Z2770,(R Z3998 u107 107)⟩,⟨Z989,(R u101 Z1890 101),(R u121 Z2930 121),Z4102⟩,⟨Z1214,(R u60 (R u44 Z2235 44) 60),Z3207,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),Z2361,Z3299⟩,⟨(R u76 Z499 76),Z1510,(R Z2615 u179 179),Z3911⟩,⟨(R u85 (R u65 Z862 65) 85),Z1609,Z2814,Z4035⟩,⟨(R u85 Z1066 85),(R u101 Z1938 101),(R u57 Z2952 57),(R Z4124 u107 107)⟩⟩,⟨⟨(R u1 Z104 1),Z1340,Z2398,Z3412⟩,⟨(R u76 (R u75 Z599 75) 76),Z1537,(R u60 Z2658 60),Z3954⟩,⟨Z925,Z1653,Z2855,Z4057⟩,⟨(R u85 Z1111 85),Z2023,(R u57 Z3013 57),Z4144⟩⟩,⟨⟨Z287,Z1399,Z2439,Z3641⟩,⟨Z718,Z1556,(R u37 (R u21 Z2719 21) 37),Z3977⟩,⟨Z959,Z1755,Z2909,Z4078⟩,⟨Z1187,(R Z2164 u108 108),(R u121 Z3144 121),Z1187⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u76 Z1437 76),Z2541,Z3823⟩,⟨(R u76 Z809 76),Z1582,Z2790,Z4010⟩,⟨Z994,(R u101 Z1895 101),(R u121 Z2934 121),(R Z4106 u100 100)⟩,⟨Z1219,(R u37 Z2278 37),Z3211,Z1219⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
