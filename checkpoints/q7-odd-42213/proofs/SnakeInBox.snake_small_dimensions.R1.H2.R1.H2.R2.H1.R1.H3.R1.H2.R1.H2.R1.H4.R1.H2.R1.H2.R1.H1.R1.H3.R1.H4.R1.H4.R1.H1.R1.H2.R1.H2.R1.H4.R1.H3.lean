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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362659) (lf 57349) (lf 57349)) (lf 97318390276241) (lf 13893165199) (lf 132507192058063)) (node (node (lf 46732801187861) (lf 131954281152576) (lf 46732801187861) (lf 46732801187861)) (lf 16845873339) (lf 6241869907) (lf 8389566565)) (node (node (lf 123708011454609) (lf 139654083887216) (lf 123708011454609) (lf 123708011454609)) (lf 139650796044462) (lf 436900847076114464) (lf 141304359002353)) (node (lf 1433773) (lf 56630151012359) (lf 7047258153) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 132505178595473) (lf 508967238281003056)) (node (node (lf 1515669) (lf 16107044931) (lf 1515669) (lf 1515669)) (lf 35738221912093) (lf 68725718605853) (lf 8523800631)) (node (lf 55528894341157) (lf 141300197744825) (lf 106993846205060452603936802) (lf 3260675)) (node (lf 7315365933) (lf 1044945627757707400) (lf 1080992019110461640) (lf 138548129792016))) (node (node (node (lf 13490004101) (lf 109963242962996) (lf 13490004101) (lf 13490004101)) (lf 9002857884217955877012) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 88521223397525) (lf 125358553464916) (lf 88521223397525) (lf 88521223397525)) (lf 106115557138589) (lf 123709890928845) (lf 16846119099)) (node (lf 8412490009117514285188) (lf 9445602263833815416992) (lf 8707908163813707907236) (lf 3178801)) (node (lf 4228243495) (lf 1053962173398220994) (lf 62129722662989) (lf 131951865233436))) (node (node (node (lf 113811198713999) (lf 15301640246) (lf 113811198713999) (lf 113811198713999)) (lf 35737953542185) (lf 990909030104334484) (lf 2007219)) (node (node (lf 53328528793629) (lf 15772450916) (lf 53328528793629) (lf 53328528793629)) (lf 35738356211759) (lf 69825498701903) (lf 9445872513900345000124)) (node (lf 3837174991453258285064) (lf 117111747322053) (lf 9076870068535266164902) (lf 3211601)) (node (lf 62126769446959) (lf 14832738445) (lf 130307497500845) (lf 1925150)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 132503030833297) (lf 1712209) (lf 132507191861423)) (node (node (lf 12147990677) (lf 13423370312) (lf 12147990677) (lf 12147990677)) (lf 16845856923) (lf 14967087323) (lf 7852564533)) (node (lf 319523) (lf 2398355985748246003744) (lf 141302345474257) (lf 141304358904001)) (node (lf 1433763) (lf 127007486189767) (lf 62129453998121) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1482805) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 10805747849) (lf 17046683715) (lf 10805747849) (lf 10805747849)) (lf 68723570810925) (lf 53332555702301) (lf 2023655)) (node (lf 99517413531813) (lf 141300197728441) (lf 59930162520101) (lf 3178773)) (node (lf 15906250925) (lf 745549) (lf 1080992018976014504) (lf 92369446043676))) (node (node (node (lf 110512261177481) (lf 126455917625396) (lf 110512261177481) (lf 110512261177481)) (lf 4353710855362368127014) (lf 1794259) (lf 958515)) (node (node (lf 121506840682637) (lf 131955623329876) (lf 121506840682637) (lf 121506840682637)) (lf 139101174472861) (lf 123709890863261) (lf 68726792364093)) (node (lf 30239321546759) (lf 680003) (lf 1892455) (lf 3293509)) (node (lf 12819243183) (lf 7315529805) (lf 68726792429645) (lf 11274616862))) (node (node (node (lf 88520417992841) (lf 16107044918) (lf 88520417992841) (lf 88520417992841)) (lf 106115288703145) (lf 1098999269653250196) (lf 2023603)) (node (node (lf 35736342732817) (lf 15435915366) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956079) (lf 69825364353055) (lf 2089087)) (node (lf 97318121824393) (lf 117111478853765) (lf 7047274597) (lf 3318163)) (node (lf 62126769446957) (lf 5436465223) (lf 9298226494919463764140) (lf 11274616867)))) (node (node (node (node (lf 4630585349) (lf 1335403) (lf 4630585349) (lf 4630585349)) (lf 132504104607889) (lf 62127843385361) (lf 9372026984762366017742)) (node (node (lf 14295670933) (lf 15033983072) (lf 14295670933) (lf 14295670933)) (lf 35738222026781) (lf 14967070875) (lf 16980549813)) (node (lf 1368227) (lf 292768064398032928) (lf 1153045214564942032) (lf 141304224555201)) (node (lf 1925307) (lf 1646665) (lf 128108608659625) (lf 13087408144))) (node (node (node (lf 22541129293831) (lf 15771959336) (lf 22541129293831) (lf 22541129293831)) (lf 4279914871868140961812) (lf 123709085524113) (lf 132507057856721)) (node (node (lf 10404369013426366930962) (lf 125357748158536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 95509714816837451367415836) (lf 68725718491165) (lf 8389615675)) (node (lf 125906229469349) (lf 106115288670369) (lf 4280113054993776934948) (lf 3309861)) (node (lf 12684992653) (lf 1679555) (lf 876643) (lf 10469531676))) (node (node (node (lf 95117487743109) (lf 138550545711156) (lf 95117487743109) (lf 95117487743109)) (lf 531458844581576742) (lf 6241820693) (lf 1007667)) (node (node (lf 8117414157133615939732) (lf 126458870415456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100905906333) (lf 139103053717661) (lf 563017030879117372)) (node (lf 88858040197222780681601030) (lf 1728707) (lf 4353900032388126785574) (lf 3342663)) (node (lf 11745419407) (lf 14027432133) (lf 139104396091621) (lf 548894))) (node (node (node (lf 7674638256168252850312) (lf 13087801408) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105565532881064) (lf 2023623) (lf 1859795)) (node (node (lf 10805813393) (lf 139653412798566) (lf 10805813393) (lf 10805813393)) (lf 69823216705567) (lf 15101321423) (lf 572024230268092478)) (node (lf 128104984289417) (lf 125907840311429) (lf 62129454243881) (lf 3309933)) (node (lf 62126769446929) (lf 7449731143) (lf 62129856897071) (lf 442403)))) (node (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 8855301943827497320592) (lf 132505178595529) (lf 1974385)) (node (node (lf 117110136283269) (lf 15436636262) (lf 117110136283269) (lf 117110136283269)) (lf 68723570860061) (lf 1810525) (lf 1040503)) (node (lf 29140078370853) (lf 106115691421857) (lf 1153045214564843680) (lf 1157564759124213952)) (node (lf 4094042157) (lf 128107132035271) (lf 132506789388489) (lf 125353990062096))) (node (node (node (lf 9731907717) (lf 12080037940) (lf 9731907717) (lf 9731907717)) (lf 6936804533563976614036) (lf 8855378520966094717072) (lf 141303419117745)) (node (node (lf 119859250954395) (lf 131954818023496) (lf 119859250954395) (lf 119859250954395)) (lf 103916399665309) (lf 123709890977949) (lf 16980599003)) (node (lf 125905692565637) (lf 9445602264933595545776) (lf 130307766132933) (lf 3244331)) (node (lf 1433647) (lf 1794255) (lf 1925347) (lf 123155772080156))) (node (node (node (lf 918828891648401540) (lf 1597494) (lf 918828891648401540) (lf 918828891648401540)) (lf 3825655861) (lf 121510330785989) (lf 2023669)) (node (node (lf 423372451981025294) (lf 138553498501216) (lf 423372451981025294) (lf 423372451981025294)) (lf 1564735) (lf 9298167940976811278492) (lf 139104664395965)) (node (lf 126455515504802) (lf 55531042054213) (lf 9076870068535266394310) (lf 3260747)) (node (lf 16040452239) (lf 14832738501) (lf 139104396091565) (lf 15033171998))) (node (node (node (lf 1220629) (lf 125357211287616) (lf 1220629) (lf 1220629)) (lf 8254906427) (lf 696393) (lf 1024117)) (node (node (lf 123708011454621) (lf 16913358972) (lf 123708011454621) (lf 123708011454621)) (lf 69823216607263) (lf 17114587343) (lf 9445881521099733975230)) (node (lf 8560118005452542083208) (lf 8412634141899923931268) (lf 7584161893) (lf 3342703)) (node (lf 106114751783057) (lf 16040730831) (lf 69826438291503) (lf 548899))))) (node (node (node (node (node (lf 548869) (lf 13423108168) (lf 548869) (lf 548869)) (lf 132503030833321) (lf 16040845519) (lf 132507192058031)) (node (node (lf 46732801122309) (lf 138551351017536) (lf 46732801122309) (lf 46732801122309)) (lf 12819325083) (lf 6376087635) (lf 8389566549)) (node (node (lf 1008911880453062800) (lf 139654889193596) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 1581121) (lf 123710025212113) (lf 141304359002337)) (node (lf 1417379) (lf 12027628456416746422278) (lf 57731139051561) (lf 9663922192))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 3691405331) (lf 123709085556937) (lf 508967238012370992)) (node (node (lf 1319049) (lf 16107724912) (lf 1319049) (lf 1319049)) (lf 68723839311917) (lf 68725987057749) (lf 7986798647)) (node (lf 55528894275589) (lf 106115691323553) (lf 15504023779) (lf 3293443)) (node (lf 11879686309) (lf 1044949476249747592) (lf 1080992019110461608) (lf 139647641436176))) (node (node (node (lf 110512261111941) (lf 116560312827956) (lf 110512261111941) (lf 110512261111941)) (lf 9002857885867424645268) (lf 12470404363979179180050) (lf 9445818464106941382832)) (node (node (lf 103914654638235) (lf 126458065109076) (lf 103914654638235) (lf 103914654638235)) (lf 139101174472885) (lf 139103322218709) (lf 2072701)) (node (lf 1368103) (lf 1597507) (lf 9003056068993060733092) (lf 3178813)) (node (lf 7449468967) (lf 1679437) (lf 62129722662957) (lf 138548935098396))) (node (node (node (lf 11678122127) (lf 15435874358) (lf 11678122127) (lf 11678122127)) (lf 4362543157) (lf 1098999269653364884) (lf 2056439)) (node (node (lf 35736342749201) (lf 131956697071716) (lf 35736342749201) (lf 35736342749201)) (lf 35738356211743) (lf 53332689936415) (lf 9445872513899808129212)) (node (lf 3837174995301750325256) (lf 125907840344261) (lf 9076870067985174806694) (lf 3277139)) (node (lf 35737416605737) (lf 15906480269) (lf 139104127393965) (lf 16107044894)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 106114751733905) (lf 62128917192783) (lf 140203773452495)) (node (node (lf 14295474325) (lf 14227767363) (lf 14295474325) (lf 14295474325)) (lf 9224227824150620029082) (lf 14832853203) (lf 7852433461)) (node (lf 417827) (lf 292768064666533936) (lf 123709890896033) (lf 141304358772929)) (node (lf 1532079) (lf 15503794375) (lf 7047028777) (lf 9664118800))) (node (node (node (lf 4764803079) (lf 125355600674856) (lf 4764803079) (lf 4764803079)) (lf 33538661720085) (lf 123709085556881) (lf 132507192107185)) (node (node (lf 101165808386184) (lf 17047249022) (lf 101165808386184) (lf 101165808386184)) (lf 68723570810909) (lf 68725987057693) (lf 2056315)) (node (lf 95119098552453) (lf 106115557105825) (lf 59930162274341) (lf 3293467)) (node (lf 12684992677) (lf 647235) (lf 1925227) (lf 98966515908636))) (node (node (node (lf 13490266249) (lf 12080472116) (lf 13490266249) (lf 13490266249)) (lf 531458844648726578) (lf 1744981) (lf 1007735)) (node (node (lf 121508719763613) (lf 138552693194836) (lf 121508719763613) (lf 121508719763613)) (lf 103915996946589) (lf 139103322218653) (lf 563017031416119388)) (node (lf 56628540153895) (lf 811075) (lf 61029942616103) (lf 3211591)) (node (lf 11879702671) (lf 6241755205) (lf 68726792429613) (lf 12080021534))) (node (node (node (lf 114910844690577) (lf 16912449590) (lf 114910844690577) (lf 114910844690577)) (lf 12953526453) (lf 1827027) (lf 2056419)) (node (node (lf 53328528777233) (lf 15772467302) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956063) (lf 12913153249393756454942) (lf 572024230805094494)) (node (lf 128104984289447) (lf 125907571875973) (lf 57731273498665) (lf 3342687)) (node (lf 35737416572945) (lf 6376005711) (lf 1957999) (lf 11275624488)))) (node (node (node (node (lf 2483200005) (lf 1925283) (lf 2483200005) (lf 2483200005)) (lf 7084346957107568115856) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 99516339626117) (lf 15301640259) (lf 99516339626117) (lf 99516339626117)) (lf 68723839311931) (lf 14698569883) (lf 16443547861)) (node (lf 1466531) (lf 292766964886405152) (lf 1013431976714698912) (lf 141303419248833)) (node (lf 1053944579064430754) (lf 3837283095438648967176) (lf 132506789404873) (lf 109960827043856))) (node (node (node (lf 40134925950983) (lf 131952670539816) (lf 40134925950983) (lf 40134925950983)) (lf 4279896855820162596884) (lf 132505178546321) (lf 132507057660081)) (node (node (lf 120409073885339) (lf 126457259802696) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 105180088500219139439820828) (lf 8523833435)) (node (lf 125905424130181) (lf 141300197695665) (lf 4280131069392286416932) (lf 3227943)) (node (lf 15906349229) (lf 1794253) (lf 1007723) (lf 13087506460))) (node (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 1515577) (lf 5704818709) (lf 811059)) (node (node (lf 8117414157133615890572) (lf 15033262176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9298023808194401697964) (lf 139103053652125) (lf 563013732344234044)) (node (lf 127005338443943) (lf 1859779) (lf 4353927054535982366758) (lf 3162443)) (node (lf 16040452263) (lf 14832771277) (lf 132507057823949) (lf 1597470))) (node (node (node (lf 7674638256168252833928) (lf 109964048269376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1531963) (lf 135254830104774) (lf 1859763)) (node (node (lf 12953329821) (lf 16107044971) (lf 12953329821) (lf 12953329821)) (lf 34638307647519) (lf 17114603743) (lf 572022031244836926)) (node (lf 6789194545579406164104) (lf 125908377182341) (lf 7047274569) (lf 3211631)) (node (lf 91882494649641645491191824) (lf 7449862223) (lf 69826572574799) (lf 1335350)))) (node (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 1466419) (lf 114912858284177) (lf 62129856946257)) (node (node (lf 954862087519248516) (lf 876611) (lf 954862087519248516) (lf 954862087519248516)) (lf 35738221977645) (lf 53332555816989) (lf 974951)) (node (lf 55528357437477) (lf 141300197744829) (lf 1153045214430625952) (lf 1157563658807279808)) (node (lf 7315267629) (lf 114912455614601) (lf 132506789388457) (lf 126453501706256))) (node (node (node (lf 92918464454789) (lf 105565196386356) (lf 92918464454789) (lf 92918464454789)) (lf 9002857885867424759972) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 14631256219) (lf 138551887888456) (lf 14631256219) (lf 14631256219)) (lf 139100906021045) (lf 139103053766869) (lf 16980598971)) (node (lf 125906229436549) (lf 9445602264933595545760) (lf 130307766132901) (lf 3260715)) (node (lf 3288719399) (lf 1925327) (lf 2056427) (lf 125354795368476))) (node (node (node (lf 918828892453732493) (lf 13422362678) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737953558569) (lf 134705007206597) (lf 2056437)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 35738356244535) (lf 9298154428528259072156) (lf 139104127525053)) (node (lf 1384489) (lf 55531042086981) (lf 9076870068535266394278) (lf 3293515)) (node (lf 1450033) (lf 15906480325) (lf 132507057627309) (lf 15301640222))) (node (node (node (lf 29139004465171) (lf 126456722931776) (lf 29139004465171) (lf 29139004465171)) (lf 4501284810151336230938) (lf 794697) (lf 958565)) (node (node (lf 12953329809) (lf 17046683755) (lf 12953329809) (lf 12953329809)) (lf 140200686117051) (lf 1144037465621479630) (lf 9445881521099197104318)) (node (lf 8560118009301034123400) (lf 8412670170696942895236) (lf 62129454227529) (lf 3252619)) (node (lf 132504104607919) (lf 14027448463) (lf 110620845065368920025317422) (lf 1597475))))) (node (node (node (node (node (lf 548883) (lf 14227767331) (lf 548883) (lf 548883)) (lf 106114751766673) (lf 16040714383) (lf 140203907735759)) (node (node (lf 10182836931262867980292) (lf 139650862661696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16845889723) (lf 6376087579) (lf 8389566517)) (node (lf 1335331) (lf 35738356260897) (lf 141302345490653) (lf 141304359002305)) (node (lf 1532077) (lf 12027736546106338197510) (lf 7584161865) (lf 10939924496))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 12550840499) (lf 132505178579145) (lf 508966138500743216)) (node (node (lf 1515681) (lf 16912449603) (lf 1515681) (lf 1515681)) (lf 68723839311901) (lf 53332555767837) (lf 17114783975)) (node (lf 88253503491431971867082756) (lf 141300197744801) (lf 8634112179769926238370) (lf 3326211)) (node (lf 12685025453) (lf 1044949476249731208) (lf 1049465172316979368) (lf 10469228572))) (node (node (node (lf 11342585993) (lf 123157382692916) (lf 11342585993) (lf 11342585993)) (lf 34638307680295) (lf 1745107) (lf 9445818463007429755056)) (node (node (lf 121506572230805) (lf 14227955796) (lf 121506572230805) (lf 121506572230805)) (lf 106115557073053) (lf 123709890928797) (lf 68727732019293)) (node (lf 30239724216359) (lf 565315) (lf 9003074083391570215076) (lf 3277117)) (node (lf 7449600047) (lf 5436448837) (lf 68727060930637) (lf 139648446742556))) (node (node (node (lf 13825851535) (lf 876598) (lf 13825851535) (lf 13825851535)) (lf 3825639465) (lf 1098995421161226388) (lf 2023651)) (node (node (lf 53328528793617) (lf 138553766936676) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956087) (lf 69825498701855) (lf 9335178535360133824700)) (node (lf 3837174995301750308872) (lf 112713432342661) (lf 1908841) (lf 3178845)) (node (lf 26941055115281) (lf 8707854109071898083468) (lf 8855504637150434525356) (lf 16912449566)))) (node (node (node (node (lf 13020446852) (lf 15302156388) (lf 13020446852) (lf 13020446852)) (lf 132504104607913) (lf 62128917192777) (lf 140203773452463)) (node (node (lf 12147925125) (lf 14228676692) (lf 12147925125) (lf 12147925125)) (lf 1548349) (lf 16846135515) (lf 16980549861)) (node (lf 811043) (lf 292768064666533920) (lf 141302345474209) (lf 141304224686305)) (node (lf 1925295) (lf 15503843527) (lf 132506789404901) (lf 105562780467216))) (node (node (node (lf 4765048839) (lf 126455112319016) (lf 4765048839) (lf 4765048839)) (lf 2213861519564692815892) (lf 132505178579089) (lf 132507192074417)) (node (node (lf 1269787) (lf 116561655005256) (lf 1269787) (lf 1269787)) (lf 68723570745373) (lf 68725718556749) (lf 8523849851)) (node (lf 125905692598437) (lf 141300197728433) (lf 4280131071041755430980) (lf 3195173)) (node (lf 11611185293) (lf 12175328519692063703106) (lf 893035) (lf 10469425180))) (node (node (node (lf 900812294115631236) (lf 15772057652) (lf 900812294115631236) (lf 900812294115631236)) (lf 531455546046693414) (lf 5704933397) (lf 974899)) (node (node (lf 6936696433977169445004) (lf 139652204838996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 139100905971885) (lf 139103053717709) (lf 563017031416119356)) (node (lf 56628540203047) (lf 1614019) (lf 4353927054535982596166) (lf 3227975)) (node (lf 16040468655) (lf 7315497029) (lf 110016382146554406048989228) (lf 442398))) (node (node (node (lf 6493974569610265067656) (lf 17046683702) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416622761) (lf 1728711) (lf 2056403)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (lf 34638576148511) (lf 15101321435) (lf 572024230805094462)) (node (lf 101716705222821) (lf 125908377247941) (lf 7584161895) (lf 3342691)) (node (lf 62126769446953) (lf 7449747535) (lf 69826572574823) (lf 12080021539)))) (node (node (node (node (lf 4630683653) (lf 16107462768) (lf 4630683653) (lf 4630683653)) (lf 8855301943827497320616) (lf 101553310987325458780586000) (lf 9372026984762365821102)) (node (node (lf 117108525670533) (lf 15302418532) (lf 117108525670533) (lf 117108525670533)) (lf 33539064504349) (lf 16846119067) (lf 16443547829)) (node (lf 1859747) (lf 106115691421881) (lf 1153045214564941984) (lf 1157564759124345056)) (node (lf 1417261) (lf 114912455614661) (lf 132506789404841) (lf 116557896908816))) (node (node (node (lf 40134925950981) (lf 138549740404776) (lf 40134925950981) (lf 40134925950981)) (lf 4279914871868140847124) (lf 132506252353681) (lf 141303419314353)) (node (node (lf 12483526811) (lf 13422649416) (lf 12483526811) (lf 12483526811)) (lf 106115557187741) (lf 123709890978005) (lf 8523833403)) (node (lf 99517413499013) (lf 141300197630113) (lf 4280131071041755185188) (lf 3162411)) (node (lf 15906218125) (lf 1925325) (lf 1941739) (lf 109961632350236))) (node (node (node (lf 112710479126669) (lf 12885426230) (lf 112710479126669) (lf 112710479126669)) (lf 35737953558581) (lf 51132995510293) (lf 679987)) (node (node (lf 52229017165851) (lf 15772418144) (lf 52229017165851) (lf 52229017165851)) (lf 9298023808194401632412) (lf 9298167940976811344076) (lf 141304224653533)) (node (lf 95668787273890) (lf 1613893) (lf 135805726957799) (lf 3195211)) (node (lf 12819226767) (lf 15906513101) (lf 132507057823917) (lf 13422362654))) (node (node (node (lf 5570207763) (lf 116561118134336) (lf 5570207763) (lf 5570207763)) (lf 4228358203) (lf 6510256201) (lf 1728691)) (node (node (lf 15100813469) (lf 16108052592) (lf 15100813469) (lf 15100813469)) (lf 69823216672815) (lf 140202833862863) (lf 9445881521099734106334)) (node (lf 8560118009301034123428) (lf 8412670172896167502018) (lf 7047274537) (lf 3244399)) (node (lf 106114751783081) (lf 14027448519) (lf 69826572574767) (lf 12885426211)))) (node (node (node (node (lf 13221568645) (lf 11274731560) (lf 13221568645) (lf 13221568645)) (lf 3691421747) (lf 132506252353743) (lf 62129856946225)) (node (node (lf 1319061) (lf 1925187) (lf 1319061) (lf 1319061)) (lf 35738221977629) (lf 68725718605909) (lf 974903)) (node (lf 29139809902597) (lf 106115691389105) (lf 1859683) (lf 3227907)) (node (lf 4094009381) (lf 1044949476249747652) (lf 128108474212521) (lf 15771762704))) (node (node (node (lf 110510650499205) (lf 12080144436) (lf 110510650499205) (lf 110510650499205)) (lf 9002857885867424759956) (lf 1728595) (lf 9445818464107210014896)) (node (node (lf 1286173) (lf 139651399532616) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 121510733455517) (lf 17114816731)) (node (lf 6641602578041397330052) (lf 9445602264933595480224) (lf 9003074085041039229124) (lf 3309867)) (node (lf 4228259887) (lf 1794243) (lf 1941613) (lf 126454307012636))) (node (node (node (lf 918828892453707908) (lf 14227767350) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362543159) (lf 121510330671253) (lf 2007267)) (node (node (lf 18144022470673) (lf 126459138850916) (lf 18144022470673) (lf 18144022470673)) (lf 35738356244511) (lf 1826911) (lf 9445872513900345131228)) (node (lf 26940786663461) (lf 55531042021381) (lf 8781695141208057757862) (lf 3342667)) (node (lf 35737416622121) (lf 13758931085) (lf 139104127590605) (lf 15435874334))) (node (node (node (lf 46732801122323) (lf 12885778496) (lf 46732801122323) (lf 46732801122323)) (lf 12819341499) (lf 1794139) (lf 958549)) (node (node (lf 15100813457) (lf 17047576702) (lf 15100813457) (lf 15100813457)) (lf 140200686117039) (lf 1843297) (lf 9445881518900173848766)) (node (lf 8560118009301034107016) (lf 8412670172895966150788) (lf 62129454227497) (lf 3187075)) (node (lf 132503030849681) (lf 14966972615) (lf 110621361578709332567638062) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14228414548) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607917) (lf 8781650092566125265038) (lf 140203907735727)) (node (node (lf 10537312389) (lf 13422362691) (lf 10537312389) (lf 10537312389)) (lf 12550824091) (lf 4501428942933745877018) (lf 7852564565)) (node (lf 303139) (lf 35738221944865) (lf 123710025212065) (lf 141304358904033)) (node (lf 1925293) (lf 13893181639) (lf 7584161833) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 102266662445218) (lf 114912724066449) (lf 132507192107241)) (node (node (lf 1515657) (lf 16913031292) (lf 1515657) (lf 1515657)) (lf 33538661785629) (lf 68725987057741) (lf 2089207)) (node (lf 88255274378863047984037892) (lf 106115557171377) (lf 1876069) (lf 3350935)) (node (lf 11879686285) (lf 647245) (lf 1080992019110232232) (lf 10940022812))) (node (node (node (lf 13490069641) (lf 125356405981236) (lf 13490069641) (lf 13490069641)) (lf 279253966913945638) (lf 14698586323) (lf 1007733)) (node (node (lf 103914386186381) (lf 15772319828) (lf 103914386186381) (lf 103914386186381)) (lf 139101174472877) (lf 139103322218701) (lf 68727329366109)) (node (lf 56628003282983) (lf 581699) (lf 9003074085041038983332) (lf 3178821)) (node (lf 11879702695) (lf 6241787981) (lf 68727060930605) (lf 1335326))) (node (node (node (lf 1187857) (lf 1925174) (lf 1187857) (lf 1187857)) (lf 4362543145) (lf 9003002017000365523092) (lf 2023635)) (node (node (lf 53330676293663) (lf 139653278580836) (lf 53330676293663) (lf 53330676293663)) (lf 35738356146207) (lf 69825364451359) (lf 9445872510601273245884)) (node (lf 101716705222823) (lf 125908377215173) (lf 62129454243941) (lf 3211615)) (node (lf 62125695672361) (lf 1695823) (lf 9298240007368015970476) (lf 17046683678)))) (node (node (node (node (lf 1089541) (lf 15436374118) (lf 1089541) (lf 1089541)) (lf 132503030800529) (lf 53331750363153) (lf 140203773255855)) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (lf 35738222026805) (lf 14832853147) (lf 16980549845)) (node (lf 1351843) (lf 292768064666468384) (lf 141302345375905) (lf 141304224686273)) (node (lf 1532067) (lf 1035941177416278210) (lf 128108608659657) (lf 9664225296))) (node (node (node (lf 1122313) (lf 11275165736) (lf 1122313) (lf 1122313)) (lf 4279914871868140961828) (lf 132506252353737) (lf 132507191877809)) (node (node (lf 50029859676187) (lf 123158724870216) (lf 50029859676187) (lf 50029859676187)) (lf 95507501207548606221221916) (lf 68725718556701) (lf 8389615707)) (node (lf 99517145063557) (lf 141300197728417) (lf 4280131071041755430948) (lf 3227941)) (node (lf 15906218149) (lf 1695949) (lf 909419) (lf 105563585773596))) (node (node (node (lf 86321394720901) (lf 131953475846196) (lf 86321394720901) (lf 86321394720901)) (lf 531458844648726566) (lf 6241820741) (lf 1007715)) (node (node (lf 8117288054694580748428) (lf 125359358771296) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100905971869) (lf 121510330736797) (lf 563017031415988284)) (node (lf 56628540137479) (lf 1630403) (lf 4353927054535982596134) (lf 3293511)) (node (lf 12819226791) (lf 7315628109) (lf 110016824868412175078228012) (lf 12885426206))) (node (node (node (lf 7674566190327676371080) (lf 12885450816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953526441) (lf 1827015) (lf 2056371)) (node (node (lf 53330676293649) (lf 138553901154406) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705591) (lf 140202833862875) (lf 572024230804963390)) (node (lf 128105521225897) (lf 117111747289221) (lf 62129454243913) (lf 3178861)) (node (lf 62125695639569) (lf 6375989319) (lf 62129856897103) (lf 12080930868)))) (node (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (lf 8855234388183685070992) (lf 123709085573321) (lf 9372022478413690945710)) (node (node (lf 117110136348821) (lf 15435874371) (lf 117110136348821) (lf 117110136348821)) (lf 68723570860085) (lf 9224371956933029675162) (lf 16443416757)) (node (lf 1351717) (lf 106115691421873) (lf 9445746397716005126304) (lf 1157564759124345024)) (node (lf 3288703013) (lf 128106595147973) (lf 128108608430249) (lf 123154966773776))) (node (node (node (lf 40134926016521) (lf 139649252048936) (lf 40134926016521) (lf 40134926016521)) (lf 101716973740197) (lf 8265082710607389065360) (lf 132506789224625)) (node (node (lf 14631010459) (lf 15772221512) (lf 14631010459) (lf 14631010459)) (lf 139101174472891) (lf 139103322218715) (lf 17114833147)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 130307497681061) (lf 3195179)) (node (lf 8707709976289488437388) (lf 1695939) (lf 1958123) (lf 116558702215196))) (node (node (node (lf 112710479093893) (lf 548918) (lf 112710479093893) (lf 112710479093893)) (lf 31339772813353) (lf 4280059003001081724948) (lf 4501537042519412064306)) (node (node (lf 279240771163602958) (lf 131956428636256) (lf 279240771163602958) (lf 279240771163602958)) (lf 9298010295745849426076) (lf 8265136760400524181660) (lf 141304224522429)) (node (lf 126455112851618) (lf 55530505183301) (lf 131407277777095) (lf 3244363)) (node (lf 16040583343) (lf 14027432077) (lf 139104396091597) (lf 14227767326))) (node (node (node (lf 369322658980069395) (lf 123158187999296) (lf 369322658980069395) (lf 369322658980069395)) (lf 4094124083) (lf 794709) (lf 9224480056518695862450)) (node (node (lf 123705863938193) (lf 16912449643) (lf 123705863938193) (lf 123705863938193)) (lf 69823216672799) (lf 17114587355) (lf 9445881521099734106302)) (node (lf 8560081976655523119240) (lf 7822338331541218279556) (lf 57731273269289) (lf 3285391)) (node (lf 132503030849705) (lf 14966989007) (lf 69826438291535) (lf 12886237248)))) (node (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (lf 3959857203) (lf 123709085573265) (lf 508967238281003088)) (node (node (lf 1220745) (lf 1925315) (lf 1220745) (lf 1220745)) (lf 68723839311925) (lf 51133398294557) (lf 8523800679)) (node (lf 55528894308389) (lf 106115691389089) (lf 6913040483) (lf 3252619)) (node (lf 7315234853) (lf 936859236700815496) (lf 132506789159081) (lf 131951059927056))) (node (node (node (lf 11342520453) (lf 13087703092) (lf 11342520453) (lf 11342520453)) (lf 9002839869819446395028) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 51129237069845) (lf 123159530176596) (lf 51129237069845) (lf 51129237069845)) (lf 106115557138605) (lf 139103053766813) (lf 17114816699)) (node (lf 8412526040113757855906) (lf 9445602264933327044768) (lf 9003074085041039229092) (lf 3326251)) (node (lf 7449485359) (lf 1925339) (lf 68727060930661) (lf 15771861020))) (node (node (node (lf 17043571204103) (lf 15033172022) (lf 17043571204103) (lf 17043571204103)) (lf 3825655849) (lf 1098999269653364932) (lf 2007251)) (node (node (lf 35736342749213) (lf 15301697636) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956091) (lf 69825498701915) (lf 9445872513900345131196)) (node (lf 3837174995301750325284) (lf 97926090784102505085681668) (lf 9076843046387410583718) (lf 3178833)) (node (lf 35737416622097) (lf 15906611405) (lf 139104127590573) (lf 876574))) (node (node (node (lf 29139004465157) (lf 15772155968) (lf 29139004465157) (lf 29139004465157)) (lf 12685107355) (lf 6376104027) (lf 958517)) (node (node (lf 15101075617) (lf 138554572243056) (lf 15101075617) (lf 15101075617)) (lf 105565935583406) (lf 6510321745) (lf 9408965512754617893054)) (node (lf 10994736881380318609442) (lf 1630279) (lf 7047258185) (lf 3219847)) (node (lf 106114751766697) (lf 16040714439) (lf 140203907735783) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x37c482c2e30619 0x99c12e881c920f 0x11ec23b88ac9213 0x218c2b688689217) (w 0x8e43308242921b 0x1986049812f0473 0xbdc487c6ad0ddd 0xbf40c949118d42)) (q (w 0x104006491385f6 0x245e385851a922b 0x1b8e373865b0dc5 0x1b9e35384f908e5) (w 0x24662a886530499 0x151a48dc4e51221 0x1bb22a0c5410cba 0x19b437a45478bda))) (q (q (w 0x941bc46678cce 0x1b7422f84630ba2 0x2476223868f0d72 0x2ea060c0c10169) (w 0x247e06780d304fe 0x1182490c6510495 0x118a230c4690cbe 0x11a634786dd0cda)) (q (w 0x1b72491c21d0495 0x32492c68f0d6e 0x1ab43674927811a 0x24ae1b484649253) (w 0x1744423492d8132 0x207a497c84f10a2 0x1532498c26d04d6 0x1c1437049338a3e)))) (q (q (q (w 0x24423149358d6e 0x24e63bf8754926f 0x144249dc0ff0fb1 0x1adc370493d885e) (w 0xb0c3488934927f 0x250e38585149283 0x21e24a2c56d0c45 0x251e40f88730b3a)) (q (w 0x20724a4c5d10a79 0x8ca4a5c85504de 0xe2c2af494d84b2 0x254635686ea929f) (w 0x1bb24a9c36108bd 0x1adc36f49558d5a 0x24de34b893692af 0x4a409888e10325))) (q (q (w 0xb943774959821e 0x24fe381893e92b7 0x115a4aec569119d 0x1a64376495f8cfa) (w 0x258e094819292c3 0x25963d580910f6d 0x1ea24b3c1ff0325 0x25324b4c7af04de)) (q (w 0x11824a6c67f043a 0x8341a0496b86c2 0x25be217851a92db 0x8b24b8c2d90621) (w 0x206a116c2350c92 0x217211ac8270122 0x1b8a4b9c8390122 0x9bc40d49758ba2))))) (q (q (q (q (w 0x210a4bbc9311076 0x24446649798d1e 0x1a444bc497b90a6 0x25f634c86ee92f3) (w 0x1d6a4bfc6ab0ddd 0x5fc1d6873d0ed2 0x260e34786e09303 0x261634882c30dc1)) (q (w 0x1cfe0bf87270e7d 0xce24c3c44508c5 0x262616181291226 0x1b824c5c6530a61) (w 0x64a4c6c2cf0d22 0x22c421498f8d76 0x118a4b2c9650112 0xe8a4c8c4d10d1e))) (q (q (w 0x64a4c9c3a107a2 0x175c37149958346 0x20ea4ccc4d3132f 0x324cdc84501fe) (w 0x3fc43a499d869e 0x8340be499f917e 0x268e28f85309343 0x269607a80f310ed)) (q (w 0x5e24d3c0f50fb1 0x1bba4d4c10f0222 0x1ae424b49ab8d66 0x26be2638510935b) (w 0x1cf40bf49b18852 0x26ce2f686f28e7b 0xf024c6c4cb1319 0x146c1fe848907b2)))) (q (q (q (w 0x17b42a643fd8a32 0x2aa4dbc51f136b 0x324dcc0f30112 0x323e9c7c70fa6) (w 0x8340bd49bb8fe6 0xb241a049bd8b3e 0xaac36749bf81e6 0x8b24e1c4ab1383)) (q (w 0x16fc36949c5823e 0x2726267896a938f 0x1b3a4e5c0eb0a01 0xdcc23249cd8932) (w 0x2746171830a939f 0x274e35082e50491 0x150a4eac0870155 0x1b0433b49d786ce))) (q (q (w 0x276626784608d83 0x276e1d689390ee5 0x45c0af49dd8bf6 0x2786175831093bf) (w 0x1adc37a49e381ce 0x150c0d785e693cb 0xb340c949e78a7a 0x258c11f49e98576)) (q (w 0x27ae10e822e92c7 0x14f24f6c64f0a5d 0xa3418749ef8bba 0x27c610e8248861f) (w 0x64a4f9c6a104aa 0x1c9215ec2bd05a2 0x47c0af42d18e4e 0x1c9e35686ca8e4b)))))) (q (q (q (q (q (w 0x19da4f9c2e513e5 0xd6443949f58d72 0x16fc43449f790f2 0x176c1e049f990c2) (w 0xd3c321863d07ea 0x190c0d4863a93f7 0x27fe0f6831093fb 0x280631d89fd0bd1)) (q (w 0x1b32501c6bf0325 0x18743664a058b8e 0x28262de86ca940f 0x1c7638f871d000d) (w 0xce238fc6830d9d 0x18ea505c1cf038e 0x16fc45c4a0d886e 0x11243604a0f9162))) (q (q (w 0x284639f87788d83 0x64a509c3cd0d95 0x19441184a1582a6 0x1ce639c817e942f) (w 0x14b250cc6530491 0x1d5c1d64a1b8c9e 0x287615981928eaf 0x287e16582b90325)) (q (w 0x16ec337828112c5 0x28862f0853e92c7 0x1e4a511c1ab0479 0x902512c40d0826) (w 0x177c29f4a278436 0x28ae32886ee9453 0x150a501c5bb1405 0x1adc37b49df93be)))) (q (q (q (w 0x93c3268246945b 0x93e10e824c848f 0x28be03c849908c5 0x150a518c01d0019) (w 0xbdc3f14a3386e6 0x28de013800c946b 0x1a0451cc5bf0d95 0x28f632886ce9477)) (q (w 0xdcc2304a3f8462 0x290e01c806e9483 0x118a4adc6a112b5 0x2041184a4589a2) (w 0x292634282ab148f 0x1b32525c4990d95 0x1d9a526c5c70552 0x290a49cc3ad1272))) (q (q (w 0x9fc1694a43809e 0x293e02580aa85a7 0x1eba528c1eb0625 0xafc50e4a538556) (w 0x271e34089c6943b 0x144a52ac35508c1 0x11142324a5787ea 0x296e06d830c94b3)) (q (w 0x297615584af0e3d 0x297e11986530a5d 0x298632183d50c79 0x2872531c1d100c9) (w 0x299619f833b03f2 0x14ee36f853b0475 0x1b7c19d85df1225 0x244a533c6b70586))))) (q (q (q (q (w 0x29a619d8341040a 0x1b7c33781a30475 0x17b43754a6b8352 0xe8421785a294db) (w 0x148c2af4a6f873e 0x29ce278847294e3 0x29d622484ed08e5 0x29de1a081a30471)) (q (w 0x29e616188f91439 0xad615a82c50325 0x1b3a53dc51f0a9d 0x1a0c53ec6ad095e) (w 0x8940a0823a94ff 0x45c11c4a81830a 0x2a1626d85109507 0x2a1e2fb85f91301))) (q (q (w 0x29ea544c4990a21 0x6c11f4a8b8bda 0xcfa546c08d0156 0x193c2a64a8f83f6) (w 0x131c211851a9523 0x107427885189527 0x13b425c8514952b 0x2a6602089d4952f)) (q (w 0x1b3254dc2ab14f9 0x12642304a9d8b7e 0x2a860448238953f 0x1532551c1c7067d) (w 0x19e44944aa58bd6 0x1182554c499154f 0x28de11f8aa9146e 0x14c2555c699121d)))) (q (q (q (w 0x6c11c4aad86aa 0x15d44594aaf8032 0x28c42324ab18b16 0x73c0aa4a318cea) (w 0x2ad62e886de9567 0x2ade46485ed1185 0x230a4d9c6991365 0x97c4334ab994fe)) (q (w 0x26560e489949577 0xafc1a081a30485 0x90c1128994957b 0x1192121c341047a) (w 0x249c1214abf8122 0x3fc38882c30676 0x2b062f68950924f 0x97c42c892710d5))) (q (q (w 0x21aa493cabb04a6 0x2abc0064ac384be 0x2b1e26d8512958b 0x2b261608ac51371) (w 0x3fc055808d1375 0x2a340a04acb90b2 0x1a5c566ca31047e 0xafc3d68a7f10ba)) (q (w 0x27c42c828d0582 0x2b1642c8ac4959f 0x29fc42e8a31146d 0xb0456787ad0d2a) (w 0x216404f8ac5051a 0x1c2c12f886d1596 0x28de07f825302b6 0x158c562c66b0ded))))))) (q (q (q (q (q (q (w 0x19cc11d4acf8d4a 0x19cc11f4ad18cba 0x1aa42b14ad38cba 0x1a5c2228abe95ab) (w 0x146c24484da95af 0x18c62e986310a32 0xf7c56cc3d50a35 0x150c51886310bce)) (q (w 0x745468ad30a8a 0x1a318c6950036 0x1aa42af42d185a2 0x216a518c5230b1a) (w 0x216448a8adb88f2 0x1a5c55e8acc922b 0x56c48a885d12e6 0x2b2c42c80ff0452))) (q (q (w 0x2b2431889ba922b 0x216436180ff157a 0x27c48a86951596 0x104431246319596) (w 0x28dc12f8630922b 0x2b0a318cabb04a6 0x18c631889270d22 0x249e2c3858111c5)) (q (w 0x8fa4ddc18b05a9 0x8fa51bc6950276 0x17b43104a239446 0x2a0e1468a82957b) (w 0x2b0e16c85eb0dfd 0x2b260f681eb0f3d 0x2152565c2a514fd 0x24a2566c26704be)))) (q (q (q (w 0x18c45664add854a 0x2b7e00f80d28c63 0x1bda570c51f0aa1 0x7bc4644ae39406) (w 0x164c1d14ae58f2a 0x97c3f94ae7885e 0x130c23146318c62 0x2bae26e851495d3)) (q (w 0x2bb616382b70325 0x2bbe0c0818b05ad 0x2a6a578c5230ab1 0x17ac2b14a9b8d0a) (w 0x2bd600e846495e7 0x1e363c681ef1101 0x2bde132825f1071 0xa9452846318c62))) (q (q (w 0x29463f287a50f06 0x2be643582a50f59 0x1bf437c86071405 0x23bc15287bc95f7) (w 0x2bfe15287b495fb 0xb6437c4b019176 0x2c0e32886ab0496 0x2c162c585871171)) (q (w 0x2c1e15f82070681 0x2c2636e866b0a89 0x90c33785b50dbd 0x90e161833b047a) (w 0x1bee37d86630df9 0x1bf600f81ad0281 0x1bf2559c1111565 0x4440ab46fd821e))))) (q (q (q (q (w 0x2c2e089822682af 0x184230bc5b70c2d 0x16dc30946118b6e 0xd3e1a7838e8c27) (w 0xdd21c7c3530a49 0xd341be4375869a 0xdde1a6837686fb 0xdea1bcc34d06f1)) (q (w 0x4440aa437b869a 0x566088815882ab 0x1792292c5b70c29 0x16d42f345e58b6a) (w 0x17a62da85e88bcf 0x4f20a0c10f0281 0x43c09f413d821e 0x89e1438226827f))) (q (q (w 0x173a30ac10f1329 0x16b42e645cf8b5a 0x54608481508b9b 0xe0a221c3490885) (w 0xd1c1c24383868e 0x4960838124870b 0xd7a2fec5af0bf9 0x16bc2fd435f868a)) (q (w 0x14862d885208bf7 0x26e2083c107024d 0x1a4c4eb412784d6 0x26e63468a28932b) (w 0x28ca4ebc0f11485 0x1a5c55f4a298d26 0x290e34f85469467 0x29aa55fc68d1611)))) (q (q (q (w 0xd341fe4a6b859a 0x27ee0c389fa87fb 0x2a024b1c65b12c5 0x159c5454a81831e) (w 0x24761de891c9517 0x1bba4e2c2611389 0x16bc5434b098d42 0x2c0e3258b02950f)) (q (w 0x299a4c4c10f1311 0x99c5284a678d1a 0x1c8e391800694a3 0x5fa003c721000d) (w 0x1cdc0bf47218e6a 0x5fe39d817e8e6b 0xeb239bc7530759 0x1d641d6473b8eaa))) (q (q (w 0x1d563ad83ac8ea7 0x110a1d6c75d0759 0x1db429044438ec6 0x1c863be87208a43) (w 0x1cb239bc77d0e6d 0x1dfc39a472d8efe 0x1cee3bf873a8e6b 0x1cca397c77b0e5d)) (q (w 0x1dec3a647338ef6 0x1e3bb80068e9b 0x1d4a0bfc77702fd 0x1da439547538eee) (w 0x1d263b487488e57 0x1c8a3a7c7690e9d 0x1da43aa47238ed2 0x1d6644f800c8eab)))))) (q (q (q (q (q (w 0x321dbc3b70019 0xd34006435186a2 0x1d6e3fd800c869b 0x321a1c3430019) (w 0xec4006435386a6 0xef61de800c8763 0x323aec8230019 0x22240064763912a)) (q (w 0x1db6446800c8ed3 0x323bbc8710019 0x22ac006477b914e 0x1dfe451800c8efb) (w 0x323fdc8590019 0x224400648239132 0x20fe41f800c90b3 0x323c8c7910019))) (q (q (w 0x1ffc1e0400d8f66 0x2e00583c08f67 0x1d621e0c8130f65 0x4541c747599026) (w 0x89e0898226871f 0xd0a082c1050eb5 0x4541a943438ffa 0x436086852086a7)) (q (w 0x1d8a290c7eb0eb9 0x200c3b4475b901a 0x1d8e403876c8ebb 0x1dea3b4c7f70eed) (w 0x20643be476d902e 0x1dee40a877e8eef 0x208a3bec7f30ff5 0x202c42c477f901e)))) (q (q (q (w 0x1fee3f7883e8f67 0x323c2c7850f21 0x1a44535400d8f4e 0x1ffe34f8a8a8f23) (w 0x2622411c3b31239 0x1c14533483f84d2 0x21c608f8a5e90b3 0x1814444c00b06a1)) (q (w 0x16f42a2488d8cce 0x119424c86710da6 0x14d2448c69308c2 0x262c1174895823e) (w 0x13d44444899823e 0x111c2da85d7111a 0x1a3c261846308d2 0xa7414f87c288d3))) (q (q (w 0x162c2c088b09113 0x22663448898911b 0x10bc44fc36b0749 0xa7418948a38b32) (w 0x22ae3428a9c914f 0x2a7248ec2e30495 0x10a431d49898d02 0x6cc370498b8ba6)) (q (w 0x8f2533c5e514bf 0x19bc35f8a2305aa 0x29ae10e82309447 0xbac1864a8b84b2) (w 0x229a586c263153b 0x23c29048a784c6 0x7c42df8914961f 0x10bc2cf83a29623))))) (q (q (q (q (w 0x2c3614e8b0c9627 0x2c5612e82631071 0x2c5e2ca85ff0c79 0x279437c81d705fd) (w 0x17b44244b198d6e 0xb8c4364b1b909e 0x87448e4b1d85d6 0x2c860f88310963f)) (q (w 0x8fa591c25d120d 0x15e44234b25825e 0x15fc4734b27909e 0x15fc3ea4b29917a) (w 0x16144584b2b8fb6 0x15fc42d4b2d8af2 0x15fc4564b2f90c2 0x196c5114b319182))) (q (q (w 0x23042bc88c89447 0x15a42bc88ec9667 0xa7c15287aa966b 0x299e53386dc966f) (w 0x2ce633c867b11c9 0x13d459dc41d0a21 0x1f54171885a967b 0x19ec33f8846967f)) (q (w 0x117c1ed8a669683 0x21042bf88469687 0x23942bf88ba968b 0x2d261528906968f) (w 0x8ba48ac5851229 0xcfa5a5c11f0d12 0x19445a54b4d85fa 0x86c12548ab9156)))) (q (q (q (w 0x7240ea806c969f 0x894011823a96a3 0x7240c98a819502 0x90c1a0833b0f22) (w 0x1d1e3a3835e96a7 0x1a04297864f0d95 0xf7c0d785e496ab 0x1b840d4898e96af)) (q (w 0x1adc37c498f8dc6 0xb0c3488b5296b3 0x894540823c96a7 0x8140fc81929503) (w 0x17b40a5854e96b7 0x137c4d54b5d8a3e 0x2d7e0a58a7a9357 0xc4a5b0c3d906f9))) (q (q (w 0x16bc3104b6383da 0xe2c2b14b658b5a 0x1d543b885ce96cf 0x2da63538b588b9f) (w 0x15325b5c3df0bc9 0x1aec3704b6d8d36 0xac40bf874496df 0xac6150831282ff)) (q (w 0x1bca3a2c14b0aa1 0x2d725b8c2f709ca 0x25c2314b5d8d42 0x2dd61ef86e096e7) (w 0x254a5bbc3870dcd 0x2c3b44b79899a 0x2df60a4824c96f7 0x2dfe47e800b0eed)))))))) (q (q (q (q (q (q (q (w 0xf6027803d00e5 0x1bba5c0c70516b1 0xe2c3de4b8385e2 0x17b430f4b858f6a) (w 0x2e2633d8534970f 0x22945c5c5bf0a59 0x2e361a2834b1126 0x16b42d986cd11ed)) (q (w 0x2e463568988971f 0xde2157c743055d 0x1b2a3a1c3dd0042 0x1ac43674b938b66) (w 0x1bfa5cbc299172b 0x1a5c4964b998d4e 0x6f40df86ec925b 0x2e7638289569737))) (q (q (w 0x2e7e37685eb0c81 0x7ce0f987210e81 0x11ca3a0c7370ebd 0x27923afc6a90716) (w 0x6ec1234ba18e02 0x6f41244ba3837a 0x2e4e2d68b92837b 0x2e525d2c1990da5)) (q (w 0x6ec53d4b958526 0x147c2974ba7837e 0x2eae16c82489753 0x14b25d6c5ff0c85) (w 0x1ad44be4baf8a3e 0x17fc37d4bb185be 0x2ed61c585589767 0x119a5dbc5ff0b26)))) (q (q (q (w 0x1a6c5704bb9888a 0x2eee146830c95c3 0xc325dec1990d99 0x14a432b4bbf85be) (w 0x286c36645298d8a 0x2f06013834c8d8b 0x2f0e14982dd0619 0x2e925e2c00b0eb5)) (q (w 0x17fc38d4ba58336 0x29ea5e3c6f90dfe 0x13945554bc98d36 0x2f3608b81649797) (w 0x29e6161881714f1 0x2f3e35385ff0ac1 0x2dea5e0c10f1781 0xa941894b7b90fe))) (q (q (w 0x2f4e173831097a3 0x13625eac6b50dd9 0x27925ebc46507b2 0x17644ab4bd98c0a) (w 0x2f7634882cd17b7 0x1d563aa87710b99 0x1b3a3b8c7790bf5 0xa4c5df4bdf8d5e)) (q (w 0x2f861748310977f 0x118a5f1c69d16bd 0x19ac37f4be58cea 0x2f3c2ac8ab317cf) (w 0x2fa61c586a90bfe 0x1bc6379864b0de1 0x1bce125865112b5 0x2fae384891315f5))))) (q (q (q (q (w 0x81c0fd891315c5 0x164c5f44ae38e12 0x2d7c1f8855097d3 0x52c351851f0ad6) (w 0x164c2ff8a6087e3 0x2d7e38485ff15c6 0xe8a3afc4450ebd 0x2fbe2c98bed8716)) (q (w 0x118c23283d906f1 0x2fce35d86de97e3 0x64c4f485d90dbd 0xf64005837897eb) (w 0x1d5a5fbc46308ca 0x1bb226fc4e109be 0x1a8c3a24bf98d42 0x81c0fd819297f7))) (q (q (w 0x44c087823a97fb 0x2f765ee891297ff 0x8e2600c66f047d 0x1a843794c038582) (w 0x3016222892c8de7 0xe82603c2a30625 0xf02604c99306fa 0xd4c4ce811313ea)) (q (w 0x1bce17286f29817 0x157c2ac81d302a9 0xe8c4c9843a981b 0xe3e2dc838e981f) (w 0x30461d1801d0739 0xc42609c37d0739 0x52c0af4c1585c6 0x30660eb8612982f)))) (q (q (q (w 0x280260dcb6913ca 0x13344924a018c0a 0xfe42924c1d8bae 0x308617f86fe983f) (w 0xc420efc1df17a5 0x42c1264ba39746 0x28442fe41098212 0x2e9c188410b829a)) (q (w 0xd5c2e4852c9423 0x1cbc09243578d02 0x2f4e0168382974f 0x1a8c170814d0491) (w 0x30960a7824c9847 0xfa61f683e90a99 0xe061c0814f0aa1 0x1562613c4f708e5))) (q (q (w 0x2eda614c5ff0b26 0x1a8c1c04bb78d4e 0x30ae14f86cc8703 0x155c616c3ff069d) (w 0x5061b38140985f 0x20a2618c477104d 0xb941864c3388ee 0x30de044823c986b)) (q (w 0x2b0261cc4170a31 0x2340554ac18d3e 0x148461ec0411877 0xafc53b4c3f9036) (w 0x90a53bc70b1226 0x1482121c7110d22 0x94c61f4c418082 0x310e12c881c987f)))))) (q (q (q (q (q (w 0x13744be4c3f987e 0x311e38686dc988b 0x312607f8909103d 0x174436e4c3f987e) (w 0x313623c88249897 0x16fc3624c4f987e 0x1b1634086c498a3 0x31561ac8c538b7e)) (q (w 0x94c0558c430469 0x30fc41284791892 0x1a942ff8ae2846b 0x30fe13f80b895c7) (w 0x14824e6c28d1399 0x96440d8ad7003a 0x313c4138235103a 0x2bce57986f0846b))) (q (q (w 0x3126344829f18a1 0x20ca627c5bd0a59 0x2e72628c82b0af2 0x181c57683390c56) (w 0x8d4619462b945a 0x1c145164c57904e 0x316e01c80aa98b3 0x104c3124c5d810e)) (q (w 0x2c1c489833a98bf 0x318e0a68a7a98c3 0x319641285731059 0x8e2633c47b1049) (w 0x7401380ab065e 0x8d423d882898d3 0x315c4968520846b 0x8d44128c431036)))) (q (q (q (w 0x5061b48140846b 0x8d662b84450469 0x1bba621c56d1579 0x1a5c11e4c6b8d6a) (w 0x31be1468aa698db 0x4de2ea81370a7d 0x1482638c5851065 0x148c29f4c73810e)) (q (w 0x31de04c852098eb 0x24d2315cbdd0c55 0x29b25eec2c909a2 0x1a045c54a6d8d3e) (w 0x31e61b3845e9717 0x14ba63dc42f0c89 0xc4a63ec51f0ace 0x25825d2c2a3174a))) (q (q (w 0x10bc28c49618d5a 0x224c2bc8b8c98ff 0x25b6134896c9903 0xd0419d82830c29) (w 0x22a435688a49907 0x14543858711190b 0x87434e824a990f 0x322e29186769913)) (q (w 0x195a646c2e51151 0x942314c8f8d5a 0x2f0411c4c9188be 0x281e50386ec9927) (w 0xd2464ac21d0cad 0x32663568c978696 0x118c64dc08f0685 0x327e23b888b193b))))) (q (q (q (q (w 0x327a650c4771115 0xd0a651c48f0926 0x1a3c6504ca5811a 0x328e4528ca3194f) (w 0x195c38486ad1151 0xd2c1a48c811142 0x222c34986790d86 0x32a634e821d08ee)) (q (w 0x20f4655c6971941 0x15a42a64ca99952 0x1bd42f585ff112e 0x228432b86ad1152) (w 0xd2c1a483471902 0x1a4c44986790d86 0x20f410e84771116 0x1a7432c8ca91956))) (q (q (w 0x12442478ca3193e 0xd0a640c4950926 0x20f264fc26b187a 0x221c64f8c95992a) (w 0x1a741a5834908f2 0x222c49b8c94993f 0x1c444528679193e 0xd2c1a48515190e)) (q (w 0x223c643c0ff0d3a 0x123c24884931902 0xaac5454c8190ae 0x2541b48460992b) (w 0x3236646830c993f 0x32a618682e30fa1 0x1c34370828d04ba 0x14b2655c48f092a)))) (q (q (q (w 0xd2c1a2867b0af2 0x20f40468240995b 0x1ec41a1829d0266 0x2d2657c2870166) (w 0x21c0694cb1817a 0x3dc1a18cb3809e 0x11e44434cb5891e 0x1ec265cc88b196f)) (q (w 0x20846578cb51962 0x2c84188878f03da 0x24fc45482e5061a 0x32ac450825d091e) (w 0x24fe4528ca3111e 0x224c49f828d1951 0x32ac45085bd195a 0x9744528ca3111e))) (q (q (w 0xa343818c8c927f 0x125449f86e50dba 0x328c447825d091e 0x124c64e4495914a) (w 0x38c3e8493f891e 0x11e449f888a991b 0x12442898431110e 0x10d428b4ca9891e)) (q (w 0x3234654878e9957 0x328c447849501b6 0x328e48e87d0892b 0x32be10e825d0d3a) (w 0x20f2658c42f110d 0x229424a8691195e 0x1256640886f10ae 0x22a265ac5bf1959))))))) (q (q (q (q (q (q (w 0xd242888707191e 0x328a65dc21d0696 0x32f634e8ca3843a 0x32044378caf10ad) (w 0x32fe1528b22995f 0x1f4407a8cc18f62 0x221c21785131987 0x222c65a88a108f2)) (q (w 0x20f434a86971126 0x215c2478491195e 0x32be640886f092a 0x2c82660ccc10fa1) (w 0x10bc3c788a1191a 0x330407a85131952 0x24fc4458479110e 0xb8c12e848f0922))) (q (q (w 0x21bc24a88570fa2 0x20f224accaf1902 0x123c2498937197a 0x223c23b888b04ba) (w 0x215c640886f092a 0x12561c485588927 0x14c249fc6a50c16 0x20844498c818b02)) (q (w 0x90413681170276 0xd0c05c8287047a 0x8e2143c34b068a 0x1bd2646c26d0262) (w 0x2a654c6a50bfe 0xd0c05b836913b2 0xa7c59149d9913a 0x11145bb89d8995f)))) (q (q (q (w 0x24b41a149d99936 0x19e43568c97107a 0x276445484450d3a 0x32f61b4834293b3) (w 0x22943478cc588ca 0x221c64d844513b2 0x223c23b847b1116 0x20f24ecc49310ae)) (q (w 0x1a7422289371946 0x13c452b4ca384ba 0x331e02b891e94af 0x22741a180b70016) (w 0x332e07a80b69993 0x144a651cca31971 0x3322666c4f1082e 0x33341a180b7010e))) (q (q (w 0x33463548bb4999f 0x328a669c0e313c1 0x21bc4ec8ccb199e 0x1bea651c8570926) (w 0x1462667c60509ea 0xd0a66ac4f31996 0x336620e8cd78016 0x335266dc89d07a6)) (q (w 0x30fc1434cd58e0e 0x1ec433c8adc850f 0x126426184c5114a 0x328c66d8cd51152) (w 0x30fe437849313b2 0x874040829d0461 0x337e33e8cdd84ba 0xa1c3488acb1149))))) (q (q (q (q (w 0x19f43d88cdf107a 0x2b9c2fc8896850f 0x1ca41c380410e42 0x11e404282a3110e) (w 0x257c5ca86cf0dda 0x229400586ad192e 0xa1c05e84cb0992 0x1fe41a4889d0686)) (q (w 0xd1400280031136 0x22a4172869d0932 0x222c33e8cdb19aa 0x21bc4ec8ca3187e) (w 0xe7a001c49310ae 0xe1c449800586d6 0x22940058cb5082e 0x10405b84cb0992))) (q (q (w 0x21644e8479110e 0x9c405542878686 0x151400d81330276 0x61423285e70ce2) (w 0xd0c66580b906e6 0x32d444986930926 0x130c26084c5114a 0x276465182871116)) (q (w 0xe00188a10926 0x19f445284c31115 0x337c41e42878cf2 0xd0c3d8888b011a) (w 0x328c00180c51936 0x257a001c85710de 0x12641a2834900f2 0xd24040895e818b)))) (q (q (q (w 0x2aa394c499068a 0x1ca441e826b155e 0x3fc3d880b904fe 0x1c4c04288a08e53) (w 0x221c27884170a32 0x132400580ff08f2 0x31444e83430e52 0xb0405c40859116)) (q (w 0x11dc44740b984fe 0x2164458085018b 0x224c410867b1901 0x8e408b813b025e) (w 0xd2c1a283430172 0x2da05cc26b1936 0x11ec447472981e6 0x10444380b7098a))) (q (q (w 0x326c1a187290156 0x27662498003010a 0xd2c1a2811f1901 0xdcc1a14c3f8cfe) (w 0x326c34984651903 0x224a64bc085088a 0x2e441e8c97187e 0x9bc4108493010a)) (q (w 0x1b8a042c00313b2 0x1ca405549d98592 0x1a3c2798c84992f 0x223c2228463190e) (w 0x221a642cc9b08f6 0x87432b8c85197a 0x326c23080b9107a 0x321634e834b0692)))))) (q (q (q (q (q (w 0x321e137804b192d 0xd0c39480410155 0x222c07f80c48e53 0x1ca63948cb6992f) (w 0xe34454860b0ac5 0x1aa43e88cc905ee 0x50c0a588970a46 0x326e34e824b049a)) (q (w 0x1d161a583470e89 0x87461f8c9b1125 0x9ac137883d1042 0x321464b888b0e52) (w 0xc42b8493010a 0xd0c04380b6810b 0x221a042c493010a 0x10a466c4729990e))) (q (q (w 0x320e6418238990b 0x2e444584790e51 0x8d412c883d194a 0x124c42b808504be) (w 0x2e441e40858006 0x21433e867f1116 0x1192001c4930006 0xe2c1d0408586ce)) (q (w 0x1a3c26886e48173 0x1ca66088c128927 0x1a3435b82c70dbd 0x1aac32b4c138bbe) (w 0x325e1558230990f 0x22a264dc68f15d1 0x1aac35b86570d42 0x1462651c34b0692)))) (q (q (q (w 0xf642324cc9883e 0x2f5c2314ccb88c6 0x3356107807297af 0x1d1266cc38d0dcd) (w 0xc4266dc6a30aee 0x22746424ce183d6 0xa2414186f8990b 0x256e356895a8513)) (q (w 0xf6c2f24ce39152 0xb8c073831099cb 0x33a6201852499cf 0x1452675c5d10a7d) (w 0x306437c4ced81ea 0x9541184cef8dea 0x212678c21d0d0a 0x1a3c5bc40858d26))) (q (q (w 0x2482679c44516f3 0x50c1234cf58d3a 0x1a3c0458a4499ef 0x221a67cc445148b) (w 0x15448f4cfb88f6 0x33fe14e8a8a99fb 0x1b8a625c68d1895 0x3fc28a4ad995b2)) (q (w 0x19fc67f4d018e22 0x336c4104cff80f2 0x325664a87b099b7 0x1e4048808b107a) (w 0x341621185129a07 0x21ba683c5ed12c1 0x330e42b80ff1986 0x27a463d81cd0c75))))) (q (q (q (q (w 0x229438689750ba2 0x22743fe842f1986 0x111449b4cb7996e 0x32dc684c88b1987) (w 0x342e2228c78996f 0x1c1c4378ce31149 0x146c26e87130e1a 0x1ae46424ce38a26)) (q (w 0x1c342e886dd0a36 0x14542768c849a1b 0x11e46844d0f8a36 0x144c26e895a9a23) (w 0x22a46888887085e 0x343c389870710de 0x215c65b8d0d114a 0x336c4434cb78d2a))) (q (q (w 0x16342cc859b112e 0x208265bc857196e 0x167c66dc8970e8a 0x1d12686c69d0b26) (w 0x2b142ad4d0f8d3a 0x190c10981c70392 0x1c1c35285ff13fa 0x1e3c0f589e11152)) (q (w 0x3fc07e87d110de 0x338c562c82101b6 0x208412f8d0f112e 0x221c2178bee99c7) (w 0x7dc0ac4d139a22 0x34565e0817d02f2 0x9b402583a51a26 0x10bc42b8d0d19c6)))) (q (q (q (w 0x344a671cd11110e 0x160444b88210096 0x34444438ce30ad2 0x144265bccb71126) (w 0x3fc4374ce389e6 0x343c4104d0d84ba 0x3a41894d0f912e 0x2fce2e88bf29a27)) (q (w 0xec266bc89d19ad 0x11e4443826b187a 0x345e3fe84c11116 0x32c268cca9519ad) (w 0x1224445851908f2 0x345c658cd19096a 0x345e07f8713196e 0x2b1268cc1c90c81))) (q (q (w 0xe342394ac58b26 0x12d422286a919ae 0x2b1444384791116 0x142c2838745112e) (w 0x20842c0825f0d3a 0x29c11c45079126 0xe34443807915ce 0x222c66b847908ae)) (q (w 0x225c3d884c50972 0x1d1414682a5022e 0x22a435686cf0a62 0x32c43868707114a) (w 0xd2c1a283490a0e 0x160414384990d3a 0x2292143c8931042 0x131c26484579982))))))))) (q (q (q (q (q (q (q (q (w 0x215c68b886f050e 0x30f45b04287996e 0x141e025826d074a 0x12c048826d0155) (w 0x141e217859f0a0e 0x1304055803f06f1 0x222c048826d15ae 0x141e283888708f2)) (q (w 0x9b41d28bef1a29 0x32dc283850b0096 0x21ba3a2c2870b3e 0x3fc07a84c308ae) (w 0x1d1444384791116 0x32dc42b82870a0e 0x222c6408ad6850f 0x1041a8445788f2))) (q (q (w 0x1d1602088a28a0f 0xa1c22b88870686 0x163c2ce8d0e850f 0x6d42f348a38aca) (w 0x163c2ce8cda958b 0x2b142a08ae78aca 0x228c1d24b618d3a 0x228c42b4c81882e)) (q (w 0x19ac25b84969147 0x4ec014854316c2 0x11242768343011a 0x320466b86950006) (w 0x228e4518857050e 0x228c2118ae70749 0xd0a451c8570d3a 0xd0a451c8a306d6)))) (q (q (q (w 0x228e4518ae78082 0x22925b0c5230a85 0x22842228ae9196a 0x26b2640c6971126) (w 0x2446404cb189da 0x293a640c2871146 0x94c12f8c571a1a 0x88406f817e98af)) (q (w 0x92c1858311028a 0x226c3fc82e3048e 0x21bc41081ed0fa2 0x1a74055826b04da) (w 0xb8c5904cb78452 0x3f43e8886f0f1e 0x32da3c7c0db01fe 0x32d465685c315ce))) (q (q (w 0x215c62b878f10ae 0x228c44982871142 0x32e43c7cca51902 0x2b9e2618d109147) (w 0x229465a84571125 0x1e3c44388a315ce 0x2ad2143c2871142 0x13c466b44578d1a)) (q (w 0xb94185478f89da 0x2ad63478bdc9147 0x2b9e27786bd092d 0x2f761fb83f90df5) (w 0x11641b9899d0dcd 0x1ab408b88a91122 0x2a2c03c8657045e 0x8741a583490ffa))))) (q (q (q (q (w 0x130425a8cd70cfe 0x224c26287b10556 0x130c4528259196a 0xd2464744598d3a) (w 0x2c8c43748918696 0x13d428c80ff0fa2 0x228444888a90e0e 0x335c3d882ab08b2)) (q (w 0x12d426284c1114a 0x19fc10e869d0986 0x1ec466f886e98af 0x2292640c0f501fe) (w 0x1c1c38688a91932 0x229452487b0991f 0x2e3264cc4c70992 0x22842b2839f06d6))) (q (q (w 0xd0c6478c110082 0x335c27883870a32 0x229452487b10972 0x11e4443867f0d3a) (w 0x315c4458c991902 0x14625c6c21d04b2 0x337c278886f0e22 0x132c25b87b119ae)) (q (w 0x222c6408c99171a 0x2e3612c821d18ae 0x335c23c8417110d 0xf4c26184b71116) (w 0x105c25c8cd698af 0x11e452488870f62 0x292662b88a507a6 0x12d464284591141)))) (q (q (q (w 0x8745c68a491116 0x196464e445984b2 0xfdc1fa844508e6 0x2e3614e8b229493) (w 0x3fc3d8886f0fa2 0x2924289883d01ea 0x1ec6278883d08b2 0x2a2c1468ca30dc9)) (q (w 0x1e41ed867f043a 0x1a3c524cae908be 0x22a466b8911114a 0x111427984ed0fa2) (w 0x1ec441e845909ba 0x1b723e8c857050e 0xf441ea845f0cda 0x111c4d64ae98d1e))) (q (q (w 0x321c24b4c5799ae 0xd2c1a48447190b 0x10a465d4c878cfe 0x19fc34e8cb51142) (w 0x1e40458c94991f 0x224c1b68461192b 0x1f446438cd7191e 0x87433f84590f62)) (q (w 0x215c34e8287107a 0x11145244c878006 0x229462b868f08b2 0xc3d887d1190e) (w 0x215c143883d08b2 0x1f4617b824a8f63 0xd2c1a484491909 0x19fc10e869d0006)))))) (q (q (q (q (q (w 0x215c143883d08b2 0x335c6408ccc9493 0xa1c41e84591492 0x222c23c888710ae) (w 0xe7a3c7c78f0f62 0xd0c1b28a498082 0xe2c2b04c5788de 0x108c62b4c858d52)) (q (w 0x222c23c88870f1e 0x32042894c578f62 0x221c3c7842318ae 0x11643d8888b08f2) (w 0xa1e42b8287107a 0x92a22cc2a31409 0x6cc2f3478f85ca 0x28160f686228f63))) (q (q (w 0x115a62bc29f045d 0xe72640c6b7059e 0xe1c20c859906ce 0x323e08b8540990f) (w 0xeda2d2c15b0b49 0x11146628c99811e 0x133466b847b110e 0x223c3fe868f0976)) (q (w 0x33144434c9d850e 0xa1c447844508f6 0x19e46818856994b 0x42a656cc9d114a) (w 0x1ac4570854d0242 0x15a444886570a62 0x1fe41a483ab068e 0x19e41a583451136)))) (q (q (q (w 0x215c10e869d196a 0x225c2c980b88217 0x22841a180410216 0x1a5c22d8cb5107a) (w 0x32b40428ca51126 0x223c23d8887088a 0x42e64e88a5050e 0x11ca1d5c08f139d)) (q (w 0xee4244845b869e 0x2dda3fccccb09b2 0x42c6504891888a 0x342085c287111e) (w 0x31244dc0f30112 0x3160858d09050e 0x273e0858cbd08c1 0x11dc44586791929))) (q (q (w 0x229442b80c5107a 0x222c4e78287111e 0x33ec143888f08ee 0x14b2062c287111e) (w 0x273e1a583450ad2 0x21bc27b89d31151 0x11240a1826f092e 0x18cc66b856102fa)) (q (w 0xe2c5f784190c52 0x228444385d70096 0x15942bc857f0d52 0x1aac4108897022e) (w 0x30fc4e785330a5a 0xd2c1a283490cae 0x314085869d0006 0x215c12c821d0cf6))))) (q (q (q (q (w 0x39c18640038b7a 0xd263478986868b 0x2a2c03c84771116 0x314143888f051a) (w 0x1b92299c8570216 0x328c0858533194e 0x31410e8287111e 0xe33d800310ae)) (q (w 0x3284299c091130d 0x224c001883d0d22 0x3140858287111e 0x221c685888a8007) (w 0xa1c447847b08ee 0x314001868d0216 0x31621783a48007 0xc4a085c29d0619))) (q (q (w 0x145a143c1ed01be 0x26d2319c4dd0812 0x25d21a3c34b068e 0x1c0436e48578e1a) (w 0x22a634686b70ba2 0x2a724c3c04b0749 0x1a3c22f49b5853a 0x1a5c11f49cf8986)) (q (w 0x9f43714c3f8122 0x2c3606f8b0c992b 0x2f6264ec4f30de9 0x6b409e4bd989ea) (w 0x328614f830c835b 0x1c1c1d7841d1401 0x231c00587629403 0x329604687629947)))) (q (q (q (w 0x1492653c0870ec5 0x89411d4cad839a 0x7d44b34cb58262 0x9422e837c92cf) (w 0x32e63528558996f 0x4f265dc6a90ab5 0x39c3c14cbd804e 0x11246584cc181de)) (q (w 0x16144764cb1896e 0x9f40c94cc58ae6 0x335e37086dd0366 0x336e47a800b0ef5) (w 0x5ca67dc4cf097a 0x342a681c0230032 0x11246134d098d26 0x1ab44e14c278d4e))) (q (q (w 0x23b41c58a709387 0x159458289270aea 0x254e260895294e3 0xaa4117819f0da5) (w 0x343601f81049a17 0x2c92687c7730bf5 0xc32592c6970132 0x34561528d1181be)) (q (w 0x41268bc0df1539 0x16fc5aa4d1b811a 0x347e22280849a3b 0x348621a80fd00e1) (w 0x3032691c523176d 0x130c2994d258d52 0x19d411f45338d22 0x131c2f286de9a4f))))))) (q (q (q (q (q (q (w 0x42634e81089a53 0x2c2617b8cf51611 0x20144008c050209 0x942082c47708f6) (w 0x148c5da425185ee 0x20161728a429003 0xdda082c1051011 0x3fc19f480987b6)) (q (w 0x1fc412e8108976b 0x111426289369a57 0x3fc68680aa9a5b 0x34ac3fa826b020a) (w 0x97c08441059a36 0x41608287e90fe2 0x32d2084c1090fe1 0xace13486950566))) (q (q (w 0x2c1c50e8913151d 0x9bc52747e998c2 0x2a3e2f5861e8feb 0x1792630c3d50a79) (w 0x1b82686c3e3036a 0x1e452a4d1b8996 0x34ae3038aec94ab 0x2aa697c3f70a35)) (q (w 0x34ce1378d31807e 0x1fc2570c56915c1 0x4143f6810904b2 0x42634e824c820b) (w 0xdda3f6c4451255 0x10a432247f1804e 0x131c56c4d358bae 0x3f421a851895b3)))) (q (q (q (w 0x34e62228c9a9a6f 0x34c23086930e85 0x1a4c231474388c6 0x34f603c894c9a77) (w 0xf607b84310079 0x2b12086c34b0219 0xf6465b434b87c6 0x304e3828c12958b)) (q (w 0x2cf2652c0911949 0x15a45e44b3d8e0e 0x31e63498c789793 0x2fca574c3d315d1) (w 0x1c046404bf38d1a 0x226e160889a9903 0x32d21a3c69f068d 0x12ec4114cb58d2a))) (q (q (w 0x2dc63508b709047 0x26da5aec57116b9 0x1a2444a49b78ace 0x2c462bd8b10912b) (w 0x77a511c6b71445 0x161c53841df81c6 0x28061dd8a0094e3 0x20fa4e1c6851385)) (q (w 0x1c1c234483f8e0a 0x173e2d685ce88d3 0x306a5afc6a516bd 0x946344c1b8d4e) (w 0x1fa638487e898d3 0x2e2a65bc25d1911 0x1a244384b8b8af2 0x2fd63488bf490e3))))) (q (q (q (q (w 0x14a269fc56b1345 0x7a460345298d8e 0x2f1e3528bc68d8f 0x1582315c7090c55) (w 0x2f8a2aec55d0cca 0x1a7c4db45618ad6 0x2a2e33f8a8a936f 0x31a25afc3b516bd)) (q (w 0x1a443154be384d6 0xe840128c088c57 0x15d42c088dc98d3 0x350e08f894c9a83) (w 0x147c08f86890a61 0x31965588c649a8b 0x34a6a3c5691a89 0x93a686c6e31a1a))) (q (q (w 0x17f26a4c14b0d46 0x1dd42d787390b86 0x48c1194775820a 0x353638189e49a97) (w 0x932655c7071955 0xf6c3714d4f8296 0x354e1ec87f09aa3 0x2f1250cca190a9d)) (q (w 0xb343714bc591c2 0x13cc69b42cd8bb2 0x30de1368c369aab 0x20da6abc3d50bc9) (w 0x17042964d598b02 0x357604c899c9ab7 0x23462d4d5f88c6 0x358607f80aa98b7)))) (q (q (q (w 0x5cc50e81530ff1 0x32445eb832b077e 0xfc00486970156 0x8e416082c30cd2) (w 0x19d44968091025e 0x16a3fcc26b164a 0x74c0b94b2587c2 0xd3426c84669ac7)) (q (w 0x21b2233c3b1077a 0x22e26b2c6990d3a 0x359e59688e30afe 0x119a4f6c9ed1311) (w 0xb0c16081130cea 0x24434b8239047e 0x119a6b4c7f904d6 0x324c56b446786a2))) (q (q (w 0x19d41a684649ad7 0x9ac0488697047a 0x35b66b4810f0ff2 0x35b416182c108cd) (w 0x1a5c3fc8d69021e 0x3ac3d244678122 0x3943c047f98f06 0x1e4a3fcc7f901c2)) (q (w 0x103420988b716b6 0x104c20788b89ad3 0x1e740058784881f 0x34be69785149adb) (w 0x145a6b7c4cb0dc9 0x188a6b8c4290992 0x22520ddc1bb0386 0x16fc5aa887108aa)))))) (q (q (q (q (q (w 0x35ce08f82650b02 0x29d26bac2a30d9d 0x91a6bbc6a90716 0x33d43764d7985ee) (w 0x10ac20f800a9af7 0x2a1e0828a869afb 0xb42003c105000d 0x41438e42d1820a)) (q (w 0x1c8e08287228e3b 0x1cfa39ec1050e79 0x41439c473f820a 0x1c8608287208e73) (w 0x260239ac1050e69 0x4140f94981820a 0x416082817e83e7 0x23b20bfc64d1455))) (q (q (w 0xe82326c5f30bee 0x15a44314a2b86d2 0x98c1864d7f90c2 0x13ea6c0c2eb01ce) (w 0x163c40044fb8912 0x360e391873c9003 0x5ca6c2c04502e5 0x1c8c3984d878286)) (q (w 0x1ccc0a84731820e 0x2c3d941518e72 0x109431d473391aa 0x194c2a74d898bae) (w 0x36360a58d8b849a 0x8ca6a8c3d91aa1 0x34ac62c4d8f823e 0x641e9839e9a57)))) (q (q (q (w 0x36461b08ccb1922 0x1adc51686590db9 0x1a6434d88f0945b 0x365607f851a9b27) (w 0x12ca50ac1111429 0x1cc2259c7370eca 0x1cc611782310026 0xe45ad805100d9)) (q (w 0x4e609c854080db 0x187a3b2c26b1879 0x2d6e2f986eb07d6 0x365e33f8121045d) (w 0x28fa6ccc1bf0bf5 0x16a6cdc4af0102 0x11e445b4d9d836a 0x7401280aa9b3f))) (q (q (w 0x23c2304da186ee 0x641cf4da386d2 0xa2a6d2c36908c2 0x158a145c66b0ce6) (w 0x8344184da782aa 0x10bc31d4da991ea 0x1b7a6d5c5b50b6e 0x36b62da85bb0d1a)) (q (w 0xed429e87f10a7d 0x1cca6d7c5b90b6a 0x11ec45b4db188ee 0x322612c8c889b67) (w 0x1a3c36f4db590ce 0x36d26dbc5b50b76 0x9644914db585b2 0x36ee01b81649b73))))) (q (q (q (q (w 0x5926dec58d0ab5 0x19d45194dbf823e 0x1a5c048823d1926 0xc5c5578c3a9b83) (w 0xc8c6da884d0eb2 0x1a4436f4317863a 0x92218ec5b50b76 0x52c0b14c3b8296)) (q (w 0x30ee10e8c3a9b6b 0x92a6e1c2650d36 0x371610e82d904b2 0x8ce10e82570465) (w 0xed42db82111419 0x36a2506c5b50776 0x151a6d4c56d0aea 0x1a4c29e45478d5a))) (q (q (w 0x371e2dc85b506ce 0x592543c4e7150d 0x22dc50680370c62 0xeec1088d6d03b6) (w 0x14fc08b83b5077e 0x36c2506c5b50b72 0x231c1df83b50776 0x372e23b88c69b93)) (q (w 0x28346d58dc70e66 0xed41df83bb1062 0x373623d8732941b 0x373e1df83b50776) (w 0x23e442682c30dbd 0x16d42dd86790cfe 0x23e449488fc9ba3 0x1264261828d09e6)))) (q (q (q (w 0x3fc6ca833b0a32 0x373c6e88479118e 0x283431b8599116e 0x231a506cda9062e) (w 0x36ca6e0c4771b82 0x2aec60b4db386ce 0x370465e4c1790ce 0xcb4399853d0a7e)) (q (w 0x61c50687130c6a 0xefc1dd85b90b6a 0x36ac6e44a0d876a 0x16646cf4daf9b5e) (w 0x22da6d7c8c71b5e 0x15142cc81171b76 0x16e42da81db0a7a 0xefc1dd82111ada))) (q (q (w 0x24444334dbb876a 0x13cc3f088fd1b83 0x14fa6e4c51909ba 0x372431b826b197a) (w 0x36bc6dd8db311aa 0xcc41938dad11f2 0x61c50682530666 0x36a441885b90b6a)) (q (w 0x16646d58db0941b 0x367c1df83bb076a 0x367c3898db09b3f 0xed45068693118e) (w 0x151a506c3bf0776 0x23f43f0886705ee 0x1a6c23b88d50e16 0x1a4c34688c711f2)))))))) (q (q (q (q (q (q (q (w 0x367e4708a0d11ea 0x15242d3836b0eb1 0x57c08b853f0a8a 0x23d42b885b90b6a) (w 0x1d0420a4dab9062 0x36be0a588668e83 0x28340ed8d9f1b56 0x20c455d883111c2)) (q (w 0x1bac27287e09b3f 0x36ae34d85ed0d5a 0x23f46d9c6a70ded 0x16dc2dd8dab1b77) (w 0xb2426b86dc9b57 0x36ac47c8dad0d1a 0xefc1da85bb09fa 0x2a2c4334dab8b6a))) (q (q (w 0x1efc42680811b93 0x374614682c90586 0x126436786ad1b75 0x231c33e85b70b76) (w 0x36ee47c833b051a 0x374e2db85bb1b65 0x1ab431186330dd5 0x36ec6e988fd0bda)) (q (w 0x40419d8dd111f2 0x1a6c2b88dab11aa 0x137428c4633918e 0x1ab431186eb0812) (w 0x15c46e988fd0bda 0x36c441888f50d36 0xcc41938dad11f2 0xed40ed88c70c66)))) (q (q (q (w 0x85c18b83bf0776 0x283447a818d030e 0xc9e6cf883111c2 0x14fc2a283670b4d) (w 0xcc634985b90b6a 0xcc408b8571182d 0x23d42a481db064e 0xc9e41888e1141a)) (q (w 0x36ca198c5c71301 0x18ce2dd85b7062e 0x1544017837f0745 0x219c55d814b02c6) (w 0x204c31284091ad2 0x1a6c2b5851f0322 0x16fc29385490b46 0x1c2447a870511f2))) (q (q (w 0xed41dd870b0e66 0x20c41938633077e 0x23c3ac463383b6 0x370260bc0ab141b) (w 0x36dc3f088f909ca 0x231c47e83350656 0x1043ac4d6988ee 0x231c45b8d69182e)) (q (w 0x35e26b4c47708f6 0x219c55d8d9f8296 0x97c6da4dab8fc2 0x18ce3198d689b5b) (w 0x35a62b58dad10cd 0x219c426811f0465 0x2ac3ac8079011a 0x19ec418802f01fe))))) (q (q (q (q (w 0x18cc46a8d69064e 0x8ce193883103b6 0x2134319c14b0e49 0x8cc129826b10ce) (w 0x20c4193856b03b6 0xc9e0478d608467 0x22da6b4c26f0465 0x231c52784c31b9a)) (q (w 0xeec1da80790102 0xb243df8a8b077e 0x1b7c433828d0656 0x1c1462c8a2d0cb2) (w 0xc5c6b482330b6a 0x374a516c5bb0b6e 0x189420988d50e16 0x76c51688f90b7e))) (q (q (w 0xefc1dd820b1ada 0x8cc10688f5076a 0x317a516c3171b52 0x317c3994db58b7e) (w 0x82c6b681db0e16 0x36a41da83bf0776 0x8cc10688f50b7e 0x16ec2db83171b66)) (q (w 0x29e4382831c98bf 0x213462f818d11f2 0x227c3ac4a2d945a 0x11ec45b859d0096) (w 0x374c385873311c2 0x10ec1da83bf0776 0xeec1058dd30e16 0xc5c119820d076a)))) (q (q (q (w 0x104c4a2489f945a 0x146a516c7110e66 0x235407f833b0db2 0x1b664a284090826) (w 0x293c62fc0791b91 0x21344a28411116e 0x1b7c146832b14f2 0x6342dd81db0db2)) (q (w 0x82c6b683170b6a 0x35a41da83bf0776 0x83447a88f90bda 0x28b444f88fd0466) (w 0xeec1058d6d03b6 0x23f42f683b5077e 0x8cc10688f5113e 0x3e426d46d991f2))) (q (q (w 0x16746e385110a32 0x102420988e111aa 0x2af44a284dd0b7e 0x17b41df83b514da) (w 0x23f46d486ad0d86 0x35b410688f5113e 0xed41df83bb0416 0x28b636c81db0466)) (q (w 0x28b445b84111289 0xeec1058d6d03b6 0x23d42f683b5077e 0x227c47e8233041a) (w 0xe940128758945b 0x22dc2ce804b149e 0x16fc204841111c2 0xeec6b68abd128a)))))) (q (q (q (q (q (w 0x23d42f683b5077e 0x82c0ed856d11fa 0x35a4119820d11ea 0x28b419a86d9113e) (w 0xcd635286f68467 0x124e47c84930f7d 0x23e40c68a790639 0x14fc65e853c8db3)) (q (w 0x137448887e0913f 0x29e603c8a8a945b 0x1d626b4c6a518b1 0x18c411a4da9811a) (w 0x85c31b8cba9b67 0xfc01c851902aa 0x11bc23d899d11aa 0x61c196832b0156))) (q (q (w 0x16e40c688130b6e 0x8cc475838b116e 0x85c31a8cba865b 0xcec01f803902aa) (w 0x6342db81870156 0x8cc47583170b72 0x36ee07f8dce9b6f 0x204c1968db71339)) (q (w 0x23ac1c588b71b76 0x644ce432d8466 0x204c6dd832d182e 0x8cc475838b116e) (w 0x87434e87d0865b 0x213419a886711fa 0xcb4129826b0666 0x1f8418b85b70b76)))) (q (q (q (w 0x231a18bc23311d6 0xe2c45b831708f2 0x55218bc23311d6 0x1aa42b1855902d6) (w 0x23ac2dc818d0b6e 0x8520b5c3170466 0x3344119c5930b2e 0x16dc0c38479116e)) (q (w 0xc5e0b585b9031a 0x5ac0c681870465 0xcb606f89e08467 0x355426288fd0f7e) (w 0x3f431a86370a36 0x61c10982151212 0x5ac43f81db031a 0x86407e8c168667))) (q (q (w 0xccc0b8859502de 0x22dc23d88d50fc2 0x5ac0c681870466 0x23e2119c317118e) (w 0x26740478c9b17a2 0x11ec46a80f50f7e 0xe2c60b88b701b6 0x59c433825d088a)) (q (w 0x21fc0ed881302d2 0x156c18b88c702d6 0x16e42db82330ab2 0x16dc119855b02aa) (w 0x59e35485b9031a 0x14fa0b4c0251339 0x6440c688e112b2 0x922119c5b90b6a))))) (q (q (q (q (w 0x11144e7431782fe 0x1a3c2228c908667 0xa6c6cb48138986 0xfa4611898092b3) (w 0x193c35983c90342 0x2af43118bd50ca2 0x16ac2b685ed1486 0x23ac34d81db113a)) (q (w 0x21fc172825d02ce 0xa7c2494abd82d6 0x16d42dd828d053a 0x10c402483a48927) (w 0x132c371870d0432 0x5ac2da818d030e 0x16ec27986fe8093 0x9744514bd18b6e))) (q (q (w 0x238434a82329147 0x365e17187e08467 0x36de0ce81a10a5d 0x36ee0b58d9710fd) (w 0xde423c8ad7118d 0xed4025803f116e 0x371e6cb88669b83 0x5e46e4c12f0eb1)) (q (w 0x8cc2938dc104da 0xc2c6dd88668467 0x36ee0b5887f03b6 0x8cc42682630926) (w 0x247a6e0c16b10fe 0x1a341be8021004a 0x3d40248d6f0996 0xa7414f87bf11f2)))) (q (q (q (w 0xefc1da85bb051a 0x36ec0b5887f0b6a 0x11e423b88b711aa 0x21341318dc1118e) (w 0x1260b5887f0466 0x16dc2dd86a71939 0x327612e88668467 0x36ee01f812f02f1)) (q (w 0xe8a319c56b0c65 0xb941234dc1808e 0xd646a24dcd8296 0x21fc6cb82469a8b) (w 0x124484886702d6 0x23ac6d7816b10fe 0x126024883102ce 0x21fc0ed8c9d0621))) (q (q (w 0xa943df4daf82d6 0x374607387e09b9f 0x371c43f4dd390fe 0x36be0b58dd31b5e) (w 0x496092872f0e71 0x1cbe357849d0d95 0x1d6264ecc9d10fd 0x374e07e8dc798b6)) (q (w 0xc4c06d8c5f0155 0x32746e9884d053e 0x85447c817102de 0x61c31a87030432) (w 0x5ac43f81db031a 0x5c66d788d50092 0x8ca62fc2a50615 0x5c66d788d502e2))))))) (q (q (q (q (q (q (w 0xc5a6d7c0db0621 0x146441884dd0296 0x1e7431a8637041e 0x36c07188d511ea) (w 0x228c18889e3157a 0x23ac34f804903b6 0x5c447e82e502ce 0x1f840b5887f04ba)) (q (w 0x24b43ac404990ce 0x6340ac416b888a 0x2f42024c04902ce 0x1a9c0c8818d05fe) (w 0x17f439f877882cf 0x18de2f8898082e3 0x151a4f1c6ad0d99 0x3ec6e3454785ca))) (q (q (w 0x170c2e08980957b 0x2a7e1aa8a9e8b83 0x8ba2a3c69f0a8d 0x17dc3754bd1843e) (w 0x1c843b746eb89c2 0xc2614683088edf 0x35ba16fc2df17a9 0x16d42dd8691059e)) (q (w 0x35be30d89608b6b 0x1c726e9c4310a25 0xc2a6eac7390292 0x376616c8dd783da) (w 0x1abe357847f0d95 0x376e35882970d99 0x2e2a6eec1991301 0xc2a6efc51f06b2)))) (q (q (q (w 0x378e1518de183d2 0x171436583c70c3d 0x126403c8d3a878f 0x17b45488a429a77) (w 0x3796074830c9523 0x1b6647c87110db1 0x20c407e826d1b8d 0x1e7659081ed0f3a)) (q (w 0xc743ce870d11e9 0x37c4838311051a 0x1efc43382e50fc2 0x1b6443f88f90b6a) (w 0x1ce422c85fa863b 0x524168871d0ef2 0x19e444e85ab1b56 0x92c11182210d5a))) (q (q (w 0xb9412381c30d32 0x34c2168c759001e 0x1d64168883104da 0x1bb44ad83f31b52) (w 0x1ab443f886705ca 0x2a72168c699063a 0xb4406d80f51b9e 0xb4618e887f0fc2)) (q (w 0xb0456b8439158d 0xcdc3b28be30e26 0x28b41808759067e 0x3fc1358867157a) (w 0x63418e86c305a2 0xefc1dd83b50322 0x29e20c8c6e90092 0x7423042d1851a))))) (q (q (q (q (w 0x1c4426589d8863b 0xeee04a8a40876b 0x1a6412582f70fc1 0x2134433821d077f) (w 0x1d620c8c8d50322 0x327407f8da91a62 0x219a2d5cdb304a6 0x16ac42685b584b2)) (q (w 0x1b3a0c8c8d50322 0x59a2d5c67919ea 0x64447e82330e16 0x193c2a7416791aa) (w 0x8ce2f68a6d0323 0x7160e081c50a9d 0x8ba2fdc0e70fa5 0x1b6618589f102ba))) (q (q (w 0x365c0b38dd10619 0x1de643f886704ba 0x1bfc475846f0ac5 0x93447e814b0d4e) (w 0x16dc2dd8155077e 0x1a7441885b9031a 0x5ac463418d90ce 0x59c23d8477116e)) (q (w 0x22dc68f88c682d7 0x47c470847b08ee 0x8745458079045e 0x219c0b5884d0cfe) (w 0x20c455d883102ce 0x13f42338dca877f 0x16ee3bc83bf02ce 0x1d640a1803f02e5)))) (q (q (q (w 0x45c34e8049049a 0x9bc433821d045e 0x213433f8779077e 0x16ec42685b50b76) (w 0xefe23b81668093 0x52c47586a916cd 0x16d62dc85b70286 0x1a5c1248141144d)) (q (w 0x22dc46385b515ae 0x59c0c3847b08ee 0x365c6d4869d1062 0x2134024828d10ce) (w 0x372411c41419212 0x9b4024828d1b52 0x372a0a0c84d0282 0x5040b380490926))) (q (q (w 0xb640c6414190fe 0x874433869d0496 0x2134418826510ce 0xda445b418782d6) (w 0x23e4347846508f6 0x305c07987bf0556 0xefc4638445141a 0x61c1378759007e)) (q (w 0x1240a0816b109a 0x3bc670404982ce 0x59e041871c8283 0x93a0b5c1171299) (w 0xb8c65b418784b2 0xfcc1f58622831b 0xefe00b8164849f 0x346a1f5c70316b1)))))) (q (q (q (q (q (w 0x2f7a249c70d059e 0x1b322dac67d093a 0x13245bd45b78b96 0x187c47945b98972) (w 0x47c14e822c8b77 0x16de15185b68eb3 0x1de62c9842f0739 0x19123cec5930739)) (q (w 0xd023dfc5d10b32 0x2d923f0c2c30e22 0x441df483183da 0x16cc2d886568023) (w 0x16c62c98bce877f 0x1f823c1c0fd0f05 0x2e0a426c26b01fe 0x16641ce48678d6a))) (q (q (w 0xbbc635487f885e 0x233c26587ba913b 0x22bc26587b4916f 0x235614b8bd0918f) (w 0x2532158c1e30561 0x195a08ec083023a 0x1b2a13cc24904f2 0x9ac11c48e18ca2)) (q (w 0x1c0c38088d691d7 0x1c34387887691eb 0x151400f81ac91f3 0x1c143818876803f) (w 0x148c2ff8dbc835b 0x52c2a948fd8d4a 0x2114386884e8aa7 0x27660cf81649213)))) (q (q (q (w 0x21a2506c66b0a79 0x14f2513c85f0e1a 0x177c09e4a2d8b1a 0x2aee0f6862494f3) (w 0x244a516c5231459 0x1240c949138092 0xff602483fc8327 0xaf241fc049107d)) (q (w 0x12450f42bd8092 0x279e02489e6943f 0xad250ec0491439 0x12442c42b58092) (w 0x1856024861490b3 0x27a255ec04915d9 0x12453249e98092 0x2e024800a94cb))) (q (q (w 0x29a2563c04916a5 0x1244c74a698092 0x2bb60248bf4931f 0x2faa5a9c04917ed) (w 0x12453b4b678092 0x18ae024862a94ef 0x1fa25c1c04917f9 0x12457147e98092)) (q (w 0x2f3e0248c8295c7 0x259a5e8c04919ad 0x1246be49678092 0x1b6024806c97bf) (w 0x34aa50ac0491429 0x88413c40498092 0x3cc07f87b884f3 0x2fd600587fa97d7))))) (q (q (q (q (w 0x16fc5aa8a830da5 0xabe39082ae9507 0x1c8633e84af0da5 0xb0c3488bff158d) (w 0x2fde005877c958f 0x235a5fec00b0efd 0x244a60bc70b0e12 0x167c0624c6b857e)) (q (w 0x7fc4894c838096 0x259a64ec33b0682 0x8e411e883f044a 0x20fe34882c317fe) (w 0xcfa65bc00b0a41 0xb1c15b891312ce 0x3fc64ec705193a 0xacc35d8d2899af))) (q (q (w 0x7d43c88967131e 0x1a4416187e112da 0x19a41128b1892db 0x346e027802899eb) (w 0x8ba694c29f0da5 0x3bc3d14d2b8ca2 0x2d862c88b609a63 0x1cf26bec00b0ed9)) (q (w 0x1ea26cbc28f0536 0x3d45274da9854a 0x36f669586ce9b57 0x1892589c04b1625) (w 0x10d466a4415882a 0x1542f24cd581fa 0x371e06986e500a6 0x1e926e4c5eb0df5)))) (q (q (q (w 0x1140554dcb934e 0x1df402b8bf69b9f 0x1a540988b609ba3 0x37a604387b29bcf) (w 0x37ae0fb82030325 0x37b607f80f50f5d 0x37be3c38dd31049 0x371c37283e300b1)) (q (w 0x8e433781290926 0x198461b8c8d01a6 0x1a4413682cf0112 0x4a61ff86f480b3) (w 0x27a2249c59f0741 0x362436f8645039a 0x198634885d7084a 0x355a61bc00b0019))) (q (q (w 0x12c1d0839f0b3a 0x3d407e8780991b 0x36260f888a69aaf 0x5f24b6c71112d9) (w 0x4c4159859d12ce 0x1a445ff896c8567 0x36c54e87c89b8f 0x37ce2fa86ec9be3)) (q (w 0x36663768d990615 0x37d6389870d1105 0x14b26fbc5f50c41 0x2246d54df986b2) (w 0x15041a580289b57 0x108c1b2839e9bf7 0x37fe2df884e9bfb 0x5f2700c6030ab5)))))))))) (q (q (q (q (q (q (w 0x146a701c59f03ee 0x381e3868e05886a 0x312a704c6090c81 0xb3c5504e0b8e1a) (w 0x26e64dc81929543 0x26e24b6c0ff12d9 0x71c4f48cb515a2 0x12c2ce817902fa)) (q (w 0x286c51c49b98262 0x32d601f876c9473 0x38360448a1f0471 0x2022707cb9b1bed) (w 0x20262a1853f004a 0x38463328669047e 0x17c62f8814d0a9d 0x1bb2198c5c50661))) (q (q (w 0xfb43a04e138386 0x35321f6c6250c42 0x1be23a0c60b0d4a 0x122426b4e1585fe) (w 0x12dc2638bf49c2f 0x37de0f08df69c33 0x1674099836b0a81 0x196433285429c37)) (q (w 0x387e0e381589c3b 0x932710c17d02f2 0x12744c04e238286 0x1dbc2e64e25895a) (w 0x2c4c1fe8c828b9b 0x10a428d476f885e 0x389e21286449907 0x38a607982b50681)))) (q (q (q (w 0x38ae087811102e9 0x156a716c14f1b05 0x9543c74e2f8a3a 0xbac4d9478f843a) (w 0xd8c50686dc9c63 0x2fda506c68d0bba 0x263a719c4b7098e 0x304c489498f8392)) (q (w 0x2d6271ac6f91827 0x2d6635b86f70806 0x64c35d82250a75 0x32da29dcbff0f22) (w 0x7e429d4e37896e 0x7e616181010fc2 0x255c19d81a91225 0x14ee16480f3137e))) (q (q (w 0x35423f0c6010ab9 0x9c65e8377058e 0x17442c6853d0a7e 0x150a65ec5230d1a) (w 0x29e6346853d14f2 0x38e61b5813b0a85 0x38ee29f8bc10a79 0x38f64148581119d)) (q (w 0x33aa71fc2650469 0x16044068ceb8d1a 0x159408781150fd6 0x31464938c509c83) (w 0x5ea721cb051049 0x38ea4d4c9a912ce 0x174434684570cd6 0x35666ac88e69c77))))) (q (q (q (q (w 0x233a6b4c60d1ad1 0x156a722c8d70af2 0x160440d4e478c1a 0x161c40d4e49908e) (w 0x161c4764e4b909e 0x4cc5b04e4d905a 0x28544d44b6186d6 0x184a4d4c26f0096)) (q (w 0x244c6b441cd839a 0x38ea6b4cabd058e 0x10bc3df4e3b8b32 0x56c72088148f7f) (w 0x2c3ae4e418b0e 0x238c2b688dc9c9f 0x18f43018abc9ca3 0x39565f98b829ca7))) (q (q (w 0x391a3f0c3890fc1 0x28563528193142a 0x26e24f7c36313dd 0x391e40f87f71262) (w 0x125a72bc5d90325 0x2ce32f865b0166 0x2ea224ac6010929 0x182431d4ba98ad6)) (q (w 0x227c0d1853e9cb3 0x38de5498e368347 0x15762f581430ab9 0x1b7263ac58d18e9) (w 0x173a72dc5dd09a6 0xf5453343c98792 0x1aac36e45cf8dba 0x18de2f786369cbb)))) (q (q (q (w 0x134c213805507c9 0x8ba02ac5dd06c6 0x124405d41198232 0xce01981629cbf) (w 0x329a1f1c3e31b39 0x1aa44004ca78116 0x1f862c987e09003 0x35525ecc70317b1)) (q (w 0x1c3469a4d558e0e 0x36761368dba9a6b 0x1c9a6ddc69912a1 0x161c41847278cf2) (w 0x36ae1368daa9063 0x3352730c0fd1ba5 0x9a441f4cd5808a 0x398e350878e907f))) (q (q (w 0x1efa71cc6951c71 0x164c24a47bf8e1a 0x396e3468e5a892b 0x36b26a5c6891a95) (w 0x160c6a24dad8aea 0x18ce12b86329a8b 0x29322a9c6a30aa5 0x1a7c3754a4d8d0a)) (q (w 0xace13482b28dd7 0x162134c2691b8d 0x1a14615405981ea 0x34a63428d289857) (w 0x26e24b6c26f12d9 0x1a8c2f849b984da 0x26a62cb89a88be3 0x357a685c6851a15)))))) (q (q (q (w 0x95c6a44d5f8d2e 0x1b6004806c9b8f 0xc5a6cdc6851b35 0x2c4c6464e658d42) (w 0x14ee382853a991b 0xcc2708c6591c21 0x16b42e043318b5a 0x8ce34f82328b83)) (q (w 0x373231bc5af0c6d 0x1a340fc4dcd84b6 0x399e12a8a6a83f3 0x30ea734c6991af5) (w 0x19ec5414e6b8d42 0x13445f2823c9507 0x2f9616780970d22 0x162134c2c304d1))) (q (w 0x3ec03640598996 0x39b61558d9a80db 0x39aa0fcc71103f1 0x15e45414e6b84ae) (w 0x1507 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,8449545644995674964101),(3,1805979735667294212),(5,119860593524869),(6,10470064156),(8,3837233546495422439429),(15,604186074244249544311061151885),(25,31434764786843090300485639),(30,8301940153461960220805),(36,631425893670518123384773517474),(42,9335083938325132976273),(44,1139534412930949277),(54,7121280977100065587333),(66,1031441426750709908),(89,9039904516195933970589),(92,1044962120633450632),(96,102265387180181),(98,8892375602350102446216),(130,307041168527758110209454997532),(131,10773348923201055662084),(132,30790016974886),(133,2398355983549021290525),(134,224307217989731),(140,35061062630343810759368745),(142,382836208453361669),(146,262460819671553603842240454660),(147,106115020071048),(148,77380661420849020725223623),(155,73753367372096930460377261),(156,8707908163811694452869),(158,810742502202318980),(159,1026919682631073957),(160,3578961118364050989073),(168,262460819745340580137078677510),(170,11678318759),(171,15436415143),(172,15436464295),(179,119989023840511190087385094),(180,109414628737173),(181,90713400713236),(184,311994743918519647700338982956),(191,69825297104947),(195,64874877460518),(198,35737819324447),(200,4538430527368699109414),(201,102266259734690),(209,604186074354943536044875063464),(214,1157565308946088000),(221,508963937866604583),(222,35665377961693286708404262),(226,4353900032388126728239),(230,1080995317645164721),(239,292764765259030545),(249,277330607695589446404865884176),(252,626468088257017173038738088081),(275,12081062043),(278,270246767524872212),(281,4685981958661636603942),(282,11274756136),(284,846777897163456660),(289,626465669077027716290032435348),(291,34088619008038),(295,508963938873499696),(296,4686004449718181347359),(308,9335065917328211648672),(316,292188911736049735178127859750),(323,34154552751089623146684445),(324,9445881518899099820187),(325,1022421581635739802),(343,262462633392378466706752110620),(344,2398328955903137808413),(345,69218419633349396719222920),(346,869298643609600157),(350,1139514621251829917),(358,9445872508950931742893),(360,103913848496181),(361,9298023808193998979227),(367,572022031244599355),(388,6973162027926608543776),(391,851216067862069280),(395,38387748627738325342937126),(398,990909025943101573),(403,8301994206005149368453),(406,4685765759487552249885),(408,309519165997544756919495245870),(409,139103322153156),(410,9445881521099197178046),(417,1081411),(418,3578961118364319547423),(419,572019282063188035),(420,139102986608788),(421,138554573168781),(422,13221773444),(423,126457663258823),(424,14161297540),(425,1859716),(427,4612154448320548937801),(431,11953868503918762827780),(442,1026937276964864197),(443,954875284611965060),(444,1026932878649892996),(445,1026937276696404100),(446,1026937276964839556),(448,3837386691974577709063),(449,1468216364308684806),(450,1468229558850871302),(455,15436906723),(469,1099004217455689861),(470,15053020595190753755202),(472,13758644356),(474,1139540463197888669),(475,13892862084),(477,1031445275242373253),(478,14698168452),(479,531488534885449778),(480,119860593524899),(483,37783433390990833404936269),(484,307042076661112990063823175724),(497,130302598054029),(500,4353900032388126875727),(501,9408979023552627589310),(502,153825576576400220382518374987587110961168),(504,463926292258414633),(510,9445746390018014355616),(519,1080973868241920017),(522,55829868002678163399796107017365880848),(545,1801489334609272850),(555,9445872513900143747260),(556,4612235521361185349677),(557,9076834034239279841480),(560,120960574849172),(563,1008923427472842921),(564,77078356138425126470566036),(585,8892235975917911220360),(586,9076883578784056991945),(601,2150173130585465956269840052797468),(623,119688342092277903713206338),(637,1144037465621504206),(643,116011966939273),(656,11275370536),(658,1144046262788145326),(660,309520677154868823049275588645),(665,139103322153141),(669,77078356151918331220476061),(672,1062977070777794724),(675,4686036006804967137335),(681,4058752127206894788649),(686,1044962120431427623),(688,495452590638030889),(722,1049465172316979241),(725,4612100383681993441335),(728,9408924972109151125670),(730,68725584339004),(731,4612235521360380043309),(732,8302030241949530955840),(733,8854932610720404930640),(736,279807395833728110513388732462),(742,277331515939669825596911108140),(743,633901773896676373164203933905),(754,1080994217999302828),(755,1135039063399170220),(756,1135037413527748780),(760,4169432591651031146543),(765,72574277525537),(766,13503584177088541343790),(776,1144046262788341966),(777,1080995317645164718),(778,105015844151461),(779,1144045712428351662),(789,631425893670518123384370798754),(792,15099961385),(793,3800484172986658979881),(795,279808000370424893023302664236),(806,1080990362929848399),(816,5192923331761462132455273691259042),(819,1153061708313116883),(855,563013732344258651),(864,9076897086833690108082),(866,4612172464368527114300),(867,4612194960923167137824),(876,19608465858292478390265315173784240169),(881,1153060608667254972),(883,140201827098822),(885,572024229798355023),(888,69826371108926),(889,572008834085093431),(893,1153061708313116862),(894,125355601207437),(910,1787965337157812228),(911,563017029805318204),(912,563009332753956893),(913,1823994134176776196),(914,31435797804513967284232230),(915,69827377856604),(916,70126110207823587592184006),(917,3318043),(918,3219749),(919,563013732344225877),(920,157907634940050362068058663730895401402374),(921,1008926177124515936),(922,1769972931565568044),(923,14352044320389790793794),(924,1783483730447679532),(925,14499618272979467206722),(926,1819512527466643500),(927,1842030525603495980),(928,9408979015306290381007),(929,544758000333995134207485255828),(930,1085493419378811013),(931,14315051745353585434628),(932,3318085),(934,3252551),(935,3318087),(937,14794766178158820032578),(938,2271899778577775274351287710793772),(939,14610298737421724516418),(940,30527775274229687845625876),(941,15301902436),(942,13422854216),(943,127008492921033),(945,14228160596),(946,905329640121565317),(948,12885983296),(950,16912515196),(951,9445818456958035108000),(952,15053047628335000698926),(954,980486596373007170792585642030),(955,17046732926),(956,8892371098750475092164),(957,16107208816),(958,1081398),(959,15436120166),(961,123705862897680),(962,9664757776),(966,8855301925678172479529),(967,572022028224618549),(968,9445872477612233072813),(974,8892371089404626256068),(984,1135039063399170237),(985,15033466976),(991,9335137994716411928752),(1000,4686004450268272803871),(1001,1081374),(1008,1085494517682479270),(1012,77077913200372033191690400),(1014,1098995420556853381),(1016,954875284611965093),(1018,905329639316258964),(1020,85771571437601),(1021,12080676916),(1023,572019281996062758),(1024,130857387729097),(1026,4686022496006085025847),(1028,604184865318429938479321612437),(1033,139103322153093),(1041,9445872508950864896200),(1048,62129588150313),(1055,9408978994412616229012),(1062,1139534413736353968),(1067,9335137994716412084412),(1068,631425893043112647148128452768),(1075,572022030170808351),(1080,32644834507256671550906388),(1087,8892362091551220351172),(1092,1134992872366907445),(1094,125357748199465),(1096,140202028425417),(1098,3984965149812410720297),(1100,31435797858561011640344617),(1101,990898033041580186),(1102,572022030170808375),(1103,604186074354943536044875022504),(1105,571992890830938160),(1107,292763116058705949),(1108,1148557009375502556),(1109,37783101282014371540017193),(1115,9335079443514820132892),(1123,9335047906772287815708),(1130,4612208468423514431524),(1136,563013732344234035),(1141,869298094323564692),(1146,1157565308946219104),(1148,1157564208629153856),(1150,1148550411634647206),(1154,2398346976349900767263),(1155,2398346976349900759069),(1156,9482765963555997745204),(1157,14228717665),(1158,131956831232054),(1159,572025880072405054),(1160,572025878461472799),(1161,1148524020670759074),(1162,508966136420106257),(1163,9408852908468268966048),(1164,35667149065308140525248550),(1165,572025878662799391),(1166,4353724366161250238495),(1167,8117549265122437005452),(1168,554007629513818167),(1169,531458844648726581),(1170,9445881522748330311893),(1171,131956697014313),(1172,572025879938170940),(1173,9002970490153102114949),(1174,959382182841196677),(1175,8744567407048492089396),(1176,101716972797992),(1177,4353927054535982620742),(1178,9408979022452780179644),(1179,120960574963893),(1180,12950091770787864870978),(1181,106113677393950),(1182,9445818456959444811977),(1183,9408884439714182586569),(1184,1148557007965921461),(1185,9408852909568585900192),(1186,508967237945262128),(1187,8597047484457519939624),(1188,76473561187228334476247236),(1189,101709120978984),(1190,30240126828564),(1191,9076843046387410608294),(1192,572025880072536158),(1193,9003024534998502449353),(1194,572025880072536126),(1195,9445881522748867313852),(1196,3726535067654991265837),(1197,572025878461554743),(1198,1026943867390058592),(1199,414377900465750036),(1200,69827377872958),(1201,621503028255454755554388623508),(1202,81919253839900),(1203,869296994543542434),(1204,833251697265803292),(1205,990909029768831124),(1206,9335065917328211648674),(1207,9445818456959310438560),(1208,860223266714157088),(1209,81919253856308),(1210,9445872508951536042172),(1211,101709120962600),(1212,139104663273524),(1213,1143996227424780340),(1214,69827176415294),(1215,1130473333377974334),(1216,262470492037476332793191841836),(1217,9445872513898734330044),(1218,9445872513898734166197),(1219,1044949476249731241),(1220,563017031214735420),(1221,77380144857964065217847501),(1222,9445872513899069612189),(1223,633901773675207330947912835234),(1224,1139527817807241364),(1225,1044947826982305928),(1226,8560320698775009566884),(1227,9445872508950931939516),(1228,9445872508949925167261),(1229,810736450055700532),(1230,13355991172),(1231,954851638131720256),(1232,72846340790327503502999688),(1233,4280113056093489889316),(1234,88521222914112),(1235,88521222914078),(1236,8523301091694270054569),(1237,572022030372397118),(1238,9335052421375286984858),(1239,9445872500154973159629),(1240,9445872508951267623117),(1241,572019281996005438),(1242,38385793101724776877252637),(1243,572019281996062790),(1244,9335083936124767641762),(1245,9298023808193663434908),(1246,72845197092194933510815880),(1247,9445872482560236716189),(1248,4612235521359775965213),(1249,572025878662783005),(1250,3726535069854014447636),(1251,563012082607030332),(1252,959379434061930644),(1253,3579091739247529664529),(1254,995399429887311988),(1255,1139534415078768836),(1256,2398346976349900898335),(1257,4685765759488022167590),(1258,828750302903599237),(1259,936835043887792261),(1260,32947065759493947029528584),(1261,13540387581146570522690),(1262,2271904730338006202848682145497134),(1263,40546159957512830844208945597956562982),(1264,4685765759487552258079),(1265,572025879938302012),(1266,9445881522749001547998),(1267,623995533130310267332200071364),(1268,1139514621721690274),(1269,4279914871868275204132),(1270,309520072839564499570345345060),(1271,76473561146694288360972489),(1272,4353710855362368151590),(1273,571992890495377446),(1274,76473634987712128990462130),(1275,8412616123095850721344),(1276,1080989263283986486),(1277,633898146676441616215547707565),(1278,9445818464106941382829),(1279,4169256928722756640800),(1280,77078319244940828349309135),(1281,1148555905367113890),(1282,4169459613797343305769),(1283,2576175541550174941237294320287793),(1284,1067421839351775324),(1285,9445602263833815408807),(1286,77380587552798586611278025),(1287,8855464086055177527368),(1288,2393581855892634859270609645723680),(1289,4612235521359776161861),(1290,631419546256495266526410383522),(1291,4538421492678432038932),(1292,292187098568775819360322641958),(1293,4538421519069932724292),(1294,869298644079460514),(1295,851279847053607069),(1296,73753035317191154129543332),(1297,77078282130749907755303060),(1298,900799097895395409),(1299,1157564199972110390),(1300,8560320698775009263749),(1301,8560248627436069126277),(1302,9003096605238333579460),(1303,1098995421160382485),(1304,1085494519158849702),(1305,117112082825397),(1306,1080933737073991735),(1307,8449437547608159715461),(1308,309520072839564499570345607236),(1309,563017031214735452),(1310,563013731270230067),(1311,37783211921946417150992404),(1312,1031445275242299525),(1313,572024230469492798),(1314,139102516822173),(1315,35061984985563544215240733),(1316,936859236700815493),(1317,995364245313847404),(1318,563017031214342189),(1319,905324691513933972),(1320,76168082668426718607573022),(1321,7084252354570109820981),(1322,120960573808661),(1323,1013430876330582176),(1324,134154714382484),(1325,725115278295793720),(1326,563017029335293981),(1327,77380587633871627382128813),(1328,9445818464106941358256),(1329,13825794191),(1330,633883637795502616463772221585),(1331,633901773896676373164203933900),(1332,633902376256405123706014400657),(1333,4279914871868275204116),(1334,572024230469492830),(1335,569521335144933125875760955528),(1336,1108017460869406761),(1337,1108009217485824198),(1338,135255031505094),(1339,5172571580286572660634116523557012),(1340,626467786025566774630070681732),(1341,4353927054535982620710),(1342,4686036008453026578461),(1343,572025877857533981),(1344,73752887558569537844977832),(1345,55617266090229096805867612),(1346,5192920848324896149781944565596316),(1347,2576140873485828577022894038941727),(1348,1153045214564843613),(1349,32989040254996),(1350,9002839869819446362245),(1351,1076422440597127248),(1352,38387748713329811161399358),(1353,9445872500153832251552),(1354,1153054010859184288),(1355,1153045214363123869),(1356,905324690909929605),(1357,572025877857476637),(1358,4685765761687112384543),(1359,117107921231941),(1360,1139511872942538909),(1361,77378373754333815083688096),(1362,8818075149170713051206),(1363,69827377725500),(1364,121504558719036),(1365,69827377741886),(1366,7268539639779721756708),(1367,846777897163235461),(1368,126457259827241),(1369,12819169447),(1370,1148557007496159389),(1371,8855473099851636269140),(1372,69521056619354309393874973),(1373,4169450606598088564777),(1374,1139516821281816738),(1375,77380587570812985120686244),(1376,572025879736934494),(1377,9408965512753543241791),(1378,125359158239381),(1379,633901773084789919550507647136),(1380,1080943079768596521),(1381,572025877857574941),(1382,12885368873),(1383,77380661366797577248817318),(1384,1022420481855627428),(1385,1022418282630906004),(1386,1071983720075411622),(1387,14295793845),(1388,9445872500153832145056),(1389,13422469174),(1390,4686036008453496381469),(1391,66497856797758229383905413),(1392,56631627399206),(1393,9408924972108614082722),(1394,8855391997672062066729),(1395,9408852908469007302810),(1396,1153060607123661005),(1397,1153045214430232671),(1398,633901773896662832675353378978),(1399,1135011022027219100),(1400,9076870068535266418886),(1401,609136323133309965396133789758),(1402,9002970490149545255045),(1403,12080062505),(1404,1134992872366907446),(1405,633902378211998707192077582498),(1406,9298194926832661831741),(1407,7379400259749999550525),(1408,9298059818841827450941),(1409,77380661402821421431193655),(1410,131954817966121),(1411,77380144655275690485457056),(1412,572008833481105439),(1413,12483723443),(1414,571992890360979485),(1415,117109263867944),(1416,4612194980715517452305),(1417,1085491218744918185),(1418,12080128057),(1419,77380661380311127124476073),(1420,77380661434359819607212218),(1421,8855473082259450224692),(1422,139642339319839),(1423,4353724366161250263071),(1424,4169256928722756567057),(1425,292766964819157021),(1426,995390086119030925),(1427,1080989266974941236),(1428,1144039663100477545),(1429,125357748199454),(1430,125357748265065),(1431,125357748199478),(1432,1026937276695650388),(1433,1080989269122424916),(1434,131956831232101),(1435,810733703222796349),(1436,16913301621),(1437,9445818456959444811983),(1438,1148550411231920335),(1439,109955995148351),(1440,15302295669),(1441,42540427933790804778730348264128422098),(1442,1026930678283706420),(1443,1135032463845720169),(1444,4611978783193183805469),(1445,3726512549656854413353),(1446,77380661164109754017374368),(1447,806209208646565943),(1448,7047444454062500708488),(1449,604183655986723406334272274580),(1450,4612172464368527310884),(1451,1080994217999442085),(1452,9445881522749001294014),(1453,38387896309805347112812623),(1454,4685981958111746252841),(1455,77077913371520365246292130),(1456,9003051565391755419781),(1457,4169256927623245013024),(1458,62129588469808),(1459,77078097884006443927306402),(1460,1153061709319749822),(1461,1080994217999442092),(1462,495453140528414790),(1463,9445872510600199241915),(1464,572017632325591071),(1465,9003002017000365400221),(1466,77380587633871627382005948),(1467,140201827098825),(1468,1139527817807634633),(1469,981897982156210240),(1470,4353683833214512472071),(1471,1144034165945630846),(1472,9408979023552426025150),(1473,1085473625552068770),(1474,896302094599389212),(1475,4685981960860727042128),(1476,486445941139210276),(1477,563012082607079492),(1478,292764215905869853),(1479,138546250604604),(1480,572025879736918076),(1481,68727262240860),(1482,563013731270271035),(1483,563013731270221853),(1484,1148555359906676926),(1485,572024230804594735),(1486,9408979022453853921468),(1487,5192893616968061177324143782051902),(1488,9408979023553701462238),(1489,2398355983549155631136),(1490,37783211921949165929996320),(1491,14646949005897947717636),(1492,4280131070491999150116),(1493,7047187691703095410726),(1494,77380661380308928101482672),(1495,4280131071041889673284),(1496,69825297129531),(1497,9445881516150925017278),(1498,9445746381771073061040),(1499,1148550411634622665),(1500,1098999269653250196),(1501,851216067862134816),(1502,4612235521360849674285),(1503,4686035980413735206944),(1504,1613989),(1505,4611978784842518364191),(1506,1026940575633997924),(1507,631425591586592153365460287678),(1508,60480052568102),(1509,572025878662856735),(1510,6087893949474945703944),(1511,633883637721715640168799756436),(1512,633901773896676362166604251298),(1513,1468216364308684839),(1514,572022031244574779),(1515,623995532539951397781544075412),(1516,9408979023553701355727),(1517,77380661434358721370620077),(1518,1153061706366836926),(1519,1013429776952729733),(1520,4685765759487552380960),(1521,1157533419083047045),(1522,1139527816062607517),(1523,9408947493957323702462),(1524,9408924972110560436392),(1525,106113677393948),(1526,1044962121103253640),(1527,1085494517749588104),(1528,73752887671172173986431108),(1529,9445872508951535780027),(1530,981897982156111924),(1531,119860593524790),(1532,572024230267830327),(1533,3837386691973973729321),(1534,1035947774888738918),(1535,1098981675520925859),(1536,9261364504478491115668),(1537,7121271974300132548756),(1538,117111478722693),(1539,4611978783192714158112),(1540,70126110207819738898301060),(1541,626472017819265695948599779460),(1542,9076843046387410583720),(1543,594281344819589377503037358216),(1544,1044949476249747589),(1545,9408979014204631015586),(1546,2398328961401165709343),(1547,1157565304919687264),(1548,1080995317645164735),(1549,77380661434356521609445582),(1550,9445881522748665798861),(1551,1144046262788169902),(1552,631424986976139917557063172270),(1553,3800322043949963690031),(1554,4353895502947090317319),(1555,17114554566),(1556,77078097884011393944461510),(1557,563017030878896181),(1558,131407076196551),(1559,131407277523143),(1560,116559507628072),(1561,123156577296424),(1562,4685765761687112572960),(1563,981897982155915292),(1564,9445746397715132653728),(1565,35667111987164711735435305),(1566,905324692319240325),(1567,959367887847833764),(1568,110512194002984),(1569,572019282331623472),(1570,122604070322238),(1571,76473782561672966145056988),(1572,37783101295547711215902773),(1573,9445872513900143747292),(1574,109962437763112),(1575,8744279165676485886020),(1576,131956697530473),(1577,4612194982366663966780),(1578,37783101295547712356819004),(1579,37783211800347027987382308),(1580,9408979023553499766974),(1581,828761847977091205),(1582,828750302903672965),(1583,4611978786491785936925),(1584,73753035317191154398240964),(1585,35667370430758769628995631),(1586,126457260343401),(1587,109962437861416),(1588,70126110207819738898407560),(1589,9408708777335999340706),(1590,7859159753297432559764),(1591,103912372674652),(1592,1080956276592681000),(1593,92369514045480),(1594,9003096605238333579428),(1595,959366237707739176),(1596,1031445275242807497),(1597,77380144848956865694474416),(1598,4280153591239049781284),(1599,9445818456959444656288),(1600,9408979020804116619421),(1601,9445818456959310471328),(1602,1071984270166794406),(1603,1085493418573553865),(1604,4161200181),(1605,75566940623003906559590578),(1606,71637156752332337806934185),(1607,1062977070777794597),(1608,1098999269653364869),(1609,887312493034512532),(1610,9445872506202152755387),(1611,37783211759812981872107540),(1612,117111881220245),(1613,1139534415078768788),(1614,77078355922229801415622816),(1615,990909029500035205),(1616,4611978786491785977888),(1617,981901280825409620),(1618,12147925076),(1619,10537312340),(1620,9445881521099398504670),(1621,77077913344508114605703313),(1622,1144046262788145329),(1623,4611978782643293773853),(1624,139103322202266),(1625,8117414157133615865989),(1626,138549807620220),(1627,981897982156013608),(1628,9408911461862038323398),(1629,1071984270166999206),(1630,42540427911503954656738780763856994472),(1631,562985691240456221),(1632,79171347292193),(1633,14765695157),(1634,131956831232073),(1635,66498963782546637051822213),(1636,9445746397715132317841),(1637,1098995421161300116),(1638,1013430876330598560),(1639,9445881516150522241214),(1640,1071984270166999241),(1641,4685765759487552249873),(1642,1085491216597000332),(1643,77078356066349938300493986),(1644,140203236409551),(1645,1080983771162443888),(1646,4280027466806761791517),(1647,382841706145816605),(1648,2398355983548215984145),(1649,1153061707440685264),(1650,1080994217999245484),(1651,3578961115065449054239),(1652,1144046262788284590),(1653,9335137996365948010660),(1654,1153045214564941981),(1655,633902378359595187678180262094),(1656,4611978785392207241236),(1657,139102516781257),(1658,77380661434346623454322867),(1659,91813382127671),(1660,16980287645),(1661,8855432568010047725680),(1662,66498963782546637051822225),(1663,671072082297528349),(1664,1139534415682830529),(1665,6789194545579406041221),(1666,8302034753246612496544),(1667,572025879736934462),(1668,125908847075529),(1669,4612100380382988746797),(1670,5192923328738667914020240177209492),(1671,14462751817976295047214),(1672,2398355985748245864477),(1673,2398346976349430980625),(1674,4611978786491785797661),(1675,4685765761687112376349),(1676,77380144857966262831538351),(1677,59243416400319521383055493),(1678,4612194982366664163364),(1679,125908377215124),(1680,8892344050210917433480),(1681,1148550411634647241),(1682,1044962122311188648),(1683,9002961468658854166676),(1684,563009333223759925),(1685,4538421492678432038948),(1686,123709353795741),(1687,1153045214430617760),(1688,9371594577066536214561),(1689,869287647553683589),(1690,9335137996365679403184),(1691,1153054010859307153),(1692,139103322153108),(1693,1031441426749825045),(1694,81917307691044),(1695,4280108551392136077348),(1696,126459138875433),(1697,454893802491289620),(1698,3800484189480675614761),(1699,463926291520200745),(1700,463901551636160553),(1701,3726494533608875917317),(1702,9408979023553500029150),(1703,4353895502947090317353),(1704,1153060606586691772),(1705,995412079304810661),(1706,140203907621009),(1707,123705862881296),(1708,1144039660952993897),(1709,35063018201414797586178116),(1710,959376134184910997),(1711,8117526774614909690018),(1712,1013416031379685512),(1713,72240106916522971331068040),(1714,2080887),(1715,131956697792617),(1716,9408979015304142626978),(1717,959370087072440468),(1718,981897982155816976),(1719,4686036006805369921598),(1720,77380144799411770892746909),(1721,4612194980716322660393),(1722,4612235521359776063533),(1723,127008694296777),(1724,571987942692929567),(1725,4686004479955556565047),(1726,1135026966690889852),(1727,126459138875446),(1728,4685909879624235917343),(1729,262463237744553761983627837444),(1730,6789194545579406164113),(1731,6789194545579271716903),(1732,4169256923773343604753),(1733,35667370430758766609096742),(1734,35667370430758766609096745),(1735,35062575263357854942568468),(1736,73752334255336415106220165),(1737,17047535735),(1738,1153045214430625985),(1739,14905446628856040955950),(1740,498194489141433155398324351000794326597688),(1741,4612068857384821760029),(1742,1044934630695026821),(1743,4685936896273862172703),(1744,7822338331541218197664),(1745,120960574890117),(1746,8117526773515532419205),(1747,74357719596934552016502952),(1748,6198808639032118452264),(1749,1013420429225042077),(1750,463901001410486280),(1751,725115278295760944),(1752,1008926177124515925),(1753,15100870713),(1754,37783101295547713161920529),(1755,4280113054993776877613),(1756,64875347238965),(1757,69827377872990),(1758,37783211921946417150992420),(1759,31435797804513967284232200),(1760,1044949476249747601),(1761,463904850171043881),(1762,105011279749173),(1763,56628540252201),(1764,1153061707239112815),(1765,88517128732700),(1766,572013781887410217),(1767,828755250907349137),(1768,981897979001675830),(1769,8302034753246343725201),(1770,17613609726801645310645872814238875652),(1771,4169256928723025199145),(1772,7047165178653096476713),(1773,563013732343963701),(1774,2150158270771006118243477641109550),(1775,4612194981816908292169),(1776,4169256928723025199149),(1777,4612194960923569881133),(1778,2398355985748245848081),(1779,1040457421158785193),(1780,123155839623264),(1781,1085469776657326242),(1782,123705863176220),(1783,557140121178733820759165435920),(1784,50780824847399050644226088),(1785,4686022498755535159343),(1786,1157557610485874752),(1787,4685981960860726730799),(1788,35062833733974060490727497),(1789,5111761501465224958596606862622853),(1790,8301958181607116439685),(1791,8855247872040303894580),(1792,74357830281905344559308966),(1793,72845197051657589062140040),(1794,9445818456959310102673),(1795,9335137992517052792977),(1796,77380144848943670346776751),(1797,9335178533710396661980),(1798,6789217066326187851933),(1799,38387896309805347112812591),(1800,611612505554079163135789801636),(1801,4686022498752112484391),(1802,633902378359595177780025180334),(1803,8265145769249046364316),(1804,9335065932723052249140),(1805,1062975419631083653),(1806,1112516666678870180),(1807,15436488871),(1808,8560325179281939660936),(1809,752166012715458610),(1810,2535563671855448907461402672087084),(1811,77380144848956864352297136),(1812,77378373727307819205804189),(1813,1044936280432255139),(1814,17614360195764928077432756408097587204),(1815,9076870068535265902691),(1816,4685981958111276572703),(1817,1139534415615606838),(1818,5192928284428645743144262272819362),(1819,5192923324204937773005101417627688),(1820,8560320698774204096645),(1821,9445872508951535886524),(1822,1026943871617933408),(1823,11274756149),(1824,139099160518697),(1825,1080973873006846024),(1826,1080989269927731296),(1827,76473007604740144639770664),(1828,1026919682362122292),(1829,1080962877890568244),(1830,1080990365681262694),(1831,981897982156275784),(1832,1080990369707794532),(1833,42540427911505465924779328036943560866),(1834,633901773564567400001813487778),(1835,9335137999111840972962),(1836,77380144848956864553672879),(1837,9445872513899338244253),(1838,9445872510601273245819),(1839,14966800539),(1840,1013431976714641553),(1841,69823350890549),(1842,4685896367175817945126),(1843,4279937392065435312148),(1844,572017629976789047),(1845,4685936899572397154345),(1846,562996686424023069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1562575c0db15d5 0x15dc4764e6f87ea 0x1aec72b45778b12 0x190a72bc6e10dc6) (w 0x38cc4544e718c12 0x16644a448a997b2 0x108c20b800a9293 0x18ec30189e89c67)) (q (w 0x4ec1bb84291aa2 0x16342918c750a7a 0x39ce2e8870d0d22 0x57a4abcb7512ad) (w 0x2b141cf4b758ae2 0x841be4ac58156 0x26021bec07307ba 0x17ac2b04e758d66))) (q (q (w 0x1a4415d8a809cef 0x72424486fa9cf3 0x1664330863d09ae 0x181c6408c4b0ba2) (w 0x1c0435b845713d2 0x1ed404088408cc3 0x211c04087ba9903 0x3fc1358ac69cf7)) (q (w 0x39fe44688249cfb 0x350441585691059 0x15b42ba88329d03 0x39fc2bf882a9d07) (w 0x31c47214e7f911a 0x39043f54c71960a 0xe541e883769c83 0x27a4303863a9c87)))) (q (q (q (w 0x1c043308457085e 0x2852330c5d10d6e 0x23c24fdcdeb13f6 0x212250ac8e70ad2) (w 0x2342742c8470ad2 0x2dbc0c9495d92ba 0x203a5b7c69113d2 0x22ca743c80d0ad2)) (q (w 0x2372744c57f0ad2 0x3a2674488b10ae6 0x3942745c00b06a5 0x15b44244b35966a) (w 0x13bc66d4e51909e 0x22e42b688b29d1b 0x12ec2668cb69d1f 0x3a4e6b489349d23))) (q (q (w 0x249274ac02308c1 0x297e34786b714be 0x21c20eec1dd17c1 0x2540694be18b02) (w 0x131c6514e97809e 0x163c4ca4e99896e 0x263c1a04e9b8a46 0x7240c9498f8676)) (q (w 0x3a7e21183a49d3b 0x3a8629181331451 0x3a8e26184cb0f6d 0x3a9614882a10e79) (w 0x3a9e14a82a70e79 0x363a754c3d106f1 0xfe42b14d8f8d12 0xdb41e0834c9d57))))) (q (q (q (q (w 0x13345fa4ead86e6 0x36c4b84eaf8976 0xf343a4835e92e3 0x7b40f887869d63) (w 0x3ad659087969d67 0x58a75bc08f0f65 0x2fda75cc1ef006e 0xd344e74ebb8852)) (q (w 0x2c75ec3c106a2 0x146c69788230852 0x3afe38684c312de 0x47c44c8a550459) (w 0x1dc639f8770845b 0x3a9c03d807f0e45 0x3b063468c7494ab 0x2af2761c21d1695))) (q (q (w 0x3b1619f8341039e 0x117a6a5c07f1a95 0x3b1e34784bb088e 0x9646a7c21d1a9d) (w 0x9bc02589bc9d93 0x8341378338937b 0x3b360e782fe9d97 0x3b3e0c081850601)) (q (w 0x12616389130091 0x3b4642a829d0f59 0x3b4e0c0818505fd 0x382276ac3551129) (w 0xade15b8abd1706 0x395a76bc4ef1951 0x10641d14e57957a 0x12ec26687329db3)))) (q (q (q (w 0x3b7621485109db7 0x3a3a76fceb708c5 0x105c2884cc5998a 0x3b861fc85589d1f) (w 0x22ca771c3c106a1 0x15de2bb88b90ae2 0x20cc412856f1059 0x13d43a0456f8aee)) (q (w 0xb361668b6e8aef 0x335a3a0ce731979 0x3fc3b74b6f84de 0x2ea40ae8bc88edf) (w 0xb0c44f4bc98cf6 0x312c4ba866b058e 0x7f40c9489f8ba2 0x310c2f68bc883fb))) (q (q (w 0x30dc55a8b7a9793 0x32f6023839e956b 0x189266bc0470749 0x52c1194e7383de) (w 0x2ffe5ff87ee8467 0x23ca6c6c5ed1b19 0x22c23048319062 0x207c38788329dcb)) (q (w 0x109c20d8cb69dcf 0x3ba633885448837 0x3bae08889bd1005 0xd0419f81d51579) (w 0x82c02280fb00e2 0x23c3bd407184de 0x12c2ce83a483ab 0x36143c24eed86ce)))))) (q (q (q (q (q (w 0x3616004810f0222 0x16ee2d685af0b75 0x1892777c07b1515 0x161445e4ef18b82) (w 0x21a42c2885a9de7 0xf541e8853c9deb 0x21ec2b488789def 0x21e42bf88729df3)) (q (w 0x3bf62bf87ba9df7 0x1f02779cef31201 0x21ca77fc7b50b0a 0x22f2780c87b0ae6) (w 0x2102781c8f10ae6 0x21ea782c8490ae6 0x21e2783c8810ada 0x1bb2784c8810af2))) (q (q (w 0x363a785c2e90bf2 0xa746884f0d80f2 0x1064212800a9a23 0x374e07b8dd29e1f) (w 0x22021a3c3471141 0x228640a884f12da 0x228a4b6c4f51d19 0xbac6884e8d83b6)) (q (w 0x3c461468a9c9a23 0x3c4e33486731819 0xb360c7818b0599 0x305252dc28d14b5) (w 0xb9440e4f1581be 0x743ae4f17906e 0x13cc2394f198156 0xe2c2cb855e9e37)))) (q (q (q (w 0x23cc20685ba9e3b 0x3c7e2ba854c8b77 0x11ca5b6c57516d9 0x30ac43e4f21888a) (w 0x18045784f239096 0x3c9632f847295e3 0x1402793cc110699 0x5146ea44e389c6)) (q (w 0x29ae3428a6a9bab 0x3ca62df857d0c41 0x156a631c6a118c5 0x73c5514f2b82aa) (w 0x306e3818c1a9547 0x30e13f80c30169 0x6d40d780c10051 0xe541cd899d030a))) (q (q (w 0x196434684730bca 0x30606186e10dc6 0xecc1dc88230871 0x10bc63c85ce836b) (w 0x111c25b86b9036a 0x63c05a41b58d1e 0xecc2248cb10182 0x3d4288842f0d72)) (q (w 0xc4a060c4b70a2a 0x116a13fc9b91b66 0xe6e06186e10cb2 0x216c640894d1081) (w 0xef4014811708f2 0x1b8c0c782cd07c6 0x30c04e80a3016a 0x382c1ba80f51962))))) (q (q (q (q (w 0x144428a80fd0872 0xecc25b86b90772 0x26d205ac0c10896 0x1b8442e897904ba) (w 0x1edc43a88cd0186 0x6d421c8ca90fae 0x340407a80fd0736 0xecc1dc84491962)) (q (w 0x145406d85110d72 0x210a060c0b5096e 0x7c413f87b7114e 0x173c14680f5133e) (w 0x36c27e86b90dc2 0x232440387950a2a 0x3042178431036a 0x30e05a84b70a22))) (q (q (w 0x3d43db8d89133d 0x1e5428a80db09fa 0x30c21789791192 0x14440608431036a) (w 0x19da05ac0b5096e 0x1b8a060c113022a 0x13b405a40c3858e 0x9fe1c38472836b)) (q (w 0x2eba166c4f11d1d 0x644376435986b2 0x173e1ff86408737 0x1b8a13fc4f104fd) (w 0xbe46f945e58656 0x31c43a08c648d73 0x30e23a0c7111c82 0x26743bc48a789e2)))) (q (q (q (w 0x2c66d8bfd069a 0x175c2f28d349373 0x131c5498a0d11c6 0x161c2ba85811372) (w 0x2aa2f2c5650e22 0x552026c09b009a 0x19c42b14a0d9546 0x30ea638c6a908e6)) (q (w 0x20943ea88b305ee 0x11e442d8841117a 0x19c42394c3b9b26 0x1a342a18e1d1a03) (w 0x38763538d4c9b13 0x210c461863310b9 0x30ec460882715ca 0x169c01186339b12))) (q (q (w 0x2ac00d86329877 0x31c42d38e1d1876 0x14641fa83f9141a 0x1340058a9509e2) (w 0x3fc6d987111b42 0x13625b84cb098e 0x942319c3f5069d 0x364c10e87d30296)) (q (w 0x2dfc65b8bfd17ee 0x12dc2638e190016 0x28366c987d084a3 0x8746a487dd11e2) (w 0x17b417b8e689877 0x20dc41987c9105a 0x7bc4a24c3b9876 0x20743c588690bda))))))) (q (q (q (q (q (q (w 0x30ee61d886d10c6 0x213c42486991b19 0x30ec41c88531036 0x36cc1288a950ade) (w 0x3fc38885190812 0x197c5ed86128adf 0x244c17e831507f2 0x1a9c5b48e1d08e6)) (q (w 0x1464319856f0e22 0x13602680ff0e22 0x13427884f304a1 0x13cc3e88b7e809b) (w 0xd4410e84730fa6 0x2c5fb869d133a 0x12dc2638db31c32 0x42218ac04d0d52))) (q (q (w 0x3ae44344109843a 0x2f6e42d881d0f16 0x4244298d790f95 0xbdc4f8410997b6) (w 0x50c2b2810897b7 0xfe43388c71181a 0xe342bb851908e6 0x1aa418a8a9509e2)) (q (w 0x3fc6d98711009a 0x23045e68abe809b 0x232457285891b7e 0x10a41ea83d1006e) (w 0x328c41387951086 0x34bc6ca8db3115a 0x1c4407f851509da 0xf4455f8e7a8213)))) (q (q (q (w 0x1ea461b8b4b07aa 0x2a2c1178081022e 0xa34164821d0d16 0xc5623c8e4e845f) (w 0x34bc6d9822f15b2 0x14542768d950e22 0x2b6c084871101fe 0x67c73a422f8212)) (q (w 0x59443386ef0be6 0x6e40f789150de2 0xbdc01b8abd109e 0x162c1e18ad90852) (w 0x2fd43e587890d42 0x20e4429881b1082 0x13b4279822f1096 0x365428a8d2f09ba))) (q (q (w 0x3fc6d98003009a 0x2fd4215804d8e22 0x13b46978d950fde 0x162638880ff0a2a) (w 0x2ff40a186a915e5 0x1f4c17b8e6b1cca 0x2dfc1e0899d06a6 0x10ac5ef8cb717ee)) (q (w 0x13b42798589045e 0x365428a8d2f09ba 0x112c6d9871101fe 0x1a9c3548250845f) (w 0xf044ce835108e6 0x131c20f850317be 0x13c418a4251896e 0x131c38880ff0a32))))) (q (q (q (q (w 0x31c42b74315896e 0xf041fa83f91c3a 0x140c128804d0222 0x8bc25b84c70896) (w 0x132117c22f062a 0x3a6440384f11992 0x8bc07f87110986 0x2f7c75e8ca2809b)) (q (w 0x2ba421c42518856 0x13b412881091d7e 0x1346ca85151a5e 0x13607f8711045e) (w 0x2ff2084c4f11991 0x55465d815f0296 0x32b465b8bf70e82 0x8ec08b85370212))) (q (q (w 0xa1411281f90dbe 0x72425b8193042e 0xcec56c898f10b2 0x2ffc0ed87911caa) (w 0x213473e826b0586 0x13411485330d22 0x13638880ff1b66 0x2d442158d0300b9)) (q (w 0xb1c55e80711d8a 0xcfc6c289bf0156 0x19c10580450682 0x17613780ff0e22) (w 0x1df43fd86a11b71 0x6245b782690eee 0x1c440fa833f05b2 0x1c607f804d04de)))) (q (q (q (w 0x2a8c0388d031a65 0x9bc07f871103ea 0x2af456c4071809a 0x7e638880090016) (w 0x1e9c40380811515 0x2af457487f30fde 0x2b646ca828d0592 0x3fc1348711098e)) (q (w 0x85e23c87628417 0x393c1a8834d139e 0x1c40fc820b0782 0x13407f8711036a) (w 0x35946dc8ada80e3 0x7e46dc885c83f3 0x3c920fcc2d91aca 0x24543c4420b8cb2))) (q (q (w 0xc0c0fc88411142 0x34bc261805d04d2 0x76c19d83f91c3a 0x2a54026826f0682) (w 0xfd410586df0b7a 0x1c427880ff0a32 0xcec4b382850e22 0x1341378abd0682)) (q (w 0x36e202ec0ff0e22 0x20646b281f985ee 0x8be3f987ef0f8e 0x8c0fa8aa302e5) (w 0xedc02e803f1a66 0x14641fc8e1d045e 0x9bc134807109e2 0x13638880ff009a)))))) (q (q (q (q (q (w 0x17602581f502e5 0x2ff426e85eb18e1 0x7bc0a5817f0c46 0xbdc6b682470496) (w 0xe7c3e984090862 0xf04005834d133a 0x2f1408f8bf480e3 0x1aa4606858f158e)) (q (w 0x7bc6d6816517fa 0x1c401780471ada 0x1746d98cb70bca 0x1a741a9899d1546) (w 0x2a4c00583c117ee 0x3fc02688a7036a 0x2b545fe405d8e22 0x1794038802f1b5a))) (q (q (w 0x26746d98cb702aa 0x2c5fb869d06a6 0xf0455e834103b6 0x6d402688a71526) (w 0xed2038c0ff0e22 0x9a40ff809b191a 0x2af41a08071149e 0xd344e7899d0a4a)) (q (w 0x336c00583c106a2 0x229c0da8a9316fe 0x1c638880ff009a 0x9a40fa89bf0135) (w 0x26e07f8711149e 0x213416186150675 0x62c02e809b027a 0x273c5bf80710302)))) (q (q (q (w 0x2c1e08351069a 0x2a4c45381b519b6 0x17607f8711009a 0x1f4a038c6a71e35) (w 0x9ac5fa821d0fa2 0x2fdc34e805d04a6 0xd444ce807116fe 0x6d4549800b0782)) (q (w 0x1c4407f804d114e 0x1f4c5ed8bf480bb 0x36cc65b8e7d0296 0x18643b7887f1372) (w 0xd340388b7f00ba 0x2fdc1a8899d0d3a 0x2a4c45383c10016 0x1c4407f81b5009a))) (q (q (w 0x19f433f8842809b 0x26e32488e080bb 0x62e36886470da5 0x8be27085f30de1) (w 0x8ee305838d1971 0x9462e385bf0e61 0x9a65d28b950e71 0xa16439847b10ed)) (q (w 0x23ca18ac47b1081 0x13cc1f543b596ca 0x122c26c43eb8d4e 0x122e34b846108ca) (w 0x13863c480471081 0x2e8a08cc2a90231 0x26c4727450384ba 0x19d42394537836a))))) (q (q (q (q (w 0xd44239456f8cd2 0x2c8c3e94589933a 0xd122f2c77d0ed2 0x11dc3b1461585c6) (w 0xa3430a87d28c93 0x8f2368c77d0ed2 0x8a414682a512ca 0x1d0614e8d808e63)) (q (w 0xcea3b7c29f1b01 0x157a3c8c0f9056a 0x1aa41c58111022a 0x13e427b8bf48fe7) (w 0xe2c793839c909b 0x21fe1068e2a90b3 0x22861c1874d0e71 0x9e63a582790e69))) (q (q (w 0x46c5d4819b02bd 0x1a740e2824691c3 0x1dfa48ac14b04be 0x3bac4d488150bda) (w 0xe440c780090306 0x4540888ad492cf 0x26c614f830a931f 0x201a4dfc5d11d81)) (q (w 0x1a3c06049cf88f2 0xb8c3e34a93888a 0x2afe0048aa38efa 0x24563c25d0ef9) (w 0x12d4756837895ab 0x24dc51986971996 0x92c10e87ef194a 0x111422580090efa)))) (q (q (q (w 0x2ba434e877c95d3 0x243ae847b1016 0xe3455f89cf15aa 0x45408886a90abe) (w 0x1da440780090eba 0x1a5c1204ae98012 0xa7c15287ef12ca 0x1d8c0878113051a)) (q (w 0xf3c2594af38012 0x241c48d84e716cb 0x1df43e989290d9a 0x1ab44b08aab07e6) (w 0x20443fe867915e6 0x1df25b7c00915aa 0x1fec14e8ba39516 0x13346658cc300f2))) (q (q (w 0x33e43478c0b001a 0x1d8c2228b6f102e 0x1adc5494b6f8012 0x2445d187fa9527) (w 0x1af41e08ccb00f2 0x2e9622280090cb6 0xd1440584f31841 0x2a4c40b8af3174a)) (q (w 0x6245b787770fa6 0x1d8c3b48ad5031e 0x243b48aa30012 0x24e649c84ea9547) (w 0x2a8a5b7c4f31c39 0x1aa44c7838d08f2 0x2a8e004875d101e 0x273a5d2c42b0a25)))))))) (q (q (q (q (q (q (q (w 0x1df25d4c4f31e42 0x244b08bcd85ca 0x16fc2c8880c97b7 0x1034502861f0fd6) (w 0x17fc5d488151016 0x15940048bdb0eee 0x14925d4c5550bd6 0x2a4c201809d1d7e)) (q (w 0x202c2228f211936 0x2423c847b0ec6 0xb947344bdb8312 0x2ea45ed881697bf) (w 0x30bc004875d0ed2 0x203c5748aa30aaa 0x14840f68f288aab 0x164c2cb875b102a))) (q (q (w 0x1da43f980090b1e 0x2a8e2aa880f0012 0x2ba63be82e30fa5 0x202a5d4c0090fa5) (w 0xc4407382ff07d6 0x243b4818f0312 0x1da455f8ad51752 0x35ec3be4bdb8012)) (q (w 0x2afc5ed88190d32 0x164c290881503da 0x1fcc3548ad51e3a 0x4442f58aa3102e) (w 0x203c0048769022a 0xe2c4c74aa38aaa 0x118424c818a97b7 0x15545518bda9817)))) (q (q (q (w 0x14ac6054555901e 0xe043a9452b86aa 0x120403a8443000e 0x147c40887fd0a52) (w 0x326c67f800c800f 0x1df4222876919f2 0x1c1c70a40758012 0x1ddc35586a709e6)) (q (w 0x1c3bd89290d9e 0x48c29586c51892 0x2a2c03c89eb06ae 0x202c03a881715e6) (w 0x6243be821d08f6 0x1da456a869b031e 0x147c33f80090ec6 0x1f4a003c5550ad2))) (q (q (w 0x167c0bb81db13a2 0x1fac624804b0ef6 0x43c4f58d490a56 0x15a457987630222) (w 0x1df40048ad50cfe 0x245d140758012 0xd5c03c807486af 0x1d043e9407595e6)) (q (w 0xf045bb88190703 0xd2464d84bb1016 0x33e40068cf3088a 0x1e41ab44438012) (w 0x33e4006829d0886 0x1c4018075102e 0x243b187690aaa 0x1d63538a92800f))))) (q (q (q (q (w 0x15942b989951005 0x3021abc115021e 0x1b3c3bb86ab0d4e 0x1e423184991252) (w 0x1d8c2228af31516 0x30d2221c67f0012 0x241c3e3448181da 0x205c67c800d053a)) (q (w 0x1d8c56a877d0886 0x1c40686930012 0x1e00487690ec6 0x202c26184c505a9) (w 0x1a5c66182410da2 0x1d8c00387ef194a 0x63c08781130306 0x1e004876915aa))) (q (q (w 0xa3400485e50019 0x110c0508bfe8887 0x1f1a221c7ef0112 0x1a4440b82a51646) (w 0x1da40448443001a 0x110e004877d0fde 0x38c05580470f09 0x1f4c171830d01b6)) (q (w 0x11e43ae45298012 0x8e414685290bcb 0x243b48ad5021e 0x52c55f82468a53) (w 0x110c294826d0a42 0x243b48ad50efa 0x1e2aa87ef000e 0xf02221c5dd0a89)))) (q (q (q (w 0x115a294c4f709f2 0x151222bc6b70e02 0x454087868d0ba2 0x1d4e2fb89388da3) (w 0x1c72406c4c91a09 0x20443fe8739184a 0x24745d447fd8d36 0x1da456a85550d36)) (q (w 0x1c004877d043a 0x59e03e8166800f 0xd5e2a483571d0d 0x45408785991329) (w 0x274664b800c9023 0x342c5cb807b0ff9 0x352c15584ab1516 0x329c4e847fd843a))) (q (q (w 0x324e8c00900f2 0x3cc2f8880b0ffa 0x12c52788151ac2 0x35243f5826f1dd6) (w 0x200c68f875b0a3e 0x96433f80070012 0xd3c790435786ae 0xd5e4e883568ffb)) (q (w 0x52c3f5896716e1 0x1c17b84e51cca 0x200c03a88190fa6 0x202c23b847b0ec6) (w 0x9640038009009a 0x11ec1ab876280eb 0x19fc10e800908ee 0x1d603a881704b2)))))) (q (q (q (q (q (w 0x87435187d10f8d 0x18cc790435784b2 0x241c884790ec6 0xf0424686f48f8f) (w 0x31fc45389678c26 0x14641e987c71006 0x3fc38584f30a2a 0x1f1e35380070312)) (q (w 0x1ddc3e380751015 0x1df42a4800906ae 0xa3455440758012 0x3fc389833b0a2a) (w 0x341c40584dd0ef6 0x63c180891b1222 0x1f4c17b86e90312 0x24003826b0efa))) (q (q (w 0x30fc4e7433b8fde 0x43c3f7800704d6 0x11dc40343578226 0x1fbc003826b187e) (w 0x1f1e089810f00ea 0x229c28a83d312cd 0x1c2c279851918fe 0x200c3e3880b01fe)) (q (w 0xcec3bb86a706ae 0x1c2a48189102e 0x2ffa19dc00900ea 0xd5e3f782c30d22) (w 0x1d43f7826b0676 0x13cc28c4075800e 0xbbc5ea433b8e16 0x1e9c2678ee485df)))) (q (q (q (w 0x22ac29282ab0a52 0x1d6c201877d04b2 0x2f6c3af87fb0a42 0x203c56b89a91d36) (w 0x11dc00380750ec6 0x43c00481830c32 0x11ec401818f0312 0x14a467447a7902e)) (q (w 0x203c1b08bdb0ebe 0x2423b80750ec6 0x18643d385298312 0x1d7a3d3c47b1006) (w 0x33cc1e08bdb0806 0x1d43b18ec7101e 0x18643d384770a52 0x14a623d88030012))) (q (q (w 0x1e9e2a78bd30a99 0xd5e3f7826b06ad 0x22aa3e3c58f0fe5 0x131423048ab9c7e) (w 0x26a617b8e6a92cf 0x145428d84f3183d 0x27461818006939f 0x8a44e883570fed)) (q (w 0x273c385852493a3 0x3fc0c48bdb199a 0x14924e7c075101e 0x136c1d784230676) (w 0x200c5ed8d77139e 0x1d407f880f08f2 0x14a440581890c32 0x201c0c1818f05aa))))) (q (q (q (q (w 0x3c6c292418393a2 0x9fc0c48bdb0716 0x330a0c4c65f0cb2 0x1aac33c86cf0932) (w 0xa3440b86a90182 0x27440c18697088a 0x13b425a85148183 0xee427687fc8307)) (q (w 0x1ff603a877e831f 0x30606089cf8012 0x43c089826b187d 0x201c0c485e48227) (w 0x9ac089880f17fe 0x1864114800900ea 0x1c06085291016 0x1f4c26e89108183))) (q (q (w 0x9ac0448c028313 0x228a4e8c10f000e 0x19e435682e5140e 0x3064e880c09147) (w 0x274626084b50781 0x45408883f51d55 0x14846b9875a940f 0x4540888f1d0f8e)) (q (w 0x2435380c10ff6 0x1ff400488170bca 0x24294880b009a 0x27423e3c807000e) (w 0xcec4078515140e 0x1c385807501fe 0x202c35384f30f8e 0x7e43be45298a52)))) (q (q (q (w 0x2440c87d30d32 0x2429480c10ff6 0x363402c85208183 0x9743bf8db90ff6) (w 0x3594354875d0b0a 0x3042c48e610efa 0x1bca02cc4cb0dd2 0x13743be81f984ba)) (q (w 0x38c61b878500b2 0xedc1de87d301be 0x162202cc0c10762 0x1ddc353852989e6) (w 0x1dfa02cc0c100b2 0x1dda3e3cd070d52 0x1aa4353877f1a0e 0x3041a8899d08e6))) (q (q (w 0x1df2503c0590eda 0x1374279877712b6 0x16602c876d140e 0xef402c85fb0e65) (w 0x16606083b1076e 0x281e3be82e50eed 0x281c02c4a4f8d4e 0x17ec2948732940f)) (q (w 0xef402c8a4f140e 0x16606083b1076e 0x14a635380c10a51 0xef41d883b71b62) (w 0xa743fd45fb8182 0x1d8c67c8ad7001a 0x164186834d0bf6 0x1fea2fdcac70182))))))) (q (q (q (q (q (q (w 0x11dc3b18ad71942 0x1ccc02c834d158e 0xef41d883b70a52 0x1662fd876d0182) (w 0x15942b6855f0efd 0x14a6060899d06a6 0x1dda02ccae900b1 0x13743be805903f2)) (q (w 0x1a644908a4283f3 0x1dfc12e80590eee 0x7e42c486a90efa 0x1643bb8bcd0182) (w 0x1f4c17b877c80b3 0x17ee349846483f3 0x157c2ac81d30a49 0x293e3568a3a940f))) (q (q (w 0x8ca549c74d0f4d 0x1a5c22f42338ae2 0x13743e384728ae3 0x3041a8899d1556) (w 0x1d8a3e3c76d03f2 0x2dea551c47715ae 0xef41db8059009a 0x1f1e3e380c10762)) (q (w 0x1ccc55fc4e50fa5 0xef41db83b10f8e 0x39943be4ac78182 0x17ac35485630286) (w 0x2b1c4d986f10efe 0x3040fc899d06a6 0x1d742e08df8958f 0x379c2cb87630eb6)))) (q (q (q (w 0x1df412f852115ae 0x17d435485590aca 0x193c35a877f0bd6 0x1bbc4d986f10c8e) (w 0xd344ce834306a6 0x1a640fc89ab045e 0xec41db87c70e66 0x2afc56380c1077a)) (q (w 0xec41db87c70e66 0x1df2117c0c1077a 0x8bc3fd834384b2 0x2a8c3fd422f958e) (w 0x13cc399834d0686 0xef41db822f0eee 0x267423980c10762 0x1ddc35380c106a2))) (q (q (w 0x32f43c24343845e 0x102420684131c9e 0xedc4ce834d077a 0x36c2323c0c10762) (w 0xedc117877709e6 0x1ad606083bd0762 0x1a3c00684ab0ed9 0x1f1e24c845f1dca)) (q (w 0x14840c5822b17c1 0x1d6c13785bf16aa 0x1db40238d1f0156 0x30dc55a8785194e) (w 0x140406d80e101ca 0x2dec12681430a52 0x1f4c26e834300b2 0x1df410e869d0c8e))))) (q (q (q (q (w 0x1f1c56b87fb0d4e 0x1ad43b1847b1c9e 0x8bc3bb84f30e66 0xd441de83b1076e) (w 0x267423980c1069a 0x1ddc35380c106a2 0x4846954059845e 0x3963448a4d0552)) (q (w 0xa641568e0f1301 0x250a115c4b10942 0x27ec65c422f81fe 0x165433586bd0d7e) (w 0xa663838ca90bfe 0x279a1a1c7030169 0x36ea294c39d18c2 0x1b32127c24f0be6))) (q (q (w 0x191e15681e513b2 0xd4a35ac08f08c9 0xeae338865d0756 0x1c9c5ad822b1311) (w 0x31b2115c5bf0d5a 0x71450847c78122 0x28f45a541c58a3e 0x7ac07183129287)) (q (w 0x279e1c68af093b3 0x2dd24fdc0271d29 0x1a1462b4a1183da 0x26c60f689b0947b) (w 0x21b2551c6511311 0x11ec46d4ab5929a 0x1e455a897a957f 0x1dda563c117156b)))) (q (q (q (w 0x11142328ad5804e 0x2ba64668693158e 0x2a578c47b1179 0x332579c4cf097a) (w 0x12f40798b4b8176 0xaac14f87c5110a 0x6140d589031b7a 0x1194429813f0d1e)) (q (w 0x9c011849915ae 0x111408b877713f6 0x4fe37e88e70cf6 0x29ca0d5c25f10d9) (w 0x2a37ec6a9071a 0x29ce4fd84c1096a 0x4fe41b81ab027d 0x23320d5c3551a7d))) (q (q (w 0x1dda09fcae9027e 0x28541c583a10036 0x1f125bac5651652 0x12f43a48dbd1d4e) (w 0x27ec1af88530932 0x70c3bb800f025e 0x14bc2a88933079a 0x147c76389030a62)) (q (w 0x10944788d9316fe 0xe941bf83870716 0x23ec2cf804b0742 0x2dd4473867b022e) (w 0x2334574813f15aa 0x3474481413f8722 0x118423284990d1e 0x45c09f8ab51202)))))) (q (q (q (q (q (w 0x2b545ba88e7088a 0x2afa09fc8cd15d2 0x70c0b843338666 0xf3628f85511266) (w 0xaac3e284c5157d 0x126434b88531b7a 0x45c563846108ca 0x4fc45e867b088a)) (q (w 0x233457488e715aa 0x2ad62608c828aa3 0x22f42a883331205 0x4fe4668ad5027e) (w 0x21b412c8ad710a5 0x4fe4668ad5027e 0x62a199c48f0175 0x34a247c2ad0b8e))) (q (q (w 0x34ca067c0cf05a6 0xa9468940238046 0x250c54f889885a7 0x154641b88e71ab2) (w 0x1ad23bcc38b0ef1 0x2e471046b586d2 0x167c025877706d2 0x1f1415585508173)) (q (w 0x2d0434780c91206 0x21401480ab10a6 0x368c496804108ca 0x97c3bb8369011e) (w 0x111443680b9106e 0x233409f847b117a 0xeac4ca40b988ee 0x11dc466813f0b32)))) (q (q (q (w 0x154625e84628193 0x164c3bb80a71455 0x371c47848998716 0x11dc4668899132b) (w 0x29144814a2b8172 0x28ac4364a9f8f8a 0x365c00a8eb09457 0x27ac4a685310a5e)) (q (w 0xa7454f40158d12 0x267476c4531853e 0x119425d836916fe 0x2064679868f0692) (w 0xda43bb4819888a 0x34c41894a9f8742 0x17ac31e81db041e 0x16f454f837f0a9a))) (q (q (w 0x240c38c852b0d8a 0x14c454580791032 0x1a8c10e8c23002a 0x23c443685690a3e) (w 0x9bc44c804b110a 0x2e412984fd11f6 0x11dc46684450722 0x20dc2cf80c911ce)) (q (w 0x30143bb40159456 0x11dc466801510a6 0xdcc68d401595e2 0x32604589668173) (w 0x1c6617282550619 0x324055801d0699 0x38c670481981ea 0x259e3838bac9133))))) (q (q (q (q (w 0x1fea515c5db1c4d 0xee426c4a9f8032 0xe1c0054abf875e 0x2d843fd4ac7933a) (w 0x2c9c7258e510d1a 0x2fd2574c61915ab 0x2dd624483f707a6 0x1264255896508c5)) (q (w 0x12d45fa49658896 0x10ac20f8bf49747 0xecc2648cc69753 0x7660ec8064979b) (w 0x38125e9c27d0601 0x1acc5364bdb81fa 0x1d2c3a6873b09be 0x1d36549873889bf))) (q (q (w 0x2a5470c8c8317e9 0x10a45fa4a93836a 0x13b45d44be1883a 0x2fd25d4c5150a36) (w 0x2ea425c81090992 0x13b45f04ba981ee 0x25da5ffc5150a36 0x145a601c15b0606)) (q (w 0x2ef46214c0b9552 0x139c27483311302 0x2b043e582f905e2 0x1ab433c8961078e) (w 0x206c2ba884b107a 0x2ef64278b1b1092 0x2ef65de804d10a1 0x2ffc54a8ab51745)))) (q (q (q (w 0x1c4c610c0ff1747 0x30d601b8dac985f 0x30ee31d81fb0c2d 0x11e4420842f18f6) (w 0x2a5424c86cb0b7a 0xc0c356899b17fe 0x210c38984fd0dd2 0x2ffe5de8c2f00ba)) (q (w 0x107415b8e550c89 0x24bc346889f1c32 0x18643898bff10a2 0x227e3f78527177a) (w 0x3892497cc4f0c79 0x24e405e84b305e2 0x24cc0dc8aef07de 0x185c23e89611b76))) (q (q (w 0x18f420e8be10bd6 0x16f42e485cb0c8a 0x20f414686cf0d9a 0x1ab427e86e91096) (w 0x185e424869f10a2 0x31fc2de83591081 0x2aac2f584dd0c7a 0x3fc19e82d912c2)) (q (w 0x210a1acc5750e26 0x211c30b83591842 0x2d0402688510e26 0x212440d8575113e) (w 0xdc01588a086b3 0x36b44708ae10bf2 0x20e40a5856107e2 0x8445c1878904e6))))))))) (q (q (q (q (q (q (q (q (w 0x212c3f7835903b6 0x212440d85751b66 0x9ce44f8b41108e 0x9cc4278b5d1071) (w 0x212440d889f108e 0x310c0cb8c7c84e7 0x20e20cbc67b0b86 0xce21acc7cb1236)) (q (w 0x37520e6c6f7039a 0x2f7428c46178442 0x3cc5a68e288c7b 0x191661d8644913f) (w 0x211a26fc4df0f4d 0x266c19d48a19476 0x1e225a6c303108a 0x2b8c1088849186a))) (q (q (w 0x2102108c7ef03b6 0x11dc4224bbd88f2 0x7ec55e8e5497bb 0x2ffe04787fa957b) (w 0x3086222869308ca 0x11ec422899b1745 0x279e35489e69747 0x30be75685d31459)) (q (w 0x162c40d8ea10ff5 0x30ee2b288411e0a 0x1d7c1c58b750739 0x2fd404783bc9887) (w 0x347c64387ef084a 0x39442ba881b1dda 0xd9c6848c431092 0x2fba61dc5651876)))) (q (q (q (w 0x368c3fd4c438096 0x1d7c6218b75189f 0x2d145938e851c92 0xdcc3fd4b279876) (w 0xd3c6134b459842 0x30ee48887ca9843 0x762621c47b1089 0x10bc72841d9880a)) (q (w 0x111435a44059e0a 0x11dc10588430ff6 0xfd45ba8417108a 0x210c40987fa98af) (w 0x210423d8479108a 0x11dc4214c5798ae 0x38644228eaf18c3 0x2f744214c5798ae))) (q (q (w 0x105c6bb8bf498db 0x31b42028bbd191b 0x101659383d31086 0x211a636cb750ebd) (w 0x32345ee4c979c36 0x31b61e98c6d1086 0x2fd2653c6a91e41 0x210c22284b50dfa)) (q (w 0x210423d8479108a 0x210a636c3d318da 0x1c246544cad88f2 0x2ddc1ac88529973) (w 0x111442883d317ea 0x2ffe5ff8d1e86b3 0x25dc37f85eb1e3d 0xc0c07d80ab0642))))) (q (q (q (q (w 0x1fec1bf871b011e 0x214c3538c2719de 0x211c2df851f170e 0x213c21d804717fe) (w 0x21441e98b750812 0x212434d840518ae 0x2ffe24683b918da 0x17ac4de8f1f1035)) (q (w 0x1c240c086f502b2 0x212434d87ef16ce 0x331e59b8b22937b 0x214c664c4e50a01) (w 0x147c663883b137a 0x23c3e58d1f108e 0x20e442484710ff6 0x1264204837f0f56))) (q (q (w 0x3ac2468c6d16ea 0x21445ff84330f12 0xd6425e87ab09fa 0x1ad43fd40eb98ae) (w 0x210c22280eb0416 0x2dd423d84771082 0xbdc58d896081d7 0x20e41acc7cb10a6)) (q (w 0x2f841fa84450dce 0x21441e984b517ea 0x3ac4228c6d18ae 0x20e46138358937b) (w 0x16fc64b827286b3 0x331c5c3883b0b7a 0x1fec67787cb10a6 0x1eac427884908e2)))) (q (q (q (w 0x12e441c83590732 0x31fc20b8bf5091a 0x26f442184791082 0x3ac42285090a16) (w 0x21441e98b750812 0x3ae636840518ae 0x1b9a139c3290199 0xfe41fa84058cce)) (q (w 0x142e1728bf888e3 0x2cda4dec51f1715 0x20e25bac28d1d2e 0x2e1e3e580bd198e) (w 0x272a5c5c4e50f95 0x26cc42749cb8826 0x2bdc0a58e6497f3 0x315e0758c4e97ff))) (q (q (w 0x315c1d1859f17f1 0x261a5fcc8490096 0x2ffc40d49878b3e 0x2f72636c59f1092) (w 0x392459388431626 0x325e7428ad50716 0x325c56a87bf17b9 0x21223dfcb271086)) (q (w 0x206c0d185750a46 0x24240da41a38aca 0x2b1c5894ce9908a 0x33a470584c70fde) (w 0x37ac35d8ae9108a 0x325c34685d10346 0x11dc3df8ad50fde 0x2f720d1cb271086)))))) (q (q (q (q (q (w 0x2af23dfc7fb0e8a 0x321c7574abd8e1e 0x1efc4214ad59a12 0x17ac3d347bf95aa) (w 0x2fd420b8bdc95ab 0x2ba60758d091086 0x2d663538c1316b1 0x304e38286a71c69)) (q (w 0xe7a64bc04d1075 0x210c68f8367153e 0x2ba41c38c9717ba 0x2d6254fc3af0772) (w 0x3abc6844ae98e0a 0x325c4228a9f18c2 0x3c4c5b08058953f 0x27bc5fa84490cee))) (q (q (w 0x2004291858f0c16 0x1efc427868d0716 0x2a7a4f7c6b70d4e 0x2ddc7574b59962a) (w 0x1e225b0c4451a12 0x229c06d80fd1642 0xfac38182d91832 0x210c23b884516de)) (q (w 0x213c4f78b5916c2 0x1f2a4f7ca9f0f7e 0x27bc4298b1519a6 0x1efc4278b5983e2) (w 0x74c2af4b61953e 0x1aa41c585230b1e 0x12292c6110a4a 0x105c5b087fb09c2)))) (q (q (q (w 0x1f2a270c391070e 0x1e2473084dd1c62 0x3864429884f153e 0x27bc29288011092) (w 0x1efc4278b590f7e 0x162270c4e1153e 0x11dc4218d1f011e 0x1efc42784e1108a)) (q (w 0xb94490850a89c3 0x157e34c8839162a 0x184658a86f31071 0x1374123814318e1) (w 0x20e458a82e50c22 0x157c58d838b0bd6 0x1c0c5d4455f8c32 0x38c42287ab0f12))) (q (q (w 0xe82308c0e701be 0x165c0bb86f39782 0xc440ed81ed1036 0xb8c12381430c22) (w 0x20e458a87cb0082 0x157c429838b0ff6 0x8841118d828f7f 0x784123824b029e)) (q (w 0xb8c308831103d2 0x20e458a87cb001e 0x214c425883d0ff6 0x1efc424869b0abe) (w 0x7862798c1a829f 0x325a2afc44518c1 0xda41cf414f829e 0x210c62b87fb0082))))) (q (q (q (q (w 0x18460a7884508ee 0x18441c38eaf189d 0x53c42284771086 0x18463538ba0829f) (w 0x24242178e190a21 0x1efe0a7884f108a 0x248623b8c4f1085 0x11dc4908eaf1085)) (q (w 0xe1c23787bf070e 0x2a745898db29243 0x1b8c41d828d0f96 0x24842eb804d098e) (w 0x213c4848a9301b6 0x19024f7c845029e 0x3a940ed874f15aa 0x2a7e34c8a9d065a))) (q (q (w 0x101c1aa806914dd 0x16f43138789175e 0x1f2c1758a9f1132 0x3fc28f883b03ba) (w 0x164c40d8db31092 0x132c39487ab0b3e 0xf9c27882cd0986 0xe4442589ef17ea)) (q (w 0x13845a088470346 0x36c2178ce91242 0x53c42789091526 0x13cc3df4069908a) (w 0x1a442986a717b2 0x1a60a7884f108a 0x1fea0d1c2e51775 0x25e42228eaf1922)))) (q (q (q (w 0x189e03484771086 0x1a23dfc6050c21 0x189c3df88531716 0x30424bcc14f109e) (w 0x11cc3fd86a918da 0x214c20c892105ee 0x53c42786270f7e 0x1efe41c87cb12f2)) (q (w 0x206c2cf8bf90e51 0xebc490884917fe 0x13740a7884f0832 0x214c270883905ee) (w 0x189c3df87cb09f2 0x13842c9885889c3 0x213c31384190fde 0x13e4308414f829e))) (q (q (w 0x157c0a744e18c0a 0x16344f3406980d2 0x157e0348314829f 0x1b8c1468b151539) (w 0x20ec5fa80db0bae 0x38640da8a930f96 0x157c4228909009a 0x2f84288455f8c32)) (q (w 0x1c0470c84f30686 0x157c4298c430c23 0x14522afc0691082 0x2d9a313c51901d6) (w 0x2b1c1cf47bf8d4e 0x24860478af49213 0x1c4c4bcccc71075 0x1eac423822b109e))))))) (q (q (q (q (q (q (w 0x1f2c42880c90bf6 0x27c409801d0c4e 0x20f441c87fb0146 0x1a6459384451096) (w 0xc7604f831c93cf 0x2fd426089ef8ff6 0x279e4f384f109da 0x214438589790f55)) (q (w 0x204c3138839098a 0x1fec05189ef0f96 0x25e64f3885309e6 0xc563fd80410629) (w 0xc5618a89791089 0x3c403980eb01a5 0xa3459b81db009e 0xd1607383450622))) (q (q (w 0x211a4bcccc70f55 0xeec66a86cd1bfe 0x9c4262804f16ea 0xd1442280fd0156) (w 0x2c541718303011e 0xd1641c89790cf2 0x36406b84850161 0x1cf4395872300be)) (q (w 0x38c0ef830d0546 0x25e405e83450f12 0x92c32882210446 0x212c41e8b1505c6) (w 0x17e41c869d001e 0x2d140b2811b108d 0x8841118dd503ca 0x212c41e824b048e)))) (q (q (q (w 0x2e8a058cb270d3a 0x58c0f7884f0e12 0x2c417b8853048a 0x2ac1298977006e) (w 0x2c9c02f883b01e6 0x1fec0078315011e 0x1bea06bc7cb1072 0x1c242ff8acf08de)) (q (w 0x10442df8e7281b3 0x2d1442380d9109e 0x9340a1814b1092 0xb6417b885301ae) (w 0x25dc00780370162 0x20ec07980ab04a6 0x1fec04787cb00be 0x2c9c41c869d062a))) (q (q (w 0x10242068b4c806f 0x17ac717852e8163 0x2c4312861f02ba 0x211c42785a90b7e) (w 0x52c4248b4501b2 0x20ec69983910286 0x23c055805f12ee 0x2c9c33c83150ff6)) (q (w 0xbdc42986a705b2 0x211a06bc7cb1072 0xabc07589890776 0x212c0ed81e700e6) (w 0x211a06cc04f017a 0x189408b85bf0172 0x25dc05880d902be 0xbcc17680370f12))))) (q (q (q (q (w 0x93432882f710a6 0x3cc055825301ae 0x23c3e5805f1076 0x20e434e83150ff6) (w 0x213457d40b1964e 0xcf403982c5085a 0x2c442787090422 0xb6417b88530d4e)) (q (w 0x3cc05589770fde 0x23c3e5805f1076 0x1e240278839062a 0x14ba01bc7fb006e) (w 0x2d14423811b0b96 0x194c11082231baa 0x25dc01b824b048e 0x20f407980ab04a6))) (q (q (w 0x1a74047800f1096 0x17c41d86791072 0xc543fd87cb164e 0x1b342e58846806f) (w 0x88c6ea82ad168a 0x92c12386510442 0x1a74425883d15ee 0x266a058c6791072)) (q (w 0x1c2c31340b988f6 0x310c06cc4f301af 0x25dc05882f710a6 0xdc3d580b90156) (w 0x20ec41c808f001e 0xc543fd87cb00be 0x21444098c42806f 0x49201bc7fb006e)))) (q (q (q (w 0x62c2f886b11b6e 0x213c2df8b551476 0x147c5fd881b130e 0xe7c1bf838b1092) (w 0x126407588471682 0x313c68f836910a2 0x2c9c01b884100d2 0x1fec007808f1072)) (q (w 0x243a01bc3151096 0x14d202fc7cb05d6 0x5a422f40b1833a 0x13b42788bf48173) (w 0x49633c89e281d7 0x2eca0aec6bd19dd 0x1c0460e41638e12 0x2f440eb89e482cb))) (q (q (w 0x144a0b4c6b70df2 0x1c040b4419d81ee 0xb940a041df8d1e 0x3d40438bcc8283) (w 0x841ee837683cb 0x210404487b483cf 0xe2c2cb8c088423 0xe2c37942ad8096)) (q (w 0x1b4c6128250855f 0x1a7433c8a8b00f6 0x9461558259043a 0xb1613e81a51d39) (w 0x1a1422c86510231 0x7e00f83e48233 0xc5643a82a50f6d 0x1dea09bc695026d)))))) (q (q (q (q (q (w 0x30440a433d80b2 0xeee23c88b8868b 0x110a1eec44913e9 0x1a5409d800b06e2) (w 0x1036049802887cb 0x1a5409d83710a89 0x10b626686e48823 0xcf2221c47910e5)) (q (w 0x2b243c644598126 0x1e5c07187d8890b 0x1a4c756853c8a6b 0xfcc23f89dc8b53) (w 0x25f437681bf0c3a 0x1b0c5c786990616 0x24a43568c2b079e 0x32da2e5c679053e))) (q (q (w 0x1b12358c4b50982 0x7ac16946d3853e 0xcf42c983a08de7 0xe92395c99d069a) (w 0x1e361b0877b884a 0x26fa061c5e30185 0x20f62e88a2d1aa6 0x276a423c65113a5)) (q (w 0x2a9c3668d99079e 0x11fc35686990cf2 0xfcc33c86ad0d9e 0x207a426c9611556) (w 0x1fdc43b88810532 0x13cc4e8822e8533 0xe34401847b1016 0x203c2ff898f176e)))) (q (q (q (w 0x30440a811500ea 0x1d745db880e9007 0x200c403847900ea 0x30440a81150012) (w 0x3dc65540c19226 0x200e3498c8a822b 0x132c346870302d1 0x193c55286fe902b)) (q (w 0x66c36649878d56 0x317a0cdc2a30616 0x1b441a2498f85ca 0x204640883448da3) (w 0x3b6a4edce831c99 0x3bac1a249e38986 0x21fe43f834493cf 0x1b21a1c4ef0685))) (q (q (w 0x3c4659406d830a 0x27d607f833a93df 0x227254fc6851bb5 0x11142fd489d8d42) (w 0xbbe35082ee8bf7 0x10b2238c4f908e1 0x1a0c397442d8d1e 0x2a963878e3a8e5f)) (q (w 0x1d62564c70f1cad 0x108c646475984c2 0x101627c8404959f 0x1dc208cc2610231) (w 0x166433047718b5e 0xade38782b68cc3 0x21621e0c3c11371 0x15ac47048598222))))) (q (q (q (q (w 0x22ae0ad88aa8ad7 0x3b0a470c57918a9 0x1a146de425784ae 0x2a4634f8a909373) (w 0x362a0a0c25b0281 0x1c3429b4ad58d46 0x140e17085028a6f 0x30924a1c6811285)) (q (w 0x98c2e54af58d46 0x8ae2bc822a8b97 0x9a2451c6991145 0x72c03242699726) (w 0x23ba037c07300de 0x1f6a0e5c8bb0ae6 0x239257bc7dd0ad2 0x259a593c8ef0ad2))) (q (q (w 0x15cc4314b41885e 0x15b44774b4590b6 0x3fc63f4b5991fe 0x16b47914b618e26) (w 0x156c0e38f2a96eb 0x1af476b4b8b8c7e 0x2b8c4b34b8f8e0e 0x280c0e3855a9743)) (q (w 0x101a5d1c6a50cd6 0x15cc3de4407883a 0x161447f4bb38f6a 0x16143f14bd19176) (w 0x2c19e4bdd8faa 0x4940cf89ea97c3 0xf025fcc6790552 0x1de40a78d7706c6)))) (q (q (q (w 0x26ea5ffc6190a92 0x351c46849bb8302 0x82c0b44c19919e 0x2f1260dc4f30e06) (w 0x22ca60ec429083a 0x6f40af4c2588f2 0x310e23c88ae837b 0x313e2c7836b0a85)) (q (w 0x9de13b82750495 0x1aa4291858f129d 0x315604688ea929f 0x315e27987030a29) (w 0x317e25a84c11c9d 0x4ec0988e431715 0x31d429186a90ab2 0x2e2e34a858d145a))) (q (q (w 0x3752630c0e919c1 0x88432882450336 0x10ac5fe42458446 0x322e67c88c298db) (w 0x13b428984311849 0x31b2646c0f70996 0x7a420a4c6d883e 0x1cec4c085c10ec2)) (q (w 0x1bc435985f50c9a 0x23a444b8bb112fa 0xbac476806709fa 0x2cd41c888f10fba) (w 0x21ec612805511ba 0x13c45fe83c30e22 0x31b4289851b09ba 0x132c7038c57191a)))))))) (q (q (q (q (q (q (w 0x13c4289405581ee 0x1546454067883e 0x3de07a8ad880ab 0x14442398423069d) (w 0x10563368663075e 0x170613180e31539 0xb24167887b1092 0x23c43ee80f7051a)) (q (w 0x193602a879b0d6e 0xa3416485c110f5 0x13cc3ee88f101ee 0x263442480550f36) (w 0x3de2658ced0c9a 0x3dc5fe80f51a5d 0x334a07bc4cb036a 0x23b40f8886304ba))) (q (q (w 0x21ec02a879b0e1a 0x3dc38188f10e22 0x3de12e89e080ab 0x91a02ac0550fb9) (w 0xc172824b048a 0x170612c8bf8848b 0x1462326c4710a31 0x82a331c51507a6)) (q (w 0x3f46e74711869e 0xe741ec87288e77 0x21261fe80c48ec3 0x24622fdc3730bf5) (w 0x1a6c2ba88978296 0x2ec64068ac6931b 0x1bdc43580f71205 0x8fc31a862d0cb2)))) (q (q (q (w 0xb5411282810432 0x5cc0ed81a5058a 0x8e44dd88171b3a 0x33dc181808d025e) (w 0x220c43582e304ba 0x974184823881ef 0x39dc47741a585c6 0x1a9c2798ca90dea)) (q (w 0x23fc48187071446 0x4ec4728b21065a 0x3dc41a81eb034a 0x36c435825d05c6) (w 0x220c3f280fd0f42 0x2ac07a87c301fe 0x11dc46c40f7811a 0x19d454641a581ee))) (q (q (w 0x29544a642c59242 0xb5612c867f13d6 0x3702184c7091759 0x11dc465462d8716) (w 0x111c25a89368c6b 0x29562608cc28ceb 0x17a20e4c1c90425 0x72432086430a72)) (q (w 0x1bec3338ed308ca 0x1c1c27a86051a6e 0x52c12341c9883a 0x111437e88ef0427) (w 0x220c41a87e505c6 0x94c435826b04da 0x236433a8a551afa 0x7244ff88fe8a73))))) (q (q (q (q (w 0x35f434b809105c6 0x36cc41a867514aa 0x1f0c06f886b1106 0x236466184c51106) (w 0x1c2c53b863c8393 0x205c27a81c901fe 0x19d452a8d7d0122 0x7263f2853911b2)) (q (w 0x24405582c50ed9 0x2262162c5390d2e 0x220c3d0863d85d6 0x240c16280ff01fa) (w 0x236441a8db30392 0x97454e41c98fca 0x1b9a333c883058b 0x199c48186a70252))) (q (q (w 0x3fc28689bb12c6 0x1cec3d080dd102e 0xa34278886b0f86 0x37465a80aa81bb) (w 0x72456b84451926 0x330c26285390fca 0x236433a8a551afa 0x11ec45d40dd8122)) (q (w 0x1db206ec0dd0393 0x349a06ec0dd180a 0x1a5c04889210036 0x18d606e86348a73) (w 0xc3413b81990209 0x1a7407383110a06 0x764638419985c6 0x275c47784f1070e)))) (q (q (q (w 0x13c0a1814b00de 0x22643d082470862 0x23646d580f5106a 0x8a447b80bd0332) (w 0x1f94171876d0082 0x92c1118dd48333 0x2c8c1588291048e 0x1a7445288f7106a)) (q (w 0x692148c0df05c6 0x6643e1829104da 0x1db43f2800f0082 0x23620ccc0dd1196) (w 0x6943b642918c6a 0x12c06e88cb04da 0x1ae0358102834b 0x349a158c65b1801))) (q (q (w 0x11e445d45038cbe 0x37446581a50ccf 0x1cee3b2876c834b 0x1cec441819910d5) (w 0x199c14881a51b66 0x3da0ccc0dd1196 0x3de0cc876d0146 0x3da0d2c2e31131)) (q (w 0x18d446c8199014a 0x66616f874c81ef 0xa4633d8569175d 0x16fc11f811718f9) (w 0x1cee2cc8ac48c6b 0x210a3a6c1e3180d 0x229623b8817806e 0x258e5fa834f14e9)))))) (q (q (q (q (q (w 0x211441d899b01ad 0x2956383893c81af 0x2112169c1f105a5 0x1a45de4845914a) (w 0x205e40b88a590a2 0xcf239bc7370e8d 0xdbc23047479532 0x7f610481fc86df)) (q (w 0x258a104c65b0de9 0x228220fc42b083e 0x96c60a48a18d5a 0x16de34085b692c7) (w 0x2a363098a030dfd 0x2102562c69318e9 0x137402f4bad995a 0x17842d4405f8d32))) (q (q (w 0x184627086108bc3 0x13c402f855f10a1 0x2eb202fc4f310a6 0x4cc2d3455f806e) (w 0xc225d7c53d0a8a 0x189a5fcc20d0b2a 0x3006422870709e6 0x1f2c4bc861110a1)) (q (w 0x211441c8c0101ea 0x20e466388a48c23 0x20ec01b88430f56 0x229642280f50f96) (w 0x20e41728b150619 0x25e659b861110a6 0x1eac4bc80df0f95 0x21143868a9292f3)))) (q (q (q (w 0x2ef45d88b129527 0x1fbc26484b901d6 0x2a4c4288979108a 0x32b2075c0371086) (w 0x11bc28947ef806e 0x1fbc420842f1626 0x20ec452884501d6 0x1fec007824481d7)) (q (w 0x1e2469b870d10a2 0x212c3e581a500be 0x214c58a88390d3a 0x206c422805d0c22) (w 0x17641d80eb006e 0xe2c2c98d0119a1 0x30ec41c405f8d52 0x2144389862709ba))) (q (q (w 0x266c60088531526 0x211427e805d0606 0x36cc69987fa80bb 0x20ec42284fd1336) (w 0x2282075c83904ba 0x17442783a50b3a 0x12bc0128db3007e 0x3ac3fd80870f56)) (q (w 0x20ec422804d10a2 0x11e4420883904ba 0xd62075c0371086 0x105c7108bf50732) (w 0x21040758acf0846 0x1fec01f802308f2 0xdc026884310a2 0x13f44cd825300ba))))) (q (q (q (q (w 0x97441d88451b66 0xf4423040239072 0x8c06c885281d7 0x20e412e899b1076) (w 0x2c82011c84509fa 0x1f2a06cc2e301c6 0x157a122c83b197e 0x107a1acc845159e)) (q (w 0x214c35388450862 0xf4606c87ca8733 0x13f406b83990f12 0xd64429884509e6) (w 0x8c02e884f1072 0x5761dc815c81af 0x2ea408082450f55 0x214c27988390a32))) (q (q (w 0x1eaa080c0d7108a 0x14fc1ba4245970e 0x30442f380290ce2 0x5b40b786e70416) (w 0x1cc20082710402 0x21c02789d70156 0x12e45fa87fb0072 0x3f428982450992)) (q (w 0x2114279805d006e 0x1c2c41d86c310a6 0x35c42288530202 0x213c1e888388203) (w 0x4043c4802300ba 0x4045a6883a8203 0x214c42284fd01ae 0x2144026884481af)))) (q (q (w 0x3643c4410181ae 0x20ec31387cb01fa 0x8c42788390202 0x214402e870309e6) (w 0x35e429884501ae 0x31c43e581431af1 0x17ac06b80231072 0x8c26e8c3a8047)) (q (w 0x8e40b80d71072 0x4064b082f70f95 0x20e4011881701ae 0x8c58d81008047) (w 0x35c40b805d1072 0xdc1c58bac8047 0x238046 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,8449545644995674964101),(3,1573027),(5,119860593524869),(6,10470064156),(8,3837233546495422439429),(10,139654150996065),(15,40546241087151246336802813209816236200),(17,15503622196),(25,31434764786843090300485639),(30,8301940153461960220805),(36,77078356160951919358484642),(38,16980385985),(42,1139537164662710374),(44,1081457),(46,16174710836),(47,1085498367583961289),(51,1013430876330262673),(52,139101711269940),(53,8265082702908995412124),(54,869289845570257029),(55,7674773364157073948808),(56,140202833756358),(58,1335399),(66,1031441426750709908),(77,68726725247027),(88,35062833733974058477264941),(89,9039904516195933970589),(90,1153060607929073883),(92,73752592523266994566611093),(96,140200686117036),(97,9445872497405053116589),(98,8892375602350102446216),(100,123709353918621),(103,5111711971772587458231506138464396),(107,12080627764),(108,4169256925424154566673),(110,138552760770684),(114,4612194980714376503341),(117,990909030037299348),(123,16912916604),(128,6641399892414973796404),(130,307041168527758110209454997532),(131,10773348923201055662084),(132,1153045213557817489),(133,2398355983549021290525),(134,224307217989731),(137,117110941851811),(138,77077913344508114605678737),(140,4612194960922965811241),(142,382836208453361669),(146,69827377856572),(147,106115020071048),(148,77380661420849020725223623),(155,8892375604550803300525),(156,8707908163811694452869),(158,810742502202318980),(159,139649050722388),(160,4685909879623900274705),(167,132506655170767),(168,262460819745340580137078677510),(170,11678318759),(171,15436415143),(172,15436464295),(174,77380661402831324217852123),(177,9408924972110560370878),(178,1148557009375371469),(179,14647097636781151133702),(180,633902378470275654318923940002),(181,90713400713236),(184,311994743918519647700338982956),(191,69825297104947),(193,1153045214363558048),(195,64874877460518),(196,1004375293194903607),(197,68726725247036),(198,35737819324447),(199,9076834035889151320264),(200,4538430527368699109414),(201,102266259734690),(203,572019281996062765),(204,1416257951662916387425514779747496922771210284),(205,37783433390964441904250925),(206,8302034753246813462673),(209,6973441252752773013536),(210,2398328961400695939089),(213,7268539639229965475876),(214,1157565308946088000),(218,140754468741339),(221,508963937866604583),(222,2393581841686059310781693809704996),(226,292185285143143903719154114592),(228,138551887888481),(229,1135033563357347945),(230,348491517940618170736226026941536013877432),(234,131955690741872),(236,1958031),(238,4685765759487485222944),(239,631425893670518139329705582754),(240,9408979020254428274894),(242,123708816728197),(243,116561655931021),(249,277330607695589446404865884176),(252,8859410495),(254,1085469776657268881),(260,9445881518900643741918),(261,16443490502),(264,900801843922632732),(265,463904850238169129),(267,14228160585),(275,12081062043),(277,314474553264290113420328976413),(278,544757996422839463842226282537),(279,1148541614937571521),(281,4685981958111276490793),(282,11274756136),(284,846777897163456660),(285,1148545463832297679),(289,626465669077027716290032435348),(291,34088619008038),(295,4686036006805034360880),(296,2535581006038571652189612952322077),(299,454896551404675113),(308,980486294325943126886036389920),(313,636359517689497836690741559436),(315,531458295094247479),(316,445108944398547324652849686289373655826470),(319,1108009217485824201),(322,123158725656640),(323,34154552751089623146684445),(324,9445881518899099820187),(325,1022421581635739802),(328,59380540940356),(332,631419243692845806467982819368),(342,8523422699330576130180),(343,1044962120633196680),(344,1130504673687797908),(345,69218419633349396719222920),(346,869298643609600157),(347,626470506366834265832541364386),(350,1139514621251829917),(354,4685765761687045275679),(358,1153045214430617801),(360,103913848496181),(361,4612194960923167006737),(362,262463237633904823839481896966),(367,572022031244599355),(375,69826370822199),(388,77077913376038258994585776),(391,851216067862069280),(394,7822284264151601283133),(395,38387748627738325342937126),(398,120960574365829),(403,8301994206005149368453),(406,4685765759487552249885),(408,309519165997544756919495245870),(409,14832582811),(410,9445881521099197178046),(413,1148541613997826208),(414,1966212),(417,140204712927451),(418,1966243),(419,1080933736537448515),(420,139102986608788),(421,138554573168781),(422,13221773444),(423,126457663258823),(424,14161297540),(425,1859716),(427,139101174259764),(431,11953868503918762827780),(439,990909029768396933),(442,1026937276964864197),(443,954875284611965060),(444,1026932878649892996),(445,1026937276696404100),(446,564564738657305821257787383944),(448,4870512445942674137117),(449,1468216364308684806),(450,1468229558850871302),(455,15436906723),(461,38387748699819012279222310),(469,15369789653),(470,15053020595190753755202),(472,13758644356),(474,131948576833584),(475,13892862084),(477,131954818023509),(478,14698168452),(479,531488534885449778),(480,68010121061592715355881574),(483,37783433390990833404936269),(484,307042076661112990063823175724),(486,171521921312983163427853515566111798018092),(494,9335160520960953245874),(497,130302598054029),(498,76473007717344430653874309),(500,4353900032388126875727),(501,140204712927422),(502,153825576576400220382518374987587110961168),(504,463926292258414633),(510,9445746390018014355616),(514,1153061708312993990),(515,72846562295392469364818062),(518,59244043621148172366184581),(519,1080973868241920017),(520,8707894651364148945029),(522,77380513756812893629415629),(525,8043721778971679006760),(534,9335178530960543686844),(545,109964048375872),(555,1148557009375502524),(556,131953543323797),(557,9076834034239279841480),(560,120960574849172),(563,1008923427472842921),(564,77078356138425126470566036),(568,140754602827983),(576,38386973733881740836397085),(578,1080969473349263401),(581,623989487504961895271482228884),(583,563012082002665501),(585,8892235975917911220360),(586,9076883578784056991945),(601,2150173130585465956269840052797468),(623,11601985144106664103406267694465610470871787962434),(624,140204713058511),(625,3579082725451138072607),(637,1144037465621504206),(641,950360688592978068),(643,116011966939273),(645,572024230267854903),(656,11275370536),(658,9372026984762030276809),(660,5111771407403501709985382783303876),(661,64380760693730304969900069),(664,76774648804329548205760565),(665,139103322153141),(666,1008885487811174433),(667,76473450434700799079153736),(668,959367887847497861),(669,77078356151918331220476061),(672,1062977070777794724),(675,4686036006804967137335),(680,9002997513400737833108),(681,4058752127206894788649),(682,12886237286),(686,1044962120431427623),(688,495452590638030889),(693,35062649252997781944344614),(695,14899790003),(696,990909030104334517),(699,1148557008704381135),(708,135254829711492),(722,1049465172316979241),(724,71335183677961896652873934),(725,4612100383681993441335),(728,9408924972109151125670),(730,68725584339004),(731,563017030409134125),(732,8302030241949530955840),(733,1080922741421121609),(736,572025875844210733),(741,38388006918186353922916405),(742,277331515939669825596911108140),(743,77380144848943670346965168),(752,574473397570499608220744130733),(754,13422854229),(755,1135039063399170220),(756,1135037413527748780),(760,4169432591651031146543),(765,125908376780933),(766,13503584177088541343790),(777,1080995317645164718),(778,3578961117264539475999),(779,2150098842696874520912291057254404),(789,631425893670518123384370798754),(790,1044962121103253649),(792,15099961385),(793,126457864585415),(794,40545186282995102912003891695251677285),(795,279808000370424893023302664236),(798,4685765759487082487825),(802,5192925804921273141655915116216513),(803,20771662175344479269669931797312577544),(804,14228160609),(806,9445881507354227892384),(816,631425893485996649898248151202),(817,1153045214564819104),(819,138551887888469),(826,123709756711093),(855,563013732344258651),(856,8302030245798761267240),(858,1098995421161267333),(860,4686022498755535036447),(864,9076897086833690108082),(866,4612172464368527114300),(867,4612194960923167137824),(872,139103590449315),(873,37782916828106974120386613),(876,19608465858292478390265315173784240169),(881,1153060608667254972),(883,140201827098822),(885,572024229798355023),(888,69826371108926),(889,4611978783192244264977),(893,1153061708313116862),(894,127008694223055),(904,1103508367442821320),(908,4685765761687045447712),(910,1787965337157812228),(911,563017029805318204),(912,563009332753956893),(913,1823994134176776196),(914,31435797804513967284232230),(915,69827377856604),(916,70126110207823587592184006),(917,1040442025713926276),(918,3219749),(919,68726725238869),(920,604170356437490911234453151805),(921,1008926177124515936),(922,1769972931565568044),(923,2150158272584468679683760567369732),(924,1783483730447679532),(925,4888637661339185843954704729768072),(926,1819512527466643500),(927,1842030525603495980),(928,4685909879623765975069),(929,544758000333995134207485255828),(930,1085493419378811013),(931,1080974423836852381),(932,3318085),(934,4611978783192512798752),(935,3318087),(937,21103746043025966528323443806664409118),(938,2271899778577775274351287710793772),(939,14610298737421724516418),(940,3726535066004918345748),(941,15301902436),(942,13422854216),(943,127008492921033),(944,70126110248358183530209478),(945,14228160596),(946,905329640121565317),(948,12885983296),(950,16912515196),(951,4686035998006323879967),(952,33854018585804027250196524),(954,980486596373007170792585642030),(955,17046732926),(956,1085494518890438852),(957,8892375591354986168456),(958,1081398),(959,15436120166),(961,123705862897680),(962,9664757776),(966,8892375595753301155976),(967,572022028224618549),(968,633893309312767021187264168093),(974,8892371089404626256068),(979,807172572984498698003656851528),(984,1135039063399170237),(985,15033466976),(991,9408924967160811716770),(995,959370087072440498),(1000,4686004450268272803871),(1001,1081374),(1008,1085494517682479270),(1012,77077913200372033191690400),(1014,1098995420556853381),(1015,12080193588),(1016,954875284611965093),(1017,127558852616355),(1018,905329639316258964),(1020,85771571437601),(1022,15436374148),(1023,572019281996062758),(1024,130857387729097),(1025,75566940564456010818404530),(1026,4686022496006085025847),(1028,604184865318429938479321612437),(1030,8302034745000006516893),(1032,125908377215139),(1033,139103322153093),(1034,631425893670464097783578378397),(1036,8301994201055870820500),(1041,9445872508950864896200),(1048,131948576514089),(1054,626471413245770012429454573768),(1055,9408978994412616229012),(1059,4686026973214279131174),(1060,5192893615759762691163895905910920),(1062,21104030011616605038728964089338888248),(1067,9335137994716412084412),(1068,1044962121103253671),(1075,572022030170808351),(1080,32644834507256671550906388),(1087,1044941228771451043),(1092,1134992872366907445),(1094,125357748199465),(1096,140202028425417),(1098,3984965149812410720297),(1099,35667149065308140525248553),(1100,2398355983548215975953),(1101,990898033041580186),(1102,69825297080375),(1103,77380661164109754017267869),(1105,4686036006802416959543),(1107,1153045213558153376),(1108,77078356160951921774698550),(1109,4612194980714644938793),(1115,9335079443514820132892),(1123,9335047906772287815708),(1130,4612208468423514431524),(1136,4612194980716322824252),(1141,869298094323564692),(1146,1157565308946219104),(1148,1157564208629153856),(1150,1148550411634647206),(1154,2398346976349900767263),(1155,2398346976349900759069),(1156,65894131933376791251796104),(1157,14228717665),(1158,131956831232054),(1159,572025880072405054),(1160,572025878461472799),(1161,1148524020670759074),(1162,3837386691972967030825),(1163,9408852908468268966048),(1164,35667149065308140525248550),(1165,572025878662799391),(1166,4353724366161250238495),(1167,8117549265122437005452),(1168,1098995421160743045),(1169,531458844648726581),(1170,9445881522748330311893),(1171,131956697014313),(1172,572025879938170940),(1173,9002970490153102114949),(1174,959382182841196677),(1175,42540184515161370876649045244567633988),(1176,101716972797992),(1177,4353927054535982620742),(1178,9408979022452780179644),(1179,120960574963893),(1180,262472306053458110236139733022),(1181,106113677393950),(1182,9445818456959444811977),(1183,9408884439714182586569),(1184,1148557007965921461),(1185,37782658519624205864443945),(1186,508967237945262128),(1187,8597047484457519939624),(1188,76473561187226685007274180),(1189,101709120978984),(1190,30240126828564),(1191,127008962584742),(1192,572025880072536158),(1193,9003024534998502449353),(1194,572025880072536126),(1195,77380661434362020106969276),(1196,3726535067654991265837),(1197,572025878461554743),(1198,1035953273654026336),(1199,414377900465750036),(1200,69827377872958),(1201,2398324453952777879583),(1202,73752334255292427660927028),(1203,77077913376038260135559344),(1204,833251697265803292),(1205,990909029768831124),(1206,9408920465212465315952),(1207,9445818456959310438560),(1208,860276043876335664),(1209,81919253856308),(1210,9445872508951536042172),(1211,101709120962600),(1213,1143996227424780340),(1214,69827176415294),(1215,1130473333377974334),(1216,262470492037476332793191841836),(1217,9445872513898734330044),(1218,9445872513898734166197),(1219,5172623582532897670569360605634630),(1220,563017031214735420),(1221,77380144857964065217847501),(1222,463909248284680233),(1223,38388006751547669480865821),(1224,1139527817807241364),(1225,1044947826982305928),(1226,9371981886631671406633),(1227,9445872508950931939516),(1228,9445872508949925167261),(1230,13355991172),(1231,954851638131720256),(1232,72846340790327503502999688),(1233,4280113056093489889316),(1234,88521222914112),(1235,88521222914078),(1236,4685936895723972141087),(1237,572022030372397118),(1238,9335052421375286984858),(1239,9445872500154973159629),(1240,37783101119885884466307113),(1241,572019281996005438),(1242,38385793101724776877252637),(1243,572019281996062790),(1244,4612100382582213353508),(1245,1135012671898640540),(1246,563012082741321796),(1247,1139543212379906212),(1248,4612235521359775965213),(1249,572025878662783005),(1250,3726535069854014447636),(1251,563012082607030332),(1252,959379434061930644),(1253,4169401061505434361873),(1254,995399429887311988),(1255,1884323),(1256,1013431426489106595),(1257,4685765759488022167590),(1258,828750302903599237),(1259,936835043887792261),(1260,2398346976348961234961),(1261,131956831748201),(1262,2271904730338006202848682145497134),(1263,40546159957512830844208945597956562982),(1264,4685765759487552258079),(1265,1139532216055480416),(1266,9445881522749001547998),(1267,106114214813768),(1268,1139514621721690274),(1269,4279914871868275204132),(1270,309520072839564499570345345060),(1271,990895282651799685),(1272,4353710855362368151590),(1273,571992890495377446),(1274,140202833739969),(1275,8412616123095850721344),(1276,1080989263283986486),(1277,120960574595205),(1278,9445818464106941382829),(1279,4169256928722756640800),(1280,77078319244940828349309135),(1281,1148555905367113890),(1282,4169459613797343305769),(1283,628947897750361596845895565510),(1284,1067421839351775324),(1285,9445602263833815408807),(1286,76775275619790801680613407),(1287,8855464086055177527368),(1288,34155954726157223209517092),(1289,4612235521359776161861),(1290,1144040764491153513),(1291,4538421492678432038932),(1292,292187098568775819360322641958),(1293,4538421519069932724292),(1294,869298644079460514),(1295,851279847053607069),(1296,73753035317191154129543332),(1297,77078282130749907755303060),(1298,900799097895395409),(1299,1157564199972110390),(1300,8560320698775009263749),(1301,77380144830927622167199917),(1302,9003096605238333579460),(1303,1098995421160382485),(1304,1085494519158849702),(1305,117112082825397),(1306,1080933737073991735),(1307,8449437547608159715461),(1308,309520072839564499570345607236),(1309,563017031214735452),(1310,4611978783193049743396),(1311,37783211921946417150992404),(1312,1031445275242299525),(1313,572024230469492798),(1314,139102516822173),(1315,35061984985563544215240733),(1316,936859236700815493),(1317,995364245313847404),(1318,563017031214342189),(1319,572025879736918108),(1320,76168082668426718607573022),(1321,7084252354570109820981),(1322,9408924968812025708745),(1323,1013430876330582176),(1324,134154714382484),(1325,851268844621643832),(1326,563017029335293981),(1327,9445881522747256512685),(1328,9445818464106941358256),(1329,13825794191),(1330,633883637795502616463772221585),(1331,633901773896676373164203933900),(1332,633902376256405123706014400657),(1333,4611956265195047133204),(1334,572024230469492830),(1335,569521335144933125875760955528),(1336,1108017460869406761),(1337,1013427027972497541),(1338,135255031505094),(1339,5172571580286572660634116523557012),(1340,626467786025566774630070681732),(1341,4353927054535982620710),(1342,4686036008453026578461),(1343,572025877857533981),(1344,73752887558569537844977832),(1345,55617266090229096805867612),(1346,5192920848324896149781944565596316),(1347,2576140873485828577022894038941727),(1348,1153045214564843613),(1349,32989040254996),(1350,42374132432687432042625728914939805858),(1351,1076422440597127248),(1352,4685981958661636407358),(1354,1153054010859184288),(1355,1153045214363123869),(1356,905324690909929605),(1357,572025877857476637),(1358,4685765761687112384543),(1359,68726724976693),(1360,1139511872942538909),(1361,563012082606768179),(1362,9335137994714801250492),(1363,69827377725500),(1364,121504558719036),(1365,69827377741886),(1366,7268539639779721756708),(1367,846777897163235461),(1368,126457259827241),(1369,12819169447),(1370,9445818456958840709280),(1371,8855473099851636269140),(1372,69521056619354309393874973),(1373,4169450606598088564777),(1374,9335137994714264248482),(1375,1135030266232430748),(1376,572025879736934494),(1377,9408965512753543241791),(1378,8892393620049025999012),(1379,981896882443313314),(1380,76473561187221734990135458),(1381,572025877857574941),(1382,12885368873),(1384,1022420481855627428),(1385,1022418282630906004),(1386,4058752127205955264550),(1387,14295793845),(1388,9445872500153832145056),(1389,13422469174),(1390,4686036008453496381469),(1391,66497856797758229383905413),(1392,56631627399206),(1393,9408924972108614082722),(1394,8855391997672062066729),(1395,9408852908469007302810),(1396,9408979014205570556066),(1397,1153045214429700129),(1398,633901773896662832675353378978),(1399,1135011022027219100),(1400,139651399532641),(1401,995412629462950021),(1402,463901551636135943),(1403,126459138875422),(1404,1134992872366907446),(1405,633902378211998707192077582498),(1406,9298194926832661831741),(1407,7379400259749999550525),(1408,9298059818841827450941),(1409,77380661402821421431193655),(1410,131954817966121),(1411,77380144655275690485457056),(1412,572008833481105439),(1413,12483723443),(1414,571992890360979485),(1415,117109263867944),(1416,4612194980715517452305),(1417,1085491218744918185),(1419,77380661380311127124476073),(1420,77380661434359819607212218),(1421,8855473082259450224692),(1422,139642339319839),(1423,4353724366161250263071),(1424,4169256928722756567057),(1425,292766964819157021),(1426,995390086119030925),(1427,1135033565236396137),(1428,1144039663100477545),(1429,125357748199454),(1430,125357748265065),(1431,125357748199478),(1432,1026937276695650388),(1433,1080989269122424916),(1434,131956832239721),(1436,16913301621),(1437,9445818456959444811983),(1438,1148550411231920335),(1439,109955995148351),(1440,77077913376038260135502000),(1441,42540427933790804778730348264128422098),(1442,126457259827254),(1443,1135032463845720169),(1444,4611978783193183805469),(1445,65893393982526506971332748),(1447,806209208646565943),(1448,7047444454062500708488),(1449,604183655986723406334272274580),(1450,4612172464368527310884),(1451,1080994217999442085),(1452,1135039062928752745),(1453,38387896309805347112812623),(1454,4685981958111746252841),(1455,77077913371520365246292130),(1456,1085491220154228929),(1457,4169256927623245013024),(1458,2211045119104011747347490360803356),(1459,77078097884006443927306402),(1460,1153061709319749822),(1461,1080994217999442092),(1462,495452590436827177),(1463,140204713033953),(1464,572017632325591071),(1465,9003002017000365400221),(1466,864790092891242603),(1467,140201827098825),(1468,1139527817807634633),(1469,981897982156210240),(1470,4353683833214512472071),(1471,1144034165945630846),(1472,9408979023552426025150),(1473,1085473625552068770),(1474,896302094599389212),(1476,486445941139210276),(1477,72846562344937014544728245),(1478,292764215905869853),(1479,1148550411634614491),(1480,572025879736918076),(1481,68727262240860),(1482,563013731270271035),(1483,563013731270221853),(1484,1148555359906676926),(1485,572024230804594735),(1486,9408979022453853921468),(1487,5192893616968061177324143782051902),(1488,631422266376505427030502285474),(1489,631425288912419899384035377314),(1490,8302034753246612160657),(1491,14646949005897947717636),(1493,7047187691703095410726),(1495,4949502225844974456960681499984005),(1497,1035937875927834652),(1498,9445746381771073061040),(1499,1148550411634622665),(1500,1098999269653250196),(1501,851216067862134816),(1503,4686035980413735206944),(1504,1613989),(1505,4611978784842518364191),(1506,1026940575633997924),(1507,631425591586592153365460287678),(1508,4685981960860659916841),(1509,572025878662856735),(1510,8301958159064376705157),(1511,633883637721715640168799756436),(1512,1135039060915486825),(1513,139650796069038),(1514,572022031244574779),(1515,623995532539951397781544075412),(1516,9408979023553701355727),(1517,1153054010859290769),(1518,131954817966110),(1519,572017630178115639),(1520,131956026753228),(1521,1157533419083047045),(1522,1139527816062607517),(1523,9408947493957323702462),(1524,9408924972110560436392),(1525,106113677393948),(1526,1044962121103253640),(1527,1085494517749588104),(1528,73752887671172173986431108),(1529,9445872508951535780027),(1531,119860593524790),(1532,9408924972109620846761),(1533,3837386691973973729321),(1534,1035947774888738918),(1535,1085494519159070921),(1537,106115288604724),(1538,117111478722693),(1540,70126110207819738898301060),(1541,633893310382759229058416877628),(1542,9076843046387410583720),(1543,594281344819589377503037358216),(1544,1044949476249747589),(1545,77078356178959722744389794),(1547,1157565304919687264),(1548,69521647351997886754103337),(1549,77078356160943125077475490),(1550,8892357587952733921380),(1551,1144046262788169902),(1552,1148544363515199688),(1553,3800322043949963690031),(1554,126457259802709),(1555,17114554566),(1556,77078097884011393944461510),(1557,563017030878896181),(1558,131407076196551),(1559,604187585475324561788092661965),(1560,116559507628072),(1561,123156577296424),(1562,3800358072196757004305),(1563,981897982155915292),(1564,9445746397715132653728),(1566,905324692319240325),(1567,959367887847833764),(1568,110512194002984),(1569,123158724870229),(1570,122604070322238),(1571,76473782561672966145056988),(1572,37783101295547711215902773),(1573,9445872513900143747292),(1574,109962437763112),(1575,73752998423703006441930885),(1576,131956697530473),(1577,4612194982366663966780),(1578,869298094323564677),(1580,9408979023553499766974),(1581,828761847977091205),(1582,828750302903672965),(1583,8302030245798761529416),(1584,2398355983548215959569),(1585,38387453524891685272084527),(1586,126457260343401),(1587,109962437861416),(1588,70126110207819738898407560),(1589,9408708777335999340706),(1591,103912372674652),(1592,1071983719806976166),(1593,92369514045480),(1594,9003096605238333579428),(1595,959366237707739176),(1596,1031445275242807497),(1597,77380144848956865694474416),(1598,4280153591239049781284),(1599,9445818456959444656288),(1600,7379508363184359145493),(1601,9445818456959310471328),(1602,1071984270166794406),(1603,1085493418573553865),(1604,4161200181),(1607,1062977070777794597),(1608,1098999269653364869),(1609,887312493034512532),(1610,9445872506202152755387),(1612,117111881220245),(1613,1139534415078768788),(1614,77078355922229801415622816),(1615,990909029500035205),(1616,4611978786491785977888),(1617,981901280825409620),(1618,12147925076),(1619,127008492921030),(1620,9445881521099398504670),(1623,4611978782643293773853),(1624,139103322202266),(1627,981897982156013608),(1628,9408965510005369061569),(1629,1071984270166999206),(1630,936859236700815505),(1631,562985691240456221),(1632,79171347292193),(1633,14765695157),(1634,131956832010345),(1635,54407417829795001482338333),(1636,4685909894468984897567),(1637,1098995421161300116),(1638,1013430876330598560),(1639,9445881516150522241214),(1640,1071984270166999241),(1641,4685765759487552249873),(1643,1044949476249731217),(1644,140203236409551),(1645,1080983771162443888),(1646,4280027466806761791517),(1647,382841706145816605),(1649,1153061707440685264),(1650,1080994217999245484),(1651,3578961115065449054239),(1653,9335137996365948010660),(1655,633902378359595187678180262094),(1656,4611978785392207241236),(1657,139102516781257),(1658,77380661434346623454322867),(1659,91813382127671),(1660,16980287645),(1661,8855432568010047725680),(1662,66498963782546637051822225),(1664,135255165747398),(1667,572025879736934462),(1668,125908847075529),(1669,4612100380382988746797),(1670,5192923328738667914020240177209492),(1671,14462751817976295047214),(1672,4685765759487887794205),(1673,2398346976349430980625),(1674,4611978786491785797661),(1675,4685765761687112376349),(1676,77380144857966262831538351),(1678,4612194982366664163364),(1679,125908377215124),(1680,8892344050210917433480),(1681,1148550411634647241),(1682,1044962122311188648),(1684,563009333223759925),(1686,123709353795741),(1689,869287647553683589),(1690,9335137996365679403184),(1691,1153054010859307153),(1692,139103322153108),(1693,1031441426749825045),(1694,81917307691044),(1696,126459138875433),(1697,454893802491289620),(1698,3800484189480675614761),(1699,463926291520200745),(1700,463901551636160553),(1701,3726494533608875991045),(1702,9408979023553500029150),(1703,4353895502947090341929),(1704,1153060606586691772),(1706,140203907621009),(1707,123705862881296),(1709,35063018201414797586178116),(1710,959376134184910997),(1711,8117526774614909690018),(1712,1013416031379685512),(1713,72240106916522971331068040),(1714,2080887),(1715,131956697792617),(1716,9408979015304142626978),(1717,959370087072440468),(1718,981897982155816976),(1719,4686036006805369921598),(1720,77380144799411770892746909),(1722,4612235521359776063533),(1723,127008694296777),(1724,571987942692929567),(1726,1135026966690889852),(1727,126459138875446),(1731,6789194545579271716903),(1735,3726494533608876089364),(1736,73752334255336415106220165),(1737,17047535735),(1738,1153045214430625985),(1741,4612068857384821760029),(1743,4685936896273862172703),(1745,120960574890117),(1746,8117526773515532419205),(1747,74357719596934552016502952),(1748,6198808639032118452264),(1750,463901001410486280),(1751,725115278295760944),(1753,15100870713),(1754,37783101295547713161920529),(1755,4280113054993776877613),(1756,64875347238965),(1761,463904850171043881),(1762,105011279749173),(1763,56628540252201),(1764,1153061707239112815),(1765,88517128732700),(1766,572013781887410217),(1768,981897979001675830),(1769,8302034753246343700625),(1770,2150098843603716459575852614696964),(1771,4169256928723025199145),(1772,7047165178653096476713),(1774,2150158270771006118243477641109550),(1775,4612194981816908292169),(1776,4169256928723025199149),(1777,4612194960923569881133),(1778,2398355985748245848081),(1780,123155839623264),(1782,123705863176220),(1783,557140121178733820759165435920),(1784,50780824847399050644226088),(1785,4686022498755535159343),(1786,1157557610485874752),(1787,4685981960860726730799),(1789,5111761501465224958596606862622853),(1790,8301958181607116439685),(1792,74357830281905344559308966),(1793,72845197051657589062140040),(1795,9335137992517052792977),(1796,77380144848943670346776751),(1798,6789217066326187851933),(1799,38387896309805347112812591),(1800,611612505554079163135789801636),(1801,4686022498752112484391),(1803,8265145769249046364316),(1807,15436488871),(1808,8560325179281939660936),(1809,752166012715458610),(1810,2535563671855448907461402672087084),(1814,17614360195764928077432756408097587204),(1816,4685981958111276572703),(1817,1013429776953188485),(1819,5192923324204937773005101417627688),(1820,8560320698774204096645),(1822,1026943871617933408),(1823,11274756149),(1825,954878033323925636),(1826,1080989269927731296),(1827,76473007604740144639770664),(1831,981897982156275784),(1833,42540427911505465924779328036943560866),(1836,77380144848956864553672879),(1837,9445872513899338244253),(1838,9445872510601273245819),(1839,14966800539),(1840,1013431976714641553),(1841,69823350890549),(1842,4685896367175817945126),(1843,4279937392065435312148),(1846,562996686424023069),(1847,74357719601440902302277839),(1848,77380144830929271837294767),(1852,9335079424828760301736),(1855,125357748715625),(1856,126459139391593),(1860,126459139653737),(1861,124809201172684),(1862,797206957395509303),(1864,9335047913926496157736),(1865,77078356151939224357576866),(1871,8560302672830822645896),(1873,1139534415614607388),(1876,1026935627428962436),(1878,1031444175731146949),(1881,756683909819277361),(1882,554640663098753031765972418592),(1883,123159597719648),(1885,8892344073304957108278),(1892,531481384569970729),(1893,9445818439365111021737),(1894,105565935583399),(1895,17047216301),(1896,864776894456184885),(1897,12886466733),(1898,7268503610982702424105),(1900,8892375592454497812616),(1902,9445818456959444811981),(1903,9003020035247367143520),(1904,74357498236005668240351430),(1905,981900731069595780),(1906,120960574849181),(1907,9482765956958927716392),(1908,9003074083390563582116),(1911,270246217769000979),(1912,18777455061151808196908878778887176238),(1913,1144046260170244201),(1914,131954817966134),(1915,9003056068993060839629),(1916,1035953271506542656),(1917,1026930679089012800),(1918,1026906483994468380),(1919,1080973872201539612),(1920,1035937878343753792),(1921,1144040762612105321),(1923,1080990367291875392),(1924,1080989267780247616),(1925,4686022498754864095279),(1926,5497584628317693558825),(1927,1085487370991116421),(1928,6973441252752772825119),(1930,2398328961401165701149),(1931,1144006668691431464),(1932,7379584939776221020232),(1936,135254830129350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2104034810110a1 0x35c58d88390fde 0x2e0a011c05d0046 0xb0c3488abd1502) (w 0x5140de4037841a 0x1a615b86de80bb 0x35e011826b0fd1 0x204080c2ab1515)) (q (w 0x5be50e802282db 0x6f621785931741 0x284a122c2c30045 0x163409b42b78796) (w 0x52c56a41378a46 0x1a9435e86f886b3 0xf4625288ca8733 0x1d5220fc70d135d))) (q (q (w 0x1bb41f989811be6 0x11ec4d244a5921e 0x15ec362828d01a6 0x2bcc4c888830b7e) (w 0x38822afc881088a 0xfc1b9857b8b42 0x2dec37e83b71782 0x330c33a8a330982)) (q (w 0x1fdc42a82590046 0x18466d98253088a 0x2252313c8130679 0x13041b747558b7e) (w 0x1b142af8a528f13 0xd5401088790b7e 0x12d401184611482 0x220c3c48b7b0cea)))) (q (q (q (w 0x1bf430c808f1026 0xef45bd455f888a 0x1bf42af83b10fee 0x1f3a2afc4450fee) (w 0x21ec68387ab85ee 0x25a412889768f97 0x144c0558499098a 0x1fbe51180228fd3)) (q (w 0x126428682510dea 0x29044fd857a8ff7 0x26946f680a50ff6 0x52c40f803f0fd2) (w 0xdfc1fa83ff1232 0x13cc0c78f2116f6 0x220c3e588850d4e 0x16404788130f12))) (q (q (w 0x215434e855f10f6 0x21d4308858510de 0x186423d887708f2 0x88c30b40598722) (w 0x25b461c8cda831f 0x15ee27b815c8abf 0x1452308c1cf02b1 0x250a30bc0f9098a)) (q (w 0x238c41987cb8932 0xcf468f8d331b46 0x1fee47f87e983aa 0xa40b981a71649) (w 0x26e412681170286 0x250c41941a7843a 0x238c1b48da3034e 0x2740528d1f067a))))) (q (q (q (q (w 0x3cc3e084ab0146 0x96434e87fb01f6 0x22e423b88c911fe 0x1b2476a8460834f) (w 0x246c3f147fb8932 0x206e44888b8902f 0x336c06884910ebd 0x205c480881b19f6)) (q (w 0xa3412c8d4911da 0x22c3fa88331392 0x69c15587c101e6 0x23220d3c8b911fe) (w 0x69e0d3849188ee 0x36e412681c11c59 0x1fd610e82590d3a 0x205e34e8a351b71))) (q (q (w 0x1fb60ea87ed0679 0x69c23b88c90d1e 0x15ec66d41a79172 0x27d43538c170846) (w 0x5b43e0481b91ae 0x20e625a84b91192 0x9bc41989db112d 0x23b41bf869d0e8e)) (q (w 0x23240ea84608e8f 0xe543a387c102da 0x96427688390a26 0x13447f838b01fe) (w 0x5b43f488c883ab 0x1f8a1cac2590556 0x1f0440684dd1222 0x24040ea8ac7072a)))) (q (q (q (w 0xe2c1c388ff1036 0x235c07f8345009a 0x1f8c3e8890083ab 0x87412c869d184e) (w 0x1d1e40b8900872b 0x305c4fa84230abd 0x7541ca80ff0e8e 0x69e45c81a711ae)) (q (w 0xcf20eac4c112d5 0x9ac07f8395987a 0x157e45c81a70046 0x8e23a3c26b0729) (w 0xb0c5ce894116ae 0x11dc3f688c88587 0x1a5c24847e991ae 0x157c46b80230fd2))) (q (q (w 0xaca0d3c8b9034e 0x69c43444918096 0x157e1ef85e8834f 0x1fa62c9838b1821) (w 0x28aa40bc2ab0249 0x122428d4207840e 0x166463d481b8a32 0x1fce2c987f29073)) (q (w 0x2ee241dcaed0045 0xbe44c048418d26 0x4d462a484385e2 0x128c25587b6908b) (w 0x213e00c83b69097 0x148c1c5836b0a51 0x1af42f08b7a8a53 0xdc400545e19406)))))) (q (q (q (q (q (w 0x21c403c87fa86e3 0x10123fdc11f16aa 0x1cfa428c60b071a 0x1f2c11648538546) (w 0x16fc34089ec845b 0x21c619980cc8f97 0x225e26484b90015 0x2302424c42f1091)) (q (w 0x328a450c6830d02 0x17a2452c4bf09a6 0x1bf45a945e98366 0x28e24b4c4b51287) (w 0x8a340c5bf0d02 0x2bcc1b7496b97c6 0x63c123436f8016 0x1b620c7c0030496))) (q (q (w 0xe4a36cc21d04b6 0x16e428a4385870a 0x8a1c9c7af1bda 0x31ac532496d9ad6) (w 0x111c2a8497994d2 0x1b1429587ca8aa3 0x45c4f5452b8b7e 0x26467198c108f97)) (q (w 0x20d24cdc00b1dc5 0x27b640f89af9b52 0x27ee26484b917c1 0x30320cec42b0339) (w 0x3404606442b871a 0x182c27c89e49427 0x103e207879e9447 0x2f82198c5f30661)))) (q (q (q (w 0x2f82269c4bf09a6 0x3a4c515c4bb099a 0x28e61a28a3590a2 0x299622f8c910699) (w 0x3282534c42317c1 0x4a43884a8185c6 0x2a12094c65b0416 0x33bc37a83af07f2)) (q (w 0x11540c5471182ba 0x115634286c50462 0x144428c80f509b5 0x115226dc3b9075e) (w 0x328222ac5bf1546 0x129c26f4a8585ca 0x147c34f86eb149e 0x129e2f686ad0ace))) (q (q (w 0x327a26fc14b1421 0x6a409c456789a2 0x108c2768cb68273 0x1bae453851b0a2a) (w 0x118a508c6a702b9 0x2e625d868f0172 0x8a4c1ce911305 0x11c44fd42c18582)) (q (w 0x2ddc2798cee9527 0x2792551c65f0cb6 0x1a9c27c86e707fe 0x13dc7568ce4959f) (w 0x5a452f845f0092 0x2b3c7488983124a 0x1adc34786a7088a 0x2f5a4c1c7eb0e0a))))) (q (q (q (q (w 0x2b562228a5f961e 0x1dd2576cc41073d 0x140438e814d07d2 0x2e5c0c58ae11266) (w 0x2a2c03d807f15ea 0xe2c4168e810a3e 0x19e434e882106fe 0x12ac11a847b104a)) (q (w 0x53641582ab043a 0x14841f4c3d31b45 0x2b54349814d15da 0x20941b08ad70046) (w 0x1f2465b80e108f6 0x2f427e84dd09ee 0x1be20a6c837106a 0x2964011865b1b8a))) (q (q (w 0x1a9c34e8b0f15ae 0x31dc665848a8eeb 0x3714011448b8d2e 0x196c34b86f915ab) (w 0xb642d54aed8d3a 0x2f5c231848d0df2 0x13f411a82ab161e 0x1a9c2228aed017a)) (q (w 0x324a2d5c8350956 0x1be448982bf1262 0x31dc5eb8463091a 0x1dd457685ab0046) (w 0x2f427e83030fd6 0x16ae22286a71306 0xc6e190831b1925 0xd3a190c3031261)))) (q (q (q (w 0xcbc50e860d0e8e 0xc6c37f83211926 0x122c5eb8463091a 0x2f427e87eb18ee) (w 0x111435384731306 0x20aa18dc5ab0e12 0xcf452c8373138e 0xc6c01182ab161e)) (q (w 0x20cc4c188350956 0x271a18dc5ab0e12 0x1a4c011882b0556 0x1c24419831b0d2e) (w 0x20d4255814d0b56 0x1bfa0a6c8371306 0x1a7432d869715aa 0x13e437383ff14be))) (q (q (w 0x1a9c222814d0772 0x20dc4c180bd09fa 0x2ddc412414d9862 0x1aac504431b88f6) (w 0x2722190c6f50c82 0x2094413848b8116 0x368a246c47b08ee 0x11145bb85ab95e6)) (q (w 0x30c42908c670eeb 0x53641b814d0f52 0x260e32d866d08c9 0x245a0a6c14d1039) (w 0x146248bc4f513f6 0x20a407c88370e16 0x186441b8917029a 0x245e0a6882901f2))))))) (q (q (q (q (q (q (w 0x53441484f3106d 0x282454985149413 0x186441b870b122e 0x3e60a6882901f2) (w 0x20dc0a6833b1051 0x146c27a86b08677 0x24c44bc44f58a32 0x35dc21c8e6d0046)) (q (w 0x32dc25b857b106a 0x1fac11a83d308e2 0x1ea430c870b0606 0x20a4353833b01f2) (w 0x13cc28a8837029a 0x20dc0a688290e16 0x11c4358851481f3 0xcec07c882709e6))) (q (q (w 0x20dc0a688290e16 0x3e60a6882901fe 0x1ac465b84ef0a29 0xcee55a84f5083a) (w 0x534414870b01fe 0x13be07c8833106e 0x13bc27acc4d104d 0x10bc4fa883689df)) (q (w 0x20a407c883309de 0x2aac41a40f9829a 0x146428d8e3709ba 0x1c4c21787c905ee) (w 0x53607f881d01f2 0x1c4c0a680ff1529 0xe1c6088520829b 0x30ca277c5650832)))) (q (q (q (w 0xb440114917829a 0x261440e86e10692 0x20d43558ee70d1e 0x1a64181890f0dde) (w 0xb4641380f90c32 0xb441a4c2f71039 0x20a427284991263 0x1cda4bcc0f9029a)) (q (w 0x14bc2968017078a 0x1a407085bd0a02 0x3b9c268868f0f52 0xb4441a86ab0c9e) (w 0x208448786ef1356 0xe4418187eb105e 0x209c20c83e70c32 0x20a4277867b09ca))) (q (q (w 0xd2407c8699029a 0x3e4643882b12f2 0x5e3e48917104e 0x53441484e51261) (w 0x246c40e406981f2 0x5c0348e91106a 0x209c07c814d1052 0x1a62c98c84802f)) (q (w 0x5344148477002d 0x341c41640178f92 0x14820a6c83301f2 0x16fc39384991b46) (w 0x3e45878d1f1056 0x402168c0171066 0xda429043c580f2 0x11143478b0f08ca))))) (q (q (q (q (w 0x284a168c2d1106a 0x100c354838b0aca 0x31444ed88010a4a 0x100e07c86e9002e) (w 0x1482277c5931681 0x2ddc65b84451b22 0x29f2296cc27088a 0x2c3c231452f93da)) (q (w 0x39fc37e86930d62 0x8a39bc44518ca 0x1f2449b82f71246 0x111411a86fd0d62) (w 0x331c3d449238d3a 0x1f2407f80f5103e 0x24dc231820b14ae 0x13c42228c9b106a))) (q (q (w 0x207c4f68b229263 0x1c4c54a49798f52 0x3e407f82f7029a 0x13143e4883512f2) (w 0x5362228c9b1262 0x13742798911106d 0x1ac423187c90416 0x326c41a814d069e)) (q (w 0x8a0a6c445161e 0x25c01149319a5a 0x32dc2638c82812f 0x10a420f4985952a) (w 0x13cc2708cb7083f 0x181c68c86f69413 0x18d631a80229427 0x8a50ec685147d)))) (q (q (q (w 0xee461040898112 0x295e3498c2e947f 0x188a3c4c08f0f11 0x8a52fc5f51736) (w 0x97c42f426b84d6 0x2dea549c15b1b66 0x2b5661b8d7d054a 0x2bb64fa870b08e1)) (q (w 0x8a165c2cb0045 0x8a45854135826a 0x8fe11f802295e7 0x8a11ec23d0045) (w 0x24401142bf857e 0x90612080228123 0x8a11cc2390045 0x23401140938126))) (q (q (w 0x26604c8022811b 0x8a348c6910045 0x1a5401146978d2e 0x9b613680228d2b) (w 0xb5a097c12f0045 0x8dc01142d78452 0x8961128022846f 0x8a15cc2b90045)) (q (w 0x4c401142bb8576 0x4ee09d80228263 0x4f2138c22904e1 0xb3c011413d8452) (w 0x24de49b8022859f 0x8a093c1270045 0x8a41134a1f943e 0x2c1e5838022844f)))))) (q (q (q (q (q (w 0x8a557caaf0045 0x2b5c0114a339466 0x27a64f4802295af 0x8a51bca370045) (w 0x2b4c0114ad195a2 0x2bbe1148aee95a7 0x8a496c92d0045 0x29dc01149419282)) (q (w 0x18ae315802294ef 0x8a585cc3d0045 0x2f3c0114b0f9926 0x14ce2998022962b) (w 0x8a58dcca50045 0x226c0114b25987e 0x2cde60280229137 0x8a5a0ccc30045))) (q (q (w 0x119c0114b4d9abe 0x2d5662d802288cf 0x8a5abcd5d0045 0x2a0c01147658eca) (w 0x2e0e67a80229507 0x8a159c2b30045 0x20fc01142438486 0x2e1e7068022907f)) (q (w 0x8a5d0ce110045 0x2f940114aa19542 0x2eb672380229753 0x8a53cc22914f1) (w 0x8a46404bb19cf2 0x2ef671c80229773 0x8a330c6610045 0x44c01147318e62)))) (q (q (q (w 0x23ae47580228227 0x33a3e3c7c70045 0x15c401140cf8452 0x2dd61148b748ae3) (w 0x8a206c40d0045 0xf9401144118822 0x7e114801e87cb 0x8a114c4590045)) (q (w 0x2e2c01144598cea 0x3de07b80228ceb 0x8a06ec0dd0045 0x140c01142b18562) (w 0x14e629c80228a07 0x8a3a3c7470045 0x21140114395872a 0xde01b8022908b))) (q (q (w 0x8a248c4910045 0xb0c0114137826e 0x8e5b980228587 0x291a5b9c3150619) (w 0x1cec1d14a47843a 0x3fc217871312de 0x2e2e2918c4e8e77 0x210e27484e71085)) (q (w 0x2f3e71282f11271 0x127425686c907d9 0x12f42678be087db 0x9d45cd8ddc893b) (w 0x4945ad86210d5e 0x1a641e3895112c2 0x1f4a357c6ad0cf2 0x89433b46c98016))))) (q (q (q (q (w 0x105c53449518d7e 0x2e6e146824094d3 0x38944c0835b0d01 0x902397c5bf0e5e) (w 0x284215cc2250572 0x146463f8a691aee 0x192c0c84be389e6 0x214e14988528323)) (q (w 0x2f961c58a490679 0x2fd61e983d50dc5 0x165c6388ab30dfd 0x19c4336893f0c16) (w 0x24fe1c586a908e6 0x22646eb83ed1475 0xb8c0f6824b0ca2 0x3754019872287db))) (q (q (w 0x1c8e07f87648067 0x290238fc2a50e3d 0xa7c38c4a41811e 0x29562798a548e33) (w 0x29a2559cc9f0761 0x2f82600cda514ea 0x21ea1e0c3c10c32 0x23c438980db150a)) (q (w 0x10bc52a893d0a26 0x35dc43184ed04b2 0x48c1e5835e950b 0x16fc51e8c491a52) (w 0xd7e17b87dc8247 0xd7c478870b1421 0x1cf43a4812310f6 0x9340728a9f0382)))) (q (q (q (w 0x2cd447685bf1b72 0x87412c88ef150a 0xe4453a8b4d0172 0x237447484450896) (w 0x13b4407869d1a12 0x2992072cd7710c6 0x35dc40780e50cb2 0x27423140e5888a)) (q (w 0x1114666827f0cb2 0x1a741af8db88247 0xd842b888630383 0xa9443d435f888a) (w 0x2acc38587bd1516 0xd7c4788a551546 0x23bc2b880790cb2 0x33cc1b081d512a6))) (q (q (w 0x7564078863088a 0x39609180e50781 0x300419e412383aa 0x196409187790716) (w 0x1114072836112a6 0x368c03a899c81cb 0x2c4c04f8a6e8247 0x3424091833d069a)) (q (w 0x39403a8da30a92 0x39403a834c813f 0x27e04f846106d2 0x39622e884f073d) (w 0xcf2091c1a71101 0x82c072846506d2 0x2f845348ac709e2 0x130425a8445068a)))))))) (q (q (q (q (q (q (q (w 0xda43bf41d5813e 0x27c40780e508ca 0x82c37e81d5085e 0xd7e222838709e2) (w 0x1114072892b076d 0xd7c03a83870416 0x754217809f09e2 0x1b3c1558ad681cb)) (q (w 0x19e40388b7f0d5a 0x35f461b899d069a 0x131407289d10016 0x126426184b50982) (w 0x2b1a04fc445013e 0x1d4a072c4b7098e 0x2a9c4b08aab0942 0x7542588aa683ab))) (q (q (w 0x194c5fd41d5854a 0x9b411c42498492 0xd7e156812f011a 0x17d444e89ab1de1) (w 0x209c57286f10be6 0x222c4608b3306be 0x23243ca84130d42 0x148c2158a0686bf)) (q (w 0x1aa41af84910b1e 0x91437488070716 0x267c27282f701f6 0xd7e3eb83030e8e) (w 0x13941af89b31185 0x1d1c3eb899f05ee 0x1bfa1afc8c90606 0x18d21e5c6f5064a)))) (q (q (q (w 0x10ae32d866f1636 0x13742158a8f0795 0x104c46686a71396 0x3ec4258795094e) (w 0x23243a385bf133e 0xc0c1c8888b118a 0x49c3db826b1142 0x104e46085690096)) (q (w 0x167c0be812f0ec5 0x9ac0258413041a 0x158448a81708827 0x35e42b58b9707e2) (w 0x267c079884b0f6e 0x52c3eb87630eca 0x147c2b4882704be 0xc0c46288c10826))) (q (q (w 0x5c633c861910ba 0xafc1f1841100b5 0xa456980f301f6 0x1d94020836b11d6) (w 0x26e21f1c26b0276 0x1bd2208c2ab04ca 0x10ae35386bd09ee 0x11765558a8712c1)) (q (w 0x124617c82f50f99 0x82c2b780a5047d 0x12c607e8b54894f 0x130e32c8669047d) (w 0x1ae22b8c4f30c99 0x3b645bd46358d32 0x932326c7f7158e 0x1a8c12446558caa))))) (q (q (q (q (w 0x37242a942498296 0x34a35cc24905b2 0xf4c11746f190e2 0x2d2a117c4f313ea) (w 0x9c11c82b9014a 0x111456b8bf10042 0x1d2634b80970aa2 0xd8c2e985990a79)) (q (w 0x1c240fd83388ba7 0x166478783a483f7 0x203e24c8aea8ea7 0x8f2427cbc30c6d) (w 0x3222438c2cf0112 0x224055489d85b2 0xb94109877091d7 0x2160458084922b))) (q (q (w 0x21aa495c2710155 0x13624a9c7ad0556 0x12ac50e499f87a6 0x1ad419e49ab8556) (w 0xe724e8c4450d26 0x12c53c4a11933a 0xef41a983a109b2 0x28441e9842f133a)) (q (w 0x31e435a89d10b32 0x20442228a33010a 0x266a042c3670d26 0x5ac42f4367888e) (w 0x19963328be6888f 0x27a2365c6790d95 0x372408c6d71cb2 0x37633f86790a66)))) (q (q (q (w 0x27423489791039 0x20dc07c87070676 0x244440e44698fd6 0x2074491814c93a3) (w 0x12ca234c09f08d2 0x1b3c4e884e709d2 0x112c410882f0d5a 0x172405e80dd09fa)) (q (w 0x118c349882b0d8a 0x131407a8743051a 0xd5404f84450116 0x11a467c88350192) (w 0x20dc383833a81bb 0x1f2423480f501ba 0x53604f814c81bb 0xc7407c892b1681))) (q (q (w 0xcf449186b1011e 0x374222814d0dfa 0x36440e414d903a 0x3f407f8787103e) (w 0x8d406e8833029a 0x37604f87370f92 0x20720a6c707199d 0x1f2414f8235120e)) (q (w 0x32da18ec0f9103e 0x20942468775077a 0x20a43f5847b0636 0xc743d4844501ba) (w 0xd5452c431b906e 0x207c3b787c8863b 0xc6c23d882505a2 0x1d2218dc0dd1052)))))) (q (q (q (q (q (w 0x24b407382e31776 0x8d429087c906e6 0x2b5c22280dd1052 0xcee40f831b103a) (w 0x192c40e891d0f91 0xcec4f686cf0ca2 0x19e43618235103e 0x20a418d869712ca)) (q (w 0x319a18dc44501ba 0x374414831b05a2 0xcee63388288637 0x2cdc290446981ba) (w 0x224441b87c90e82 0x20a42688e910f52 0x207c18d883501ba 0x2d02246c46905a2))) (q (q (w 0x207c06e88290e82 0x376234848d05a2 0x14b405cc0b9158d 0x20d45bc868f0fd6) (w 0xb4622284690636 0x20d406e8cf90f51 0x1f2416888370636 0xb46534851081bb)) (q (w 0x374413804d1865 0x11a671887c88637 0xc2a0a8c02d02a1 0x7a60f486210342) (w 0x20d418d8469103d 0x3c5c555448d9582 0x37461844b38dd2 0xa346f88984898b)))) (q (q (q (w 0x20a43868857036a 0x8d42598835098a 0x3132259c48d1066 0x20cc259881f122e) (w 0x123606e8827091a 0x1c0c35384f302d1 0x1c7a259c7eb0d1a 0x1054677452d895e)) (q (w 0x3b741d784f30d4e 0x313220ac54909e6 0x13cc06e8827127a 0x32dc1668c4c8c43) (w 0x152420a86210af6 0xb3635380dd104e 0x3f451f8067196d 0x2e94033c4f31cc2))) (q (q (w 0x1ea4169878701fa 0x13cc41a881f046a 0x19c4319847285a7 0x203428985a71dee) (w 0xb4c27986a701ea 0x12cc16687071066 0x20dc07c84c51052 0x213a20ac549091a)) (q (w 0x29a43e4847d01c6 0x18864198821046a 0x19c448f8021175d 0x18cc3738c730a42) (w 0x17143108a3f0872 0x251431285bd0b8e 0x144c3c38eb30812 0xb4c20a80f500ce))))) (q (q (q (q (w 0xb34383883313b6 0x20d407c881f0a92 0x123441b84f30966 0x13d2166c4c51052) (w 0x38c540441581ba 0x13d611a881d0f92 0x39b43d4819d00cd 0xb3434a84f50f0e)) (q (w 0x374413823509e6 0x20d407c881f0a92 0x20dc26288290966 0x13441a4067891a) (w 0x264429042cd8d5a 0x209c23b88291aee 0x10541c5858f01ba 0x19e033882d091b))) (q (q (w 0x209a259c9790f91 0x64227ac0dd08f2 0x17b434f8a5f0376 0x10bc07a85128377) (w 0x1ea4251882909ba 0x188606e8827095e 0x189603384e90f91 0x189449c8635179d)) (q (w 0x17b43578d070b8e 0x12b423f86211066 0x19c410882f0946 0x37441384f5104a) (w 0x11fe356848d105a 0xeb217cc2f90f91 0x1f241d6c4e709d2 0x341c13a82f90e7e)))) (q (q (q (w 0x208441785ed078e 0x1c9c35686cf0342 0x9d606e88270cfa 0x18fc3c381db19a5) (w 0x258421785eb1ba6 0x8d427282eb1052 0xbe600b881f09ba 0xea43b3847709d5)) (q (w 0x20bc2e68735074e 0x20cc00b881f172a 0x3c2c06e88270cfa 0x5c40f89ed05f2) (w 0x16f413a88330b32 0x11fc36787270342 0x19c29386c30d5a 0x209c33e84f5104a))) (q (q (w 0x1234416869f01ba 0x193c3a587a684eb 0x1a7c5ea86ed0e6a 0xe9e386893c85f3) (w 0xbe40dd83c91bed 0xbe62f682eb03d2 0x207c16683490dd9 0xe9c41985ed05f2)) (q (w 0x139427384e91052 0x20bc13a88350f92 0x13742938821046a 0x1234416869f00ce) (w 0x27b213ac4f5104a 0x144c06d8a9d01ea 0x139441483a7085e 0x276c03384dd046a))))))) (q (q (q (q (q (q (w 0x9d4201881f091a 0x9d63e484f5104a 0xe841d28ef7158d 0x19c432f85430036) (w 0xc42166c36b0892 0x20a407789451586 0x106c53487871d66 0x3be41982350812)) (q (w 0x7e2ee801f07c9 0x7c38d81e505a5 0x19c41c38ac719de 0x1664077883306d6) (w 0x112432f87eb059a 0x1a9c07c881f0cda 0x12344168275106e 0x3bc524806709ba))) (q (q (w 0x1fac1b582cd0b32 0x20dc353806709ba 0x112433680f9103e 0xd44246882d04ea) (w 0x2d3c120401f8fd6 0x32dc35e8497018e 0x1a5409d840d00ae 0xdac03384dd046a)) (q (w 0x1045bb80871b72 0x1234416869b0a42 0x3e440f881d05c6 0x7c13a88370f92) (w 0xa3410d8240803f 0x4ec046830d0496 0x1ea406f810b0d2a 0x1f2440e82e3003e)))) (q (q (q (w 0x20b411a869b0a42 0x9d407c881f091a 0x7e06e8827189a 0x7c26484b9196d) (w 0x207202bc4c51052 0xdac52440678966 0x32dc063c4170a42 0x1fac26384b701ca)) (q (w 0x10542628829003e 0x3fc736874681df 0x8d43d48067122e 0x131441480dd104e) (w 0x19e0778835082a 0x12e402b8ac7018d 0x131441480670992 0x7e3f5801f082a))) (q (q (w 0x9c441b8b9b154d 0x1a0441980170e0e 0x2a641cf83551782 0x31cc2b285210082) (w 0x229c10587610ade 0x32dc563841709e2 0x132c26484b9106a 0x20ac06e87eb0932)) (q (w 0x207a02bc0f5003e 0x84069832901b2 0x10bc41986eb046a 0x29ba033c4ed0a26) (w 0x26dc07c40c79aee 0x20ac11a80d9103e 0x19c063837f003e 0x144c416842f1066))))) (q (q (q (q (w 0x32dc2768d771bde 0x20740208a99179a 0xe4400f87c90a42 0x31cc07a8057199a) (w 0x3a2c212885880af 0x309c2d88bb709f2 0x19e2c9838b17d2 0x175c4cc8a130579)) (q (w 0x131441440c7884a 0x17f43d3405780ae 0x1012077c74b0ee6 0x1ca213acac70c0a) (w 0x7c06e893f0b46 0x3142166c387075e 0x68405842d3803e 0x6860da89848163))) (q (q (w 0x37441380571899 0x20745a7823c80af 0xa3434880a5013a 0x1ea411a8a9d136a) (w 0xbac06d869900ae 0x5c40f81a10f92 0x68429788348343 0x209c00f882b0d0e)) (q (w 0x5c02b87a901ba 0x1b3c581881c8343 0x1a1c11a883513da 0x374413801f1056) (w 0x282217cc6a700ae 0x24f424c82f9036a 0x5c0d0883709e6 0x1b04263899a802f)))) (q (q (q (w 0x2c640b4838f12a2 0x2dbc3488b830bfe 0x68627986a717b2 0x37441380171899) (w 0x5e06e88271866 0x207c48b87130675 0xbe600b80dd104e 0x20d44d78a7f106d)) (q (w 0x374413870d0e0e 0xbe400b80570f52 0x5e06e88271866 0x26dc2f683ef0331) (w 0x147c2348197038a 0x7c4158235105e 0x1a6400b82d31066 0x32dc0208dfc8333))) (q (q (w 0x35dc1c5893f067a 0x271a169c4f3002e 0x7c4158835135e 0xbe600b883300ae) (w 0xb3600b83f90599 0x13cc381834305a1 0x3f4023837c85a3 0x1f2419681db1d66)) (q (w 0x8d46bb8a6917ca 0x20cc02b87a9003e 0x3742628829002e 0x66406f87c8846b) (w 0x15c3d48235105a 0x12bc17c41998722 0x1ea406e8827106a 0xb340f0423580ae)))))) (q (q (q (q (q (w 0x13cc169823516de 0x20a400b8199106e 0x3744138c4d098a 0x8ac18d883481bb) (w 0x20bc410801f1056 0x37440f80f90d32 0x15c3d480171066 0x7e2638996802f)) (q (w 0x5a02bc2f71911 0x89c1ee40dd84de 0x4ec1bb40f99962 0x8d61fc8e6e8333) (w 0xb36601812f0471 0x1cf2169c5dd17c1 0x1b82019c0030066 0x27c217cc6df16d6))) (q (q (w 0xbd617a86a11c26 0x290a18dc35512bd 0x2962194c5ed0322 0x28bc36740198032) (w 0x59c016854c8677 0x287439c864f0322 0xb614f8b950d9e 0x26820c8c2e50b95)) (q (w 0xf443e1434384de 0x13cc14c43499096 0xe2c038429990ee 0xdc61b88dfa86fb) (w 0x34ca1d3c60d05fd 0x12644e043a981fe 0xf462c1822c8793 0xf961d783b909ad)))) (q (q (q (w 0x1114496809f0f65 0x2e7c2df88d687df 0x236c17b86ad0e4e 0x1a7424484370df2) (w 0x233c26c8abf11b2 0x3ec195831910be 0x130c12285e91276 0x2ac6b081270562)) (q (w 0x2484013896b161e 0x24434b826b17e2 0x2b5c1ec8499088a 0xd321f7c3ef1682) (w 0xfba201cad70226 0xfbe56b840306e6 0xdd61ba8b770e65 0xd9446b88e1115d))) (q (q (w 0x1bdc27b83750c0e 0x22fc26e891111b6 0x139c4ee4375919e 0x10162df85c909d2) (w 0x1c9c48889610492 0x1be41bf88db05ee 0x38f412f8375094e 0x234c0468003002e)) (q (w 0x6e407b8027119e 0x235c70188ae86eb 0x1bdc46d87ff08f2 0x50c0a981d311a2) (w 0x3dc257837502e6 0x9140b7832b0632 0x140c15884c3051a 0x24013896b0472))))) (q (q (q (q (w 0x2ac5f587d9117e 0x233c046826b10be 0x91453e80f686eb 0x2ac5f58239051a) (w 0x1036046826b0d0e 0x25840a581450809 0x97c6bc87271222 0x5c17b88cf11a6)) (q (w 0x92a202c003095e 0x91411e821b04be 0x5c20280f70d22 0xbdc350840d025e) (w 0x217c0558beb0fb2 0x22fc467808d04d6 0x1a4431582c2880b 0x1036787839e8587))) (q (q (w 0x1efc23784f71886 0x2471e8d1d11ae 0x45c09a812f119e 0xe7c6ef88ae826b) (w 0x183446b846f11a2 0x1a9c37b86070df2 0xc6402d83d7065e 0xac401482bf02de)) (q (w 0x3dc25781350472 0x101446d86a70586 0x22fc00488cf06ea 0x2ac5f580fb024e) (w 0xdc202dc08d04d6 0x181c27b81730b4e 0x1be430781d30c1a 0x5f400b41358dee)))) (q (q (q (w 0x4d455388da82fb 0xc6419780f7095e 0xa34122816f0656 0x4ec334866f0472) (w 0x2fac02d83e3146e 0x234004826b0156 0x104621405b917e 0x16e1f788bf00b6)) (q (w 0x13cc3858a770df1 0x1ed453e88bc826b 0xb04146868308f2 0xac42618135155e) (w 0x63a161c0090036 0xbdc2c586790c8e 0x21743db86990d5a 0x23143ca87d7115a))) (q (q (w 0xb0409a82c3119a 0x6c55782b10986 0x5c05580f7005e 0x90c3918db30962) (w 0x23402d83a901fe 0xfbc1358009001e 0x3040b187fc805f 0x1c4c58384f301ae)) (q (w 0x16e13580ff067a 0x1d7463f81890ef9 0x1c4c02d8777042e 0x3fc02680f7067a) (w 0x1efc1cc815c80b7 0x16c3d941358d4e 0x2602017c02f07de 0x22fa02dc4e909ce))))))))) (q (q (q (q (q (q (q (q (w 0xf7c5ce415d9886 0x90e34882451282 0x1f12098c131002d 0xb0e3d287ad1222) (w 0x9ac48585390805 0xdd623d87d486e3 0x19c4e743a99236 0x230a033c74701ae)) (q (w 0x11dc3eb40d788ee 0x1ddc48d87d287af 0x101648d87dc87df 0x1041f780a300cd) (w 0x216a033c02f06e2 0x11dc42e437188f6 0xdc4020840307df 0x2112033c02f00ce))) (q (q (w 0x2f041cf4415857e 0x11dc0b84417894e 0x2cdc04683e301ae 0x2b946da88c081af) (w 0x69c23b81718f2a 0x2a9c473441b802e 0x3ec06b841a886f 0x2cdc1f18e810eca)) (q (w 0x35e0178391011a 0xbc06b84030c91 0x1cac3f9833c81af 0x30341578ad288d3) (w 0x106a23fc38b0d52 0x3ec23f85650b26 0x23459b83e30eca 0xe4413580d708d2)))) (q (q (q (w 0x242a06bc02f00ce 0xf8e06b802f0122 0x122409a892915e1 0xa3415f831917ae) (w 0x25944b581270156 0x2b5c222896d0806 0x9ac08986971682 0x242c33c86c309fa)) (q (w 0xafe512840e824f 0x19c06b83e3024d 0x11dc0174067805e 0x2b5c23d88ac81af) (w 0xbc1358b1b161e 0x35c03380f7048a 0x9ac048896c824f 0x52c03488c28633))) (q (q (w 0xc047328a0b03ae 0xdc55283391762 0xbdc12f835f0e1e 0x9ac3eb885d09ca) (w 0xc644668357002e 0x3dc0178127048a 0xcf201bc0d700ce 0x385c5b480c1082a)) (q (w 0x1c144a082430a76 0xc6401b86a70c56 0x3dc348824506ae 0xbc27e826b00ce) (w 0x20fc04e8c9c806f 0x242a033c34504d6 0x35e27e84670e8e 0xab423b84131185))))) (q (q (q (q (w 0xd1427e84670566 0x12c0608415024f 0x119c03380f71216 0x234093424389fa) (w 0x358c37b41278096 0xac40b7832f0656 0x49c19e812f059a 0x35c485804b0486)) (q (w 0x9ac1a2806701ee 0x19e35384fd08ce 0xacc097899d1811 0x12c2cf89e70686) (w 0x19c0b7c90b0722 0xbc27e803708ce 0x13f4233890a80cf 0xab677e87b48487))) (q (q (w 0x13f401b846702dd 0x11ec3ae416f805e 0x3cc58a889a8563 0x1c541a480890582) (w 0xb0624c84fd04d6 0x274166c2cd0679 0xb0406bc24501ae 0x10da122c4fd08ce)) (q (w 0x48c166828d1506 0xe4402582b3024e 0x91406b80f70486 0xdc033816f068a) (w 0xbe017826b0606 0xcf201bcc2d0dfd 0x22ba00dc0ab0036 0x86c5924067810a)))) (q (q (q (w 0x1cc1fd806481af 0x3ec0c0820500da 0x10a46ca40658072 0x2d0c36e406d8992) (w 0x1a1419d8a6a80e7 0x2184042885a8247 0x217c12b88ce824f 0x816045881882df)) (q (w 0x62e15584ab0315 0x5a121c37110bd 0x40446c417982f2 0x234423d88b2848b) (w 0xace15f850084d7 0xe842cf8ec9002d 0x273c3bf834d133a 0xbc34e833d08d2))) (q (q (w 0xd344ce8492857f 0x298439942c1867a 0x3aa166c14f0b1a 0x3042ed864107a6) (w 0x3adc5a9865b066a 0x214445f8733088a 0x10ac166839108f2 0x17fc384880b15c6)) (q (w 0x8ec3358cb8859b 0xf54399830189f2 0x2b8c58b8bf90b2a 0x17fc384842b1016) (w 0xbf43358da68633 0x13e41c681631972 0x22ba197c6a50bfe 0xcbc3998b5f059a)))))) (q (q (q (q (q (w 0x1c242ff83190856 0x15fc45742cd9016 0x9741864319919e 0x253c457432f853e) (w 0x15b42c28e4511a2 0x194c6db433591ae 0xd0e4c987328677 0x2e62228cf30171)) (q (w 0x142c1abc3f30ee1 0x5fe328817f06bf 0x61416580530de1 0x34c08a822880a7) (w 0x3b407387a4822b 0x616660853481db 0x19e42e482b70521 0xc146b787268453))) (q (q (w 0x102428b8c0b0932 0x204c45742b781b6 0x111423985890172 0x7e386801e8597) (w 0x2f82182c6b712ad 0x22921f1c4f709f2 0x12c16043fb89a2 0x100e2c98d248583)) (q (w 0x393c2018ec917f9 0xcf43be869d08f2 0xef41db899d06a6 0x3c32207c0170762) (w 0x1a3c3be8465043a 0xd4471f840f0ec6 0x103e00b875b069a 0x1b2402381a50f09)))) (q (q (q (w 0x100c12f834d14de 0xef41db8353133a 0xbc3b480170762 0x32f2201c33d081e) (w 0x11dc3d944138866 0x2b5c3b18403082b 0x2522201c34d081e 0x1fcc4e7441b8d1a)) (q (w 0x2b1221bc34d067a 0x156c1fe8e430c52 0x1c4c07f86a91462 0xd4c19e8007139e) (w 0xff61a681111782 0xff4233c58d139d 0x36521fec34d067a 0x11fe260833d0e26))) (q (q (w 0x1a246c70719c5 0xdec1bc834d08fe 0xdee21b83fd1d52 0x1c2ca826f10fd) (w 0x1fcc15843fd939e 0x1ecc1a6833d139e 0x11ec3d942b186f6 0xdee1fe833c869b)) (q (w 0x47c3be8d3d14b1 0xac4368875b0226 0xdec40380170d1e 0x1792089c0070eda) (w 0x44c19e89cf0fe6 0x2a46c389f08227 0xa34765834105b2 0x9bc4a681170462))))) (q (q (q (q (w 0x1c3c089840f041a 0x1a7433f876d067a 0x1e4017821d04b2 0x17440b585448153) (w 0x296403c80a902d7 0xd4c19e802f0efa 0x2a63b6868f0562 0xac41a9816b0679)) (q (w 0x1d6c344823082d7 0x95403c829d02d6 0x1df452c800d043a 0x1db434782b119f2) (w 0xac456b80a90ed2 0xb04201877c8153 0xac43b6841b0226 0x5a0b5c33d06a6))) (q (q (w 0x5ac727426f8b3e 0x44c1db83b1077a 0x5ac054821682d7 0x5ae2178a688153) (w 0x15ea160c5b316e9 0x2541b7437b8d4e 0xdbe34288d4812b 0x8a1fec3af14ad)) (q (w 0x1a9451140238d2e 0x676264819c8807 0x21c2207c4f9127d 0x1a740c3441b8d22) (w 0x7ee17e81fa830f 0x20f221bc0850cc1 0x1adc609447f8d1a 0x125e3458a468927)))) (q (q (q (w 0x137a130c2611361 0xdac3a944a384b6 0x12ce2d685cc895b 0x318a260c29f0e61) (w 0x1a9c60d44c38bf2 0x137e12f898c898b 0x246227ac25d0c29 0x97406c45218d46)) (q (w 0x4a632c812881b3 0x4d2198c5f50661 0x1a6411541359226 0xd9e1b38a328457) (w 0x692297c64b130d 0x163c29441a584ba 0x14d63478a388a53 0x2042085c2550215))) (q (q (w 0x1c0c0d042558db6 0x14ee2bc8d1c8343 0x1782039c68f00e5 0x27c4b445458fee) (w 0x6260c480a88af7 0x5a2c1c7fb0459 0x80400b41ff83fe 0x80e10180168403)) (q (w 0x5a095c12b002d 0x83400b41f583ea 0x166e2cd8016841b 0x5a2c8c591002d) (w 0x165400b459d8b3a 0x165e2cb80168b2b 0x5a107c20f002d 0x11400b41f783ee))))))) (q (q (q (q (q (q (w 0x12e0258016808b 0x5a01fc03f002d 0x4bc00b403b8076 0x54e0a98016825f) (w 0x5a096c12d002d 0x10c00b41338266 0x9b613680168087 0x5a0bac175002d)) (q (w 0x5ec00b417382e6 0x5e0bb801682f7 0x5520abc15b02ad 0x56c09e415582b6) (w 0x5de0ad8214827b 0x168a10ac15b0b4d 0x56c138459f82b6 0x9c62d684a482b7))) (q (q (w 0x1dda252c2211229 0x168e2c484f31af2 0xcf42cd825f0ef9 0x35e435387768b4f) (w 0x11ec3d987d30b46 0x52c2d385990eba 0x166c2c6877f0efa 0xac456b45a3867a)) (q (w 0x169c23a87628b4f 0x2b54498821688eb 0x1ecc0388777024a 0x2a4361830308ea) (w 0xef41d88351133a 0x1a5429e85bd076e 0x11d62d183530562 0x11d623a802f0ed1)))) (q (q (q (w 0x85a09ec1af0279 0x4f429e42178d26 0x11d410b813d8a86 0x85e1a982b10b46) (w 0x9bc23ac04b0741 0x26743ae833d0b47 0x21443a45a78562 0x5d22d6c87910e6)) (q (w 0x15544e780dd0b2a 0x1d6087811100ea 0x1df2087c6a51851 0x1d8c51985a31b8e) (w 0xcf4087877f08ee 0x26741a883530562 0x44606e889e821f 0xd0419f827d05ad))) (q (q (w 0xb5e06480ff0e26 0x1d6003820d00e9 0x1da43c282631a25 0xaac0ed820d041e) (w 0x11ec3d980c9001a 0x1d44ce85a30eba 0x155605482b1067a 0x2a43be8caf0fa5)) (q (w 0x11ec3d980c9001a 0xac44ce85a30eba 0x3c822d8c33d00ea 0xcfc76784f30d4e) (w 0x37407f871305ae 0x1ecc2aa85b10ed2 0x26742d1875d08f6 0x1b0c158833d00ea))))) (q (q (q (q (w 0x3241a642d78152 0xf44155800d0562 0x3616b82650152 0x1a4c10b84670279) (w 0xac419e800d0eb6 0x13ea006c2d706a6 0x1d7c5db86a9092a 0x352403c877f08c2)) (q (w 0x21404f875b1b1e 0xac419e800d0eba 0x87416b826506a6 0xedc1b3400d8efa) (w 0x3401780070762 0x2a6324800d8562 0x343b184790b4d 0x1792064c02f000e))) (q (q (w 0x1df40d28d6d0826 0x1d8c158833d0fa6 0xedc1de83b1133a 0x340178769000e) (w 0x1de42f240078192 0x1d8c158833d139e 0x13cc3bb40c9801a 0x367c3bf413d8312)) (q (w 0x162435386a90eee 0x3243be87d3027a 0x1d8c20a800704ca 0x15c3bb400d801a) (w 0x1df409e85890d4e 0x1d405487b30fa6 0x1e19e8007001a 0x91c11081c302fd)))) (q (q (q (w 0xb9428585b70496 0x10bc5f6400d8d5a 0x32634b82408153 0x15642b181550b29) (w 0x5fe65485ff0cd6 0x62610181f70325 0x33c20e1c40b09c5 0xdac6fd4203853e)) (q (w 0x9bc1d142178266 0x1a8412542218096 0xfc19342b185ca 0x8c40098106864f) (w 0x1cd414b821f06de 0xc9c3be40138e5a 0xcfe02b885e820f 0x160a1a6c4b517c1))) (q (q (w 0x11e43db43538b7e 0xa6c6f043678f6a 0x16602c88728537 0x344442e8cf90f59) (w 0x144a1b7c85b08f2 0x304400343b19dc2 0x20042c7852507f2 0x267461343b78716)) (q (w 0x1cca1dec8910b56 0xef640583bd1122 0x233c46b8e4518a5 0x269406e80aa8817) (w 0xa7c116441390ee 0xd4a20ac58104ca 0xef2233c58104ca 0x33f21dec08b1392)))))) (q (q (q (q (q (w 0x364188879701b6 0x309c3ec873305c6 0x128c468838b081e 0x9b408b885f03da) (w 0x21dc11e824104a6 0x3c475a4495805e 0x235c11b801b01b6 0xbc43b885f04ba)) (q (w 0x1e5c4f787b2846f 0x8dc11c826d034a 0x125442f87d905c6 0x8de017887711ae) (w 0x1f6434e825d1239 0xbc43b821b10be 0x134c29d88d8892b 0x50c4a7840f119e))) (q (q (w 0x7b4251815f11a2 0x9b408b885f0b0e 0x125411e824104a6 0x21dc46b82370932) (w 0xb8c3ec4237805e 0x125612e88d71bae 0xe5406d8905134d 0x217c12e849504da)) (q (w 0x12560178877051a 0x3c41ca83ed04d9 0x1a7412e80d90f2e 0x235c1c888d3111e) (w 0x1f6442f802f10ee 0x1a5446c88cf1c8a 0x8de24a82370d22 0xfb642f818d0fb1)))) (q (q (q (w 0x114c0b380b10e71 0x253c4678d8f04ae 0x52c0a282ed11a2 0x223c1268c8916fa) (w 0x87434e867d11a6 0x1ecc020841304b2 0x8dc19a885f07da 0x2c63ec83bd117e)) (q (w 0x59e0a1818710bd 0x2c219acc270685 0xef445f823702ce 0xd943d940b19bd2) (w 0x9bc0258425074a 0x2b1c787822082cf 0xfb6644826c846f 0x10aa229c02702f2))) (q (q (w 0x5ea24ac6390c5e 0x114c1d2849507da 0x8dc3ec885f05c6 0x202c6f484130f66) (w 0x2c40b3826f0096 0x247c60c84a6846f 0x16641aa8021004e 0xe8c1cf87b31bd2)) (q (w 0x13e420c850709aa 0x2b1c5bb840f09c2 0x14821f6c80b0e66 0x137c42f44538296) (w 0x309c1bf838b11a2 0x23441bf8452892b 0x1fa412f840d12ba 0x217c0208365095a))))) (q (q (q (q (w 0x103621284950f66 0xef411b849507da 0x10340b342378162 0x2b1c20c822082cf) (w 0xfb640583ed0e66 0x56430886071731 0x309c27b86bd0716 0x2c411b816707da)) (q (w 0x2cc76640b1877a 0x1af42a882cd178e 0x33e451f84bd09ee 0x97429041678116) (w 0x55c01f85730826 0xdfc3d988d110be 0x59c39986e719b2 0x22c22288af0286))) (q (q (w 0x5cc197826c82cf 0xb8c0d281850312 0x305c490802710ee 0x1bec32d89830d7e) (w 0x18643ec880b1732 0x8de3cb844510be 0x9b4097828d0471 0x9740c2832f061a)) (q (w 0x9221dec03f0826 0x8dc16c83bd1526 0x234442f89d70ae6 0xdfc1fa84010f66) (w 0x13e4373860519b2 0x23640458445115e 0x165211bc8bf19f2 0x21dc2ad88cf082a)))) (q (q (q (w 0x17fc47e80230cba 0x28fc25e8551059a 0x11140b382370e66 0x33e446c808b0d4e) (w 0x2543d94167917e 0x22fc0b383af0766 0xa7c4d2874282cf 0x11841aa840b051a)) (q (w 0x332c26786930d2e 0x33e446c808b088a 0x8de4578479117e 0x74205829f0825) (w 0x1184349835506f2 0x336424e802308c6 0x33e446c808b088a 0x11e40b38237117e))) (q (q (w 0x104a124c0b1115e 0x275c01f879701b2 0xfd420087b310be 0x92451f87330dce) (w 0x22fc3ec808b088a 0x11e40b3823711ae 0x217a124c0b1115e 0x1b9c549837f08a6)) (q (w 0x11144688a3f0e66 0xde64578585117e 0x118c3498467119d 0xde466c849d0046) (w 0x59c46b82370492 0x111467c808b11b2 0x2c44578479117e 0x2c612d83108047)))))))) (q (q (q (q (q (q (w 0x1eca0b3c2e3065d 0x202c57489e31482 0xf145eb423790ee 0x1f64591823711b2) (w 0x8c3dc8445147e 0xe440b786930a92 0x2b3c4f1416f90be 0x21dc34781ad126a)) (q (w 0xa34155829d11b2 0x6b429a4249888a 0x29641b987b28767 0x236445588cf0d26) (w 0x21dc16688d70766 0xece75b87b90492 0x23641deccaf10bd 0xfb63ec87b90766))) (q (q (w 0xfb434789e308c5 0x5bc4688cd91d6e 0x8c3dc84450492 0xfb4679873282df) (w 0xe721f6c891092a 0x6ae46888cf0356 0x81c0d5846f0f7d 0x235c43b8709084a)) (q (w 0x33cc46c8467082a 0xfb444884950e66 0x214467811f0d12 0x8c405816f115e) (w 0x6ae12b885e82df 0x1a4c51f8eb717ad 0x11140d588cf010a 0x6ae01187b90492)))) (q (q (q (w 0x23640d583bd0765 0x6ae3ec80230f72 0x33641cec9e31dbd 0x8521d9c68f088a) (w 0xecc1ce889109c2 0x5bc22281ab0d1e 0x6ae591885e82df 0x1f641d988d9054a)) (q (w 0x2f5c24a8a3e842b 0x258c42f439d888a 0x278c27088d703da 0x1f6406f8215073a) (w 0x1a5c04887b91682 0x8c0b7802f10ee 0xbc65f887682df 0x85642f825f1cda))) (q (q (w 0xc4418281ed11e9 0x2c8c146829d0d22 0xe7617180df04be 0x35a46a88bf517c9) (w 0xe7443b81ad059a 0x1f6410a88d910be 0x22bc24a840f0e66 0x8c3dc880b08f2)) (q (w 0xba10ac16f117e 0x23440a58877030e 0x13844ff88d6877b 0x345446c839d0e66) (w 0xef43ec80df05c6 0xe76457849504be 0x217a1dec29d1b35 0x8c3dc8479073a))))) (q (q (q (q (w 0x5be10a816f117e 0x17ac3298bab1731 0x52c351855317f6 0x1e450b8090842b) (w 0x5ca1cec52b1312 0x92459143ed83b6 0x37c08544018122 0x42e17180230f72)) (q (w 0x8c3ec81ab0f71 0xa3414e896c8357 0x1f6442f84010356 0x9b2200c0230f72) (w 0x5bc42f84010216 0x83c0be410b8fb2 0x2c2c09781030803 0x22bc025826f0f66))) (q (q (w 0x22fc181802308f2 0x102e0b7826d0216 0x1eca206c09d0471 0x22bc1ca840d025e) (w 0xa74136840b08f2 0x8c3dc81ab051a 0x42e08588bf02de 0x6ae54580790a55)) (q (w 0x102e16682fd02b1 0xce40248aef02b1 0x12c137817b0816 0xb34353802f1016) (w 0x102e06e8709041a 0x2bbc0ac87cb02e5 0x19fc40583390092 0x92410687090d4e)))) (q (q (q (w 0x22fc42f82590f72 0x8c20588af08f2 0xbc166816f01ba 0x1eca19cc10b10ee) (w 0xbf40ac81730256 0x37410683390182 0x42c43b82cd02de 0xce601f87b2859b)) (q (w 0xce2166c16f059a 0x4cc514433982de 0x6aa205c5910a46 0x217c20588cf1c8a) (w 0x9241d987b311b2 0xe2c19a43b391ae 0x22fc23c88af0b2e 0x8c3dc8cd90766))) (q (q (w 0x42c43b816f005e 0xd0a19ac339059a 0x22bc2cb838b081e 0x111422488bf08f2) (w 0xcd619c816f066a 0xfe401283cb0155 0xe8c39987b308d6 0x1a9c06e84751326)) (q (w 0xd0e23684490cda 0xece46c84af04a1 0x217c67781ad0489 0x21dc353802f08d6) (w 0x1ee445f80810cda 0x299a122c877005e 0xf9442f83b3035a 0xd0c2ce8245075e)))))) (q (q (q (q (q (w 0x1ee4447866d0cbe 0x234446b8877005e 0x2a2c42f4245917e 0x20446c82ab0687) (w 0xece01787b9117e 0x3040e6828d0685 0x1ee404080dd0d4e 0x6b435b8b77005e)) (q (w 0x11e445782450766 0xb3419c8335117e 0x42c011816f10ee 0xf8422381b6839b) (w 0x7fc06182c70bc6 0x6b41bd8733039a 0x22bc1228b770766 0x1ee445f808108f2))) (q (q (w 0xce4017816f0046 0x42c43b82cd066a 0x8dc4f180728187 0x111435b81ad159e) (w 0x2a2c69d88ce835b 0x236442f82510356 0x30c1248445035a 0x235c19a88d10ada)) (q (w 0x42c43b802f059a 0x8c3dc888f02de 0x30e4cf839e8047 0x42e2b6852f1475) (w 0x1a5c23189cd0479 0x6b62df881682df 0xbc0e6c33f0fb1 0x8de43b802311b6)))) (q (q (q (w 0x8f601181cd11b5 0x1dea040c0810eb1 0x2b5a122c3630b32 0x9b451b424986e6) (w 0xac4123821b0296 0x11e44578b8b11a2 0x23409d8249117e 0xb9412e833f0d2a)) (q (w 0x1ecc11b802311b6 0x8e2163c85f0fb2 0xb1419f828d04da 0xabc01287d9030a) (w 0xe2c21983a10f66 0x39144ae88af17de 0x236c2b285810afe 0x233c42f82370046))) (q (q (w 0x15741234025858e 0x8c46d82e517be 0x63a0c2c38b046e 0x235c6eb82b10676) (w 0x234c0c285970b26 0x974012867b05ca 0xb1c467869910be 0x3c01188db046e)) (q (w 0x194c08d8aac830b 0x398c158818f15ae 0x97433d88d305ca 0x236c11b88cf0d32) (w 0x11e445f800f0046 0x9b406b42af915e 0xabc73182b1025e 0x6144578479117e))))) (q (q (q (q (w 0xb1c42f825d004a 0x9601188db046e 0x9b40558a5b0471 0x373406bc08d025e) (w 0xb9401288d1047a 0x236c11b885f04ba 0x28da012c7b30046 0x76c0bd4185811a)) (q (w 0x4bc11c42378286 0x7400c42af811a 0x9402087b28033 0x1a5c00c87b2858b) (w 0x574012c025047a 0xfc055415d858a 0x5f470f8178858b 0x1460288064858f))) (q (q (w 0x255201dc03b0801 0x19a032c2e90bf2 0x19e468895d0ae6 0x7ca166c3f50b9d) (w 0x375439281610062 0xa9c14a82d500f6 0x95c08f8d8f00ba 0x122018c21d1a96)) (q (w 0xf4c50940498d4e 0x175c18286dd13d2 0x5a20b0c6910d6e 0x13dc25f8b190166) (w 0x115c1c740b38d4e 0x95e23b887483e7 0x5a089c0090225 0x10c3df812b8256)))) (q (q (w 0x35047448ef9041a 0x83409542a78aca 0x4ae021826f0f7e 0xba630284710c85) (w 0x72e59380850395 0x11fa0fdcaef03f5 0x17447298975154a 0x12c35a82be866b)) (q (w 0x163419a4339888a 0x54c7004335957a 0xb4c492433b8b2a 0x2ba42498a2b09ee) (w 0xcfe3478a3485a7 0xbfc769827d05f1 0x4fb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(2,8449545644995674964101),(3,132),(5,119860593524869),(6,2576175540341027697636788979302455),(8,3837233546495422439429),(9,65300860881368578053231572153597788200),(10,139654150996065),(11,8560081975006121230376),(12,134154713899141),(13,1080965076712947860),(15,1139543211977056444),(17,17114595424),(18,15034130528),(22,766336079112978968941850676386615730740409119667629965356),(23,1581108),(24,1315896430828067910614991632715846988947857437),(25,1182081065117144116862471870495795931863203844),(27,631424986976103888760581185726),(29,72846340749784110129520680),(30,8301940153461960220805),(31,9195003944),(33,110510113595432),(34,9731907624),(36,9408979020801700765858),(37,13490004008),(38,16980385985),(40,106114483101829),(41,6383294111765480218676),(42,1139537164662710374),(43,69822679785503),(44,109964048605248),(45,2576128491666883062675690609803295),(46,292185283408942786960655982628),(47,1085498367583961289),(50,4686036009553746206767),(51,1035951073892573280),(52,1085498367583789222),(53,8265082702908995412124),(54,9445818456958303740061),(55,7674773364157073948808),(56,140202833756358),(57,633901773896658352168087757010),(58,16174571560),(64,3726625144595340927005),(66,15369674953),(68,10537312308),(70,10000310324),(72,14295408692),(73,86321663090740),(74,981901830580838533),(75,117108525670452),(76,117107988668468),(77,68726725247027),(79,15101239497),(84,8892375605650247983240),(88,2398355982998930006048),(89,77380661434344974186725533),(90,1153060607929073883),(92,1139527817203605666),(96,140200686117036),(97,5111721884059016016654651305984136),(98,8892375602350102446216),(99,42540468506039465927891830389152694429),(100,7859159749997756579892),(103,5111711971772292256281481385705525),(107,41108384993589063078805544),(108,508942495712010257),(110,12953526312),(114,9335065932722716860578),(117,990909030037299348),(118,85768417058849),(119,65134727669258640914445609774994751534),(123,16912449588),(124,76473634987712129393188917),(128,562980193548083220),(130,307041168527758110209454997532),(131,8301994206005148696616),(132,1153045213557817489),(133,42374132388109497791068659828170391622),(134,224307217989731),(135,1148528416770785377),(136,77380661164105355031191592),(137,1335420),(138,42373706457516890374138318814360731700),(140,4612194960922965811241),(142,382836208453361669),(145,4949435369220960920698839047266357),(146,69827377856572),(147,117104699834422),(148,9445881518349881163976),(149,5172611203132910960414599312089128),(150,125905692565544),(151,90718635196456),(152,125905154768936),(153,125905155432488),(154,77380661294733385805430946),(155,1085494519158644788),(156,8560320682279919001733),(157,125905155432500),(158,123710024482871),(159,139649050722388),(160,4685909879623900274705),(166,1148550411231813822),(167,132506655170767),(168,262464748901864310168371920935),(169,127005338427432),(170,11678310441),(171,15436406825),(172,15436464295),(173,105565531840553),(174,1835104),(176,633902378470275652668515172404),(177,9408924972110560370878),(178,1148557009375371469),(179,4611978782643293782047),(180,633902378470275654318923940002),(181,123709689569481),(182,562996686356914205),(183,4320673236011461069780877308756020),(184,39881464787867211366673217355617304617),(185,6789194543930004275240),(186,8560118009300832780328),(187,8855301943827497320489),(188,8560118003803140194344),(189,8560118009300832550952),(190,8560118009300698333224),(191,633902378211998712142027604142),(193,1153045214363558048),(194,1031425481684066356),(195,3691421734),(196,1085469776657268776),(197,563009333559205917),(198,35737819324447),(199,292185888093218029507963068420),(200,38388006918186353922859061),(201,102266259734690),(203,572019281996062765),(204,69218825511269061469970484),(205,37783433390964441904250925),(206,1013431975707648145),(208,631425893485992153444842225716),(209,6973441252752773013536),(210,292764215100563473),(211,131954348261448),(213,527400239836867544817705869365),(214,4686036006804832821277),(218,140754468741339),(221,4685981958661636489263),(222,77077913371531360362569890),(224,1035897740129132597),(225,4169401060405050343455),(226,292185285143143903719154114592),(228,138551887888481),(229,1135033564229763177),(230,123153825923125),(234,21104029996760417651578760934153502749),(236,1958031),(238,4685765759487485222944),(239,631425893670518139329705582754),(240,9408979020254428274894),(242,123708816728197),(243,116561655931021),(244,34156213156219589822447661),(249,9408979020804184105148),(250,106114751782952),(251,132503030849576),(252,8859410495),(253,631425591254379601259461312565),(254,1085469776657268881),(255,106114751766568),(256,97318390079528),(257,562985691240636436),(258,1013427026496077981),(259,77380144830927622167339181),(260,9445881518900643741918),(261,16443490502),(262,132504104607784),(263,132503030603816),(264,900801843922632732),(265,463904850238169129),(266,5172633486050039023532497707655209),(267,5111761501465224981105808101122088),(272,1085481872896081960),(274,12550823988),(275,12013756469),(276,563017030543646797),(277,38388006967747942472499229),(278,527400239504812618151795007529),(279,140202833715393),(281,4685981958111276490793),(282,9076843046387410673871),(283,8560117987302747471911),(284,846777896022474804),(285,1148545463832297679),(286,15033172021),(287,9002839868169239298100),(288,9002857882567748780084),(289,15034023990),(290,1085493418036633736),(291,34088619008038),(292,125908376657972),(295,4686036006805034360880),(296,2535581006038571652189612952322077),(298,5132046386948660105942762339450932),(299,116561118240832),(304,4612194960923569856553),(308,980486294325943126886036389920),(309,126458871218278),(310,12415565864),(311,132506789158952),(312,1416267481563275568673602786969479069483614252),(313,636359517689497836690741559436),(314,633902378027427675418155098274),(315,531458295094247479),(316,445108944398547324652849686289373655826470),(318,5192923331761572848961156747354286),(319,1108009217485824201),(322,123158725656640),(323,34154552751089623146684445),(324,9445881518899099820187),(325,1022421581635739802),(328,59380540940356),(332,77077544260947371249631272),(333,4169256928722756739117),(339,42374030995880008535476036985103917120),(342,1026930676673093660),(343,846777893941313576),(344,571992890562502706),(345,72542928523078913267302432),(346,869298643609600157),(347,5192853998652575074272923622055969),(348,9002853371271070253108),(349,139100906020916),(350,1139514621251829917),(351,905329637101436983),(352,105561505751093),(353,1144000075648450588),(354,828750302299594792),(355,8560325179281603887144),(357,76473634888625786536591432),(358,9445818463005751959728),(359,139100905775156),(360,9408979020254092689609),(361,633902378470248624474218307746),(362,262463237633904823839481896966),(363,117106847162408),(367,572022031244599355),(372,9445881516150992003248),(375,69826370822199),(378,4686022464666782310447),(384,9408924972660920279233),(386,9445881522748867059900),(388,77077913376038258994585776),(391,851216067862069280),(394,7822284264151601283133),(395,38387748627738325342937126),(396,1026943873765417056),(397,887259709831790612),(398,134154713989189),(400,348491517859476152316468442728353120551004),(403,8301994206005149343784),(404,4685981958661636341798),(406,4685765759487552249885),(407,4611978786491718869024),(408,314474553079813667132507963450),(409,14832582811),(410,633901773564576426993888272546),(412,9002970485204762157096),(413,9076883578784056729640),(414,1966212),(415,633902378470248625573729935522),(418,1966243),(419,1080933736537448515),(420,1135023664799686749),(421,138554573168781),(422,8855450586807073882316),(423,126457663258823),(424,14161297540),(425,527400239836867544817437417513),(427,33854018585813373099032620),(428,4058752127205955264553),(431,21103969164386584899639153138088656940),(435,116561655595036),(439,626458110855148910045647249439),(440,13422567478),(442,13422567454),(443,954875284611965060),(444,5172583969056620303816364279889961),(445,1153061708447400155),(446,1148544913673699529),(448,4870512445942674137117),(449,1468216364308684806),(450,6612323053149176147849728093126662),(455,15436906723),(457,77379554490081816338759708),(458,1080974423836852276),(460,9445881510652762874046),(461,38387748699819012279222310),(462,527400239947588543308628459576),(467,9408915964909292347578),(468,900789752851865655),(469,15369789653),(470,123315119551120690450546719),(472,40878466961410821040019089664431931552),(474,131948576833584),(475,1144046262251462857),(477,131954818023509),(478,4612068860133600829469),(479,531488534885449778),(480,8302016731151454511206),(482,671105067646361629),(483,37783433390990833404936269),(484,8154023897611037483037),(485,77078245480485829779923105),(486,171521921312983163427853515566111798018092),(488,527400239394006052919971323945),(491,14227873822),(494,9335160520960953245874),(497,140203840495820),(500,959381633353982085),(501,140204712927422),(502,6789149506832339181608),(503,14227873846),(504,463926292258414633),(509,1139532215585316948),(510,8892371100950639321293),(513,1153061709319823567),(514,8486074299785392431159),(515,72846562295392469364818062),(517,1040457422299242536),(519,140203236384969),(520,4612100378732915884061),(522,7858875980883390013481),(523,549708249001811721650374246452),(525,1139511872741154868),(527,1139543211977195725),(533,140754603065563),(534,9335178530960543686844),(539,77078356138427324688515124),(545,109964048375872),(554,309519165813126859626188832821),(556,123709756710964),(557,9076834034239279841480),(558,2576175535806227546357594954498079),(560,120960574849172),(563,7858875987482875699241),(564,127007083004036),(568,140754602827983),(570,1044945627757707304),(575,76473450461726246140805320),(576,38386973733881740836397085),(578,1080969473349263401),(581,117111747322013),(582,1148550411231920336),(583,563012082002665501),(584,8523341871),(585,9408979014206577189026),(587,3136216739298283003933),(593,4169428067157797052452),(594,172882053839318332560189742055211030380585),(595,8191246171624019492916),(600,1013411080959991860),(601,33853944789819433645621292),(608,73751264200020963558432829),(609,4685941425715099918383),(610,9408979012007419756706),(617,1139542661952815261),(621,77380550627781392973037775),(623,56629546901545),(624,140204713058511),(631,9408924972110761762992),(634,436884902009823263),(637,1144037465621504206),(641,950360687451996212),(643,116011966939273),(645,572024230267854903),(656,3837386676579871416358),(660,76171329727820527799181445),(662,563017029335392285),(663,631423777164660360175984369734),(664,76774648804329548205760565),(665,139103322153012),(667,76473450434700799079153736),(668,959367884894674996),(672,1062977070777794724),(674,42374233824928107588562347179885576256),(675,4686036006804967137335),(680,1098998719897116820),(687,1135037413527888044),(688,495452590638030889),(691,1139527817203261573),(693,35062649252997781944344614),(695,14899790003),(696,1153061707440578720),(699,1148557008704381135),(701,604184563050077048023656579220),(712,128108608659496),(714,132506789404712),(715,128108608430120),(717,132506789388328),(718,128108474212392),(719,1080992019110461481),(722,1049465172316979241),(723,89069300809768),(724,71335183677961896652873934),(725,959379983817744517),(726,864746109674258496),(730,68725584339004),(731,563017030409134125),(732,8302030241949530955840),(733,1080922741421121609),(736,572025875844210733),(741,38388006918186353922916405),(745,9003096601389707141321),(755,1135039063399170220),(756,1135037413527748797),(760,4169432591651031146543),(765,125908376780933),(777,1080995317645164718),(779,9445746397715535241373),(787,139104328884437),(790,1044962121103253649),(792,15099961385),(795,279808000370424893023302664236),(798,4685765759487082487825),(802,5192925804921273141655915116216513),(806,596757224676790201968663527488),(810,531470389520818214),(817,1153045214564819104),(818,1148548762098712766),(819,138551887888469),(826,72846562344937014544728116),(832,4612194982366664163396),(840,16980549684),(842,16443547700),(843,16443416628),(855,314474553079809162984198832194),(858,1098995421161267333),(860,5192928275054083547759193950183465),(866,4612172464368527114300),(867,4612194960923167137824),(869,68727664902236),(873,37782916828106974120386613),(876,292188910518474554870438731817),(881,1153060608667254972),(889,4611978783192244264977),(893,1153061708313116862),(894,127008694223055),(904,348491517981192895277601423239033053151388),(908,4686035980413466746912),(910,1787965337157812228),(912,563009332753956893),(914,31435797804513967284232230),(915,69827377856604),(916,70126110207823587592184006),(919,170159960956102633712153737105174216163372),(922,1769972931565568044),(924,1783483730447679532),(925,72846082571946966780412040),(926,1819512527466643500),(927,1842030525603495980),(929,544758000333995134207485255828),(930,1085493419378811013),(934,4611978783192512798752),(935,3318087),(938,37783101295547711215804457),(939,14610298737421724516418),(943,127008492921033),(950,16912515196),(951,4686035998006323879967),(952,33854018585804027250196524),(955,17046732926),(958,1081398),(961,123705862897680),(964,123709353992325),(966,8892375595753301155976),(967,572022028224618549),(968,633893309312767021187264168093),(974,8892371089404626256068),(979,807172572984498698003656851528),(981,864760951738982455),(984,1135039063399170237),(985,15033466976),(991,9408924967160811716770),(995,959370087072415796),(1000,4686004450268272803871),(1001,1081374),(1008,1085494517682479270),(1012,1085494517749588101),(1014,1099010264769568880),(1015,77078282130749906077515828),(1016,954875284611965093),(1018,2150190453584585946956089062998020),(1020,85771571437601),(1024,130857387729097),(1025,75566940564456010818404530),(1026,4686022496006085025847),(1028,604184865318429938479321612437),(1030,8302034745000006516893),(1031,1153045206041075745),(1034,631425893670464097783578378397),(1035,572025879400980509),(1037,1153045214363517088),(1041,9445872508950864896200),(1048,131948576514089),(1052,77380144848955216427032752),(1053,633901773896662832674883518516),(1056,1031445275242692756),(1057,314468810017930061362114166815),(1059,4686026973214279131174),(1060,633898146455049152787792527496),(1062,21104030011616605038728964089338888248),(1064,140754603008207),(1065,15089999660526313381934),(1067,9335137994716412084412),(1068,1044962121103253671),(1075,572022030170808351),(1092,1134992872366907445),(1094,125357748199465),(1096,140202028425417),(1098,3984965149812410720297),(1099,1013431426018943109),(1100,2398355983548215975953),(1102,12818243637),(1103,77380661164109754017267869),(1104,125358553669749),(1105,4686036006802416959543),(1107,1153045213558153376),(1108,77078356160951921774698550),(1109,4612194980714644938793),(1115,9335079443514820132892),(1123,9335047906772287815708),(1141,828750302903599156),(1148,1157564208629153856),(1150,1148550411634647206),(1154,2398346976349900767263),(1155,2398346976349900759069),(1156,65894131933376791251796104),(1157,14228717665),(1158,131956831232054),(1159,572025880072405054),(1160,572025878461472799),(1165,572025878662799391),(1166,4353724366161250238495),(1168,1098995421160743045),(1171,131956697014313),(1172,572025879938170940),(1174,959382182840803380),(1175,42540184515161370876649045244567633988),(1176,123709353599028),(1177,4353927054535982620742),(1179,120960574963764),(1181,106113677393950),(1182,9445818456959444811977),(1185,4949479940506231163898995815284884),(1186,508967237945262128),(1187,8597047484457519939624),(1189,101709120978984),(1191,127008962584742),(1193,1134992872098414645),(1194,572025880072536126),(1196,3726535067654991265837),(1197,572025878461554743),(1200,69827377872958),(1203,77077913376038260135559344),(1206,959370087072170036),(1207,9445818456959310438560),(1208,860276043876335664),(1209,81919253856308),(1210,9445872508951536042172),(1211,101709120962600),(1213,1143996227424780340),(1214,69827176415294),(1215,1130473333377974334),(1216,262470492037476332793191841836),(1217,138003005079700),(1221,77380144857964065217847501),(1223,38388006751547669480865821),(1224,8560302679977648242821),(1225,1044947826982305928),(1226,9371981886631671406633),(1228,9445872508949925167261),(1230,13355991172),(1231,9298167940976811319452),(1233,4280113056093489889316),(1234,88521222914112),(1236,4685936895723972141087),(1237,4612122898381125427220),(1238,9335052421375286984858),(1241,572019281996005438),(1244,4612100382582213353508),(1245,1135012671898640540),(1246,563012082741321796),(1247,1139543212379906212),(1249,572025878662783005),(1250,3726535069854014447636),(1253,4169401061505434361873),(1257,4685765759488022167590),(1258,828750302903599237),(1259,936835043887792261),(1260,2398346976348961234961),(1263,40546159957512830844208945597956562982),(1264,4685765759487552258079),(1265,1139532216055480416),(1266,9445881522749001547998),(1268,1139514621251829812),(1269,4279914871868275204132),(1271,990895282651799685),(1273,571992890495377446),(1274,140202833739969),(1275,8412616123095850721344),(1276,1080989263283986486),(1277,1080987620459790493),(1278,9445818464106941382829),(1279,4169256928722756640800),(1280,77078319244940828349309135),(1281,1148555905367113890),(1282,4169459613797343305769),(1283,628947897750361596845895565510),(1286,76775275619790801680613407),(1287,8855464086055177527368),(1289,633902378359595188228338614447),(1290,1144040764491153513),(1292,292187098568775819360322641958),(1293,4538421519069932724292),(1295,851275997957562420),(1296,73753035317191154129543332),(1298,900799097895395409),(1299,1157564199972110390),(1301,1139542661952872654),(1302,9003096605238333579460),(1311,140203169374408),(1314,139102516822173),(1317,995364245313847404),(1318,563017031214342189),(1319,572025879736918108),(1320,76168082668426718607573022),(1321,7084252354570109820981),(1324,134154714382484),(1325,851268844621643832),(1326,563017029335293981),(1328,9445818464106941358256),(1329,13825794191),(1334,572024230469492830),(1336,1108017460869406761),(1337,1013427027972497541),(1338,135255031505094),(1341,4353927054535982620710),(1348,1153045214564843613),(1349,32989040254996),(1350,42374132432687432042625728914939805858),(1352,4685981958661636407358),(1354,1153054010859184288),(1355,1153045214363123869),(1356,905324690909929605),(1357,572025877857476637),(1358,4685765761687112384543),(1359,68726724976693),(1360,1139511871801630772),(1363,69827377725500),(1364,121504558719036),(1365,69827377741886),(1368,126457259827241),(1370,9445818456958840709280),(1371,8855473099851636269140),(1372,69521056619354309393874973),(1373,4169450606598088564777),(1379,981896882443313314),(1380,76473561187221734990135458),(1381,572025877857574941),(1382,12885368873),(1383,1153061709319651535),(1384,1022420481855488052),(1387,14295793716),(1388,9445872500153832145056),(1389,13422469174),(1390,4686036008453496381469),(1391,66497856797758229383905413),(1392,56631627399206),(1393,9408924972108614082722),(1395,9408852908469007302810),(1396,9408979014205570556066),(1398,140202833731777),(1399,1135011021691519029),(1400,139651399532641),(1401,12483715125),(1402,463901551636135943),(1403,126459138875422),(1404,1134992872366907446),(1405,633902378211998707192077582498),(1406,9298194926832661831741),(1407,7379400259749999550525),(1408,9298059818841827450941),(1410,131954817966121),(1412,572008833481105439),(1413,905324690909732916),(1414,571992890360979485),(1415,887312493034242100),(1416,4612194980715517452305),(1420,77380661434359819607212218),(1422,139642339319839),(1423,4353724366161250263071),(1424,4169256928722756567057),(1425,292766964819157021),(1426,959367887646392372),(1428,1144039663100477545),(1429,125357748199454),(1430,125357748265065),(1431,125357748199478),(1432,1026937276695650388),(1434,131956832239721),(1435,117111478329396),(1436,16913301621),(1437,9445818456959444811983),(1438,1148550411231920335),(1439,109955995148351),(1440,14765695028),(1442,126457259827254),(1443,1135032463845720169),(1444,4611978783193183805469),(1447,806209208646565943),(1448,7047444454062500708488),(1449,604183655986723406334272274580),(1451,959376132909735988),(1452,1135039062928752745),(1453,38387896309805347112812623),(1454,4685981958111746252841),(1455,77077913371520365246292130),(1456,1085491220154228929),(1457,4169256927623245013024),(1458,2211045119104011747347490360803356),(1459,77078097884006443927306402),(1462,495452590436827177),(1463,140204713033953),(1464,572017632325591071),(1465,4300346252101958745229450726015008),(1469,981897982156210240),(1470,4353683833214512472071),(1472,9408979023552426025150),(1473,77380661434346623454306356),(1474,896302094599389212),(1475,6789185535631103860788),(1476,486445941139210276),(1478,292764215905869853),(1479,1148550411634614491),(1480,572025879736918076),(1481,68727262240860),(1482,563013731270271035),(1483,563013731270221853),(1484,1148555359906676926),(1488,611612505554079163135789662260),(1489,631425288912419899384035377314),(1491,14646949005897947717636),(1492,1139527816062410804),(1494,76473007604740136787935272),(1497,1035937875927834652),(1498,9445746381771073061040),(1500,7379400237759766896661),(1502,8560320698774203703348),(1503,4686035980413735206944),(1504,1613989),(1506,1026940575633997924),(1507,631425591586592153365460287678),(1508,4685981960860659916841),(1509,572025878662856735),(1512,1135039060915486825),(1513,139650796069038),(1514,572022031244574779),(1515,623995532539951397781544075412),(1516,9408979023553701355727),(1517,1153054010859290769),(1518,131954817966110),(1519,572017630178115639),(1520,131956026753228),(1521,1153061707440529568),(1522,1080990918122217668),(1525,106113677393948),(1526,1044962121103253640),(1528,73752887671172173986431108),(1529,9445872508951535780027),(1531,119860593524790),(1535,1085494519159070921),(1540,70126110207819738898301060),(1543,594281344819589377503037358216),(1550,8892357587952733921380),(1551,1144046262788169902),(1553,3800322043949963690031),(1554,126457259802709),(1555,17114554566),(1557,563017030878896181),(1558,131407076196551),(1562,3800358072196757004305),(1570,122604070322238),(1571,76473782561672966145056988),(1573,9445872513900143747292),(1580,9408979023553499766974),(1582,828750302903672965),(1583,8302030245798761529416),(1584,2398355983548215959569),(1588,70126110207819738898407560),(1591,103912372674652),(1592,1071983719806976166),(1594,9003096605238333579428),(1597,77380144848956865694474416),(1598,4280153591239049781284),(1604,4161200181),(1607,1062977070777794597),(1608,1098999269653364869),(1610,9445872506202152755387),(1612,117111881220245),(1619,127008492921030),(1620,9445881521099398504670),(1623,4611978782643293773853),(1624,139103322202266),(1629,1071984270166999206),(1631,562985691240456221),(1634,131956832010345),(1636,4685909894468984897567),(1637,1098995421161300116),(1638,1013430876330598560),(1640,1071984270166999241),(1641,4685765759487552249873),(1643,1044949476249731217),(1644,140203236409551),(1646,4280027466806761791517),(1647,382841706145816605),(1651,3578961115065449054239),(1653,9335137996365948010660),(1655,633902378359595187678180262094),(1657,139102516781257),(1659,91813382127671),(1660,16980287645),(1667,572025879736934462),(1669,4612100380382988746797),(1670,5192923328738667914020240177209492),(1671,14462751817976295047214),(1672,4685765759487887794205),(1674,4611978786491785797661),(1675,4685765761687112376349),(1680,8892344050210917433480),(1681,1148550411634647241),(1684,563009333223759925),(1690,9335137996365679403184),(1691,1153054010859307153),(1692,139103322153108),(1696,126459138875433),(1697,454893802491289620),(1698,3800484189480675614761),(1699,463926291520200745),(1700,463901551636160553),(1701,3726494533608875991045),(1702,9408979023553500029150),(1703,4353895502947090341929),(1706,140203907621009),(1707,123705862881296),(1709,35063018201414797586178116),(1712,1013416031379685512),(1714,2080887),(1715,131956697792617),(1716,9408979015304142626978),(1720,77380144799411770892746909),(1722,4612235521359776063533),(1723,127008694296777),(1726,1135026966690889852),(1727,126459138875446),(1737,17047535735),(1743,4685936896273862172703),(1745,120960574890117),(1750,463901001410486280),(1751,725115278295760944),(1755,4280113054993776877613),(1761,463904850171043881),(1763,56628540252201),(1765,88517128732700),(1766,572013781887410217),(1768,981897979001675830),(1770,2150098843603716459575852614696964),(1771,4169256928723025199145),(1772,7047165178653096476713),(1777,4612194960923569881133),(1778,2398355985748245848081),(1782,123705863176220),(1785,4686022498755535159343),(1786,1157557610485874752),(1790,8301958181607116439685),(1795,9335137992517052792977),(1796,77380144848943670346776751),(1799,38387896309805347112812591),(1809,752166012715458610),(1810,2535563671855448907461402672087084),(1816,4685981958111276572703),(1826,1080989269927731296),(1837,9445872513899338244253),(1838,9445872510601273245819),(1839,14966800539),(1841,69823350890549),(1843,4279937392065435312148),(1846,562996686424023069),(1848,77380144830929271837294767),(1860,126459139653737),(1862,797206957395509303),(1865,77078356151939224357576866),(1871,8560302672830822645896),(1873,1139534415614607388),(1878,1031444175731146949),(1885,8892344073304957108278),(1892,531481384569970729),(1896,864776894456184885),(1897,12886466733),(1898,7268503610982702424105),(1906,120960574849181),(1908,9003074083390563582116),(1911,270246217769000979),(1913,1144046260170244201),(1914,131954817966134),(1915,9003056068993060839629),(1916,1035953271506542656),(1917,1026930679089012800),(1919,1080973872201539612),(1920,1035937878343753792),(1921,1144040762612105321),(1923,1080990367291875392),(1924,1080989267780247616),(1926,5497584628317693558825),(1927,1085487370991116421),(1928,6973441252752772825119),(1930,2398328961401165701149),(1932,7379584939776221020232),(1936,135254830129350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a17cc14b1431 0x1a002c507000a 0x131c25b83438016 0x33ac69a87f086e7) (w 0xa0433581890a7a 0x1b0c08989751896 0xa062cd868d0ba2 0x24ba1d0c4f11675)) (q (w 0x180c19d81f70a3a 0x74403143b38b2a 0xe342038d3718e2 0x13443a406389e2) (w 0x2c641ea8c9487c3 0xcf40da85110016 0x100c1b983eb009a 0x9f2005c4f30d4e))) (q (q (w 0x75c35b8aed000a 0x2dbc1b98acf08e2 0xb4407284f30416 0x161f586c30226) (w 0x622072c42916f5 0x75e31d86410b4a 0x392168c5d10ce9 0x39651f848d167a)) (q (w 0x116a1eac41d09b5 0x1a1f2c6a709e6 0x29416343f58e8a 0x9bc02580c51782) (w 0x21541bf86b8818b 0x13cc04e80a3082e 0x28e3188be3085e 0x35f2104c6590411)))) (q (q (q (w 0xfe62c6814f1316 0x17fc4b389fd1745 0xdec1178be08803 0x64c0968a20881b) (w 0x196c35f8be10c1a 0xd1437c83990df6 0x14409a43998a46 0x8bc19e8be10872)) (q (w 0x13cc1a28aed13ea 0x1036576840c826b 0x3c8437d83ff07c9 0xd02209c4f3088a) (w 0xd321a0c0dd01fe 0xd365ab84631996 0xd0a223c0dd1769 0x8bc229caed147e))) (q (q (w 0x1be435e834288af 0x1a9c279845b829a 0x11b6318821288d7 0xc24530841d0685) (w 0x17fc5c78595041a 0x13cc352817e8613 0x10a42ed864082ff 0x5fe0bf838d0686)) (q (w 0x1a238c4f302c5 0x26a43f240098012 0x123648188ef10d6 0xd0a24ac2ab092d) (w 0x2a541a1449d956a 0x2a540c1849c895b 0x2a5c0368342893b 0xd0a036c0ff152a))))) (q (q (q (q (w 0x229c40d851b07be 0x56418f8174896f 0x1efc10381af08d6 0x31ec00481bd09e6) (w 0x10bc10686430c0e 0x4b429f41bd84de 0x1a103c68d0bbe 0x6bc0be431f807e)) (q (w 0x242c01141af8352 0x12fe2dd88b488d7 0x1bec3368c2d08e5 0x7ca263c6a70df2) (w 0x2e0c58c86770576 0x5841a184f70892 0x1adc27086910e02 0x5f203ac6a700ea))) (q (q (w 0x5f20f9c20f008a 0x166c5c381f7063e 0xc3226ac13104da 0x15c416c80db1da2) (w 0x1c0c0f083eb102a 0x1a9c2798263068a 0x4a4307827c89b7 0xfac5b784db04fb)) (q (w 0x21ac38186b703c2 0x9f45b744db89e6 0x1c0c35b81e107d6 0x1154430427d89e6) (w 0x1543de44e390d2 0x131466f88c68a0f 0x21cc1a284fd09b6 0x22ec0f08b6f07fe)))) (q (q (q (w 0xb42e28636898b 0x11445ca8d291a16 0x216c10e82031846 0x1a6c262829f0b6a) (w 0x22d445988b904c6 0x331423c888710e6 0x129a016c67d08d6 0x15c41ff8131013a)) (q (w 0x1c0c0f08b6f04fa 0x2aa101c4f301ee 0x22407a827d863e 0x2c8c3ea44c584da) (w 0x21cc26287b510b6 0x136e23c846b005a 0x21cc10184c515fd 0x11ac016847909b6))) (q (q (w 0x136e17187d6805b 0x147642e85119912 0x1edc42e8b230fad 0xb443a851d098a) (w 0x131418a452588d6 0x11ac28e85250406 0xd0a016c02d10ea 0x2f641b94203883e)) (q (w 0x2f6429b452582d2 0x13cc35384791176 0x1b8a295c46b005a 0x1c1c27085d906e6) (w 0x64c1418cb08a6b 0x7c29a86070686 0x14d61f58b6f09c2 0xf5407a86630685)))))) (q (q (q (q (q (w 0x14de2798707147e 0x87429b8bb90461 0x11e442d82630cfa 0xa7c361846b005a) (w 0x1d407b42318a56 0x21ac45481a080eb 0xb2089c1130d4e 0x2c0203ac23100ea)) (q (w 0x2b6c12e830d08f2 0xb641a1866301b6 0x28fc29b84c707aa 0x11ac279802d0e0e) (w 0xbfa03ac0750d86 0x10ac57386070512 0x13cc38384490972 0xdcc0b441a18d4e))) (q (q (w 0x13cc383852482d3 0x37943db42318d4e 0x232c29b825d062a 0x1e5411882d910ba) (w 0x13cc69b8129098e 0x201c235802d0e0e 0x110c43a402d80ea 0x14d2016c02d00eb)) (q (w 0x11aa024c0090092 0x2e62016c02d08ae 0xd2412841298bd6 0x8c6465888b0f6e) (w 0x2752144c66d08e5 0x3043c842ff81e6 0x1c2c44f81ff03ea 0x2a64087434981ba)))) (q (q (q (w 0x2cc0638342821f 0x1a9c35b870109c2 0x31e23b80228167 0x85a002c7030009) (w 0x138c2ce877d010e 0x1f92271c04b0f5a 0x14ae0028525831a 0xdca29dc2170b4d)) (q (w 0x110403b453d89c2 0x2674056800f0fea 0x2f842248a7515ce 0x8743538009199a) (w 0x14295886a80ef 0x110605e84e2815b 0x112613183bd0f59 0x110614f82630882))) (q (q (w 0x1fd4271c2e30fb9 0xefc6858b951912 0x1f4041844d08a2 0x110434e821d1516) (w 0xc33f80ad053e 0x6ba056c00504c6 0x150421185e70142 0x85c1b58133074a)) (q (w 0x2b42b28b350b4e 0x241c8804b000a 0x10bc0628518815b 0x2b4062c4f30e0e) (w 0x2152056c02d018e 0x1e429d41af84b2 0x11545458879128e 0x215444080090722))))) (q (q (q (q (w 0xe7a10bc04b1106 0x9fc1c3843d0636 0x1dc24c85090b72 0x20345f1887d0d4e) (w 0x20c3fa407789e6 0xaa414b807700fa 0x1ebc6f68855042e 0x1444181af1cda)) (q (w 0x21ec02580c51e0e 0x31c00180ad10fa 0x147443a4077805a 0xf7203bc0770107) (w 0xe3c1a184f71706 0x1384380843702c2 0x1a056c6a70d22 0x58613682c7025e))) (q (q (w 0xb210bc35b1ab5 0x1c843d6427f800a 0xb1a18dc4c515f2 0x9b4025859d0262) (w 0xd6c4fc831a86b7 0x1f6a18dc0f70c32 0x2e9a1dfc7bb1692 0x113c1ae82690d8e)) (q (w 0x16fc4de81c518fa 0x2bf448287dc838b 0x131406d83bf038a 0x1864136839506b6) (w 0xb418d867d04ba 0x31c30c827f01ee 0x1a7443141c580ee 0x7160e282698d36)))) (q (q (q (w 0x5640d8821902e5 0xabc1cb89bb0052 0x143c2d38417025e 0x2743f7871102c2) (w 0x12c1ca84c501fa 0x13cc353839112ee 0x1dc13f802d0012 0x5860638619038a)) (q (w 0x1dc01680ad04fd 0x31443440ad8012 0x1f8c5a487c08363 0x3dc12e80c5098a) (w 0xb403b80ad0362 0x2b40628880815b 0x9d41a140ad805a 0x24f400484c90972))) (q (q (w 0x2b20d8c4f30e0e 0x23aa056c0c702c2 0xd6c59a416181ea 0xb40568077018a) (w 0x35c00340ad818e 0xb402587d705c6 0x21d403b885d04ba 0x9b40b04077815a)) (q (w 0x43c3d940ad8096 0x37402580f305fe 0x35e385840c818b 0xd0a087c077018e) (w 0x2ba4346837b060a 0x23920e2c3450e0a 0x27aa10cc8ef1266 0xa341b185dd191e))))))) (q (q (q (q (q (q (w 0x2ba40e2837b17c2 0x8c20e2c3450e0a 0x16741a281c5018a 0x230c42e8259117e) (w 0xe4403b81a7021e 0x1eda0e2c67f005a 0x3fc1a480ab078a 0x232c1a2804b01ba)) (q (w 0x1dc087830307c2 0x21740e28275805a 0xd1406241c5821e 0x1c7213fc02d00ee) (w 0x26043ab82951dde 0x25140a183ec852b 0x13fc14a85ef14f6 0x45c6a584a90936))) (q (q (w 0x2bd42f882d50242 0x1a6c2b6821d0a3e 0xb6462c429584b2 0x1d3c3d385eb0496) (w 0x1cf41768c888637 0x38414a81c30636 0x37402586a70fae 0x17c444582d50242)) (q (w 0x87428f8af5118a 0xe4403b81a70ada 0x964461869b005a 0x8c408781c51182) (w 0xe440d3827f0f6e 0x43c45f88c3005a 0x16fc0c5412180ee 0x43c090885c8387)))) (q (q (q (w 0xbc087885d04ea 0x388c0bd410f80ee 0x48610e82590096 0xb406381bd17c5) (w 0x5ee03b810f0e12 0xb413780dd0241 0x1a6c03b810f041a 0x5ec42e817b1186)) (q (w 0x3fc424873a805b 0x43e137804b01ba 0xb603b802d005d 0x1de53181d90ab5) (w 0x3222005c7030015 0xb8c3f14121967e 0x11e4090885a82f7 0xdac23441218886))) (q (q (w 0xe2c2cb804b08ea 0x103c4c98be0837b 0xe2c2cb804b184e 0xdf44c88350838b) (w 0x146a0eccd770716 0x764063423182d6 0xb400481210b2e 0x11a46138f0e8243)) (q (w 0x1a42ca804b10b2 0xd0a13ac38b0bfe 0x19ac200823b0852 0x2e3c38384f31952) (w 0x13dc26984d684ff 0x1a342498e93060a 0x1c1420180091ad2 0x10ac1808342852b))))) (q (q (q (q (w 0x4d2176c5ff0e12 0xc063858309038a 0x31a0ecc59703b1 0x48601681210602) (w 0x20241ed87b10471 0x4c434a853f0a86 0xd0a182c5230b22 0x89411f43098856)) (q (w 0x1a5419d88090326 0x2429181370262 0x2984176431b8b2a 0x83438485ff0b2a) (w 0x1a442bb816885db 0x5a627986a50e06 0x31c0b481d90ccd 0xd26004802d0242))) (q (q (w 0xb406381d915b5 0x94c71143518012 0x90411c80170436 0x6a40d98377003a) (w 0x150c40483db0bce 0x164409886950a7e 0x6a634e802d0a46 0x97459f8d150fa9)) (q (w 0x11e4262887306ce 0x240ec834906a2 0xd260638121005a 0xd221a8c59504fd) (w 0x242a090c121005e 0x48445f802d038a 0x9d613a890a8693 0x48401688bf0692)))) (q (q (q (w 0xb4180808286b7 0xcf2041c35b0242 0x2c443ca826d0962 0x22b446581a91182) (w 0xb400481d902d2 0x21741a488c90106 0xbc43a41a98242 0x20e04181210352)) (q (w 0x2413f8275117d 0xb404185950242 0x23bc2718260805b 0x21ec66f87bd00aa) (w 0x20e47680d710c6 0x48642d800510d5 0x6a6381857103c1 0x216c2248a99000d))) (q (q (w 0xa7c5b180db02b6 0xb4090885504ca 0x31c06b80c708f2 0x1a746a7808281af) (w 0x31c016826501ae 0x1a6c6a788688107 0xb4132808311da 0x3fc5f181348107)) (q (w 0x63443540d78e16 0x31743c541219106 0x36c09ac15b0f5a 0x9947368b6313b2) (w 0x21540168121053e 0x37b454c87ae83b3 0x56c736818d00b2 0xb4132812103b2)))))) (q (q (q (q (q (w 0xb840198b3e8243 0x1b6454c807d05b6 0x4646e587a51516 0x1f7c1de81ed053e) (w 0x56c3e6869d0f9e 0x3c06b81210fca 0x99433e800b067a 0x161c06384fd0106)) (q (w 0x6343f1400b805a 0x2c06b888110d2 0x9e41c1400b818e 0x2b842f886550056) (w 0x52c08d851f07e2 0x1f743ed84a31b5a 0x20e0f685870cfa 0x91c1ac82d90251))) (q (q (w 0x2b7c12041198296 0xe9c37a40938126 0x4863378225178e 0x6a20ecc2251cbd) (w 0x3dc0b483eb12e2 0x5da0f0c02f10aa 0xf4029806f00c2 0x1e2c21889d7009e)) (q (w 0x2be414387ac807b 0xe7c5e0824080a7 0xccc56382250416 0x34c06684b90a12) (w 0x1af40948a0480c3 0x33342898dd10812 0x1424484406f89e6 0x184010806f0972)))) (q (q (q (w 0x2c844ec82d9051a 0x18c42c3800901c6 0x2240178855005a 0x1045f181e509e6) (w 0xcf442d8041007a 0x1b0c029808908f2 0x215400481ed03c2 0xb40638631005e)) (q (w 0x1b0c02980f50016 0xbc42a81ed03c2 0x2c063802d0c62 0xa0c5cc403d8012) (w 0x225c199860b0d7e 0x13c2798115019a 0x1af437e834280a7 0x2d445cc40618cda))) (q (q (w 0x13c0298a1f0c1a 0x18404684f30072 0x103c1a1403983ca 0xf43e6404f9aee) (w 0x14e0b481a8807b 0x7bc43d8c3510e5 0x19b4038406f834a 0x18c426f811906fe)) (q (w 0x378c0c7411589e6 0x3c31882e30233 0xb8c418811882ef 0x19b409441198d3a) (w 0xb6432980710a9e 0x1484123824d06fe 0x161c08c887b0296 0xcf4007869d0c62))))) (q (q (q (q (w 0x13c02c412989e6 0xe424283b502ee 0xbc19e81e50252 0xb42c3803d0d3a) (w 0x24063805301ee 0x37f45f0404f8016 0xe2c6bb840f0082 0x2c045914129867a)) (q (w 0x1ef20bbc05906ce 0x6a61718d150426 0x1c7430e802b1b59 0x26c00787390a9e) (w 0xcf417986530446 0x123c1238521049a 0x1ebc0a584af172e 0xc0d4887b10fa))) (q (q (w 0xae33e85870d3a 0x13c23c81770252 0x18c4004805301ee 0x31c005802f005a) (w 0xbe43cd404f807a 0x1403785eb05b2 0x240b48b6f07d6 0xf434e800b005e)) (q (w 0x3f401686310b0e 0x5da002c0c7009e 0x105a037c0f508f2 0xe2c6bb804102d6) (w 0xac19e808d00de 0x13c07a800501ee 0xbc279802d0c62 0x1601e80c70016)))) (q (q (q (w 0xae00284790fa9 0xdfc1a58ee900e1 0xdac09d85210052 0x1f74041814b0d2a) (w 0xe4431885870d3a 0x1f4c05380a10fbe 0xe54094802f0f9e 0xb400480530056)) (q (w 0x1401e80c70016 0x294416c83ea8053 0x3d46e587cf18c2 0xa406d80fd0f06) (w 0x13f4005802f000a 0x1601680c70c62 0x1e7a014cad11011 0xd945f0402b834a))) (q (q (w 0x103c5f2833d184e 0x5ec123403d8716 0x452027c14b0c62 0x13c47640538aea) (w 0x1f8c01c802a809f 0x13c19e800901ea 0x2c00280c710d2 0x2c8c3f1402b805a)) (q (w 0x23fc01587c1054a 0x2c027800902d2 0xb4063800510d2 0x2c01780051102) (w 0x1f5a005c85d000b 0x22fc005825f19ce 0x1401688c903da 0x1a9c44e8b808057)))))))) (q (q (q (q (q (q (q (w 0x140158875005e 0x3c3446040398016 0x3cc1fd8e5b1a1a 0x230a027c02f0592) (w 0x1a7412f82951a9e 0xac43a802f005a 0xb52037c00b000a 0x1a7412f821d00ba)) (q (w 0x47c03788c080bb 0xf8c02787b700ba 0x8745be803909f2 0x161c44588c5005e) (w 0x2c12f869d1192 0x21d438286b7005a 0x5c201cc0050056 0x309c2948343084e))) (q (q (w 0xe2c207833d0416 0x23246a788c3007a 0x18340aa403d9196 0x2f92027c801129e) (w 0x16fc213889506aa 0x230c02788c102e2 0x242c01e83e31b8e 0xac43a802f117e)) (q (w 0x23242c380391196 0x1a74016825f000a 0x144443a402b8016 0x2c002802b01ae) (w 0xb6417c88c28073 0x2dbc1f581690bd6 0x23242c380091196 0x2c12f869d000a)))) (q (q (q (w 0xae01c802b005a 0x1f5c003800f0231 0xac01c802f10ea 0x14464800b04be) (w 0xbc42a4005805a 0x256403e8dd48017 0x97c0018d430e4a 0x2182015c21d023a)) (q (w 0x19ac32d84c70ba6 0x1af41a186fb0bfe 0x1c1c27986a70df2 0xb6400280c7029a) (w 0xdfc28f8b6c8073 0x17fc01c847310c6 0x1be437d866d0bd6 0xb438386a709e6))) (q (q (w 0xe616c8005018e 0x1b2a01ec05311dd 0xf0c30c84b31512 0x15843ee404f8852) (w 0x1af41a1803d009e 0x1be42f585ff0d56 0x1a9c1f584f30df6 0xb4002814d0e0e)) (q (w 0xb6417182db05c2 0x21e41fa84c6807b 0xd0c37d85ff045e 0x13cc35386f90d7a) (w 0x21ea027c14d0e0e 0x17ac0168561045e 0x1af41a186fb0bfe 0x1c1c27986a70df2))))) (q (q (q (q (w 0x13e0278005029a 0x140638039007a 0x13cc57d403985b2 0xe40ca87070d4e) (w 0x1400482d9018e 0xae147802a8073 0x21aa01ecd550f41 0x18c4185828d0a6a)) (q (w 0x2f6405a820280a7 0x1be27986a70e0e 0xe4002800900a5 0x116a029c02d018e) (w 0x1c627986a70e0e 0x35c403881a10959 0xc4418580db15f2 0xb431880050e0e))) (q (q (w 0x14c27986c30606 0x3da029c039018e 0x2e3c1fc88e50056 0x11b447788f70bfe) (w 0xc2c14685350e0e 0xe4016863100a6 0xae06380050012 0x1f6279866300c1)) (q (w 0x20e27987071952 0xa9404185370f79 0x11b45f185350056 0x36c00287070012) (w 0x14c185828d0622 0xe401680c70c62 0x32a449e80e48057 0x1c1c35b80490a7a)))) (q (q (q (w 0x14435804989e6 0x13cc117839280a7 0xe4c5f184528107 0x1c1c1ea80831bda) (w 0x14024808d89e6 0xf5404180608137 0x26c38384f31952 0x1402486311cda)) (q (w 0xac0058053005a 0x13c0024083818e 0x23bc24a808c809f 0x124318887b005e) (w 0x110a04dc02d000a 0x13cc02fc5ff00be 0x17c04d40a1800a 0xe4041802d08da))) (q (q (w 0x14063802b09e6 0x2b8c17e817e80bf 0x17fc5c7805f0182 0x20c236804f0136) (w 0x2406387070056 0xae01c8005005a 0x146a083f51561 0x9fc063802b005a)) (q (w 0x240158565018e 0x2cc42d402b800a 0x218443587ad1a8a 0xbc43c403990c6) (w 0x21642128342809f 0x10cc316405f984e 0x21ac45488608107 0x26e06380050d4e)))))) (q (q (q (q (q (w 0xc0c08980810071 0xb400280090a4e 0x199a01cc0c70136 0xe42ff84ef16de) (w 0xac00280c703b6 0xe402980c68073 0x7ac037803c8073 0x14063802b005a)) (q (w 0x1246a780f6807b 0xe434e8005007a 0xe601680c70c62 0x1c1c2ff8b8f02fd) (w 0xe447740538302 0x12444187bf00a6 0x14004803d09e6 0xe6063802b03b6))) (q (q (w 0x1e2a01ec5d51071 0x35543c940499aaa 0x1240024081800a 0x31c015802d03d6) (w 0x2f8c0d487828137 0x1c1c23c80810362 0xac0f58039000a 0xb406386310136)) (q (w 0x12bc6ab85168103 0x10a4320832107be 0x73c2b1838d0686 0x14c37d866b1406) (w 0x2042ff8b8f1952 0x1c1c0ed867d0012 0xb40f58039000a 0x31c27986a70056)))) (q (q (q (w 0x2c736808c8103 0xe4361802d0c62 0xe606380050102 0xb6401780a3098d) (w 0x18c4383846d1a9e 0x2d84459408d89e6 0x1a74279808d10f6 0x20401684790072)) (q (w 0x1efa01cc0c7000a 0x284029c4f300a6 0x20401581db0012 0x1efa046c0c7000a) (w 0x3504558887b007a 0x13cc04680390aea 0x76c06387070102 0x1401680090056))) (q (q (w 0x91a01cc85d0057 0x230c0a5826709b6 0xe601c802d0056 0x164c034838b00bd) (w 0xe42ff890b081e 0xe60158005117e 0xb641bf82890df1 0x1a9c279846d0d72)) (q (w 0x99c0028707005a 0xac42e8039005a 0x36c07a8b72807b 0x1bec465807d05b2) (w 0xc0c279806f1952 0xe4383802d04ce 0xac01e88c30bfe 0x348c4604039800a))))) (q (q (q (q (w 0x162c2c088c3115a 0x1401680390aea 0x99401740398056 0xf46a7802e807b) (w 0xe443a802d0d36 0xac016c85d0056 0x21445af8308807b 0x11ac01e88c30bfe)) (q (w 0xe443a87090012 0x230a01ec0050056 0x14a016c02b005a 0x21d401e802d15c6) (w 0x24002802b0072 0x24436b896c800b 0x98c0d7402b9682 0x1a9c01b8f20805b))) (q (q (w 0x1f8c5c687c0806f 0x2a2c146842c8073 0x332c22f807907b6 0xda01ec68f099a) (w 0x111401e83e3113a 0x131a029c6b7000a 0xa7c1ce405f913a 0x2154093886b04c6)) (q (w 0x23c4c1406990d2 0x2b5c3538cef05ae 0x22441bd8be106c2 0x2e4239406f800a) (w 0x11143538cf307c6 0x2cdc19e407d868a 0x23625d83428103 0x1a9c0b284e103be)))) (q (q (q (w 0x286292886a8137 0x1c06580190155 0x28fc1ec84d912da 0x2b5c5a0809104da) (w 0x32bc3dc40198d2e 0x1c2fd88608147 0x24434839d1932 0x196c3558122814f)) (q (w 0x29c64482d91732 0x3c841ff8445053e 0x98c33f80050d4e 0x3c841ff8d4d0142) (w 0xf32059c6a7000a 0x26f414889a3033e 0x1c1456740b58cf2 0x2f5a063c44510d6))) (q (q (w 0xb6417f80370cb6 0x3264644831f067a 0xee4002844501ba 0x30454640e58012) (w 0x44e00481ff03ea 0xe3c17d8af30ced 0x1adc574868f1702 0x45600484450d4e)) (q (w 0x3144fc818b0f59 0x24002809f010a 0x14c072871a8233 0x13f423d885b00be) (w 0x11143538473069e 0x16444040e5800a 0xd3c66280b2823b 0x1a9c002844508e6))))))) (q (q (q (q (q (q (w 0x2cc22b811c8167 0x2792059c0e50046 0xffc00c826d0056 0x142228473069e) (w 0x168416340198d4e 0x1c5e085390492 0x1a5c5ab846504da 0x1422284730166)) (q (w 0x48a059c0090d4e 0x1c6c03740e5853e 0x14059809f00fa 0x4a61348218824f) (w 0x1403e80850232 0x2e1408587ba8233 0x46412c89b90556 0x74c0b981170252))) (q (q (w 0xc941e585eb0c26 0x1ad405584990cb6 0x374062808f1b46 0x1bc042804b000e) (w 0x1f4222847306fe 0xe440d3809f004a 0x2cc44881270226 0x2cd400486a7000a)) (q (w 0x1be00280b3010a 0x10c2ce813302f9 0x2cc03780808087 0x28ac648406f800a) (w 0x1a3c222833d19b2 0x2ce002806f0103 0xcf40d5840b1161 0x22e445d885b053e)))) (q (q (q (w 0x2cc012811d08f6 0x2ce002806f0ebe 0x26b45f085dd0b51 0x1adc5158803044e) (w 0x22741cc40c58a46 0x148c11d80c50e36 0x2cc2b28ef51ace 0x1bc3af84450d4e)) (q (w 0x1c1419f40b3800a 0x62c3da40c58012 0x102c01f8a0f05fe 0x11ec45d80dd067a) (w 0x2cc062875f004a 0x2182012c00500de 0x21ac42a89f90da6 0xa6406780388167))) (q (q (w 0x102421c86230402 0x5e40ed80a50a26 0x1bfc2f58557002e 0x32240c382d90286) (w 0x11841aa80210166 0x29cc0308be1096a 0xc7c3c4808f0816 0x1d7c1808627067a)) (q (w 0x1bf43538f2109fa 0x14012806f088a 0x962058006802f 0x1bc3af80171ace) (w 0x4bc5924017800a 0x1a9c136833d0242 0x5c03780810e36 0xe600b802f000a))))) (q (q (q (q (w 0xd32030c47b1171 0x11143538f210dfa 0x5c01c80090d2e 0xcba00bc00500de) (w 0x2cfc45d803981ce 0x11ec42d88730faa 0x2400280170136 0x284441406f8046)) (q (w 0x22442d5899c8167 0x222459140c58012 0x21ac44187e50f86 0xa7c0768904819f) (w 0x1ebc3d687a504c6 0x218c59187dc8217 0xc3416c86cf0a5e 0xaac33f826301da))) (q (q (w 0x2e5c3fa41138956 0x2a2c03f807b1a16 0x21f443d821d04b2 0xaac255811310aa) (w 0x1ee33f80030216 0x217c43b80a30fb1 0x31403dc0cf00f6 0x1a9c037847306fe)) (q (w 0x1400b809b088a 0x17c1b8406f8012 0x267203fc0170e12 0x1fc23981590256) (w 0x1bc5b3815d0302 0x1400b84450d4e 0x199465d406f8012 0x92c0c382d90286)))) (q (q (q (w 0xdc412c821d0d3a 0x1d7c00b85950bfe 0x1be0378023000a 0x2674239407f8032) (w 0x2422286a7166e 0x14037807f0147 0x66051801880ff 0xfc01d81030155)) (q (w 0xd0c0038bc10aa2 0x2441368cd91996 0x165434b844515ae 0x1bc03f803b85da) (w 0xe2037c005002e 0x11ec01cc7d5167e 0x26c0e58b451e02 0x140378067002e))) (q (q (w 0x39c0b3407f8012 0x21477c8af71afe 0x5c04d81cb00fe 0x24002806f00ce) (w 0x4b41d5853e80cf 0x159474486930baa 0x5c3538b67000a 0xa9c003407f8012)) (q (w 0x60403f808502b2 0x1a9c033830316ce 0x240378017000a 0x1db200cc0050032) (w 0x5c04d8b470816 0x19e00480050ebe 0x1d7c23d803910b5 0x1bc00c8067000a)))))) (q (q (q (q (q (w 0x54c2a28bc68073 0x23f4291814f113a 0x2154439857f10f2 0x1bc2b2809b0072) (w 0x643af801705da 0xe60118009000a 0x6401c803b0009 0xd047694019802e)) (q (w 0xb342cd855f0366 0x1bd435f818905d2 0xf942098605167a 0x3c8404f809b088a) (w 0xe600487070d4e 0x6401c800906a1 0x215200bc005002e 0xdc76888691bb2))) (q (q (w 0x2cc35b8cf900a6 0x6600b8265000a 0x31c01ccd4f11dd 0x9941348019022a) (w 0x1a9c790834f002e 0x1c6c02f4019800a 0xee00c86c306e2 0x8417f80f304e5)) (q (w 0x260c4908bd70176 0xdc37d865b0d7e 0xffc51f8007011e 0x1a9c7908445069e) (w 0xb646448370806f 0x1b0c002803b006e 0xde446b40198032 0x112c1a783af0032)))) (q (q (q (w 0x143538f21002e 0x27e410a88dc8033 0x17ac094861f06a6 0x10ec02880c10dfe) (w 0xe940d3840907a6 0x1042cf807b0cb6 0x3146d186b506d2 0xe44448807d010a)) (q (w 0x55c0038a710032 0x11143538f2106fe 0x6600b8265000a 0x184233847b1161) (w 0x23c2fd80810392 0x643af8017067a 0x119c46c4037800a 0x17ec01b88cf11ae))) (q (q (w 0x14040833d011e 0x72200cc019002e 0x2400280190136 0x21cc44e8162806f) (w 0x22c46e384151166 0x216c003808f0bf6 0x6400b800508f6 0xe44354037806e)) (q (w 0x218c49988608073 0x1be42f582d91912 0x1c2435a865b0412 0xdfc062807b000e) (w 0x21423982691a82 0x111435380370ebe 0x1400c809b002e 0x10543d740198012))))) (q (q (q (q (w 0x6401140378f76 0x2cfc07680b08033 0x22e40f6885b19f2 0x22ec43980090136) (w 0xbc00b800508f6 0x2e407b403b8032 0x1114353803b08e6 0xee0048019000a)) (q (w 0x1c007874d031d 0x1f5443982e301ce 0x97c34e88b5005e 0x6423d885b002e) (w 0x1400c80a30076 0x26c31340198046 0x35a01dc00910d6 0xfac01c80b308e2))) (q (q (w 0xec34e8c8905b2 0x1400c80170c62 0x1c1c30b88548073 0xf444348953053e) (w 0x23c2fd886106a6 0xee3618631000e 0x1c2c209816301ad 0x1401d801880a3)) (q (w 0xee00b858b0072 0x47420a82e30fb5 0x1e2404785fb00e2 0x6404f8017000e) (w 0xb6402882d9000a 0x1a9c01c803b1912 0xe60028019013e 0x1bcc1528049014d)))) (q (q (q (w 0x24c431887ad0016 0xefc05a87dc8077 0x280408e81a9172a 0x1ba400382490b4a) (w 0x34e4498837f013e 0x1bf41f38a5906aa 0x2e4c25a8ccb0686 0x126433c80170c62)) (q (w 0x3c845ab869708c6 0x1422280190d4e 0x1bf4134803b0012 0xd0c69c80f70cf2) (w 0x1a5c23184b51996 0x11143538f2116ae 0x5c00c858b0072 0xe40178009000a))) (q (q (w 0x21cc0b188b88073 0x63423388b305b2 0x22ec3ea8d4f1912 0x22c427e86a70596) (w 0x1a74003808f0bf6 0x1404f803910b6 0x2400b80190c62 0x21cc2bd81a88077)) (q (w 0x1a5c498802f126e 0x23c2fd88bb0076 0x1a9c3ea80070596 0x111400b863109fa) (w 0x6404f803910b6 0x1ca00bc009000a 0x1adc01e401985a6 0x1c1400c4039800a))))))))) (q (q (q (q (q (q (q (q (w 0x111435b8165099a 0x23c00340198012 0x210201ec0ab0077 0x11ec01140499d5a) (w 0x1a028c01709e6 0x11401e4053812a 0x332a01ec0db0ff2 0x17e34b84450122)) (q (w 0xf6c32d8a130569 0x3cc2308ccb0e86 0x3ac00487090116 0x1ee2030c4cf0116) (w 0xa7c14e88d919f2 0x33e424588ba80cf 0x22ec01c885a80df 0x13dc1a18005088a))) (q (q (w 0xe6028801709f2 0xe4038ccf3019d 0x13dc1a1800500de 0x1ce028801709f2) (w 0x22c450783550da5 0x122c024846110e6 0xd0c26780510116 0x1400b84f909ee)) (q (w 0x1f601d800480f7 0xd844588a0f0d89 0x14024846106aa 0x5c27c84f70686) (w 0x32bc034404980a2 0x19fc02880050216 0x94442a40698d86 0x1ebc0e284ab10f6)))) (q (q (q (w 0x14403488731102 0x1a6001807300f6 0x2d6203dc1c50071 0x1403d803919e6) (w 0x5c27c84f70686 0x332c03c8e668073 0x359c14f86930486 0x19fc1a1800510e6)) (q (w 0x7140428b3480f7 0xe403d807f800a 0x13cc002844500d2 0x14400b84f909ee) (w 0x1f6c44481aa8073 0x122c03f80730f9a 0x1f543f18cf3010a 0xd0c00280390f9e))) (q (q (w 0x14400b84f909ee 0x9bc025878c8073 0xc32039c8bb00d3 0x21cc14f8051167e) (w 0xd0c034802d00a2 0x1400b84f909ee 0x1401c816500e6 0x5c27c84f70686)) (q (w 0x11bc061403980a2 0x21ac15f80739b46 0x6445d83610096 0xd0c279800500de) (w 0x14400b84f909ee 0x11407d80aa80f7 0x12ac26e82b300fa 0x13dc06e80530f6a))))) (q (q (q (q (w 0x144002801709f2 0x12c0398006808b 0x14029804506c2 0x13e427b834309e6) (w 0xe403d86c3002e 0x5cc08b89b8808b 0xaac2558259063e 0x7ec3da815910b6)) (q (w 0x1406e811100d2 0x5c27c84f70686 0x83438486c300a2 0x1ec022800905da) (w 0xdb445840398072 0x332c22f8079138a 0x1ed434784cd053a 0x1bc03888731176))) (q (q (w 0x13e427b8343088a 0x1160028051002e 0x332c34984151161 0x13dc1a1844500fa) (w 0x14028801709f2 0x2ac41fe888c80d3 0x144034887280df 0x12141894069808a)) (q (w 0x1f4024899f19ae 0x1b0c13284f30b3e 0x122c0428361008a 0x13e427b834300d2) (w 0x1a038c005002e 0x1ce1b08be507d2 0x1c42d688ab1101 0x1cc02280510896)))) (q (q (q (w 0x13e427b834300d2 0x294a038c005002e 0x12cc694407b853e 0xc4c17382dd03c6) (w 0x105413287db061a 0x2141e180370956 0x122c03d80710c32 0x13e427b834300d2)) (q (w 0xde0228005002e 0x1042038c38b0f39 0x16b43d7811f0956 0x122c028844b006e) (w 0x13e427b834300d2 0xde0228005002e 0x249c6a0842500e1 0x1a41b08085006e))) (q (q (w 0x13e427b8343000a 0x21aa01bc039002e 0x1cc022c8ef1b8e 0x6402888bb0072) (w 0x13e427b8343006e 0x112034c005002e 0x14445d806916be 0xd0c01b80190072)) (q (w 0x1400b84f909ee 0x26ac3da40458012 0x1a4c66580790116 0x111413284671162) (w 0x5c27c84f70686 0x1a602881a7000a 0x267c66b89cb0f31 0x1eec255807d0092)))))) (q (q (q (q (q (w 0xd8427984dd1156 0xd0c039859f0916 0x21400b84f909ee 0x119c3dd4049800a) (w 0x21424580490556 0x6402881a700d2 0x5c27c84f70686 0x47c2084049800a)) (q (w 0x1f466586931162 0x1a9c03087b50956 0x13e427b8343088a 0x1240028051002e) (w 0x23746a4886080e3 0x1ef2039c265045a 0x1cc15589531b8e 0x1c4042848b16be))) (q (q (w 0x6401c80450092 0x13e427b8343006e 0x1160048005002e 0x1bc0428b5f1a81) (w 0x140228587034e 0x5c27c84f70686 0x2401b803900a2 0x1ebc07087ce806f)) (q (w 0x39c439403981da 0x11601c848b0faa 0x12606e80530079 0x3843da806100d1) (w 0x111435387d51176 0x13dc1a1801900a2 0x66002801709f2 0x11c213846f073d)))) (q (q (q (w 0x641b0848b0ff2 0x13e427b8343000a 0xdc0228049002e 0x13e427b8343000a) (w 0x1402f8051002e 0x5c27c84f70686 0x5e00b84f30046 0x16cc2d7850b10c9)) (q (w 0x8e0df87708033 0xd0a01bc05511a1 0x1c3420f81b50742 0x11e2748980808b) (w 0x1272024c327000d 0x1c4c03640518e26 0x133c25e834280a7 0x150409c85e680ab))) (q (q (w 0x64a021c59d0086 0x2415e40618012 0x1b600482b480d3 0x20ea037c00913d1) (w 0x2456440718012 0x1ee00481fc80e7 0x95203ec0090409 0x244ce407f8012)) (q (w 0x22e00484d48103 0xcd2048c00903ad 0x23c2fd40098012 0x18e3008062811f) (w 0x25620c83870441 0x1aa41c684f10761 0x28e14e84808137 0xdca053c15902e9))))) (q (q (q (q (w 0x1b3205ac0fd0212 0x2e6356892916ca 0xdac0998e9f0085 0x1c4c08740438b3a) (w 0x30e23d815c8183 0x3e477b82350685 0x31634685230b22 0x23dc285804d10f9)) (q (w 0x16cc2d7886511f6 0xbc406a827a818f 0x1a6414b821f10ce 0xf8446540d58d5a) (w 0x48a070cd3901af 0x22fa075c4450d26 0x242c46d40ed9216 0x5c43640f3800a))) (q (q (w 0x42e00b88f081f3 0x43e386847f0501 0x1f9a088c0171205 0x5c4424113802e) (w 0x46600b88da822b 0xcec2d484bb00e5 0x16540a785230ba2 0x1c3c004868f0d52)) (q (w 0x236266808c80e7 0xde47780370f79 0x236a090c0d7117d 0x48e0888017009a) (w 0x35dc093c16b17d9 0x4ae00b88e68253 0x22ba096c0171201 0x234a099c873009a)))) (q (q (q (w 0x12441cd40c7818e 0x15d434d85f9028e 0x48e09181148273 0x1f120a3c0171179) (w 0x14466414d802e 0x56604f885c82af 0x29341a3884314d9 0x17b42b68d07078e)) (q (w 0x58e356867f0c32 0x1a41d0801f0685 0x1a638681b50996 0x12c2b280a90479) (w 0x27c4c88c0882cb 0x59446b838b1aee 0x34820b2c5650096 0x38c38c4167841e))) (q (q (w 0x5c606e8d6082d3 0x59c3c981691df6 0x197403b831f1ace 0x1bf42b28c5f08c6) (w 0x5c59486a91656 0xec69c8b47165e 0x5c443c4167888a 0x59c2bf831f1cc6)) (q (w 0x5c5948b2f0076 0x64477d416782ca 0xc0b682ad00a6 0x5c5948b2f1ace) (w 0x146c0ed8dae82d3 0xdcc1a184291a6a 0x3bec0da82e500c6 0x5a45a3804d0e1a))))))) (q (q (q (q (q (q (w 0x359c2b281671662 0x5c5948b2f04b2 0x5960b2831902ca 0xda0b3c0030321) (w 0x21ec461816719ba 0x23b443180c1013e 0x594468810b1d12 0x2c743e640c18cfe)) (q (w 0xc0b4c5cb02cb 0x2f4c1a04171802e 0x5ce1068713088e 0x5c07c817110aa) (w 0x4c2748d0e82e3 0xbdc009c91112aa 0x21f42e087cf05ea 0x359433f86ad02ce))) (q (q (w 0x1aa419d817304b2 0x2c746444175802e 0x5ee23c88cc82ef 0x940b88175028e) (w 0x5c29185270676 0x102c19e41718d52 0x21a402b8bdc82ff 0x1eca0b8c171025a)) (q (w 0x227419b41818816 0x39b43dc8beb00da 0x374106818101da 0xcec12c819110ee) (w 0x5c408c88d710be 0x3040de85230006 0x43c059406d8d52 0x148c19d802502e6)))) (q (q (q (w 0x2202012c6a9002e 0x21a447f804d1cc6 0x1b92012c025025a 0x27ac146806708fe) (w 0x18443b81170d76 0x17440398207137e 0x236419d82590d1a 0x1b401288d710be)) (q (w 0x19fc29181bd0d52 0x392033c0c10aca 0x142036c6ad04b2 0x1b443d807381fe) (w 0x21ea036c693088a 0x39b45d9819100a6 0x964001806d1186 0x2c343ee406d87ea))) (q (q (w 0x23bc01b804d10f6 0x42c476886300da 0x19e060806711a2 0x2cb4722804b0251) (w 0x281a036c6190aca 0x231c289809b08de 0x3d40b388bb018a 0x148c2b28cdf1dfe)) (q (w 0x3bd400b8ef30d52 0x1864457817f115a 0x1a04dc585037a 0x3bfc059c31f05fe) (w 0x21cc5e880dd1536 0x5fc456809b0266 0x1b400b81bd1de6 0x1b603385850c32))))) (q (q (q (q (w 0x42c66f8167006d 0x331404288c310c6 0x19c2bc88dd0c32 0x10c003409b80da) (w 0x26c783804d01ba 0x234446e8cc50096 0x19c30c857900da 0x165402580a88087)) (q (w 0xc0c8816880cf 0x34e4050406d802e 0x11e442e409b8076 0x19c054c85b0143) (w 0x34d41468e8c8183 0x398c06040c5803e 0x1f9a04dc06d0136 0x39600b80c182ee))) (q (q (w 0x26e04d80ed81f2 0x1c4c0b98aef0681 0x43e00b8053041a 0x21540b3c0570f9d) (w 0x5c6361810f02d3 0x5ce435804d10a9 0x3fc01d8d39019d 0x33e6fa849d134a)) (q (w 0x1eba0bbc10f1105 0x7c034828d092e 0x21e44fb83430766 0x35c0bb804d036a) (w 0x18c0b98259019e 0x19c354867f1bea 0x5c4087811480d3 0x10c04d80690d86)))) (q (q (q (w 0x12c2cb812680d3 0x1f8c02b88688137 0x218a034c069025a 0x5c6c9810b0f1e) (w 0x12741558ab8819f 0x3fc38988ef0f7a 0x33c43d804d00a6 0x1a4093c10b11da)) (q (w 0xbac3ed406982ba 0xc14f85cb1722 0x26e6bb809a82e3 0x5c4435836f0f99) (w 0x33c04d806904c6 0x12442e41719cc6 0x2d6c54f8e0f0e5e 0x252c42a886113f2))) (q (q (w 0x293430c800310ca 0x9c20bbc6990d5a 0x171417b84a104f6 0x205c3ed86cf017e) (w 0xc0d682ab0202 0x1a6433f86ad149a 0x15c3d240bf843a 0x37405940bf817e)) (q (w 0x5dc05f80590167 0x26c02c40bf8136 0x13402b87e482ef 0x2fc0b981770303) (w 0x2fe03481710086 0x17d43978049156d 0x1abc5ad82970552 0x1a6430c8003024a)))))) (q (q (q (q (q (w 0x16fc35680dd11d2 0x237443d804d11de 0x1a40218171017e 0x37419387768087) (w 0x3b408a817b0093 0x10c085809b028e 0x2152021c15d002e 0x148c293888102ea)) (q (w 0x19fc17a801280d3 0xbdc34c85c10d5a 0x23cc43487e304b2 0x1b0c0368069021e) (w 0x10c29381bd004a 0x43c06088848027 0x3e4012812d0d86 0x5c09381bd0026))) (q (q (w 0x6f405440138086 0x1f5a012ce6302fe 0x1b654d806980ae 0x59c03680b306cd) (w 0x6f402c40bf8152 0x10c0098619004a 0x9405480bf0302 0x186402181bd02fe)) (q (w 0x3ac46140258026 0xaac431825902da 0x23bc05986ad0f7a 0x94067887b009a) (w 0x2cc0a640258086 0x3b409181151cda 0x5fc07c88cd04b2 0x186400b80250216)))) (q (q (q (w 0x4e0ae80430026 0xe2c23a836908d1 0xdc4012c5970096 0x51c27e80c28087) (w 0x152402180128153 0x152405480128087 0x2fc7318042817f 0x9405f4043804a)) (q (w 0x30623d8872817f 0x10c2a48013004a 0x11ec05987b48087 0x3ae05987a4819f) (w 0x1524009810f9236 0x4c4e18043017e 0x4a093c0bf0a92 0x940218549019e))) (q (q (w 0x74013817c819f 0x22ec3478a59000e 0x1654106803b08f6 0x37409385490026) (w 0x3ec51241678086 0x118c24c8f191992 0x1f5445c868f08ca 0xec01e847b1176)) (q (w 0x15240098167088a 0x10c06e8127017e 0xf601280cf017a 0xf42a483710025) (w 0x11dc4664025804a 0x1f3a021c005007b 0x9402140bf9236 0x21d2067c5490026))))) (q (q (q (q (w 0x4c06784771cc6 0xa2a067c0250a92 0x18466883b9016e 0x7fc1958c1f181e) (w 0x5f40a98323041a 0x9c17f80fb02f2 0x1ca423a8c090156 0x165c1c5899318d2)) (q (w 0x37448581bd0096 0x152400984fd019e 0x941f78025000a 0x2c7a012c5490026) (w 0x64443d40b784b2 0x572067c00310c6 0x66c39f40fb88ee 0xbac54e83ad01aa))) (q (q (w 0x98c35680030cfe 0x2dc08940d5853e 0x5c6c980f9022a 0x35455540b7804a) (w 0x2fc42a40d585d6 0x1a3c35a87d2817f 0x13945844127888a 0x2fc441812702cf)) (q (w 0x2dc016885510e6 0x1dbc3e6412788f6 0x5c605b81271cc6 0x5d605b8e63024d) (w 0x33e435a83810f59 0x5d4435885b0d1e 0x111423d812702e2 0x34443e64127816e)))) (q (q (q (w 0x398c4358cf90f5a 0x3520b8c0b7005a 0x19fc14f86cf079e 0x1943e686ad1856) (w 0x640b880659cc6 0x2dc01280171b26 0x2dc0b481270026 0x2dc73183ee816f)) (q (w 0x95c05b8017007a 0xe8475d403d816e 0x21a451381b50a36 0x10240dd40b790be) (w 0xb7c26e81510a26 0x38c454883290536 0x132c07a80b70bda 0x4c68882eb0f5a))) (q (q (w 0x9400b8d930032 0x398c43587cd10be 0x2de0b4803d005a 0x45206ac479028d) (w 0x5c6c9802d163e 0x44c05b80f9004a 0x364c03240b7816e 0x4e0098025002e)) (q (w 0x364c032c21d0fa1 0x21543e78025002e 0x2dc160803d0026 0x364c58f4013805a) (w 0x4540898025002e 0x4e016801301f2 0x35fc016c08507dd 0xf60128013168a)))))))) (q (q (q (q (q (w 0xf442f8a270369 0x12c122809517ee 0x2d146bf890d0ada 0x94731886310d6) (w 0x11dc2d6403d8026 0x9443d85730ad2 0x21dc47c81b4816f 0x2541228343016e)) (q (w 0x3be47808f070096 0x4c012803d1106 0xb942a58954807b 0x5c6c989f3019e) (w 0x2de01e8013004a 0x217423b83f510bd 0x2d146bf890d010a 0x2de0098025016e))) (q (q (w 0x10bc27685b90a25 0x1ebc23b8877134a 0x16b4122816d0c9a 0x15a42b9804b012a) (w 0x215477c8f011e0e 0x9401e80b710f6 0x1dda01ec0130aca 0x233423b81190e8a)) (q (w 0x3c0c2b68085025a 0x4c01e88f1142a 0xce2009c017004a 0x1f941eb803d8d1e) (w 0x5c50640b780ae 0x33e10e8259004a 0x2dc06780c30fa9 0x43a05bc4fd0026)))) (q (q (q (w 0x2de00980b71386 0x44413781c30259 0xf409f82c70256 0x534021844b010a) (w 0x4c06e804b0166 0x2bc40128017016e 0x1f92012c0b7002e 0x1f64026809f00da)) (q (w 0x1f9201ec05701d6 0x112c01d87d901c2 0x11e4099406d8606 0x33c03681210fca) (w 0x9f201ec03d0606 0x374075810100f2 0xf601e80cf1276 0x2cc4668e6d0299))) (q (q (w 0xf409181190092 0xc0c00b8259004a 0x1ad43be40258026 0x11dc42e84450d1e) (w 0x13f40128243004a 0x2cc4e187ac807b 0x21ac00b886d0026 0x41a01ec025007a)) (q (w 0xf442f801301ba 0x297442e4049804a 0x2cc35687ad0092 0x21b401e885f02e6) (w 0x5c0098303004a 0x21d40a087948027 0x96078847710ba 0x99442e80a310e9))))) (q (q (q (q (w 0x353c42a403d8026 0x126009826510f6 0x21743d685670919 0x1f3423b8b0d0ede) (w 0x1c00980171cc6 0x23c46a780f880db 0x5c6b2804900da 0x13ea024c01304ca)) (q (w 0xda46d1839f07ee 0x2a62036c38b0ebe 0x96009815b004a 0x9423b803d0f6d) (w 0x3e40728114804b 0x1c024806d004a 0x1040034025802e 0x9611e8025007b))) (q (q (w 0x5c6b2878f06e1 0x44a024c0250182 0x3cc222853109ea 0x5c02480f9022a) (w 0x1f32012c15d004a 0x99473181350c7a 0x2f400380ed0026 0x1f5a012c02501ea)) (q (w 0x1a024c7d508f2 0x1e3c3e64079810e 0x32243d640878d32 0x940438b0d05d6) (w 0xa74591886c810f 0x5c0438113029a 0x19442a4025804a 0x5c01288850d32)))) (q (q (w 0x943e7801304ca 0x19648588ae804b 0x1f62043c03d0251 0x464468885f1352) (w 0x8cc43040a38026 0xf5a059c0131a8e 0xb40098dc305ee 0x371c009402d810a)) (q (w 0xe7c02081f8816f 0x15455583870832 0x11145228ee5091a 0x13941f78013002e) (w 0x418f9a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,67),(2,2089172),(3,132),(4,77380587593332083373277377),(5,4295409716),(6,2576175540341027697636788979302455),(8,3837233546495422439429),(9,434216),(10,139654150996065),(11,255),(12,8523702337),(13,1080965076712947860),(15,1139543211977056444),(17,33854018585804027250221100),(18,1572917),(20,40546159957508599751792619730750316596),(21,1157564206750826548),(22,8449514079109977481269),(23,1581108),(24,1315896430828067910614991632715846988947857437),(25,1182081065117144116862471870495795931863203844),(27,1035896090862026780),(28,105563586043937),(29,1745045),(30,1646729),(31,9195003944),(32,4888630227653878113544718325825589),(33,14228111457),(34,1139543211977195740),(35,21103644603739337658778825546034151455),(36,14228717598),(37,13490004008),(38,16980385985),(39,125351036977204),(40,1085491219550183584),(41,132506252222621),(42,121510330744989),(43,69822679785503),(44,109964048605248),(45,2576128491666883062675690609803295),(46,2150192929464553828238399742648326),(47,14295867444),(48,12483674284),(49,1153054011261984975),(50,123159531028552),(51,1085494518890438696),(52,954832945628504117),(53,8265082702908995412124),(54,76775312950214434416033925),(55,139100905914420),(56,77380587633869974691758132),(57,132506252386497),(58,116561655889984),(59,9076843046387410649231),(60,1286293),(61,132503634845841),(62,123709353820317),(63,626470506219318860588716105780),(64,1630340),(65,1085495069048905873),(66,15369674953),(67,127558852813001),(68,10537312308),(69,1085493414814187560),(70,139103053717710),(71,15369674885),(72,5192893617573557348049497091539130),(73,604181237028121879175312220212),(74,132505044328488),(75,117108525670452),(76,117107988668468),(77,127008694149160),(79,15101239497),(80,14227677238),(81,126458870366261),(83,70126183868681498664402984),(84,13422805089),(86,1013420427613470760),(88,2398355982998930006048),(89,68913457699991974234849333),(90,1153060607929065617),(91,6912663605),(92,172884213936292865079371155386436889837596),(95,864760955832901696),(97,1835081),(98,626470506219336873332588421175),(99,139646299103328),(100,7859159749997756579892),(106,13422805077),(107,1013426472713093184),(108,508942495712010257),(119,65134727669258640914445609774994751534),(123,16912449588),(124,1032246),(125,1835093),(130,307041168527758110209454997532),(132,1153045213557817489),(133,15436071014),(134,224307217989731),(137,1032222),(138,12885934144),(140,15033417824),(142,131954818678848),(144,954831297166606400),(145,69277554835520),(146,69827377856572),(149,15301853284),(150,16107159664),(151,90718635196456),(152,125905154768936),(153,1139520663330553920),(155,1085494519158644788),(156,69825900961833),(157,125905155432500),(158,123710024482871),(159,139649050722388),(163,13422805064),(166,10470015004),(167,132506655170767),(169,127005338427432),(170,11678310441),(171,14228111444),(172,123708547694646),(174,1835104),(176,1013411081765322804),(177,38388006967747942606610463),(178,139642339319862),(179,572010482748547103),(181,123709689569481),(182,562996686356914205),(183,4320673236011461069780877308756020),(185,123703380148278),(187,8523409177530671300648),(188,8560118003803140194344),(190,8560118009300698333224),(192,8301904097724691046453),(193,1153045214363558048),(194,1031425481684066356),(195,3691421734),(199,292185888093218029507963068420),(203,572019281996062765),(204,69218825511269061469970484),(205,37783433390964441904250925),(206,1013431975707648145),(209,6973441252752773013536),(210,292764215100563473),(211,131954348261448),(218,140754468741339),(222,127008962584616),(224,1035897740129132597),(230,123153825923125),(234,21104029996760417651578760934153502749),(236,122607560253492),(238,4685765759487485222944),(243,116561655931021),(244,34156213156219589822447661),(249,8892375579807630630952),(251,132503030849576),(264,900801843922632732),(265,463904850238169129),(267,35063018201414797586243661),(274,12550823988),(276,563017030543646797),(277,38388006967747942472499229),(280,9445746396616359223456),(283,8560117987302747471911),(284,846777896022474804),(287,9002839868169239298100),(288,9002857882567748780084),(291,34088619008038),(295,4686036006805034360880),(299,116561118240832),(308,1884279),(309,126458871218278),(310,12415565864),(311,132506789158952),(315,531458295094247479),(322,123158725656640),(328,59380540940356),(343,846777893941313576),(344,571992890562502706),(347,5192853998652575074272923622055969),(348,9002853371271070253108),(349,139100906020916),(353,1144000075648450588),(354,828750302299594792),(355,8560325179281603887144),(359,139100905775156),(360,76473450493252543580897332),(367,572022031244599355),(375,69826370822199),(386,5111761501162993575770337231405096),(391,851216067862069280),(394,7822284264151601283133),(395,38387748627738325342937126),(397,4990069519421162123987203521937448),(398,134154713989189),(399,1122344),(406,4685765759487552249885),(408,314474553079813667132507963450),(414,1966212),(417,14631420108),(425,527400239836867544817437417513),(427,33854018585813373099032620),(431,21103969164386584899639153138088656940),(435,116561655595036),(440,13422567478),(441,139103322218702),(442,13422567454),(450,6612323053149176147849728093126662),(458,1080974423836852276),(464,1153054010859290831),(468,900789752851865655),(470,123315119551120690450546719),(475,1144046262251462857),(477,131954818023509),(480,8302016731151454511206),(484,8154023897611037483037),(491,14227873822),(503,14227873846),(504,463926292258414633),(506,132506520920265),(514,8486074299785392431159),(515,72846562295392469364818062),(525,1139511872741154868),(556,123709756710964),(558,2576175535806227546357594954498079),(563,7858875987482875699241),(582,9372081023002708713513),(594,172882053839318332560189742055211030380585),(595,8191246171624019492916),(598,9445818456959176245408),(600,1013411080959991860),(603,9445800442559995650208),(607,1080973868913197153),(608,73751264200020963558432829),(609,4685941425715099918383),(634,436884902009823263),(641,950360687451996212),(643,1139537164662259740),(662,563017029335392285),(665,139103322153012),(668,959367884894674996),(675,4686036006804967137335),(680,1098998719897116820),(693,35062649252997781944344614),(695,14899790003),(712,128108608659496),(714,132506789404712),(715,128108608430120),(717,132506789388328),(718,128108474212392),(722,1049465172316979241),(724,71335183677961896652873934),(731,563017030409134125),(756,1135037413527748797),(760,4169432591651031146543),(792,15099961385),(802,5192925804921273141655915116216513),(826,72846562344937014544728116),(832,4612194982366664163396),(840,16980549684),(842,16443547700),(843,16443416628),(855,314474553079809162984198832194),(894,127008694223055),(915,69827377856604),(919,170159960956102633712153737105174216163372),(922,1769972931565568044),(938,37783101295547711215804457),(943,127008492921033),(952,33854018585804027250196524),(955,17046732926),(964,123709353992325),(981,864760951738982455),(995,959370087072415796),(1001,1081374),(1008,1085494517682479270),(1012,1085494517749588101),(1014,1099010264769568880),(1026,4686022496006085025847),(1030,8302034745000006516893),(1031,1153045206041075745),(1041,9445872508950864896200),(1059,4686026973214279131174),(1062,21104030011616605038728964089338888248),(1065,15089999660526313381934),(1067,9335137994716412084412),(1094,125357748199465),(1100,2398355983548215975953),(1104,125358553669749),(1105,4686036006802416959543),(1107,1153045213558153376),(1115,9335079443514820132892),(1123,9335047906772287815708),(1155,2398346976349900759069),(1157,14228717665),(1159,572025880072405054),(1166,4353724366161250238495),(1172,572025879938170940),(1174,959382182840803380),(1176,123709353599028),(1179,120960574963764),(1185,4949479940506231163898995815284884),(1194,572025880072536126),(1197,572025878461554743),(1200,69827377872958),(1206,959370087072170036),(1207,9445818456959310438560),(1209,81919253856308),(1211,101709120962600),(1213,1143996227424780340),(1214,69827176415294),(1215,1130473333377974334),(1216,262470492037476332793191841836),(1223,38388006751547669480865821),(1226,9371981886631671406633),(1228,9445872508949925167261),(1241,572019281996005438),(1245,1135012671898640540),(1247,1139543212379906212),(1249,572025878662783005),(1257,4685765759488022167590),(1259,936835043887792261),(1263,40546159957512830844208945597956562982),(1264,4685765759487552258079),(1265,1139532216055480416),(1271,990895282651799685),(1276,1080989263283986486),(1277,1080987620459790493),(1279,4169256928722756640800),(1293,4538421519069932724292),(1302,9003096605238333579460),(1314,139102516822173),(1317,995364245313847404),(1319,572025879736918108),(1324,134154714382484),(1325,851268844621643832),(1354,1153054010859184288),(1358,4685765761687112384543),(1360,1139511871801630772),(1363,69827377725500),(1364,121504558719036),(1365,69827377741886),(1368,126457259827241),(1373,4169450606598088564777),(1381,572025877857574941),(1382,12885368873),(1387,14295793716),(1388,9445872500153832145056),(1389,13422469174),(1390,4686036008453496381469),(1400,139651399532641),(1404,1134992872366907446),(1406,9298194926832661831741),(1408,9298059818841827450941),(1410,131954817966121),(1413,905324690909732916),(1415,887312493034242100),(1422,139642339319839),(1425,292766964819157021),(1426,959367887646392372),(1430,125357748265065),(1431,125357748199478),(1435,117111478329396),(1436,16913301621),(1440,14765695028),(1444,4611978783193183805469),(1447,806209208646565943),(1449,604183655986723406334272274580),(1454,4685981958111746252841),(1456,1085491220154228929),(1464,572017632325591071),(1476,486445941139210276),(1480,572025879736918076),(1482,563013731270271035),(1488,611612505554079163135789662260),(1492,1139527816062410804),(1494,76473007604740136787935272),(1502,8560320698774203703348),(1503,4686035980413735206944),(1504,1613989),(1506,1026940575633997924),(1508,4685981960860659916841),(1509,572025878662856735),(1514,572022031244574779),(1515,623995532539951397781544075412),(1517,1153054010859290769),(1519,572017630178115639),(1522,1080990918122217668),(1528,73752887671172173986431108),(1529,9445872508951535780027),(1535,1085494519159070921),(1540,70126110207819738898301060),(1550,8892357587952733921380),(1554,126457259802709),(1570,122604070322238),(1571,76473782561672966145056988),(1591,103912372674652),(1592,1071983719806976166),(1594,9003096605238333579428),(1604,4161200181),(1619,127008492921030),(1631,562985691240456221),(1634,131956832010345),(1636,4685909894468984897567),(1641,4685765759487552249873),(1651,3578961115065449054239),(1659,91813382127671),(1660,16980287645),(1667,572025879736934462),(1674,4611978786491785797661),(1675,4685765761687112376349),(1699,463926291520200745),(1700,463901551636160553),(1707,123705862881296),(1714,2080887),(1722,4612235521359776063533),(1723,127008694296777),(1743,4685936896273862172703),(1755,4280113054993776877613),(1763,56628540252201),(1765,88517128732700),(1766,572013781887410217),(1771,4169256928723025199145),(1777,4612194960923569881133),(1782,123705863176220),(1785,4686022498755535159343),(1786,1157557610485874752),(1795,9335137992517052792977),(1796,77380144848943670346776751),(1810,2535563671855448907461402672087084),(1838,9445872510601273245819),(1846,562996686424023069),(1848,77380144830929271837294767),(1873,1139534415614607388),(1892,531481384569970729),(1898,7268503610982702424105),(1914,131954817966134),(1924,1080989267780247616),(1928,6973441252752772825119),(1930,2398328961401165701149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2174347803b14b1 0x1eb44e18477091a 0x21846a383550082 0x4c00b802d016e) (w 0x1067648012805b 0x214347831d0165 0x123423b885d0076 0x21943e684e502c6)) (q (w 0x9401681a70082 0x4c00b8d650722 0xb46e380f8805b 0x59c431402d8026) (w 0x28c01687dd11e2 0xb60098265002e 0xf5c009826502cd 0xf4003806d039a))) (q (q (w 0xfbc42f4085802e 0xf4003806d010a 0x236a042c017005a 0x1b404288cd08ee) (w 0x5c016803d000e 0x25bc1e482c2805b 0x14c5b0871309ba 0xb407f867f002e)) (q (w 0x1040e0403d804a 0x218a020c0171aca 0x10443287cd02c6 0xe44356803d034e) (w 0x1340098017091a 0x3e2036c025005a 0x5c03688f11a92 0x4f2036c01304ca)))) (q (q (q (w 0x5ac0128b610fd2 0x1d543f240859aee 0xd5464482f70fb6 0x2140d383b717ca) (w 0x13400980170722 0x1b46bb816b004a 0x27e476a40a3805a 0xf41db8be510c2)) (q (w 0xc0c05181730d5a 0x5ac0098017004a 0xf6016806d1aee 0x2f9409583550ea9) (w 0x3e404281a7076e 0x35dc0b5803d0246 0x4c01684fd00da 0xe440128303002e))) (q (q (w 0x12dc0438644807b 0x2d84389842f09e2 0x161c0d3802d01fe 0x5c009803d0aca) (w 0x242c016c391004a 0x5c0208994807b 0xb41d440418026 0xc0c0b980c280db)) (q (w 0xb4042c85b004a 0xb41b840a38082 0x217a05bc0410167 0x21a401280b700e6) (w 0x5c43680a302c6 0x10443188650f9a 0x217c02987ac80e7 0x9442e803d1cda))))) (q (q (q (q (w 0x1cc01ec01304ca 0x1f34051816310d2 0x218c432801710da 0xc43d240418082) (w 0x1f7c3f287db19f2 0x322400382f7011e 0x99401283030006 0x1743d240318026)) (q (w 0x1f943ed8cf9023e 0xbdc0a4808f097e 0x32240c380070c32 0x359401680030062) (w 0xb45788013002e 0x1b45784031802e 0xc600b8031005a 0xc0c09181810399))) (q (q (w 0x1f8a02ec031004a 0xd0c23381830e26 0xbdc04787890fb6 0x322400380ff0dfa) (w 0x11140098025039a 0x1b602e80310082 0x119c0c187130259 0x23c3c4812b0686)) (q (w 0x46407f86fd0eee 0x94009805d00da 0xc42228041002e 0xc403488cc8063) (w 0x15c0a34041802e 0xc4016804908f2 0xb404280318082 0x15e01880b28083)))) (q (q (q (w 0x10401880510079 0xcf201ec02501fe 0x9941a98861011e 0xf443480410026) (w 0x15c42f80a10062 0xc6016803110b6 0x174400488230b51 0x260a785230e1e)) (q (w 0x223401ec08f000d 0x10601680130062 0x5b43da805300c9 0x2ac444680091176) (w 0x22b40128565160a 0xc42c5802d0082 0xc42c5885b0026 0x2f7a004c013005a))) (q (q (w 0xaec5f940138bda 0x24c40a640258012 0x2c8c089402d8012 0x4540168031854a) (w 0x422016c009005e 0x5c38b87a301fa 0x256a020c009005e 0x1ab40ee8bbf06be)) (q (w 0x24dc57c8aa880a3 0x24361800b01f2 0x15e004826c80a7 0x176003803f058d) (w 0xabc0bc815300dd 0x24003805d007e 0x1962ce805c807f 0x242c0048131037a)))))) (q (q (q (q (q (w 0x1a034c057007a 0x242cc8523177a 0xc5c27287d680db 0x233446182e50296) (w 0xf4042c47700e7 0x359401e83ef00da 0x1a4566803d1216 0x1b601e80050606)) (q (w 0xf400283b70109 0x146b28069159a 0x242c181806d007a 0x1a601e83ef007a) (w 0x1a401e802f04ad 0x26fc02e40698012 0x1b600481310b36 0xf434a80290471))) (q (q (w 0x22400d40298012 0x172042c0091542 0x1524098859b04da 0x55c6e6805d8012) (w 0x2401e802f10ea 0x3a40f98794811f 0x3dc3db8315061a 0x4c4136806d0116)) (q (w 0x2401e802f10ea 0x18430182d08143 0xf407b870d004a 0x144a051c009026e) (w 0xb94456842f188a 0x55c356802f10ea 0x2401e88bf01ea 0x5140f389de8167)))) (q (q (q (w 0xa8c011877101a6 0x2aac1f9828d0526 0xe442c58961109a 0x231400186950166) (w 0x21d40ab82e504ba 0x230c2c68523005e 0x1a445f80f51192 0x8e0048089007a)) (q (w 0x71c20385050c85 0xe243f0815503a2 0x28b2044c601083a 0x1c9c2de8c750332) (w 0x132425c83430112 0x22fc34a80230932 0x230c2c6815700d2 0x8e004803d1192))) (q (q (w 0x28c01183151099 0xb94461858d0142 0x21d40ab825d011e 0x231446488bf005e) (w 0x240348003007a 0x24136806c8047 0x226004823e80db 0x8e2047c0090481)) (q (w 0x2404b40a18012 0x2660048098812f 0x1a5a059c0090d21 0x2434a40b78012) (w 0x3060048224817b 0x4ea067c0090575 0x2416740d38012 0x386004897281bb))))) (q (q (q (q (w 0x2b5a072c00912ed 0x2403740e98012 0x1c6004807080df 0x24b2075c0090209) (w 0x2458540ed8012 0x3ce0048b0e81e3 0x2cda07fc0091649 0x245a041018012)) (q (w 0xbe004802e820b 0x2eb2083c0091741 0x244bd410f8012 0x47e00489308223) (w 0x842091c0090f8d 0x2433a41278012 0x3de00480f68253 0x14e209ac0090a05))) (q (q (w 0x244b6413b8012 0x5060048394827b 0x2ea209bc009026d 0x2429941498012) (w 0x54e004845882a3 0xae20adc0090961 0x2425341638012 0x5b6004841a82d3)) (q (w 0x4c203fc00900fd 0x2409741318012 0x22e004808a825f 0x2b20b8c009055d) (w 0x240b040ad8012 0x5be004816e82c3 0x612064c0090191 0x2418241758012)))) (q (q (q (w 0x13e004804e82f3 0xc6a005c0090015 0x24049417b8012 0xae004802a8127) (w 0x76202fc00900bd 0x15c03240098012 0x5fe1dd80658262 0x60608982e3048d)) (q (w 0x3520c1c06902b9 0x367c3e741859b9a 0xbc0c28115030f 0x1740c183f50c62) (w 0x15240bf405d8046 0x24020bfc05d0046 0x220401e80051b9a 0x17602e817f005e))) (q (q (w 0xa343cd80b510ad 0xdc3ee8b23034a 0x28e07b870d0146 0x4dc094860300c1) (w 0x28c43d40b5807a 0x1343868025016a 0x1a407b85d100da 0x29c0ed898e804b)) (q (w 0x5ec4dd87bd11e2 0x22c1fa81070052 0xf4098859b00ae 0xd5a014c02f0d86) (w 0x2aac4b082930546 0x514123406d909a 0x974474808b80da 0x6e40aa40a385ca))))))) (q (q (q (q (q (q (w 0x17ac2d7855b00da 0x1634354800312c2 0xc17280a30a46 0xf4002825d0052) (w 0x28e02e8183004a 0x1e8c21a89d70eed 0xb8c68a81a5029a 0x53c354811300ee)) (q (w 0x28c08585230b1a 0x174012825d0052 0xa60c1803d000a 0x1de01e805702f5) (w 0x25842f58cf70ab5 0x1f3c17b80770c62 0x148c2c68bff0d52 0x94014811510f6))) (q (q (w 0x960c1802f00ba 0x4c402b8591007d 0xfe4f7833c8053 0x3743f188990f3e) (w 0x1de01788810996 0xa8419e800f031d 0xb9412e89070147 0x1dc3e088f30fc6)) (q (w 0xbc440825d05ca 0x35940c1812d0052 0x174476803d000a 0x15c0bc40a7804a) (w 0x3c0c780b5807a 0x3dc356819b067a 0x97417283b7014e 0x146b2867d025a)))) (q (q (q (w 0x23cc476802f1102 0xf4011805d004a 0x1f9402687ce8047 0x176069808e804b) (w 0x1a442f83f510d1 0xf442e8adb0046 0x1a8413b40238046 0x8c00988c2814f)) (q (w 0xa4069c03d04ba 0x3dc0c1803d01ae 0x11e40098872820f 0x3dc0328183009a) (w 0x19461281070046 0x41e07b8029020e 0xdfc2b78175000d 0x1bb426e864f0a9a))) (q (q (w 0x92094c5ed1366 0x331443d812905ee 0x94c12e810f0052 0x1a840118619020e) (w 0x41e0c180f7009a 0x1ef414680790141 0x34c2a3852d1146 0x15c35681310046)) (q (w 0x21ec3d5812881a7 0x1a84017805701a6 0x41c0118619198a 0xedc05a40d380ca) (w 0x186408386c301a6 0xda069c6e90046 0xde0f68dcd065a 0xbdc01b821310f5))))) (q (q (q (q (w 0x34c011863100d2 0xde0c180f7009a 0xdc0698dcd0fb9 0xde0c18037004a) (w 0x1ed4463803f0f25 0xa343ea832d01b2 0xedc31880691bae 0xb9430c81830dd2)) (q (w 0x41e069802303da 0x37444c803f0f29 0x18c430c83671d46 0x18c401e832d08f2) (w 0xb9430c86e9076e 0x86c049410f83da 0x24e26582b1000e 0x34c011810f0305))) (q (q (w 0x41e01b80f7020e 0xdc1db803d0091 0x41c01186190dd2 0x5144238df2820f) (w 0x22ea087c2e50d42 0x2bc24341318266 0x1acc273849f087e 0xf423c8120815f)) (q (w 0xdc1db81070262 0x1a401186190dd2 0x229c40683c0806f 0xcf2083c8b315fa) (w 0xedc05e812700ba 0x18641818717020e 0x17614684dd0046 0x401a80110709)))) (q (q (q (w 0x86c111805d0066 0xcc423e84830cae 0xadc3a8810d1576 0xa94149885301b6) (w 0x13746eb8de30622 0x2aac12785af0bea 0x161c33c89610e2e 0x1ba430c80030a4e)) (q (w 0x1b0c0c186310d42 0x20140f682e50606 0x8c01b86ad01a6 0x14541988a4a8003) (w 0x25544ad84dd09ce 0x4617286ad0d42 0xbdc683802f10f5 0xce01b80230002))) (q (q (w 0x4019802f0f9d 0x401788728067 0x18643748033076e 0xbc43a40338046) (w 0xcc23c8001007a 0xce1db80648003 0x186401e8005028e 0x2c8a01ac0010046)) (q (w 0x11e40ab4037851a 0x401a803d00bb 0x42c0a58180806b 0x18640028147076e) (w 0x8c318803d0002 0x132c0204035806a 0x402e404193f6 0x1a40ae8035007a)))))) (q (q (q (q (q (w 0x6000802f022a 0x1401186190065 0xa405a4033807a 0x4a2014c0230c32) (w 0x3bd4014886302ca 0x146b280f90066 0xf4011861900ae 0x3aa014c0010016)) (q (w 0x341c6eb81e90272 0x161c0f682eb065a 0x17b416f87cd0bda 0x359407c83b710c6) (w 0xf40118619000a 0xa4318800b10ca 0x8e034800110be 0x27ec26587170211))) (q (q (w 0x1e2c6eb828d007e 0xcb466980db0f5a 0x217c318830313c2 0x21b4175861903da) (w 0x8c56d40298016 0x6000803d10ba 0x1a011c2f117a9 0x102466440338202)) (q (w 0x76c0588370806b 0x1967388070807b 0x18fc0db860900c1 0xf403f80650daa) (w 0x1fc047866f0182 0x12643748b1d006a 0xd600085490b4a 0xd401ecdcd0f99)))) (q (q (q (w 0xcc5f880270042 0x4140748057011a 0x111401c80b70076 0x108404840358002) (w 0x1b5c36d81030c12 0x5c4055806f019e 0x2dc04a8bf10276 0x414046803b088a)) (q (w 0x108408140618002 0x4f409d807f0156 0x1840198bf10b4a 0x2dc01d8105011a) (w 0x9aa030c001088a 0xc5c42d40338066 0x94c2b181430186 0x1aa426e81010c02))) (q (q (w 0x2341c68ca7000e 0x3c440474065820a 0x94c05b80650ce6 0x2c740748bc10076) (w 0x2c745e540658dd2 0x2a01ec03d0dd2 0xf601e8069830e 0xf601e840510c5)) (q (w 0x58c05d8c6f0199 0x1c5e08021014a 0x2dc268855101ee 0x41424c80e90076) (w 0x94c01a80688043 0x1a64032403580ae 0xcc003810106ea 0x40414240338072))))) (q (q (q (q (w 0xce01a8033000e 0xd654e847b1601 0xd43ed800d0f99 0x1d7c05f80010d32) (w 0x2f5c01e84890a92 0x8401c803301ee 0x2dc01d810500ae 0x2aa010c253088a)) (q (w 0x15bc26040338196 0xd454e81010102 0x19ec56e4035816e 0x126401a87db0f4a) (w 0x24a201ac001020a 0x412e8b3915f2 0xe45eb8489006a 0x126401d8445016e))) (q (q (w 0x4ec0194035820a 0x41401d8007027a 0xcc01a80be8067 0x1ec081403381ee) (w 0x1b6c05583f70c82 0x4f409d8ca7019e 0x1c300838d0056 0xcc522808d00c2)) (q (w 0x84222803b020a 0x30c3f688b88043 0x329a010c0b70042 0x117402a88d1071a) (w 0x35d426e85c90f72 0x243c3938cbf172a 0x1264172867b0d5a 0xae00088cf020a)))) (q (q (q (w 0x234c0c7800f000d 0x2fc2019c25d05ca 0xcc02b809502e2 0x1ee4483828d0542) (w 0xac07b8cf913c6 0x974222803b020a 0x217c43b88d70fb2 0x1a6400180b70042)) (q (w 0x164c04140218002 0x9740d280730f2a 0x278411b83168057 0x12c13782e504ba) (w 0x1394485802b00ae 0x232442e87d701ce 0x1ba40108875117e 0x4bc04440218d32))) (q (q (w 0x1f52015c0b70132 0x40410d885b123a 0x3a45e0800701fe 0x32c162403380ae) (w 0x41401d80f3000e 0x216a01ac05701d2 0x1c080803304ba 0x339c42d403388f6)) (q (w 0x2b3400381010faa 0x8434c803303da 0x9740b3403388f6 0x574019885d0fae) (w 0x140430d8a1a8067 0x13945b882f70dde 0x443c87cf0072 0x21e434080f719f2)))))))) (q (q (q (q (q (q (q (w 0x3a41aa81050932 0x21dc42a86990002 0x21e433d86191e12 0x8401988750002) (w 0x5c40408c088043 0xce000804b00ae 0x5f2010c0fb0041 0x4bc003403980d6)) (q (w 0x860178020807b 0x25413780c51789 0x23046e684791162 0x6d4026887902a2) (w 0x238c00080210e1a 0x36c0d140558002 0xdcc5e2851b003e 0x1c340da8c1d00c6))) (q (q (w 0x84026887904ba 0x296c00f40618002 0x18446e40658a36 0x218400088e300aa) (w 0xb1a02ac00111ca 0x15c137804b007a 0x1eec68a87da807b 0x2302030c001023e)) (q (w 0xf4458806108f2 0x15417285491b9a 0x13c01088e304ba 0x54c4a140618002) (w 0x2dc222809f0076 0xc7c0b040698002 0x15c56587bb00d7 0x401080691182)))) (q (q (q (w 0x1ce2c9808680e3 0x18446e808b00e1 0x224c02782e504ba 0x2184000805511be) (w 0x214c05c40558002 0x13f468a84e7075a 0x25842d78aab0042 0x75408f87a480c3)) (q (w 0x16bc2fb822900c2 0x13f42b484c312c2 0x112c33d80030042 0x1f2030c6ad05ca) (w 0x1a43de407180ae 0x1c40308cbf00f7 0x1a43ee40718042 0x3dc03080710042))) (q (q (w 0x186010805502a2 0x52c26184a513a5 0xb94555896107e6 0x15435685810b6e) (w 0x25c10d80c880e3 0x57c03d89d3022e 0xc1c14682a5028a 0x1c4028884d00da)) (q (w 0x16044b085af0b6e 0x54407b86ad00c2 0x154001802105ca 0x1860a880f680a3) (w 0x14e08f844500a5 0x146010805100c2 0x214022800901a1 0x3740b6807901ea))))) (q (q (q (q (w 0x1a004c0570996 0x1c6146806d82e2 0x15c036407b9646 0x1e041b98e0680ff) (w 0xc3406d80e3152a 0x1c3403f828d120e 0x1ec3e040818012 0x2402b82e50102)) (q (w 0xf4024407b8042 0x165406283428107 0x1c3404181b500c6 0x144010807b0fc6) (w 0x1c340da84ac80f7 0x1ee03d80f68107 0x37407a89990105 0x2b6404140858e1a))) (q (q (w 0x1e6c59180fd051a 0x1e02043c70d0a0e 0xd0c5ed801f006e 0x2264043806306e6) (w 0xde042870d036a 0xdcc1a1842900c9 0x6d401b87dd00c6 0x3c19e40378e1a)) (q (w 0x2c8c150818e801f 0x3c3f1869905ca 0x373401b80770f82 0x1ec06382e50042) (w 0x8427e80f70dd2 0x1f341468d16806f 0x84004807f0f5a 0x3f400f808280cb)))) (q (q (q (w 0x37c186878b051a 0x2143d682eb1132 0x19443487cd0042 0x1aa00fc0f7006e) (w 0x19c01e403780ae 0xdc68a8366807b 0x196024802105ca 0x1eb2033c021007a)) (q (w 0x841758d15006e 0x14403380378f9a 0x2b40324067803e 0x844648acb0f82) (w 0x7c0288067006e 0x7c6e6800c806f 0x31c2006c69900aa 0x218c0dc838d02aa))) (q (q (w 0xd0c2e4845d1302 0x126425c8727172a 0x1e2c21a819d0a26 0x17ac26e83f309ce) (w 0x25845558d570f5a 0x16dc17588991a2a 0x8402a86ad0cf6 0xc00688690f9a)) (q (w 0x3601b8019003e 0xdcc36d841d1c11 0x5a200cc06f0e1a 0x1aac623401f813a) (w 0x13741a186ef0bae 0x7dc00c80450742 0x2cc34c807f00de 0x1460108037836a)))))) (q (q (q (q (q (w 0x175c26e897f188d 0x18c1b98343008a 0xbdc028821310f6 0x2cc0da81730f9e) (w 0xbc34c80f71bea 0x2d3c0b740518042 0x11e443a84450076 0xf43e7887305ee)) (q (w 0xbc33d869901ca 0x14602886ad0042 0x21ec034807300e9 0x220402880211b3e) (w 0x1f3c02a800d005e 0xbc42a800d005e 0x94c035400d801a 0x175c72e40518c62))) (q (q (w 0xe8426e834312fa 0xbac0fb8019008a 0x1fc3e681b500de 0x18c438680b304ba) (w 0xffc04840198042 0x7c2f480c10a1a 0x13c40b8802b0156 0x2fc400e8027083a)) (q (w 0x3a402f806916a6 0x111400ec153020a 0x11e4070885d016e 0x94c12e803d10b6) (w 0x6401080010c62 0x9417b80368033 0x7e01080f71bea 0x2dc222803b0039)))) (q (q (q (w 0xf4439847910ea 0x1b0c3188253005e 0x84318801f0002 0x6600680190016) (w 0xbc440825d10d1 0x1eba006c019001a 0xbc43e4019805e 0x46c2e18b88803b)) (q (w 0x37401f8798803f 0x13f445b87bb034a 0x400686190042 0x36dc32982b0804f) (w 0x16bc6eb80a701d6 0xbac33d8bdf021e 0x161c07b8027001a 0x13f43748029001a))) (q (q (w 0x1a013c00d0042 0x2406c878102b6 0xa60108057001a 0x9c01480090f59) (w 0x2a72013c0f70042 0x27fc06f805700e2 0x34175802701be 0x372c06e8092804f)) (q (w 0x8405984fd0f4a 0x26c0518dd68053 0x3417280210c32 0x4c3ee80290092) (w 0x843e687df02a2 0x9c07b8699001a 0x2b404d87bc8027 0x5ac23e84ea804f))))) (q (q (q (q (w 0xc4406d85190022 0x214c3b5802703da 0x17cc26e88a30526 0x258455585af0bea) (w 0xb9400684fd0a8e 0x4010809f1142 0x3430c86c30e2e 0xc32013c6e90606)) (q (w 0x845558aa7101e 0x1c5c01382a50053 0xc0c00686190d86 0x4c00182e50dd2) (w 0xa4c151872e804f 0x1abc09285f50be6 0x21844fc81590af2 0x3430c802110ca))) (q (q (w 0x4c00180270002 0x15c0b8833c804f 0xae146800d0c32 0x4455d85bf0fb5) (w 0x7b418880db056e 0x2aac14984dd0056 0x3459c8b2d0052 0x8417286c30006)) (q (w 0x186436187170002 0x4c3748303001a 0x389442e4011804e 0x17d42f982930546) (w 0x1c9c357812500a6 0x8443289f9165e 0x4c001800d0c32 0x460088001004e)))) (q (q (q (w 0xc3c318825300d9 0x50407e878b03e2 0xbac006861904a6 0x2b6c010825d0f9a) (w 0x1eb43e6885d01be 0x3dc0a8801104ba 0x8400880510042 0x218457c8b908027)) (q (w 0x97400086c3001a 0x8400880510026 0x8c10b80468023 0x147c2f881971366) (w 0x1a6400685790bda 0x472009c2f70cf6 0x2bc009887b0136 0x243e788750032))) (q (q (w 0x1864010804d02a2 0x3407b801d0006 0x260058001009e 0x4472804d10f1) (w 0x2600880088027 0x340048b5d0015 0x8e01080110026 0x2f941aa801f031d)) (q (w 0x15f430c8d7702d6 0xbdc0108699001a 0x3430c800f023a 0x94010804d0026) (w 0x8407b804d10f6 0x13f40088009018e 0x2c01186e90042 0x6c05040098022))))))) (q (q (q (q (q (w 0x840728ded00f2 0xa343d7800d0c32 0x21f42df81250456 0xc006801110f2) (w 0x2e01780010012 0x3e0008011009d 0x1c5c6bb8ded0461 0x186401086e910f6)) (q (w 0x24361802f001a 0x164006401b8022 0x74115801b005e 0x16fc5e480030022) (w 0x2c0078a4f0932 0x16a001c00d0012 0x342f689b305de 0x9406b821705ee))) (q (q (w 0x15e442a81510be2 0x220c43e886f0cf6 0x4c00681970a3e 0x5da004c0210022) (w 0x8400680030c62 0xbc008800910f6 0x14411580188013 0x21e400480210006)) (q (w 0x34008887d10de 0x48a001c02f0002 0x15c07c825d169e 0x152413480098006) (w 0x5341718b23051a 0x15c0a480f90226 0x3b2005c0f70006 0xec3e9812f026a)))) (q (q (q (w 0x4b404080fa801b 0x3e4171825d01ee 0x3e001800b02ae 0x352008c0fd01f5) (w 0x3643d180110282 0x1402b800f0c32 0xc005815701f2 0xc00580050fce)) (q (w 0x3e00180ee8017 0x39c186828d0011 0x97402b800d05c6 0x9a4021800301f2) (w 0xc05480030a92 0x36018814c8013 0x532008c003015a 0x97403e81131692))) (q (q (w 0x440a3805d0006 0x2c07c80090232 0x3a004c00300ae 0xa3427a400b8e6a) (w 0x544050815d0226 0x15c0ab813f0222 0xe2007c00310da 0xcc09780f101ba)) (q (w 0x165c1c583a31812 0x354000809b0096 0x23c4181800f0896 0x3e00180570012) (w 0x3600180350019 0xc0ab809b01f5 0x240c006815701aa 0x21b400488f1001e))))) (q (q (q (q (w 0x2212004c0170006 0x5c0018009005e 0x236c00a89008013 0x55a006c0170006) (w 0x4095400f8006 0xb6c00540118006 0x52c2b5824705c2 0x3404f88bc8017)) (q (w 0x30c00780170006 0x54401680f6801b 0x34466800310da 0x452006c0170006) (w 0x1f9a007c003005e 0x340f68ce70006 0x236c436800904b6 0x23c2009c0170006))) (q (q (w 0x296403483550522 0x440ab80b70222 0x442df80170006 0x34009815700c2) (w 0x112c006c00f0006 0x4607d800c801f 0x23c428f83f10015 0x1a1c47d861900e6)) (q (w 0x34004800311ce 0x27bc003400b8002 0x1e8c0a6828d0082 0x2c7406c8f151bae) (w 0x2c48081ed0fce 0x99c6b280f9028e 0x2400188e70b02 0x221400684790002)))) (w 0x3c00280030022 0x5e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h75 h76 h107 h188
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u107 (R u76 (R u75 Z542 75) 76) 107)
  have u79 := (R u107 (R u76 (R u75 Z545 75) 76) 107)
  have u67 := (R u107 (R u76 (R u75 Z547 75) 76) 107)
  have u91 := (R u107 (R u76 (R u75 Z548 75) 76) 107)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3993,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1220,(R u101 Z1997 101),Z2838⟩,⟨⟨Z478,Z4075,Z478,Z478⟩,(R u85 Z1482 85),(R u37 Z2281 37),(R u57 Z2951 57)⟩,⟨⟨Z823,Z4164,Z823,Z823⟩,(R (R Z1605 u79 79) u91 91),(R (R Z2459 u64 64) u176 176),Z3292⟩,⟨(R u85 Z1060 85),Z1784,(R u60 Z2662 60),Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),Z2047,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z4095,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,Z1514,Z2339,(R u57 Z3012 57)⟩,⟨Z901,Z1639,Z2511,Z3323⟩,⟨(R u21 Z1085 21),(R Z1868 u108 108),(R Z2694 u124 124),Z3916⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4038,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1339,(R u57 Z2074 57),Z2909⟩,⟨⟨Z698,Z4116,Z698,Z698⟩,Z1538,Z2366,(R u121 Z3150 121)⟩,⟨Z932,Z1658,Z2590,Z3545⟩,⟨(R u21 Z1140 21),(R u101 (R Z1904 u69 69) 101),Z2765,Z3957⟩⟩,⟨⟨⟨Z336,(R Z4057 u91 91),Z336,Z336⟩,Z1405,(R Z2165 u108 108),(R u121 Z2934 121)⟩,⟨⟨Z781,Z4143,Z781,Z781⟩,Z1558,Z2390,Z3207⟩,⟨(R Z1013 u148 148),Z1749,Z2645,Z3690⟩,⟨Z1191,(R u101 Z1940 101),Z2798,(R Z3976 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1224,Z2011,Z2842⟩,⟨⟨(R u76 Z497 76),Z4080,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1493 85),(R u101 Z2304 101),(R u57 Z2955 57)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1627 u160 160),Z2475,Z3299⟩,⟨(R u85 Z1065 85),Z1797,Z2666,Z3901⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,Z1288,Z2051,Z2888⟩,⟨⟨(R u76 Z602 76),Z4101,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1518,Z2344,(R u121 (R u107 Z3039 107) 121)⟩,⟨Z920,Z1645,Z2548,Z3412⟩,⟨(R u85 Z1106 85),(R u37 Z1875 37),(R Z2699 u124 124),Z3943⟩⟩,⟨⟨⟨Z186,Z4043,Z186,Z186⟩,(R Z1363 u155 155),(R u121 (R u107 Z2102 107) 121),(R u57 Z2918 57)⟩,⟨⟨Z712,Z4120,Z712,Z712⟩,Z1542,Z2370,Z3178⟩,⟨Z944,(R u37 (R u1 Z1677 1) 37),Z2594,Z3639⟩,⟨(R u85 Z1157 85),(R u37 Z1908 37),Z2770,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z384,(R Z4061 u91 91),Z384,Z384⟩,Z1431,(R Z2169 u108 108),(R u121 Z2938 121)⟩,⟨⟨Z791,Z4148,Z791,Z791⟩,Z1562,Z2402,Z3211⟩,⟨Z1021,Z1753,(R u60 Z2649 60),Z3756⟩,⟨Z1197,(R u37 Z1959 37),Z2804,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4007,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1228,Z2030,Z2853⟩,⟨⟨(R u76 Z501 76),Z4086,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1503,(R u101 Z2317 101),(R u121 Z2979 121)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1631 u64 64) u160 160),(R Z2482 u108 108),Z3306⟩,⟨(R u85 Z1073 85),Z1818,Z2677,Z3905⟩⟩,⟨⟨⟨Z147,Z4029,Z147,Z147⟩,(R Z1311 u154 154),Z2055,Z2897⟩,⟨⟨(R Z643 u5 5),Z4106,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1525,Z2349,(R u57 Z3112 57)⟩,⟨Z924,Z1649,(R Z2565 u178 178),Z3495⟩,⟨(R u85 Z1110 85),(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3947⟩⟩,⟨⟨⟨Z285,Z4048,Z285,Z285⟩,(R (R Z1367 u11 11) u155 155),(R u44 Z2130 44),(R u57 Z2925 57)⟩,⟨⟨Z720,Z4134,Z720,Z720⟩,Z1546,Z2374,(R (R Z3182 u64 64) u190 190)⟩,⟨Z957,(R u101 (R u65 Z1703 65) 101),(R Z2618 u179 179),Z3651⟩,⟨(R u85 Z1167 85),(R u101 Z1932 101),Z2790,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z404,Z4066,Z404,Z404⟩,(R (R Z1442 u91 91) u124 124),(R u107 (R u75 Z2216 75) 107),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z814 76),Z4153,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1569,(R u107 Z2413 107),(R (R Z3235 u64 64) u191 191)⟩,⟨Z1034,Z1757,Z2654,Z3816⟩,⟨Z1202,(R u37 Z1970 37),Z2813,(R Z3985 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1232,Z2043,Z2859⟩,⟨⟨Z505,Z4090,Z505,Z505⟩,Z1510,Z2329,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z894,Z1635,(R Z2486 u108 108),(R Z3313 u124 124)⟩,⟨(R u21 Z1078 21),Z1850,Z2685,Z3910⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4034 u91 91),(R u76 Z178 76),(R u76 Z178 76)⟩,Z1335,Z2060,Z2905⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4110,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,Z1532,Z2359,(R u121 Z3137 121)⟩,⟨Z928,Z1654,Z2579,Z3521⟩,⟨Z1129,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101),Z3952⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4052 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u60 Z1398 60),Z2148,(R u121 Z2930 121)⟩,⟨⟨(R (R Z749 u11 11) u143 143),Z4139,(R (R Z749 u11 11) u143 143),(R (R Z749 u11 11) u143 143)⟩,Z1553,Z2379,Z3203⟩,⟨(R (R Z988 u67 67) u91 91),Z1726,Z2641,Z3666⟩,⟨(R u85 Z1171 85),(R u101 Z1936 101),Z2794,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z459,Z4071,Z459,Z459⟩,(R u21 Z1462 21),(R u60 (R u44 Z2237 44) 60),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z819,Z4159,Z819,Z819⟩,Z1573,(R u107 Z2425 107),Z3260⟩,⟨Z1039,Z1761,(R u60 Z2658 60),Z3825⟩,⟨Z1216,(R u101 Z1987 101),Z2824,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3994,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1221,(R u101 Z1998 101),Z2839⟩,⟨⟨Z479,Z4077,Z479,Z479⟩,(R u85 Z1487 85),(R u37 Z2287 37),(R u57 Z2952 57)⟩,⟨⟨(R Z827 u79 79),Z4167,(R Z827 u79 79),(R Z827 u79 79)⟩,Z1606,Z2463,Z3293⟩,⟨(R u85 Z1061 85),(R Z1787 u43 43),Z2663,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1251 57),Z2048,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4096,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,Z1515,Z2341,(R u57 Z3014 57)⟩,⟨Z903,Z1640,(R u121 Z2516 121),Z3325⟩,⟨(R u85 Z1103 85),(R Z1869 u108 108),(R Z2695 u124 124),Z3917⟩⟩,⟨⟨⟨Z183,Z4039,Z183,Z183⟩,Z1340,(R Z2086 u43 43),Z2910⟩,⟨⟨Z700,Z4117,Z700,Z700⟩,Z1539,Z2367,Z3158⟩,⟨Z936,Z1659,Z2591,Z3598⟩,⟨(R u21 Z1142 21),Z1905,Z2766,Z3959⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R Z4058 u91 91),(R (R (R Z347 u67 67) u69 69) u79 79),(R (R (R Z347 u67 67) u69 69) u79 79)⟩,(R u60 Z1407 60),(R Z2166 u108 108),(R u121 Z2935 121)⟩,⟨⟨Z785,Z4144,Z785,Z785⟩,Z1559,Z2391,Z3208⟩,⟨(R Z1014 u148 148),Z1750,Z2646,Z3703⟩,⟨Z1193,(R u101 Z1941 101),Z2799,(R Z3977 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1225,Z2019,Z2849⟩,⟨⟨(R u76 Z498 76),Z4081,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1496,(R u101 Z2307 101),(R u57 Z2956 57)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1628 u64 64) u160 160),Z2476,Z3300⟩,⟨(R u85 Z1066 85),(R u107 Z1799 107),(R u60 Z2667 60),(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4026,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1305,Z2052,Z2889⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4102,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,Z1519,Z2345,Z3105⟩,⟨Z921,Z1646,Z2560,Z3447⟩,⟨(R u85 Z1107 85),(R u37 Z1878 37),Z2700,Z3944⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4044,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1364 u11 11) u155 155),Z2117,(R u57 Z2919 57)⟩,⟨⟨Z713,Z4122,Z713,Z713⟩,Z1543,Z2371,(R (R Z3179 u64 64) u190 190)⟩,⟨Z945,(R u37 (R u1 Z1678 1) 37),Z2601,Z3644⟩,⟨(R u85 Z1158 85),(R u37 Z1910 37),Z2771,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z399,(R Z4063 u91 91),Z399,Z399⟩,(R u76 Z1432 76),(R u107 (R u75 Z2209 75) 107),(R u121 Z2939 121)⟩,⟨⟨Z792,Z4149,Z792,Z792⟩,Z1563,(R Z2404 u43 43),(R (R Z3232 u64 64) u191 191)⟩,⟨Z1022,Z1754,Z2651,Z3757⟩,⟨Z1199,(R u37 Z1960 37),Z2806,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4008,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1229,Z2031,Z2855⟩,⟨⟨Z502,Z4087,Z502,Z502⟩,Z1504,(R u101 Z2320 101),(R u121 Z2980 121)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1632 u64 64) u160 160),(R Z2483 u108 108),Z3310⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z1841 u164 164),Z2679,Z3906⟩⟩,⟨⟨⟨Z151,Z4030,Z151,Z151⟩,(R Z1312 u154 154),Z2056,Z2901⟩,⟨⟨Z654,Z4107,Z654,Z654⟩,Z1527,Z2351,(R u57 Z3117 57)⟩,⟨Z925,Z1650,(R Z2566 u178 178),Z3501⟩,⟨(R u85 Z1111 85),(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3948⟩⟩,⟨⟨⟨Z287,Z4049,Z287,Z287⟩,Z1394,(R u44 Z2132 44),(R u57 Z2927 57)⟩,⟨⟨Z723,Z4135,Z723,Z723⟩,Z1548,Z2375,(R (R Z3184 u64 64) u190 190)⟩,⟨Z969,(R u101 (R u65 Z1704 65) 101),(R Z2619 u179 179),Z3661⟩,⟨(R u85 Z1168 85),(R u101 Z1933 101),Z2791,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z405,Z4067,Z405,Z405⟩,Z1447,(R (R u107 Z2217 107) u108 108),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z815 76),Z4154,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1570,(R u107 Z2414 107),(R (R Z3236 u64 64) u191 191)⟩,⟨Z1036,Z1758,(R u60 Z2655 60),Z3820⟩,⟨Z1206,(R u37 Z1972 37),Z2814,(R Z3986 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1235,Z2044,Z2862⟩,⟨⟨(R Z510 u73 73),Z4091,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1511,Z2333,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z896,Z1636,(R Z2487 u108 108),(R Z3316 u124 124)⟩,⟨(R u21 Z1080 21),Z1851,Z2686,Z3911⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,Z1336,Z2061,Z2906⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z4112,(R (R (R Z670 u69 69) u73 73) u79 79),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,Z1533,Z2361,(R u121 Z3138 121)⟩,⟨Z929,Z1655,Z2580,Z3522⟩,⟨(R u21 Z1130 21),(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101),Z3953⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4053 u91 91),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1399,Z2160,(R u121 Z2931 121)⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,Z1554,Z2380,Z3204⟩,⟨Z989,Z1729,Z2642,Z3668⟩,⟨Z1182,(R u101 Z1937 101),Z2795,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z465,Z4072,Z465,Z465⟩,(R Z1470 u157 157),(R u60 (R u44 Z2240 44) 60),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u76 Z820 76),Z4160,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1583,(R Z2432 u79 79),Z3261⟩,⟨Z1040,Z1762,Z2659,Z3854⟩,⟨Z1217,(R u101 Z1988 101),Z2829,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3995,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1222,(R u101 Z2000 101),Z2840⟩,⟨⟨(R Z480 u12 12),Z4078,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u85 Z1488 85),(R u37 Z2291 37),(R u57 Z2953 57)⟩,⟨Z830,Z1609,Z2464,Z3294⟩,⟨(R u85 Z1062 85),(R Z1791 u43 43),(R u60 Z2664 60),Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1268 121),Z2049,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u76 (R u75 Z597 75) 76),Z4099,(R u76 (R u75 Z597 75) 76),(R u76 (R u75 Z597 75) 76)⟩,Z1516,Z2342,(R u121 Z3036 121)⟩,⟨Z904,Z1642,Z2537,Z3327⟩,⟨(R u85 Z1104 85),(R Z1870 u108 108),(R Z2697 u124 124),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4041,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1352,(R u121 (R u107 Z2093 107) 121),Z2911⟩,⟨⟨Z704,Z4118,Z704,Z704⟩,Z1540,Z2368,Z3166⟩,⟨Z941,(R u37 (R u1 Z1666 1) 37),Z2592,Z3602⟩,⟨(R u21 Z1144 21),(R u37 Z1906 37),Z2767,Z3960⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R Z4059 u91 91),(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,(R u60 Z1409 60),(R Z2167 u108 108),(R u121 Z2936 121)⟩,⟨⟨Z786,Z4146,Z786,Z786⟩,Z1560,Z2392,Z3209⟩,⟨(R Z1015 u148 148),Z1751,Z2647,Z3742⟩,⟨Z1194,Z1957,Z2802,(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4002,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1226,Z2028,Z2850⟩,⟨⟨(R u76 Z499 76),Z4082,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1500,(R u101 Z2310 101),(R u121 Z2977 121)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1629 u64 64) u160 160),Z2477,Z3304⟩,⟨(R u85 Z1068 85),(R u107 Z1808 107),Z2674,Z3903⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4027,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1309 u154 154),Z2053,Z2892⟩,⟨⟨Z618,Z4103,Z618,Z618⟩,Z1520,Z2346,(R u57 Z3106 57)⟩,⟨Z922,Z1647,(R Z2562 u178 178),Z3489⟩,⟨(R u85 Z1108 85),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),(R Z3945 u91 91)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4045,(R Z190 u67 67),(R Z190 u67 67)⟩,(R (R Z1365 u11 11) u155 155),(R u44 Z2121 44),(R u57 Z2922 57)⟩,⟨⟨Z718,Z4123,Z718,Z718⟩,Z1544,Z2372,(R (R Z3180 u64 64) u190 190)⟩,⟨Z954,(R u101 (R u65 Z1692 65) 101),(R Z2615 u179 179),Z3645⟩,⟨(R u85 Z1159 85),(R u37 Z1911 37),Z2776,(R (R Z3965 u79 79) u91 91)⟩⟩,⟨⟨⟨Z400,(R Z4064 u91 91),Z400,Z400⟩,(R u76 Z1434 76),(R u107 (R u75 Z2211 75) 107),(R u121 Z2940 121)⟩,⟨⟨Z793,Z4150,Z793,Z793⟩,Z1565,(R u107 Z2409 107),(R (R Z3233 u64 64) u191 191)⟩,⟨Z1026,Z1755,(R u60 Z2652 60),Z3774⟩,⟨Z1200,(R u37 Z1961 37),Z2811,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4010,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1230,Z2033,Z2856⟩,⟨⟨Z503,Z4088,Z503,Z503⟩,Z1506,(R u101 Z2322 101),(R u121 Z2981 121)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1633,(R Z2484 u108 108),(R Z3311 u124 124)⟩,⟨Z1076,Z1845,Z2680,Z3907⟩⟩,⟨⟨⟨Z157,Z4032,Z157,Z157⟩,(R Z1314 u154 154),Z2057,Z2903⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z4108,(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,Z1529,Z2356,(R u57 Z3118 57)⟩,⟨Z926,Z1652,(R Z2567 u178 178),Z3517⟩,⟨(R u85 Z1112 85),(R u101 Z1892 101),(R u101 (R u85 Z2736 85) 101),Z3949⟩⟩,⟨⟨⟨Z288,(R Z4050 u91 91),Z288,Z288⟩,Z1395,Z2135,(R u57 Z2928 57)⟩,⟨⟨Z728,Z4136,Z728,Z728⟩,Z1550,Z2376,Z3198⟩,⟨(R (R Z983 u67 67) u91 91),Z1712,Z2625,Z3663⟩,⟨(R u85 Z1169 85),(R u101 Z1934 101),Z2792,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4068,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1449 21),(R u44 Z2234 44),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z816 76),Z4155,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1571,Z2416,Z3258⟩,⟨Z1037,Z1759,(R u60 Z2656 60),Z3821⟩,⟨Z1213,(R u101 Z1985 101),Z2815,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4018 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1239 57),Z2045,Z2863⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4092,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,Z1512,Z2335,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z897,Z1637,Z2488,Z3321⟩,⟨(R u21 Z1081 21),(R Z1865 u108 108),Z2689,Z3913⟩⟩,⟨⟨⟨Z180,Z4036,Z180,Z180⟩,Z1337,Z2064,Z2907⟩,⟨⟨Z671,Z4113,Z671,Z671⟩,Z1536,Z2362,(R u121 Z3143 121)⟩,⟨Z930,Z1656,Z2588,Z3524⟩,⟨(R u21 Z1131 21),(R u101 Z1898 101),Z2753,Z3954⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4054 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u60 Z1401 60),Z2161,(R u121 Z2932 121)⟩,⟨⟨Z779,Z4141,Z779,Z779⟩,Z1556,Z2382,Z3205⟩,⟨Z990,Z1732,Z2643,Z3670⟩,⟨Z1187,(R u101 Z1938 101),Z2796,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z469,Z4073,Z469,Z469⟩,(R u85 Z1475 85),Z2276,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u76 Z821 76),Z4161,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1588,Z2435,Z3262⟩,⟨Z1041,Z1763,Z2660,Z3866⟩,⟨Z1218,(R u101 Z1995 101),Z2830,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3996,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1223,Z2009,Z2841⟩,⟨⟨(R u76 Z496 76),Z4079,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u85 Z1490 85),(R Z2299 u173 173),(R u57 Z2954 57)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1620,Z2465,Z3298⟩,⟨(R u85 Z1064 85),(R u107 Z1796 107),(R u60 Z2665 60),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1282 u73 73) u91 91),Z2050,Z2886⟩,⟨⟨(R u76 (R u75 Z599 75) 76),Z4100,(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,Z1517,Z2343,(R u121 (R u107 Z3037 107) 121)⟩,⟨Z906,Z1643,Z2541,Z3328⟩,⟨(R u85 Z1105 85),(R u37 Z1873 37),(R Z2698 u124 124),Z3942⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4042,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1362 u11 11) u155 155),(R u121 Z2096 121),(R u57 Z2915 57)⟩,⟨⟨Z705,Z4119,Z705,Z705⟩,Z1541,Z2369,Z3175⟩,⟨Z943,(R u37 (R u1 Z1672 1) 37),Z2593,Z3632⟩,⟨(R u85 Z1156 85),(R u37 Z1907 37),Z2768,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z353,(R Z4060 u91 91),Z353,Z353⟩,(R u60 Z1412 60),Z2168,(R u121 Z2937 121)⟩,⟨⟨Z787,Z4147,Z787,Z787⟩,Z1561,Z2398,Z3210⟩,⟨Z1020,Z1752,Z2648,Z3752⟩,⟨Z1195,Z1958,Z2803,(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4004,Z35,Z35⟩,Z1227,Z2029,Z2852⟩,⟨⟨(R u76 Z500 76),Z4085,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1501,(R u101 Z2311 101),(R u121 Z2978 121)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1630 u64 64) u160 160),Z2481,Z3305⟩,⟨(R u85 Z1069 85),(R Z1814 u67 67),Z2676,Z3904⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,(R Z1310 u154 154),Z2054,Z2895⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,Z1521,Z2348,(R u57 Z3111 57)⟩,⟨Z923,Z1648,(R Z2563 u178 178),Z3491⟩,⟨(R u85 Z1109 85),(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3946⟩⟩,⟨⟨⟨Z284,Z4046,Z284,Z284⟩,(R (R Z1366 u11 11) u155 155),(R u44 Z2128 44),(R u57 Z2923 57)⟩,⟨⟨Z719,Z4133,Z719,Z719⟩,Z1545,Z2373,(R (R Z3181 u64 64) u190 190)⟩,⟨Z956,(R u101 (R u65 Z1698 65) 101),(R Z2616 u179 179),Z3649⟩,⟨(R u85 Z1166 85),(R u37 Z1913 37),Z2778,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z401,Z4065,Z401,Z401⟩,(R u76 Z1437 76),(R u107 (R u75 Z2214 75) 107),(R u121 Z2941 121)⟩,⟨⟨Z797,Z4152,Z797,Z797⟩,Z1566,Z2411,(R (R Z3234 u64 64) u191 191)⟩,⟨Z1033,Z1756,Z2653,Z3810⟩,⟨Z1201,(R u37 Z1969 37),Z2812,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4014,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1231,Z2042,Z2858⟩,⟨⟨Z504,Z4089,Z504,Z504⟩,Z1507,Z2325,(R u121 Z2982 121)⟩,⟨Z883,Z1634,Z2485,(R Z3312 u124 124)⟩,⟨(R u21 Z1077 21),Z1847,Z2683,Z3909⟩⟩,⟨⟨⟨Z160,Z4033,Z160,Z160⟩,Z1316,Z2059,Z2904⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z4109,(R (R (R Z666 u69 69) u73 73) u79 79),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,Z1530,Z2358,(R u121 Z3132 121)⟩,⟨Z927,Z1653,Z2574,Z3519⟩,⟨Z1128,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101),Z3950⟩⟩,⟨⟨⟨Z291,(R Z4051 u91 91),Z291,Z291⟩,Z1396,(R Z2142 u170 170),(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R (R Z745 u11 11) u143 143),Z4137,(R (R Z745 u11 11) u143 143),(R (R Z745 u11 11) u143 143)⟩,Z1551,Z2377,Z3200⟩,⟨(R (R Z986 u67 67) u91 91),Z1724,Z2626,Z3665⟩,⟨(R u85 Z1170 85),(R u101 Z1935 101),Z2793,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R (R Z429 u11 11) u137 137),Z4070,(R (R Z429 u11 11) u137 137),(R (R Z429 u11 11) u137 137)⟩,(R u21 Z1452 21),(R u60 (R u44 Z2235 44) 60),(R u121 Z2945 121)⟩,⟨⟨Z818,Z4158,Z818,Z818⟩,Z1572,(R u107 Z2420 107),Z3259⟩,⟨Z1038,Z1760,Z2657,Z3823⟩,⟨Z1215,(R u101 Z1986 101),Z2823,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1242 57),Z2046,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4094,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1513,Z2336,(R u57 Z3010 57)⟩,⟨Z898,Z1638,(R u57 Z2490 57),Z3322⟩,⟨(R u21 Z1083 21),(R Z1866 u108 108),Z2692,Z3914⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4037,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1338,(R u57 Z2070 57),Z2908⟩,⟨⟨Z678,Z4115,Z678,Z678⟩,Z1537,Z2365,(R u121 Z3144 121)⟩,⟨Z931,Z1657,Z2589,Z3525⟩,⟨(R u21 Z1133 21),(R u101 Z1901 101),Z2764,Z3956⟩⟩,⟨⟨⟨Z305,(R Z4056 u91 91),Z305,Z305⟩,(R u60 Z1403 60),(R Z2164 u108 108),(R u121 Z2933 121)⟩,⟨⟨Z780,Z4142,Z780,Z780⟩,Z1557,Z2385,Z3206⟩,⟨(R Z1011 u148 148),Z1734,Z2644,Z3689⟩,⟨Z1190,(R u101 Z1939 101),Z2797,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z476,Z4074,Z476,Z476⟩,(R u85 Z1481 85),(R u37 Z2278 37),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R u76 Z822 76),Z4163,(R u76 Z822 76),(R u76 Z822 76)⟩,(R (R Z1600 u79 79) u91 91),(R u44 Z2446 44),Z3263⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1765,(R u60 Z2661 60),Z3868⟩,⟨Z1219,(R u101 Z1996 101),Z2837,Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
