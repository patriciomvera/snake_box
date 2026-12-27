import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2732224 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 15369609413) (lf 16980484269)) (node (node (lf 113810124972175) (lf 13087506460) (lf 113810124972175) (lf 113810124972175)) (lf 26941055115281) (lf 14027432081) (lf 958517)) (node (node (lf 981886983952629915) (lf 123156577386536) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416622761) (lf 16980353229) (lf 70927023726687)) (node (node (lf 303139) (lf 876616) (lf 303139) (lf 303139)) (lf 34638307647519) (lf 107598678076773038304034852) (lf 3162407))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (lf 10994736881380318609442) (lf 40136939708425) (lf 140203773452495)) (node (node (lf 12013756563) (lf 10603749406) (lf 12013756563) (lf 12013756563)) (lf 11879653521) (lf 16376283332) (lf 8523800631)) (node (node (lf 990895282853224588) (lf 12080472116) (lf 990895282853224588) (lf 990895282853224588)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 9408965512754617893054)) (node (node (lf 88255274378863047984037892) (lf 139653010145376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833775) (lf 108203214782563847118798886) (lf 3178801))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 7315497029) (lf 1153052362061512880)) (node (node (lf 10671546503) (lf 12215148598) (lf 10671546503) (lf 10671546503)) (lf 11363464594523139899412) (lf 189122443133000) (lf 8389615675)) (node (node (lf 8191210140077751713934) (lf 12885450816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557187741) (lf 140202699514015) (lf 17249067201)) (node (lf 30239321546759) (lf 106115691389105) (lf 7047274597) (lf 3277117))) (node (node (node (lf 92918464454789) (lf 9664266256) (lf 92918464454789) (lf 92918464454789)) (lf 7449468967) (lf 14027448519) (lf 2007251)) (node (node (lf 101165808402568) (lf 15436374118) (lf 101165808402568) (lf 101165808402568)) (lf 11437512784544503480342) (lf 68725718605853) (lf 114852675792889672658419804)) (node (node (lf 12953329823) (lf 15033983072) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697964) (lf 1013431976714698912) (lf 3416479)) (node (lf 6715398561535624495238) (lf 9445602264933595480224) (lf 893035) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 128105521225897) (lf 1630279) (lf 9298226494919463764140)) (node (node (lf 927837191354310790) (lf 125354795368476) (lf 927837191354310790) (lf 927837191354310790)) (lf 11215908654132681342992) (lf 6107586579) (lf 16980549861)) (node (node (lf 33537051025429) (lf 15771959336) (lf 33537051025429) (lf 33537051025429)) (lf 4228358203) (lf 9298167940976811278492) (lf 115457138711704186634747966)) (node (node (lf 1351843) (lf 123159664394326) (lf 1351843) (lf 1351843)) (lf 106115691405471) (lf 130307497435301) (lf 3375401))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 1695949) (lf 9372022478413690945710)) (node (node (lf 29139004465157) (lf 123155906297886) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 52232641372183) (lf 17114783975)) (node (node (lf 86441664369572614550798358) (lf 105565330604086) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221977645) (lf 123710025162959) (lf 70927023841345)) (node (node (lf 99517145063557) (lf 138553766936676) (lf 99517145063557) (lf 99517145063557)) (lf 9371810785588751483038) (lf 135805726957799) (lf 3424565))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 14832771277) (lf 958563)) (node (node (lf 14429642887) (lf 1597475) (lf 14429642887) (lf 14429642887)) (lf 11363716799950764670996) (lf 6376087579) (lf 17114833147)) (node (node (lf 53328528793629) (lf 123158187999296) (lf 53328528793629) (lf 53328528793629)) (lf 139100906021021) (lf 1843297) (lf 141304224555201)) (node (lf 88858040197222780681601030) (lf 141300197744817) (lf 7047274537) (lf 3522881))) (node (node (node (lf 9887797121271134789636) (lf 126453501706256) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702695) (lf 16040714439) (lf 2023635)) (node (node (lf 101165808402568) (lf 1925283) (lf 101165808402568) (lf 101165808402568)) (lf 9076653869361651925158) (lf 12839366271999406604316) (lf 114852675792886373586534460)) (node (node (lf 123708011454623) (lf 15436636262) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244535) (lf 1153045214430625952) (lf 3522833)) (node (lf 1384489) (lf 565315) (lf 1941739) (lf 3211609)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 98530627489893313900199942) (lf 13503516619794991923246)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460911) (lf 1728659) (lf 16443547829)) (node (node (lf 33537050976269) (lf 105565196386356) (lf 33537050976269) (lf 33537050976269)) (lf 12685107355) (lf 53332690001951) (lf 141304358756543)) (node (node (lf 1351717) (lf 15772336214) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 9003056068993060733092) (lf 3522857))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 1695939) (lf 16040730801)) (node (node (lf 47832446984211) (lf 15771877406) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 999917328870719638) (lf 16577781943)) (node (node (lf 122608365609119) (lf 117659958689846) (lf 122608365609119) (lf 122608365609119)) (lf 68723839311917) (lf 123710025097375) (lf 8658067553)) (node (node (lf 125906229436549) (lf 138553901154406) (lf 125906229436549) (lf 125906229436549)) (lf 11806208975238779502624) (lf 131407143297191) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 85771570872336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 13758931085) (lf 974899)) (node (node (lf 118209782145171) (lf 1335368) (lf 118209782145171) (lf 118209782145171)) (lf 1098979476296319140) (lf 14967070931) (lf 17114816699)) (node (node (lf 53330676293661) (lf 15772155968) (lf 53330676293661) (lf 53330676293661)) (lf 106115557073053) (lf 106390194929471084095471648) (lf 3187075)) (node (lf 127005338443943) (lf 106115557105825) (lf 57731139051561) (lf 3342661))) (node (node (node (lf 112710479093893) (lf 86871887822876) (lf 112710479093893) (lf 112710479093893)) (lf 16040452263) (lf 16040714383) (lf 2056371)) (node (node (lf 50029859676187) (lf 17046986878) (lf 50029859676187) (lf 50029859676187)) (lf 9076653868811560468630) (lf 16980353243) (lf 139104127525053)) (node (node (lf 123705863938193) (lf 16912449603) (lf 123705863938193) (lf 123705863938193)) (lf 35738356211743) (lf 8634112179769926238370) (lf 3244315)) (node (lf 10920940888539839889416) (lf 1614019) (lf 1941613) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 127008023044231) (lf 16040911023)) (node (node (lf 5570207763) (lf 92369580261406) (lf 5570207763) (lf 5570207763)) (lf 106114751766673) (lf 16443482309) (lf 974935)) (node (node (lf 846764701413228684) (lf 117659824472116) (lf 846764701413228684) (lf 846764701413228684)) (lf 12550824091) (lf 69825364451359) (lf 9445881521099734106302)) (node (node (lf 55528894308389) (lf 126458870415456) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 61029942616103) (lf 3260715))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 1925339) (lf 1153052362330144976)) (node (node (lf 10256777031044682629126) (lf 11275624488) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12282388627) (lf 9076798001593970114710) (lf 1693423836555280488)) (node (node (lf 8191075032088930599054) (lf 12214689846) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570810909) (lf 140202699612319) (lf 17249067261)) (node (node (lf 8412526037914533249156) (lf 17046683755) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 11806492703664571285536) (lf 9076843046387410583718) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 98965710602256) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 7449747535) (lf 111830139851395718072385586)) (node (node (lf 7896026205551422750854) (lf 15033720928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579116744491030) (lf 16846119067) (lf 70926889607229)) (node (node (lf 88521357631633) (lf 1597512) (lf 88521357631633) (lf 88521357631633)) (lf 139100905971885) (lf 141302345490593) (lf 3260675)) (node (lf 100617059360903) (lf 141300197695665) (lf 15638257833) (lf 3195211))) (node (node (node (lf 17043571204103) (lf 98966515908636) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 15101206735) (lf 9224480056518695862450)) (node (node (lf 120409073885339) (lf 11274838056) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719529) (lf 15101304989) (lf 9445872513899808129212)) (node (node (lf 15101075617) (lf 14362001480) (lf 15101075617) (lf 15101075617)) (lf 69823350956063) (lf 59930162274341) (lf 3211553)) (node (lf 92919941079177) (lf 1613893) (lf 16980484325) (lf 3539297))))) (node (node (node (node (node (lf 286739) (lf 3539301) (lf 286739) (lf 286739)) (lf 97318121808009) (lf 13758931077) (lf 15906480301)) (node (node (lf 113811198828687) (lf 10469572636) (lf 113811198828687) (lf 113811198828687)) (lf 35737416605713) (lf 15101206673) (lf 8389566565)) (node (node (lf 981886983818403986) (lf 125355600674856) (lf 981886983818403986) (lf 981886983818403986)) (lf 12953526441) (lf 14832738461) (lf 70927023726655)) (node (node (lf 319523) (lf 1925192) (lf 319523) (lf 319523)) (lf 69823216672815) (lf 125909316706469) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 4899528713) (lf 140203773452463)) (node (node (lf 14161240211) (lf 13087522846) (lf 14161240211) (lf 14161240211)) (lf 12953460881) (lf 134155184259268) (lf 7986798679)) (node (node (lf 1302559) (lf 15772057652) (lf 1302559) (lf 1302559)) (lf 68723839311931) (lf 123710025195735) (lf 2105473)) (node (node (lf 99517413531813) (lf 126459138850916) (lf 99517413531813) (lf 99517413531813)) (lf 140200551768223) (lf 108203214755541699262988326) (lf 3211569))) (node (node (node (lf 11208302727) (lf 3441021) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 7315628109) (lf 1153051262549885104)) (node (node (lf 12282224791) (lf 12885426211) (lf 12282224791) (lf 12282224791)) (lf 11363716799950764785700) (lf 6376104027) (lf 8523833435)) (node (node (lf 1318945) (lf 13087801408) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 8265145767599913156766) (lf 141304358772929)) (node (lf 56628540153895) (lf 106115691389089) (lf 57731273498697) (lf 3375425))) (node (node (node (lf 11342520453) (lf 117657408552976) (lf 11342520453) (lf 11342520453)) (lf 4228243471) (lf 14966989007) (lf 2007219)) (node (node (lf 10738647176) (lf 876579) (lf 10738647176) (lf 10738647176)) (lf 101717107859607) (lf 68725987057741) (lf 114852675792889672658419772)) (node (node (lf 15100813471) (lf 15301640259) (lf 15100813471) (lf 15100813471)) (lf 9298023808194401632412) (lf 1153045214564941984) (lf 3547567)) (node (lf 8486322024707362447522) (lf 9445602264933327044768) (lf 909419) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 128104984289417) (lf 56630687899719) (lf 1957999)) (node (node (lf 82209907356971112272592904) (lf 126454307012636) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751783081) (lf 12470404365078690807826) (lf 2072821)) (node (node (lf 33537319477269) (lf 138549740404776) (lf 33537319477269) (lf 33537319477269)) (lf 94905178124558541550665754) (lf 1826911) (lf 115457138711704186634616894)) (node (node (lf 1368227) (lf 125358687682646) (lf 1368227) (lf 1368227)) (lf 140200686117051) (lf 9003074085041039229124) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 1679555) (lf 17248936173)) (node (node (lf 1243008891726479364) (lf 125354929586206) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 3959857203) (lf 135804653068487) (lf 17114783959)) (node (node (lf 86441664369572614550798350) (lf 12214362166) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 35738221977629) (lf 140202833862871) (lf 8658083937)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 9371806279240076607646) (lf 131407277777095) (lf 3473717))) (node (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 15906513101) (lf 958515)) (node (node (lf 14429905047) (lf 1335363) (lf 14429905047) (lf 14429905047)) (lf 134702859460773) (lf 14967087323) (lf 16980599003)) (node (node (lf 35736342749201) (lf 125357211287616) (lf 35736342749201) (lf 35736342749201)) (lf 106115557138605) (lf 53332690051105) (lf 17248821441)) (node (lf 88859811084653856798556166) (lf 141300197744801) (lf 57731273269289) (lf 3547567))) (node (node (node (lf 86321394720901) (lf 15771762704) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 13893165199) (lf 2023603)) (node (node (lf 12349341832) (lf 16912449571) (lf 12349341832) (lf 12349341832)) (lf 9076653869361651925142) (lf 15101305051) (lf 141304224653533)) (node (node (lf 10805813393) (lf 1925187) (lf 10805813393) (lf 10805813393)) (lf 35738356244511) (lf 1859683) (lf 3178773)) (node (lf 26940786663461) (lf 581699) (lf 1958123) (lf 3227993)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 127008023109831) (lf 13503584176538449985582)) (node (node (lf 7674638256168252833928) (lf 139648446742556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702673) (lf 14698602707) (lf 2007221)) (node (node (lf 103914386186381) (lf 12080144436) (lf 103914386186381) (lf 103914386186381)) (lf 16845873339) (lf 69825498701903) (lf 140204310388927)) (node (node (lf 29140078370853) (lf 138552827412566) (lf 29140078370853) (lf 29140078370853)) (lf 106115691307167) (lf 9003074083391570215076) (lf 3162411))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 1794255) (lf 15906513073)) (node (node (lf 30238650327047) (lf 138549069316126) (lf 30238650327047) (lf 30238650327047)) (lf 12550840499) (lf 1108007568553951382) (lf 16577650871)) (node (node (lf 122608365592731) (lf 123157516910646) (lf 122608365592731) (lf 122608365592731)) (lf 68723839311901) (lf 140202833862815) (lf 8658067521)) (node (node (lf 6641602578041397330052) (lf 139653412798566) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806492703664705601584) (lf 9076870068535266394310) (lf 3424567))) (node (node (node (lf 1122313) (lf 86871082516496) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 15906611405) (lf 1007715)) (node (node (lf 118208171532423) (lf 14362001443) (lf 118208171532423) (lf 118208171532423)) (lf 1098981675319574692) (lf 16846151899) (lf 16846119099)) (node (node (lf 53330676293649) (lf 138551351017536) (lf 53330676293649) (lf 53330676293649)) (lf 139101174472877) (lf 141302345490653) (lf 3195139)) (node (lf 100616656707719) (lf 141300197728433) (lf 7047028777) (lf 3293511))) (node (node (node (lf 774704907479523460) (lf 10469269532) (lf 774704907479523460) (lf 774704907479523460)) (lf 12819226767) (lf 8781650092566125265038) (lf 1859795)) (node (node (lf 10404369013426366930962) (lf 98967321215016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115288719541) (lf 14832853149) (lf 9445872513900345131228)) (node (node (lf 123708011454621) (lf 16913031292) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 1876069) (lf 3293467)) (node (lf 10920940892388331929608) (lf 1630403) (lf 68726792429645) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 368675) (lf 963883583311200390) (lf 17114718415)) (node (node (lf 10403111059) (lf 98966650126366) (lf 10403111059) (lf 10403111059)) (lf 12953460909) (lf 134155184259268) (lf 974903)) (node (node (lf 990879889489084556) (lf 123157382692916) (lf 990879889489084556) (lf 990879889489084556)) (lf 16845856923) (lf 69825364418639) (lf 9445881521099733975230)) (node (node (lf 55528088969221) (lf 15033262176) (lf 55528088969221) (lf 55528088969221)) (lf 140200551866551) (lf 61029808365607) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 1053962173398220994) (lf 1153052362330144944)) (node (node (lf 10671546515) (lf 12080021539) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 794711) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 15772074038) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570745373) (lf 140202699579599) (lf 141304359002337)) (node (node (lf 8412526040113556504708) (lf 17047576702) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421873) (lf 9076870068535266164902) (lf 3391803))) (node (node (node (lf 9731907719) (lf 100065222246416) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 7449731143) (lf 2023669)) (node (node (lf 10805764233) (lf 15301640227) (lf 10805764233) (lf 10805764233)) (lf 11437512784544503578662) (lf 9224371956933029675162) (lf 68727732019293)) (node (node (lf 106113677910173) (lf 14362001475) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971869) (lf 123709890896033) (lf 3293443)) (node (lf 127005875364007) (lf 141300197630113) (lf 15638241449) (lf 3244363))) (node (node (node (lf 25840603766799) (lf 100066027552796) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622121) (lf 123709085573265) (lf 2007157)) (node (node (lf 102815008776339) (lf 13087604776) (lf 102815008776339) (lf 102815008776339)) (lf 12953526455) (lf 139103322218701) (lf 9335178535360133824700)) (node (node (lf 123708011454609) (lf 15033172040) (lf 123708011454609) (lf 123708011454609)) (lf 34638576148511) (lf 107598678076773038304280644) (lf 3178789)) (node (lf 128104447402149) (lf 55530505183301) (lf 15906676941) (lf 3375461))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289445) (lf 15369543813) (lf 139104127590605)) (node (node (lf 783713206245908614) (lf 117658213859356) (lf 783713206245908614) (lf 783713206245908614)) (lf 35737416572945) (lf 1008921229322190992) (lf 8389566517)) (node (node (lf 981886983952621714) (lf 126455112319016) (lf 981886983952621714) (lf 981886983952621714)) (lf 864792845495992488) (lf 16980353181) (lf 69827243663423)) (node (node (lf 417827) (lf 16912449608) (lf 417827) (lf 417827)) (lf 69823216672799) (lf 130307766132933) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3473779) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 99135754491495030974873608) (lf 131407143362735)) (node (node (lf 945853788618670227) (lf 10603790366) (lf 945853788618670227) (lf 945853788618670227)) (lf 7084346957107568115856) (lf 16376365252) (lf 7986798647)) (node (node (lf 52229017165851) (lf 138550545711156) (lf 52229017165851) (lf 52229017165851)) (lf 33539064504349) (lf 140202833862875) (lf 8658083965)) (node (node (lf 95119098552453) (lf 15301697636) (lf 95119098552453) (lf 95119098552453)) (lf 7084410014100092207262) (lf 108203214782563847118569510) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 7315496973) (lf 974965)) (node (node (lf 14429708439) (lf 12886237248) (lf 14429708439) (lf 14429708439)) (lf 11363716799950764785684) (lf 6241869907) (lf 8523833403)) (node (node (lf 18144022470673) (lf 12885491776) (lf 18144022470673) (lf 18144022470673)) (lf 103916399665309) (lf 9371954918371161129118) (lf 17249050849)) (node (lf 56628540203047) (lf 141300197744825) (lf 57731273498665) (lf 3408193))) (node (node (node (lf 11342585993) (lf 123154966773776) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 16040730831) (lf 2056439)) (node (node (lf 12349341846) (lf 1925155) (lf 12349341846) (lf 12349341846)) (lf 105015642841239) (lf 68725987057693) (lf 114852675792889672658288700)) (node (node (lf 106113677910161) (lf 15302418532) (lf 106113677910161) (lf 106113677910161)) (lf 9298010295745849426076) (lf 9445746397716005126304) (lf 3383707)) (node (lf 8486285992611741450374) (lf 9445602263833815416992) (lf 876643) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 56629748359175) (lf 69826438291535)) (node (node (lf 7674566190327676371080) (lf 10469859356) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702697) (lf 1761491) (lf 16980549813)) (node (node (lf 51129505521685) (lf 139649252048936) (lf 51129505521685) (lf 51129505521685)) (lf 12819341499) (lf 69825498701915) (lf 115457138711704186097745982)) (node (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (lf 106115691372719) (lf 9003074085041039229092) (lf 3424553))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 1794253) (lf 16040960209)) (node (node (lf 1237015) (lf 126454441230366) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 122609976533143) (lf 17114783927)) (node (node (lf 86441664369572614550765582) (lf 13087719478) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311925) (lf 123710025162911) (lf 8658083905)) (node (node (lf 125905424130181) (lf 15435915366) (lf 125905424130181) (lf 125905424130181)) (lf 1581121) (lf 131407277777063) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3441023) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 14832738501) (lf 1007735)) (node (node (lf 100615985488019) (lf 1597603) (lf 100615985488019) (lf 100615985488019)) (lf 846777897163571364) (lf 16846135515) (lf 16980598971)) (node (node (lf 53330676293663) (lf 126456722931776) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138589) (lf 6510338081) (lf 1157564759124213952)) (node (lf 100617059377319) (lf 106115557171377) (lf 7047258185) (lf 3227973))) (node (node (node (lf 95118293082253) (lf 138548129792016) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 16040845519) (lf 2056419)) (node (node (lf 17044376608787) (lf 16912769148) (lf 17044376608787) (lf 17044376608787)) (lf 9076626847213796245654) (lf 139103322218715) (lf 141304224522429)) (node (node (lf 12953329821) (lf 1597547) (lf 12953329821) (lf 12953329821)) (lf 69823350956091) (lf 6913040483) (lf 3227927)) (node (lf 57727112241189) (lf 680003) (lf 1925347) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 118211393151111) (lf 17114718439)) (node (node (lf 1204243) (lf 10603487262) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 14430134419) (lf 1040503)) (node (node (lf 121508719730843) (lf 13087703092) (lf 121508719730843) (lf 121508719730843)) (lf 12819325083) (lf 69825498701855) (lf 140203773386943)) (node (node (lf 55528357437477) (lf 139652339056726) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117039) (lf 9003074085041038983332) (lf 3195179))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 1925327) (lf 17248886961)) (node (node (lf 47832447049751) (lf 139648580960286) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 1108003719927611542) (lf 974953)) (node (node (lf 122608365592727) (lf 125356540198966) (lf 122608365592727) (lf 122608365592727)) (lf 33538661785629) (lf 140202699612375) (lf 70926889394241)) (node (node (lf 8412526040113757855906) (lf 16912449643) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 11806492703664705601568) (lf 9076870068535266394278) (lf 3473719))) (node (node (node (lf 22541129293831) (lf 9663963152) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 1695823) (lf 1007667)) (node (node (lf 118209782210711) (lf 14362632278) (lf 118209782210711) (lf 118209782210711)) (lf 1098981675520925860) (lf 14967070875) (lf 9372081034554964132026)) (node (node (lf 10625756967207516225564) (lf 139650862661696) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 139101174472861) (lf 123710025212065) (lf 3227907)) (node (lf 127005875314855) (lf 141300197728417) (lf 15638257893) (lf 3490121))) (node (node (node (lf 918828891648401540) (lf 10940022812) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 1712209) (lf 1859763)) (node (node (lf 87421711769747) (lf 100066832859176) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974313) (lf 15101305037) (lf 9445872513900345131196)) (node (node (lf 12953329809) (lf 17046683715) (lf 12953329809) (lf 12953329809)) (lf 35738356146207) (lf 59930162520101) (lf 3490079)) (node (lf 10920940892388331913224) (lf 1728707) (lf 68726792429613) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (lf 483373) (lf 1035941177349128326) (lf 17114718383)) (node (node (lf 12013723795) (lf 100066161770526) (lf 12013723795) (lf 12013723795)) (lf 11879686289) (lf 14765670596) (lf 8523800679)) (node (node (lf 990895282853224602) (lf 125356405981236) (lf 990895282853224602) (lf 990895282853224602)) (lf 1548349) (lf 69825364418591) (lf 9445881521099197104318)) (node (node (lf 55528894341157) (lf 15772418144) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866527) (lf 61029808136231) (lf 3326251))) (node (node (node (lf 4765048839) (lf 3375485) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 1679437) (lf 1071986469257216176)) (node (node (lf 12282159251) (lf 12080930868) (lf 12282159251) (lf 12282159251)) (lf 6863008549520194945170) (lf 712777) (lf 8523849851)) (node (node (lf 8191210140627843104910) (lf 138550679928886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 95509714830349899919622172) (lf 122609976598687) (lf 141304359002305)) (node (node (lf 1368103) (lf 139654889193596) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 9076870067985174806694) (lf 3440955))) (node (node (node (lf 11342520455) (lf 9664225296) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 7449862223) (lf 2056437)) (node (node (lf 12416458903) (lf 15302156388) (lf 12416458903) (lf 12416458903)) (lf 11437512784544503578646) (lf 1810525) (lf 68727329366109)) (node (node (lf 123705863954589) (lf 14362894422) (lf 123705863954589) (lf 123705863954589)) (lf 139100905906333) (lf 141302345474209) (lf 3326211)) (node (lf 127005338427527) (lf 9445602264933595545776) (lf 128108541542568) (lf 3260747))) (node (node (node (lf 43432789811215) (lf 105563585773596) (lf 43432789811215) (lf 43432789811215)) (lf 35737416622097) (lf 14027448465) (lf 1024117)) (node (node (lf 120407194820755) (lf 11274879016) (lf 120407194820755) (lf 120407194820755)) (lf 12416639145) (lf 123709890863261) (lf 9445872510601273245884)) (node (node (lf 8265006124671624773776) (lf 15301640264) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705591) (lf 107598678076773038304280612) (lf 3227941)) (node (lf 101716705222823) (lf 55530236715013) (lf 15906676909) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 1026932878448541828) (lf 139104127590573)) (node (node (lf 927837190414786694) (lf 123155772080156) (lf 927837190414786694) (lf 927837190414786694)) (lf 11215841098488869093392) (lf 1728595) (lf 7852564533)) (node (node (lf 1286173) (lf 11275165736) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 139103053652125) (lf 115457138711704186634747998)) (node (node (lf 811043) (lf 17046683720) (lf 811043) (lf 811043)) (lf 106115691405495) (lf 128108474179749) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 12175328519692063703106) (lf 140203773255855)) (node (node (lf 29139004465171) (lf 117658348077086) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 1761367) (lf 7986667575)) (node (node (lf 86440483642843358226989070) (lf 139650057355316) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 68723570860085) (lf 123710025195679) (lf 70927023841377)) (node (node (lf 125905692598437) (lf 15772450916) (lf 125905692598437) (lf 125905692598437)) (lf 9371810785588751548590) (lf 108203214782563297027211302) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 14027432133) (lf 1007733)) (node (node (lf 12282159239) (lf 548899) (lf 12282159239) (lf 12282159239)) (lf 11363716796102272647188) (lf 6376087635) (lf 8255135803)) (node (node (lf 35736342749213) (lf 117660629778496) (lf 35736342749213) (lf 35736342749213)) (lf 139100906021045) (lf 9371950412022486253726) (lf 17249050817)) (node (lf 56628540137479) (lf 106115691323553) (lf 7047274569) (lf 3440961))) (node (node (node (lf 756683911430455428) (lf 125353990062096) (lf 756683911430455428) (lf 756683911430455428)) (lf 91277957943850287122137102) (lf 14966972615) (lf 2023651)) (node (node (lf 12349259912) (lf 1335403) (lf 12349259912) (lf 12349259912)) (lf 7010591510958326464662) (lf 68725718491165) (lf 114852675792889672121417788)) (node (node (lf 123705863954577) (lf 15435874371) (lf 123705863954577) (lf 123705863954577)) (lf 1564735) (lf 1153045214564843680) (lf 3178765)) (node (lf 8486322024707295297670) (lf 1597507) (lf 1007723) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 56630151012359) (lf 69826438291503)) (node (node (lf 7674638256168252850316) (lf 15771861020) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751783057) (lf 1794259) (lf 2007269)) (node (node (lf 51131384602653) (lf 100067638165556) (lf 51131384602653) (lf 51131384602653)) (lf 12685107379) (lf 69825498701911) (lf 115457138711701987074490430)) (node (node (lf 1859747) (lf 14362173526) (lf 1859747) (lf 1859747)) (lf 106115691372703) (lf 8707908163813707907236) (lf 3457321))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 1925325) (lf 16040960177)) (node (node (lf 30238650327059) (lf 10604077086) (lf 30238650327059) (lf 30238650327059)) (lf 3691405331) (lf 1108007568553951430) (lf 16577781975)) (node (node (lf 105014166282391) (lf 12214403126) (lf 105014166282391) (lf 105014166282391)) (lf 35738221912093) (lf 140202833862863) (lf 70927023611969)) (node (node (lf 125906229502117) (lf 15772467302) (lf 125906229502117) (lf 125906229502117)) (lf 35738221944865) (lf 128108608413863) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 15906480325) (lf 974947)) (node (node (lf 118208171532435) (lf 589859) (lf 118208171532435) (lf 118208171532435)) (lf 1098981675520925874) (lf 14832853147) (lf 17114816731)) (node (node (lf 35736342732817) (lf 12885778496) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472885) (lf 6510321697) (lf 3162371)) (node (lf 96218610196615) (lf 106115557171361) (lf 7047258153) (lf 3293509))) (node (node (node (lf 112710479126669) (lf 139647641436176) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 14966972559) (lf 2056403)) (node (node (lf 32437673631771) (lf 17046683683) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651826838) (lf 123709890977949) (lf 139104664527069)) (node (node (lf 15100813469) (lf 1925315) (lf 15100813469) (lf 15100813469)) (lf 35738356211759) (lf 15504023779) (lf 3277079)) (node (lf 10920940892388331929636) (lf 811075) (lf 2056427) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 127007486173319) (lf 16040911055)) (node (node (lf 1543675923) (lf 10940039198) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 14698569875) (lf 974951)) (node (node (lf 121508719763613) (lf 12080185396) (lf 121508719763613) (lf 121508719763613)) (lf 16845889723) (lf 69825364451415) (lf 9445881521099734106334)) (node (node (lf 29139809902597) (lf 125359358771296) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117023) (lf 1892455) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 1794243) (lf 15638077617)) (node (node (lf 47832446984199) (lf 11274616867) (lf 47832446984199) (lf 47832446984199)) (lf 12550856883) (lf 1108007568553853078) (lf 1056873)) (node (node (lf 7010483411371519295630) (lf 126456051843126) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570810925) (lf 122610245099679) (lf 8657838145)) (node (node (lf 8412490009117514285188) (lf 16913358972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806492703664705503264) (lf 8781695141208057757862) (lf 3506487))) (node (node (node (lf 22541129293829) (lf 10939924496) (lf 22541129293829) (lf 22541129293829)) (lf 4228259887) (lf 6376005711) (lf 811059)) (node (node (lf 118209782145159) (lf 15033172003) (lf 118209782145159) (lf 118209782145159)) (lf 1499191) (lf 14698569883) (lf 2072701)) (node (node (lf 10805829789) (lf 589891) (lf 10805829789) (lf 10805829789)) (lf 103915996946589) (lf 123710025113761) (lf 3252619)) (node (lf 127004935774343) (lf 106115288670369) (lf 128108608659625) (lf 3162443))) (node (node (node (lf 918828892453707908) (lf 92369446043676) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452239) (lf 53331750395921) (lf 1728691)) (node (node (lf 102814874558611) (lf 105564391079976) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 16980386013) (lf 9445872513900345000124)) (node (node (lf 15100813457) (lf 17047249022) (lf 15100813457) (lf 15100813457)) (lf 69823350956079) (lf 59930430971941) (lf 3522847)) (node (lf 97318121824421) (lf 1859779) (lf 13429720636300764741676) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 385059) (lf 4899528773) (lf 16040714415)) (node (node (lf 14161207443) (lf 105563719991326) (lf 14161207443) (lf 14161207443)) (lf 12953460905) (lf 16376365266) (lf 8523800663)) (node (node (lf 990895282651873420) (lf 126455917625396) (lf 990895282651873420) (lf 990895282651873420)) (lf 35738222026805) (lf 69825364353055) (lf 9445881518900173848766)) (node (node (lf 55528894275589) (lf 138553498501216) (lf 55528894275589) (lf 55528894275589)) (lf 105015642808479) (lf 108203214782563847118798918) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 6241755205) (lf 1153052362329948336)) (node (node (lf 14429642899) (lf 12214255651) (lf 14429642899) (lf 14429642899)) (lf 1482805) (lf 794697) (lf 8389615707)) (node (node (lf 8191210140627843072142) (lf 139650191573046) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 106115557187765) (lf 140202699579551) (lf 17249067233)) (node (lf 30239724216359) (lf 141300197744829) (lf 1908841) (lf 3522875))) (node (node (node (lf 9731907717) (lf 13087408144) (lf 9731907717) (lf 9731907717)) (lf 3154436111) (lf 7449731087) (lf 2007267)) (node (node (lf 12416376969) (lf 15435874339) (lf 12416376969) (lf 12416376969)) (lf 11437512780695877238806) (lf 68725987057755) (lf 68726792364093)) (node (node (lf 10805829777) (lf 15033172035) (lf 10805829777) (lf 10805829777)) (lf 7084401006900703232156) (lf 1153045214564942032) (lf 3350935)) (node (lf 127005875298439) (lf 9445602264933595545760) (lf 1925227) (lf 3293515))) (node (node (node (lf 96217938927759) (lf 10469531676) (lf 96217938927759) (lf 96217938927759)) (lf 35737416605737) (lf 15101206733) (lf 958565)) (node (node (lf 981871590655615122) (lf 117659019165736) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526453) (lf 139103322218653) (lf 2089087)) (node (node (lf 1335331) (lf 15435874376) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 107598678058756990325784612) (lf 3309861)) (node (lf 97318121824393) (lf 11953832472922519257092) (lf 16980484301) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fe0a383710769 0xb9e173866b05dd 0xb36166866305a9 0x1c2a177c2b105d5) (w 0x1a841c289c18d7a 0xe2c1ca82349387 0x27163a185688717 0x1d23fec8410ff9)) (q (w 0x197437c407588a2 0xbfc16746f98dfa 0x12ba4e3c34d0dfb 0xb7a4e4c6ab0a76) (w 0x1eba4e5c5a30cae 0x1c9c4e149cd9092 0x210441f49cf8a2a 0x163c32f859493a3))) (q (q (w 0xe0c0df82da8b1f 0x1dec3cb81a10442 0x1d3c3aa87510eae 0x16d22cac6a1000a) (w 0x1c5a3bdc66b0cea 0x127a4e9c6690cde 0x275e24789d58d16 0x46c09083110209)) (q (w 0x1c2c32a82dc93b3 0x1294330849c93b7 0x1296337849e893b 0xb724eec68b0de6) (w 0x278605a89df8552 0x278e34586c90de5 0x3144f2c6ab0965 0x27a6424884693cf)))) (q (q (q (w 0x1b9438589eb907a 0x27b635e869f0a3a 0x27be05d80c10031 0x12c62588669096d) (w 0x3a225bc6650de5 0xbfc47b49f182c6 0xe4c11a49f38602 0x15b42cf43898712)) (q (w 0x211c424882a93eb 0x1b2439e86f693ef 0x27ee42087c493f3 0x204a4fec83b0fb1) (w 0x58445448139036 0xc0c07489ff82f2 0x280e36486f69403 0x20863b288210cb1))) (q (q (w 0x1c2a502c7430ac5 0xe8c11a4a078e5a 0x1ea641887a89413 0x28064808a011291) (w 0x28040bc8163113d 0x1d943d24a0181d2 0x1fd63fb87f49417 0x12ca506c9fb0f4d)) (q (w 0x1b2437a4a0f8a5a 0x284e349849e9423 0x68c0d589a70469 0xdcc3854a158312) (w 0x286642487c2942f 0x1f0a501c73b1405 0x68c11a4a1b939a 0x287e33582ce943b))))) (q (q (q (q (w 0xb6a510c2950469 0xb6a12fc26304be 0xaa416342638f5e 0xb2432582c09447) (w 0xb262fc86f88583 0x27cc488830311e5 0x1e6c3f887de93e7 0xb3a512c221084e)) (q (w 0xc7437b4a27856a 0x8843af879c9453 0x1e9c420882c8f3b 0x28b635682ea9457) (w 0x15fa517c1d305cd 0x1a3437b4a318cae 0xd9c1db4a3386b6 0x279e29f89e6946b))) (q (q (w 0x1db251bc15701c5 0x14144ea476d9052 0x28ee12182349473 0x24e251ec8410f4d) (w 0x1be251fc90705fa 0x8d2520c5070bfe 0x28644234a438736 0x2442522c3b71433)) (q (w 0x251a523c91b02f2 0x2522524c98902f2 0x1bda525c16f02da 0x55c4544a4d8ab2) (w 0x20c44174a4f82de 0x1ae4529c7c714a3 0x38a52bc3b714ab 0x14b42584a5982de)))) (q (q (q (w 0x2016424880494b7 0x1b0c3854a5d8ff6 0x19a433b82ec8d87 0x297652e85a294bf) (w 0x157a530c6cb09b5 0x1ab41764a6389f6 0x1e6e3cd822094cb 0x299e34584f71405)) (q (w 0x29a60b185330acd 0x29ae186826d0755 0x28ca536c4cf0ac5 0x113c31c4a3389fe) (w 0x132c226843a94df 0x29c62b3856908ce 0x62539c16d01d5 0x2fc451c8971146))) (q (q (w 0x229a53ac0c50192 0x29d446a895d13de 0x29de35982ec93df 0x29e60c5818d1182) (w 0x210a53dca1b0769 0x20c44214a7d8f52 0x29f653e86e494ff 0x3aa540c4e50dc9)) (q (w 0x13743724a8380a6 0x2a1e20284a0950b 0x1b924f5c9eb0dc5 0x1f0c41e83b50a9e) (w 0x1a8416d87af1092 0xb6a2a7c6bd06e6 0x1f0c1da4a8986e6 0xdcc53d82da9517)))))) (q (q (q (q (q (w 0x27ec41f4a7b8d42 0x1e2a546c3b513f7 0x1f1a3d3c7a71082 0x19e2547c78d1062) (w 0x29f416146d38da6 0x1a1419c84e514fb 0x109c4fe88169523 0xeda54ac6111527)) (q (w 0x1c5a54bc14d06f2 0x20c43d94a998d92 0x1c2c16d87b3909a 0x1e5c41487549537) (w 0xd6411a4a9d800a 0x1e36418878c953f 0x1b9254fc347153d 0xb423b0c761107e))) (q (q (w 0xaa4161483f943a 0x2a86329857c943b 0x1a84551c2a905b5 0xd241ae8234954b) (w 0x4e418a83a6954f 0x1d7c3ae4aa9827e 0x1d7e15a80a48ebb 0xb3c1cc82490469)) (q (w 0xe6615882ef05a2 0x1c2a555c2b70cf1 0x6640f74aad8d76 0x2ac615b8234955f) (w 0x19e2552c3731549 0x1af43724ab38d96 0x6642e8857e956b 0x2ae61c383de956f)))) (q (q (q (w 0x162a55dc83d0dc9 0x2a343724abd8bf6 0x2b0650683b4957f 0x180c21d4ac3858a) (w 0xfcc320863b08c2 0x19041238638958b 0x278635389e0848f 0x2b1e31c82470c11)) (q (w 0x1b8a564c6d10469 0x1fdc3ea4acb93f6 0x1d5c3aa80048fab 0x98e3b282628eab) (w 0x18223abc4850c71 0x2b3631d86410896 0xbaa567c4410dc1 0x2ac60c581db1562))) (q (q (w 0x1e42568c2b11245 0x1d8c3dc47918ec6 0x1d8e3b187ac8f73 0x8823d6ca9d0441) (w 0x195c16d47978f2e 0x2b4e329857a953b 0x8d23edc7db084d 0xd1411a4ad5867e)) (q (w 0xc4c41f435786ae 0x2aaa41fc5ef0ce2 0x7f411a81e10d9a 0x62c320824704d2) (w 0x2b5e2fc858c9557 0x2a2256cc249059d 0x181c2c64a898d42 0x2b7632a870a95b7))))) (q (q (q (q (w 0x1d3e3a8874f0009 0x1e3a3a8c7c50771 0x17bc564478f903e 0x2b7e36487189593) (w 0xb66170865105b1 0x127a170c2a905bd 0x10142c84ae189ba 0x6642e881f095c7)) (q (w 0x1d943d782de95cb 0x2b428584b28ecb 0x47607a811c95cf 0x1b92574c06d011d) (w 0x101424e4aeb8caa 0x2bbe07a80a495db 0x232578c39d0e41 0x21243c44af380be))) (q (q (w 0x141424f47af8f5e 0x2bd60a180ea9093 0xb0a57bc3711545 0x12342594ac19582) (w 0xc6c18c867895f3 0x109c4fe87ee8637 0x27f60358af28fdf 0x2bc2579c31106c1)) (q (w 0xa141dc4af18da2 0x2bf619c887c95f7 0xd8a56ac34b15a9 0x286c16c4aff8492) (w 0x14b42b04b01876e 0x2c161fc849c9607 0x11842b04b078af6 0x2c2e3c881ee9613)))) (q (q (q (w 0x15ea586c48d0941 0xde43854b0f8c9e 0x112c31d4b118a3a 0x9bc0444b138c82) (w 0xf7c1478ad4962b 0xa441f14b1787c6 0x20e041813c9633 0x3c607780f11449)) (q (w 0x12ba09ec8311099 0x5cc1b24b1b8a52 0x125425a4b1d87c6 0x190a58fc6b301a2) (w 0x126a590c63f0b5a 0xd4411a4b238802 0xa6c11a43418682 0x2c9e14d83e4964b))) (q (q (w 0x2ca6026804f05d9 0x2cae306860f1449 0x3a2596c26d03c9 0x2ca45964b2f8086) (w 0x32c25a82ed05d6 0x3ac01582d09653 0x2cc628e89c2965b 0xf8c1f2838d0681)) (q (w 0x8d41a08ab89667 0x2ae6599829b0522 0x2c9a599c29115a9 0x20c43ff4b278696) (w 0x211e50588468fff 0xe2209ec13d1011 0x282e1ef83e50536 0x159a405c81f1015))))))) (q (q (q (q (q (q (w 0x14b42b34b3588f2 0x29e60658a78966f 0x14a42b34b299652 0x13bc2b14b3988f2) (w 0x31c0f244ef8a46 0xba4175818b04d2 0x3c603d80f09677 0x3b403c807b0f59)) (q (w 0x514094812d01de 0x1c642d682e881db 0x16bc17645ad8722 0x200259ec0cb096a) (w 0x137424e4801903e 0xb3c1868afe967f 0xe345924aff85a2 0x2c961ef83e5070e))) (q (q (w 0x20ba5a0c1db05d1 0x29fe372882f94fe 0xba25a1c74b0c75 0x15fa5a2c6ad0722) (w 0xac1664b4787f2 0x174c2e4897e9693 0x2d363a583e29697 0x2d3e03b808f00cd)) (q (w 0x28ea5a8c5f90de9 0x1142dc4a3b84d6 0xb541598a3a96a7 0x2c6216ac3e5059e) (w 0x185438b4b558716 0x197c33a82d096af 0x2d6e35785bc96b3 0x125aec6931619)))) (q (q (q (w 0x1aa42da475d8eba 0x2d8629184b096bf 0x16e25b1c52b0961 0x2d962b785d50d5e) (w 0x2d9e18e836707bd 0x2b525b4c1df05d9 0x2dae1f283e3071a 0xea25b6c69f1621)) (q (w 0x18540f24b6f861a 0x1ab438c82e90c3a 0x1ca41bc89ec96e3 0x290e1d08a4296e7) (w 0xb425bac22d06c5 0x1c625bbc6910362 0x9c41744b798c16 0xbbc13682ec96f7))) (q (q (w 0x15b42d04b7d8562 0x2d063588b4096ff 0x2dbe1778b7d16dd 0x279256ccad905a1) (w 0x1c06c4b818a56 0x1d144a94b838012 0x2e1e2ae80ea970b 0xbba3e4c7cb0f91)) (q (w 0x15b42d14b899486 0x2dba205c40b1717 0xac41678b7d0732 0x2dbe3568b888733) (w 0x1b92205c6a30815 0x1c625c4c6bd0e52 0x20c44044b8d9592 0x20c616b8a789013))))) (q (q (q (q (w 0x2c6253cc4f7093d 0xd4c1a18235071a 0xd4c1a182349633 0x88c1168364971f) (w 0x2e4e33887189723 0x2e3a5cac56f0b65 0xb42504b978522 0x19a432d80eb1733)) (q (w 0x1dde3e587769737 0x1c224f5c9eb1381 0x1af45884b9d8d7a 0x24f4199887a9623) (w 0x1c6c30e8ac8973f 0xccc4454ba18e3e 0xccc4414ba39362 0xde45224ba5930a))) (q (q (w 0x28245d04a459622 0x2826354861515e2 0x2cce5b58b331649 0xb5433885e90de9) (w 0xb561a783df059e 0x1c7638e86650e3d 0x1c7e15882b501b1 0x6da5b5c51d1381)) (q (w 0x1d2017c02f0496 0x11c58a40758062 0xbe0c4802e808f 0xaf20f1c18b03c5) (w 0x17bc36a42bd831a 0x18a62f586288dab 0x15c220ec3f30839 0xfcc20d457187ee)))) (q (q (q (w 0x101e1f884068837 0x79a0f0c18b03c1 0x62c0f241e78316 0x18262f4860883cb) (w 0x6ca0dbc189036d 0x6240dc41b38312 0x6ee0c481ba8373 0x28ea0dac1890369)) (q (w 0x17842fb4a3b8312 0x7260c181c88bef 0x122a0e5c1830395 0xfac208448b87da) (w 0x184e2f186128823 0x18421ffc3e907fd 0x6040d046118bc6 0x288e3408a228343))) (q (q (w 0x2b6a58ac2ff14e5 0x5ac4fe4adb8d12 0x2b8e3478ae293fb 0x102a5d3c6930941) (w 0x1a54503440b8b86 0x281e3508a168b87 0x2c4250bc687156d 0x1a7c5b54ab78d3e)) (q (w 0x29c61f88a709623 0x2b12558c6b11561 0x197441f4ac58452 0x2a6e3508a9a907f) (w 0x16b259ec6af1679 0x1a7c52245ad8d5a 0x2cae2f18b2a948b 0x1652594c2d71651)))))) (q (q (q (q (q (w 0x1d6c00245958302 0x1d4e3a980048eb7 0x882002c7590009 0x1e5411047598f26) (w 0x8863cc82208f27 0xc2a133c79f04cd 0x1ef418547958f76 0xc2e3df830a8f33)) (q (w 0x109a3cfc7d7084d 0x1f7421347bb8fb2 0x1efe3ef84268f7b 0x122a213c7e1084d) (w 0x1f9424547d78fc6 0x1f6641186588917 0x19623eec8270cb1 0x21043ca4659904a))) (q (q (w 0x1f6642087d88f2b 0x1dd2133c81f04cd 0x1f2c3b447758fee 0xc2e3e5830a8ed3) (w 0x1d623c0c8390f01 0x20e43cf47599072 0x1d4e41d87528f3f 0x1eea3c9c83b0f25)) (q (w 0x20a43be47bb9076 0x1e1641487848efb 0x1faa3e5c8290f99 0x20a43eb47cd9052) (w 0x1640d80048faf 0x1ef2110c81b0441 0x1fc43b947bd9036 0x1f3e3f887ce8ee7)))) (q (q (q (w 0x1d6a3e9c7f10fa5 0x1fc43df475b8fe2 0x1f7e4b780188f7f 0x62218c4310031) (w 0xfc400c43f587ea 0x1f86464801887e3 0x623f1c96d0031 0xfcc00c43e787ce)) (q (w 0xfde1fb801887e7 0x62215c42b0031 0x23ec00c4437886e 0x1fae4b280188fcb) (w 0x623f8c9590031 0x25cc00c47f79286 0x207e4bb80189037 0x62411c95d0031))) (q (q (w 0x25a400c4825925a 0x20a64b08018904f 0x6241cc9150031 0x220400c483b90be) (w 0x5e00b843a8033 0x10ea420c8cd0875 0x4c21d400d801a 0x10ee47488408027)) (q (w 0x15c23efc8e90fbd 0x5fc3f04571831e 0x1f8e47387e28fc3 0xfda1f3c8cb07cd) (w 0x22e43f243f7831e 0x1fae46e87ea8fcb 0x1fda3f8c8d10fe1 0x23b440d47f7918a))))) (q (q (q (q (w 0x207e478881e9037 0x2092411c8d51045 0x238441348259182 0x20a646c8828904f) (w 0x20ea41cc8bd1071 0x21d400c483b90ae 0x21063948ab68033 0x291242bcab105cd)) (q (w 0x1acc594485f8e52 0x4c00683f490eb 0x12444e9861b1103 0x31c05e87f6918b) (w 0x1ba42f885929193 0x127425084dd0ce6 0x29541dc48cd8d1e 0x24560cc858091f7))) (q (q (w 0x24b60cc8a310585 0x17fc462852f1101 0x2774248848f0bd2 0x220634584f7093e) (w 0x2316396837914ad 0x250e195832d1121 0x25662e985cf12f9 0xb4456c802b036d)) (q (w 0x28f43fe892c92bb 0x2f41f8492d8d0e 0x2d416e4961818e 0x1ac42dc496586e2) (w 0xb724b6c1d512d3 0x2cc4427896f8f72 0x1a6405a82a9070a 0x17f41b149738e4a)))) (q (q (q (w 0xb34168858d0566 0x176c0d5869116b2 0x17ec23f863892ef 0x149429780129463) (w 0x295e12886f6948b 0xb3a558c38513c1 0x19c43688ad906c6 0x1ae451582c4956f)) (q (w 0xad41684b298552 0x290c5164b6b8356 0x2eae52983b49753 0x1ae25d6c32b11f5) (w 0x1cb41bc8bab9756 0x176430a863a975f 0x1c6c13a83a49763 0x24fa5d9c6c91532))) (q (q (w 0x26fa5dac37906e2 0x6a41684a5594aa 0x261c2e689aa976f 0x22ac2e688a49773) (w 0x24d42e6892e9777 0x1ccc39689bc977b 0x2ade32e8ab6977f 0x2f06196833310f1)) (q (w 0x2f0e33e867f1351 0x14bc5e2c4790abd 0x2f2624883f0978f 0x24ba5e5c49d1426) (w 0x24725e6c8a506e2 0x24725e7c67f0d02 0x26125e8c9170b9a 0x4b25e9c9a90b9a)))))))) (q (q (q (q (q (q (q (w 0x4b403e812901e2 0x3c60ea85b480fb 0x128a5eac39507c5 0x2b425a4bd787f2) (w 0x15f432986e097b3 0x2f6e34187fd13a2 0xb525eec6c90e35 0xa3c11a42d58d1a)) (q (w 0x1434361428f8532 0x14360e18b7e8533 0x1b0e0c1818103dd 0x2f7e24a80cf0149) (w 0x20ca5f0c2af05b9 0x1aac5ee4be38f1e 0x15ec2f88a1097cb 0xfa41f7896312ea))) (q (q (w 0x2fa60c882d297cf 0x168a5f5c033080d 0x2fbe2b68bed8386 0x2fc61c285150e1d) (w 0x1fda424c68d1091 0x2fce0068013002e 0xb7a5fac65505b5 0x4c40f4bf78382)) (q (w 0x2f725fcc9bb001a 0xe5c1f04bfb8e7a 0x2ffe1bf870a97fb 0x6040c3857d11b5) (w 0x300e06b881e9803 0x1fcc3dc89e913b5 0x1b8c4da47f38ff2 0x101a3fcc5e10bce)))) (q (q (q (w 0x128c228c4510062 0x12c24edc6930242 0x1b043724c058a7a 0x30263558720980f) (w 0x1c22605c6af095d 0x2842606c25704b6 0xe2c3008c0f8e7a 0x9545fa8c0c9823)) (q (w 0x1d045fe4bf584ae 0xa243ac87a097fb 0x160601285808513 0x1e861ff875d0fa1) (w 0x1f4615882f3059d 0x15f2609c7391531 0x1ce45f24c158bca 0x306632b85a2982f))) (q (q (w 0x7c260dc25705b5 0x301a60ec1830302 0x5945fe4c078646 0x307e01d85a282cb) (w 0x308612d825516fd 0x1f42611c8011065 0x307a3e8c68d069e 0xd9c16d4c1f8072)) (q (w 0x309e30a8640984b 0x4aa614c56d0af5 0x66c2c0412b81e6 0x179c2f187068b03) (w 0x30b632b857a9857 0x2e2a617c6150e39 0x178460a4b8b8d2e 0x17d411d86e2982b))))) (q (q (q (q (w 0xdb61b683b49863 0x15d636d85751041 0xfc236dcad30dc5 0xdac1da4ad38066) (w 0x9640954c338646 0x17d45508c308257 0x30c601181f084b3 0x2dfa61ac6150e41)) (q (w 0x1ce437b4c378d2e 0x30ee3468c398d92 0x2b4a5f1cbe303e9 0x142c2584ad38312) (w 0x2fce4a88bf2987b 0x2b461ec4091879 0x1cdc3988952987f 0x310e1ba83b69883))) (q (q (w 0x1422622c6c50e11 0x20ca623c4a1089a 0x18045084c499016 0xd6634683591897) (w 0xdb240ec81d0c21 0x9fc3cd436d8646 0x76c2da4c4d84f6 0x1ce41ac4c4f8c32)) (q (w 0x34009882286b3 0x7ca628c991002e 0x1c82629c3b7151e 0x1f241da4c558cda) (w 0x31663e383b498af 0x1c36387864d0e19 0x27a416e8655140d 0x1a94286470f939a)))) (q (q (q (w 0x1d041c58ba098b7 0xa441c58b8c98bb 0x1c2a5c6c7410536 0x116c2d14c5f93d2) (w 0x1a942b685c50a1a 0x1024258450d8386 0x101a631c0ad18c3 0x319624f84a1089a)) (q (w 0x2a345c44c678012 0x31a636686f4951b 0x2a7c635c6010de9 0x342034c6d846a) (w 0x127c250844d18df 0x1c5c33685b298e3 0x20363dc880c98e7 0x1cd42728333157d))) (q (q (w 0x2afe56583b48e6b 0x2fe2131c2630f11 0x1c22565c9bb002e 0x14fc4524bf98d42) (w 0x14f45f94c75930e 0xa4411a4c778a6e 0x1c5c4dd4c798536 0xb4263dc5eb0bde)) (q (w 0x106425a4c7d8ce2 0x32063528bec98ff 0x320e3e189cd05b9 0x1fca387c6a10e1d) (w 0x2acc21d47f38d42 0x2ace1fb83f3031a 0x15c2387c3730e1d 0x70c58045718bda)))))) (q (q (q (q (q (w 0x314e0e18c529603 0x12c4642c0ad05b1 0x322626686d4990f 0x1c1a645c49507e9) (w 0x186c5634c8d8d7a 0x1be0378120991f 0x32462ff850113c5 0x324e017867705a5)) (q (w 0x1c8264ac669093d 0x9f46214c97874a 0xfec2f9857a84fb 0x113c20343fb8d06) (w 0xdbc0e282da9887 0x71c16f4c998d4a 0x103c0e385a29937 0x327629a84ae881f))) (q (q (w 0x1b8a207c6a5081d 0x11a420e4c9f865a 0x106a2d5c5ab1943 0x328e0268467095a) (w 0x1da652c09b0209 0xa604780910052 0x4ec09c8273010d 0x212a653c4330a4e)) (q (w 0x2c9c1c54ca98fb2 0x1ab456f4cab8e86 0x32be28585c2995b 0x1bca526c5551499) (w 0x13dc24e4cb18e8a 0x1a242fc86f29967 0x2c6658c8b24996b 0x2da265bc73f0ac5)))) (q (q (q (w 0x32c0724b698d62 0x1aa430a8b8c9973 0x32ee1888102971b 0x1072542c31d1509) (w 0x12d42948cbd808a 0x3145074cbf8966 0x2d4e0218b52941f 0x39a660c02b15c5)) (q (w 0x12ca661c2ed0086 0x18bc6074cc58196 0x2b7c30e8b8f07ba 0x331e0ec82e68c5f) (w 0x270435e87611095 0x1be23b0c4e50672 0x16c40f24cc98c02 0x2b7a665c04f04e2))) (q (q (w 0x1d1c58c4ccd8e7a 0x334602f80ea999f 0x12d209bc07f026d 0x1072669c0cb14be) (w 0x12d42598cd588ce 0x336605680e699af 0xf7a66dc9c11215 0x241266ecb270716)) (q (w 0x39a66fc8fd0b8e 0x3240734b499692 0x39402080ea99c3 0x3ac1ea82cc99c7) (w 0x1642672c02d0066 0x2b640db4ce796b2 0x1a4c1674ce985a2 0x17f40d7858c99d7))))) (q (q (q (q (w 0x33be2b7858c99db 0x12d25bdc27516f5 0xe443174cf1891a 0x2e4c5a2462f8d5a) (w 0x7925a2c1db0c46 0xa441ee4b938096 0x33d627b86f899e7 0x33c209ec13d0e11)) (q (w 0x61416d4cf781ae 0x1af44b84cf98306 0x27344154cfb92ea 0x2a363948a8c99fb) (w 0x2b4a67fc06301d5 0x340616682cf056a 0x255a681c61d0e39 0x1d2c2b14d05897e))) (q (q (w 0x34144af8d0782f2 0x127a684c4cf09aa 0x34362598d0b8cb6 0x343e24f868b12e1) (w 0x15ea688c4cf09ae 0x133c4eb4c239846 0x308e61186b89a27 0x345626784d7093d)) (q (w 0xb744ad80ad0965 0x2a2a68bc37112ca 0x25d435e83731042 0x15842af81430e7e) (w 0xcb415483ef07da 0x22843dc8d169517 0x256c35c8a0f106e 0x258c4ab84bd0b9a)))) (q (q (q (w 0x1ccc33e869b0d1e 0x135426b82a90cb6 0x34244a08d111256 0x34461998a549a13) (w 0x345468486931225 0x3466682895e9a13 0x1aa461a4d099a12 0x1ce46818c6c986b)) (q (w 0x346e364896b1196 0x258c68ec5cf0afd 0xc040c881b111f2 0x40c18c82cf05a6) (w 0xc661f783e907ce 0x347e18081ab0599 0x279a5abc6a916ad 0x208455d4d21891a))) (q (q (w 0xfbc1f682a9065a 0x1af429589749577 0x20b43dc87d91a2e 0x255c2e686b9106e) (w 0x25c44b188a10e66 0x1a2c34782a9141e 0x127c489865b0cf6 0xfbc1f6848d1426)) (q (w 0x14a45844d238d36 0x3403889d89613 0x1c64b583e701fe 0x34960b7816301fd) (w 0x255a693c4790ac1 0x34ae4ad8d29897a 0x5c0384d239a46 0x25046918d1880e3))))))) (q (q (q (q (q (q (w 0x11fc0384d239256 0x158c2b48bc70a66 0x7dc2da407192d6 0x34be297871c9a5b) (w 0x5c18a8d318c36 0x25c2699c0ff0202 0x34de3998d3589ee 0x34e600b800d07cd)) (q (w 0x25ac2248d3b88f2 0x13d427c8d329a7b 0x34ce4b5873f14d2 0x2aa4047822300ed) (w 0x2404d80170102 0x1dc65d831880ef 0xecc4e082790a16 0x1a4c3e489e90ffe))) (q (q (w 0x20f442188a110ba 0x51c0a78913108a 0x2a3455d86e50286 0x21fc33e86bd0666) (w 0x13dc27a84f912e2 0x1a6c69b84dd12d6 0x34f4699897506e6 0x25046848d191a46)) (q (w 0x19f469a40779256 0x2aee3448b508633 0x40a5a8c69116d5 0x2e9a5b5c311069a) (w 0x32ee1678d010cee 0x2dae17f869316d6 0xc44080816101c9 0x26c05082cf138e)))) (q (q (q (w 0x28634982ff16d6 0x26c07281791a31 0x2dae0b680e4938f 0x348e0b6816101fd) (w 0x3fc27c84bf12bd 0x256c07280c512ae 0x1dc4e38d231a52 0x1abc25a49c79a12)) (q (w 0xfa40cc8d1c9a67 0x255a68ec68107de 0x1ae269ac8f90ba6 0x1c943ec8d37905a) (w 0x25c44ba8d3d8d7a 0x12fc4af84f71702 0x10141f389570136 0xfbc1f6868f0942))) (q (q (w 0x244c34082a90d36 0x346204dc48d0142 0x1ae436c897109ee 0x1d8c410882d0586) (w 0x347440187fb0ffa 0x34d404d89630332 0xaa434d83ef07da 0x342405089130d02)) (q (w 0x271c18188f91256 0x33ea04dcd2b00ee 0x127c683868b0a56 0x12fc4ad895f091a) (w 0xaa43ec8957097a 0xfbc1f680a11226 0x2fb236cc82d0d36 0x24aa1f5c3ef07d6))))) (q (q (q (q (w 0x26c03b8d090db2 0x258c2e689568db3 0x26c246849f0d1e 0x257c0388974938f) (w 0x1ae439187310e4a 0x127c3458971138e 0x24ac34d8d09091a 0x343a038c6d90136)) (q (w 0x28c4e386b90e62 0x1c40bc8d2312be 0x1dc495869b1a12 0x34ea038c6d90136) (w 0x1c4695409b88fe 0x1a04050891280e3 0x1c6684807700e2 0x1de30d85410e39))) (q (q (w 0x28634585050df5 0x1a2436483530de9 0x1a2c53c40a38c0e 0x271e58588028db3) (w 0x12d2585c7631005 0x3925f6c4b308ce 0x120c2b44cfb82f2 0x12d423385449a0f)) (q (w 0x57c03280e09a13 0x127c22684a09a1f 0x311e623849e9a6b 0x272269dc2a10125) (w 0x172c1f54d3f8826 0xaa44894d418d4a 0x320c1da4d438fb2 0x351e14283b69a8b)))) (q (q (q (w 0x281a04dc96b0135 0x12726a4c6bd0e52 0x1342594d4b89ea 0x10542584d4d895e) (w 0xeda6a8c0d31a9f 0x4a6a9c371029a 0x12c25a4d5588c6 0x356623f85689aaf)) (q (w 0xb126adc15d0ac5 0x23326aec2a90d0a 0x8526afc2c30322 0xb126b0c05d0606) (w 0x13640814d638656 0x123451c4d658d9a 0x3942678d229acf 0x348e17f848d1426))) (q (q (w 0x1bdc1888d130205 0x1d1434584f71aca 0x34144af8071001e 0x158c2278d549a27) (w 0x19bc3a286f30ad2 0x1a2c68a849f1966 0x13fc038896b02de 0x344e682895f1a26)) (q (w 0x3fa6aac66f0ded 0x353207fc4d50a5a 0x20b26b2c6650cde 0x171c35c8a131a86) (w 0x25d44b386bd12ae 0x3246a689e50d5e 0x19f434d83ef07da 0x135c4b88d2b0e66)))))) (q (q (q (q (q (w 0x256a26bc4cf09aa 0xb126a1c0c9097a 0x13e424f4d698552 0x12c425a80ff0cb6) (w 0x11407140ff891a 0x349425e895b01fe 0x135c4ab8d43001e 0x34144af892b00e2)) (q (w 0x3fc4ad44d79a26 0x3c0228041097a 0x19644058d409a4b 0xaa44b388f90d7a) (w 0x244c20c830312ea 0x348c07f80e91702 0x12f44ad80c9091a 0x1a6c00783ef07da))) (q (q (w 0x3fe33e8d2502f2 0x255a32cc4d514d9 0x25c426b894101fe 0x1c4682895f1a26) (w 0xa7c32140719256 0x284c2468d2a81ff 0x26e009809a89af 0x292536c48d1425)) (q (w 0x344e05f82b5092a 0x34e2691c491093d 0x9b41f14d258026 0x31a269cc28d041e) (w 0x25ac04d4c698bf2 0x3506224809b88f2 0x34aa692c96b1a49 0x350e2758d251672)))) (q (q (q (w 0x5e43a584d709ea 0x35b6135863e9ad7 0x2a7c1a3861b1a36 0x1a342768be71a4a) (w 0x1ccc396897112ea 0x20ac2bd86b90be2 0x232c40388050ffa 0xc641f783e912d6)) (q (w 0x15742aa855b12c6 0x349420984ae87d3 0x256c275848d0d5e 0xfac4b38957097a) (w 0x173c34d855507d2 0x21fa1f4c96311f2 0x2744372833309f2 0x25c44ba882d0d7a))) (q (q (w 0x1c8c3a2873f0d72 0x137434d83e91a86 0x258c47c85cf0632 0x24ac6b5894109ea) (w 0x18c20343e989ae 0xc045ae84f501d6 0xfae4ab84bd12b6 0x3442403c3731519)) (q (w 0x21fc45089710e66 0x5bc0b184f71282 0xfac4ab85cd02f2 0x24ac34d896307d2) (w 0x353a18cc4d70632 0xfae29483e98192 0x344c692840507ce 0x256c27584f516ba))))) (q (q (q (q (w 0x135c18c8957097a 0x14a4692431980e2 0xdcc1d944d78a46 0x149436784da97cf) (w 0x118c232871c9a23 0x350e2478d109a37 0x104c24685291815 0x171c25e896712b6)) (q (w 0x13d42758d2512ae 0xfbc1f68d3c9817 0x25043998a549a7b 0x159c53481791142) (w 0x34f44ba873f0a5e 0x349443f83391816 0x13ac27c84f512e2 0x1a04154869b09ee))) (q (q (w 0x302c2758d409817 0x123468584ae9817 0x11844ab84bd12b6 0x1abc68b4d0b88c6) (w 0x1f0c2e389cd12ce 0x228419589bf14aa 0x5e40b1887f1282 0x157c2b0872302de)) (q (w 0x12f44ad848d0a52 0x342c34082a90d36 0x259e48989571816 0x1af43928ca91385) (w 0x32a634d83ef07da 0x25d465486d912e1 0x1234296852b1142 0xaa42858d2912b6)))) (q (q (q (w 0x24ac18c89130d02 0x126c33786f29143 0x112e34584470896 0x112c692848f14c1) (w 0x11fc6a1809a8897 0x112c4b88d3d12ea 0x26e39186b70abe 0x123c26d865d093d)) (q (w 0x157c3a589408897 0x1a0434d847f1516 0x228404d844b1a4a 0xaa43408c0b12ce) (w 0x24ac34d83191226 0x100424e407180e2 0xc662468a788137 0x25c43458d2912b6))) (q (q (w 0x5e42b3407180e2 0x22861b982dc8897 0xb0a495c4931a99 0x2b416e4967865a) (w 0x298630f863a92e3 0xed2545c1e90bb9 0xe144f74c0b82a2 0x1c60388d189953)) (q (w 0x342e02e806307cd 0x132c68bc41d095d 0x349669a85090866 0x2be2694c4930965) (w 0xbb269ec6b30196 0x75465f4d418572 0x342c15c849505da 0x342e03880cb0d66))))))))) (q (q (q (q (q (q (q (q (w 0xb22661c0c71985 0x1acc1784d438e8a 0x17e439c86f29a9f 0xb9a6b5c6890d92) (w 0x12345c04d6f8722 0x12cc6a584d69ae3 0x256c35980cb091a 0x257c0388957097a)) (q (w 0x1a2c24d4d059a0a 0x1cec4f14d7389ee 0x7541764d7589ee 0x35e634982d09aef) (w 0x19a6bdc02d01cd 0x39c07281771a16 0x1c468280cb1af6 0x10c0228cd29a17))) (q (q (w 0x342c0738cd38d66 0x342e69580710196 0x258c41687fd1a39 0x1a5439684010d72) (w 0x2e04259897509ae 0x256c359849509af 0xf9c4ab84bd0ba6 0x2504682802d01be)) (q (w 0x1a0417e88f905f6 0x1c468582f71226 0x1cb41428bac87cf 0x25d442e887f0d2a) (w 0x2e040a1817702de 0x256c065848d01c6 0xbec4a084bd0ba6 0x244c34082fd11f2)))) (q (q (q (w 0xf9c0388d0b05ee 0x123426b43e792ae 0x12f42e9895b0d66 0x1a041f380c712ae) (w 0xbf44a0891311f2 0x1c468582fb05ee 0x15121f3cd191a0a 0x1acc57c44d7885a)) (q (w 0x334c0ba806690bb 0x21fe6bd80e701ca 0x2506158869105a1 0x258e34881ab05a1) (w 0x25d6399833311f5 0x2502682c52b0e2d 0xed2685c2f50356 0x11e46474d19865a))) (q (q (w 0x18ea647c73f0852 0x2e5e2fc8abb172e 0x12c425984191915 0xa2c5104c8b8d5e) (w 0x347635882e89443 0x106a695c6a90b65 0x35f62da85b70d5e 0x35fe22184c3084d)) (q (w 0x25b26c0c0330365 0x5344294d838ade 0x191416e4d8582a6 0x290c65646458c96) (w 0x9441868234995b 0x35fa6c3c6f70de6 0xb1437180230eba 0x32723aec2c30dca))))) (q (q (q (q (w 0x2a02249c6ab0926 0x360a540c6bd0672 0x2fdc0d04c9d8bae 0x1e5c3ad877d016e) (w 0x8fc3744bf78f36 0x274451e83370586 0x88c11683609aff 0x6040c2896686c3)) (q (w 0x1a622280689b07 0x235a222c6851b05 0x32c25a4d838e8a 0x362e25f88ce9b13) (w 0x230a43acb3d10e9 0x12f44674b3d975e 0x2eda6c7c8d31b1b 0x51c5d54bb78d26))) (q (q (w 0x31c1764d918666 0x31242d04d9383a6 0x17c46004c498d72 0x365e0a383b49b2b) (w 0x3666477852b11ad 0x24624181770121 0x284c259855501c9 0x235c17b80cb091a)) (q (w 0x363c35988cf097e 0x5c00687e09b37 0x5e416a4a45948a 0x233a16ac2ff0e92) (w 0x367e45b8d9d8ba6 0x2f7218cc68d0631 0xd9c6d0c6ab0a56 0x60c5448cf911de)))) (q (q (q (w 0x1bca6d1c69b030a 0x19dc1684da589ee 0x36a667e86b89b4f 0x3926d5c3191b1d) (w 0x17344674dad82c6 0x4c00b87e09b5f 0x362c46b4db1801a 0x2b7a6d5cdab1b67)) (q (w 0x1f826dac6150d52 0x2a226dbc0c9017e 0x2d8a6dcc1850306 0x168c05688ef0812) (w 0x273440282df1512 0x36ee0c381850306 0x239429b853d1b61 0x36fe0bc83e29b7b))) (q (q (w 0x182c30a85a711bd 0x343e1808d0e8b4f 0x1a6c35c8dbb1055 0x36ac47587330cfa) (w 0x36344698d9b117e 0x37062e388ce9b77 0x36ee46f8db31b76 0x1abc6e1c48d141d)) (q (w 0x36344698dbb1b8b 0x13e45094dbb9b66 0x236c4bb8dc7891a 0x233c6cf85cd0602) (w 0x33e44e6882b0d72 0x36cc6dd889506e2 0xeb43998d8d11a6 0x19f46cd88bf0d36)))))) (q (q (q (q (q (w 0x1f826ddcdab11d6 0x39407580bf00c6 0xbfc6d98dc982f2 0x372e20c8dbb1186) (w 0x164070817510a9 0xb7c60e80ad00a6 0x6140c187b90f22 0x36ec46182ff0d36)) (q (w 0x30ba6e6cd9b117e 0x23bc0bc8cab0a56 0x12fc391872511ae 0x367c6e688370d72) (w 0x5fc4678dcb116e 0x366c45f869b11ca 0xbfc6d588eb0cfa 0x12ba6e5cdbb1186))) (q (q (w 0x1ae425f87251b32 0x36ac475867d0d36 0x36662e98d9b117e 0x20dc3dc8bd905bd) (w 0x1a6c0c281831b32 0x37225eccd9b117e 0x12fc25a88d70192 0x22dc6dd88c305fe)) (q (w 0x233c3578dcb17b2 0x35f25eccd8f091a 0x3926ccc5b708c2 0x12fc46b81791b6e) (w 0x230c5ae8405119e 0x230c17f8d8f1b76 0x2d5456a48cf9b76 0x5e4593ccdd164e)))) (q (q (q (w 0x1c9439888ef11ae 0x23940bf86b90e46 0x19f46cd88bf0d36 0x236c2e08dab11d6) (w 0xbfc5ec88df119e 0x184a5aacdbb1186 0x87c35e86bf1526 0x30042f988e3118e)) (q (w 0x23ac33e882d0ffa 0x168c2d0845b1b56 0x61c5aa882b100a 0x17046cd88bf0d36) (w 0x2f6446f88cf11b6 0x121c5d3421f8306 0x15fc1fc821f0fb2 0x17045aa882d0ffa))) (q (q (w 0x2f6446f88cf11b6 0x36ac475869b0cfa 0x6040c28d9b117e 0x11a420d421f830e) (w 0x111445d445b8b6a 0x2b40724445843e 0x18c0d28216890f 0x73451087e1046a)) (q (w 0xb9c15c82b703a6 0xe44472817f145a 0x20dc3b182c28c27 0xb0c3d386c2918f) (w 0xf7c1f1831d04f2 0x87c45d8181030a 0x233e30e8b8e8f4f 0x23bc3648b971576))))) (q (q (q (q (w 0x236e472817f0e56 0x1a2c27b8d5514f1 0xbec31788ee91c7 0x5fc39b88c30e56) (w 0x118c2b4462f91ca 0x2d5618e88e294f3 0x2e5e39683790769 0x17fc29288e51489)) (q (w 0x290c6568bdd08da 0x1ab450189e304a2 0x13dc34588e502fe 0x29163588b949407) (w 0x18c06d8d410fc1 0x1ac40ea82151ac2 0x10725ecc29f0bb2 0x36c2600c46703aa))) (q (q (w 0x1a6c16f4cdd91ca 0x60c05680cb117e 0x35066c688d3030a 0x280e45f8a0311dd) (w 0x1a0435c869b0d2a 0xb0a6aac21f1176 0x1a040c08d8f96aa 0x366e0c2821f1176)) (q (w 0x18ec32184650c51 0xe341c382350c02 0x2e3a314c8e502fe 0x18a41ee82e7039a) (w 0x23940bf829f0c26 0x14c073461385f6 0x1ae441b8791183a 0x1a5c30988b70b92)))) (q (q (q (w 0x87c45d868111be 0x2c640bc88d70c5e 0x1a2c472817f05f6 0x123443f84a08c27) (w 0x2f6417d8d8d11a6 0x5fc17d8b190c26 0x2252309c68b11ca 0x1e9c4778161070a)) (q (w 0x22ec34083671b6a 0x14c0f84629843e 0x2a8c3da80e70f1e 0x22ec0c081830c52) (w 0x36d2314c69b043e 0x1cac07188ef0786 0x7c435c88d700a6 0x28f43c7882b1b36))) (q (q (w 0x60c3d887b5139a 0x87c45d86810302 0x1ae439588d68787 0x1e3c51e88331b36) (w 0x38c0298c1d0f16 0x23bc1c2889502c2 0xf0c67c83671b6a 0x1a6c10f88bb0d02)) (q (w 0x184c45f8d9d0c52 0x12d423380168787 0x34d427887e11916 0x174031848d093e) (w 0xf0c45b830301ce 0x234c472817f0d5e 0x36ca1e1c68b1b1a 0x18a618180e502f2))))))) (q (q (q (q (q (q (w 0x2e3c66e85ff181d 0x2f9430e861b0a6a 0x234c472817f15be 0x1c0c35c47a79b1a) (w 0x201441985a11633 0x14c60e87890f1e 0xe1444a816101c6 0x22ec34081870306)) (q (w 0x2f662e4869b043e 0x2f6447786ab0f4d 0x2f666c688d306ce 0x182c46d8d950c75) (w 0x168435c88d704f2 0x202c4158d9b0d86 0x273451e87fd0f1e 0x2f6455187b10f6a))) (q (q (w 0x237c31488b70b92 0x184c45f869b0786 0x22ec34081870306 0x21ca1e1c68b043e) (w 0xb0c19586139ace 0x2a8c3d88a3d0c53 0x6040c281830d36 0x22ec3408d8d11a6)) (q (w 0x61431446c3843e 0x1a046c688d30302 0x302a314c21f1176 0x123451c88730656) (w 0x3634469821f1176 0x22542418b3691b7 0x50c0a7814710aa 0x87c45d832b076a)))) (q (q (q (w 0x235c3098d8d11a6 0x18a451e87c511b6 0xf0c4618d8d11a6 0x361c2248cdc8c53) (w 0x14d412383a10a76 0x18546da8cad0e2e 0x1a5c47788df0d92 0x1acc472817f0d2a)) (q (w 0x169a42acd8d11a6 0x1e942048717100a 0x1b246cd8b630a56 0x1cb431788ef11ae) (w 0x22fc35988550c52 0x234c0c381830d86 0xf0c461868b1b1a 0x23bc6d088d68b4f))) (q (q (w 0x3634469872d0e6e 0x17fc28086f28c53 0x1b2429d853519ba 0x1d42317cd8d11a6) (w 0x21cc51e827902a2 0x112428382c30c86 0x61437a86f3063a 0x87c45d86810302)) (q (w 0x91415246c38bfe 0x112424082690df2 0x13c6658aab1626 0x12d417582f105fa) (w 0x1b0c336866f0ce2 0x36f435988d70bfe 0xdcc44a88bf0a5a 0x239431788ef06f2))))) (q (q (q (q (w 0x18a43458d8d11a6 0xf0c46185a706ce 0xdcc42e88be8c53 0xd9c3148c1711de) (w 0x234c1e188c30b4e 0x28f46c743c39b1a 0x87c45d86810302 0x1e9a2d3cdb3030a)) (q (w 0x230c47786ab1822 0x23940bf87370e56 0x1ec2314cd8d11a6 0xf0e1e18d410b4e) (w 0x169e2ff847f0c85 0x18be6c68d3d11a5 0x2a8c477836717c9 0x1ae441b87b91b72))) (q (q (w 0x363446981830e6e 0x22ec1e185bf0d02 0x1bd2361c69b043e 0xc743378abb1b2a) (w 0x3504161868b0966 0x20b43dc87630ffa 0x234c0c08185106e 0x87c45d86811b1a)) (q (w 0x18a23a8c3c30b7e 0x23bc3458c5d06a6 0x5fc3a886b90e56 0x87c45d868111ca) (w 0x168a314c3c30b7e 0x1ee44028d4118c2 0x1cac35c88371056 0x1aac35788ef11be)))) (q (q (q (w 0x1a6c36188c30c52 0x61c0c1862f117e 0x22ec3408d8d11a6 0x235c1e185bf043e) (w 0x18be24185668c53 0x13b466e46c382ee 0x18a42b18b3909f6 0x280a3a8cd8d11a6)) (q (w 0x20b46aa8da30e5a 0x234c3d28a3d139a 0x230c1e185bf1b1a 0xb0c314875102f2) (w 0x5bc46188730656 0x614314875102f2 0x87c45d86810302 0x1d4624686d88c53))) (q (q (w 0x1a54477852b1b65 0x1e9e3148d8d11a6 0x50c0bc831d1679 0x17fc23f85690df2) (w 0x23bc66e889509f6 0x14ac294852d0a46 0x18a43d38d8b11ae 0x234c47583c30b7e)) (q (w 0x87c45d86811b1a 0x1a5c6e086b88787 0x87c45d87330d02 0xf0c2228a3d105a) (w 0x204c6d785f68c53 0x208422184c50916 0x1af45c486b90dc6 0x61c00181850d2a)))))) (q (q (q (q (q (w 0x1ccc3408d8d0436 0x1e9410f88bb065a 0x1d8c4228a3d105a 0x2e02001c3c3088a) (w 0x14ac30a89d31a82 0x18a446f800311de 0x1e944e68d8d11a6 0x362c46b83c3088a)) (q (w 0x61e34784508007 0x86e24f8121093a 0xf0e27a84eb19b9 0x15a4291847f19b9) (w 0x36344698b390ac6 0x36344698b390786 0x235c0bc8d8b11ae 0xe00188c31b16))) (q (q (w 0x23aa1e1c31d0435 0x36ca228c8c3088a 0x127a314c0030e96 0x204e27c87a78d1e) (w 0x360a1e5c3cb05cd 0x1f0c22288eb11b6 0x1ec44e68379147a 0x234c0628d41112a)) (q (w 0x215600187231b1a 0x1114195861311d5 0x6040c287a50586 0x22ec3408d8d11a6) (w 0x60631488c3043e 0xae42598c0105d9 0x18c3f08495163e 0x1acc17e80e719a6)))) (q (q (q (w 0x6044e68a89117e 0x234c0c2818310aa 0x60631488c31b1a 0x11166c6848d11a5) (w 0x74c215806301cd 0x28b41738cdd0572 0x279438885350a76 0x5fc22280cb05fa)) (q (w 0x23bc0018d8d11a6 0x1d0c228417f8302 0x1e92222c0030e76 0x2e0422280ad0eca) (w 0x22fc34d848d1b66 0x60c0c088ef02fe 0x5fe6c688d3030a 0x1ee46a041819b3e))) (q (q (w 0x1c8c34086b9106e 0x114610f88bb0006 0x234c259855901c5 0x1e4460e80531b1a) (w 0xc39186b9106e 0x22ec340817f116e 0x5fe0c08451043e 0x22fc544874b1185)) (q (w 0x1114477817f0d66 0x1ae441b87b90ec6 0x234c0c281830302 0xc39186811b1a) (w 0x234c246821f1176 0x1cfc477417f9b1a 0x36cc001817f0d2a 0x28e39e80a28007))))) (q (q (q (q (w 0x2f1a0bfc7391b69 0x17045c541818e7e 0x6162e08c368307 0x31a20b2c2a302c9) (w 0x1acc67b421f8d12 0x11461808962888b 0x2fc22acc4f113ad 0x1a9c4b246138d42)) (q (w 0x1c4634389148c53 0x319a3b2c6c9156d 0x1ca41b647e18d26 0x9f60a5827c86db) (w 0x2a0242ac435191d 0xbcc599485d8d0a 0x21ce39f888085e7 0x1cd2440c69b1651))) (q (q (w 0x1a845fa473582a2 0x22de32d8a1e912b 0x2d1245dc741164d 0x1a045d648bf8d62) (w 0x234e34a8bae9187 0x231246bc69b14a9 0x1a3463648c58d2a 0x1b6e34186da91b7)) (q (w 0x15d212cc23904b1 0x1c9c3b045758dba 0x153e397854e8dbb 0x16ea3b0c2fb10fd) (w 0x11422dbc5b70cce 0x171462d4451856a 0x1f8624887e08b77 0x220242ec72710b9)))) (q (q (q (w 0xbfc672487f8d02 0xe861d088be9103 0x1b7212cc68304b1 0x32c3b046dd8d0a) (w 0x17242e789a28ec3 0x664343857e917f 0x2d2c66f48df8ada 0x25c60f87ac91cb)) (q (w 0xb1c16182570612 0x1d8c55182df03de 0x1a9415487b90f22 0xb0a184c0030386) (w 0x1d8c18481ef0476 0xc260e182a90f22 0x3084132826303dd 0x16ec0e186a50b8a))) (q (q (w 0x307c04b875a84c7 0xb1c2bf82df004a 0x1e2451e87fd139a 0x1c415486870f16) (w 0x664352856d05ae 0x99600181c30b8a 0x1d8c184801d058d 0xc2616b80710552)) (q (w 0x7c210844107fd 0xc24401857f0afa 0x1e6c3e7826503e2 0x70c2e285a30d0e) (w 0xaa4131856d0d4a 0xc2dd85e30332 0x1b1c24487dc84c7 0x1f6c3e583fe84cb)))))))) (q (q (q (q (q (q (q (w 0x9943d043ff8882 0x110411e826307fe 0x200c2bf857d0842 0xb5c03886870612) (w 0x7bc2dd85e30a1a 0x17142d181f1006e 0xc2b686a50386 0x9960cf82c6806f)) (q (w 0x15fa1ffc73b1531 0x1a1c16384219616 0x122654e85a08883 0x101a12bc25b04ae) (w 0x1b1e69a80330b0e 0xac4ae805d07e9 0x19e23d0c1890cee 0x1b0a3d6c6c90d5a))) (q (q (w 0xc0416747cb8a56 0x32405f881e8f9f 0x23ae2e7890c8fbb 0x33a2477c0bf01c9) (w 0x5e407549158d26 0x2b540e88d2492bb 0xf4421c8b83041a 0x127c0738c4702c2)) (q (w 0x1c005869301d6 0xd3c158866b00c6 0x19dc0d482cd069a 0x128a4b1c2ff176e) (w 0x10ac21b83f10a12 0x275e20384a292cb 0x144628a85111329 0x1444453850f1169)))) (q (q (q (w 0x1a5434d893e8a1f 0x1a4c3d089648a23 0x1a6c49847a18312 0x73c1064a038d32) (w 0x28b622887e0943f 0x262452ac4bd12f5 0x17407380c91503 0x258c516882905fe)) (q (w 0x8546b087a0945b 0xd341a7896305fe 0x80c07547a18356 0x1f843d04a9d87a2) (w 0x1e8617f8a9d0356 0x9c611a82711599 0x1745108a1f0469 0xad462389650872))) (q (q (w 0xcfc1a6818d0cee 0xb34168834b069e 0x287e4b182ff0d26 0x9c24b2c3f512c9) (w 0x25942488c470872 0x1a4c1a7833f07aa 0x68c0d5818912c6 0x3ac58a81fb03ee)) (q (w 0x287c0fc80e70096 0x2d7438f41fb85fe 0x12c0fd82cf1a02 0x7e407580e702c2) (w 0x7e650f82ff0d26 0x1a4c167867718c9 0x287c0d5896305fe 0x9c625f897883f7))))) (q (q (q (q (w 0x28b40648a218976 0x7ec3d0820701ce 0x7e617f8a1f03f2 0xd340fc87e112c9) (w 0x6240d581fb069e 0x7e63498963143e 0x198c32d82fd1aed 0xcb4342854e83f7)) (q (w 0x5c41d454f8552 0x1e864358013001a 0x1bea4b1ca790ac5 0xe8c041496589fe) (w 0xaa464183b28107 0x2e250fc3730d42 0x28b616e82db0072 0x12c253ccb510fc1))) (q (q (w 0x1ae254ec041008a 0x1a544e189f793ee 0x14b40678c8a9557 0x3b255bc0150012) (w 0xc59540ed8006 0x1d3e001874e9617 0x1d4a002c0030009 0xc3aa47538006)) (q (w 0x1d6e001875a8eab 0x1f23cdc0030f35 0xc3ce407d8006 0x1e5e00187968f3b) (w 0x1e4a3acc0030eb1 0xc11047938006 0x28960018a248443 0xa22593c0031899)))) (q (q (q (w 0xc3ae42898006 0xe0018bf68ebb 0x2b722a1c4cb0a85 0x359c4454add8ca2) (w 0x2b740a68ac29653 0x1cbc28a870b0c8e 0x1e1c0e54b2b86f2 0x9842cc87878eb6)) (q (w 0x1c3c55280970166 0x2cce4e685150e5e 0x2cf625f82fd125d 0x39c072806502f9) (w 0x15245108d670196 0x2cf44c284bf125e 0xf9c35c84bf1666 0x27043868123075a))) (q (q (w 0x7a428a870b0c8e 0x1f1c52887c30046 0x5341bc8b2b076a 0x1ea41614b3d8e5e) (w 0x2b743858647167a 0x316439783790a2a 0x1ea61bc872f029a 0x119c59ec4cb0a89)) (q (w 0x2d4624f84b5168b 0x1acc246868b15f2 0x2ccc47f88f50196 0x1bfc48586b90976) (w 0xf9c39785490246 0x12cc5a2849e9667 0x123425a86b3091a 0x32c34589790d66)))))) (q (q (q (q (q (w 0x24bc25f854912f2 0x7b45518985097e 0x2ccc35c84bb097e 0x270438681230dfe) (w 0x1cbc28a870b0c8e 0x29443e189cd06f2 0x28f416180230f8e 0x5343d483b50f8a)) (q (w 0x1454385864715ba 0x7b659583790e5e 0x34223d4c75b0f35 0x1f343ed4b2b89e2) (w 0x18443aa88188f9b 0x2cce3bd82ec9033 0x15bc0ea85d70b69 0x262c0cc88fe968b))) (q (q (w 0x7b634a81ec96c7 0x7b45c5cc57109d 0x7b60a6872f06f2 0x2eb612682430c79) (w 0x1dfe0d0875b0efd 0x1d543cd87710255 0x1e140e4412b8eb6 0x4c41441c98f2e)) (q (w 0x1dc64ce8017001a 0xed41dc8369164d 0x1acc06884b28f0b 0x6641634baf892a) (w 0x233e4678ccc858f 0x2ede10a802b041d 0x2f1e34a86971365 0x2df25ecc1790ad1)))) (q (q (q (w 0x2a740714b7d85ee 0x1fb42744be58192 0x107425844e98f3e 0x8c3bf479f9916) (w 0xd7a3bfc2c3058a 0x16e2116c223045a 0x1fb635781d70832 0x2dda5f8c25b0c21)) (q (w 0x286c4df4bf585ee 0x35da5fbc37105ba 0x1a4c2514c018d62 0x304614f8908981f) (w 0x1a2437a4c178b9e 0x314260ec5e90bde 0x2d1260fc9bb0a56 0x12fc4c14b458d62))) (q (q (w 0x10bc21a87711843 0x1a2c37a4c378872 0xeaa626c5e90bde 0x2b42598b810a5a) (w 0x1ae441b87b905ba 0x8bc49d82a90d36 0x196c34083670466 0x142c4e04c578cc2)) (q (w 0x1ae441589e91a7a 0x315c1c889bb0d2a 0x223a62bc68106ce 0x13e44e886e50672) (w 0x2c442b1884b09ba 0x26ec45885470d7a 0x10e421a8391071e 0x106a2a3c99106ce))))) (q (q (q (q (w 0x27c42de8c59808a 0xb7445881bd015a 0x20dc3dc89e11546 0x151c49d82a90d72) (w 0x196c62b89910d32 0xd9c2f684350bd6 0x121c16e49f18d02 0x1ae441b87b918af)) (q (w 0x151c49d8c5b8552 0x1a041b384a70d32 0x2745c083aa8a8f 0x8cc11782bd156e) (w 0xaf417280e4857b 0x3144357848d0cf2 0x10bc2f789f10a8e 0xafc2f68439086a))) (q (q (w 0xb9625e8982857b 0x31ec29585479322 0xaf439289bb0d52 0x26dc1e383c1186e) (w 0xaf61e483bb189a 0x16342c5829f1b01 0x16fc60b89a70d1e 0x17b42f48229057a)) (q (w 0x1ac407842bd857e 0xf2658888b081e3 0x7d24f8c5d50b69 0x338c65d4b118332) (w 0x8146964c178d26 0x16ca630c5ed0bd6 0x17ac633c5b5009e 0xf1c60b4c698bda)))) (q (q (q (w 0x248c636c3c10776 0x12cc62842bd857a 0x10d4217850b0a3a 0x32c1764c7b8872) (w 0x323e25e89909907 0x70c16e87af03e5 0x151a3d7c6a50552 0xf041e380e50196)) (q (w 0x172454187ae9977 0x32ec49d829f1212 0xd9c13c80e5015a 0xaf44d783c70782) (w 0x2a8a15ecc6d1246 0xa8c3ab43c78386 0x17a421a842f0bd6 0x1ebe2e48c108eaf))) (q (q (w 0x5e44778ce315a5 0x260c3ab84bd18a2 0x162c2178439086a 0x1d5e2f485ed0b1a) (w 0x10d421784bf0ee1 0xd3c37a48ef8872 0x19f434089b71246 0x1ae2541c5e90bde)) (q (w 0x1c9435e8a7f94fe 0xc7429589b71376 0xf7c2b384dd09ee 0x12f4628817917b2) (w 0x18dc4c188ef1506 0x10e421a82bd0eae 0x1d5e3d78697085e 0x162c2c68c171b01))))))) (q (q (q (q (q (q (w 0x1d5c31a83d307b6 0xf6e2f685e90452 0x12f43928c1f0acd 0x26743c788330d72) (w 0x260c02c84bf03ea 0x162c2c986370322 0x1e842f685e904f2 0x10bc21c84350546)) (q (w 0x1c9455547579506 0xbec45889bb1276 0x3144285852d0a56 0x10d421784bd0ace) (w 0x36042c647a18872 0x260c3d0863705fe 0x26dc3ab8c21133a 0xf5c1e68a83183a))) (q (q (w 0x17a411483db07b2 0x1ebc34b89090bda 0x70c174893a87af 0x1a3c1eb43db837a) (w 0x1aac2a343d7934e 0x17bc2f582bd0e32 0xe1416c47578e82 0x32c458893b0386)) (q (w 0x7ca3d0c0ad018a 0xac41ed47af8386 0x1ebc49d43db8d66 0x7cc0cc892307b6) (w 0x25721edc5c503ea 0x1a2c6d24a8380a6 0x1ae43918725136e 0x2a0c1ed878f1066)))) (q (q (q (w 0x17bc13c8c21133a 0x24242e282bd0bd2 0x31443ab89bb0d3a 0x19fc21784350872) (w 0x2c642dd43db87ae 0x27344028833078e 0x6640f787890f1e 0xbfc49d89230386)) (q (w 0x9e433f83db05f6 0x1a7448483d70b8a 0x98a1ebc7571376 0xf1c161837d0482) (w 0x273451e869d0552 0x1ff42be8789100a 0x17142b681990f16 0xba45c982ea84c7))) (q (q (w 0x16ee4e3857c87b7 0x7ba1ebc2e507ad 0x1acc33c475784c6 0xac42f685ef091a) (w 0xf5e14f83d68f13 0x1b824e3c6a90e31 0x2072370c6bd0e4a 0x284447481d8f3a)) (q (w 0x36042c540a1936e 0x1aa46664a838b1a 0x2e4e06280e49633 0x10d420d4c1182c2) (w 0x12fc6e1899c983f 0x106c636c6af1306 0x32ee1eb89af086a 0x159c0f086371b31))))) (q (q (q (q (w 0x12fc1f9899d00c6 0x39465180cb017e 0x17ac1e983d101d6 0x260c2f6822f11d2) (w 0xf4e1eb89af183e 0x32c0f086351af9 0x3ac07283df00c6 0x17b421a822f0bd6)) (q (w 0x332e1eb89af057a 0xfca666c17911dd 0xf4c0728ccb017e 0x307c4c18ccd11d2) (w 0x20dc056896e87a7 0x1c9455586b918f6 0x1a04154869b070a 0x24ec4dd89b70ba6))) (q (q (w 0x248c4e38c4d1212 0xf641e6830305f6 0x17bc24683d305fe 0x32ec45882bd0bd6) (w 0x26bc60f89830d5e 0x10642a342bd87ae 0xaf61eb89af057a 0x804065804b03c1)) (q (w 0x12342de85b3096a 0x17ac17289910d5e 0xf5c4d785ed045e 0x12c5974201857a) (w 0xaf617d8cb88097 0x19fc44781471189 0x1f2c4d384f91376 0x18d431b85d50ad2)))) (q (q (q (w 0x8bc11482a502ee 0x16fc100895104f2 0x123450788b10bb2 0x12f425f8991133a) (w 0x129c20d43cd9306 0x2fc07343d3886a 0x2f0c2e6897487af 0x2b8c36c89a7136e)) (q (w 0x5bc44783d707e6 0x260c0a184bf133a 0xf4c4c8848d01d6 0x7f40ea893b0d36) (w 0x9e447481ff18c2 0x31a42da820112a2 0x17b42f583cd0b66 0x270433e89f687a7))) (q (q (w 0x1d1434a8379136e 0x2e0431c89bb0e46 0x174c25f899d0906 0x34f44c188b10a16) (w 0x17ac2468c6d0196 0xa940f0841b0bd2 0x31a42d983d31212 0x17ac11483cd0b6a)) (q (w 0x25442f68435045e 0x1abc2a343cd8402 0x12455443cd879a 0x56408143d3809a) (w 0x13402483d30282 0x8cc1d38439001e 0x1cb45f34141845e 0x54c150886a8873)))))) (q (q (q (q (q (w 0x17bc34586f28f97 0x28542c6496f8bd2 0x17a4119822f134e 0x17ac07849758bda) (w 0x2b7416d40f18bda 0x20dc41587b913d2 0x26dc4b2888e942b 0x2cbe491832d0656)) (q (w 0x12ca5f3c48d1ae5 0x154c37a4a5f94be 0x270418e89b70df6 0x9e42f485ef0766) (w 0x154e285820112a2 0x8044a887cb1339 0x26dc19689228f97 0x223c4b287cf183f))) (q (q (w 0x1f2c150886b029e 0xdcc21c83b7063a 0x254413c85e90bde 0x1f24335865b0402) (w 0xcb405047cf906e 0x17a42f7831d0656 0x26ec29f87208143 0x17bc295872092cb)) (q (w 0x1a444ba4c4d8bd6 0x12a416c4975934e 0xdcc4b288b08953 0x17ac2f7836706e2) (w 0x10e435589ba92cb 0x8044a8827912ca 0x18c2038b5c92cb 0x10be1728991085e)))) (q (q (q (w 0x151c1eb8ce10fbd 0x10bc18082130352 0xb9a217c9750ae6 0x259449d80cb05fa) (w 0x254413c83b306ce 0x171c4c149658402 0x20dc3e4896498c3 0x1a5c0508c610d72)) (q (w 0x248c34083cd135e 0x151c1008951085e 0x17bc3558d04885f 0x260c64789658bd6) (w 0x1cdc4dd899d18d3 0x254421787230e5a 0x354173442f8402 0x283650683b298f7))) (q (q (w 0x1d5a647c66305d1 0x17140e181990d0e 0x70c60c8a888eaf 0x201441b87b90d3a) (w 0xde42e14c199056 0x34f4507850b1162 0x306265dc48d0d66 0x32ec49d87af0846)) (q (w 0x9e44c184bd1322 0x27a441b87910d7a 0x26dc33e86b91056 0xa9424186390e8a) (w 0x8bc11485eb0bd2 0x1a7448485c9133a 0x1cb421783cd135e 0x353a211c20112a2))))) (q (q (q (q (w 0x223c1b388c315a2 0x9e40a18159076e 0x2b4606a820112a2 0x18e2211cc210845) (w 0x17a42f584830e7e 0xa9421189bb11de 0x8041178229085e 0xccc44744239306)) (q (w 0x23be33f86b8885f 0x267463486350845 0x31ec49d4c699842 0xd9c1bc83731162) (w 0x30de2968c3698f7 0x8044a8872d0f9d 0x269a3e7cc691376 0x1f3c35c867f0bb6))) (q (q (w 0x108c2df8c3715f2 0x1cb41e689af0d3a 0x8044a88c691376 0x10d40a0841c8f9f) (w 0xa9416b8c69079a 0x12c411782010452 0x191c54d41418f9e 0x30de50a86b90c96)) (q (w 0x70c0a08ccb8a16 0x108c2df87cf1212 0x1cb41e689af0d3a 0x254463489bb06e6) (w 0x28520a0c0c50402 0x159c484850b0386 0x21ac31a86370542 0x2a5c0a1814b133a)))) (w 0x9e441b87c9076e 0xf344d7869d0846 0x31a44dd83730e5a 0x3e7c20112a2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,231980319633811849511895247523618401842687926962634756),(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,515044718053547161499015979150),(23,125355601207437),(27,59488956659663841706005026728650768388),(35,113260906135695),(37,101166278246535),(52,9887945740058838016004),(55,8117490733720645378193),(56,1491011),(58,108313439240333),(59,1153061706232479903),(62,3189150858733424164177580376726053472253952017),(65,77077212287142677800280218),(72,1013406682913554568),(77,15369732301),(80,129196978839605),(81,1148557008569901229),(118,389300641935207681905832873525591345864708),(120,1058473471284535465),(127,9445795942808658911401),(142,8117414157133750182035),(149,1753254225954763819422961832527388271059811970501207703556),(155,57430433512784046031290513),(158,108505815248920068880187454),(160,8670938085881294348343),(178,1148524020469325969),(191,140204712976574),(192,140202833838287),(193,1612345298226036774),(194,1612349146651205670),(195,16443285645),(208,10773348923201055662084),(217,810742502202318980),(218,1026919682631073957),(219,1026915284316102788),(220,1026919682362613892),(221,1026919682631049348),(228,262460819745340580137078677510),(229,10847144907794660253702),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(243,1035927981531652230),(246,4685909879624235917343),(252,123158255804585),(253,1103508914581086358),(256,15772164273),(269,990907379360202909),(271,1153060608197230779),(272,1806001728584532012),(278,864795044384989340),(291,1153052362061512877),(299,7261870196598804012843447135625254),(300,940942028977764200924332826669),(303,11437512780695877312527),(305,735374771010397199157640470569),(306,93091568209844249846513669),(307,128452426897000134244352014),(312,14362091606),(318,11806492703663698731025),(324,32038895664264827462058000),(327,8633945523490613641361),(332,115457138711701986202050622),(350,118210453495968),(352,1387141674136010772),(355,93091568209844249846685716),(356,1153060608197492924),(358,103366442524836),(362,1139534413736353954),(364,1396149973036613654),(368,11437512780696078565398),(370,1925207),(371,855785096552431766),(375,9076653869361651949718),(377,77379886400858108795830432),(388,4828598639107266825844091419660092787478790153),(389,130870721258093759498174490),(396,139103322169525),(397,9076897086833086128283),(416,8633945525139679756445),(427,8633927506343123763357),(428,140204712566957),(432,1135012671898681519),(438,11806488233050628382752),(452,8633945526239057166495),(453,9408893426020367302818),(460,42207978943119045691711682398576197782),(464,77380661335251488196714671),(481,990907377481130045),(483,93696104915640006664953897),(484,945857220235680547358844313662),(485,77680605182215324253298838),(486,15772475569),(489,5152281744856110891827563379024007),(491,118209849221256),(493,609136019573626447386241253544),(499,67),(500,122060220784775),(501,123709488226439),(504,887298196832829572),(505,896305396087570564),(506,950348591616016516),(507,124804368744580),(509,107599010100150317097787465),(511,9408979023553500029150),(515,125358017388676),(517,13208332683068834390054),(519,108202698242201285713911815),(520,12027664488512367419398),(525,117661570228358),(526,126457663250566),(528,93393799678285097522987044),(529,129208186970278),(531,15053020595190753755202),(533,923326993851793540),(535,1058431682728173629),(536,932334193106534532),(539,986377388634980484),(540,11806488200064943972400),(541,119860593524899),(544,257522057164172478927826354196),(546,118210789040263),(549,1153045214564843713),(552,125906229469331),(557,609136625549358436973200851078),(579,12349341719),(580,7261870196599025378302320429162534),(581,1801489334743490578),(585,140202431144134),(590,1802436),(594,16846323932),(596,93695256293359970259755046),(600,122060220711062),(603,9445872512251077689564),(619,9371954918370355814558),(628,262472305979671133941301526556),(631,9445746396066401747101),(646,13208332683068297371689),(647,1144031963700273247),(648,17047142519),(673,8265145769249180598430),(675,1925334),(679,38388006895667805359087654),(681,520004630724515211926729662997761792852030),(684,2072795),(696,15436906723),(698,8376944686985294753913264056713253),(704,881448370804924729784841445381),(711,1062977070777794724),(714,28318010464902690997973752619012672195767316824068),(723,9445872504003465158832),(725,131407277514886),(726,5192928283521324121560996096958642),(731,1071984270166769830),(733,2353026940507877404979661744947236),(737,14093884496543291547710),(763,1639370194458083372),(772,1135037413527748780),(776,1648378493358686254),(777,115457138711697588155244575),(788,11437373174605322534943),(791,1153045214564450449),(802,1396180210076278806),(812,1153045214363123867),(865,140752589668497),(867,1099006416277512357),(873,74357940935341590908985522),(874,1144052860663316666),(876,16980386002),(877,7708197101385844351988185782845500),(878,314474553264218049226603929629),(880,14020097521899197530204),(892,1153060608667254972),(894,1098984424568430770),(902,14093889002892771967038),(903,124826313813702166018711574),(904,107598382910851808959569961),(910,1153061708313116862),(911,7896021713497137275014),(922,37783433390982034291671069),(935,1751936540138848260),(936,16980386007),(937,1769950938648330244),(938,1787965337157812228),(939,38387195256937462955900969),(940,1751958533056086060),(941,1823994134176776196),(942,2329623706771758660070479052655176251503779575332002217990),(943,945855437886111891),(944,968382234733502632),(945,3547445),(946,9408969986663807099036),(948,3547409),(950,3252503),(952,1008926177124515936),(953,3318043),(954,3514655),(955,3547423),(957,1071984270166614182),(958,3252517),(959,419247151880939454853230208444748456411142),(960,3186983),(962,8194885800189954724829349793832992),(963,252559716987521837668862312452),(964,1099007516124569781),(966,3449129),(967,3481897),(968,3547433),(969,1769972931565568044),(970,126035017979635242799349786),(971,1783483730447679532),(972,126941712344346214680379418),(973,1819512527466643500),(974,1842030525603495980),(975,67103316016394208050987140),(976,93700421958205346065211433),(979,15369732306),(980,262463237744553761983627837444),(982,77078356151936474907336882),(983,89464348038150891925479432),(985,3137847),(988,3547447),(989,14499618272979467206722),(990,14794766178158820032578),(991,14942340130748496445506),(996,3547457),(997,1058469069614030881),(998,12728730841903350251586),(999,13909903474807353565215),(1000,139101174423733),(1001,3318087),(1002,3514697),(1003,1787978535861379090),(1004,126035018231867610875183154),(1005,14610298737421724516418),(1006,1144032512986611838),(1007,129202415255684),(1008,15302303891),(1009,80273342496875),(1010,756685010740740136),(1013,1026900988382969956),(1014,8560329705974398263431),(1015,12950091770787864870978),(1016,80273342496840),(1017,106692426519482728196792342),(1018,3514721),(1019,864771401797632064),(1020,14020660473501886275644),(1022,3416421),(1023,3449189),(1024,3481957),(1026,3383655),(1027,314474553190408538990576066592),(1028,3449191),(1029,3481959),(1030,2941239),(1033,125909182595229),(1036,274853519207743932435632537604),(1037,1134987379439861884),(1038,33551602663459632861003820),(1039,1143994578694602878),(1040,124826092412252981700476978),(1041,963850593599782998),(1042,819735405523927094),(1043,1035908187637710950),(1044,1008886589873487968),(1047,3121529),(1048,118209849516195),(1052,810728206269186100),(1053,657604719426961424),(1055,75867068878839691840135330),(1056,14093884498192089227295),(1059,3137845),(1060,139102315258013),(1066,9408974512256620175567),(1067,70730683699002957085638806),(1070,14020097521897922011165),(1071,38388006850631808615448607),(1081,140204712927394),(1082,70427862038360933633769640),(1087,4722834890219932000276),(1088,1157533419083047045),(1098,115463853331053361089617967),(1104,93696437024588977114857494),(1105,711649014467035166),(1115,135802304004277),(1117,77077654945955001257967776),(1119,126459138875433),(1121,316948317205951512382475075613),(1122,38387674885799675508817951),(1123,13909367482122682908708),(1124,864791743903596608),(1126,940903648091924284053753069628),(1127,631425893670486598187381924002),(1129,38387674885799676314124319),(1131,316947712743041708916648173597),(1133,633901773896631307477961785506),(1135,107598235332395619655786537),(1137,140754468741308),(1138,15436415081),(1141,1144006672785416293),(1143,1693423836555182181),(1149,316948317648849017134846967840),(1162,8412544059460740776068),(1173,1108007568822427783),(1174,126034354072493372836585513),(1184,1031425482020004004),(1185,1134992872366907445),(1196,15301681193),(1198,123708011643016),(1200,887309742778802308),(1201,1153045214430617760),(1202,1153061708111814871),(1203,93091900318798168300339236),(1204,8560329705973257527462),(1206,8560329705973257527465),(1207,140754468823260),(1208,11437661434119002185778),(1209,4686035992508094652447),(1210,1058473467928977508),(1211,76170776109299692654108828),(1247,96718788228420168440864797),(1248,115457138711705835902058558),(1249,115457138711705834291126303),(1250,9408852908468268966048),(1251,9445881521099197178046),(1252,1148536116574019782),(1253,7261870196598804012851693875413014),(1254,3383607),(1255,14093884498192760234015),(1256,3416445),(1257,1153061708313116883),(1258,16980345042),(1259,9003038049645675249796),(1260,66498963579883554308505740),(1261,68916889231285583149793437),(1262,140754468831452),(1263,11437512784544503603222),(1264,11437373172956055117855),(1265,1153061709319864540),(1266,1148539965200285846),(1267,140202162667679),(1268,3383679),(1269,21270224108100204141402147512174231612),(1270,2596462903820604222816333502840863),(1271,83021986971678),(1272,9076870067985376362662),(1273,101709120962600),(1274,108203214782563847118823494),(1275,1724949033946873960),(1276,9408979022452780179644),(1277,3121473),(1278,936835043887792261),(1279,106113677393950),(1280,55616122338037385077784606),(1281,14362787959),(1282,9408852909568585900192),(1283,115457138711704185023766583),(1284,633902377769231813425566597279),(1285,633896029395852146902847193247),(1286,11400664334043095466032),(1287,1108009217821393055),(1288,9445881522748867313852),(1289,14765670581),(1290,933445479933408866566993797158),(1291,107598124629397786098835497),(1292,3137857),(1293,2629943),(1294,11363716799950899028004),(1295,316951035850177090650483589142),(1296,1753185),(1297,1387138925356941332),(1298,262470492037476332793191841836),(1299,1098981675520925843),(1300,9445872513900344999997),(1301,3088693),(1302,6288235307460345300722147330867218),(1303,7010591510957722353799),(1304,9445804950009323200717),(1305,9445872513899069612189),(1306,11806776465076047446048),(1307,87421711728776),(1308,16980263069),(1309,1053947328648847525),(1310,3416373),(1311,101712006660136),(1312,1153060606586618013),(1313,9408893424920318804130),(1314,8781695141208259084471),(1315,810736450055700532),(1316,963858837386477632),(1317,88521222914112),(1318,76473782561664169179316385),(1319,88521222914078),(1320,3449209),(1321,3088705),(1322,15033172055),(1323,77380587633871627382128813),(1324,123705595445384),(1325,1013428126947205270),(1326,107900983300638041969311782),(1327,74357129229043508522041494),(1328,9445795942808591663279),(1329,9445872500154973159629),(1330,9408668240540568174742),(1331,140204712927420),(1332,1153061707440586911),(1333,9371806280889343991966),(1334,14765711541),(1335,9445804950007913750725),(1336,77379886544987041975279776),(1337,106115221397640),(1338,118207634505758),(1339,7932928714643804045462),(1340,101167217844371),(1341,316951035850177090650282180640),(1342,2596457951153752716569418014277668),(1343,316950433490457350055700168764),(1344,15034138720),(1345,604186074354943536044875022504),(1346,114856107175521057925709940),(1347,134155788238981),(1348,11437553318590417354790),(1349,128108541542441),(1350,314474553190408538990710325280),(1351,2629929),(1352,316950433490362739825284775965),(1353,13540387581146570522690),(1354,274854729019115366590001463342),(1355,96718788507663686974177311),(1356,9445881522749001547998),(1357,316951037953259041289128001574),(1358,122060220211335),(1359,9335106447525834768546),(1360,107598936367221066481573924),(1361,11437512784544503603238),(1362,11437553318590417379366),(1363,9335106447525364908189),(1364,5152281742740121736583994464714894),(1365,316951038064038608015548932127),(1366,115461676615252667590754366),(1367,89464348029142593159110694),(1368,11437553330685045284895),(1369,42041825443638678169279933591151755396),(1370,114852675801898521180471356),(1371,1040455223410417811),(1372,633896029395834131954581897373),(1373,1153060609606852796),(1374,9003056068993060806852),(1375,2596457951153752788629761435336736),(1376,2596435651003860257737006890909728),(1377,2596435651003860257737006890876948),(1378,77380034150470326601253037),(1379,633901471222454571343560704204),(1380,1148555905367113890),(1381,1144034165945630846),(1382,633901471222454571343560442028),(1383,940873120095352198416701169733),(1384,3568439132916519890759403104838489018546962536),(1385,108312969494662),(1386,8633945525140149616802),(1387,9335151507164830122148),(1388,1098979476296319149),(1389,9335097462319832473764),(1390,14093889002891697963059),(1391,9445881522749001547966),(1392,16376283229),(1393,1044961022799282309),(1394,89464237222577360865640456),(1395,1108003719926767639),(1396,62870636653085369849487502),(1397,114852675792886372512530483),(1398,15369732229),(1399,7748434239113395355795),(1400,9408947493956987871391),(1401,9298023808193998979227),(1402,12349145121),(1403,93696104744499372399837215),(1404,135254830145686),(1405,96718788228420167501348881),(1406,7084252354570109820981),(1407,623995531359238163929329189020),(1408,2596403464562838815329111993745430),(1409,8302025743298779676831),(1410,1802309),(1411,107602515035571366134587490),(1412,8302025743298712887456),(1413,314470321470415540720478142508),(1414,16376324292),(1415,107598788793268476805161028),(1416,89464348029142593159110664),(1417,1153052362061488304),(1418,106115020071048),(1419,5192876272810894574414864539975825),(1420,9408979019154983493822),(1421,9076811512392852299974),(1422,348491018972928274544232208832217931448492),(1423,118210789040275),(1424,9445795942258902958247),(1425,1099004217925451981),(1426,633896029395852146904256495776),(1427,14905446628855839596585),(1428,1139537163991171100),(1429,42208120924935010239861917906332008598),(1430,9002839869819446362245),(1431,5071206586987383211952010722549821),(1432,115457138711705833821364255),(1433,609138438975003848568770707606),(1434,1153045214564835488),(1435,9445746393866908729503),(1436,1153045214095073440),(1437,609136019573626447386241278120),(1438,9371954918371362455710),(1439,1605725),(1440,8523251547150365376687),(1441,8781713156156255903920),(1442,1071983720276615337),(1443,107601666485341776270606372),(1444,846777897163341957),(1445,15435898921),(1446,8301904132363334844576),(1447,283148828162243309353282970450178610348164),(1448,5152341179579592837036182229729430),(1449,9076843046387410083975),(1450,140754468741181),(1451,1153061709118496990),(1452,124806919266468),(1453,8781690634858913120422),(1454,14430011573),(1455,9408911461862038323366),(1456,1013430327111630998),(1457,8412679160296561352741),(1458,1040457422433992870),(1459,9445602261633180622909),(1460,8523224525002509566087),(1461,106115221397654),(1462,115457138711704184554004511),(1463,631420148985217473379543826582),(1464,42540468498593689517227840538143899782),(1465,314474553190408551085539557407),(1466,9298023808193663434908),(1467,1031425481885761669),(1468,9445881521099733713007),(1469,9076874545743393079471),(1470,1107986125795221654),(1471,108203214782563847118823462),(1472,1148541614467727510),(1473,963870386419851397),(1474,1157548812178260032),(1475,1157548814124908680),(1476,114852638899398225093468220),(1477,14130782456952109105184),(1478,9408893446911222489250),(1479,9335106449725394895010),(1480,1135011022027219100),(1481,118209849327775),(1482,9076870068535266418886),(1483,11806488200064943783967),(1484,134154512572549),(1485,135802035372165),(1486,115457138711705835902189630),(1487,9297978754048064987190),(1488,77380661402821425928437922),(1489,9298194926832661831741),(1490,1134992872836702269),(1491,14094467253),(1492,631420148985217471730276384918),(1493,316948317648849017134981283872),(1494,1071984268623061157),(1495,122060220588179),(1496,9445881513402145570985),(1497,5192928284428498061084938158391454),(1498,1144014365272825887),(1499,8560118009301034123397),(1500,139653278580841),(1501,125354929627166),(1502,125356540239926),(1503,139654889218113),(1504,810733703222796349),(1505,16913301621),(1506,1153045214564942031),(1507,17047535735),(1508,950367834143244420),(1509,990891434696556676),(1510,819741998432395327),(1511,15302295669),(1512,125356406022196),(1513,138553766936681),(1514,77380661164109754017374368),(1515,134155184259141),(1516,1153045214430625985),(1517,1032480683002407281767987511332),(1518,9445881522749001416894),(1519,968371787091099795),(1520,11437512784544503349267),(1521,13909313432329279275016),(1522,122060220399751),(1523,139103322169540),(1524,1098981675319574565),(1525,125358017388709),(1526,1108003719927685270),(1527,886400735277397602011667947561),(1528,1648378493358686257),(1529,981897982156210240),(1530,1031424932129947781),(1531,2596440602763943589762162969780246),(1532,115457138711704186097483831),(1533,9408979023552426025150),(1534,9408708775685859311775),(1535,945824880326280696910781571103),(1536,8523224525002509721750),(1537,76774722469722402436710526),(1538,968387732626989206),(1539,114852675792886372512571451),(1540,9408965508355497582782),(1541,96718788372538105765789725),(1542,115457138711704186634248239),(1543,120960373522613),(1544,118210453504159),(1545,1148557009711120606),(1546,13134604256868827963428),(1547,103366442524832),(1548,933445176853336168330711982121),(1549,93696104699460627078701094),(1550,1153060608600219836),(1551,1135036310793756733),(1552,1925217),(1553,316948317648867052976585064516),(1554,11437841578103627202598),(1555,9445881511203122577584),(1556,107598678076773038438522948),(1557,14093889002893308944478),(1558,107598678076773038304034867),(1559,1153061707843354814),(1560,89464347758918367367462917),(1561,96718788498638895130607647),(1562,1148555359436914878),(1563,316951037805730142288381141030),(1564,1148557009576755388),(1565,1148557007965880501),(1566,118207567093831),(1567,118203875909655),(1568,138551351058529),(1569,130307430326404),(1570,115457138711701987074228283),(1571,9298258014618626179228),(1572,316948317648876060175974023206),(1573,9445881522748866920621),(1574,9408947492307921985726),(1575,9076843046387410460847),(1576,981902380337037398),(1577,21269757558192729165186067342448394248),(1578,9408947493957323702462),(1579,93698540142593701881241650),(1580,117661570228361),(1581,3732359546574458861438526541979701),(1582,77078097852481246535712930),(1583,124826313813717562738589758),(1584,15771443303),(1585,122060219670551),(1586,134155721130116),(1587,9076870068535266394247),(1588,140203504574630),(1589,9445872513900344737965),(1590,129208120172703),(1591,8634103167071704154309),(1592,9003065075642022904014),(1593,633902378211985201893505482950),(1594,1004420922859913246),(1595,8228216242957416915008),(1596,1053948428160475298),(1597,71032324831064758545817663),(1598,1130537659238097060),(1599,9076838533990616055943),(1600,108202698242201285109932073),(1601,9076766459352336187558),(1602,1396198901773951014),(1603,93699942342885263777652774),(1604,1144052860663341242),(1605,8523395679379461947524),(1606,115457138711705835902189662),(1607,9076901570639759335590),(1608,140754603188429),(1609,73752887662152878828880013),(1610,16577888476),(1611,42374213577183544972308164667814297758),(1612,11437445232199360462895),(1613,93696104915636158038458375),(1614,1040457421293019305),(1615,940873120095352198417774813237),(1616,131407076188294),(1617,14966907031),(1618,981886983952621719),(1619,557139212270719285252192338054),(1620,5571511255235857735735),(1621,5172593872878760172899240877768864),(1622,633902378470239620021729198242),(1623,14094316844858177232958),(1624,9335178535360133865692),(1625,16980385988),(1626,1153060609606852828),(1627,1148541614937571488),(1628,118209849516192),(1629,945857222707936097189965545537),(1630,126457663250569),(1631,74357424422001728390611081),(1632,1044961022799061125),(1633,1107986675685277831),(1634,1108007568553951415),(1635,7010591510958125006983),(1636,1153060607593250989),(1637,552159947833511747395621675046),(1639,76473192036147686804832416),(1640,101165808361605),(1642,126458804101254),(1643,9076834030390988685446),(1644,12349145111),(1645,7748504441154345295925724303573032),(1648,118209849131143),(1649,12349341831),(1651,73753035317174660045906084),(1653,103366442524850),(1654,9003056068993060610221),(1655,9003074085041173471396),(1656,135254360244374),(1657,9445602264933595545775),(1658,1153060608667295932),(1661,123708011643030),(1662,3088695),(1663,101166412464261),(1664,9002898420463295701126),(1665,1153061707239112879),(1667,1153045214430232721),(1669,125906363785385),(1670,999920077985431702),(1671,815244451958145169),(1672,9408852908469007302810),(1673,118209647952019),(1674,16376357019),(1675,74357424408490929508958342),(1676,96718788498638895332106272),(1677,1153061706366836926),(1678,8523251547150365376678),(1679,125906699329705),(1680,17114521759),(1681,16376365203),(1683,1013431976714690720),(1684,1108007568822427798),(1685,9408911461862038323398),(1687,9445881514501254799550),(1688,1153061707440578750),(1689,1040449725517054102),(1690,16376283341),(1691,1873567821650100328),(1692,633895424932924320242417828000),(1693,7674606730970861240456),(1694,14899929271),(1695,1148544913002610895),(1697,1139536614907412668),(1698,2596440602764017399259205999001622),(1699,96718788228421267012976657),(1700,14093884498192558989367),(1701,15101173956),(1702,1108007568553951367),(1703,7932955736241568268438),(1704,999917328669073543),(1705,96718788372538105295929375),(1707,9076766473646993891463),(1708,1153045214430601376),(1709,9445746397716004724893),(1710,11363757332347545362452),(1711,63144577348977208758216190448839860274),(1713,93091568047714663261249556),(1714,138003609215111),(1715,16980304029),(1716,11363716799950899027988),(1717,140204712960220),(1718,9445804952206936891567),(1719,9408708773487305867414),(1720,140202833797270),(1721,139103322128580),(1722,140204713017569),(1724,101167217918116),(1725,108314244595845),(1726,71939646596776409689276550),(1727,1032480683002443303964715139117),(1730,711647912471830561),(1731,5192923331761572821935160869372066),(1732,1108003719927611575),(1736,2596457949944826951000733750911005),(1737,9076626847213796270215),(1739,96718788228421268288036893),(1747,1098994319904645284),(1748,1400689860776198248),(1750,123707407458454),(1759,9445746381771073061040),(1761,135255031472287),(1762,127008694263967),(1763,123709488013469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732224,get4 s2732224 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732224 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a240e185db1211 0x51c1db87c3139a 0x269c2468849111e 0x1a0433f89b71246) (w 0x1f3c35c864b0cfa 0x1a7421185bf04f2 0xdcc39683cd135e 0x8044a88c691376)) (q (w 0x1f3c0a088b08f9f 0xbdc37a8c1e8283 0x17bc2598a5f0cc2 0x1f3e18e86b30bd2) (w 0x27044db8c1d0bb9 0x1a7406a87cf0a16 0x50449d83cd135e 0x108c31a882b13d2))) (q (q (w 0x1cb413c83b3063a 0x31a44dd820112a2 0x154a424c8370f92 0x32c3e782f10cc6) (w 0x22c41d48a97133a 0x9e411983b31092 0x1cb41e689af0d3a 0x1acc63489bb12a2)) (q (w 0x20dc3e481411276 0x80431a882b13d2 0x38a2a9c423045e 0x19dc31ac4b5197a) (w 0x22c406a8ad105e2 0xa942a9836706f2 0x16fc21a822f0452 0xf344d7869d0846)))) (q (q (q (w 0x26ec10089510e5a 0x50449d86b318d2 0x1f2a2a9c8370f92 0x17bc33182b1165e) (w 0xc7410089510bd2 0xba406a83a88f97 0xedc1d987cb05da 0x1f242a9820918f6)) (q (w 0x9e4119822f106e 0x8044a8872d0846 0x24ec3598c691376 0x1e2449142098282) (w 0x1ae22a9c67b0d02 0x1a7421185bf0412 0x254439683cd135e 0x154c63489bb0402))) (q (q (w 0x12a20a0c1411276 0x20dc60c8a150f72 0x8260e183730d3a 0x79a0a0c1410a8d) (w 0x12e074804b0196 0x260c25e84451321 0x8bc0f281e3009e 0xb32211c141079a)) (q (w 0x230c491831906c6 0x12c0a1816f111e 0x12f425f8991133a 0x8cc11782290b8e) (w 0xf344d7869704f2 0x7fc10089510e5a 0x50421181f703fa 0x1cfc4b2404b9306))))) (q (q (q (q (w 0x313469e83a48283 0x1aac119822f0a56 0x13c22241f79a42 0x355a0f1c1e503c6) (w 0x7dc4ce41fd809e 0x260c25e84bf1322 0x12e100804b1376 0x1b8a0fbc04f0839)) (q (w 0x6f455241ff8d7a 0x17ac07885b51276 0x2c741ee40f18bda 0x80602582330452) (w 0x3a2114c1631725 0xfe459f43cd80b6 0x66434382c28847 0x151e1b98c528953))) (q (q (w 0x10722a9ca8f03e9 0x25d448440498092 0x144c30687068f13 0x1c1e27c8b028a27) (w 0x2c9a3e5c759101d 0x33457747cf8eb6 0x1d52066c4910572 0x19e2424c7970382)) (q (w 0x25ba447c9230d26 0xc7437c496589ee 0x25d6026841a92df 0x19f434a89f71381) (w 0xa9c154888e94bf 0x123457c80ad05ba 0x17be34d85ed0bde 0x1e0a447c2f907c5)))) (q (q (q (w 0x223a547c1cb0f26 0x53c1da488f871e 0x26dc3a28964952f 0x2bbe0618dac95a3) (w 0x20ac4f488411162 0x2b44392867d0d72 0x2c0e17b89510d2a 0x32c1778dad0751)) (q (w 0xbdc58189910d66 0x2c0e37f8233045e 0x18f43ef85d50fc1 0xfc043848300be) (w 0x10d411785eb01c6 0x8bc554804b0bd2 0x6c40c4b1d82c6 0x1f7c15781bf0382))) (q (q (w 0x2ec06082dd05b2 0x8244d78b1d015a 0x20dc3dc86ff12d6 0x1af4384845d0a16) (w 0x27a46a48b311162 0x1c9433e86b91056 0x2c0c49d83730d2a 0x21a58ecad112a2)) (q (w 0x8bc68780e100ba 0x8bc5548301086a 0x18c0d4820c964f 0x30416c87df037a) (w 0xc0459380ad0176 0x22c40b18b1d1212 0x1ee437f804b1662 0x35242858373106e)))))) (q (q (q (q (q (w 0x27a44a88b031276 0x1c9433e86b91056 0x322a58ecad10d2a 0x21c4d780e300be) (w 0x242420483d31832 0x58c5548b270962 0x10d411788e9018a 0x24ec6a4850b0dfe)) (q (w 0x20ac4f489511606 0x1a54392867d0d72 0x21e58e899115a2 0x30644d786af0bdd) (w 0x142c258840906e6 0x2c744c889511a92 0x20ac4f48b031276 0x19f435c88370f72))) (q (q (w 0xf4e56886950e4a 0xf4c484830101c9 0x1e840e0881887a7 0x1a5416e82af12d6) (w 0xdcc05682d904c2 0x32405f87df0036 0x24241808cfe8bdf 0x32405f87df0bde)) (q (w 0x117441b87b907a6 0x24ec1b987091a92 0x27a435e89511606 0x1c9433e86b91056) (w 0x2c744c8869515a2 0x5bc2178b9687a7 0x21c45883d30286 0x1ae441b87c912a2)))) (q (q (q (w 0x1a5456887250cfa 0x5e40258b4c810f 0xe3c1e443d385fe 0xf4c1e4c72506ce) (w 0x10be65c899087a7 0xf4e17f817907a6 0x5e402583671699 0xbfc67d45ef85fe)) (q (w 0xfec2fa8a248f43 0xf9418e89830dc6 0x9845bb89a70e96 0x1f7c1538657055a) (w 0x2ec06082dd05b2 0x117428b87a1015a 0x22c42f78a5f0e12 0x12c4b585df1662))) (q (q (w 0x1ff441b87b90d7a 0xf4c49d82ff02f2 0x274441589e9010e 0x1c9433e86b9105a) (w 0x22c22f7cad10d2a 0x1c94285852d1386 0x3141d58b4c8f43 0xf4c2f7899101ca)) (q (w 0x27a4043817905fe 0x19f439286b91056 0x12c119822f15a2 0x2672043c6950dfe) (w 0xb424e422f95a2 0xb9465d89908467 0x1ae435e882b13d2 0x21c49186810e5a))))) (q (q (q (q (w 0x8bc4a88695133a 0x130c08684e887a7 0x21fc38483b508ba 0xf4c49d83731a92) (w 0xcb43718b890886 0x27444f4822f0d7a 0x20dc416882b0f92 0x177c4a8872d0d72)) (q (w 0x248c340869512d6 0x2592117c99d010e 0x1d2c10043d38e92 0x1ae441589e90792) (w 0x1a041e989b70e4a 0xbec34a80871246 0x8060bc82fb085e 0x31416e83851161))) (q (q (w 0x12ca1e4c695015a 0xb435785930cc2 0x6644d3879f083a 0x17a421a88e90322) (w 0x2be2217c4b10bda 0x70c4d784358d5e 0x38c029842f03e2 0xaa41e4879117ca)) (q (w 0x1a0435c88370f72 0x10be34a80871246 0x24242efc30301c9 0x26443d083c9085e) (w 0x80449d82a905ca 0x20dc41587b913d2 0xf4c4db87250d72 0x248c340822f02f2)))) (q (q (q (w 0x21e34a899d010e 0x26ec17281411321 0x21e4ce80870283 0x16fc2e985cd0f11) (w 0x260a100c0871306 0x21a117c0870ba6 0x17ac5a143c998c2 0x16fc4ce804b0bd2)) (q (w 0x52c5cb43d3810e 0x120c458886b0142 0x27343e1863d18da 0xb944c886af01e2) (w 0x267402585e90bd6 0x8bc48483c9135e 0x80449180870b7e 0x26740a083d312a2))) (q (q (w 0x21e14288c28097 0x1d52050c6530b41 0x7ac55140f1816e 0x308402541418766) (w 0x28b4002876e8097 0x8be34d86b88403 0x7c2172c69b11dd 0xc260cc856d0612)) (q (w 0x2f721e4c1531a8d 0x17d437143d38e76 0x17a63928c8c885f 0x8ec19e82210f81) (w 0xcf6198842e8443 0xbaa217c2fb1add 0x16e22f5c2fb0722 0x62c11a45ed83be))))))) (q (q (q (q (q (q (w 0xbac1768387071a 0x7461845ef8096 0x1e2617b893c8e93 0x1e860b1817710a5) (w 0x16523e0c6c517fd 0x16560cc82a90326 0x1f7e396872512a5 0x175430a856f1a55)) (q (w 0x17ae35685ea9033 0xb32435c2fb01c9 0x58c43848b185fe 0x1d143a3894891d3) (w 0x1ab41c88bfa9213 0x1cf439d89489247 0x24ee02981f28e77 0x271a410c2ab1041))) (q (q (w 0x18544f849518c2a 0x1c6a4b2c6a90ade 0x16924b5c6ad0722 0x1d144d045a58386) (w 0x1d1448d49838e72 0x267611f81f49323 0x2f44d3c0c71035 0x2ddc56c818916de)) (q (w 0x1e2434882b11282 0x24944d4893d137a 0x19b42c549418096 0x26de2ea858a935f) (w 0x26da4ddc0b117c1 0x12c1c549b78ade 0x8d602582348717 0xe224f8c04b14e1)))) (q (q (q (w 0x12c42b43898096 0x28960258acc90af 0xd5a516c04b154d 0x12c56a43578096) (w 0xd06025834094e3 0x282a553c04b158d 0x12c5044a0b8096 0xbce02582f29413)) (q (w 0x290a51dc04b1475 0x12c5924a438096 0x2b360258b8e958f 0xe6254fc04b153d) (w 0x12c58b43998096 0x2b560258ba895a3 0xa3a006c04b0019 0x12c009428f8096))) (q (q (w 0x5e02580168027 0x31c246dc04b11b5 0x12c62e4b038096 0x2c760258c6e962f) (w 0x31e2592c04b1955 0x12c45d4b278096 0x2cbe0258b8c9177 0x2ae259fc04b199d)) (q (w 0x12c6c34ab98096 0x2d360258cac9687 0x206a025c04b119d 0x5e444348cf8176) (w 0x1d2c1794b6f82da 0x2e3e0068838971b 0x22a5d4c36f0f35 0x5c40d408b82aa))))) (q (q (q (q (w 0x29a639f8a6882ab 0x3400b8013104d 0x223e14f888e97c3 0x339a0bdc17b0c5d) (w 0x18be0d585db0d22 0x2e3e00b8013171d 0xf7c1f282950715 0x2ec402e81e697f7)) (q (w 0x1f925d8c217041e 0x340a5ffc00d002e 0x15f260eca9f0746 0xe8c11a4c1f8ada) (w 0x19ac1598bb28747 0x308619686e89767 0x552618c6550585 0xeca0aac00d0026))) (q (q (w 0x3136161877f0472 0x314e18f83290f35 0x1b9262ec33310ed 0x6241684c319862) (w 0x15b42bf4c61831a 0x5dc2418d3a98d3 0x31be305871c98db 0x23a652788e9110d)) (q (w 0x293e0ab815f10a1 0x293c438816b10a5 0x31e603280ea98e3 0x307639c8c1d1875) (w 0x8d2517c0c7145d 0x1c5a61dc28d052e 0x187431f4c7b88d2 0x11241a38a9f1876)))) (q (q (q (w 0x1b242ff86f30dea 0x92437c4cab8d1a 0x62c53288c0995b 0x9e451a48c1831a) (w 0x269e4d3893c946b 0xb0a532c5331839 0x300260ec329033a 0x5dc4284cbb8572)) (q (w 0x4c5ff4cbd82de 0xe1e1c3823497ff 0x300433a85d912d9 0x333665d881e92db) (w 0x15f2667c25d0395 0xe341c34cd38be2 0x337611f82c2870f 0x2fc63848bf10765))) (q (q (w 0x2e1255cc74b1571 0x30341d94b858e96 0x17e434489ae981b 0x2ae24d7ccb50bb6) (w 0x116c2dc4ab982e6 0x2b642f7839888b7 0x316410a4cdf8562 0x33960d38ada98b3)) (q (w 0x341a30cc6190b69 0x3f46534ce78e8a 0x329e30f863e81fb 0x1632674c7451969) (w 0x206a67bc5f90bb6 0xb3267cc06300ba 0x182c2da435786ae 0x30b416e4cff8e12)))))) (q (q (q (q (q (w 0x340e1308708985b 0xffe31086a907fd 0x2e3a682c3a50e35 0x3162684c4ed09f6) (w 0xadc3bd84691876 0x25b60ea8c0112da 0x233a600c3771819 0x1d8c62648cf8182)) (q (w 0x4f45bf4c0d8f92 0x1f2e3e585f6827b 0xbc25bccac916f1 0xaa4314439f873e) (w 0x2f406387f096ff 0x343e2998d5a98b3 0x2fea692c2751449 0xd041f24d2d8682))) (q (q (w 0x5b46964d3b82da 0xe5414583e29a5b 0x62c1074d2d9a5a 0x5b46964d418312) (w 0x1ea60e387a89a5b 0x8d2450c2a91141 0xda45d44d558c02 0x355e30c82349753)) (q (w 0xda67bc18919ed 0x65c2ca4d5b900a 0x1fec3c88d5a8b2b 0x15b40cc857d1006) (w 0x28c1c54d5b8552 0x2f726b0c71b0147 0x35be364871908da 0x5fc50886010715)))) (q (q (q (w 0x360632f85b29aef 0x237456bc68915ad 0x6240c788b90b9e 0x23ac4d54d838b7e) (w 0xe2c3118b1891d7 0x1fc2311cacd06a6 0x2c6600b800d0026 0x2cca10fc21f164d)) (q (w 0x3e426d4b338d62 0x2d3207cc6610cba 0xd76516835d0c3a 0x18e2516c5c5183d) (w 0x286456e4c1f8c3e 0x361e1b98a7b076a 0x281a1cec39d0745 0xaa401b43a393d2))) (q (q (w 0x281e0cc893f1366 0x33ba6c5c0c301c5 0x1d6c6294cef8baa 0x181428386f298a7) (w 0x181635d8a288a0f 0x2b6a1cfc1db073d 0xb0a303c607195a 0x1ac41cf46f38326)) (q (w 0x28a626a8104873f 0x28ba56dc2b117e9 0x171446f4a2f85fa 0x20e2a0808291bf) (w 0x17a22a0c7450b4d 0x19f437045a78d2a 0x1b8635389ba8bd3 0x31b20aec15d0e0d))))) (q (q (q (q (w 0x1a84450470780ca 0x26ee0c78cf69143 0x313a5fac6811ad1 0x1a242834c4f8d62) (w 0x99634382648a0f 0xf1a3d7c5c90f5d 0x1c9452f43c78d4a 0x169635285a494bf)) (q (w 0x3072289c69d0a25 0x1a1464f4c1d8d0e 0x30863428c2098db 0x3f264fc7391955) (w 0xc0c69640fd801e 0xd7639c835c9957 0x2852656c6851afd 0xac45d94a158d42))) (q (q (w 0xe6663083989767 0x95a555c6811555 0x17146ad4257838a 0x25b62ec896c99ef) (w 0x1f201bc199006d 0x1a9c001407d828a 0x1d76342875c8007 0x14141678677093d)) (q (w 0x26ea1adc35b0d1a 0x1a1c13149bb8d12 0x2aae3928aaa84c7 0x33da12bc6a504ad) (w 0x1b346aa4cf78d0e 0x1902696c6f70df2 0x1e3c01b4d558c3e 0x11a44ba4d5b900a)))) (q (q (q (w 0x25b65a28c9d12da 0x168e16d880d0b45 0x38a406c2fb167d 0x256447e497580be) (w 0x240c2e08904967f 0x173448148bf917e 0xbaa482c959167e 0x2a0a59fc6670cea)) (q (w 0x2d162b78cef0492 0x32762e685c112fd 0x32744be85c71345 0x23c430a8b5e993b) (w 0x1dfa5afc18b031e 0x350a10ec21d063e 0x350e2ea85f9168a 0x35ba6b4c47b0ac1))) (q (q (w 0x295c4f14d7f8722 0x4fa52bc68b0d92 0x363e2988d8d8102 0x8d26a1c6891a85) (w 0x6b45714d9584d6 0x113c24d4d998ade 0xc84197879a9b37 0xc9419a879a9b3b)) (q (w 0x368622384069b3f 0xb1a6d1c2ab0589 0xd0c59342c78d0e 0x188e3118d769b4b) (w 0x199433686bb19fd 0x35de61d854099ff 0x10ec009801707e1 0x128a6d5c4050802)))))))) (q (q (q (q (q (q (q (w 0x3458e801707ea 0x24b26d6c43b0026 0x64c0014daf87f2 0xb5c03882a90332) (w 0x13c42808b8e8007 0xc4016808c9b63 0x1dac055408d880e 0x2a8a055c3e70e9e)) (q (w 0x27623a7c383037e 0x1dae018802d1b16 0x276617e80bd1975 0x14265dc0a70eb5) (w 0x14620b85bd08e2 0x35ca6c5c32b110d 0x5c21d83f507e2 0x156423f8013001a))) (q (q (w 0x1d1427b856912c6 0x1a2c5eb892c9ae7 0x2c16582892c97af 0x1d6a42bc38710ad) (w 0x367e6cf80a70152 0x12a26d9c68919dd 0xaa42544a0d941a 0x2b341de8cc69b6b)) (q (w 0x35fe3568d7e998f 0x126a132c0a904c9 0x36de34584f1091e 0x106a6dcc4630c7d) (w 0x62c0c785bd08ce 0xc0c1ee4dbb8022 0x17545a24dbd853e 0x19a433b82e8968b)))) (q (q (q (w 0x1cdc39589549b83 0x372e13683a49b93 0x373611182270755 0x12e1a9838b0095) (w 0x63c21d848f0cf1 0xadc3d64dcf831a 0x1804122863e8f5b 0x89c1d24dd188c6)) (q (w 0x1d241634dd38446 0x28b440187910ec6 0x1a1c2e2819919ee 0xa22516c1c30552) (w 0x1b2c6d54cf784aa 0x35ca4d7ccb5135e 0x375e4d08dd582f2 0x128c388c3f90e21))) (q (q (w 0x2952251c66f0be2 0x334c6584a558976 0x2f5c254866f0cae 0x6643fe84f70d16) (w 0x33d425186f697af 0x13dc3458bd7063a 0x375452a44a38ffa 0x20b43b184a297af)) (q (w 0x123c36c4cd3906e 0x376e236863e9bb3 0xd0c5668b27194d 0x2d346e88a989bbb) (w 0x2d5a6e8c61b0d5a 0x13dc0c04ddf8a4a 0x378e25e89869bc3 0x5bc6b94de19bc2))))) (q (q (q (q (w 0x379e25e89449bcb 0x28f42514de98e5a 0x5dc6b944a38d0e 0x2c1e3fe8b069bd7) (w 0x373a205c1c30815 0x13dc34588730302 0x200c4e68c2c9b9f 0xdc41d887c90f86)) (q (w 0x22d433f8285016a 0x25544d588eb10de 0x113c18e85f11b9e 0x58c334866f07f2) (w 0x238c4ee814302ee 0x13dc6b98a131966 0x2fac1684c2d8d32 0x277465986770bfe))) (q (q (w 0x2fae27b868b0db2 0x66e0cd83fd0afd 0x2b346964dcf8ba2 0x37b61cb80769a5b) (w 0x37be27885010ee1 0x339461d8a610469 0x176c2fc866d0d9a 0x29861ca8d2e8d9b)) (q (w 0x1a2c4ee85ff1b59 0x32444c34c3b8ab2 0x339625e85591632 0x33926d6c47f0abd) (w 0x37826f8cde90e46 0x29545eb8df11bd2 0x1b3636689ae97af 0x27126f4c9bb196a)))) (q (q (q (w 0x5e44b149c582f2 0x189e3138a609be3 0x18940ee84170b79 0x105e13c893a83bb) (w 0x2032312c43b07e9 0x14bc1ff480d82f2 0x1e440e1830887ff 0x24ee0cc8c150613)) (q (w 0x298611182930051 0xeda3c2cd9d0f09 0x1e141b78c1584f6 0x367604080288f0b) (w 0xa260ac3771829 0x8d2014c08f049e 0x324c09042938526 0xbfc60b49db93b6))) (q (q (w 0x37ce61589b89927 0xee2530c07f14c1 0x1fc2197c32f04fe 0x43443f4df580be) (w 0x8c055410f821e 0x3fe3a380fe9bef 0x1e4a058c0b101e1 0x19b42de40f186d2)) (q (w 0x25342e0894a9bf3 0x252c2e689449bf7 0x37fe2e688889bfb 0x38064a685c71289) (w 0x380e4d985c7130d 0x381648f85c7122d 0x291c47b8cd31295 0x1ae44848d731baa)))))) (q (q (q (q (q (w 0x37546f34e07979e 0xc2448d4e0994aa 0x26644808933132e 0x102c48b4e0b9336) (w 0x23cc487891f123a 0x23f4669897c8817 0x382c20584bd0e8a 0x1ae441b882b100a)) (q (w 0x12ec34c8bd7179e 0x82435c440b917e 0x25fc497867f185a 0x1d1425e88fd12fa) (w 0x38241d6840b14aa 0x102e45f869917ae 0x2772616c4bd122d 0x334e2fc874509ee))) (q (q (w 0x102a705c4bd125d 0x2772205ca5519a6 0x13dc7038cd38bf2 0x1a6425d88e50e8a) (w 0x2772703ca5517ae 0x35e46598beb0b12 0xac43a284f705ee 0x29542058e0713bb)) (q (w 0x381e25e88fc97d7 0x1d1442c84a310cd 0xa145aa88fa8947 0x1ae44168e070946) (w 0x1d1434c8bd7179e 0x334c6b981770286 0x239452a874509ee 0x295420589dd17d6)))) (q (q (q (w 0x2e5c3028b6c8817 0xcac6cb44a397ae 0x1d6c0588c9a8c0b 0x2c61b48ba90f2e) (w 0x219e3a28de119c9 0x1c3e28e80b50e1d 0x1d1427b868b0945 0x20dc3e48d730286)) (q (w 0x19fc35c882b13d2 0x229434c8bd712fa 0x38246b98163097a 0x3274251ca5510ce) (w 0x13dc3668ce890cf 0x2954366c7451376 0x872205c8670816 0x12f44bf421d8556))) (q (q (w 0x16d4027841a90cf 0x17344bd49bb8b66 0xddc1d949dd932e 0x16cc233855e96ab) (w 0x19a4339861708f2 0x1d1427b86d91876 0x128c2df8a550816 0x23742e688d08947)) (q (w 0x2fae04b80aa9753 0x30ee37d858905a5 0x13dc2518d430815 0x334e20285929937) (w 0x7761f881dd153d 0x2952669c1b119a5 0x77461d4c9b9936 0x123c6598dab080a))))) (q (q (q (q (w 0x19a433786770922 0x12f44688c9b1426 0x102c251856f0d16 0x29543668a5509ee) (w 0x54456041dd8946 0xdf4385440b8656 0xc7c16144a38d8a 0x1e1c3c1819f0f26)) (q (w 0x2dc60e86870396 0x1d8c55186e105ba 0x8d205bc2a90f72 0x1b4462785b3158a) (w 0x2cbc4e3866d0d9e 0x30ee1c887410c2a 0x326e4c084bf1335 0x24e424680cb1702))) (q (q (w 0xb9a659c9b9131e 0x12fc4c04ce583ee 0x20be41786b89a87 0x253a6cbc48d095d) (w 0x26026f0c92118da 0x17942f185a10b8e 0x253c406899a9c13 0x2036473872d0e56)) (q (w 0x294435c85d31301 0x12cc2858c2b109a 0x17246244c2b8d2a 0x30aa2f2c5e50bc6) (w 0x253c340872d091a 0xbdc17d8a3f1242 0x28fe49c80cb0d66 0xc546898b490fc5)))) (q (q (q (w 0x5e41d447e3861a 0x32e46a1899b0452 0x38244d681df0fc6 0x6f4384884d1012) (w 0x2df417782ed06ce 0x1acc2f185e70562 0xbbe34a80cb0dfe 0xde43028a190e11)) (q (w 0x58c0b788af111a 0x5e44a785e30bce 0x248464d86951972 0x20344da42ef85de) (w 0x24e451f82ef0e4a 0x1f8e30b8b9485df 0x2be2404c661095d 0xbbc65940d581aa))) (q (q (w 0x6fc42442ef931e 0x1f6c27080aa901b 0x1e523aac3e70eaa 0x13ac2b0479581de) (w 0x14c46b447db8a4e 0x213606582f09093 0x4f2446c74b111d 0x4f63508383038a)) (q (w 0x16d42d9804f03c1 0x24e632d84b2911f 0x265251fcd4d0839 0xcac4694b4991a6) (w 0x2e560ee894696fb 0x21a26dc66909b5 0x63c33c4087829e 0x13c1784c2b831a))))))) (q (q (q (q (q (q (w 0x326e1a98cc89893 0x25aa647c65b191d 0x11a431f496b8a4a 0x16341258a829967) (w 0x332634a89949973 0x350e47f85cf1315 0x16f26b4c6b31b11 0x362635784af0ce6)) (q (w 0x382623080130839 0x12da706c47f171d 0x11fc5ec44b78cb6 0x202632d88089c1f) (w 0x1b9e37386470dd1 0x12c425a84d10a89 0x18842098d2a89a3 0x1aac29583d28dd3))) (q (q (w 0x218405d8df487a7 0x3ac0728ce3114a 0xd4e1a983889beb 0x13e40c804f12c9) (w 0x36ac708c4f50935 0x2ae617d8ab89c27 0x12ca379c3370de5 0x199433786bb195e)) (q (w 0x198c33b8d34995f 0x45418883629c2b 0x137e26f8426822b 0x125415c80d10149) (w 0xfcc1fa84ae9c2f 0x386e2858a5e9c33 0x182c30a8709103d 0x1ffc58786b89c3b)))) (q (q (q (w 0x34da3ffc67f14a2 0x1b6c37187fd0c9a 0x1b6e3ff88430cfe 0x1fc23ffcd21103d) (w 0x12fc3f84b0f8ba6 0x294432286b89a6f 0x19163e187c7139a 0x1f0a70fc31d059d)) (q (w 0xcac0f64c5f98be 0x2b2418785ac9c43 0xf8c1ef8245046a 0x7b2187c3910742) (w 0xadc59341ed865a 0x5cc1a083de8743 0x22360b4888c8b5b 0x388e29d8535171d))) (q (q (w 0x34f2712c1dd1231 0x20ac4f4870d0a16 0x2d7c34a872d0d72 0xd9c1fb85b50c16) (w 0x6340c586b1109a 0x350614f8d409c4f 0x2d6e0c7818b16b5 0x66a6d9c5f91b65)) (q (w 0x311404b880d0ca6 0x22845118c1d1c3a 0x20941548373154a 0x1ff44f481991c4e) (w 0x20b441587b90ec6 0x5434086b9106e 0x239c46580110016 0x63c35785b50c16))))) (q (q (q (q (w 0x66e39686950316 0xdcc67f848d1855 0x20ac4f4818b0d5e 0x1a54396867f0d72) (w 0x209417b8830988b 0x66c45e868d188a 0x1fac47887e51b06 0x6240ee88231b66)) (q (w 0x66e008800b002a 0x30aa3f2c2fd1061 0x33fc622c48d0d16 0xdcc35c882b13d2) (w 0x66c5d487e5104a 0x1cb46d987eb0cfe 0x1fc40c488f10d2a 0x23b40ee88230d5e))) (q (q (w 0x62c00880150016 0x208c35785b50c2a 0x63c0c588ed03ba 0x66e00a80110016) (w 0x2134412837316bd 0x2c0c6801506ce 0x1f960c586af0022 0x1334269855f11b1)) (q (w 0x1b54315862d097e 0x1a3c6158cef0c2a 0x238411881891752 0x54008800b0fe2) (w 0x27dc38444d38dae 0x19f435e869513ef 0x12342698b5f1753 0x1abc2da860b0fca)))) (q (q (q (w 0x66c399818f0316 0x4422d419b91c2 0x23520c7c18f0316 0x1fdc0cd845b897a) (w 0x54008800b0fe2 0x22f434982d28337 0x6240c6831d065a 0x1f9622d87f089a7)) (q (w 0x33fe00a80110016 0x14646c1c44309d1 0x2e2437189bf139e 0x27444f4882513de) (w 0x20ac69e84b30f92 0x142c22e8837105a 0x1af45d48a5f0d72 0x239c465867d09a6))) (q (q (w 0x54005848d094e 0x387639686950022 0x23b43458d351565 0x54005848d1c3a) (w 0x1b246224ab38022 0x1b3c69a843a988b 0x325a70ec48d0cba 0x12fc46c852b1a7a)) (q (w 0x2acc40f8d211c3a 0x2c3fb82310456 0x225a559c011002a 0x20941b883730ffe) (w 0x6345598367109a 0x2c00a87f70316 0x1fbc29047ff8022 0x2d6c20987fe8a43)))))) (q (q (q (q (q (w 0x1fc44708cff0d5e 0x16fc00a80110016 0xde45d447ef8336 0x12d429589ef11e2) (w 0x12fc46c848d1b2e 0x182c2df800b0e66 0x23622d4c4a70b52 0x16a447684bf0ea2)) (q (w 0x66c2d588e10fee 0x4400587f10fde 0x543f8845b002a 0x1b9a0cdc0110016) (w 0x35e222dc49d09ba 0x16a60c4818d0602 0x542d5c4bd0fe1 0x12d23f7c0110016))) (q (q (w 0x1acc0658d3d19aa 0x15e422d47ff891a 0x103c3de445b87f2 0x131404c848b000a) (w 0x15b447388cb0aea 0x1cfc6824099900a 0x1aec3558d210a56 0x2645c486e5103e)) (q (w 0xfec0cf845b0db6 0x1d8c3fe89d1143a 0x21fc41b882d1056 0x23b439984d30d72) (w 0xaa425f88d90ea2 0x8c411587ff104a 0x208c3fb86970b2e 0x1a0400880150016)))) (q (q (q (w 0x23440cd85c10ada 0x23b43558c448133 0x543968733103e 0x2342115c0110016) (w 0x1aac61543fb8b8e 0x2e24372881f0d76 0x1234269849f09ba 0x4400a800b0456)) (q (w 0x12fc46c440f8d02 0x1fc420788ed0db2 0x4400a800b091a 0xfec35c882d13a2) (w 0x1a0404c88dd0d1e 0x208c115819b0d2e 0x4400580150fee 0x13dc27c83628133))) (q (q (w 0x29b41698d3711b2 0x89404c88bd0d26 0x208c1188189031a 0x266008800b002a) (w 0x1a5c3968c190d71 0x30f450a42258b92 0x1cb41b982250d72 0x2aea112c1c30d2e)) (q (w 0x1482115c6c90e72 0x1fbc04c43fb8c1a 0x11ac08181388133 0x54255841d0866) (w 0x4fa081c2310022 0x12fc468413988d6 0x375422dc8d9081f 0x574081448b8132))))) (q (q (q (q (w 0x4420e846115f2 0x27bc0b0852d0962 0x165c04c800b112e 0x40e20788d9094e) (w 0xb7445c80ad0bbd 0x1ae441b87b9078e 0x5e41c288d10b8e 0x1c9420788d90206)) (q (w 0x1a0415486a50132 0x1072081c48b11da 0x446cb815d88c2 0x5e43a1852b0ace) (w 0x207c22d86ab0132 0x4400580150206 0x1f92081ccff0b2e 0x40c41282fb1062))) (q (q (w 0x264008800b002a 0x26417f8d788207 0x6340c48103117a 0x6240c68d788207) (w 0xb720c6c8bd05fe 0x14ac2b3440f9952 0xbec418445b8e86 0x1e946ad87aa8917)) (q (w 0x13e424e44ab8552 0x134e2248562898b 0x148c2bac4eb0ac5 0x13d4275843a8af3) (w 0x1ef60628a5a8bbf 0x1fbe154832d1a89 0xf92418c68f0941 0x364a44bc3df1476)))) (q (q (q (w 0x232e17e86630cb6 0x217a46ec1791409 0x2674371485f8296 0xfda473c33b0502) (w 0x12cc6a680bf150e 0x2676339865f0cce 0x281605e80c71045 0x296e02e80631045)) (q (w 0x2a1e39f84f91a1d 0x1b9e3e289d10dcd 0x12a2559c9d11861 0x2bae51e89d115d6) (w 0x2aca0a9c15315f5 0x52c1dc4ab3947a 0x104c3f14afb850a 0x70c2b685ba8fc7))) (q (q (w 0x1b1e36384a08b77 0x1272615c1c305c1 0x14dc6944c318066 0x1a141968ac0987b) (w 0xac5c38c309583 0x2ed41548ac0970f 0xadc11a4c45927e 0x378c4ca45ef8bde)) (q (w 0xcb45708ab2992f 0x1b644de4ca9905a 0x1fb44864ca99952 0x16fc70185d30ade) (w 0xc644934cd5930e 0x33fe33e8681137a 0x148c6d58e111595 0x3416347848d0a52))))))))) (q (q (q (q (q (q (q (q (w 0x335448681ad103d 0x144266ac9870ba6 0x33fc68286b91a7a 0x2be2687c4bf1342) (w 0x12fc4d080bf1a0a 0x261c7018cd50d5e 0x2be4687898695f3 0x335625f89a095f3)) (q (w 0x159c27584f51c11 0x28ec5a74d0f8ac6 0x3ec0d581af01c6 0x22d44938163027e) (w 0xccc57c88d71952 0x224c67f81910e66 0x382436c89bd09f2 0x380c69e893f1a6a))) (q (q (w 0x29423588f11916 0x13ac6d58415103e 0x12cc33584b1093e 0x128401987dd1a0a) (w 0x23a57cc48d0d1e 0xbfc03383d91972 0x39407185670606 0x11ac57c895502f2)) (q (w 0x322c6d58e09082a 0x23c468284eb0962 0x160c3638d35093e 0x128401987dd0b12) (w 0x261a20ac68f091a 0x16264d08583897e 0x119c6d54415882a 0x123464584b50996)))) (q (q (q (w 0x11b425748f18d5e 0x12c257cc6af0b66 0x300a654c46908da 0x13cc0064c0381a2) (w 0x329408c4cb98a06 0x224c4aa84f302da 0x20b45598339065a 0x9244de87310d72)) (q (w 0x249c0da868b044e 0xcc26e8b5d0942 0x32c3ee8c310a22 0x19fc2468191018a) (w 0xbe475802f1356 0x2c6e35784131635 0x30c427a84eb0019 0x268458d87dd194b))) (q (q (w 0x2eb2017c48d005e 0x6d423084690bba 0x128429486931012 0x12343ee8033194a) (w 0x32c5034bad805e 0x20dc4158791100a 0x2f1c33f87310d72 0x33fe34584a0940f)) (q (w 0x12344938a07137a 0xbc475890d1356 0xcc00d8bad1342 0xbe3ee803316ba) (w 0x23ae0dc869318c9 0x78a503c415091a 0xc143a6884d1642 0x1514224813102c2))))) (q (q (q (q (w 0x12cc26584671596 0x196c331868b096a 0x38c0738c310942 0x934019802b091a) (w 0x2d740da82230486 0xbc2a48a070066 0x14a449c41b5882a 0x78e2468ca50942)) (q (w 0x12340f18ba70371 0x6e401988ea8373 0x123401781b51342 0x13ac686402f882a) (w 0x353a0dac48d0a46 0xea43998c4503aa 0x4840a1817312aa 0x207c20e80a50202))) (q (q (w 0x287449f41b9916a 0xce440187631196 0x47c2b688930afe 0x3c20c8a291366) (w 0x9241258bb90372 0x119c2968223044e 0x12d425989270376 0x196c33186930932)) (q (w 0xfe44d5867f0322 0x123436c89bd0066 0xcc2468c65036a 0xbc01987dd0b12) (w 0x10410a41b5882a 0x176420c81d7096a 0x13e466a41b98d5e 0x249c55983391126)))) (q (q (q (w 0x127425084dd0d26 0x12340c886b9105a 0x6d45dc89870cfe 0x35620ebc4151356) (w 0x15e456541e389ea 0x26840bc8b3903c6 0x1c8c399873112aa 0x2f9c66a41d783ae)) (q (w 0x6d44c381d7137a 0x90e2468cfe83af 0x137461887dd03f5 0xb0c3b188450dca) (w 0x2c343498927065a 0x19fc0c88955177e 0x90e12189bd1356 0x6e45db8c031999))) (q (q (w 0x754121829f05f2 0x19342888bc70bb2 0x6d424681d70ca2 0x25a2017c415005e) (w 0xbc64b41b58ade 0x6e65f186b8805f 0x75e08d8af30241 0x90e199814f0771)) (q (w 0x20b457584231259 0x148c694424b8d72 0x108e279849e882b 0x15b446f81c314b9) (w 0x28e44de44998b8a 0x1626196832b1126 0x12a424c83fd0955 0x348a1fec6a50552)))))) (q (q (q (q (q (w 0x117438444998d26 0xe44f487551a92 0x139c3e18023014e 0xed45608ac31a8a) (w 0x1af41548a7b100e 0x1a1439483730d42 0xb45e447558666 0x131467180eb093e)) (q (w 0x351a465c16f09f2 0x1cfc61348eb8296 0x24e605f84b4925b 0x281e21484330a11) (w 0x352a514c50b0f3d 0x5742584a5d8802 0x2bce33b8a0e9597 0x2cd213bc2770111))) (q (q (w 0xde45464b218a5e 0x2cd618683aa951b 0x341a5d6c4f5171d 0xa1442f4bb782ee) (w 0x32405f883890bf 0x1fce3f985509793 0x322c06980cf1c31 0x34246ac8b8e819f)) (q (w 0x3832069cdd91672 0x15a42918be388f2 0x2ce45d64be78ac6 0x2eb65f384eb17ce) (w 0x2eb206ac6b301a9 0x1eba5f3c74b02f2 0x2f9c48c4c0380b2 0x10642224be7985a)))) (q (q (q (w 0x325e156880c988b 0x34ea666cd1b0acd 0x1b525eac16d17aa 0x136618d867909b2) (w 0xa8c48f8c0310b1 0x1b5645e8279165e 0x87e1488acd043d 0x2eb2418c48d1061)) (q (w 0x12fc566c91b148e 0x23160a588c4975b 0x2e3a601c2bb0149 0x19e266ac68f1c26) (w 0x128426688f1013a 0x1abc347848d093e 0x1abc3f1409d8ade 0x36ac2fd89b6899b))) (q (q (w 0x2742668b8f0fc7 0x23cc3f68d991072 0x245c70285d30ade 0x2f4434785bf117a) (w 0x23c6004809c8fdb 0x123404e8dab0941 0x31fc21b409d8d1e 0x10146d58bc9013a)) (q (w 0x20c4357848d117a 0x279204ec5d5099a 0x12fc48d44379c46 0x2f4625f891693cb) (w 0x124e249892b0839 0x9da2f4c82f0bd1 0x1a3c203427788e2 0x31fe3a8891a88e3))))) (q (q (q (q (w 0x1acc6624d05897e 0x2064027841a998b 0x341e2758be29033 0x2d5a686c6af1b2d) (w 0x2f0446b4d3b8e82 0x341c48d4d4b8cfa 0x274c4e44d0797a2 0x356e23284611ab3)) (q (w 0x127a5fcc37317f1 0x2e226c9c49d08e2 0x366633e8695105e 0x2494712816301a5) (w 0x1bec31586f69c0b 0x14dc29e8b8e8c57 0x87e3a3821e9c1b 0x384635580a31add))) (q (q (w 0x358639e86ab1ac1 0x135a708c73d1c21 0x1aac60944d78852 0x25be4b788d29827) (w 0x304e30d853b1825 0x25ba266c5d50999 0x24445c781430bfe 0x34246ec80d31136)) (q (w 0x246c4c88e051baa 0x247448b85cd17a2 0x34e36b8bcf1c4a 0x14ac6ec8be30abd) (w 0x279439c8e251a12 0x34e48b80d3124e 0x157e2b38d070ac5 0x34ca4b7c6ab162d)))) (q (q (q (w 0x3441764be38832 0x2d3a683c6b30572 0x3942af830307b2 0x352c1138911148e) (w 0x13e439288790202 0x29436c849f124a 0xf6609185491072 0xf144888bc11b31)) (q (w 0x3942af813f0e4a 0x3d40b1892509ba 0x29444d86d9093e 0x11ac5cc883907b2) (w 0x10740ae84290866 0x12cc32d866b0d5e 0x243c3f6848d0962 0x352c488415d9a7a))) (q (q (w 0x1c8c43c874b07b3 0x157c44d8925098a 0x36c0628751005a 0x34f4487815d1792) (w 0x8cc5e4415d8fda 0x2d3e1c28a5e9073 0x2444684c37914bd 0x2d3c48781fb0ec2)) (q (w 0x1274492865b197e 0x20e411986d918ca 0x33545c7889b09ea 0x142c29485230a5a) (w 0x5763f6848d02ba 0x2f3c1128be71221 0x14a448f8cd5121e 0x2f8c5b088f3088a))))))) (q (q (q (q (q (q (w 0x32402e8045153a 0x5763f6848d02ba 0x1c8c3a183d910f1 0x157c48784f9124a) (w 0x32c41c889b0ea2 0x2e042958d2101b6 0x1fb4246815d124e 0x246a0aecbd11236)) (q (w 0x352c43c41fb97a2 0x1ac38342258e66 0x246c0bb80eb060a 0x243c11283ad097e) (w 0x49c26480f287b3 0x1dcc3ad8079025a 0x9f45d583310f36 0x41c1ec88590296))) (q (q (w 0xb7415682af044a 0x1ae441b87b90eee 0x244c39983710c8a 0x243c34d801b1242) (w 0x65448e40f38cfa 0x247c140809d0372 0xab415781c3101a 0x248448982dd05b2)) (q (w 0x1a6c35c88370f72 0x1d045d641278fda 0x1640938385124e 0x24440b680eb13e6) (w 0x19f40ae87ed01e6 0x243c0568bc90036 0x49e062889b0196 0xd442408e231741)))) (q (q (q (w 0x1d0436a83e10126 0xd9c1c289270d56 0x20dc3c889f3117a 0x24440b680eb0d72) (w 0x2b4062889b01e6 0x243c34d867d02ba 0x216403587ed0196 0x15f2035cbc9024e)) (q (w 0x27448e81950bea 0xabc0e1880d123e 0xb7416c8657055a 0x20b43dc87fd00d6) (w 0x3ac4f986b9106e 0x6c490891302da 0x244433e890f0d36 0x31444d87ed01e6))) (q (q (w 0x5740568bc90196 0x1b8c2fa891c80d7 0x203448f833b013a 0x195415682af0386) (w 0x1ee44e882dd05b2 0x244c35c8837105a 0x243c34d87ed1242 0x12fc523409d8cfa)) (q (w 0x14ac3a1855e824f 0x2741c2892713ca 0x21e409380eb13e6 0x2444487801b00d6) (w 0x31444d87ed01e6 0x5740568bc90196 0x1c8c3988acc80d7 0x2b40ae80f300d6))))) (q (q (q (q (w 0x31444d80cb1792 0x3414492406b8fda 0x7ea035c91700d6 0x276246806b1702) (w 0x245c5e78ce913c9 0x1b2c079c67d124a 0x12346d8849b1b56 0x2f3c33e89250cf6)) (q (w 0x3cc27b89e4824f 0x199433e8925122e 0x1ac093848d17da 0x24945e88c7e81e7) (w 0x1a5441589e91382 0x243c04e8927070a 0x140459180d2824f 0x58407141fb8d16))) (q (q (w 0x24946a482819222 0x226c706853d03f6 0x574246850b024e 0x20ac4f4890f00d6) (w 0x249c34a80f30d72 0x201a19dc7ed013a 0x13740a181571782 0xf6632d849f01c6)) (q (w 0x249448b86d913c9 0x243c0ae828107b2 0x12cc04e892701e6 0xa06035848d0676) (w 0x264427b8cb501a5 0x1d2c56640d39236 0x1bda1ecc91b1222 0x249418e899109ee)))) (q (q (q (w 0x296443c822511ae 0x49c28a891b07b2 0x196c33282811136 0x243c35c833b0966) (w 0x1fb4035815d091a 0x3cc04e89270d2a 0x1b2c5e880d2824f 0x34e24681fb171e)) (q (w 0x7ee28587ed1a11 0x57448882fb01cd 0x7ec493422580d6 0xa0651b887883f7) (w 0xa0419984e51b31 0x1fb40ae81fb1136 0x2fb40698925044a 0x34f4035848d0d66))) (q (q (w 0x7ee04e8927024e 0x21e45e0814711a5 0x246c5078a591136 0x34c492822503f6) (w 0x123409386b317da 0x249c3f6806b02ba 0x249a04ec0f3013a 0x246c1ec8b810e5a)) (q (w 0x34e246806b013a 0x24944938c91086d 0x1c8c06987310e56 0x1ae035848d013a) (w 0x1e6a04ec0fb17bd 0x1d2c0f140d384c2 0x49e33e81fe81e7 0x32420aec741185d)))))) (q (q (q (q (q (w 0x9d454c41fb8e72 0x7fe364871b1686 0x7fa112c1710ac1 0x1ca0ffc68b0e72) (w 0xf22039c075098a 0x9146ca427586e6 0x328c1784281861a 0x17640ea877b0b6e)) (q (w 0x1a64664433b8d62 0x10de0ee898487b3 0x19fc3148b6d1281 0x294435c864b0c8e) (w 0x1f0c3e389cd13d2 0xdac3ac44c98d32 0x125c369455f86ea 0xb3c171875e892f))) (q (q (w 0x34420d42e38562 0x25a42da82f108d2 0x124433c8317001e 0x1a44358856f0562) (w 0x19e418d831305c6 0xac42b786b10922 0x33b411a42e38d22 0x54348856f03b6)) (q (w 0x94416941db85c6 0x355c34881af0b1a 0x1ac400a82e303b6 0x36ca0edc2b10ade) (w 0x1a4467642e38312 0x36ac55e80128627 0xbc418b8679091e 0xac42d8841b009a)))) (q (q (q (w 0x313c18982350d22 0x185c358818f0ade 0x164457183f0862f 0x15f62d588228637) (w 0x16e40ef831b0362 0x15bc34881db062e 0xc6a18bc6b1031e 0x16cc0ef83f30362)) (q (w 0x76c348856f0b6a 0x63e18b86b1031e 0x76c18d8ad316b9 0x76e348856f031e) (w 0xb8c4b28c8914d9 0x19e40ed818b0462 0x15bc158818f091a 0x17b20edc6910d62))) (q (q (w 0x76c118c6b10832 0x63e2ea856f031e 0xac456c8ad50731 0x21940a588a883b7) (w 0x1a3c6d5858a85c7 0xfb41f78820862f 0x184440b87bb0f26 0x130c12d8443047a)) (q (w 0x2e2463687f908ba 0x21142e187090766 0x28f43b189e90f8a 0x1b5c34a872d0f4a) (w 0xc6e19686bd0cfa 0x96c22e84c31529 0x1a541d985c30e12 0x20ac4f488370f92))))) (q (q (q (q (w 0x31b422186d70ff2 0xcb45c487250d7a 0xe6641689d10cfa 0xfb627584f517fd) (w 0x90a1f7c2b71475 0x58c3ed4243850a 0x1ae467e82d88b6f 0x1a6c33e8725070a)) (q (w 0x2fc42218a928bdb 0x1a5433e8d990dc6 0x1b9426186bd0e4a 0x274441b87c90d7a) (w 0x1ae441589e9105a 0x297c22e867d0d2a 0xf32308c7331752 0x177c46e43cd8182))) (q (q (w 0x234425f88d90a56 0x238430a8b5b0826 0x2c00887e50206 0xb7a2efc38b002a) (w 0x1b8a322c2dd199e 0x8f619883b3047a 0xccc1d989fb1711 0x35fa33cc72906e6)) (q (w 0x1d046f6467b8e7a 0x1b4e27b8dee8d97 0x2812313c7430c4d 0x1a4c51346d58196) (w 0x35629680d48def 0x1bf204ec2bb0139 0x59c6c746fd8d26 0x1dce3488cd28ec3)))) (q (q (q (w 0x116a3ddc7391895 0x1b3c4b5445b82f2 0x1fb6359884c8fcb 0x24e2251c6a10945) (w 0x14ec6ad4817892a 0x49e39281269043 0x34b2311c73d0c45 0x1ce46e8473d8e8e)) (q (w 0x21363568c3a9073 0x2ea2379c6850de5 0x104c57c48598e4a 0x33e35780ce90f3) (w 0x207244dc53b1ab1 0xaa401b481d8bc6 0x22f66308cde806f 0x331a479c7471bb9))) (q (q (w 0x1a5c2f2490f8022 0x24463428ab28bcb 0x76a489c7291b31 0x1a4416941db98c2) (w 0x246e3418aea922f 0x352a2ddc5c50b75 0x2fb431a491d8e66 0x247e2e2893a8c6b)) (q (w 0x2da184c5c50611 0x1a8c05840b78d4e 0x26142e389b08163 0x26c42e089a88d47) (w 0x24bc2e389369243 0x1d603a81d6924b 0x377a493c5e11bc1 0x26c249cc73f0d9e)))))))) (q (q (q (q (q (q (q (w 0x290c5d0493b8b92 0x26452149418d5a 0x29bc55349698bbe 0x26465df895492d7) (w 0x19b456482690b69 0x11e423942698d52 0x2f842e38b1888e7 0x220c2e3888a93cb)) (q (w 0x26142e9890a93f7 0x289e1118b74940b 0xfcc1fa8d691049 0x265c46f8998946f) (w 0x1afc26186e49477 0x291e60d81ee8d7f 0x29be05f80c91051 0x12ac00f801d0881))) (q (q (w 0x70c1318a1d03e2 0x7e0cc856d0552 0x1106355852b1a99 0x12ae27584f51631) (w 0x351a549c74519e9 0x134c59b4aa7829e 0x5c467344d38a5a 0x7744c6417189fe)) (q (w 0x10a46b28d169567 0x170a564c66f0cca 0x52c1bc8b971432 0x290418e8355129a) (w 0x2b24285852d115a 0x21a435d86c91366 0x22fa50ccab302e2 0xde45d585bf1aee)))) (q (q (q (w 0xd244a6872d0296 0x2f1c520831d06aa 0x14b429588ad1366 0x2acc0b8886911c2) (w 0x28645198507179e 0x2f120b8c4ff1b5a 0x5c45f083498a52 0x1d1455984ff1bb2)) (q (w 0x116422b85a682e3 0x115e06b8d4e86ab 0x26bc28084f113c9 0x3fc3a3863b08ca) (w 0xa7c64e85bf0bf2 0x19640aa40ff91ca 0x1cfc09d807703c6 0xb1203bc53302c6))) (q (q (w 0x4ee15482dd16ce 0x55222cc5270ae9 0x20842b3446588f2 0x158c224856689ff) (w 0x149e51f88088a0f 0x2c422bac17718f1 0x101441845a78ba2 0x272a4d7cbc3117f)) (q (w 0x20dc41587b9100a 0x27961c288b29397 0x3aa50cca7919f1 0x294c1e44a3382c6) (w 0xf261d68c410d72 0x5063dc87c90281 0xf8a51fc4bf1309 0x2c2520c29f0606))))) (q (q (q (q (w 0x2f44d340b19932 0x2ace25e8984934f 0x2cb2564c31d1755 0x233c566cb990cee) (w 0x269e4d3893c919f 0x1a0450e8d9f1445 0x17c02d881a95d7 0x2c463a08c2695f3)) (q (w 0x2c8e06480bf1035 0x2c8c59bcab31325 0x29841d3876096b7 0x1d7c52e815501f6) (w 0x1f8453487db0922 0xbfc17b848315f2 0x26f207dc16301c6 0x1de1b3837300ee))) (q (q (w 0x261425e8dc51325 0xe9e3c687af1362 0x12623afc1af05a5 0x38c57c80fb09f2) (w 0x1d7c03940fb82c6 0xb409089db0cee 0x224426284f90436 0x1f1c1d98aa7063a)) (q (w 0x3ec4368285074e 0x1e24071807700a6 0xc0448582ff12a6 0x264a039c1630d26) (w 0x261403980c5097a 0x11642328a6880e7 0x1c8c3ef899103c6 0x1ce0b182ff00e6)))) (q (q (q (w 0x1de24784eb1425 0x13d407dca6d166d 0xa9613582a4874f 0x18fc32085850c11) (w 0x274c6e984a1054a 0x14bc30d86c30e3a 0x168a152c4790e7e 0x306435c864b0c92)) (q (w 0x36a2232c1c30d36 0x2b459182d9135e 0x2efc23284090962 0x12660e1869b137a) (w 0x2c6c29489b1054a 0xdc45598993091a 0x254c4858a051166 0x1e2417f830100e6))) (q (q (w 0xe9c0aa869305ee 0xa92039c99f00ee 0xe9c0aa869305ae 0x2dc2152c12300ee) (w 0x31c57f8d79170e 0x1ab40ed82b1134e 0x1a4c47682a5127a 0x267c07d84f90eca)) (q (w 0x233c07242a580e6 0x267c34981631466 0x2c94666458580e6 0x14bc15281790e86) (w 0x1dc1d3815511da 0x16144598073133e 0x3ac5668b5a854b 0x168e039869301ca)))))) (q (q (q (q (q (w 0x2c6c49e84991361 0x13244c98d3d091a 0x1f7c436837911d6 0x5e40bb855512a6) (w 0x281415289bd0b46 0xe9c0aa82bf1216 0x22cc07d899f00ee 0x248446942a58b0a)) (q (w 0x12664a989771786 0x26f43558c7b1391 0x1574513883f0932 0x51458d88ed02f2) (w 0x14a4448857510da 0x51618e8ab31326 0x34040a28a1901d5 0x2d74246852907d2))) (q (q (w 0x22cc1528ab31326 0x3ec27c80730b0a 0x267c03b83a702aa 0x369a039ca3f0d26) (w 0xae3498b990056 0xc7407dc14311f5 0xa960af83cc828b 0x369a1d3c65d18f9)) (q (w 0xac453b43cd8cc2 0x132617f88ba8933 0x125605f84951701 0x1a6c35c8a5311d5) (w 0x15b4611457586e2 0x26322c2c67f0b82 0x1b9c1dc45a3831e 0x17d613f83310bea)))) (q (q (q (w 0xf6a324c4030939 0xa7414943db96f6 0xa7633085268527 0x33ba293c3731815) (w 0x30b448c46e78d1e 0x1374489406b80d6 0x1d863a08a408ebf 0xb623c4c7411955)) (q (w 0x70c2e48c1918c6 0x1f6e41b87b906e6 0x89241fc4470939 0x4e420e422589f2) (w 0x12209ccbe5018a 0x28844c4404988d6 0xb5646a82d5119f 0x168e50186970b45))) (q (q (w 0x6fc3dc8791148d 0x37c423f8c509233 0x2652490c7230ad2 0x264c62887251642) (w 0x1c8c49084f709ea 0x1c942ac89929243 0x123c32c8d11132a 0x28844c4892109d6)) (q (w 0x23cc37a46598e46 0x264c6b989888deb 0x19644a387330e6e 0x24862e389788cb3) (w 0x1c74140c2810c7d 0x3144297861b08f2 0x17e455d84ed09f6 0x25de36488d519d2))))) (q (q (q (q (w 0xa062ff82810df1 0x223a264c4c900d5 0x1aa430a856f0baa 0xf8c1d08b3a8df3) (w 0x149446e43a185f6 0x1aa4d3c4eb111f 0x5e432c49af94e2 0x30e464a804a93a7)) (q (w 0x1cac4ca88d50d16 0x150a4edc9d31312 0x34ec1cb86ef1b72 0x5fc3118615165e) (w 0x1bc46de45438d92 0x31443648d1b0dea 0x276c345850109e2 0x274c4c4872b132a))) (q (q (w 0x1aa311c8d50e46 0x188c47f8a2d05aa 0x1bd42f885f91316 0x150c4c686c91a36) (w 0x274c4c4872b132a 0x314434588d50e46 0xb564ed850109e2 0xb541de87bb0715)) (q (w 0x265432c88d50d16 0xb564e989890e56 0x150e265850118a1 0xb54498867b1246) (w 0x2624395899513b6 0xeb452442d593a6 0x196416a89930e62 0x155c2aa828085ab)))) (q (q (q (w 0x18541ff8b5718a2 0x1b2446a817f1272 0x13b426d8bdc8503 0x16ea1ffc6c90a4a) (w 0x29342f88bb317d2 0x25dc4c586c91422 0x23fc3468281131a 0x13b427d8c5089b7)) (q (w 0x23541ce8a651a62 0x17c4583439d86b2 0xec427b8d750f8a 0x19fc0a184db063a) (w 0xa044c6856d1242 0xdc44bb898b0cb2 0x1cdc4c4839d114e 0x1cb44ca87331326))) (q (q (w 0x136e16a89470e46 0x36dc2abc18118a1 0x1f143fe857b07f2 0x299c2f8831d0762) (w 0x19fc0a184f71aea 0xa044c6856d1242 0x26544bb898b0cb2 0x264c39b89890e5a)) (q (w 0x1c8c16a89470e66 0xdc446a84db193e 0x1cdc4c4839d114e 0x1cb44ca87331326) (w 0xa0616a89470e46 0x327c27b8dd90aad 0x264c39b898911aa 0x251c39689950e66))))))) (q (q (q (q (q (w 0x218a1cec06b05aa 0xe7447f828502ee 0x262403586590502 0xa0616a89470e6e) (w 0x250430e8a9f1499 0xd641408931169a 0x1c8c46a806b0d1a 0x1b2439b89890cb2)) (q (w 0x1ccc4c9872d132a 0x3142140c2d5128e 0x8d4698831107fe 0x299c0fd8a571686) (w 0x1c8c46a868b09ee 0x265436487371312 0x251c39989930e5a 0x5bc116435985aa))) (q (q (w 0xa0415f835914ce 0x1cdc4ca89931312 0xb544a3872d0e66 0xa065d5822d8cb2) (w 0x2b3a1a7c34f00d5 0x14bc6284359887e 0x11e4628439d8a4a 0x78c2b1856709d6)) (q (w 0x15bc2ea83128763 0x10fe3a28a6287ff 0x198433482f703b5 0x394032830489b7) (w 0x4dc1a0455781c6 0x2872089c1590226 0xd0209bc7630282 0x8403441418726)))) (q (q (q (w 0x25e2010c2410222 0x13d4324406983ba 0x5660648be28223 0x2b321c9c76500d5) (w 0x325a06dc69301b6 0xbdc6bc457b855e 0x1c9c4f545bb8562 0x9b40f346238d7a)) (q (w 0x71412b82668cb3 0x95e1c1825f0c1e 0x183c0e2889504cd 0x158a0e2c38304be) (w 0x127212fc17309f2 0x99e26e86df0e22 0x1ea233dcdf90e41 0x1a6c4ef82df04ba))) (q (q (w 0x14d4694425d8552 0x340458646df8d56 0x1c9441746ef8d26 0x114c3044711824e) (w 0x17a639285e888a7 0x1c8634083390e21 0x1c9e34c86971319 0x1d963a5817903c5)) (q (w 0x1d2c3f28d311631 0x2e6c54189d68f53 0x21aa3ddc65b0cce 0x218403ec07d015a) (w 0x13742738777176e 0x1c944e089ed109e 0x8dc45289870a3a 0xd9c1c3838f0722))))) (q (q (q (w 0x261433e898112ae 0x2ae444186991baa 0x234417d8ac7063a 0x360424f438f8e96) (w 0x1eec1d085ef1946 0x18c431b8633091e 0x37c42b485631632 0x375455c8ac71722)) (q (w 0xa6c52088d105e6 0xbce3a582fb07c6 0x16fc4728a4512b1 0x294423684670d72) (w 0x1b9423c88430ace 0x1c9417984dd0956 0x29044c388fd0d7a 0x2b1c18e838f0f52))) (q (w 0x1a643b2817905f6 0x19f4468874b12f2 0x2c62179cdd5130a 0x5e459c81e30af2) (w 0x2882179c74b05e6 0x2f443542bd857a 0xc3e187884c871f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,2576153253188748146221171624812585),(16,1207024627612819469),(20,515044718533180521813973803150),(21,101167217582213),(23,17047003262),(27,886454532439467932373360123908),(35,113260906135695),(36,15436669071),(37,9408979023550479835298),(39,140203236565127),(40,609136323133350497794323972231),(52,16980295752),(53,1474612),(55,8117490733720645378193),(56,1491011),(57,16912916604),(58,5111711973284187490642955926216848),(59,15101288629),(62,26126494038314827164234851840753696897636944289809),(65,9408771818932743168154),(67,316948317205951512382005288977),(69,392050482392087208750252343332992217874440),(70,68916446482411162749247630),(72,1013406682913554568),(76,1573027),(77,15369732301),(78,118210050646163),(80,108203399286036679835312166),(81,9408979014204631015586),(85,126112335646474244),(88,3456759802611396243640586916833859183545827332),(91,4828255632155160073100154185134072239816556584),(102,100615985537171),(103,8523395679379462021252),(105,14905469169393964777511),(106,123709488029855),(109,828761847373045893),(118,389300641935207681905832873525591345864708),(120,118780872779649556926545964),(121,123708817023136),(124,9039904516195933970589),(125,398655382630074192782304968752),(126,68010157747890537482051728),(127,139103657533545),(129,1335399),(135,38689463569300470649593885),(136,15101173893),(137,3914975527847423274356054047203469),(138,9298154414233064145051),(142,8117414157133750182035),(147,1711437685778645052),(149,1753254225954763819422961832527388271059811970501207703556),(155,71947061712476749553207377256276992041),(156,69521425950593238630138015),(157,3457034776187504008906131758849075242554540052),(158,2596462902913688551228471345864751),(160,7121303503895436451997),(162,467989998837011204140480077872),(169,96718788372538105631416337),(170,1135026966690889852),(172,127008023134343),(174,1148544913472233662),(178,1148524020469325969),(184,1139537164662710374),(189,1153045214564720785),(191,140204712976574),(192,140202833838287),(193,1612345298226036774),(194,1612349146651205670),(195,16443285645),(198,12953346100),(199,127008962437301),(205,12886237286),(208,10773348923201055662084),(217,810742502202318980),(218,8560329707622524969126),(219,1026915284316102788),(220,316948317648849007787722965000),(221,1026919682631049348),(226,70622985924103765355284612605228236847),(228,262460819745340580137078677510),(229,10847144907794660253702),(235,623988277804270929959900651660),(237,74357940782199960312914070),(238,2072663),(240,819750800968704134),(241,140752589529248),(242,1035923583082487942),(243,1035927981531652230),(246,4686035998006323879967),(251,126457663250599),(252,123158255804585),(253,17114833101),(254,1108003719927357575),(255,9408979023552426246306),(256,421969742839352174943318742096617521856516),(260,7646785371613968966628890531782697),(269,990907379360202909),(270,51177630844841242232007917163149148166),(271,1139536612759576738),(272,307041168638452088749330645020),(274,1013431975908974737),(276,123709488038047),(277,140204712960188),(278,14362353750),(279,1693423836420964407),(280,8560329705974398378119),(281,14765072517),(282,102266259734690),(286,7708107969703015867665382482886701),(289,96718788498638893922623505),(291,1153052362061512877),(293,2596457949944826951020524826173481),(299,70622499146272975151635090492348579887),(300,940942028977764200924332826669),(302,421967749342159459622661977496996930535428),(303,1153045214564720797),(305,89767428043307229095829545),(306,11363649242107862032389),(307,881451090740431394915221938217),(308,631425288912419899384035377314),(312,14362091606),(314,792320315454780923692930375697),(315,131402243891334),(318,11806492703663698731025),(320,4340727844093414899406471864746016),(324,32038895664264827462058000),(327,869296994543485073),(329,102266460979345),(332,115457138711701986202050622),(334,9076901592632542290126),(338,101165741252743),(350,106115154313313),(352,1387141674136010772),(355,11363649242107862130708),(356,1153060608197492924),(358,103366442524836),(362,117660697239638),(364,1396149973036613654),(368,11437512780696078565398),(369,8264852992934283845665),(370,1693423835615633463),(371,855785096552431766),(375,7181353014),(377,123708011634760),(388,8783169758512061568340150718996521),(389,130870721258093759498174490),(391,633902377658380191307486478496),(393,1044961022799421613),(395,8707908163813708087502),(396,139103322169525),(397,93394205601230858849075253),(407,96718788228411921164140573),(413,8781690633207967834281),(414,940873120095352198417305051181),(416,869298643609600157),(420,1153045214430683343),(423,139101174472756),(425,9334921801041160978591),(426,1720444885033164879),(427,6789217066326187851933),(428,114852675792889672658165829),(429,139100570427549),(430,9408978992213727133853),(432,1135012671898681519),(438,11806488233050628382752),(451,869299743725289634),(452,869299742987010207),(453,1148524020670759074),(455,106115154313363),(457,9408969986663806894132),(460,933445177628094913627862581301),(462,9408852910117939150934),(463,8523220018653901873302),(464,5192905994554511962463921920819360),(465,124826313813717561127739447),(467,138001058799780),(472,9445746397715602079830),(481,990907377481130045),(483,11437445230550093045801),(484,5111459409032178425056063314534417),(485,77680605182215324253298838),(486,116010826244260),(489,1148557008301646014),(491,118209849221256),(492,17047404663),(493,609138741132487128346504085672),(499,67),(500,122060220784775),(501,123709488226439),(502,1013431426019033128),(503,860288146155643045),(504,887298196832829572),(505,896305396087570564),(506,950348591616016516),(507,124804368744580),(509,172881887584468717800025651669693069017118),(510,255046176163273525740431646761),(511,127008962420909),(515,125358017388676),(517,2596435660675377504125681800609821),(519,6287920874923120068016191146704918),(520,12027664488512367419398),(522,1108009218089869462),(523,10921269704093625294886),(525,117661570228358),(526,126457663250566),(528,93393799678285097522987044),(529,134155117150365),(531,15053020595190753755202),(533,923326993851793540),(535,1148524020133838998),(536,932334193106534532),(538,127008492937366),(539,8322211912),(540,11806488200064943972400),(541,119860593524899),(543,1139534415682732237),(544,1148541614467727495),(546,118210789040263),(549,1153045214564843713),(552,125906229469331),(553,1135037413527888044),(555,7932955736241568268423),(556,1153045214363123871),(557,1148541614467711169),(562,2596462897473263955402327457194025),(568,134703866224772),(569,8781663611061588770958),(579,12349341719),(580,7261870196599025378302320429162534),(581,118210453495971),(585,77078097834466849771413710),(586,140202833797267),(587,74357940935341589365407891),(588,7932928714644005372054),(590,1802436),(593,14093889002891697938487),(594,16846323932),(596,11363649245956354228265),(597,123709890871368),(600,122060220711062),(603,1153060609405583580),(610,15101100189),(612,1148524018724503604),(614,127008962699471),(616,628947897159989211547749826710),(617,9445746393866707402911),(619,1144037465621373086),(620,628949711360505988119847649435),(621,950365086773846166),(623,1010196854899879905402200621122),(628,262472305979671133941301526556),(631,9445746396066401747101),(639,77380661308245835431665824),(643,1153045214564819104),(646,13208332683068297371689),(647,1144031963700273247),(648,17047142519),(649,115457138711704185628008527),(656,2150173131189928875084353894891550),(659,792320315454780923693266034717),(672,1139538264174731440),(673,9335056925524334592086),(675,21270224056100978138143382098443239432),(679,38388006895667805359087654),(681,11843278096073809494024),(683,7084369478403434397841),(684,2072795),(687,14352044306644888551455),(696,15436906723),(698,316947712743041706166929580049),(700,1153045214363574432),(701,262463237633895815541051154436),(702,117657543164036),(704,881448370804924729784841445381),(705,17046683745),(706,4722897967006215872580),(708,9371891814639795150901),(711,1062977070777794724),(714,421971238626495623837783361260723659489286),(721,1031441974559694934),(722,108202919607636518030991401),(723,89464237222577361335427080),(724,12148088995),(725,80273342496855),(726,633893309312767021187264168093),(731,123709756670111),(733,12282405028),(737,14093884496543291547710),(751,140200686117036),(754,4722888959257204826150),(756,38388006990271438637563996),(757,1148524020133937302),(758,38388006927187504051511318),(759,609124836788429574634028155030),(762,316950432715576977328081018912),(763,1639370194458083372),(770,96718788228421267818274845),(771,77380587552798587014054061),(772,1135037413527748780),(776,2576175536713955090868480648921148),(777,115457138711697588155244575),(780,9076843046387410395302),(785,2576175540341175298608779342889020),(786,65894242622850078675615876),(787,1148541613930717359),(788,11437373174605322534943),(789,9335178535360335151292),(791,1031432079156879529),(794,9076834030390988767382),(802,6288274921542192697173355966676998),(804,14765629573),(812,1035932929870848134),(828,314474553190408538990240464925),(829,631423777755140872551546732710),(849,138553901154409),(863,114852675792886372714111036),(865,140752589668497),(867,134156056674469),(869,140201625657503),(870,139103590686889),(873,139103053660256),(874,100615448461398),(876,16980386002),(877,38690238400132502117711932),(878,314474553264218049226603929629),(879,140202431144086),(880,1396163717401862163),(883,129757876101284),(884,9408884439714182652111),(887,968377286327181446),(889,11363757328498919055401),(890,5192923331761572830935764128243874),(891,103366442524819),(892,9408879935012090527912),(894,106115490029746),(899,123706400710796),(902,14093889002892771967038),(903,124826313813698317728014367),(904,38388006990271438637563964),(910,1153061708313116862),(911,7896021713497137275014),(912,38388006990267040322199581),(915,15436791927),(922,37783433390982034291671069),(925,1157565308946088000),(926,9335151500565344010402),(932,10920940888539839766533),(935,93696437024583479422476329),(936,16980386007),(937,1769950938648330244),(938,314474552821352054828417941533),(939,38387195256937462955900969),(940,1751958533056086060),(941,1823994134176776196),(942,284377893893036945809181798646465561298794058120052742),(943,8154032906458754457660),(944,1148524020603625632),(945,3547445),(948,3547409),(949,544759511011577729990475792517),(950,3252503),(952,1008926177124515936),(953,1062975421308903557),(954,3514655),(955,3547423),(957,1071984270166614182),(958,3252517),(959,419247151880939454853230208444748456411142),(960,3186983),(962,8194885800189954724826600075165725),(963,252559716987521837668862312452),(964,1148524019194282141),(966,3449129),(967,3481897),(968,3547433),(969,1769972931565568044),(970,1032478867289171909012273487901),(971,1783483730447679532),(972,126941712344346214680379418),(973,1819512527466643500),(974,1842030525603495980),(975,67103316016394208050987140),(976,123705862897680),(979,15369732306),(982,77078356151936474907369655),(983,10920936392637465042952),(985,3137847),(988,3547447),(990,123709488152735),(991,14942340130748496445506),(992,115457138711701986000461855),(996,3547457),(997,32947139744644019507281964),(998,12728730841903350251586),(999,2150098845719447346883892655210500),(1000,139101174423733),(1001,3318087),(1002,3514697),(1003,1787978535861379090),(1004,126035018231867610875183154),(1005,933473892936837304670130462761),(1006,1144032512986611838),(1007,138551351058559),(1008,15302303891),(1009,9003051565392896573645),(1013,1026900988382969956),(1014,968378385771675814),(1015,2596457949942945193948532864974870),(1016,80273342496840),(1017,21270224038767098501290703002733379606),(1018,3514721),(1019,864771401797632064),(1020,14020660473501886275644),(1022,3416421),(1023,126458267099270),(1024,3481957),(1026,3383655),(1027,314474553190408538990576066592),(1028,134705074331846),(1029,3481959),(1030,2150098843603716459575852614696964),(1033,125909182595229),(1035,135254360244371),(1036,1148544913942167758),(1037,1134987379439861884),(1038,4095636594410358423596),(1039,1143994578694602878),(1040,1153061706769506511),(1041,963850593599782998),(1042,819735405523927094),(1043,1035908187637710950),(1044,1008886589873487968),(1047,1715941834692132968),(1048,15369691332),(1052,9408979002109734609058),(1053,657604719426961424),(1055,14765662413),(1056,14093884498192089227295),(1059,3137845),(1060,8302025738897511932049),(1062,9408884439711967797410),(1066,9408974512256620175567),(1067,69822587354720235020370070),(1068,572025879535616062),(1070,14020097521897922011165),(1071,38388006850631808145678353),(1075,15435874391),(1077,106115154313366),(1081,140204712927394),(1082,70427862038360933633769640),(1084,8560329705974398599375),(1087,4722834890219932000276),(1088,1157533419083047045),(1094,1013416031312748703),(1095,1148541614803345601),(1099,77378373745327715944538272),(1101,9445881514500583710918),(1104,11437553318590417379350),(1105,711649014467035166),(1112,106115490029732),(1115,135802304004277),(1117,9408708773487171616928),(1118,76775866442592694123798678),(1119,15369691269),(1120,1148519070989205558),(1121,316948317205951512382475075613),(1122,38387674885799675508809745),(1123,13909367482122682908708),(1124,864791743903596608),(1125,1099002016485884061),(1126,940903648091924284053753069628),(1127,15034138710),(1129,38387674885799676314124319),(1131,316947712743041708916648173597),(1133,77380587633839737786450082),(1134,1148541614937571521),(1135,13134545706772720951337),(1137,140754468741308),(1138,15436415081),(1139,4237544503313436323884069804129357448800772104),(1140,88517128732700),(1141,96718788228421267012968465),(1143,1693423836555182181),(1144,8523427206779433664659),(1145,76473265890690621108625570),(1149,316948317648849017134846967840),(1154,15302197353),(1156,141304223498304),(1159,626455997522896847766402809991),(1160,126035239624308496091488292),(1161,4686036001856426614844),(1162,8412544059460740776068),(1163,1031427680909017252),(1164,1072091741169988442425332670500),(1165,1032480683002375749970774368297),(1166,445705566861856298027951841309),(1167,8783169831047979680099375392399401),(1170,126456051867702),(1171,114855037223832386125381739),(1173,1108007568822427783),(1174,9408884439714115485872),(1180,140203236532443),(1181,1135033558256918569),(1184,9445881505702342918306),(1185,1134992872366907445),(1192,1153061709118496958),(1196,15301681193),(1198,123708011643016),(1200,887309742778802308),(1201,1153045214430617760),(1202,140203236565158),(1203,93091900318798168300339236),(1204,140200551833772),(1205,77380550686333686760734917),(1206,69823915655402081423270050),(1207,9408839394919600980130),(1208,11437661434119002185778),(1209,4686035992508094652447),(1210,87970997739653),(1217,141304223744096),(1224,1144052856703164542),(1230,125909316911319),(1235,140202833830081),(1239,869298643609600052),(1243,1099008066954502340),(1245,74357719601440902302318798),(1247,96718788228420168440864797),(1248,115457138711705835902058558),(1249,115457138711705834291126303),(1250,1148541614803255489),(1251,9445881521099197178046),(1252,1148536116574019782),(1253,933442456770242035414397665302),(1254,3383607),(1255,14093884498192760234015),(1256,3416445),(1258,16980345042),(1260,127005875314835),(1262,125359358812256),(1263,11437512784544503603222),(1264,11437373172956055117855),(1265,1153061709319864540),(1266,9297870651718048931895),(1267,140202162667679),(1268,3383679),(1271,83021986971678),(1272,9445746390018014355616),(1273,101709120962600),(1274,108203214782563847118823494),(1275,316951037953367157370690273342),(1276,9408979022452780179644),(1277,126454307037212),(1278,936835043887792261),(1279,106113677393950),(1280,55616122338037385077784606),(1281,14362787959),(1283,1135030266232430748),(1284,77380661335267430309839007),(1285,77378373745326614956474527),(1286,2596398512802681696328759917281321),(1287,1108009217821393055),(1289,14765670581),(1290,113945981437170503245029414),(1291,107598124629397786098835497),(1293,2629943),(1294,11363716799950899028004),(1295,316951035850177090650483589142),(1296,1753185),(1297,1387138925356941332),(1298,77380550686333686760472748),(1299,1135012671898640540),(1300,64987363592510298475495519),(1301,3088693),(1302,3984960646211910934569),(1303,104465886945415),(1304,9445804950009323200717),(1306,11806776492018310324256),(1307,7932829615108083712054),(1308,16980263069),(1309,881482829618542753614930550825),(1310,3416373),(1311,16912449633),(1312,1153027620230996128),(1313,1148522920622260386),(1316,963858837386477632),(1317,88521222914112),(1319,88521356574736),(1320,3449209),(1322,1835095),(1323,1153061709319733421),(1324,123705595445384),(1325,963863238788849750),(1326,15369773261),(1327,572025879132880958),(1328,62871669679760696973426833),(1333,9371806280889343991966),(1334,14765711541),(1335,1008924524165496928),(1336,869298644079460514),(1337,106115221397640),(1338,118207634505758),(1340,101167217844371),(1341,316951035850177090650282180640),(1342,2596457951153752716569418014277668),(1343,316950433490457350055700168764),(1344,15034138720),(1346,114856107175521057925709940),(1347,140202833338525),(1348,11437553318590417354790),(1349,128108541542441),(1350,314474553190408538990575878175),(1351,262474118076930293647676858374),(1352,316950433490362739825284775965),(1353,139104060448956),(1354,274854729019115366590001463342),(1355,96718788228421268288020497),(1356,9445881522749001547998),(1357,316951037953259041289128001574),(1358,122060220211335),(1359,1139514621721690274),(1360,107598936367221066481573924),(1361,11437512784544503603238),(1362,11437553318590417379366),(1363,96718788228421267012952081),(1364,5152281742740121736583994464714894),(1365,38388006927208945669283871),(1366,115461676615252667590754366),(1367,89464348029142593159110694),(1368,11437553330685045284895),(1369,16912449623),(1370,114852675801898521180471356),(1371,1040455223410417811),(1372,1013416031312691357),(1373,1153060609606852796),(1374,9003056068993060806852),(1375,2596457951153752788629761435336736),(1376,316950431387276289435437924384),(1377,2596435651003860257737006890876948),(1378,77380034150470326601253037),(1379,77378373745326616365777056),(1380,467980024830055488176655941664),(1381,8486502191235196960902),(1384,633883637795502616463772221585),(1385,108312969494662),(1386,77075810226508334890238102),(1387,1139538264443338916),(1388,1098979476296319149),(1389,125906363785349),(1390,14093889002891697963059),(1391,9445881522749001547966),(1392,16376283229),(1393,1044961022799282309),(1394,89464237222577360865640456),(1395,1108003719926767639),(1396,62870636653085369849487502),(1397,6247244621162348395399592877989894),(1398,15369732229),(1399,123707407655071),(1400,9408947493956987871391),(1401,1108009217821139103),(1402,12349145121),(1403,93696104744499372399837215),(1405,96718788228420167501340689),(1406,7084252354570109820981),(1407,623995531359238163929329189020),(1408,2596403464562838815329111993745430),(1409,1099003668035420366),(1410,126038633730647414276530217),(1412,8302025743298712887456),(1413,314470321470415540720478142508),(1414,16376324292),(1415,657599221734383657),(1416,9408884439712974512304),(1417,1153052362061488304),(1418,106115020071048),(1419,9408947485158948569250),(1420,119860593524808),(1421,1040455223410835663),(1422,1026940575633998021),(1423,118210789040275),(1424,1153061707440578720),(1427,106115355779234),(1428,1139537163991171100),(1429,42208120924935010239861917906332008598),(1430,9002839869819446362245),(1431,1148544911525945506),(1432,115457138711705833821364255),(1433,71939646596753318401589398),(1434,9371806280889344049310),(1436,1153045214095073440),(1438,9371954918371362455710),(1439,1022421581367271574),(1440,8523251547150365376687),(1442,73753182900152591254454440),(1443,107601666485341776270606372),(1444,5152261912727024509377142413590559),(1445,15435898921),(1447,4686036001856560750623),(1448,5152341179579592837036182229729430),(1449,9076843046387410083975),(1450,96718788507646094452588591),(1451,1153061709118496990),(1452,124806919266468),(1454,14430011573),(1455,127558852305022),(1457,8412679160296561352741),(1458,1040457422433992870),(1460,8523224525002509566087),(1461,106115221397654),(1463,106113677393948),(1465,314474553190408551085539557407),(1467,1031425481885761669),(1468,633902378211768997221594579055),(1470,314471832664470944517015724061),(1471,11437373174605322559519),(1473,963870386419851397),(1474,141302344679488),(1476,114852638899398225093468220),(1477,14130782456952109105184),(1478,8301904128514842706080),(1480,1135011022027219100),(1481,118209849327775),(1482,139102583783488),(1483,11806488200064943783967),(1484,134154512572549),(1486,115457138711705835902189630),(1487,9297978754048064987190),(1489,9298194926832661831741),(1490,1134992872836702269),(1491,14094467253),(1493,316948317648849017134981283872),(1495,122060220588179),(1496,42540468463944062138338641748566548644),(1498,1144014365272825887),(1499,140752589652113),(1500,139653278580841),(1501,125354929627166),(1502,125356540239926),(1505,16913301621),(1507,17047535735),(1509,990891434696556676),(1510,819741998432395327),(1513,138553766936681),(1514,77380661164109754017267869),(1515,16979599447),(1516,1153045214430625985),(1517,1032480683002407281767987511332),(1518,9445881522749001416894),(1519,968371787091099795),(1521,1040449725516660871),(1522,122060220399751),(1525,126113435359428612),(1526,1108003719927685270),(1527,886400735277397602011667947561),(1529,981897982156210240),(1530,1387141674270367764),(1531,2596440602763943589762162969780246),(1532,115457138711704186097508407),(1533,633902376256405123706484179104),(1534,9408708775685859311775),(1535,981897982156013608),(1536,7748672788910392995490671335276591),(1537,945858736420995219),(1538,968387732626989206),(1539,114852675792886372512571451),(1540,9408965508355497582782),(1541,96718788372538105765789725),(1542,39553315465867901123831022353452373601292562612230),(1543,120960373522613),(1544,118210453504159),(1545,140204712845519),(1546,96718788507646093580116000),(1547,103366442524832),(1550,11363649248705133297709),(1551,9445795942808659026095),(1552,114852675792881974466060341),(1554,11437841578103627202598),(1556,107598678076773038438522948),(1557,93696104915636158239940630),(1560,14765301893),(1561,96718788498638895130607647),(1562,1148555359436914878),(1563,316951037805730142288381141030),(1564,1148557009576755388),(1566,1108005919286091926),(1567,118203875909655),(1569,130307430326404),(1570,127008022913159),(1571,9298258014618626179228),(1572,74356280566225577106915463),(1574,239480563594219354340567087726833666352938218430808070),(1576,981902380337037398),(1577,2150098845719558045365482201071620),(1578,9408947493957323702462),(1579,93698540142593701881241650),(1580,100615448461384),(1581,3732359546574458861438526541979701),(1582,6198808639032118452264),(1583,97021019962581091720347710),(1586,134155721130116),(1587,9076870068535266394247),(1588,107598678058758090038738980),(1589,9445872513900344737965),(1590,114852675792889672121196597),(1591,1153061707239112815),(1592,88512699531280),(1593,633902378211985201893505482950),(1594,1004420922859913246),(1595,8228216242957416915008),(1597,77380661420849020725223623),(1600,108202698242201285109932073),(1601,9076766459352336187558),(1602,1396198901773951014),(1603,93699942342885263777652774),(1605,8523395679379461947524),(1606,115457138711705835902189662),(1607,1103486374659940518),(1609,106115490029728),(1612,11437445232199360462895),(1613,1153060607593291949),(1614,15436906601),(1616,131407076188294),(1618,123708883902597),(1619,9445795929614452129967),(1620,131406069620886),(1622,126035239624308495621701677),(1623,115461677007078480159449150),(1624,9335178535360133865692),(1625,9445795929614452318384),(1626,1153060609606852828),(1627,1148541614937571488),(1628,121509860581509),(1629,122406174444905658178387972),(1630,123705862881296),(1632,1044961022799061125),(1633,1107986675685277831),(1634,122060220809399),(1637,552159947833511747395621675046),(1640,101165808361605),(1643,9076834030390988685446),(1644,12349145111),(1645,7748504441154345295925724303573032),(1646,93091568245876895357747245),(1648,118209849131143),(1649,12349341831),(1650,69520835582720337681768598),(1653,103366442524850),(1656,135254360244374),(1657,9445602264933595545775),(1659,32038895664264827327799312),(1661,123708011643030),(1663,16980263108),(1664,9002898420463295701126),(1665,945824880326280696908633989159),(1667,968375087236694163),(1669,125906363785385),(1670,127008492937414),(1671,9445768917363543564448),(1673,118209647952019),(1674,16376357019),(1675,74357424408490929508958342),(1676,96718788498638895332106272),(1677,1153061706366836926),(1678,8523251547150365376678),(1679,125906699329705),(1680,17114521759),(1681,16376365203),(1682,633901471001066598317803561132),(1683,1013431976714690720),(1685,9408911461862038323398),(1687,9445881514501254799550),(1688,1153061707440578750),(1690,16376283341),(1691,80273342496865),(1692,633895424932924320242417828000),(1693,1148555359436914881),(1694,14899929271),(1695,1148544913002610895),(1696,1044941228771451043),(1697,1026938374059794518),(1698,2596440602764017399259205999001622),(1700,14093884498192558989367),(1702,1108007568553951367),(1704,999917328669073543),(1705,96718788372538105295929375),(1706,9445777915215942647983),(1710,11363757332347545362452),(1711,63144577348977208758216190448839860274),(1712,631425893818038048723517841570),(1713,93091568047714663261249556),(1714,138003609215111),(1715,16980304029),(1717,140204712960220),(1718,9445804952206936891567),(1719,9445881522749001294014),(1720,140202833797270),(1721,16980385952),(1724,101167217918116),(1725,108314244595845),(1726,71939646596776409689276550),(1729,269902968640626434001976442908),(1730,711647912471830561),(1731,316951036920110767672687640608),(1732,8781690632659889864870),(1733,8264843959344669630517),(1734,67103020796430335752716433),(1736,2596457949944826951000733750911005),(1737,120960373588100),(1739,135254830145734),(1741,1099008615971963085),(1742,4219253766397522424581977686638737),(1744,125358352932996),(1745,11363716799951167463444),(1746,1139516821281841314),(1748,1400689860776198248),(1749,125908712800453),(1750,1153045214564942029),(1751,126037785180420023637155881),(1753,139103724937380),(1754,11363649245956488470569),(1757,9076870067984973611171),(1759,9445746381771073061040),(1760,950363987329343654),(1761,135255031472287),(1763,123709488013469),(1764,139650862686305),(1765,7084410014100092149918),(1766,1144019320927789214),(1767,107598678045244540498288645),(1769,864796144030818462),(1770,16980385985),(1771,1144053406526062688),(1772,16980386011),(1773,9445795937860856701104),(1777,17046683735),(1778,16980385949),(1779,12885614656),(1780,1153060608197492905),(1781,16980385937),(1785,14094456456996113440862),(1786,828750297198477328),(1787,166648580784930822),(1789,1035953271506542656),(1790,125357211328576),(1791,1026906483994468380),(1792,126456722956352),(1793,139653412798569),(1795,11275001896),(1796,1035947775090065607),(1797,12214526006),(1799,1153045214430601409),(1800,77078356084376432981581986),(1802,1679539),(1803,118209782169747),(1804,74357129229031411410845828),(1805,1004372544281444414),(1807,1098979476296319037),(1808,4685909879623765975069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732224 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b617982bd12f5 0xef436e8c6b1309 0xb9c338866306ce 0x1fc442b81df16d2) (w 0x220c17d88d118b2 0x584452851502da 0x32c5cc80e68a3b 0x18c63458069091a)) (q (w 0xbac6bd86631619 0x1b7451083670196 0x145434a8631130a 0x14740ef83ca8c63) (w 0x1a543188c590fe2 0x58445286b105f6 0x28821e5c16d1106 0x1c64337867110ea))) (q (q (w 0x57430a884d0676 0xf2c4c383910e82 0xcee35882fb11a2 0x1bf453883bd1681) (w 0x26121e5c2fb0562 0x1a41ec850f0dba 0xbac1eb898706ce 0x2f44ec80670bd6)) (q (w 0xcec004800f0572 0x5d444183cb00d6 0x1ac4236816102da 0xbec179897b11a2) (w 0x32c5958d3c801f 0x1a439e86b3091a 0x145436e89850d16 0xd9c1c8838d130e)))) (q (q (q (w 0x584452897b11a2 0x31aa19dc16d1106 0x21744c28747121e 0x239435c882d13a2) (w 0x1fc40ec8a2f0bde 0xb9c33886630572 0x23443188c5905d6 0x22944bf869705f6)) (q (w 0x1a040b6888302c2 0x1acc51041d98e56 0x10ba0ecc1d9071b 0x123406587ff03fa) (w 0x7644c38a210d5a 0x25fc34b897b0676 0x2b6c2ee8a2483b3 0xac417583db18b2))) (q (q (w 0xf541de83d1071a 0x1a4c3e886fd15b2 0x76403582b103f2 0x3c15e82fb12f6) (w 0x1aa007c2f312f6 0x8fc16041d991b6 0xaf60ee8988847f 0x4fa160c1dd1315)) (q (w 0x125c00b433b809a 0xf2e32a8c6c871b 0x6643fe826717b5 0x1884209889a84cf) (w 0xf6e198879c87ab 0x246a1e5c3cb0589 0x271a236cb0509ba 0x300224bc6150cda))))) (q (q (q (q (w 0x944304450f8e52 0x177615a82d28a3b 0x38c4ba805b07e9 0x182658d8b028bdf) (w 0x2204035463189d6 0x3465c86488c6f 0x1b761968d5c8c93 0x30823b2c255016d)) (q (w 0x15ec16c47a993a2 0x15ee16b807105ba 0x17da3ddc6211a5d 0x205410c827b141a) (w 0x110c22e87bf152a 0x8666a487090986 0x31b2212c4090849 0x213c5c487f90432))) (q (q (w 0x1af43948137108a 0xaa416b80710d42 0x1aa10cc685065a 0x31460246ef8dde) (w 0x108e24784228f7f 0x31b210cc3730431 0x8623e8c6831542 0x19cc63242198dae)) (q (w 0x189600686248fcb 0x205647b8c5d1215 0x210e4a383331109 0x15ea3d9c7b317f1) (w 0x4c312484d8f72 0x215e18f8a8e8c4b 0x228215dc2bb0719 0x1f421c6c6bd0f66)))) (q (q (q (w 0x1eac3b18801108a 0x1ece19686850586 0x1b8a3e8c3710fdd 0x21d6342833719ba) (w 0x19744048c7b0539 0xb1244ac52b1103 0xaa43aa8b89021a 0x348a44dc3330d0a)) (q (w 0xdcc56148d189f2 0xd3403548db8552 0x23ce23e88f2869b 0x1aa487cdab0935) (w 0x11a454c491b982e 0x2486355853b1392 0x128247ec4bf11f9 0xfb2491c65d0cde))) (q (q (w 0x159e2b385690a5e 0xfb45ff85250ac5 0x159e0f1856708f2 0x23f4480874302f2) (w 0x36941ef4957921a 0x198c052497787c6 0x1ae43d389048cc7 0x1234509806b0d02)) (q (w 0x1a3c1f6849e8f4f 0x123447289051636 0x142c36c8cda91cb 0x27a416e80ad0966) (w 0x20dc41582a90f72 0x284c3d3838500d6 0x2c6c50783ed1132 0x1e9e34d848d0d5e)))))) (q (q (q (q (q (w 0x5bc47b891d10ed 0x283c584889902f2 0x284c24f865b1012 0x14a424686d91216) (w 0x205439988d693a7 0x21dc485867d11ee 0x5e43a58b3893af 0x205448949d993ae)) (q (w 0x39448683c511ee 0x3144f381391a1e 0x276444c81630f7a 0x14a44e984dd09f2) (w 0x123436c890b11ca 0x14ac555890c8273 0x226403588090a16 0xfb43de8a13093e))) (q (q (w 0x1b644858139083a 0xa721e2c8e5091a 0x127c1c2865b1c36 0x4e422083ed121a) (w 0x226424688e5078a 0xa766e3806a8273 0x255c6ea87251215 0x10fe23f843e87db)) (q (w 0x37642958c1317fe 0x1ccc396890b121a 0x17e46d589b69013 0xfb447b48158d1e) (w 0x255c47b43ed9012 0x274e39987251013 0x242c5eb83ed11fd 0x1cac40443ed93a6)))) (q (q (q (w 0xfb61f689010e6e 0x187630e8d6d0e31 0x124a404c15f12e9 0x1aa249c4330a6a) (w 0x1a3c3f142b5856a 0x274e2ff8a928fc7 0x1aa4ecc7471935 0x324c03542ff85fe)) (q (w 0x1aa4f3c33913b7 0xb4403541a38346 0xb3e167806a85a3 0x1aa19fc33f00d5) (w 0xb4c035434b8696 0xb36166806a85a7 0x1aa346c68d00d5 0x1a4403546938d26))) (q (q (w 0xc06180806a8d23 0x1aa0d4c1a900d5 0xbdc03542f585ea 0xac6158806a85ef) (w 0xd7a1b2c2bf06c9 0xacc035435f857e 0xd161a2806a8567 0x1aa1a3c34700d5)) (q (w 0x6bc03541ab8356 0x6c60d8806a835f 0x6ca182c2bf0609 0xafc0dd41b3857e) (w 0xb2e165806a8377 0x1aa4f5ca1300d5 0x2e9c03549ed962a 0x28365ae806a940b))))) (q (q (q (q (w 0x1aa508cad900d5 0x2a7c0354a1395fe 0x2896596806a9433 0x1aa517cad100d5) (w 0xafc5c84a3396b2 0x291e5e5806a948b 0x1aa38fc71f00d5 0x22ec03547e18fc2)) (q (w 0x293668f806a9177 0x1aa529cd0100d5 0xc640354a639a26 0x29966bc806a8633) (w 0x1aa1b0c2bf06c1 0x29b40354a679a16 0x1146228806a94d3 0x1aa0fcc1f900d5))) (q (q (w 0x24540354a6d94f2 0x29c6607806a922b 0x1aa53bcadb00d5 0x18bc03548bd917a) (w 0x29e65c6806a8c5f 0x1aa45bc8b700d5 0xd6c035435786ae 0x1bf637e806a86b7)) (q (w 0x2d1248bc91700d5 0x1dcc0354a83857e 0x2a4e70f806a8ee7 0x1aa2d4c5a900d5) (w 0x33ac03548b19162 0x75e15f81d6952b 0x1aa37bc6f700d5 0xafc493418f831e)))) (q (q (q (w 0x76e0ed806a924f 0x1aa03ac2bf00e9 0x2ddc03543138626 0x247615f891c953f) (w 0x1aa03bc07700d5 0x1cc03544998932 0xe9e1d3806a80e7 0x1aa1e6c3cd00d5)) (q (w 0x16ec035402b8056 0x168e2d1806a8b77 0x155a26dc4db00d5 0x177403542bf857e) (w 0x36e06d806a8aaf 0x1f42035c3ff00d5 0x172452f43ff816a 0x1f4637c898c8bbb))) (q (q (w 0x1c244e0845d0a41 0x105c07045218d7a 0xe043cd40e187c6 0x1d6c3b780b906f6) (w 0xbe44b64005800a 0x17344c688ff1316 0xbe646a85c70ba6 0x49c372844300f9)) (q (w 0x1c1c3bb89d110c6 0x8dc127884f1096 0x229c1b383871382 0x263c16a888d1482) (w 0x2ae4442867d12b6 0xbec563831d0a16 0x265435e83d911aa 0x3cc3a583b1073a))))))) (q (q (q (q (q (q (w 0x1f66ea899302f2 0x1644c688e71615 0x1a3c18388631506 0x2c9c15184e109ce) (w 0xf8c372898b191a 0x1e444e8846d13d2 0x20b441585f106ce 0x1ae43908a5f106e)) (q (w 0x265435e807d11fe 0x142c1ce831d07b2 0x3cc1d88ac7110a 0xb540bc82fb1572) (w 0x19f43a5895b11aa 0xbcc17c8dd51326 0x1f40bc8a7880fb 0x2df203ec98911aa))) (q (q (w 0xd14169424f8d02 0x133c08042d58566 0x1234347890e85f3 0xdee4028c80868b) (w 0xf6a050c64d0141 0x27441e543878646 0x2b021d8c685147a 0xdcc1548abf0aee)) (q (w 0xf2e19686bd0d06 0x28da1edc74b17b1 0x104464044178132 0x297c27083fa8823) (w 0x244a1fdc91310b2 0xfee19983fb09ce 0x201416d86571901 0x1c1e41b882b0f72)))) (q (q (q (w 0x1c2635c89111059 0x36d23b7c67d0672 0x14d438b488d9456 0x2fca473c6ab0d9e) (w 0x321a487c4f509d6 0x33422cec4090b3a 0x19ac168491182ee 0x14ac27f496d8cb6)) (q (w 0x70c352870689ff 0xd9c63785a48e0f 0x28ae4158707100a 0x7060e080b305bd) (w 0x14ac22d844911b9 0x23762e9897888b7 0x1a0434d822d0d72 0xca45474a4191fe))) (q (q (w 0x8763b1821d181a 0x29e6154832b1a89 0x1b9463684430bed 0x25722fbc32d0d0a) (w 0xbfc22881f914b6 0x29743138c509543 0x23544d788cf00ee 0x2ae63a08cf28c4f)) (q (w 0x6bc159838b046a 0x235431382cd059e 0x29221c5c2ff0d1e 0x251c4ed8627897e) (w 0x13744f549db92f2 0x19f42e98a7e9587 0x1af447f822d07b2 0x2b0c53fc979132a))))) (q (q (q (q (w 0x264c18e838b1542 0x29246714ac7869e 0x2a7c4118a7f09ca 0xbfc56386770922) (w 0x221418e838b1542 0x276c1a78993069a 0xd4c505438b928e 0x2bda1a9c74712ee)) (q (w 0x31924bbc9bf1436 0x27bc07249db8922 0x286e5c180e49417 0xb1c46f8025006d) (w 0x235445d40378552 0x1ee424389de91bf 0x1e24520869b106e 0x1e623c4c36711aa))) (q (q (w 0x237a360c3270d82 0x3bc36047898f12 0x65c051880d1326 0x6fc0578aeb16c6) (w 0x1d8c55189df0382 0x290441b8a510f72 0x256c46a898f11fe 0x177c11b83670d36)) (q (w 0x28e1548397114e 0x2214051874117f5 0x3be46a88df0f12 0x23fc2e487d11a85) (w 0xd440518884846f 0x23541ca80ef135e 0x16fc5d840a38bbe 0x92434080a318b6)))) (q (q (q (w 0x26bc1df83bb04a2 0xd9c2ef839501de 0x1a6c16b822d11aa 0x3be4ca87610147) (w 0x1e4417080ad01c1 0x1ae40e188370f72 0xa445978237131a 0x8b446a874107c6)) (q (w 0x23fc051869b05ae 0x22ec07789950d02 0x291a051c99511aa 0x38627b8ce315da) (w 0x3be2288a5b01d5 0x1a4446a88cb119d 0x19f446b89308523 0x38407289930daa))) (q (q (w 0x25e42e984bf1312 0x23fc1c5822d11aa 0x386148888501de 0x48c0708a771435) (w 0x38418e891a81c3 0x288436c898881c3 0x6e433e80ef9326 0x218c2e9828500b2)) (q (w 0x19dc41182a512f2 0xb3c37b81910362 0x1a442d1822d059a 0x23740fa41b98716) (w 0x54c14287c70f1a 0x57c029898910c6 0x8b407280e702c6 0x27bc0dc831d0716)))))) (q (q (q (q (q (w 0x6c645381910362 0x27bc0728163119d 0x20c65c4291914e 0xd8c08a8a7f02ae) (w 0x1bc426e82351326 0x10143b98a7104a2 0xf3416882b30522 0x6e418e81b11466)) (q (w 0xeb434888d503d2 0x18ba041c8a70716 0x27bc0734115880a 0x23fc2288a5b022a) (w 0x33646a240838106 0xc7452d8371054e 0x2934228893105a2 0x168c1168a670356))) (q (q (w 0x3840a1838b0d22 0x19f446b41158106 0x25e444289930ba6 0x233c49888cb0db2) (w 0x8b446a85bb079a 0x23fc041838b0d22 0x154c57d41b1822a 0x5dc431828500b2)) (q (w 0x8b42e984bf1312 0x23fc04180e10716 0x6c60d88191022a 0x3ba0dcc31d12f2) (w 0x15d2077c3ad1086 0x5ac4c988630cfa 0xe2a148c22d06b6 0x174c0d8829101de)))) (q (q (q (w 0x19dc158893112f2 0x45447f81b9059e 0x1a441c5808301c2 0x38615a82ce8107) (w 0x2e2077c0ad081d 0x2a2416c803b055e 0x1db40e185c90e0e 0x20dc3dc8797103a)) (q (w 0x30c2f540b986e6 0x45615382a91262 0x350c18e88c711dd 0x25945fe898b16c6) (w 0xb6c4c681bd165e 0x1a0411688d5078e 0x262a0d8c69b11fe 0x16fc2ea86b9111a))) (q (q (w 0x2ff4628831d1626 0x57459786150a72 0xe5c116874111aa 0x6e634d86810d96) (w 0xec5158533119d 0x1d2404b8193000a 0x263c18e887f0586 0x4540d8874112b6)) (q (w 0x1d8c0e187b905c2 0x172435c88370f22 0x263411686810d36 0x23fc46a84c90372) (w 0xee0b083970ec2 0x9e43d7805912f1 0xec0b28bfd10c6 0x172435c88370f22))))) (q (q (q (q (w 0x8b434d81b9131a 0xe5c3b088ff0d02 0xee46a81610992 0x1ab417d830f0741) (w 0xe5c3b0803b1262 0xee3a088d502c2 0x25e208ac27100f9 0x4544a341658c4e)) (q (w 0x1d240c980048363 0xaa4340887f0586 0x1bcc02b80048373 0xa8c4c987af10c6) (w 0xc741f0822b04f2 0xdc057898b0372 0x20141e382e10382 0x1ee43c887630ffa))) (q (q (w 0x1ae441b882d1056 0x256c4c781c30b92 0xaa4340822d0e82 0x2d8c2f88a8280af) (w 0x1d8c4e882c30dc6 0x6e618e8837105a 0x2c445898d1b18a1 0x1b3c0dc86b90b7e)) (q (w 0xf844c9865d0d76 0x2cbc30a817f138e 0x1d0446a8057131a 0x23fc1548681045a) (w 0x16f4212897880af 0x15fc31f856b08ea 0x742c080250be2 0xb1c57580ab0d52)))) (q (q (q (w 0x185437c898b16c6 0x263405781bd037e 0xf1c0e082dd05b6 0x1ee43b187fd0faa) (w 0x1ae441b882d106a 0xd9c1e08395046e 0xaa418188ff00ae 0x263c26480a30d02)) (q (w 0x1d0437f895b11aa 0x24c401d88a7045a 0x6c44a381651406 0x250c27c899e803b) (w 0x1954371403b865a 0x21ec19c893c80af 0x2ae27b82bc8147 0x201a0b2c7df1321))) (q (q (w 0x1c944d0417f8666 0x1cc44de41b1933e 0x18920d8c1b10e56 0x31220dcc491091e) (w 0x199c62a422b809a 0x9c65218718846f 0xa463768c1f1431 0xa9659c81e317fd)) (q (w 0x1a0433e831900e5 0x21cc4eb88f4855f 0x24344ab8d710196 0x148c152430f9172) (w 0x23dc69e81790e96 0x297c4e1837911ea 0x93c47b42a587da 0xc646b98dd50286)))))))) (q (q (q (q (q (q (q (w 0x23d43d3813886a3 0x242c152850b198a 0x1ae441589e906a2 0xfb443b830f0d2a) (w 0x4e609182af091a 0xa9428c851f09d1 0x20ac4e889e90dca 0x1a5435e86b9105a)) (q (w 0xabc2a488f9120e 0x240c36d85f3020e 0x86c18e849f0d1e 0xfb424684f902de) (w 0x359c48584c507f2 0x1cfc2b342a58272 0x4e40b782a5121a 0x1abc5f283c48273))) (q (q (w 0x354507852d11ea 0x123409c889902c6 0x1cfc698413991ca 0x4e470388fe854b) (w 0xc3e18e89e68273 0x4e609c88fd1201 0x2fb21a8c6811ac5 0x2d453c435b8192)) (q (w 0xde45c5438b86e2 0xf40e443979082 0x72611c8a1c807b 0xe8628c851f084d) (w 0xeee551803913bd 0x4021a9c16106a5 0x4e21a1c0a50686 0x19dc4f543038606)))) (q (q (q (w 0x35ca1dfc301152a 0xdbc07843c182c6 0x25c32289df0f06 0x25e34d82a90002) (w 0x2e541958de51109 0x375427b83bf097a 0x2d2445340f1863a 0x35cc1e088730286)) (q (w 0x251c4c5867f11aa 0x3c44c585cd1baa 0x37ac43140f1897a 0x51447143bf850a) (w 0x8b41df87451ae6 0xb0433f869b03ba 0x3c409c85d3172a 0x258426d40f19baa))) (q (q (w 0x16ec4f58c31093a 0x1a9c0a3838a828b 0x1f0c32383a28717 0x27a46818aa28747) (w 0xe0e1c186a1139a 0x1b921dfc4631bb5 0x19f46c843c595c2 0x3d45ef43cd8e66)) (q (w 0xfb61b9839887c3 0x149a207c5d108d9 0x1a044f544258e5e 0xf04453442791a6) (w 0xc744bc85d3084e 0x32d416489950cde 0x1d1427b81431ad6 0x7ec41c8c508593))))) (q (q (q (q (w 0x13dc46a8dd91872 0x3c44bc44278d16 0x35ca247c93108a3 0x123c6f481390592) (w 0x37544a3874509ee 0x1b341648138891f 0xb266b98dd5128e 0x132604182f71261)) (q (w 0x18fc2df860b13ed 0x93c44245278c86 0x229c0a1816f132a 0xf046b98427028a) (w 0x15241d688d50156 0x3c4498898b0b9a 0x3632078c9790592 0x744ca442782be))) (q (q (w 0x3ac06d89ee8a73 0x29b448a455381ca 0xac091871f01b2 0x25742a980e519c6) (w 0x28844c48a4900fa 0x154e17f83ad0106 0x6c41c286bd0a4d 0x132c242871b1342)) (q (w 0x281c4cf8bc30d36 0xf441de89330a12 0xd3c28e89ff02ea 0x27b406583a712da) (w 0x18dc52980eb12ba 0x1c5cc8d7b0066 0x123434982ff18ca 0x154c5348a0d089a)))) (q (q (q (w 0xcfc17c8a62874f 0x63452983f1069a 0x30445068a690d26 0xd3c28443bd85fe) (w 0x2a7467884cb116e 0x39c5b58179008a 0x113417f80c919c6 0xe9a1e8ca69141a)) (q (w 0x28341e883bd080a 0x85c09c43a78aa6 0xa7e14f8138842f 0x2d2a242c1ab0271) (w 0xef2293c95916ca 0x159e17f83d10056 0x15ae3308677059d 0x273c2bfc4bf1149))) (q (q (w 0x168e08188e08b03 0xb422b3c5670aa5 0x12fc49745eb856a 0x311c2658d3d0c4b) (w 0x1a4c534848d13da 0x2ad2313c6d70a92 0x25bc416858313a2 0x241462386b90996)) (q (w 0x10144f6831d0696 0xf4437783bd15c2 0x1a4c5348a0d091a 0x1b5c2a482ff031a) (w 0x189c34d867d0e62 0x6361d385530ace 0xd3c17f83d10ddd 0x7e42a9818d00e6)))))) (q (q (q (q (q (w 0x220a0c6c3a70a92 0x212c4e741f99bfe 0xef64e788a4874f 0x39c022856b0969) (w 0x152452a43d18192 0x159e52a818c8aa7 0x1d2c44b82b30df9 0xbfc458856702f2)) (q (w 0x36ac23d80288ad7 0xb2c0db84a11a6a 0x9cc488807714ca 0x27c4d7828f145e) (w 0x129c06c871f002a 0xcfc1a5834d031a 0xbfc0728ce30ad6 0x4d41f1402982f2))) (q (q (w 0x394014817b0546 0x19a014c17905fe 0xbfc4ae802b19c6 0xa63a5802902f2) (w 0x80c4d78d2507c5 0xd3c0c481ab040e 0x34e44d7409f8696 0x29b406c41359a82)) (q (w 0x3660c684a705fe 0xf8c06c85a90711 0x39404f81350416 0xd2c17f8ce301d6) (w 0x15ac014874b02f2 0xa9c53240298ace 0x63425e800e813f 0x17409c400f8052)))) (q (q (q (w 0x17627e8e0e8053 0xf1206cc8050611 0x265a09ac68513a2 0x24ca0bdc93307fa) (w 0x17f431f418d8c4a 0x20942458a368357 0x81e10981388407 0x278a105c4bf12fd)) (q (w 0x1cec3b886d31b36 0x28fa109c6df0a76 0x13c400942738e62 0xe144d0428f8a02) (w 0x2c4c3b842a393fe 0x20fa165c4cd0baa 0x177c301863f0892 0x1234581865d138e))) (q (q (w 0x239c16583d50ee2 0x18543a088d9165e 0x1ba43368d3a8597 0x12f44c442ff8a76) (w 0x1e1a165c97b0596 0x1d94551433f84aa 0x28d4589434b8f72 0x171c4bd434d8e32)) (q (w 0x15b42868410869f 0x14f429b8770878b 0x1c7429d864887fb 0x117440e441191ce) (w 0x2b74245cbf90893 0x8c5f544fd8caa 0x159e4f485208a1b 0x31c00c89610989))))) (q (q (q (q (w 0x16a606d856b817a 0x189e0a8814d10e1 0x214a317c2f701c9 0x21c4451814f00be) (w 0x6402f88508c6f 0x2f431b81470296 0x50c0728ce301d6 0x18de17b8aef05ee)) (q (w 0x16a417b814301c9 0x41c1d6809905ee 0xbdc0a180eb0c6e 0x20a40a688a28b53) (w 0xb8e6c282e28c6f 0x31c05e863719a2 0x16a417b81430186 0x18de0a788868b53))) (q (q (w 0x16a60a185a90c5d 0x25ea317c1dd1109 0x77449846458ea2 0x223c22c8dcc8cc3) (w 0x33fa333c4eb02f2 0x1c1a342c3f107ea 0x18b437346c18812 0x1abc5b285b513e2)) (q (w 0x2642d1874b02f2 0xfc40c58ad307ee 0x1b2e2ea85a28c5b 0xf6a316c3f10c5a) (w 0x101c1f8809909ea 0xf6e2be862d1b42 0xf6c1f8cd371051 0x15f625f882887b7)))) (q (q (q (w 0x26440d8dd507e1 0x18b640d868507e3 0xfc2172c73705c9 0x1a4c2ab43f1802a) (w 0xe76295839c8aaf 0xff2342c53d1aa1 0x1a843a743fd8a5a 0x1b6e2f389268d9b)) (q (w 0x25d237bc69b13bd 0x3c26d46f982d6 0x36e06f80da89b7 0x124a06fc4290fc5) (w 0x59c42444938d56 0xb8634d82e082cf 0x358237ec3951571 0x1cbc13a471f8d92))) (q (q (w 0xcf6341833c84eb 0xe322c2c6970b09 0x1a6c1dd438d8e52 0x9c635682708777) (w 0x2a4a397c5e10f95 0x183c09e474f865a 0x1d8635289ca827b 0x44a2f4c6950bd1)) (q (w 0x1a5439041138282 0x1c4634a87108283 0x2202390c1071239 0x1aac44a47658cb6) (w 0xe5e39483968edb 0xf2a127c147049d 0xcb41d843cb8e52 0x51600781448763))))))) (q (q (q (q (q (q (w 0x247a004c0090ed5 0x6e4502476b8d0e 0x7e2e2801e8ee7 0x17ba287c6bd0a1d) (w 0x1d1c37a45c582d6 0xffe35383fe8bdf 0xa148c6f10521 0x1a7412b4003832e)) (q (w 0x71635281c484af 0x11b2002c3e70009 0x230456a426784ce 0xa5409c46a785ae) (w 0xa5e14b8138852b 0x4e20d2c1a50271 0xa2c09c41a38346 0x176e2ed81388517))) (q (q (w 0x4e22ebc5d70271 0xa8409c45d98bb2 0xa3614681388543 0x4e2102c2050271) (w 0x18c09c406580ca 0x186030813880c7 0x4e20d4c1a90271 0xbd409c42fd85fa)) (q (w 0x7360e6813885eb 0x4e20e7c1cf0271 0x75409c41d183a2 0x69e0d3813883ab) (w 0x4e20d6c1ad0271 0xc0409c41d383a6 0x83e10781388603 0x4e2106c20d0271)))) (q (q (q (w 0x84409c4215842a 0x7860f481e08273 0x6da0f2c1e903c9 0x7a40d941b783d2) (w 0x19e0f480668367 0x1f3a0f4c1e90609 0xb6416d80af055a 0xab405c421186e2)) (q (w 0xe742f6881e860b 0x18b425a8e19015a 0x129c21583f507e6 0x2d3c0568a28896b) (w 0x17543ff45ed8bda 0x17b4355881e8deb 0x20a43de88a3096a 0x10c41f9862d097e))) (q (q (w 0x20940e187f10b7e 0x176c2ea88270dea 0x17b61ed8a0c896b 0x16442c5824d0365) (w 0xfdc2f6868f0b17 0x20c225ac4b507b6 0x1c5470c45ed87b6 0xc3431d83ab0e26)) (q (w 0xf8c1f28a450a3a 0xa7c181874b02f2 0x131400c87210fee 0x18b436b83db141a) (w 0x1fac3f885cd0856 0xfcc3de88a30bda 0x16421d5ca3705ae 0x23ea28ec5db0d1e))))) (q (q (q (q (w 0xfd43998a05065a 0x9e414f80990fee 0xfd634d83db0c5a 0x168c18185d9041d) (w 0x6240c581030336 0x20a41d588228207 0x2f520c5c4bf097a 0xc341b2419b8606)) (q (w 0x1d2c1f283e30757 0x62a2c8c4c502f2 0x176c28e87f10312 0x40a0c4c3f707b6) (w 0x208a081c099053e 0xfd434c818b946e 0x20ec399814f11f6 0x9e414f82a10fee))) (q (q (w 0x6243f585cd0cfa 0x20a426280190672 0xf6c08187f1097e 0x1a6c0c543f58c5a) (w 0x1c84451418b8d32 0xfcc3168a370f7a 0x147425e88228a3b 0x640c487eb0b9a)) (q (w 0x1fc425f8829098a 0x365a0c4c10307b6 0xb5c6e6839d0d56 0x12f44118a370f7a) (w 0x5e43a5859107c6 0xfd40c487f70606 0x10ac3f884bf1052 0x1b5c1ed810307e6)))) (q (q (q (w 0x5e42be41898c5a 0xe7421d8e1887eb 0x1aac22d8b390af2 0x10ee2be87411046) (w 0xce400c84c50af9 0x1c9435c882d081e 0x19f41ed843b103e 0x1a6c1fa81890c5a)) (q (w 0x162a00cc8230406 0x1fac34784b50d96 0x6241fb83db0032 0x20b200cc7f11046) (w 0x62c35c87eb08da 0x264399832d0bda 0x19f441180190fee 0x16ac0c48b0f0c5a))) (q (q (w 0x62613681e08033 0x62e15882f71529 0x26421584310ee5 0x661ed8019001e) (w 0x16ca04cc3850ded 0xfdc30a8b5f07e6 0x96467b41e1903e 0x7820fac1f503e2)) (q (w 0x1a3c2c941e18bb2 0xab413084fc8407 0x2fe419e82dd05b2 0x1a8a12cc6bd06e6) (w 0x24ea136cbd3036a 0x4e20efc1d303be 0xbb21edc297034e 0xf6c11a82b705fa)))))) (q (q (q (q (q (w 0x13402283db8c32 0x9b42e986b10ade 0x77c4c28bd30d46 0x15bc1ed404d91da) (w 0x77e06588ed0d62 0xbf40318d070031 0x11a420d81df07b7 0x174c358856f0b6a)) (q (w 0x26145e986a304da 0x1acc17e8c8283bf 0xfce34982d284db 0x1360ea804d03bd) (w 0x8d20efc4810c79 0xb721fac297051a 0x163a1fbc3730d42 0x2af2215c5fb0802))) (q (q (w 0x1a3c200849b0ce6 0x23a200c4f50b7e 0x257201fc093007e 0xb42b5408f80c6) (w 0x5e42628b6b01d6 0xa400c409385f6 0x18c073443b81d6 0x1bdc5738b4e88b7)) (q (w 0x1206499899f070a 0x1ffc25ac02919c1 0x33c45f68ce48a3b 0x3a22bec6b3091a) (w 0x26449940e980ca 0x36a404cc0ad0196 0x25222c7c6810d2a 0x164e39985918596)))) (q (q (q (w 0x2524525830301d5 0x31c05e80188b47 0x30405d80188b57 0xcb4399824a8b67) (w 0xb82125c5cf0cfe 0x28ec0e188030f72 0x92c2c845ed9332 0x18b61b886f68bf7)) (q (w 0x372a07bc0f71805 0xb2c0658c3501f2 0x1b7c29a86cf0846 0x3e6690849309e6) (w 0x171c39187610d71 0x24cc32c84110d2e 0x10240568a6f1332 0x2fb430d8d3f198a))) (q (q (w 0x3e43b8853b1392 0x12344bd81bd03fa 0x359c4cf867d0d56 0x8343f7830081f3) (w 0xdc42ba82e307ea 0x1d045cc80331292 0x197449186d10e46 0x22a446c8c090e3a)) (q (w 0x3314499867d1a42 0xb32208c865091a 0x2eac18081a9063a 0x168c17187330fde) (w 0x265a171c67d00c6 0x1d940c18b0d080a 0x1ae43da87231016 0xb8c0e1870705b2))))) (q (q (q (q (w 0x1a5c2e3841106ce 0x29bc4cc893313fa 0x1024230846b015a 0x2fb430d8d3f198a) (w 0x12344bd853b1392 0x267c33e8d210d56 0x92a0c1c9891ace 0x265c49985d90d36)) (q (w 0x32c32f89490b6a 0xb2c30a896513d6 0x124c27986df0846 0x123407c81830ee2) (w 0x26246b3899f0d56 0x17ec525863481f3 0x359c4cf86ab0496 0x10a43248a6f0d26))) (q (q (w 0x34d43478997085a 0x259c4a44183891a 0x266440182cb0ec6 0x19443278697142e) (w 0x19f44bd81990306 0x265c3498d67133e 0xfe42468d350d1e 0x9b20c1c503093a)) (q (w 0x1a6c4cc893303aa 0xfd431e42e38d2e 0x5640f085d901ee 0x3de35586ff0c2a) (w 0x1ccc19683711755 0x9b40a18a4b1266 0xb8c07b81f70c6a 0x368467885cd0306)))) (q (q (q (w 0x127453789971886 0x3854324868f0d26 0x10a42168d350a06 0x12344bd88d901f2) (w 0x19f469088a90d56 0x29544c48d67133e 0x26e281809a81f3 0x1c8c49081fb0ee1)) (q (w 0x1a0439088d7133e 0x2bb45374183891a 0x384438f82130da6 0x2524246868f11b2) (w 0x22a40c181e1988e 0x26242468d210926 0x165c07c888714aa 0x1aac54042138d1e))) (q (q (w 0x172c109817a85c7 0x1a3c0f0417b85ae 0x107c67880ad0bda 0x221c0c1817b0812) (w 0x172c69088a9091a 0xb8c52a89890926 0xf320bdc59701f2 0x19d44cf845706ce)) (q (w 0x36ac24d858b0a02 0x1dc4003848d0d1e 0x92c0fd899e83c3 0x10bc4a481e1132e) (w 0x1ffc5f681fd0ee2 0x221c0bd89330196 0x172c69088a9091a 0x29544c484930d2e))))))))) (q (q (q (q (q (q (q (q (w 0x5ee2cb80f905c6 0x1cec4fc89210da5 0xcac4cf89490d16 0x786246831d0672) (w 0x17c4432827903bd 0x1ecc30a82430772 0x66423686510f8a 0x311c34789970496)) (q (w 0x24cc06586df0ee2 0x7844cf87330e42 0x16440a3848d1a7e 0x77e69088a9110e) (w 0x1a2c109c6d3093d 0x5ec4cc8d3f03be 0x262424681e10ba6 0x25ec07c888714aa))) (q (q (w 0x77e2b98a8a82f7 0x1a3c208c493188d 0x12340bd81df132e 0x194456041df81f2) (w 0x265c1b381990496 0x16bc70a868f0fda 0x1b7c6788771188e 0x51c39089330196)) (q (w 0x77c2c88d3f0b26 0x16fc07c8887133e 0x22a424686ab02f6 0x34fc109417b9a42) (w 0x84a0efc68b091a 0x12340bd868b1826 0x32c2be417b9502 0x104624684108427)))) (q (q (q (w 0x284c51381e505d1 0xbdc158818b1986 0x796349800f0d5a 0x235a174cc130da5) (w 0x32c4bd89330ba6 0x1b7c33e87330666 0x34fc0ef8771133e 0x77e69088a9091a)) (q (w 0x34d40ef82e90821 0x1a4c443848d14d2 0x5ec540800f1292 0x3094604417b81f2) (w 0x1694640860b0cae 0x70c35289cd100a 0x104617e80e683bf 0x10b64548d211501))) (q (q (w 0x5f2217c1a90b75 0x115e07380e500ca 0x11ae1d682fd0196 0x1ccc0c18559133d) (w 0x221c0a38a790d6e 0x1a6c52a898901f2 0xba44cf457d86e2 0x10144cb85cd079a)) (q (w 0x1a6c2be8a0d14d2 0x115c53780ad06e2 0x221c4bd846b1266 0x29544c483ad0246) (w 0xba607c817b085a 0xba418e832b0ddd 0x48c1d684570192 0x10b40bd8a551312))))) (q (q (q (q (w 0x265a174c0f9110e 0x1dc42e68d350d1e 0x2b436f8bed0306 0xba418081e10afa) (w 0x2624246846b1266 0x5ec4bd82e314aa 0x3e4443842d0246 0xb8e15082168307)) (q (w 0x27d20fec1fd03cd 0x31a420f824916f2 0x1e943d588051002 0x6442ed8a1d132e) (w 0x29140fe820d042a 0x1a0446c83dd0096 0x1a5c14f87410d56 0x221c0f089990b8e))) (q (q (w 0x25ec28e8933091a 0x2a040bd830301f2 0x60c4a4800f0596 0x69467088288097) (w 0x177c1ca81fd041a 0xa7c35583d70096 0x5ec181851d091a 0x60c4a482cb1502)) (q (w 0xa45378cd68097 0xb2c246804b00c6 0x1aac0c1894902f6 0x6b4571404b9502) (w 0x22a207cc5d70ade 0x2a14167417b969e 0x5ea0c1c693093e 0xff20bdc50b07fa)))) (q (q (q (w 0x1a3c24681a59a6a 0xa41818a0083c3 0x1274119847083fb 0xb2e26b8b3d093e) (w 0x34f45f680e71822 0x1acc06582fb091a 0x364a174c9490096 0x1e7c1cac4d7167a)) (q (w 0x123402588d914de 0x6c42c784b287bb 0x174c59e86d30cb6 0xf7403182331732) (w 0x1234007804b1342 0x107e454894912f6 0x1a2c5f681b10b1d 0x18c5cc85d30cb6))) (q (q (w 0x1234007804b1342 0xc4417c442d9292 0x319405289091576 0x1994335849f188e) (w 0x20a45b58bed0cb6 0x107c219842d14de 0x25ec60888a9091a 0x1c040c2441f9292)) (q (w 0x8340ce81bd01da 0x266451d8c69053e 0x265c340899b12be 0x1e40ce8aea830b) (w 0x142c09680ed00f6 0x61435784131b2e 0x2b4c4cb85cd11de 0x266c4af83f9080a)))))) (q (q (q (q (q (w 0x6c1c2800f0d2a 0x281a03cc3d70032 0x1e4250849d0d16 0x2b424682e91266) (w 0x21940b68b6f0286 0x1ff451e80eb02ea 0x1dd43da880b0f62 0x2644e6882b0f6e)) (q (w 0x3044454800f01ce 0x1e602589a11292 0x265c0d885cd11dd 0x268434a868f0d16) (w 0x1af419c813480f7 0x127c369899f0362 0x2734415807900f6 0x3ac04c8b6f0f62))) (q (q (w 0x3044454841f01ce 0x1234007804b1342 0x4a203cc94912f6 0x42408584af0a16) (w 0x36d416386af0826 0x1edc4cb8a3b0eea 0x2b45378099080a 0x1e941fc848d0552)) (q (w 0x28ea076c3850ff6 0x199435783cf1576 0xc0c0078bed01c6 0x31407688a88213) (w 0x17e44798aba81db 0x1abc5cc8a3b00ce 0x3b45f681090cca 0xfe439188d90ff6)))) (q (q (q (w 0x1ec24f86d30942 0x1ae40d88a39110e 0xba449989a10d2a 0xc0c2e9800f0d02) (w 0x25ec246804b00f2 0x10243df40ed9292 0x1c0c1c285a51152 0x3c02589a1078e)) (q (w 0x42617489331292 0x1efc04cc0991151 0x42e357841317da 0x273440281091332) (w 0x127c0d886d301da 0x1a54340807b0d72 0x1234007804b1342 0x252403c83030ba6))) (q (q (w 0x42c4d0407b92f6 0x3b64a4800f0096 0x22a4033853d084d 0xa8c1c28a6f01c6) (w 0x28ec1e3840506ce 0x1dc41fc80ed1332 0x1a2c2ac8d350942 0x24cc007804b1342)) (q (w 0x1e4181848d05d2 0x1ff441b87b91292 0x19a084c07b105a 0x22a43478b99084e) (w 0xe144cb80ad01c6 0xc2416f83670546 0x5ec4cc81c3078e 0x1a044cd842901da))))) (q (q (q (q (w 0xaa402589a10d2a 0x123400782e91266 0x252403c83030ba6 0x201441b87b912f6) (w 0x4244cf807b1056 0x22a40f084b081db 0xb7c1c28997015a 0x10740e183c70612)) (q (w 0x1a54340899b1332 0x24cc154804b1342 0x1e4181800f05d2 0x201441b87b91292) (w 0x3b6076807b1056 0x117c18780210115 0x99c3bc876706aa 0x103c163819903ea))) (q (q (w 0x265c3c98759103a 0x142c0f08c8d0946 0x31407184b300a6 0x1abc24088a913fe) (w 0x6c437980ed0b2e 0x27a43668109133e 0x1d8c3b487fd13a2 0x20b441587b90f22)) (q (w 0xc0c2e9807b106e 0x268434a899b00f2 0xba449982a90096 0x25244bd848d001e) (w 0x90402c82888043 0x1d5c516826303e2 0x7e0e18199003e 0x1e62588049027d)))) (q (q (q (w 0xdf400f899703c2 0x266c36683c706ce 0x24cc340804b1342 0x171c064800f05d2) (w 0x123401081591332 0x25244ff88a912f6 0x17e425b8d4c803f 0x1c8c0d881e1051e)) (q (w 0x20ac01b86b9132e 0x28f43fe878f1016 0x7c3d887b5139a 0x1a04454868503fa) (w 0x24cc02589a10d2a 0x171c064800f05d2 0x123401081591332 0x12da00fc94912f6))) (q (q (w 0x12346a683e9051e 0x1ec1df854480f7 0x12d203dc5f9043e 0x156403d408b8606) (w 0x1ae44cb87230362 0x1e3c405882b006e 0x1ed44e68a3d0ffa 0xe1404583c70f62)) (q (w 0x26642e3801f0246 0x25ec246802102b2 0x268434a868111b2 0x3c17489330096) (w 0xfd200fca811292 0xbf41368215056e 0xde447588648043 0x268444388e902d6))))))) (q (q (q (q (q (q (w 0x2c1201bc01f0096 0x267c3698a391b16 0x1a5435c882d0496 0x268400f872d0cfe) (w 0x2fb420880ed8096 0x1acc06589dd091a 0x4264cb8a551312 0x2f4063842f0031)) (q (w 0x267a085c2f701ce 0x262415e88a91082 0x12c4d080cb0186 0x20ac4f480e7003e) (w 0xbdc08585cf0d72 0x1a544cb867f0212 0x12c4d0801f0e5a 0x34f43478b508213))) (q (q (w 0x1acc084804b091a 0x34f434781a48217 0x32c084810b091a 0x5641ee41099502) (w 0x171c4cc80f9099a 0x25ec540848d0ba6 0x137401d8b888217 0x28e44e8849f133e)) (q (w 0x93c35c8887105a 0x1cb434a86810216 0x123402589a1003e 0x42e454868f1502) (w 0x19ac31e8587122d 0x17e45f68ca908fa 0xc7413c899f0da6 0xed41db8865079a)))) (q (q (q (w 0x1cb434a88eb006e 0x123402589a1003e 0x50c5408a69141a 0x2662094c97b0ba6) (w 0x170c0e1850b1916 0x1ae432586471512 0x1f1c4e689e914a2 0xc042e981290f86)) (q (w 0x283407380e3080a 0x1a5446c88a90216 0x42449983730e5a 0x2a0400f804b1342) (w 0x151c4cc412992f6 0x2194645828500b2 0xc040a1815f07fa 0x39c0718d35080a))) (q (q (w 0x7c39688d9141a 0x424499804b1342 0x25ec3478a81091a 0xcac5d5412d8252) (w 0x4fe340814311d2 0x1cb434a812d01c6 0x2684084893306e6 0x4a4091801f0096)) (q (w 0x30f406f83fc825b 0x266435780f9019e 0x4a409685d30b8e 0x33e54088d912f6) (w 0x163c094c4051419 0x7c02589a10e5a 0x2a0406288a914de 0x171c07c8998825b))))) (q (q (q (q (w 0x29bc096897b0ba6 0x2774067ca81019e 0x195c0ca8b46825b 0x22841fb857b141a) (w 0x132c58e417586e6 0x3b45068a690806 0x5d405684b317da 0x20dc3dc867f1336)) (q (w 0x1a54477882d0ffa 0x268400f872d132e 0x5d6246801b0096 0xeec1948261151d) (w 0x285438684a31756 0x116c28581430602 0x1cb434a84b301c6 0x27a441b87b906e6))) (q (q (w 0x27a0bdc48d1056 0x22841fb81a90602 0x1abc0ba817b015a 0x1ee433f899b0b2e) (w 0x24cc09688ef106e 0x33c4cb86950212 0x12c4d0801f0e5a 0xb340a18ac8813f)) (q (w 0x5d60d4830101d6 0x2eac0bdc0af18a5 0x2b40718143027e 0xaa445083bb04ae) (w 0x19fc1b9899b12be 0x201441b87b91066 0x42449988ef1056 0x1cb406789970d2a)))) (q (q (q (w 0x61602589a1003e 0x70c3ed850b1429 0x27c4cc818502ea 0x23bc33f83730036) (w 0x1a540848933025a 0x7c39680cf132e 0x1bea04fc04b1342 0x6dc113824d05f2)) (q (w 0x267c0af868d05a6 0x2a9c199831d10ca 0x50c01b8bab020e 0x19fc53182b501c6) (w 0x29bc65788370f92 0x20ac4f48373013e 0x424499812d11de 0x1cb406789970d2a))) (q (q (w 0x5d602589a1003e 0x70c1e28dcf0421 0x14426841858ada 0x10645448673037a) (w 0x266427e86af02b2 0x21940af88a9030a 0x2a9c19783210fa6 0x2eac3c28c15076e)) (q (w 0x266c4af8143006e 0x1f24253867f06e6 0x20b43fe88370f72 0x23bc41589e9100a) (w 0x1a540848933025a 0x7c39680cf132e 0x27c537804b1342 0x5d441480e3006a)))))) (q (q (q (q (q (w 0x39a01ac09f14de 0x4241d6803503d2 0xd604f8a6f003e 0x1464cf8d67110d) (w 0x50c09f8d19049e 0x20dc3e4837301c6 0x424499812d11de 0x1cb406789970d2a)) (q (w 0x29bc02589a1003e 0xc0407340cf813e 0x27c5378035019e 0x27444f48258806b) (w 0x20dc416882b0f72 0xd601a8a80813f 0xb32067c46703ed 0x123466b41098352))) (q (q (w 0x4fe0228cf0825b 0x4fa0bac02d1619 0x7541ed413f8082 0x1a4c17b88bc830b) (w 0x1a3c0d2810a832b 0x174c0ca80ed132e 0x34f40658bed030a 0xd402586b30ffe)) (q (w 0x392076c97b091a 0x1bdc19580ad006e 0x20dc3e487b9026e 0xeb434081e90d72) (w 0x3b449983730d2a 0x174c00f804b1342 0x332c258403792f6 0x266423281c30812)))) (q (q (q (w 0x34546d58bed0d5e 0x20a45378c6514c6 0xdc3498a0d02ea 0x1a5424680350ba6) (w 0x3b4499837312f6 0xde00f804b1342 0x1f8415a848505a1 0x2a5a0d2c6930602)) (q (w 0x20dc44387c90656 0x171c05286b901ea 0x322c25989990cd6 0x34d4632810b07fa) (w 0xdcc34a848d11b2 0x12c4d080ed1266 0x1944328a6f003e 0x18c41481a50d02))) (q (q (w 0x42e4bd8037006a 0x267c28585cd14bd 0x1a3c34584b3132e 0x18c537810b0cb6) (w 0x3b44998373006e 0x7c02589a112f6 0x18da01bc48d006a 0xa144cf85471472)) (q (w 0x16c293886514be 0x266402180530052 0x142c020848d17c6 0x11144998373153a) (w 0x268401b8035008a 0x2684396801f0096 0x7e540801f0096 0xb9c17683ef0429))))) (q (q (q (q (w 0xb9c0e68234806b 0xde56a8a43056e 0x10624884d90149 0x3132022c3730c21) (w 0xecc3708c990696 0xdbc15481370776 0x1d8c3dc87c90d32 0x7542ec821481db)) (q (w 0x9c0128a228217 0x9e1938da2804b 0x6c60ea85d70369 0xb8a01ac035040d) (w 0x183c5ce406180c2 0xd3c4cc41b586ee 0x7862308cb2839b 0x2abc0f880550511))) (q (q (w 0xc9457580a7101a 0x6641638919066a 0x1d8c13287911b6a 0x7ec5f940558552) (w 0x2c00883f083e3 0x304c27881f083eb 0x2fcc29a81fe83e3 0x304c35581f103f6)) (q (w 0x13c44ec41f183ea 0x7ec00b853512de 0x7d4609801903e2 0x7d60fd800c83e3) (w 0x2f5c11684931826 0x1cc45eb822d03e2 0x7d20fbc01f0e6e 0x7c40fb861511ce)))) (q (q (q (w 0x1cc45eb822d1826 0x7c6391801f0e6e 0x7ec00985351255 0x8b40f88c130d56) (w 0x36441541f197ae 0x68c10b40d9906e 0x68e0e78043046a 0x9ca0ddc2490375)) (q (w 0x19020e7c01f03e2 0x1bf20f8c61b1042 0x33c5d741f5948a 0x18c1ed8019163e) (w 0x74430c40cf8052 0x73c2c141d18bb2 0x83a0e7c01f0e56 0x70c24441f78322))) (q (q (w 0x20ac40288370f72 0x4c00b801883fb 0x13ec276800d801a 0x16414287ae8027) (w 0x36241378084802f 0x11cc36183e90f7a 0xfd202cc5290826 0x21631c863f1516)) (q (w 0xe14383859d03f9 0x6ca0fec8370f72 0x8b20d9c6070066 0x8460e78bd70ea2) (w 0x176c2fe82970c85 0x14ac2208d16843f 0x114c0f042418d56 0xe94586826b080a)))))))) (q (q (q (q (q (q (w 0x125469e80191ba6 0x4bc0c0848d0882 0x1b4427f8d71054a 0x1aac6cb84690e2e) (w 0x1234120876d0a56 0x8440b281cf0e46 0x8443998ab28493 0x8b46f38249045a)) (q (w 0x13d46d642498492 0x924399893902aa 0x84439181cf02ca 0x93625e822c82ab) (w 0x26140aa825987aa 0x1c8c0b282490e66 0x14ac12641558422 0x5944c28155049b))) (q (q (w 0x5563998211039e 0x2fca130c5d51461 0x24e4391890f1b5a 0x73c10881650492) (w 0x91c134426382aa 0x98a133c615125a 0x9240b2872304b2 0x9340aa89450422)) (q (w 0x5540e78165128a 0x11a412041558422 0x14ac2468d970e3a 0xc0c0bc83e482cb) (w 0x9361818dbe8493 0x186c32081ab1515 0x2c8400641ab88f2 0xc341b2866704b3)))) (q (q (q (w 0x2f54124824d03c6 0x3c18181790206 0x8440aa8103853e 0x83a131c723039e) (w 0x269c00641a38346 0xa94134c17903c6 0x73c0aa826b8e46 0xa6c0d5826884db)) (q (w 0x73c391826d0bbe 0x15920d5c26302aa 0x32131c4eb0a4a 0x2c44589826d88f2) (w 0x185449c85d9053e 0x11fc301863e84df 0x11fc6cd863e84e7 0x346dd8b2709ea))) (q (q (w 0x14ac32e866f0da2 0x24e40ae89510f76 0x112a144c6a90c2a 0x24e400684790a5e) (w 0x55439181cf0356 0xa242ef829b04e6 0x73c39181ab0c2a 0xe4413541ab82aa)) (q (w 0x6ae0e781550356 0x8444c387251309 0xe141e341ab8356 0x26c449e88b30423) (w 0x78c006426b937a 0xa6e2948523051f 0x158c23c84eb0019 0xa8e0bc844b03c6))))) (q (q (q (q (w 0x116415acb390019 0xa8a0b4c16909a6 0xade0aa81cf0e46 0xa6a0d5c4bd0355) (w 0x1c8c0d5822d02f2 0x55615b8155039e 0xe3c17d808f0875 0x15e414741ab82f2)) (q (w 0x14c400641cf9672 0x174006422d88b2 0x1760bc8b3909de 0x6ac1078a6b0499) (w 0x176414f83030492 0x5e415181e3045a 0x69c2fe86e6841f 0x9a629782688537))) (q (q (w 0x6215bc1a70b19 0xa601482c780c6 0x35c24c42df8572 0x12ba06bc2f503a6) (w 0x1c743378d651942 0x20420e9c6ab0e36 0x26d20d0c1a10efa 0xb1c10b42e38db6)) (q (w 0xd5c16a828d0346 0xc0434885eb0bb6 0xc0404141a3890a 0x6860d085f6858f) (w 0x1d82173c14f1755 0xba620680b3038e 0x9e013872f0761 0xbd634b869b126d)))) (q (q (q (w 0x5cc1f1828b0b59 0xa2e181895c82e7 0x16d42dc841904ed 0x8ec42b4047808e) (w 0x354c12a83b50776 0x8ee57b814d06e2 0x32c17e81850069 0x175c2b7823103aa)) (q (w 0xa41fa810a8463 0x2ccc68e80bd0736 0x17640ea877b05fa 0x11fc006410b8c2a) (w 0x2d5c33682670dd2 0x95649c873f0a56 0x9c41ce829704e5 0x7542da866d0e2e))) (q (q (w 0x1cfc2ec86150d52 0x3ac05d802884e3 0x239c17f800c8177 0x31ca139c6150e82) (w 0x2c4c13942778d52 0xa7c3a086150bb2 0x9dc1fa8ac484e7 0x1aa42998af11412)) (q (w 0x1cfc49c85d90c2a 0x19bc20481de84ef 0x77e35584b30962 0x77a14bc1471185) (w 0x1ba17fcc2b015a 0x5ec09b406f82d6 0x2bdc1b881bf0dee 0xaa43dc81c102aa)))))) (q (q (q (q (q (w 0x334442d416b8d36 0x32140ef417b83d2 0x2e9446b41df8386 0xf340ef888a8613) (w 0x20220efc69b06e2 0x2464575430d818a 0x1ae441b87630552 0xc3e34d81550d02)) (q (w 0x140cb87491445 0xf1c61581c3015e 0x1a6c0e087630f22 0xa5a002c7b90552) (w 0x3c494419782aa 0x25940278188852f 0x62615486f2809f 0xa9438d86cf0019))) (q (q (w 0xc8629586ab0e7e 0x29f219ac00f1295 0xcb409b434b865a 0x24e4130800c826f) (w 0x1bba130c6150e7e 0xd3e53486ed07a2 0x2b41aac3670ded 0x123435581d30966)) (q (w 0x84e17e821283a7 0x7fc1abc4f10019 0x7fe35581fb1826 0xdde49e862d1165) (w 0x6408b817501d5 0x69422685090dde 0x29a418084931a9a 0x1a4c24686ab141a)))) (q (q (q (w 0x2c0088018871f 0xcec20e400b802a 0xd3c54c40118092 0x1074234838f0602) (w 0x1aac24684af1a9a 0xd9c0de867a802b 0x12e405686f705c2 0x123435586210826)) (q (w 0x2b40a687ee8093 0x22945e689850677 0x12fc259892f128a 0x7fc24686ab02aa) (w 0x12c690800b05ea 0xe461bb8952871f 0x22cc448894311ad 0x1a040aa893d12a6))) (q (q (w 0x1ee40e986248737 0x1a040aa86b9106e 0xe3c00f874105ea 0x6f411b8d7c83a7) (w 0x2b416e82e106ce 0x123435581590966 0x1ee402482a90d36 0x189434d86b9106e)) (q (w 0x176430a868102aa 0x54024c1d30096 0x1840be80ea83a7 0x64569842300c6) (w 0x34fc69a81a5001a 0x12340ac8a0d0602 0x18613985d90d26 0x126690804903a6))))) (q (w 0x74e4528bcd0675 0x249470084bf0966 0xbd424686ab02aa 0x1240e681ff0d46) (w 0x1cd8016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51509734987502575441508606129801043986),(2,71946615464799219882285377224136007711),(4,66498963746530484617977989),(5,163),(6,14631420108),(7,1581108),(8,69521425910060841983803551),(9,139103322218702),(10,77077507511634893031768104),(11,89464311009560253713162257),(12,9798992004),(14,140202094542912),(15,1835104),(16,70125630461850189386809384),(18,1387146622072692741),(19,4650124623039865042188609626523897509070602260),(20,9799016488),(21,101164264759348),(23,17047003262),(26,609136623815170812868958421032),(27,77075810226505035684167720),(29,9298154361448183603253),(30,262464748901864310168371920935),(31,7674638256168252833927),(32,628949711360505988117699936403),(34,2576175536713955090868480648904759),(35,609136625549358437523426361487),(36,77077286141694958757543976),(37,17114595424),(38,76170886965403966797324328),(39,9408879935012694573097),(40,1008924522353262620),(42,589388667770196186270750779009281932206109),(43,114852675792886373586272307),(44,9445804949459298869455),(46,1153045214094958749),(48,77077544405119188334968872),(49,9195003944),(50,9731907624),(51,648593671881523241),(52,16980295752),(53,127008962355252),(55,990904630581108881),(56,1491011),(57,16912449588),(58,5111711973284187454607561636053045),(59,15101288500),(60,69521425950588288814538902),(61,348491351847923831635215262524257701445767),(62,963876435411075158),(65,1031441974760751156),(66,633897239908280927247735931042),(67,316948317205951512382005288977),(69,118210453102632),(70,68916446482411162749247630),(71,1013416031379562536),(72,1013406682913554568),(73,8301904128513567596572),(75,51509735024642892240254338878251638803),(76,767590532135645793129123807285),(77,15369609373),(78,118210050646163),(79,62642465764267981188646744037108670486),(80,13208422760010325221414),(81,9297978754047796494389),(85,139103053725792),(88,3456759802611396243640586916833859183545827332),(91,4828255632155160073100154185134072239816556584),(92,34438048578032491633065003509398847520745837633566),(93,828750303037939752),(102,100615985537171),(103,1035946124077244456),(105,14905469169393964777511),(106,123709488029855),(107,968374534258720808),(108,933441852381119221437078872105),(109,83022322901044),(111,127008962724045),(112,1098981675520647220),(116,828750302433910824),(118,589390329508019960981025390383825821278255),(119,767568466177138680177757708338),(120,1139534415144861761),(121,123708817023136),(123,347127231171001883887601448310859726094376),(124,127008962027560),(125,398655382630074192782304968752),(126,68010157747890537482051728),(127,139103657533545),(129,77380661429844673161510952),(132,846777893941313576),(133,1148544910854733864),(135,38689463569300470649593885),(136,15101173893),(137,477901982886594815883943747725),(138,117660697682006),(142,8117414157133750182035),(147,1711437685778645052),(148,125908510875700),(149,1753254225954763819422961832527388271059811970501207703556),(150,1108011966599970950),(154,1032515744987212682083506290741),(155,71947061729808516447693915836220088361),(156,8560081975006121230376),(157,3457034776187504008906131758849075242554540052),(158,316951037953304099828477124655),(159,135254359744647),(160,4686036004056255078429),(162,120958561304628),(169,96718788372538105631416337),(170,129),(172,127008023134343),(174,1148544913472233662),(178,77380661402825826324111550),(179,1013430876330254481),(180,1153045214094958751),(181,71946818293835833217536451380376756228),(184,1139537164662710374),(185,633893309312767021186458820648),(186,134154848116869),(189,475423987113935603216580681744),(191,314474553190408538990240333853),(192,140202833838287),(193,7707835639821289940508075726110772),(194,8523364136588206456872),(195,16443285645),(196,11363757329598632009769),(197,12617965620),(198,15033876534),(199,127008962437172),(202,1144049557564473396),(203,35667148894162008299266077),(205,77380661164105355031191592),(208,517250467903362311169884105800017764458500),(209,1031413385646211112),(210,9865429032),(211,125905692565544),(212,90718635196456),(213,123708011634728),(214,125905155432488),(215,125905692565556),(216,1040457421293019176),(217,42540427889220429376047691204699529257),(218,945824880326294207710267711535),(219,1026915284114505769),(220,14161658060),(221,1026924629963341877),(224,93696104699460626541699079),(226,8620969961438447919338016628686895),(228,93091568025197764837515309),(229,10847144907794660253702),(230,42373807874517274248810075877959704616),(231,140752589611168),(232,1108012517094187048),(233,247751818434320754074571587213484714549301),(234,127005875298344),(235,623988277804234894565610455093),(236,77380587633839737316589620),(237,74357940782199960312660020),(238,2072663),(239,37728467976235937890182895225092067007849497436191),(240,1153051260872089776),(241,140752589529248),(242,77078319195374289580097577),(243,1035927981531652230),(244,864792845494951977),(246,4686035998006323879967),(248,9445881511202048827568),(250,77078319028741654399123509),(251,8560118009300831764517),(252,125354795409436),(253,17114833101),(254,62644372528648775822812339073657937951),(255,1148557008100319394),(256,421969742839352174943318742096617521856516),(257,1062975421309026468),(258,128104984256552),(259,8560118003803140194344),(260,7646785371613968966628890531782697),(261,15435874401),(262,6789194543930004275240),(263,77380624441780933567479848),(264,93696436957029485011869727),(265,1035946124547383336),(266,8560118009300832550952),(267,8560118009300698333224),(268,38388006918185803495940137),(269,990907379360202909),(270,21744665135907574331201086424735237394468073693111173158944774),(271,1153047412648288296),(272,307041168638452088749330645020),(274,1013431975908974737),(276,123709488038047),(277,9076694405056833142919),(278,9445746398264686805151),(279,1693423836420964407),(280,9076838541687533264936),(281,14765072517),(282,102266259734690),(285,3568541203169923185706413887569797811804635167),(286,7708107969703015867665382482886701),(287,11363685274753373151252),(288,9408875429215654789326),(289,96718788498638893922623505),(291,1153052362061512877),(292,9445746381770938777640),(293,4612217498713117335593),(294,9445746381771072995368),(295,4685941404821157568541),(298,9408884439714115543202),(299,8620910540316525224013882622099503),(300,9445881507353959432352),(302,421967749342159459622661977496996930535428),(303,1153045214564720797),(304,1148544913942257870),(305,9445881507354026573984),(306,11363649242107862032389),(307,633902378396425620482678194338),(308,1153061707440709825),(309,6288175926842787762340842975961129),(310,123709689569484),(311,9445881510652963987496),(312,77077544409605196045008936),(313,1148544913002471464),(314,96718751479049957876768785),(315,9408879932811724972072),(318,11806492703663698731025),(320,4340727844093414899406471864746016),(324,9445881510652963987646),(325,123708011249704),(326,11879702568),(327,1153045214296391840),(328,626467785730337810705343070260),(329,102266460979345),(330,106114751766568),(331,100059853537332),(332,115457138711701986202050622),(333,127008962355240),(334,123709487816756),(335,12953460776),(336,11879456808),(337,140752589668545),(338,140202833731774),(343,15101255797),(344,12282388532),(345,12550823988),(346,9445746395516646293664),(347,73753182904656193364795432),(349,74357940935334443680751763),(350,139103255052384),(351,7084369467407646990389),(352,139103523487844),(355,1031441968183803944),(356,1139536614907363414),(357,76775054691292153923223689),(358,103366442385460),(359,1098981675520901172),(360,1098979476094877748),(361,1098981675118133300),(362,1098981124422737972),(364,1396149973036613654),(367,100617327550504),(369,14020660508687063670837),(370,13872419973322676641847),(371,2596440618179371148369766677454865),(372,113945095885357028787609607),(375,7181353014),(377,123708011634760),(378,15436529783),(379,12416639028),(380,995397782834741403),(382,12416639016),(383,562197982910791166424305245268174619189289),(384,12415565864),(385,12953526312),(386,34438048578032491633065003509288149041905070841886),(388,41873846240070732400129295032850309149),(389,130870721258093759498174490),(390,118208171483269),(391,2150192929464553828238399742648326),(393,1044961022799355956),(395,8707908163813708087502),(396,139103322169396),(397,93394205601230858849075253),(400,1148541614467678398),(407,96718788228411921164140573),(410,125351036977204),(414,114852675792889671651434541),(415,252559717098202302111119622148),(416,869298643609600157),(417,42041257451984714689062427565229260947),(418,1031445275578392782),(419,139100906020916),(420,1153045214430683343),(421,2596457951153752716572166793347108),(422,435603970127299843849590669009192995004448),(423,9482765999846794395700),(424,11363487112521276694548),(425,1139516820946174111),(426,1396220891536728086),(427,139103053660364),(428,114852675792889672658165829),(429,1108003719927685255),(430,9408978992213727133853),(431,7084401006900166230069),(432,1135012671898640437),(434,9298010295745312423989),(438,11806488233050628382752),(443,767598993398897971820948267030),(445,124825428261902436262141993),(449,124826313813717558510395439),(451,15089999660526313381934),(452,869299742987010207),(453,38688836253901174958448669),(454,38388006954214600514904086),(456,767598993767940958381853286422),(457,9408969986663806894132),(458,76775054691292153923223684),(459,38388006850631809420754975),(460,933445177628094913627862581301),(461,623979814954499658091175149621),(462,1148541615004549206),(463,8523220018653901873302),(464,123315119551120690450546719),(465,97021019962578341330427959),(467,15348263095205009743903),(469,9298019304593834606645),(477,1396149973036736519),(478,115458245516350257065689143),(480,16980385951),(481,990907377481130045),(483,11437445230550093045801),(484,5111459409032178425056063314534417),(485,314474552784620701765276704800),(486,37783285762968656699187229),(489,1148557008301646014),(492,17047404663),(496,968371787091124371),(499,67),(501,123709488226439),(502,933445177628094913627862523957),(505,103366039732276),(506,102266460979240),(509,1416267478904535608512830372912762623734562845),(510,1004420928095117408),(511,316950432198946540577253228575),(512,125909182554217),(515,125358017388676),(517,2596435660675377504125681800609821),(519,1032480683002375739525413904425),(522,1108009218089869462),(523,7932964723096904826934),(525,117661570228358),(526,126457663250566),(528,93393799678285097522987044),(529,16376357021),(530,96718751479049958212427805),(533,127558718431396),(535,100614239846440),(536,932334193106534532),(538,127008492937366),(539,8322211912),(540,11806488200064943972400),(543,139103322226893),(544,1148541614467727495),(548,4095636603756207259692),(552,9335079445721493717047),(553,1135037413527888044),(556,1153045214363123871),(557,101165137174568),(562,2596462897473263955402327457194025),(566,1032480683002389265717458804777),(578,125905154768936),(579,12349341719),(581,519972726879294638690464212009996689719340),(583,1139534415145648214),(586,140202833797267),(587,1153061707843395774),(590,1802436),(593,14093889002891697938487),(594,16846323932),(596,11363649245956354228265),(597,123709890871368),(600,122060220711062),(610,15101100189),(612,1031441968183820340),(614,127008962699471),(619,1144037465621373086),(621,116010758881332),(623,1010196854899879905402200621122),(628,262472305979671133941301526556),(643,1153045214564819104),(646,166648580919173126),(647,945882908765635709908103430191),(648,17047142519),(649,115457138711704185628008527),(656,34894779011852227108851717953745211829852907749406),(668,117656200593472),(672,1139538264174731440),(673,9335056925524334592086),(679,38388006895667805359087654),(681,794711),(683,103365100068916),(684,2072795),(687,14352044306644888551455),(691,37726438434180851512871357317133010180436277051422),(693,8301859080971683397660),(696,15436906723),(698,316947712743041706166929580049),(700,1153045214363574432),(703,10603995166),(704,14094024110882599739447),(705,17046683745),(706,576520132844363844),(708,9371891814639795150901),(709,604184865318429929678664278057),(714,421971238626495623837783361260723659489286),(723,89464237222577361335427080),(724,100609676443681),(725,12282159236),(729,10671546500),(731,123709756670111),(733,12282265652),(738,7785255668566795108497),(747,128108608659496),(748,15638257704),(749,15638241320),(750,4686036001306804994089),(754,4722888959257204826150),(756,4686036008454570442844),(757,1098979475155214388),(759,626473226745202405267799023778),(762,316950432715576977328081018912),(763,7708216908426472981120777512722476),(770,96718788228421267818274845),(772,73752998419198858200015058),(776,2576175536713955090868480648921148),(777,115457138711697588155244575),(782,77380661420849021664755887),(785,2576175540341175298608779342889020),(786,12214607926),(787,711654509541597217),(788,11437373174605322534943),(789,9335178535360335151292),(791,139102583488540),(792,73752998419198858401341650),(794,9076834030390988767382),(802,139102650105928),(804,119860593139845),(816,139102583701558),(817,1103497367762682003),(828,314474553190408538990240464925),(838,16980549684),(840,16443547700),(841,2007092),(849,138553901154409),(851,9408668240540568223894),(863,114852675792886372714111036),(864,113948600771251126374162473),(865,140752589668497),(867,134156056674469),(870,11437553313092724973609),(874,100615448461398),(876,16980386002),(877,14020390257524848025653),(878,11363757335096324431892),(887,968377286326796340),(891,1396149973036736534),(892,86321730297989),(899,113945095885355379990126633),(900,2596457949944826951015577023848484),(902,14093889002892771967038),(903,124826313813698317728014367),(904,4686036008454570442812),(910,1153061708313116862),(912,37782769078488709202173981),(915,15436791927),(919,4021840609816753848364),(922,37783433390982034291671069),(926,9335151500565344010402),(935,9002839868166621372477),(936,16980386007),(937,1769950938648330244),(938,314474552821352054828417941533),(940,1751958533056086060),(941,1823994134176776196),(942,284377893893036945809181798646465561298794058120052742),(943,8154032906458754457660),(945,3547445),(949,1072164286016540534145626316841),(951,316950433342820333873678024733),(955,3547423),(959,419247151880939454853230208444748456411142),(960,3186983),(968,3547433),(969,1769972931565568044),(970,1032478867289171909012273487901),(971,1783483730447679532),(973,1819512527466643500),(974,1842030525603495980),(975,67103316016394208050987140),(976,123705862897680),(980,126035239624317294332092469),(982,77078356151936474907369655),(988,3547447),(989,9445881510652964102334),(990,123709488152735),(991,118211393142943),(992,115457138711701986000461855),(996,3547457),(998,12728730841903350251586),(1003,1787978535861379090),(1004,126035018231867610875183154),(1005,933473892936837304670130462761),(1006,1144032512986611838),(1010,134155721269380),(1017,21270224038767098501290703002733379606),(1018,3514721),(1020,14020660473501886275644),(1022,3416421),(1023,126458267099270),(1026,3383655),(1027,314474553190408538990576066592),(1033,125909182595229),(1034,1139537714687459534),(1035,135254360244371),(1036,1148544913942167758),(1038,4095636594410358423596),(1041,963850593599782998),(1047,1715941834692132968),(1055,14765662413),(1056,14093884498192089227295),(1057,7896071240446439505981),(1059,3137845),(1062,8782575544269266507089020627107844),(1066,9408974512256620175567),(1068,572025879535616062),(1070,14020097521897922011165),(1071,38388006850631808145678353),(1075,15435874391),(1077,106115154313366),(1082,940927521867928835266619785261),(1084,8560329705974398599375),(1087,4722834890219932000276),(1095,1148541614803345601),(1101,7708078258839841491549495354630173),(1104,11437553318590417379350),(1118,76775866442592694123544628),(1119,15369691269),(1122,38387674885799675508809745),(1124,864791743903596608),(1125,1099002016485884061),(1126,940903648091924284053753069628),(1128,134155519369363),(1129,38387674885799676314124319),(1131,316947712743041708916648173597),(1133,2596462901098639416655118619377684),(1140,88517128732700),(1143,1693423836555182181),(1144,8523427206779433664659),(1149,316948317648849017134846967840),(1161,4686036001856426614844),(1170,126456051867702),(1173,1108007568822427783),(1180,140203236532443),(1184,9445881505702342918306),(1185,1134992872366907445),(1192,1153061709118496958),(1196,15301681193),(1198,123708011643016),(1201,1153045214430617760),(1204,140200551833772),(1205,77380550686333686760734917),(1206,135802035404852),(1208,11437661434119002185778),(1209,4686035992508094652447),(1211,2596440602763943589763812707000349),(1217,141304223744096),(1230,125909316911319),(1243,1099008066954502340),(1245,74357719601440902302318798),(1247,96718788228420168440864797),(1248,115457138711705835902058558),(1249,115457138711705834291126303),(1250,1148541614803255489),(1254,3383607),(1255,14093884498192760234015),(1256,3416445),(1257,139103322087612),(1258,16980345042),(1261,134155720614020),(1262,125359358812256),(1264,11437373172956055117855),(1266,9297870651718048931895),(1268,3383679),(1269,14765670452),(1273,101709120962600),(1277,126454307037212),(1279,106113677393950),(1281,14362787959),(1285,828750301225467934),(1286,14430011444),(1287,1108009217821393055),(1288,1098979476094951476),(1289,623995531359238163929127682100),(1292,1139514621251829812),(1294,11363716799950899028004),(1295,316951035850177090650483589142),(1296,1753185),(1298,9002839868168970739764),(1305,124806919127092),(1307,7932829615108083712054),(1308,16980263069),(1310,3416373),(1311,16912449633),(1314,1135011021691519029),(1316,963858837386477632),(1317,88521222914112),(1319,88521356574736),(1322,1835095),(1323,1153061709319733421),(1324,123705595445384),(1326,15369773261),(1327,572025879132880958),(1328,62871669679760696973426833),(1332,14765711412),(1337,106115221397640),(1338,118207634505758),(1339,125906363392052),(1340,2596440602764017376740107142537238),(1341,316951035850177090650282180640),(1347,140202833338525),(1348,11437553318590417354790),(1349,128108541542441),(1350,314474553190408538990575878175),(1352,316950433490362739825284775965),(1357,316951037953259041289128001574),(1358,122060220211335),(1361,11437512784544503603238),(1362,11437553318590417379366),(1364,5152281742740121736583994464714894),(1365,38388006927208945669283871),(1366,115461676615252667590754366),(1368,11437553330685045284895),(1369,16912449623),(1371,1040455223410417811),(1373,1153060609606852796),(1375,2596457951153752788629761435336736),(1376,316950431387276289435437924384),(1377,14093623348),(1378,77380034150470326601253037),(1381,8486502191235196960902),(1385,108312969494662),(1387,1139538264443338916),(1391,9445881522749001547966),(1394,89464237222577360865640456),(1395,1108003719926767639),(1396,62870636653085369849487502),(1397,6247244621162348395399592877989894),(1398,15369732229),(1399,123707407655071),(1401,1108009217821139103),(1402,12349145121),(1403,93696104744499372399837215),(1406,7084252354570109820981),(1408,2596403464562838815329111993745430),(1409,1099003668035420366),(1410,126038633730647414276530217),(1412,8302025743298712887456),(1413,314470321470415540720478142508),(1414,16376324292),(1415,657599221734383657),(1419,9408947485158948569250),(1420,119860593524808),(1421,1040455223410835663),(1424,1153061707440578720),(1428,1139537163991171100),(1432,115457138711705833821364255),(1434,9371806280889344049310),(1438,9371954918371362455710),(1439,1022421581367271574),(1445,15435898921),(1447,4686036001856560750623),(1449,9076843046387410083975),(1450,96718788507646094452588591),(1451,1153061709118496990),(1461,106115221397654),(1465,314474553190408551085539557407),(1471,11437373174605322559519),(1474,141302344679488),(1476,114852638899398225093468220),(1481,118209849327775),(1482,139102583783488),(1483,11806488200064943783967),(1486,115457138711705835902189630),(1487,9297978754048064987190),(1489,9298194926832661831741),(1490,1134992872836702269),(1493,316948317648849017134981283872),(1498,1144014365272825887),(1499,140752589652113),(1500,139653278580841),(1501,125354929627166),(1502,125356540239926),(1505,16913301621),(1507,17047535735),(1510,819741998432395327),(1513,138553766936681),(1518,9445881522749001416894),(1521,1040449725516660871),(1522,122060220399751),(1526,1108003719927685270),(1527,886400735277397602011667947561),(1530,1387141674270367764),(1531,2596440602763943589762162969780246),(1532,115457138711704186097508407),(1539,114852675792886372512571451),(1541,96718788372538105765789725),(1544,118210453504159),(1546,96718788507646093580116000),(1550,11363649248705133297709),(1556,107598678076773038438522948),(1557,93696104915636158239940630),(1561,96718788498638895130607647),(1563,316951037805730142288381141030),(1564,1148557009576755388),(1566,1108005919286091926),(1567,118203875909655),(1570,127008022913159),(1571,9298258014618626179228),(1574,239480563594219354340567087726833666352938218430808070),(1576,981902380337037398),(1579,93698540142593701881241650),(1580,100615448461384),(1583,97021019962581091720347710),(1586,134155721130116),(1587,9076870068535266394247),(1590,114852675792889672121196597),(1592,88512699531280),(1594,1004420922859913246),(1595,8228216242957416915008),(1607,1103486374659940518),(1614,15436906601),(1618,123708883902597),(1619,9445795929614452129967),(1622,126035239624308495621701677),(1623,115461677007078480159449150),(1624,9335178535360133865692),(1627,1148541614937571488),(1629,122406174444905658178387972),(1630,123705862881296),(1632,1044961022799061125),(1637,552159947833511747395621675046),(1649,12349341831),(1656,135254360244374),(1661,123708011643030),(1667,968375087236694163),(1670,127008492937414),(1676,96718788498638895332106272),(1678,8523251547150365376678),(1680,17114521759),(1683,1013431976714690720),(1685,9408911461862038323398),(1690,16376283341),(1694,14899929271),(1700,14093884498192558989367),(1702,1108007568553951367),(1705,96718788372538105295929375),(1706,9445777915215942647983),(1711,63144577348977208758216190448839860274),(1715,16980304029),(1717,140204712960220),(1719,9445881522749001294014),(1720,140202833797270),(1725,108314244595845),(1729,269902968640626434001976442908),(1731,316951036920110767672687640608),(1737,120960373588100),(1739,135254830145734),(1742,4219253766397522424581977686638737),(1744,125358352932996),(1749,125908712800453),(1751,126037785180420023637155881),(1753,139103724937380),(1754,11363649245956488470569),(1760,950363987329343654),(1761,135255031472287),(1764,139650862686305),(1769,864796144030818462),(1770,16980385985),(1771,1144053406526062688),(1772,16980386011),(1777,17046683735),(1779,12885614656),(1785,14094456456996113440862),(1786,828750297198477328),(1787,166648580784930822),(1789,1035953271506542656),(1790,125357211328576),(1792,126456722956352),(1793,139653412798569),(1796,1035947775090065607),(1797,12214526006),(1802,1679539),(1803,118209782169747),(1808,4685909879623765975069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732224 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17f40d3899d0b19 0x2c5c2df8c9d0d1e 0x1240e6800b0d56 0x28fa00acd21002a) (w 0x24ba0e6c00b03fe 0x12fc35a84b303a6 0x73424686ab02aa 0x12fc4a240498092)) (q (w 0x54139804903a7 0x182024cd210096 0x5600a80491a42 0x682024c5fd056d) (w 0x34f400a406193a2 0x9441248dd2802b 0x7c40f085db08a6 0x4bc38b86d107ea))) (q (q (w 0x9040b2861b0302 0x365c6b881ff091a 0x2c39f81cf0d56 0x2c2ec8254825f) (w 0x59469e812e82cb 0xd540ae4015802a 0x20dc4bf89450f72 0x25f435c80d90496)) (q (w 0x2fc00c88bf12b2 0x1a6c2598d4d015a 0x55425f8981125e 0x54340848d0d56) (w 0xbfc4d840d9839a 0x34f406c412f927a 0x213441b40d98096 0x25644be86b90bea)))) (q (q (q (w 0x2fc00c801b0252 0x35341b8814d015a 0x2b0c45289450966 0x1aac0aa8d21001e) (w 0x1a6c4c0867d091a 0x36425f892f002a 0x3660258d3d039a 0x59600581ff1279)) (q (w 0x34841c887430511 0x1bdc1b383d3025e 0x2b400a81650d36 0x1ee441580d91ae2) (w 0x97c494412f906e 0x103c051832d0e7e 0x125400c88bf126a 0x28e36b848d0882))) (q (q (w 0x125400c81110641 0x68606c848d0882 0x5540b2812f045d 0x24e4006412f8d02) (w 0x1ae408882f51636 0x28c24a882d0032 0x364246844102aa 0x542e9812f0d02)) (q (w 0x1bdc1b381a08147 0x1a6c35c88370f72 0x35c405681550146 0x1a0400a85d301b2) (w 0x4a454588548147 0x2c6c3a884950032 0x542758d35001a 0x3642208693093e))))) (q (q (q (q (w 0x2512051c0a3091a 0x5ac4bf836702ba 0x35c405682ff0dee 0x3484452898100e2) (w 0x20dc3dc882b0036 0x6445f89590d72 0x1a6c2468441092a 0xabc0aa80a3125e)) (q (w 0x77a097c01501b2 0x3c4f589450c62 0x1ee40978693053a 0x256435c88371056) (w 0x6432288bf130a 0xabc6908495114a 0x110400a854902aa 0x28c497869b091a))) (q (q (w 0x12a00acd3d01b2 0x28e00a852b097e 0x366005810b0ffd 0x4be349848d1a69) (w 0x5244a98d6710f9 0x36bc4d4415d829a 0x1bc1a2849d063a 0x11b44a5406f801a)) (q (w 0x197430e834082cb 0x127469a821b089e 0x20fc005874102da 0xcac02841a18a06) (w 0x359c4c24051865a 0xd9c1098bcc839b 0x5544bf86971756 0x77e05180150a7e)))) (q (q (q (w 0x113c07b84ad1a55 0x34d424e865f088e 0x3424685030c92 0x18542ec853b0a6a) (w 0x1a6c5d540f78016 0x77c085818d179a 0x14ac0aa8945065a 0x1a0405180150a7e)) (q (w 0x1a3c69a41df8016 0x14d40f0c00d091a 0x1ea20f8c0150a76 0x139456087c50aee) (w 0x2f340fc82a91a32 0x25f408580f7031a 0x14fc2958155193a 0x540ef80a3128a))) (q (q (w 0x7ec4c281f10016 0x5429d8535001a 0x7ec4c240f78146 0x5429d8535001a) (w 0x64438441df8146 0xa410a820d0b7e 0xbd419c84e5017e 0x364441812d03ce)) (q (w 0x22c181819b03ea 0x1a0405186ab02aa 0x9cc14f87410dae 0x36607b81df0016) (w 0x194432784210951 0xfe407bc1990496 0x140c04d849d12fa 0x2a420cdc32d0d02)))))) (q (q (q (q (q (w 0x92c0f8c6510c9a 0x34d4347897d0332 0x12340aa819b1106 0x5429d8535001a) (w 0x37c4ac419b8146 0x25140cd80df9696 0x5429d8535001a 0x2bf20cdc1df0146)) (q (w 0x66c06c41f5865a 0x6640f8876e8337 0x139469a868f12fa 0x1aac0aa81a11106) (w 0x14ec29a800d091a 0x3640ef80a3002a 0x14d400680df0336 0x36606c80150a76))) (q (q (w 0x189c43e8149113d 0x31d40a689448337 0x5240d08882829b 0x123435586ff18ea) (w 0x14ec29a800d0146 0x1bfc06c814d002a 0x3409780a3002a 0x12c00a853b0a6a)) (q (w 0xa200ac0150a56 0x17640ea80211a0e 0x22cc42e88708043 0x2c18183528097) (w 0x178c5fc82ee8147 0x2c01040d98bce 0x52612d881c8043 0xcac21283a311b5)))) (q (q (q (w 0x6862eb858c829b 0x26620efc1c31549 0x6b409c417182e2 0x6b662f83b48273) (w 0x27a45ce41f186f2 0x37641a4800c83ff 0x3a2106c745087e 0x44c08d40e982ee)) (q (w 0x2c0ad80f5023a 0x148c294834481eb 0x39405f80288227 0x1d2c0e7411b81d6) (w 0x1d2c02e411d82f2 0x140c279800c80bb 0xc9c19b879682b7 0x85600582348427))) (q (q (w 0x2862117c00b0711 0x2c21842358016 0x76600581d8846f 0xd72120c00b0f3d) (w 0x2c39e42518016 0x96e00588f084ab 0x250212fc00b146d 0x2c14942738016)) (q (w 0xa4e00585c48513 0x232a157c00b0bdd 0x2c14842b78016 0xb86005856a8523) (w 0x68a0a2c00b0289 0x2c08541a38016 0x24e00580928217 0x99a0b9c00b02e5))))) (q (q (q (q (w 0x2c04242678016 0x1ee005807a810b 0xda138c00b04e1 0x2c13b40378016) (w 0x13dc089820c8017 0x29c054820084ef 0xbf401040a98552 0x16630b80588043)) (q (w 0x22aa100c5150fe5 0x13d400642ff81aa 0x802089c5290226 0xd6c11b4201870a) (w 0xc860898d3c846f 0x265a19dc32b0849 0x197425242ff85fe 0x15bc34781a08683))) (q (q (w 0x7542eb85b48343 0x94461c43458ade 0x2e246c186e284a3 0x1c321a9c7290d7a) (w 0x1b144f4875b01a6 0x67c0ce80a70072 0x361c53c81ad0f86 0xcac19d840b029a)) (q (w 0x1a1c1b982a902a2 0xbb416f803481a7 0xbf435885d903aa 0x4e62ed8138806b) (w 0x9420a6c47d1b39 0x81418b42518a0a 0x1a3c24d86730406 0x223c4b186331b56)))) (q (q (q (w 0xafa101c179138a 0xbf4577420582c6 0xbb605e802885bf 0x1b4574803f0111) (w 0x4840eb8361048a 0x1b60a38396807f 0x127a044c1b9093d 0x1a3c17088d10526)) (q (w 0x10cc237808d0012 0x8940b781070852 0x53c3aa4009898a 0x5dc03280ea811b) (w 0x186c12389688243 0x37dc50e41d7854a 0x62122c2a9058a 0x12fc00f424793b6))) (q (q (w 0xd16358834486ab 0x253a1adc62f1121 0x26e44da8bf91baa 0xbbe2f385e305de) (w 0xc2a1aecdd5128d 0xaac3e0837f024a 0x27a441b8155064e 0x49635e86951056)) (q (w 0xf62cf803d0b41 0x1d44155c35d1325 0x55402b82c48617 0x5449f40578d02) (w 0x544c643279262 0x13449e435d9366 0x26f400a8992809b 0x229c00a88b486c3))))))) (q (q (q (q (q (q (w 0x255400a894686ff 0x262400a89a08713 0xe461b38496871f 0x127a136c47f04d9) (w 0x61e246849d030e 0xe8e4c780151371 0x254a1d2c6611279 0x8fc02b43b1972a)) (q (w 0x13c412a4057866e 0x15bc2fc81d1062e 0x1a2c35785d9099a 0x1a040e48438847f) (w 0xeec28641c98652 0x228444d86dd143a 0x956196868106e6 0x6ca18bc4cd1029))) (q (q (w 0x17e434489b70026 0x13342b785d51b66 0x14041ab41b38e8a 0x1eec0eb804e8653) (w 0x1cfc40c85d508f2 0x26c40b8888a809f 0x75e155898882e3 0xd840eb80151bad)) (q (w 0x26ac00a898a8557 0xd5e0ee81d6866f 0x261a155c2ab0711 0xefe4bc83b7802a) (w 0xf1644980151109 0x15a1e7c4e309bd 0x20b44e888370ec6 0x251402e888280af)))) (q (q (q (w 0x5a63a5816887a3 0xf4e4a282f3125d 0xd661ac85f31851 0x25fc4c3800b1149) (w 0x55402b802687ab 0x20dc3b1882d0d02 0x1a040aa8d5e804f 0x25e42e6898a80af)) (q (w 0xf6e64e802107af 0x11a401a80c70835 0x1ac41a281b10462 0x6c620a8320818f) (w 0x2634118c0cb0d66 0xd161ed80c71332 0x7c4c980f103ad 0x99413e83d081e3))) (q (q (w 0x1d8c1dd87530396 0x2a6c42787c90f72 0x904430850b1382 0x18c0328095017e) (w 0xaa41f381550052 0x1fa435e83850d36 0x2420e5c7e70f02 0x52c1e540918542)) (q (w 0x52c1458dfc8297 0x52e4be809110c2 0x11c0a581cb0981 0x25f4255849f0cbe) (w 0x283c5dd8b1b0b7e 0x2ef400a8bb90d5e 0x5643a88bd3068a 0x252a023c3d7091a))))) (q (q (q (q (w 0xce419681f900ba 0xeec43a877e8297 0x212c3dc876313a2 0x90428589c1109e) (w 0xa40318095017e 0xaa41f3868102aa 0x7e2031c6bd0d36 0x38c52c81430eaa)) (q (w 0x1ec411c80608397 0x72c05688a1143e 0xc6c36e82c30046 0x1af4154868102aa) (w 0xa2c4a54061934a 0x17340a5806300c2 0x1d441c28bd3008e 0x56458d8a0f1776))) (q (q (w 0x1abc1a28bbd091a 0x27741eb80151772 0x25c10e4047993a 0xe0c0e48aa50776) (w 0x211441e87c90f72 0x6440d085f1024e 0xcb418d82c3058a 0xf9c340815506e6)) (q (w 0x18635e82a90ae6 0xadc12683ab0491 0x18e181829f0e96 0x11e4093c26716ad) (w 0x206439f8401073a 0x18c4a38061132a 0x263c2df868f0536 0x7c164893101e2)))) (q (q (q (w 0xaea0a5c345008e 0x8540ac801914ba 0x1a3c07c829b091a 0x1abc2b781d1099a) (w 0x93459a824881f3 0x686114829f0e96 0x58c55b802901c5 0xc0c0d041cb818a)) (q (w 0x11c07c801e8343 0x25c626414b8296 0x1f143d881c90776 0xcb418d8135058a) (w 0xf9c340815506e6 0x25320e8c6bd0552 0x12340e8821d823a 0x7464d685730d1e))) (q (q (w 0x24dc0e882771361 0x52c4cc835d131a 0x29ca023c345008e 0x52e07280bf0052) (w 0x30c3088379114d 0xf9c1388035132a 0x746196898d131e 0x26ec088865f0fc9)) (q (w 0x1aa430a8855001a 0x1ae41f689951272 0x5540e889311406 0x26342ec83e70d02) (w 0x6ec10741d18dae 0xa7c3a5808f0492 0x744a381bb8606 0x7c4c680f103a2)))))) (q (q (q (q (q (w 0x370c44e41d1808e 0xf9c1f68399176a 0x83e01086af002a 0x5bc27c83c30489) (w 0xdcc05980af0c0a 0x24f41bb88b30736 0x1abc2468a0f0ea2 0x1d8c3dc87c9075a)) (q (w 0x55434086b9106e 0xd42059c0150a22 0x1d8c1f3824f0152 0x1ee41b983bb0552) (w 0x55434086b9106e 0x1ae410780b28483 0x8428881550d02 0xcfc1d940b3802a))) (q (q (w 0x22d45da8af70776 0x287404b819f0396 0x1a040aa832d0dba 0x307400a851107ce) (w 0x9e407d40978552 0x274c2a08569063a 0x164006801308fe 0x25c1b089831bb2)) (q (w 0x2cc1d18337064e 0x20dc3e487b90ec6 0x11c34081550d72 0x5401085110bb2) (w 0x6845228248812f 0x5402e829f0e96 0x2b9c37b405d8042 0x283c44f83851386)))) (q (q (q (w 0x27a424680b382aa 0x1ae441b882b0f72 0x55436b805d1252 0x8428886af0d02) (w 0x375449440fb802a 0x1d441cd419f927a 0x73c5078a4b02f2 0x845c286af091a)) (q (w 0x3ec02e83888343 0x11c04b81a10dae 0x2bcc456405d83a2 0x32c1b3837905d6) (w 0xcac17340978d66 0x21a404b839902e2 0xf9c17e80cb01d2 0x2f1c0aa86810d72))) (q (q (w 0x9040b84097802a 0x274404b893704aa 0x20dc41687b90ec6 0x11c34081550d72) (w 0x545e3835d135a 0x74402e8097843a 0xc0c0a5405d803e 0x23c3ee80e481d3)) (q (w 0x26207dc30302f2 0xa6c0314099818a 0x49a0a5c9470d1e 0x1cfc093c4790a5e) (w 0x52c1f689951032 0x31c4988a030d72 0x263416480f10bae 0x11c1f3868102aa))))) (q (q (q (q (w 0x3e404b804780ba 0x11e00f805d008e 0x2eec0148af5072d 0xbf401a82df017a) (w 0x774026832d177a 0x323c24f404d8bb2 0x382c17e81d51b82 0xe64489836709ba)) (q (w 0x13435c83e7065a 0x11c34c8681003e 0x11c0ee8ab302aa 0x7c25e83d2809b) (w 0x2da026c047009a 0x15dc636884501da 0x287425e897d1302 0xfb4196831b0d72))) (q (q (w 0xf9c34081550d7a 0x2acc1b980470d32 0xa8a02ec04703ba 0x5e43a580f3045a) (w 0x6ec6f38046812f 0x13437f801f00ba 0x2ef40858bb8809b 0x2f4014820680bb)) (q (w 0x7540858035005e 0xd3201ac5d905fa 0x11fc0f182670286 0x1aa430a8855001a) (w 0xd449f89390e7e 0x17435c88370f92 0x17634081550bb2 0xa3a05bc00b1771)))) (q (q (q (w 0x24e439f88550286 0x2f4c5dd8bb907fe 0x17640ee8155016e 0x18a425e83d4816f) (w 0x1ae415488370f72 0x1a64340805d016e 0x11c00f804d03ba 0x1d0c081405d82aa)) (q (w 0xd4494893f016f 0x11c00f804d03ba 0x2dc5dc403580ba 0x6ec4aa40bd9bfa) (w 0x26ec1c889e081f3 0x18540058855113e 0x3e439f826f0d52 0x2f435c88370f72))) (q (q (w 0x129c34081550bb2 0xd416b81dd0d32 0x11c00f804d00ba 0x18425e89808017) (w 0x7740638e0b1566 0x379a01ac00b008e 0x1a3c0ee829b00c6 0xd4023801f0016)) (q (w 0x1cfc0938260806b 0x7c00585d71bc6 0x11c4338035008e 0x32c0c280e68017) (w 0x5640c6803585fa 0x2c2a48a21091a 0x12ec005404d8b2e 0x55411d405d8b2e)))))))) (q (q (q (q (q (q (q (w 0xefa031c69b0016 0x2c02e80bd897e 0x143416240c78b2e 0x10d207cc6810586) (w 0x34c53c850b015a 0x26046b3888302a2 0x12fc510898512fa 0x165c00583e702aa)) (q (w 0x13406383730d36 0x15dc2a6862281a7 0x1ae425f897d0796 0xcb41cc831b0586) (w 0xf9c340815501a6 0x1a6c15485970016 0x34e02680c706e6 0x21e44c28329093d))) (q (q (w 0x28844c0848d00c2 0x1a3c2b785d7097e 0x1342cb800b01a6 0x2734054404d818e) (w 0x29ec46d87c30072 0xcac710833b14f2 0xf9c340815502a2 0xe61b9869b0552)) (q (w 0x1342cb81d30015 0x34e0b680e880c3 0x3a625f8a211106 0x40e03085970016) (w 0x28844f48c110779 0x40c42e883d097e 0xc0c06385970016 0x288400540c780c2)))) (q (q (q (w 0xb401982168207 0x1a2c11f8b0d048e 0x40c04584bf130a 0x165c00585d9053e) (w 0x1860308303018e 0x864a380211251 0x1892063c5970205 0x2c063808b006a)) (q (w 0x17403080210b2e 0x58c65b4021809a 0xd65bf88a50a66 0x301c4418cbb0f35) (w 0x1ee401a84dd09f2 0x27441f3898101da 0x1d8c50e8023105a 0x21fc34086b9106e))) (q (q (w 0x7744c2832d02aa 0x405883ba809b 0x260415483e7009a 0x1d8c50e80230f72) (w 0x21fc34086b9106e 0x7744c2832d02aa 0x32b426e80348003 0x20dc41687b90002)) (q (w 0xaa434081550d72 0x2c62000c1dd130a 0x58c22c81e31642 0x2c846d540358e7e) (w 0x220c0a184c50846 0xd4452838b07fe 0x464e868f0e7e 0x12f44a28987130a))))) (q (q (q (q (w 0x554510800b003e 0x60ee80210e4e 0x13744c3820312f9 0x97465684bd033a) (w 0x287418380950046 0xc741b280290ff2 0x9341ef895d052a 0x1bdc09d836702e6)) (q (w 0x20b43dc876313a2 0xf9c3408155106e 0x39405681dd0552 0x380a026c30302f2) (w 0x2aca02ec021016e 0x1d2c02e86b9009a 0x4510800b003e 0x1c9c340815503ba))) (q (q (w 0x2652000c2d70042 0x3e416e404d950e 0xaa4390837105d2 0x1ae441b87630f72) (w 0xcb40aa86810b8e 0x2c842838c5080bb 0x38c01480fd0e7e 0x14cc0b182d7057e)) (q (w 0x43c1dc4061932a 0xda412e8cad0472 0x29c03080ad0dee 0x229c011804d110a) (w 0xcb436e805d143a 0x251c510898901e2 0x20b44c782a907ce 0x20dc3b187b90f92)))) (q (q (q (w 0xd741df85c70d72 0x8439386810002 0xeb429c402382aa 0x60008023009b) (w 0x8e07582ed01c9 0x58c22c81e304b1 0xd0438c40618e7e 0x15b42fb40b18d5a)) (q (w 0xf6305803d0ca6 0xa9440784ab0162 0xd9c141855f0e7e 0x9f461983b50772) (w 0x8c43088a50286 0x261c17e812105be 0x201417184bd125e 0x20b441587c913a2))) (q (q (w 0x1a040aa86b9106e 0x12205bc32d03ba 0x2bb462c8037167e 0xbf434782a50956) (w 0x156c23c8088806f 0x25a40d3821f0856 0x1cfc17e8023006e 0x24942e38e030d1e)) (q (w 0x7c05b85bf193a 0x1c9c6f381031442 0x77455980010042 0x1260008e0a806f) (w 0x12405bc1ab14a9 0x15540584037806e 0x1cfc407803d0e3a 0x23ec1b382830abe)))))) (q (q (q (q (q (w 0x50c13e8c330502 0xb7c0118863114e 0xcb451089890242 0x24c417e898f132a) (w 0x274441b87c90002 0x1ae44158805105a 0xdc1ae83bf0b8e 0x55401087270d02)) (q (w 0x1263458250807b 0x295c1af85710f59 0x150c31581b91ad6 0xd9c5ee8adf1ade) (w 0x124442832b1816 0x1ab40aa81fb0e72 0x24c4364868b128e 0x1ae441b87c90002))) (q (q (w 0x1a041ae83bf0b8e 0x264c0aa80210e4e 0xdc4ca8947007a 0xdc4a3803d01e2) (w 0x13a2000c037009a 0x110c28d8517021e 0x244c52f8bab0bc2 0xf9c34081550e22)) (q (w 0x38a01bc373065a 0x234457680290b66 0xf60b1868f09f2 0x30403f81e70271) (w 0x81404882a10b66 0x220c046886100ca 0x171c4c088a5007a 0x844b98037193a)))) (q (q (q (w 0x7c705800b1bce 0x401087270976 0x2292005c1dd1566 0x382c4b98037897a) (w 0x5e404780e50b66 0xc0c00084bb003e 0x2e0ee8ab30016 0xb7c6f38397006d)) (q (w 0x8c0b781f50286 0x425d801f05fa 0x2acc00580b70016 0x152c2b3400b83ba) (w 0x297c41584430986 0xa0435c87111226 0x1a040aa85c700ba 0xdcc196898f07ce))) (q (q (w 0x50c5cb403792f2 0x262416f8023114e 0x1ae441b87c91442 0x1a040aa89790b8e) (w 0xdc49882fd065a 0x843938001131a 0x3bc07240238016 0x28844c48a49011e)) (q (w 0x171c35c88370f72 0x1c9c340815512f2 0xc0c010898d0002 0xaa40058023128e) (w 0x408a89308003 0x60058023128e 0x2c0008a2101e1 0x49411e879c8003))))) (q (q (q (q (w 0x5541bc88d30742 0xcb435e83e70d02 0x20b44e888370f92 0x8e0a38a8c8017) (w 0x91201bc0150b05 0xd9c04a83bb0152 0x14b407180790052 0x1741bf80c502c6)) (q (w 0xe3c1db875106c2 0xe242c48bf5006e 0x129c1f389b3064e 0x1ae441b87630f72) (w 0x8400a8bc70d02 0x126000848d02aa 0x18d4014866b07c1 0x22cc448815701c6))) (q (q (w 0x2b42538241091a 0x1ae441b87b91142 0x400a8bc70d02 0xa602481550042) (w 0x127c09a84f903e9 0x55405986bd0cb6 0x27a441b87b9105a 0x254a026c48d1056)) (q (w 0x86a026c04d0ea2 0x1d44448803b02de 0xeec07c831d00a2 0xaa41b982411142) (w 0x1ae441b87630f72 0x8400a8bc70d02 0x4253848d02aa 0x1ee412a892e8077)))) (q (q (q (w 0x20b44e888370ec6 0x27a40e980d9097e 0x2f1c34086b91056 0x129c0248021002a) (w 0x220a028c1550002 0x14425f80291ace 0x1240e984a70482 0x40108015178e)) (q (w 0x1bec2fc88888053 0x16144c2868b1ace 0x11dc2a884dd0886 0x1e4c01287a3050e) (w 0x2bc0e2812b1616 0x18c6a985150c26 0xc7418f802902ba 0xa6405680f9195e))) (q (q (w 0x9040e488a10776 0x20cc1f382a906e6 0x1d8c3bb87b90f92 0x12fc41a87f5106e) (w 0x20ac4f481d301b2 0x545e386810d72 0x425380490042 0x12fc497805102aa)) (q (w 0x93c1e0889c804b 0xec49e8d6710f6 0x9400f80010092 0xde40058a5e8053) (w 0x1a0419686e50886 0x27440aa86bd18da 0xfec43d400b905a 0x4454e836714b2))))))) (q (q (q (q (q (q (w 0x58c2968b09083a 0x2c44e87bd018a 0x6d419686e509ba 0x36401486bd04aa) (w 0x20dc3b187b907ce 0x20ac4f4882d13a2 0x545e386810d72 0x11c02481550042)) (q (w 0x4012801f094e 0x4402689288023 0x1ae40248025003e 0x400a8bc70d02) (w 0x27ea008c1550042 0x171c0008021039a 0xa659489b0804b 0x425380390049))) (q (q (w 0x129c01080390052 0x2612012c0110002 0x9402385c70c8a 0x960088001094e) (w 0x9401089250021 0x940108e00804b 0x211c07c40258022 0x71c2cc838d173a)) (q (w 0xdcc154832d02aa 0x129c2a780390416 0x840008015178e 0x204a01dc0250022) (w 0x27ec4bd8049891a 0x11c2e38021193a 0x7fa026c001094e 0x18144bb87c30b32)))) (q (q (q (w 0x545e38155009a 0x11c1b9832d0042 0x25ea026c001094e 0x218201ec8a5007a) (w 0xf44fd808d040a 0x25ec4c088a5018a 0x11c2e3804d193a 0x425380210076)) (q (w 0x8449280250022 0x440108e010022 0x5401080111c06 0x1bac15740118002) (w 0x311c6d584751576 0xbe426785510622 0x319458680a509ba 0x50c32d866b093e))) (q (q (w 0x3945b5812d0032 0x1c2c05686bb08b6 0x5541c2851505ba 0xaa40108015178e) (w 0xc0c608848d0a92 0x2292012c0010116 0x1fd4608802506aa 0x20ac41a87b913d2)) (q (w 0x1a040aa86b9106e 0x840008015178e 0x962a480110606 0x1a8a01dc0d30001) (w 0x44010802501fe 0x304401d8870804b 0x27444f4885d139e 0xc0c000882d1056))))) (q (q (q (q (w 0x229409a83a6807b 0x1234608868f0672 0x1ae425f8c9d01d2 0x55401286bd007a) (w 0x400a8bc70d02 0x9600883030042 0x9601280370001 0xf64438dd51121)) (q (w 0x2bac14f85db03ed 0x5e432d899b18ca 0x22c22d80e5025a 0x401083e7091a) (w 0xeec0de80ad0606 0x1d8c1c28aa305ba 0xaa4415880504ae 0x20dc3dc84a7008e))) (q (q (w 0x2f1c34086b91066 0xf40aa8021002a 0x22ca01dc0010076 0x13618180011822) (w 0x1346ea80a31151 0x1f5c109403b8076 0x166c05787d90eba 0xeec28f85190bc6)) (q (w 0x2aac42c8aa305ba 0x1d8c25383e7070a 0x201412b882d13a2 0x20dc3dc82a91056) (w 0x55434086b91066 0x400a8bc70d7a 0x46c000404d8042 0xec02689ff0606)))) (q (q (q (w 0xee00084a7008e 0xec2e3811d12f5 0xee00084a7008e 0x9401d80fb071d) (w 0x440008015094e 0xee2a4818d004b 0x23c07280bf04bd 0x440bc83030116)) (q (w 0x4012803b1266 0x8406780e68023 0x400880cb05fa 0x460b5837e8003) (w 0xa2010c8a10c49 0x1ee40ef82550482 0x20b44e888370ec6 0x1ae441589e901b2))) (q (q (w 0x55425380010d02 0x74c00a85110c4a 0x127c3318018804b 0x151459e801b09aa) (w 0x9046388a4f02d6 0x1f2400a83e704ea 0x27a406c848d106e 0x434086b91056)) (q (w 0x3943128155094e 0x564357843517da 0xa600a8511091a 0x1ee401480ad0041) (w 0x5428886b9106e 0x7a40e981550d02 0x129c05e80250002 0x541ca4021803e)))))) (q (q (q (q (q (w 0x8aa012c007091a 0x34f431a8e150262 0x30f4006812d19e2 0x1acc065848d17da) (w 0x12345f6812d004a 0x9669e86b30196 0xc74469815310a5 0x20dc3e486f9023e)) (q (w 0x434086950d72 0x234c025402982aa 0x38c0a180291286 0x127c11980310d16) (w 0x2cf426a8d93093a 0x20b44e884d70a8a 0x55434086950d72 0x33432484168053))) (q (q (w 0x2174436403b85ae 0x48c0af8c71008f 0x7cc13c8ac48097 0xbc40de85af0b62) (w 0x27470b82150266 0x32c1cf86b30002 0xc340238850809b 0x38c029804d082e)) (q (w 0xec4a181530096 0x34d470a868b0e9a 0x31140148c3d001a 0x1f2416b8015004a) (w 0x20b44e888370f22 0x434086950d72 0x2fb46788d3d02aa 0x8435980cb091a)))) (q (q (q (w 0x9ec5aa402183a6 0x7a012c00102aa 0xdc4d040218042 0x2312010c021002a) (w 0x22840bd889d050a 0xc9a014c0010d02 0x6c01489b90022 0x2fc06287b90032)) (q (w 0x3946718837015a 0x55428881e90d72 0x129c00083e70d02 0x46010816f002a) (w 0x8cc6d0803f00cd 0x1b6409f8bed030e 0x123402484f9098a 0x32c0b780e30002))) (q (q (w 0x84008801b8d66 0x46010801101aa 0xe6c12a800b1139 0x20b44e887630f72) (w 0x9441589e901b2 0x1ae441b87c91286 0xa60aa86810d2a 0x94127800b1121)) (q (w 0x1ae441b87c91286 0x2e0aa86810d2a 0x2c1417f80cb0361 0x2c459891309ba) (w 0x15244a180290d66 0x36441680110042 0x1a5435c882b13d2 0x55425380010d02))))) (q (q (q (q (w 0x21a005c0210ea2 0xcda012c00102aa 0x194451e84a90642 0x412180250f8a) (w 0x24fc06586b3082a 0xcac340815511ae 0xa600a84a7078a 0x11b40de878b15c9)) (q (w 0x40418a833705e2 0x6415c8e170642 0xefc029805b00be 0x129c000815501c6) (w 0x5dc06586b3082a 0x235c49f802910de 0xf14195868102aa 0xa600a84a706fe))) (q (q (w 0x2c014875106c1 0x2e0088021094e 0x314008c1e901c9 0x4010800b02c6) (w 0x2e010800b01aa 0x24a4154838518ad 0x1ae441b87b903d2 0x5400589550d2a)) (q (w 0x6c0aa80010d02 0x2c2a48a4b113e 0x3540f4401b8042 0x1524525801b1726) (w 0x6e000800b0042 0x165436283250f29 0x70416e830f015e 0x20b41f382a9070a)))) (q (q (q (w 0x1a5435c88370f72 0xa60aa80010d02 0x20b40fa832102c9 0x544aa86950d72) (w 0x6c0aa80010d02 0x32c35984150016 0x129c18540378042 0x24a401b89530042)) (q (w 0x6c43e889f0052 0x2c4a7801512aa 0x31400880008017 0x354010800b02c6) (w 0x2d2a005c0210016 0x324000848d17c6 0x6e0e688828023 0xefc49780390432))) (q (q (w 0x17242e984a712f6 0x8644c240218002 0x25641df892f0366 0x174c25380211696) (w 0x8600580010b92 0xefc71081ed0035 0x6c44bd401b894e 0x32c35988a50036)) (q (w 0x2c00089590ba6 0x37c006401b8042 0x2564266801b187a 0x1acc000800b1696) (w 0x174c4a280210196 0x22a2005c0010016 0xe3c4cc89330422 0xa4445401b8002))))))))) (q (q (q (q (q (q (q (q (w 0x1dac1c288aa8043 0x20dc3dc8001078e 0x20ac402882d0ffa 0x19ac1a18aba806f) (w 0x22fc09680190cca 0x30ac01b80ad00f6 0x20dc3dc80150002 0x15642468a391baa)) (q (w 0x8201bc00b0e8e 0x28e401b88ad135a 0x55434086b9091a 0x1ae441b87b904d6) (w 0x434080150a22 0x14b41aa402182aa 0x26c41e3836700f2 0x20dc3dc8001130a))) (q (q (w 0xde0058161018a 0x19941178601055d 0x14f45f68e0900f2 0x275428083290f7e) (w 0x123401b868b0ab2 0xde0058161018a 0x840aa86810d72 0x2baa010c0150a22)) (q (w 0x70400283810326 0x359c1e2803706fe 0x26e44d98361078e 0x1ee425383e70042) (w 0x144435c88370ec6 0x5540008681002a 0x27a42c040218552 0x55434086b91056)))) (q (q (q (w 0xdc08e801a806f 0x20dc3dc800b094e 0x1a0400a85110d72 0x1cba00dc02102aa) (w 0xf3c00685e9087a 0x1e43ce853d0a6e 0x144c2f2836706fa 0x5540e183c70ed6)) (q (w 0x20b43fe83e70d02 0x62441589e9100a 0x1ee400086cd0ec6 0x58406286bd106e) (w 0xd544bf40378016 0xde2a480370073 0x126c39784dd0bd1 0x265c6d5843d0d1e))) (q (q (w 0x14b429e853707fa 0x1dac1b3837d00f2 0x20b43fe8681078e 0x1d8c0c4882b100a) (w 0x20dc3dc80010d9a 0x12340058161018a 0x5a44cc403b806e 0x6c00580370076)) (q (w 0x5428886b90042 0x78200dc1550d02 0x58403c853d0a6e 0x2b41b383370016) (w 0x30ac1e3876b06fe 0x6c4dc89b3000a 0x1ee425380210312 0x20b43fe88370ec6))))) (q (q (q (q (w 0x144435c882b100a 0x5540008681002a 0x24ca00dc625000b 0x14005801b023a) (w 0x10d416580e2800b 0x6e24686af17da 0x22ac6b3805510e1 0xe1445f88af1166)) (q (w 0x2b405f86f70032 0x1ee400583ad07ce 0x434086b9106e 0xa4448402182aa) (w 0x37cc24f868b1166 0x6c2858b3d02da 0x27a40058bed086a 0x5428886b91056))) (q (q (w 0x123435781550d02 0x1444010801b800a 0x142468159002a 0x8842d340218a92) (w 0x26144d48db500aa 0x37cc251868b0d1e 0x3428580531a6a 0x30f45f6843501c6)) (q (w 0x1b3401080c502c2 0x1ee400583ad07ce 0x27a441b87630f22 0x5428886b91056) (w 0x1abc0aa80010d02 0x542c18005091a 0x27a42c085828043 0x144435c80211056)))) (q (q (q (w 0xde0aa8681002a 0x56c00c80f500cd 0x12fc441403b8c92 0xce46da403f90ba) (w 0xfc1e28337008f 0x3469a868f0076 0x58461e8bed01c6 0x129c0108037018a)) (q (w 0x274441b87630016 0x5428886b9105a 0x1abc0aa80010d02 0x86002848d02b2) (w 0xa4033806f0079 0x38c459811109ea 0x5e46ea82ef001a 0x2fb421a801b0a46))) (q (q (w 0x1ae441589e9105a 0x434080150a22 0x12340ac86af02aa 0x2c1d682ab000a) (w 0x279200dc021094e 0x2b404c86f71baa 0xeb425382ab0036 0x1ae441b87b90016)) (q (w 0x55434080150a22 0x3cc006401b8042 0x27fc4548029882a 0x2fb421a850b169e) (w 0x123400286af0016 0x15e200dc01b0042 0xde088800d0e96 0x26400c81791636)))))) (q (q (q (q (q (w 0x1ee4005801b017e 0x5428886b9106e 0x12340ac81550d02 0xa200dc021000a) (w 0x2c6c00581790d5e 0xdc3ee4029891a 0xe3c0bc8b1b0052 0x5400584a70036)) (q (w 0x6e010848d000a 0x1a3c4cf8047132d 0xec69a88870d16 0x283c5f680e3001a) (w 0x6c0628161187a 0x2c24681590042 0x144435c88370ec6 0x5540008681002a))) (q (q (w 0x1efa002c0050d5e 0x14312401b8826 0x24cc08e800a8043 0x39a002c0050042) (w 0x135c59e8d930466 0xbec2468d3d17da 0x542a480cb0d66 0x33ec00f80050016)) (q (w 0x14065800b05f6 0x32c0b0886a8043 0x16002800b0042 0x642c5825b1b55) (w 0x16fc00888bf0d1e 0x2d2c4ac84cd0ade 0x22ca002c001000a 0x2e00288a703ba)))) (q (q (q (w 0x2882008c0050761 0xadc15e4021800a 0x264c1ad868b0042 0x1f241b886290c0a) (w 0x1a0435c88370f72 0xa6154800502aa 0xde3dc84871141 0x123a01dc0611379)) (q (w 0xdc002803b03ba 0x2c010801f02c6 0x20dc0f480110052 0x43408a030d72) (w 0x2e00283a502aa 0x840eb83571565 0x2e002800b075a 0x1ee40028255128d))) (q (q (w 0x274436d88370ec6 0x282a008c155105a 0xdfc02b8163080a 0xcb412583711316) (w 0x144a38011026e 0x20b44e888370ec6 0x55400086810d72 0x233444440118552)) (q (w 0x3ac00c802d098a 0x25405388e919c6 0xda450e81910006 0xcb436e824b06de) (w 0x1d8c3dc81370c52 0x1ae441689d1106e 0x7c0aa80010d02 0x7a40088de70552))))) (q (q (q (q (w 0x1ae441689d10db6 0x2c00086811406 0x14010801f02aa 0x1425e89308007) (w 0xe0018011925e 0x25c2858b4f114d 0x7c002874b0546 0x141d685390042)) (q (w 0xb604b88a48053 0x2ac4010801f097a 0x1a0435c88370f72 0x261a01bc02902aa) (w 0xee3a582a304d2 0x2c00184bd0051 0xdc010801f0076 0x14501800b0006))) (q (q (w 0x1407840038022 0x14510801e8017 0x442a4800a8023 0xbc429883a88017) (w 0x10c2b08223044e 0x29640c0847900ea 0x19dc0dc88230526 0x127c46886d50cd2)) (q (w 0x5bc3478a5d080a 0x1314002854900fa 0x1a0407b402989f2 0x262a01bc32d0002) (w 0x13141fc80370052 0x251c442800b0dae 0xc008854900fa 0x13c3934011800a)))) (q (q (q (w 0xa6002800107b2 0x59c2db8a5d18a1 0x244c12784dd114e 0x218c241800b0672) (w 0x7c0088029004a 0x78a01bc0050042 0x1cfc361839d02ee 0x944318037132a)) (q (w 0x8400f80110052 0x2edc4314025800a 0xd2c39f824309ba 0x194432683d90f8a) (w 0x262c0cc824b08da 0x43408155004a 0x7c00580110672 0x2172012c0050042))) (q (q (w 0x7429c83d9105e 0x44005868102aa 0x14001894700fa 0x4652a800b804a) (w 0x2c00ec1dd1565 0x13e423d8008804b 0xa1425e88608013 0x10c17883670766)) (q (w 0x24334867714b2 0x36ac24f82e10032 0x13e44688423080a 0x20dc3e48003098a) (w 0x434086990d72 0x9419681550016 0x32014c68f0022 0x1cfc59081e304c6))))))) (q (q (q (q (q (q (w 0xee25e8882806f 0x25f2014c00b0052 0x92c014803d897a 0x94000800b0d32) (w 0xc0498944804b 0x2a012c0250022 0x960128029897a 0x9601280291105)) (q (w 0x1cba014c4370015 0x9c086832f06da 0x504489850f09ce 0x20ac4f488370f92) (w 0x1a0400586990d72 0x9e19c81550002 0x7ac30580a112fd 0x1aec16189510e32))) (q (q (w 0x1d6440785f70caa 0xdac1b3837504fe 0x18445283cd032e 0x201441b87630e7e) (w 0x7744e882e31056 0x251401389870d5a 0xce4008846d05e6 0x1ae441680250052)) (q (w 0x4340800b0d32 0x2c25e800302aa 0x5dc24180368007 0x174c00280688017) (w 0x25e2008c0010006 0x400185d3000a 0x25cc0168944804b 0x2d2c02789870432)))) (q (q (q (w 0x174c00889850b92 0x7c01280010006 0xc4ac80050042 0x26c04440278002) (w 0x218444184dd0012 0x1a0442f806d16e6 0xbcc4a2832d004a 0x444c28027125e)) (q (w 0x2d2c02789870d1e 0x174c0028021003e 0x102004c0010006 0x2d4c66080190572) (w 0x1a3c00885bf01c6 0x2d2c358856f009e 0x58c013892f0186 0xc2e98009114a))) (q (q (w 0x14010801f0002 0x6000800312b2 0x176c1808a3315ad 0x1f6a001c001090a) (w 0x145461b40058a16 0x119420487bf114a 0x24bc4bf83730386 0x5540398a690652)) (q (w 0x12fc00080150a22 0x542c180099696 0x2045308aa88023 0xc00881d28043) (w 0x29a4278800f062e 0x8da001c00100e6 0x121418081a512da 0x460008129091a))))) (q (q (q (q (w 0x1cc18c8003003d 0x205c00c40038002 0x9635781590826 0x9e35980cb0329) (w 0xe00080150006 0x20c17b848f06a9 0xc03981dd00d2 0x132c49540038002)) (q (w 0x25b42f5800d0032 0xc040088a690252 0xa600082c68023 0x424286910021) (w 0xd8a008c001025e 0x42ed81a30626 0x28cc16682d10566 0xc36b86910602))) (q (q (w 0x40078001090a 0x2f942ab8018805b 0x142c28a831d18e2 0x1b5c52f89130792) (w 0x19f439a848d1586 0x56a01fc0010d7a 0x2d2c441856f10f2 0x29a424685bf0ba6)) (q (w 0x10d456540418002 0x1b1c5f28a750c72 0x145430585f118e2 0x17a41e4803f0a16) (w 0x1cd40208a5f10b2 0x1af436b86910cfa 0xc2468ac30252 0x28841b986a10002)))) (q (q (q (w 0x1bfc2a4874d005a 0x1b0201fc0030dae 0xfc0e9404186ce 0x266414e8ba2807f) (w 0x244c35c850b0fb6 0x1a8436b8b4b14be 0x433e83730e52 0x96c0128daa8087)) (q (w 0x283424681590032 0x10c023c0010252 0x40018a6909ba 0x221426e80228087) (w 0x8942b080b91086 0x218c23c82ad02ee 0x70c307801705b6 0x142c22a8859131e))) (q (q (w 0x8f43c887b914be 0xdcc35e88370f92 0x19f435c882d13a2 0x8e39486a10ba6) (w 0x210c0b784f91a4d 0x297c2858023008a 0x1dc52e85d3001a 0x10c4c7898912f2)) (q (w 0xb5c038800306e6 0x8e000803f005a 0x12c40b1804100f1 0x25340fe8a75113e) (w 0x11c03b81130d72 0x55433e85d30252 0x8c4a289471292 0xb43508003007e)))))) (q (q (q (q (q (w 0x6441f940238002 0x6fc54481ef054e 0xc741918149103a 0x1e444e88611047a) (w 0x20b410487c90f72 0x216435c85e3106e 0x1a8435e82d700e2 0x433e83730e52)) (q (w 0x27ac3348c66807f 0x234427c8aed161e 0x2d2c2b785bf0d22 0x53443040418002) (w 0x201c33c814f04f2 0x58c298856109ba 0x220c5d2806d114a 0x2d2c30b806b0082))) (q (q (w 0x1b5c23c803f0ba6 0x297403b800d08aa 0x7c00080030cfa 0xb40118de70aa6) (w 0x2652011c001001e 0xf1465e829d006e 0x31401040418002 0x184298899510de)) (q (w 0xccc46b837f0f42 0x55416b8041020e 0x11e400783890cfa 0x860008077001a) (w 0xdfc02380611329 0x8400b857506ba 0xe2405e838f14ba 0x1ae441b8791001e)))) (q (q (q (w 0xc33e83bf0ba6 0x10600081550d36 0x10e011802d0976 0x22945a5857510c1) (w 0x554030804f0016 0x3c4a280030cfa 0x10425389870002 0x104021801f097a)) (q (w 0x3522011c02d0046 0x1af460a836d0916 0x12142dd892e805b 0x4401484bd0002) (w 0x25e435981da8023 0x3c53b8c5905ee 0xa60008691125e 0xc9c4f58b9f0ebd))) (q (q (w 0x10600086d7052e 0xc246829d0462 0x4401483550ba6 0x426440298002) (w 0x401340298052 0xa60118028804f 0x10e01480231c15 0x13743538913130d)) (q (w 0x5145a581af063a 0x29dc62c818b05ee 0xc00785bb128a 0x12f400082b1031e) (w 0xa401180430022 0x4628a81f08007 0x172435c800514bd 0x332c3ed400586e6))))) (q (q (q (q (w 0x8e1b985c90386 0x1954050870505b5 0x400789468053 0x11600082d08087) (w 0xb4a023c001059d 0x434640498002 0x13600086928097 0xaca027c0010561)) (q (w 0x41a340518002 0x15600089f280a7 0x284202bc0011419 0x4509405b8002) (w 0x17e000823480bb 0xe4a031c0011449 0x40ec40658002 0x1ae0008a6880cf))) (q (q (w 0x22f2007c001001d 0x414e406f8002 0x1d600081da80e3 0xaa039c00100e5) (w 0x42dd402b8002 0x1ee00086ee80f3 0x36a03ec00109b5 0x403b407f8002)) (q (w 0x20600082f680ef 0xa42041c00105a9 0x418040878002 0x22e00080e08113) (w 0x16a2046c0010351 0x40a2408f8002 0x24e000818a8123 0x60a04ac0010211)))) (q (q (q (w 0x40f240978002 0x26e00083f28133 0x10ba04ec00101ad 0x419a40a18002) (w 0x29600082968147 0x4ba053c001069d 0x142c5a740018002 0x2a62e486a503fa)) (q (w 0x216419183310891 0x1c1a057c61114be 0x27a438582d9187e 0x20dc3dc81c30052) (w 0x21a014c82b100a 0x19ac0be804908fa 0x1c545812d01c6 0x31940ba80570066))) (q (q (w 0x134246806b0652 0x80431240078006 0x2c0431240b188ea 0x355403340b384f2) (w 0x94c30f821480cf 0x21c03386eb0c7a 0x12433880510166 0x1bfc5da80b1010e)) (q (w 0xc2cb8a8b09ba 0x170401182e480a3 0x2b402888ab113a 0x31940198031000e) (w 0x1ac02b80890652 0x66c37f8dc9009a 0xc34e8597091a 0x187c23e80848047)))))))) (q (q (q (q (w 0x14c37686f102fa 0xac04a80eb00be 0xca4246804d18ca 0x5f2019c00300d6) (w 0xac04380eb08fa 0x3246328a8b00f6 0x1ac1948033000e 0x1e001848d009a)) (q (w 0x6f41aa8c37125d 0x185c43c85bd0b7e 0x343424686af0a16 0xce03583290826) (w 0x442df864711a5 0x19d4024831d010e 0x564569804d0066 0x12343578057102e))) (q (q (w 0xca42098d0d08c6 0xce37f8bb500d6 0x1bfc5da85150bb9 0x227434180048093) (w 0x12400186951156 0xe1401488ee8093 0x252c052889f1bf6 0x124028c0030d2a)) (q (w 0x2d3a024c6ff1b92 0x24dc45685cf0a2a 0x12600180491346 0x244c0528b4f113d) (w 0x4142df8119063a 0x142c231808312d6 0x365c569803101ba 0x185c2098bed102e)))) (q (q (w 0x1243578159004a 0x108c0ad80730e9a 0x123402686ff0a0a 0x1ac26e808900ae) (w 0x8c02840318006 0x22437f8dc90b2e 0x15fc34a80328047 0x66c37f8dc90072)) (w 0xe61aa89448067 0x11c0230066 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761485),(1,229),(2,35725598849623434762407702560726507561),(3,626467181378139984783731835036),(4,569517404549266080930921455657),(5,17114603665),(6,14631420108),(7,193),(8,2596462902913983667587559834517535),(9,139103322218702),(10,2089175),(11,89464311009560253713162257),(12,9798992004),(13,127008023109791),(14,1015895),(15,1835104),(16,557134677544363983501120692240),(17,42041379158821434612927932149267423329),(18,1040449725517127812),(19,17047412919),(20,62644230336379983425463203610921197609),(21,12349153413),(22,520004628371488272627040144805639343120416),(23,17047003262),(24,4543792123470132345033867968634977),(26,140202833338440),(27,140202833739936),(28,15033958464),(29,10469695516),(30,15301640279),(31,314474552747664170370571100201),(32,63475320847241130275422262),(33,14362001472),(34,134152768077988),(35,134153036562610),(36,4665486581091931579009673584189481),(37,2072821),(38,245),(39,1499315),(41,16980091067),(42,12415664168),(43,1761476),(44,1153048513301110991),(45,134152768077997),(46,76171329511625752432754844),(47,16980091054),(48,17114603679),(49,1098979476094845061),(50,1148555906575171740),(52,16980295752),(53,1802455),(54,38388006850631809420746781),(55,9372054009105553481878),(56,15101255837),(57,2064508),(58,9076897068139643592854),(59,1843419),(60,1499300),(61,118210117959814),(62,14161469590),(63,10134560901),(64,1515703),(68,1515560),(69,134153036562579),(70,11074052136),(71,12281454625),(72,1802423),(73,1540279),(74,103366442131496),(75,940897905251622307190927212660),(76,9408974511154088083497),(77,12617924772),(78,118209782013992),(79,62642465764267981188646744037108670486),(80,12282011688),(81,15301640256),(82,12214337590),(83,1157564208965673144),(84,933471774070017014896267698207),(85,139103053725792),(87,2576175536713955090868480648921134),(93,828750303037939752),(94,8456511574),(120,117656066457686),(158,316951037953304099828477124655),(170,129),(172,127008023134343),(173,14832746653),(186,134154848116869),(191,314474553190408538990240333853),(205,864778000343506977),(207,1013409980038512694),(214,2596462902913983654076761086853152),(219,1026915284114505769),(233,12885696576),(234,127005875298344),(238,2072663),(252,125354795409436),(262,1139534415682830551),(276,123709488038047),(291,134155720507524),(310,15101280465),(313,1153061707239055532),(324,12483698833),(326,11879702568),(346,9445746395516646293664),(347,134155519590557),(352,139103523487844),(370,13872419973322676641847),(378,15436529783),(382,12416639016),(386,34438048578032491633065003509288149041905070841886),(388,41873846240070732400129295032850309149),(403,100064014549046),(404,16980353230),(411,125352782102614),(414,114852675792889671651434541),(420,1153045214430683343),(425,4237314471934754689756865842931546928125018140),(426,1835081),(428,63145550654552837448050096844082815053),(445,124825428261902436262141993),(447,86869875015710),(451,15089999660526313381934),(452,105561572687936),(455,123153758814294),(459,38388006850631809420754975),(464,123315119551120690450546719),(466,117659959001142),(479,8456421448),(482,85770363387932),(484,5111459409032178425056063314534417),(486,37783285762968656699187229),(491,125358687723606),(499,67),(501,123709488226439),(515,125358017388676),(538,127008492937366),(543,139103322226893),(552,9335079445721493717047),(583,1139534415145648214),(600,122060220711062),(648,17047142519),(656,34894779011852227108851717953745211829852907749406),(668,117656200593472),(672,1139538264174731440),(698,316947712743041706166929580049),(725,12282159236),(772,73752998419198858200015058),(776,2576175536713955090868480648921148),(786,12214607926),(788,11437373174605322534943),(863,114852675792886372714111036),(903,124826313813698317728014367),(922,37783433390982034291671069),(935,9002839868166621372477),(936,16980386007),(943,8154032906458754457660),(968,3547433),(988,3547447),(989,9445881510652964102334),(990,123709488152735),(996,3547457),(998,12728730841903350251586),(1004,126035018231867610875183154),(1022,3416421),(1026,3383655),(1027,314474553190408538990576066592),(1056,14093884498192089227295),(1057,7896071240446439505981),(1068,572025879535616062),(1124,864791743903596608),(1129,38387674885799676314124319),(1143,1693423836555182181),(1161,4686036001856426614844),(1192,1153061709118496958),(1196,15301681193),(1204,140200551833772),(1208,11437661434119002185778),(1247,96718788228420168440864797),(1256,3416445),(1257,139103322087612),(1268,3383679),(1281,14362787959),(1296,1753185),(1308,16980263069),(1322,1835095),(1327,572025879132880958),(1348,11437553318590417354790),(1366,115461676615252667590754366),(1375,2596457951153752788629761435336736),(1399,123707407655071),(1409,1099003668035420366),(1432,115457138711705833821364255),(1474,141302344679488),(1482,139102583783488),(1490,1134992872836702269),(1493,316948317648849017134981283872),(1501,125354929627166),(1502,125356540239926),(1505,16913301621),(1510,819741998432395327),(1526,1108003719927685270),(1527,886400735277397602011667947561),(1531,2596440602763943589762162969780246),(1571,9298258014618626179228),(1586,134155721130116),(1592,88512699531280),(1595,8228216242957416915008),(1614,15436906601),(1618,123708883902597),(1619,9445795929614452129967),(1624,9335178535360133865692),(1649,12349341831),(1670,127008492937414),(1678,8523251547150365376678),(1700,14093884498192558989367),(1725,108314244595845),(1764,139650862686305),(1772,16980386011),(1777,17046683735),(1786,828750297198477328),(1790,125357211328576),(1797,12214526006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2732224 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1af400884bf1749 0x173c04f82e48023 0x1a5400888ab113a 0x10d405681d30006) (w 0x311c02484cb0b2e 0xc40cd802300e6 0x3724026806b0112 0x3aa011c48d0dfe)) (q (w 0xac04a8031822e 0x1ac246804d18ca 0x19fc0bf40338006 0x44455889d10e2) (w 0xc03584dd0d2a 0x4637f8dc90336 0x9403d802b0061 0x56c019804902b2))) (q (q (w 0xe2018c06b091a 0x4603980310022 0x118c31f828902f9 0x343402986f101d6) (w 0x104c053807b0056 0x1abc0ac80250c2e 0x4451c8329000e 0x2884011848d00d6)) (q (w 0x31c40714007803e 0x256420383c902ea 0x22402b8001018a 0x1cc5e186bd0e6a) (w 0xdcc02681230d2a 0x6c00440118006 0x1b5c03580890652 0x35ec63240098022)))) (q (q (q (w 0x12340268057018a 0x189400480118006 0xdec41540099442 0x173c4a688ef0ada) (w 0x12c404484350812 0x4062801118ee 0x244a580a5128e 0xc37f8dc90d2a)) (q (w 0x9a003c01f000e 0x23402240098dfe 0x9c003401b809a 0x1d2003ca210dfe) (w 0x27400d801901a2 0x1acc026804f05fa 0x3c003801e8037 0x8e065806e800f))) (q (q (w 0x3472003c4bb000d 0x222c02781d500ba 0x134632402590f6 0x16ac001807d0142) (w 0x16c0db402b8142 0xc16089a88063 0x1e003801e8067 0xe6001898b0ea2)) (q (w 0x12c37f80810045 0xe44d440238d66 0x129c01940398006 0xf3445540338072) (w 0xc03880111112 0x165c0028089193a 0x19f41b987290d42 0x28c003898b0066))))) (q (q (q (q (w 0x1dc30440058006 0xe6001804d091a 0x262c00380051346 0x2449a40058006) (w 0x16001898b000a 0x260b180bb01c9 0x2224199806d1156 0x28c0268089056e)) (q (w 0x297a024c003000e 0xdcc4ac803f0a36 0xcc00280490146 0xe5c45540498006) (w 0x23c040874f15de 0xcc0248935009e 0x1400380a3009a 0x1d4424740058006))) (q (q (w 0x19fc0aa83588067 0xe1c1a940498b82 0x15241e685190742 0x21642f18a5f000e) (w 0x1a5435c882d13a2 0x224023405182aa 0xc743ec82a7009a 0x14429086bf098e)) (q (w 0x1ff44e889e90092 0x20b441585e30c1a 0x4f435c885914be 0x1c2a4856d0b82) (w 0x19fc34a815507ce 0xada023c6bd06e6 0x2212029c04d0112 0x130202bc88b0072)))) (q (q (q (w 0x13842f0851f0f9a 0x2afc0d685cd09ce 0xccc0a383cd100e 0x5541f3854900ae) (w 0x1af41b9867f0d2a 0x19e0038053008e 0x4600880391159 0x444c783d70c21)) (q (w 0xccc00180070112 0x11c029806700ae 0xdcc019807307ce 0x46003800505ae) (w 0x12454480510609 0x178c1f381c3027a 0xdcc52f885908ba 0xcf43fe88370f72))) (q (q (w 0x173c35c882d13a2 0x1af40aa86950cfe 0xa9c04d4047800a 0x6fc0f78a890322) (w 0x184405783af063a 0x27a419e8047005a 0x1f243dc879113a2 0x20dc416882b0bc6)) (q (w 0x442e786b910b2 0xdcc01980730d7a 0x5541f3800705ae 0x46002867f0d2a) (w 0x1524039875101e1 0x24c42468040805b 0x234c57788a68083 0x6c04782fd1086)))))) (q (q (q (q (q (w 0x1c02983ad0082 0x1260018bbc808f 0x11c024801b07ad 0x6e001867f075a) (w 0x10649880710081 0x204048874f0ebd 0x6c2e78041009e 0x1c0268011005a)) (q (w 0xfac00c4011800a 0x274c04a808b001a 0x666ec80890096 0xad200dc0890451) (w 0x32016c7451bb2 0xa342a08c9d00b2 0x1d1400c8dd900be 0xb2020c0030b7e))) (q (q (w 0xb62968163087e 0x4c3788479194d 0x32c2023c05f0e8a 0x3438585ff0d76) (w 0x11c10683490a16 0x17c415828d13d2 0x55402080190d72 0x1c6ec804b0d2a)) (q (w 0x142c5568cb08033 0x4c006820d0bfe 0xa44f4894d00b2 0x642e786b91056) (w 0x37640cf889f070a 0x2e140258023005a 0x19fc34a815500e6 0x2fb2006c007001e)))) (q (q (q (w 0x2c0c33582a712e2 0x1342468077012e 0x20dc41687b913a2 0x227c6fe83850d72) (w 0x1a540aa80550036 0x1af4003800f0cfe 0x2532009c003001a 0x1c05480198072)) (q (w 0x4c2e786b9001a 0x19fc0088043001e 0x360aa8695000a 0x1ef42048bef0031) (w 0x20ac402800d113e 0x55400985cf0d72 0x10c002867f0d2a 0x36008800f000e))) (q (q (w 0x3c00680271251 0x3600880430dfe 0x1c008c04d056d 0x12f46fa40138112) (w 0xccc5d58143029e 0x1c3c0ee88711166 0x19fc35c882b06e6 0x554006869f000a)) (q (w 0x227442083a48033 0xc74489401b894e 0x244049807309ba 0x27a400c801b03ba) (w 0x1433f86b91056 0x660aa800d0d3e 0x22400380130012 0x25c464807c8027))))) (q (q (q (q (w 0x2cc4052804f0142 0x1cc00486bd113e 0x129c003800f172a 0x27444f4801302aa) (w 0x1a7c35c882d1056 0x34002867f02aa 0xc5dd40138112 0x1d3c03681f88037)) (q (w 0x213c3dc8629054e 0x774039801b1082 0xc0038011009a 0x94199806c8047) (w 0x1340ee801b00e6 0x8c0038011075a 0x3c6fe80070012 0x1404480130b82))) (q (q (w 0x32009c003001a 0x146c01f401b803a 0x1ae441589e91a92 0x1a7c002867f0b9e) (w 0x347058155001a 0x6e009801b0102 0x6600380110031 0x338c072807f048d)) (q (w 0xc026816301d6 0x1c00d8019003b 0x1600280130b9e 0x3425e800f1289) (w 0xc40224005800a 0xc22840078006 0xc01e8336801b 0x1405e4013800a)))) (q (q (q (w 0x64019838e8033 0x6e03981dd000a 0xdfc1e283710799 0x140268009056e) (w 0xc9c00c838f0047 0x6c2cb82f50b82 0x6600280890026 0x64044801114a9)) (q (w 0x26fc00488a48023 0x12f45d288830112 0x23bc41b87c90dae 0x72012c1550b82) (w 0x7a00ec8a50112 0x6c00884bb004a 0x9600980190d32 0x22741e684bd1799))) (q (q (w 0x21ec25d801f0012 0x6c01280890022 0x6400985c10d32 0xd541df40098056) (w 0x244d980050072 0x378a008c005132a 0xd52008c011000a 0x5449883bf001a)) (q (w 0xd52006c0050022 0x264c1df83d70046 0x280c4988089001a 0xc0028011002a) (w 0xea009c4bb001b 0x34009801f00a6 0x1cfc02e89508027 0x7405a8bf7054e))))))) (q (q (q (q (w 0xccc026815512fe 0xeb403281dd00e6 0x7c25e8089020e 0x5450180090976) (w 0x382c008800d0026 0x2552004c02b001a 0x360028009001e 0x4600780091289)) (q (w 0x3400a84bd0a71 0x2600880050012 0x3652a8005077d 0xda008c005130d) (w 0x4e03b816f04da 0x22944ac867f0611 0x1a44978883006a 0x4c007894512fa))) (q (q (w 0x4400a8155001a 0x1eea00cc0030012 0x18c4b480990aba 0x1c02d80ab194a) (w 0x13c04080790122 0x4c02680150032 0x2400680110a92 0x5a006c355000f)) (q (w 0x1ae401088370f22 0x26cc0aa85110cfe 0x1d4401c800100e6 0x26ac2e8893f132a) (w 0x12f400180050012 0xdfa000c00d000e 0x18433f88630aea 0x256419383370016)))) (q (q (w 0x140048155002a 0x1c00084bd0006 0xbc03c4001801a 0x155401b4003800a) (w 0x16c136809104e6 0x1cfc02780770102 0x340008003009a 0x3c25e83888003)) (w 0x38001000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h74 h76 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732224 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u106 Z1755 106),(R u120 Z2794 120)⟩,⟨⟨Z335,Z3948,Z335,Z335⟩,Z1194,(R u120 Z2053 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R Z668 u69 69),Z4025,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u76 Z1434 76),(R u106 Z2372 106),Z3219⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4108 u100 100),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1570,Z2567,Z3498⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1822,Z2849⟩,⟨⟨(R u65 Z449 65),Z3967,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u120 Z1227 120),(R (R u106 (R Z2167 u74 74) 106) u108 108),(R u57 Z3012 57)⟩,⟨⟨(R Z723 u74 74),Z4044,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1503,Z2404,Z3263⟩,⟨⟨Z906,Z4140,Z906,Z906⟩,Z1597,Z2616,Z3545⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u120 Z2910 120)⟩,⟨⟨(R u76 Z543 76),Z3986,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1309 u28 28),(R u44 (R (R Z2245 u12 12) u42 42) 44),(R u57 Z3112 57)⟩,⟨⟨Z776,Z4065,Z776,Z776⟩,Z1529,Z2428,(R u120 Z3299 120)⟩,⟨Z944,Z1637,(R u60 Z2649 60),Z3602⟩⟩,⟨⟨⟨Z179,(R Z3906 u100 100),Z179,Z179⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R u121 Z2933 121)⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4004,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,(R Z1366 u28 28),Z2339,Z3179⟩,⟨⟨(R u76 Z809 76),Z4086,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1548,(R Z2483 u108 108),Z3331⟩,⟨Z983,Z1656,(R u37 (R u21 Z2710 21) 37),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1033,Z1765,Z2804⟩,⟨⟨(R Z352 u69 69),Z3953,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1206 u56 56),(R u57 Z2083 57),(R u121 Z2977 121)⟩,⟨⟨Z677,Z4029,Z677,Z677⟩,(R u21 Z1449 21),Z2379,Z3233⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4124,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1582,Z2586,Z3508⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1889 101),Z2858⟩,⟨⟨Z476,Z3972,Z476,Z476⟩,(R u57 Z1239 57),Z2188,(R u121 Z3036 121)⟩,⟨⟨Z747,Z4050,Z747,Z747⟩,Z1511,Z2413,Z3268⟩,⟨⟨Z923,Z4146,Z923,Z923⟩,Z1603,Z2625,Z3566⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u101 Z1933 101),(R u57 Z2916 57)⟩,⟨⟨(R u76 Z547 76),Z3990,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1314 u28 28),(R u37 Z2291 37),(R u121 Z3132 121)⟩,⟨⟨Z781,Z4070,Z781,Z781⟩,Z1536,Z2435,Z3306⟩,⟨Z957,Z1641,(R u60 Z2656 60),Z3619⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3911,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z2937 121)⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4008,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1389,(R Z2351 u42 42),Z3184⟩,⟨⟨Z813,Z4090,Z813,Z813⟩,Z1554,(R Z2487 u108 108),Z3399⟩,⟨Z989,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,Z1787,(R Z2829 u56 56)⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,(R u120 Z1217 120),(R u121 (R u106 Z2100 106) 121),(R u121 Z2981 121)⟩,⟨⟨Z688,Z4035,Z688,Z688⟩,(R u85 Z1481 85),Z2389,Z3247⟩,⟨⟨Z883,Z4128,Z883,Z883⟩,Z1586,Z2591,Z3515⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),(R u101 Z1894 101),(R u120 Z2895 120)⟩,⟨⟨Z528,Z3976,Z528,Z528⟩,(R u121 Z1265 121),(R Z2218 u108 108),(R u121 Z3040 121)⟩,⟨⟨Z760,Z4055,Z760,Z760⟩,Z1515,Z2417,(R u60 Z3276 60)⟩,⟨⟨Z929,Z4152,Z929,Z929⟩,(R Z1627 u28 28),Z2639,Z3574⟩⟩,⟨⟨⟨Z139,Z3896,Z139,Z139⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨Z554,(R Z3994 u100 100),Z554,Z554⟩,(R Z1338 u74 74),(R u101 Z2313 101),(R u121 Z3144 121)⟩,⟨⟨Z793,Z4074,Z793,Z793⟩,Z1540,Z2459,Z3318⟩,⟨Z969,Z1646,Z2663,Z3641⟩⟩,⟨⟨⟨Z291,Z3940,Z291,Z291⟩,(R u85 Z1168 85),(R u101 Z2000 101),(R u121 Z2941 121)⟩,⟨⟨Z622,Z4016,Z622,Z622⟩,Z1393,(R u106 Z2361 106),Z3204⟩,⟨⟨Z818,Z4099,Z818,Z818⟩,Z1559,Z2537,Z3445⟩,⟨(R Z1013 u28 28),(R u101 (R u65 Z1692 65) 101),Z2753,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),Z1811,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z415 1),Z3963,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1222,(R u106 Z2160 106),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R Z718 u74 74),Z4040,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u85 Z1490 85),Z2398,Z3259⟩,⟨⟨Z898,Z4134,Z898,Z898⟩,Z1591,Z2601,Z3522⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u101 Z1901 101),(R u120 Z2906 120)⟩,⟨⟨(R Z534 u12 12),Z3982,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u121 Z1277 121),Z2222,(R u60 (R Z3074 u28 28) 60)⟩,⟨⟨Z772,Z4059,Z772,Z772⟩,Z1519,Z2424,(R u120 Z3292 120)⟩,⟨⟨Z933,Z4160,Z933,Z933⟩,(R Z1632 u28 28),Z2644,Z3579⟩⟩,⟨⟨⟨Z160,Z3901,Z160,Z160⟩,(R u21 Z1132 21),(R u37 Z1961 37),(R u57 Z2929 57)⟩,⟨⟨Z564,Z4000,Z564,Z564⟩,(R Z1362 u28 28),(R u101 Z2322 101),Z3162⟩,⟨⟨Z805,(R Z4080 u100 100),Z805,Z805⟩,Z1544,Z2471,Z3323⟩,⟨Z979,Z1650,(R u120 Z2680 120),Z3663⟩⟩,⟨⟨⟨Z305,Z3944,Z305,Z305⟩,Z1182,(R u120 Z2045 120),(R u121 Z2945 121)⟩,⟨⟨Z654,Z4020,Z654,Z654⟩,Z1425,(R u106 Z2368 106),Z3208⟩,⟨⟨(R u76 Z822 76),(R Z4104 u100 100),(R u76 Z822 76),(R u76 Z822 76)⟩,Z1563,Z2560,Z3470⟩,⟨Z1018,Z1712,(R u120 Z2790 120),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1027,(R u106 Z1756 106),(R u120 Z2795 120)⟩,⟨⟨Z346,(R Z3949 u100 100),Z346,Z346⟩,Z1196,(R u120 Z2057 120),(R u57 Z2951 57)⟩,⟨⟨(R Z669 u69 69),Z4026,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u76 Z1437 76),(R u106 Z2373 106),Z3220⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4109 u100 100),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1571,Z2577,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u44 Z1827 44),Z2850⟩,⟨⟨(R u65 Z450 65),Z3968,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1228 120),(R u106 (R Z2168 u74 74) 106),(R u57 Z3013 57)⟩,⟨⟨Z724,Z4045,Z724,Z724⟩,Z1504,Z2409,Z3264⟩,⟨⟨Z920,Z4141,Z920,Z920⟩,Z1599,Z2618,Z3546⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3876,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u120 Z2911 120)⟩,⟨⟨(R u76 Z544 76),Z3987,(R u76 Z544 76),(R u76 Z544 76)⟩,(R Z1310 u28 28),(R u37 Z2278 37),(R u57 Z3117 57)⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,Z1530,Z2430,Z3300⟩,⟨Z945,Z1638,Z2650,Z3614⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3908,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1143 21),(R u101 Z1986 101),(R u121 Z2934 121)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4005,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,Z1375,Z2343,Z3180⟩,⟨⟨(R u76 Z810 76),Z4087,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1550,(R Z2484 u108 108),Z3339⟩,⟨Z984,Z1657,(R u37 (R u21 Z2716 21) 37),Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,Z1773,Z2806⟩,⟨⟨Z375,Z3954,Z375,Z375⟩,Z1213,(R Z2086 u42 42),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z683,Z4032,Z683,Z683⟩,Z1470,Z2382,Z3234⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4125,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1583,Z2588,Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u101 Z1890 101),(R u120 Z2887 120)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3973,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u57 Z1242 57),Z2213,(R u121 Z3037 121)⟩,⟨⟨Z748,Z4051,Z748,Z748⟩,Z1512,Z2414,(R u60 Z3270 60)⟩,⟨⟨Z924,Z4147,Z924,Z924⟩,Z1605,Z2626,Z3568⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u101 Z1934 101),(R u57 Z2918 57)⟩,⟨⟨(R u76 Z548 76),Z3991,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1332,(R u101 Z2304 101),(R u121 Z3137 121)⟩,⟨⟨Z785,Z4071,Z785,Z785⟩,Z1537,Z2439,(R u120 Z3310 120)⟩,⟨Z959,Z1642,Z2657,Z3620⟩⟩,⟨⟨⟨Z284,Z3913,Z284,Z284⟩,(R u85 Z1157 85),(R u101 Z1997 101),(R u121 Z2938 121)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4013,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,Z1390,(R u106 Z2356 106),Z3198⟩,⟨⟨(R u76 Z814 76),Z4092,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1556,Z2488,Z3412⟩,⟨Z990,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,Z1808,(R Z2830 u56 56)⟩,⟨⟨Z405,Z3960,Z405,Z405⟩,(R u120 Z1218 120),(R u121 Z2102 121),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z705,Z4036,Z705,Z705⟩,(R u85 Z1482 85),Z2390,Z3255⟩,⟨⟨Z894,Z4131,Z894,Z894⟩,Z1587,Z2592,Z3517⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R u120 Z2901 120)⟩,⟨⟨Z529,Z3979,Z529,Z529⟩,(R u121 Z1268 121),(R Z2219 u108 108),(R u121 Z3041 121)⟩,⟨⟨Z766,Z4056,Z766,Z766⟩,Z1516,Z2418,(R u60 Z3277 60)⟩,⟨⟨Z930,Z4153,Z930,Z930⟩,(R Z1628 u28 28),Z2641,Z3575⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,Z1128,(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨Z556,Z3997,Z556,Z556⟩,(R Z1339 u74 74),(R u101 Z2316 101),(R u121 Z3150 121)⟩,⟨⟨Z797,Z4077,Z797,Z797⟩,Z1541,Z2464,Z3319⟩,⟨Z970,Z1647,(R u60 Z2667 60),Z3649⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3941,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1169 85),Z2009,(R u121 Z2942 121)⟩,⟨⟨(R Z643 u5 5),Z4017,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1421,(R u106 Z2362 106),Z3205⟩,⟨⟨Z819,Z4100,Z819,Z819⟩,Z1560,Z2541,Z3447⟩,⟨(R Z1014 u28 28),(R u101 (R u65 Z1698 65) 101),Z2770,Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,(R u21 Z1045 21),(R Z1813 u100 100),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z443 65),Z3964,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u120 Z1223 120),(R (R u106 Z2164 106) u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R Z719 u74 74),Z4041,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u85 Z1493 85),Z2399,Z3260⟩,⟨⟨Z899,Z4135,Z899,Z899⟩,Z1592,Z2607,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2907 120)⟩,⟨⟨(R u76 Z539 76),Z3983,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u121 Z1280 121),(R u60 (R u44 Z2229 44) 60),Z3105⟩,⟨⟨Z773,Z4060,Z773,Z773⟩,Z1520,Z2425,Z3293⟩,⟨⟨Z934,Z4161,Z934,Z934⟩,Z1634,Z2645,Z3591⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3902,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1133 21),(R u37 Z1970 37),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z596 76),Z4001,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1363 u28 28),Z2325,Z3166⟩,⟨⟨Z806,Z4083,Z806,Z806⟩,Z1545,Z2476,Z3325⟩,⟨Z980,Z1652,(R u120 Z2686 120),Z3665⟩⟩,⟨⟨⟨Z308,Z3945,Z308,Z308⟩,Z1187,Z2046,Z2946⟩,⟨⟨Z656,Z4021,Z656,Z656⟩,(R u76 Z1426 76),Z2369,Z3209⟩,⟨⟨Z823,(R Z4105 u100 100),Z823,Z823⟩,Z1565,Z2562,Z3488⟩,⟨Z1019,Z1724,(R u120 Z2791 120),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1028,(R u106 Z1758 106),Z2796⟩,⟨⟨(R Z347 u69 69),Z3951,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1199,(R Z2059 u100 100),(R u57 Z2953 57)⟩,⟨⟨(R Z670 u69 69),Z4027,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1442 u124 124),(R u106 Z2374 106),Z3226⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4112 u100 100),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1572,Z2579,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),Z1841,Z2851⟩,⟨⟨(R Z455 u74 74),(R Z3969 u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,Z1229,(R (R u106 (R Z2169 u74 74) 106) u108 108),(R u57 Z3014 57)⟩,⟨⟨Z728,Z4048,Z728,Z728⟩,Z1506,Z2411,(R u60 Z3265 60)⟩,⟨⟨Z921,Z4142,Z921,Z921⟩,Z1600,Z2619,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),(R u37 Z1915 37),(R u57 Z2914 57)⟩,⟨⟨(R u76 Z545 76),Z3988,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1311 u28 28),(R u37 Z2281 37),(R u57 Z3118 57)⟩,⟨⟨Z779,(R Z4067 u100 100),Z779,Z779⟩,Z1532,Z2432,(R u120 Z3304 120)⟩,⟨Z954,Z1639,Z2651,Z3615⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3909,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4006,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,Z1379,Z2345,Z3181⟩,⟨⟨Z811,Z4088,Z811,Z811⟩,Z1551,Z2485,Z3341⟩,⟨Z985,Z1658,(R u37 (R u21 Z2719 21) 37),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,Z1775,Z2823⟩,⟨⟨Z401,Z3955,Z401,Z401⟩,(R u120 Z1215 120),(R u121 (R u106 Z2093 106) 121),(R u121 Z2979 121)⟩,⟨⟨Z684,Z4033,Z684,Z684⟩,(R u85 Z1475 85),Z2385,Z3235⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4126,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1584,Z2589,Z3510⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R u120 Z2888 120)⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,(R u57 Z1248 57),Z2214,(R u121 Z3038 121)⟩,⟨⟨Z749,Z4052,Z749,Z749⟩,Z1513,Z2415,(R u60 Z3271 60)⟩,⟨⟨Z925,Z4148,Z925,Z925⟩,Z1606,Z2627,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨⟨Z550,Z3992,Z550,Z550⟩,(R Z1335 u74 74),(R u101 Z2310 101),(R u121 Z3138 121)⟩,⟨⟨Z787,Z4072,Z787,Z787⟩,Z1538,(R u44 Z2442 44),(R Z3313 u124 124)⟩,⟨Z967,Z1643,(R u60 Z2661 60),Z3635⟩⟩,⟨⟨⟨Z287,Z3916,Z287,Z287⟩,(R u85 Z1166 85),(R u101 Z1998 101),(R u121 Z2939 121)⟩,⟨⟨Z619,Z4014,Z619,Z619⟩,Z1391,Z2358,Z3200⟩,⟨⟨(R u76 Z815 76),Z4093,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1557,(R u57 Z2490 57),Z3425⟩,⟨Z993,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,Z1809,(R u120 Z2837 120)⟩,⟨⟨Z406,Z3961,Z406,Z406⟩,Z1219,(R u121 Z2106 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z707,Z4037,Z707,Z707⟩,(R u85 Z1487 85),Z2392,Z3257⟩,⟨⟨Z896,Z4132,Z896,Z896⟩,Z1588,Z2593,Z3519⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1896 101),(R u120 Z2903 120)⟩,⟨⟨Z531,Z3980,Z531,Z531⟩,(R u121 Z1271 121),(R Z2220 u108 108),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z769,Z4057,Z769,Z769⟩,Z1517,Z2420,Z3280⟩,⟨⟨Z931,Z4158,Z931,Z931⟩,(R Z1629 u28 28),Z2642,Z3577⟩⟩,⟨⟨⟨Z147,Z3898,Z147,Z147⟩,(R u21 Z1130 21),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z557,Z3998,Z557,Z557⟩,(R Z1340 u74 74),(R u101 Z2317 101),Z3155⟩,⟨⟨(R Z800 u12 12),Z4078,(R Z800 u12 12),(R Z800 u12 12)⟩,Z1542,Z2465,Z3321⟩,⟨Z971,Z1648,(R u120 Z2674 120),Z3658⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3942,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),Z2011,(R u121 Z2943 121)⟩,⟨⟨Z645,Z4018,Z645,Z645⟩,Z1422,(R u106 Z2366 106),Z3206⟩,⟨⟨(R u76 Z820 76),Z4101,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1561,Z2548,Z3465⟩,⟨(R Z1015 u28 28),(R u101 (R u65 Z1703 65) 101),Z2771,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1046 21),(R Z1814 u100 100),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z446 65),Z3965,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1224 120),(R (R u106 (R Z2165 u74 74) 106) u108 108),(R u57 Z3010 57)⟩,⟨⟨(R Z720 u74 74),Z4042,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1500,Z2401,Z3261⟩,⟨⟨Z901,Z4136,Z901,Z901⟩,Z1595,Z2613,Z3525⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3873,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),Z1905,(R u120 Z2908 120)⟩,⟨⟨(R u76 Z541 76),Z3984,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1282,(R u60 (R u44 Z2231 44) 60),(R u57 Z3106 57)⟩,⟨⟨Z774,Z4063,Z774,Z774⟩,Z1524,Z2426,Z3294⟩,⟨⟨Z936,Z4167,Z936,Z936⟩,Z1635,Z2646,Z3593⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3904,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1140 21),(R u37 Z1972 37),(R u121 Z2931 121)⟩,⟨⟨(R u76 Z597 76),Z4002,(R u76 Z597 76),(R u76 Z597 76)⟩,(R Z1364 u28 28),Z2329,Z3175⟩,⟨⟨Z807,Z4084,Z807,Z807⟩,Z1546,Z2477,Z3327⟩,⟨Z981,Z1654,(R (R Z2697 u100 100) u124 124),Z3666⟩⟩,⟨⟨⟨Z309,Z3946,Z309,Z309⟩,Z1190,(R u120 Z2047 120),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z657,(R Z4022 u100 100),Z657,Z657⟩,(R u76 Z1428 76),Z2370,Z3210⟩,⟨⟨Z827,(R Z4106 u100 100),Z827,Z827⟩,Z1566,Z2563,Z3491⟩,⟨Z1020,Z1728,(R u120 Z2792 120),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,(R Z1761 u100 100),Z2797⟩,⟨⟨(R Z349 u69 69),Z3952,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1205 u56 56),Z2064,(R u57 Z2955 57)⟩,⟨⟨Z671,Z4028,Z671,Z671⟩,Z1447,Z2375,Z3232⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4113 u100 100),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1580,Z2583,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),Z2852⟩,⟨⟨Z465,Z3971,Z465,Z465⟩,Z1235,Z2170,(R u57 Z3015 57)⟩,⟨⟨Z745,Z4049,Z745,Z745⟩,Z1507,Z2412,Z3267⟩,⟨⟨Z922,Z4143,Z922,Z922⟩,Z1601,Z2620,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u101 Z1932 101),(R u57 Z2915 57)⟩,⟨⟨(R u76 Z546 76),Z3989,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1312 u28 28),(R u37 Z2287 37),(R u57 Z3124 57)⟩,⟨⟨Z780,Z4069,Z780,Z780⟩,Z1533,Z2434,(R u120 Z3305 120)⟩,⟨Z956,Z1640,(R u60 Z2655 60),Z3616⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3910,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1154,(R u101 Z1995 101),(R u121 Z2936 121)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4007,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,Z1388,Z2349,Z3182⟩,⟨⟨Z812,Z4089,Z812,Z812⟩,Z1553,(R Z2486 u108 108),Z3372⟩,⟨Z988,Z1659,(R u37 (R u21 Z2720 21) 37),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1784,Z2824⟩,⟨⟨Z403,Z3956,Z403,Z403⟩,Z1216,(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z687,Z4034,Z687,Z687⟩,(R u85 Z1478 85),Z2388,Z3236⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4127,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1585,Z2590,Z3512⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R u101 Z1892 101),(R u120 Z2889 120)⟩,⟨⟨Z524,Z3975,Z524,Z524⟩,(R u57 Z1251 57),(R Z2217 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z756,(R Z4053 u100 100),Z756,Z756⟩,Z1514,Z2416,Z3274⟩,⟨⟨Z927,Z4149,Z927,Z927⟩,Z1620,Z2630,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R u57 Z2920 57)⟩,⟨⟨Z551,(R Z3993 u100 100),Z551,Z551⟩,(R Z1337 u74 74),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨⟨Z791,Z4073,Z791,Z791⟩,Z1539,(R u44 Z2448 44),Z3317⟩,⟨Z968,Z1644,(R u60 Z2662 60),Z3639⟩⟩,⟨⟨⟨Z288,Z3917,Z288,Z288⟩,(R u85 Z1167 85),(R u101 Z1999 101),(R u121 Z2940 121)⟩,⟨⟨Z621,Z4015,Z621,Z621⟩,Z1392,Z2359,Z3201⟩,⟨⟨(R u76 Z816 76),Z4094,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1558,(R u121 Z2516 121),Z3427⟩,⟨(R Z1011 u28 28),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z1810,(R u120 Z2838 120)⟩,⟨⟨(R u1 Z408 1),Z3962,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1221 120),(R u121 Z2109 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z713,(R Z4038 u100 100),Z713,Z713⟩,(R u85 Z1488 85),Z2394,Z3258⟩,⟨⟨Z897,Z4133,Z897,Z897⟩,Z1589,Z2594,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u101 Z1898 101),(R u120 Z2904 120)⟩,⟨⟨Z532,Z3981,Z532,Z532⟩,(R u121 Z1274 121),(R Z2221 u108 108),(R u60 (R u44 Z3069 44) 60)⟩,⟨⟨Z771,Z4058,Z771,Z771⟩,Z1518,Z2421,(R u60 Z3283 60)⟩,⟨⟨Z932,Z4159,Z932,Z932⟩,(R Z1631 u28 28),Z2643,Z3578⟩⟩,⟨⟨⟨Z153,Z3899,Z153,Z153⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨⟨Z558,Z3999,Z558,Z558⟩,Z1341,(R u101 Z2320 101),Z3158⟩,⟨⟨(R u76 Z804 76),(R Z4079 u100 100),(R u76 Z804 76),(R u76 Z804 76)⟩,Z1543,Z2470,Z3322⟩,⟨Z972,Z1649,Z2677,Z3661⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3943,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1171 85),Z2026,(R u121 Z2944 121)⟩,⟨⟨Z650,Z4019,Z650,Z650⟩,(R u76 Z1423 76),(R u106 Z2367 106),Z3207⟩,⟨⟨(R u76 Z821 76),Z4102,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1562,Z2554,Z3467⟩,⟨Z1016,(R u101 (R u65 Z1704 65) 101),(R Z2776 u56 56),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1049 21),(R u44 Z1820 44),(R u120 Z2842 120)⟩,⟨⟨(R u65 Z447 65),Z3966,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1226 120),(R (R u106 (R Z2166 u74 74) 106) u108 108),(R u57 Z3011 57)⟩,⟨⟨(R Z722 u74 74),Z4043,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1501,Z2402,Z3262⟩,⟨⟨Z903,Z4139,Z903,Z903⟩,Z1596,Z2615,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R u120 Z2909 120)⟩,⟨⟨(R u76 Z542 76),Z3985,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1288,(R u60 (R u44 Z2240 44) 60),(R u57 Z3111 57)⟩,⟨⟨Z775,Z4064,Z775,Z775⟩,Z1527,Z2427,(R u120 Z3298 120)⟩,⟨Z941,Z1636,Z2647,Z3596⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3905,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u21 Z1141 21),(R u37 Z1974 37),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z599 76),Z4003,(R u76 Z599 76),(R u76 Z599 76)⟩,(R Z1365 u28 28),Z2332,Z3178⟩,⟨⟨(R u76 Z808 76),Z4085,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1547,(R Z2482 u108 108),Z3328⟩,⟨Z982,Z1655,Z2700,Z3668⟩⟩,⟨⟨⟨Z334,Z3947,Z334,Z334⟩,Z1193,(R u120 Z2051 120),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R Z666 u69 69),Z4024,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u76 Z1432 76),Z2371,Z3211⟩,⟨⟨Z830,(R Z4107 u100 100),Z830,Z830⟩,Z1569,Z2565,Z3495⟩,⟨Z1021,(R Z1734 u42 42),(R u120 Z2793 120),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
