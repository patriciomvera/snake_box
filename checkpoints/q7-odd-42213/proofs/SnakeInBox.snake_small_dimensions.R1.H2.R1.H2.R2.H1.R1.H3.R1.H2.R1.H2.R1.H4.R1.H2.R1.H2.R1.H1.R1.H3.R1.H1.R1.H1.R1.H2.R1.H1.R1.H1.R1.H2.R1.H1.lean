import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2727040 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 93696104730988573316399126) (lf 107598678076773038304280612) (lf 136351656640566)) (node (lf 12013723795) (lf 69823216672815) (lf 8121131061) (lf 12013723795)) (node (lf 1302559) (lf 1794255) (lf 70927023808609) (lf 1302559)) (node (lf 127005875314855) (lf 104576584825608357357961242) (lf 3506553) (lf 127005875314855))) (node (node (lf 1105927) (lf 8120623129) (lf 9076870068535266164902) (lf 1835104)) (node (lf 12147925125) (lf 140200551833759) (lf 17114783975) (lf 12147925125)) (node (lf 53330676293663) (lf 7449747535) (lf 1157564759124213952) (lf 53330676293663)) (node (lf 1044931881915957384) (lf 15101305037) (lf 86871082516496) (lf 1044931881915957384))) (node (node (lf 9731907717) (lf 16845889723) (lf 68726792429613) (lf 9731907717)) (node (lf 100615985488019) (lf 1153027620231053472) (lf 17114833147) (lf 100615985488019)) (node (lf 123705863954585) (lf 15101206733) (lf 3547567) (lf 123705863954585)) (node (lf 15906349229) (lf 69825364451415) (lf 100066027552796) (lf 15906349229))) (node (node (lf 43432789811215) (lf 139101174472885) (lf 958515) (lf 43432789811215)) (node (lf 87971199090824) (lf 13893165191) (lf 1139548160517701820) (lf 87971199090824)) (node (lf 99517145063557) (lf 120960373522580) (lf 3440993) (lf 99517145063557)) (node (lf 864788446912544936) (lf 106390194929471084095537184) (lf 105564391079976) (lf 864788446912544936)))) (node (node (node (lf 9798992004) (lf 1107986125593821334) (lf 1062977070778040516) (lf 123158187999296)) (node (lf 99516071190675) (lf 106115691405471) (lf 8121147495) (lf 99516071190675)) (node (lf 122608365609119) (lf 7315529805) (lf 70926620958785) (lf 122608365609119)) (node (lf 1035927981531660455) (lf 9224371956933029675162) (lf 3416479) (lf 1035927981531660455))) (node (node (lf 10134610055) (lf 3557105689) (lf 57731273498665) (lf 136354743648356)) (node (lf 47830836387863) (lf 9371806279240076607646) (lf 16577650871) (lf 47830836387863)) (node (lf 53328528777233) (lf 14966989007) (lf 3416479) (lf 53328528777233)) (node (lf 1532077) (lf 123709890863261) (lf 139647641436176) (lf 1532077))) (node (node (lf 92919001391241) (lf 68723839311925) (lf 130307430383788) (lf 92919001391241)) (node (lf 118209782145159) (lf 1679557) (lf 17114816699) (lf 118209782145159)) (node (lf 123705863938193) (lf 1728595) (lf 3244363) (lf 123705863938193)) (node (lf 12819243183) (lf 123710025195735) (lf 1277980) (lf 12819243183))) (node (node (lf 927828394321764486) (lf 103915996946589) (lf 2056439) (lf 927828394321764486)) (node (lf 102815008792731) (lf 1035945575865442438) (lf 115457138711704186634616894) (lf 102815008792731)) (node (lf 125906229502117) (lf 103366625961301253300994070) (lf 3424613) (lf 125906229502117)) (node (lf 12550840499) (lf 123710025113761) (lf 117659824472116) (lf 12550840499)))) (node (node (node (lf 11074084997) (lf 3691421737) (lf 1062977070777794724) (lf 136352327729216)) (node (lf 86321931657349) (lf 140200686117047) (lf 8523800663) (lf 86321931657349)) (node (lf 8191210140627843072142) (lf 14027432133) (lf 141304358969569) (lf 8191210140627843072142)) (node (lf 97318121824421) (lf 68725987057741) (lf 3359103) (lf 97318121824421))) (node (node (lf 13356032135) (lf 8120705065) (lf 16712016103) (lf 2064508)) (node (lf 87421443301523) (lf 106115691323553) (lf 140754200477928) (lf 87421443301523)) (node (lf 53330676293657) (lf 8781650092566125265038) (lf 3162411) (lf 53330676293657)) (node (lf 7315234853) (lf 9298167940976811278492) (lf 100065759117336) (lf 7315234853))) (node (node (lf 24740957921293) (lf 95507501207548606221221916) (lf 69826438291503) (lf 24740957921293)) (node (lf 88520954929301) (lf 15369543813) (lf 114852675792889672658288700) (lf 88520954929301)) (node (lf 123708011454617) (lf 1794259) (lf 3293521) (lf 123708011454617)) (node (lf 16040452263) (lf 140202833862863) (lf 100066161770526) (lf 16040452263))) (node (node (lf 7674566190327676371080) (lf 9298023808194401632412) (lf 2056403) (lf 7674566190327676371080)) (node (lf 33537319477275) (lf 114362498449544) (lf 9445881521099733975230) (lf 33537319477275)) (node (lf 1026915284316102788) (lf 999917328870719638) (lf 3178861) (lf 1026915284316102788)) (node (lf 1482805) (lf 1153045214564941984) (lf 1474612) (lf 1482805)))) (node (node (node (lf 11074183301) (lf 4362526745) (lf 108203214755541699262988326) (lf 1753174)) (node (lf 10268876933) (lf 140200551866551) (lf 17114800375) (lf 10268876933)) (node (lf 53328528793629) (lf 15906480325) (lf 141304224751809) (lf 53328528793629)) (node (lf 128104447385737) (lf 139103322218715) (lf 3506559) (lf 128104447385737))) (node (node (lf 10268778631) (lf 4228358203) (lf 15638241449) (lf 10268778631)) (node (lf 100615985504407) (lf 141300197630113) (lf 2056315) (lf 100615985504407)) (node (lf 106113677910173) (lf 1513254010252525584) (lf 3522869) (lf 106113677910173)) (node (lf 15906250925) (lf 69825498701911) (lf 1245208) (lf 15906250925))) (node (node (lf 95118293082253) (lf 103916399665309) (lf 131407076245678) (lf 95118293082253)) (node (lf 720660063086346376) (lf 1630279) (lf 139104127525053) (lf 720660063086346376)) (node (lf 1351717) (lf 14161584277) (lf 3440987) (lf 1351717)) (node (lf 97318524493969) (lf 8265145767599913156766) (lf 125354929586206) (lf 97318524493969))) (node (node (lf 10134659219) (lf 69823350956079) (lf 1728691) (lf 10134659219)) (node (lf 121508719763613) (lf 127557309071496) (lf 2105473) (lf 121508719763613)) (node (lf 100617059377319) (lf 66526963769431) (lf 3375481) (lf 100617059377319)) (node (lf 99517749035156) (lf 15504023779) (lf 117659958689846) (lf 99517749035156))))) (node (node (node (node (lf 1106053) (lf 855784546461073558) (lf 107598678058756990325784612) (lf 138550679928886)) (node (lf 14161207443) (lf 69823216672799) (lf 8389566565) (lf 14161207443)) (node (lf 86441664369572614550798358) (lf 14631420108) (lf 70927023808577) (lf 86441664369572614550798358)) (node (lf 127004935774343) (lf 14967087323) (lf 3187075) (lf 127004935774343))) (node (node (lf 10134560903) (lf 4362510377) (lf 9076870067985174806694) (lf 136354475212896)) (node (lf 6641530511650192507012) (lf 140200551768223) (lf 17114783927) (lf 6641530511650192507012)) (node (lf 35736342732825) (lf 6375989319) (lf 1157563659344150720) (lf 35736342732825)) (node (lf 1044931881915941000) (lf 16980386013) (lf 123154966773776) (lf 1044931881915941000))) (node (node (lf 92919001325701) (lf 9224227824150620029082) (lf 1639378441399271468) (lf 92919001325701)) (node (lf 118209782145171) (lf 1153027620096835744) (lf 16980599003) (lf 118209782145171)) (node (lf 123708011454623) (lf 123709085556881) (lf 3227973) (lf 123708011454623)) (node (lf 15906218125) (lf 52232909938719) (lf 105563585773596) (lf 15906218125))) (node (node (lf 87420906365063) (lf 106115557073053) (lf 1007735) (lf 87420906365063)) (node (lf 32437673631771) (lf 15503909063) (lf 1153060608667254972) (lf 32437673631771)) (node (lf 125906229469349) (lf 14765555860) (lf 3490145) (lf 125906229469349)) (node (lf 864788446912544912) (lf 106390194929471084095471648) (lf 1376296) (lf 864788446912544912)))) (node (node (node (lf 1089541) (lf 1107989974220062870) (lf 1062977070778040484) (lf 125357211287616)) (node (lf 10268876947) (lf 140200686117051) (lf 8121147479) (lf 10268876947)) (node (lf 87421577519247) (lf 6241755205) (lf 141304359002361) (lf 87421577519247)) (node (lf 1035923583082487942) (lf 1810525) (lf 3441021) (lf 1035923583082487942))) (node (node (lf 11208351879) (lf 8120606761) (lf 66527500738601) (lf 138553766936676)) (node (lf 47832447000599) (lf 1581121) (lf 2039929) (lf 47832447000599)) (node (lf 53330676293661) (lf 16040730831) (lf 3547567) (lf 53330676293661)) (node (lf 1532079) (lf 16980353229) (lf 85772107743256) (lf 1532079))) (node (node (lf 10268844169) (lf 68723839311901) (lf 138554371571884) (lf 10268844169)) (node (lf 7895918115861830975622) (lf 15369609413) (lf 2072701) (lf 7895918115861830975622)) (node (lf 123708011454621) (lf 6107619411) (lf 3293515) (lf 123708011454621)) (node (lf 16040468655) (lf 140202833862875) (lf 136349911810076) (lf 16040468655))) (node (node (lf 114910844559501) (lf 139100905971885) (lf 2023651) (lf 114910844559501)) (node (lf 120407194837147) (lf 15638077639) (lf 140204578824383) (lf 120407194837147)) (node (lf 125905692565637) (lf 103367511432038939215151126) (lf 3359079) (lf 125905692565637)) (node (lf 12148170899) (lf 141302345474209) (lf 123157382692916) (lf 12148170899)))) (node (node (node (lf 13221568645) (lf 3691421721) (lf 1892455) (lf 139650862661696)) (node (lf 99516339658901) (lf 106115691307167) (lf 8523800631) (lf 99516339658901)) (node (lf 1318945) (lf 14832771277) (lf 141304358969537) (lf 1318945)) (node (lf 92919941079177) (lf 68725987057693) (lf 3383707) (lf 92919941079177))) (node (node (lf 84122371432583) (lf 8120705049) (lf 136904835915945) (lf 2080894)) (node (lf 100615582834835) (lf 141300197744801) (lf 17181909238) (lf 100615582834835)) (node (lf 53330676293649) (lf 1712209) (lf 3244331) (lf 53330676293649)) (node (lf 7315365933) (lf 1826911) (lf 105563317338136) (lf 7315365933))) (node (node (lf 42333143965709) (lf 106115557187765) (lf 1648378493358686254) (lf 42333143965709)) (node (lf 88520954929289) (lf 15369609413) (lf 114852565098911132447113276) (lf 88520954929289)) (node (lf 123708011454609) (lf 1728659) (lf 3359063) (lf 123708011454609)) (node (lf 16040583343) (lf 140202833862815) (lf 105563719991326) (lf 16040583343))) (node (node (lf 7674638256168252850316) (lf 1564735) (lf 2056371) (lf 7674638256168252850316)) (node (lf 85837127663781805736280084) (lf 1044949476048404616) (lf 9445881521099197104318) (lf 85837127663781805736280084)) (node (lf 1026919682631049348) (lf 1108007568553951382) (lf 3342703) (lf 1026919682631049348)) (node (lf 93091568025196665124454420) (lf 1153045214564843680) (lf 136351522422836) (lf 93091568025196665124454420)))) (node (node (node (lf 13221666949) (lf 8120705079) (lf 9076870068535266394278) (lf 136353804124246)) (node (lf 12147957909) (lf 140200551866527) (lf 16712130791) (lf 12147957909)) (node (lf 35736342749209) (lf 15906611405) (lf 141304224555201) (lf 35736342749209)) (node (lf 792726454291169416) (lf 123709890977949) (lf 3539327) (lf 792726454291169416))) (node (node (lf 11342520455) (lf 12819341499) (lf 16712016041) (lf 11342520455)) (node (lf 100615582834823) (lf 869299194305052832) (lf 8523849851) (lf 100615582834823)) (node (lf 123705863954589) (lf 15101206735) (lf 3522871) (lf 123705863954589)) (node (lf 12684992677) (lf 53332690001951) (lf 136349643374616) (lf 12684992677))) (node (node (lf 112710479126669) (lf 139100906021045) (lf 139654017433774) (lf 112710479126669)) (node (lf 87971199107220) (lf 56630687948871) (lf 1153060609606910172) (lf 87971199107220)) (node (lf 55528357437477) (lf 14765670596) (lf 3318163) (lf 55528357437477)) (node (lf 106114751766697) (lf 9371950412022486253726) (lf 1294366) (lf 106114751766697))) (node (node (lf 10403094675) (lf 69823350956063) (lf 1126035161941164210) (lf 10403094675)) (node (lf 6936696433977169445004) (lf 181425459019852) (lf 70927023841401) (lf 6936696433977169445004)) (node (lf 96218610196615) (lf 53332287348761) (lf 3408249) (lf 96218610196615)) (node (lf 846776247694688404) (lf 15436906723) (lf 123157516910646) (lf 846776247694688404))))) (node (node (node (node (lf 1204357) (lf 1107989974220161190) (lf 130307766132933) (lf 139650191573046)) (node (lf 7748434236364146507923) (lf 69823216607263) (lf 8389566517) (lf 7748434236364146507923)) (node (lf 86441664369572614550765582) (lf 5436448837) (lf 70927023611969) (lf 86441664369572614550765582)) (node (lf 127005875364007) (lf 14832853203) (lf 3375485) (lf 127005875364007))) (node (node (lf 11208302727) (lf 4362510361) (lf 1908841) (lf 139653010145376)) (node (lf 1237015) (lf 7084410014100092207262) (lf 16577781975) (lf 1237015)) (node (lf 53328528777241) (lf 7449862223) (lf 3293443) (lf 53328528777241)) (node (lf 163831125229612) (lf 15101304989) (lf 1179664) (lf 163831125229612))) (node (node (lf 10268778629) (lf 1548349) (lf 139104127590605) (lf 10268778629)) (node (lf 100615985488007) (lf 1613893) (lf 16980598971) (lf 100615985488007)) (node (lf 106113677893785) (lf 15101206673) (lf 3227975) (lf 106113677893785)) (node (lf 7449600047) (lf 69825364418639) (lf 117658213859356) (lf 7449600047))) (node (node (lf 96217938927759) (lf 139101174472877) (lf 974931) (lf 96217938927759)) (node (lf 50029859676187) (lf 14430036103) (lf 2089087) (lf 50029859676187)) (node (lf 125905424130181) (lf 1761367) (lf 3514795) (lf 125905424130181)) (node (lf 3691421747) (lf 106390194929471083827036192) (lf 100067638165556) (lf 3691421747)))) (node (node (node (lf 9463472261) (lf 9076653868811560468630) (lf 1044961022799544484) (lf 126456722931776)) (node (lf 99516339626131) (lf 106115691372719) (lf 8121147447) (lf 99516339626131)) (node (lf 8191210140627843104918) (lf 7315497029) (lf 141304359002337) (lf 8191210140627843104918)) (node (lf 1035927981531652230) (lf 68725987057755) (lf 3506557) (lf 1035927981531652230))) (node (node (lf 11208417415) (lf 8120606745) (lf 136904835916005) (lf 1884262)) (node (lf 30238650327047) (lf 106115691421857) (lf 113643749955258445950943320) (lf 30238650327047)) (node (lf 35736342700049) (lf 16040714439) (lf 3522845) (lf 35736342700049)) (node (lf 12483674284) (lf 14832738461) (lf 86871619387416) (lf 12483674284))) (node (node (lf 11342585993) (lf 68723570810909) (lf 1957999) (lf 11342585993)) (node (lf 7896026205551422750854) (lf 1876165) (lf 114852675792889672658419804) (lf 7896026205551422750854)) (node (lf 106113677861009) (lf 5839151123) (lf 3342667) (lf 106113677861009)) (node (lf 12819226791) (lf 123710025195679) (lf 139648446742556) (lf 12819226791))) (node (node (lf 114910844690577) (lf 139100905971869) (lf 2023635) (lf 114910844690577)) (node (lf 981886983952621714) (lf 15637979273) (lf 9445881521099734106334) (lf 981886983952621714)) (node (lf 125906229436549) (lf 103367511432038939215052822) (lf 3424615) (lf 125906229436549)) (node (lf 12550856883) (lf 1153045214564942032) (lf 125356405981236) (lf 12550856883)))) (node (node (node (lf 11074117765) (lf 8120623157) (lf 108203214782563847118798918) (lf 125358687682646)) (node (lf 10537345173) (lf 140200686117039) (lf 7986798647) (lf 10537345173)) (node (lf 18144022470673) (lf 15906513101) (lf 141304358772929) (lf 18144022470673)) (node (lf 128104447402149) (lf 68725718491165) (lf 3408255) (lf 128104447402149))) (node (node (lf 92918464454791) (lf 8120508441) (lf 15638257833) (lf 138555109113976)) (node (lf 118207768879251) (lf 106115557105825) (lf 16712122600) (lf 118207768879251)) (node (lf 88521357631641) (lf 53331750412305) (lf 3309867) (lf 88521357631641)) (node (lf 11879686309) (lf 53332690034775) (lf 117657945423896) (lf 11879686309))) (node (node (lf 42333143932933) (lf 106115557187741) (lf 140203773452463) (lf 42333143932933)) (node (lf 88520954912905) (lf 125907840311429) (lf 141304224653501) (lf 88520954912905)) (node (lf 8264866511433774596240) (lf 14430134419) (lf 3424599) (lf 8264866511433774596240)) (node (lf 8781505959783715618958) (lf 140202699612319) (lf 117658348077086) (lf 8781505959783715618958))) (node (node (lf 7674638256168252850312) (lf 69823350956091) (lf 1859795) (lf 7674638256168252850312)) (node (lf 85837127663781805736230924) (lf 127556637982856) (lf 9445881518900173848766) (lf 85837127663781805736230924)) (node (lf 1368103) (lf 1108003719927611542) (lf 3482023) (lf 1368103)) (node (lf 103366241173668) (lf 1153045214430625952) (lf 139650057355316) (lf 103366241173668)))) (node (node (node (lf 13221798021) (lf 3691323417) (lf 8781695141208057757862) (lf 138552827412566)) (node (lf 99516339626117) (lf 105015642808479) (lf 16712130775) (lf 99516339626117)) (node (lf 53328528793625) (lf 15906480269) (lf 141303956119745) (lf 53328528793625)) (node (lf 1044931881915957412) (lf 16980353243) (lf 83572547584016) (lf 1044931881915957412))) (node (node (lf 84122371432581) (lf 12685107355) (lf 1941613) (lf 84122371432581)) (node (lf 118207768879239) (lf 1153027620231151792) (lf 8389615675) (lf 118207768879239)) (node (lf 88521357598865) (lf 14027448465) (lf 3227961) (lf 88521357598865)) (node (lf 11611185293) (lf 69825498701903) (lf 86871887822876) (lf 11611185293))) (node (node (lf 918828892453732493) (lf 106115557138605) (lf 1007733) (lf 918828892453732493)) (node (lf 84122707067016) (lf 1468220762757849094) (lf 1153060609606910140) (lf 84122707067016)) (node (lf 99517413531813) (lf 14765670548) (lf 3375457) (lf 99517413531813)) (node (lf 97318390276241) (lf 1843297) (lf 136350046027806) (lf 97318390276241))) (node (node (lf 14161191059) (lf 69823216705591) (lf 8389599349) (lf 14161191059)) (node (lf 8117288054694580748428) (lf 1695949) (lf 70927023841377) (lf 8117288054694580748428)) (node (lf 127005338443943) (lf 66526426882073) (lf 3424633) (lf 127005338443943)) (node (lf 103366241058964) (lf 1876069) (lf 125356540198966) (lf 103366241058964))))) (node (node (node (node (lf 1204359) (lf 1107989974220161174) (lf 130307766132901) (lf 117660629778496)) (node (lf 1220629) (lf 106115691405495) (lf 8523817079) (lf 1220629)) (node (lf 88521357615255) (lf 6241787981) (lf 70926889590881) (lf 88521357615255)) (node (lf 127005875298439) (lf 16846119067) (lf 3391869) (lf 127005875298439))) (node (node (lf 13355786375) (lf 8120705077) (lf 66527500755045) (lf 1867876)) (node (lf 47830433718291) (lf 9371810785588751483038) (lf 16577781943) (lf 47830433718291)) (node (lf 35736342732817) (lf 14027448519) (lf 3350935) (lf 35736342732817)) (node (lf 1433773) (lf 139103322218701) (lf 136349106503696) (lf 1433773))) (node (node (lf 11342520453) (lf 68723570860061) (lf 139104127590573) (lf 11342520453)) (node (lf 118209782210711) (lf 178125984538628) (lf 17114816731) (lf 118209782210711)) (node (lf 123705863938201) (lf 1008921229322190992) (lf 3162443) (lf 123705863938201)) (node (lf 11879702695) (lf 69825364418591) (lf 123155772080156) (lf 11879702695))) (node (node (lf 113810124972175) (lf 139101174472861) (lf 1007699) (lf 113810124972175)) (node (lf 87421711769747) (lf 15503777927) (lf 115457138711704186634747998) (lf 87421711769747)) (node (lf 99517413499013) (lf 103367511432038939215151174) (lf 3391845) (lf 99517413499013)) (node (lf 12282405043) (lf 106390194929469984315408416) (lf 105565196386356) (lf 12282405043)))) (node (node (node (lf 10000343173) (lf 4362526773) (lf 1062975421309026468) (lf 1572928)) (node (lf 12147925139) (lf 106115691372703) (lf 8523800679) (lf 12147925139)) (node (lf 8191210140627843104910) (lf 100344827939109294114897932) (lf 141304359002305) (lf 8191210140627843104910)) (node (lf 1384489) (lf 53332555816989) (lf 3539325) (lf 1384489))) (node (node (lf 13355901063) (lf 4362412057) (lf 15638257893) (lf 2031736)) (node (lf 47832447049751) (lf 141300197744829) (lf 140754200477928) (lf 47832447049751)) (node (lf 53328528744465) (lf 16040845519) (lf 3522847) (lf 53328528744465)) (node (lf 4094009381) (lf 16980353181) (lf 98966247473176) (lf 4094009381))) (node (node (lf 11342651529) (lf 68723570745373) (lf 69826438291535) (lf 11342651529)) (node (lf 1253401) (lf 1613957) (lf 114852675792889672658419772) (lf 1253401)) (node (lf 123705863905425) (lf 1761491) (lf 3490125) (lf 123705863905425)) (node (lf 11745419407) (lf 123710025162959) (lf 98966650126366) (lf 11745419407))) (node (node (lf 6493974569610265067656) (lf 7084401006900703232156) (lf 2023603) (lf 6493974569610265067656)) (node (lf 1286173) (lf 127557309087940) (lf 9445881521099734106302) (lf 1286173)) (node (lf 810742502202318980) (lf 1108007568553951430) (lf 3457383) (lf 810742502202318980)) (node (lf 12282388627) (lf 1013431976714698912) (lf 126455917625396) (lf 12282388627)))) (node (node (node (lf 13221601413) (lf 4362526761) (lf 108203214782563847118798886) (lf 126458199326806)) (node (lf 99516071190661) (lf 105015911309471) (lf 7986667575) (lf 99516071190661)) (node (lf 35736342749213) (lf 14832738501) (lf 141304224751841) (lf 35736342749213)) (node (lf 97318121808009) (lf 15101305051) (lf 3441023) (lf 97318121808009))) (node (node (lf 92919001325703) (lf 11511308769137906745368) (lf 16712016101) (lf 139654620758136)) (node (lf 87421443301511) (lf 141300197728417) (lf 17181909224) (lf 87421443301511)) (node (lf 88521357631633) (lf 53331750395921) (lf 3326251) (lf 88521357631633)) (node (lf 12685025453) (lf 69825498701915) (lf 123155503644696) (lf 12685025453))) (node (node (lf 86321394720901) (lf 139101174472891) (lf 139654017630414) (lf 86321394720901)) (node (lf 720660063086346376) (lf 15369543813) (lf 141304224522429) (lf 720660063086346376)) (node (lf 8265006124671624773776) (lf 14832787605) (lf 3473751) (lf 8265006124671624773776)) (node (lf 106114751783081) (lf 140202699514015) (lf 123155906297886) (lf 106114751783081))) (node (node (lf 7674638256168252833928) (lf 69823350956087) (lf 1859763) (lf 7674638256168252833928)) (node (lf 88521223397525) (lf 127557309087880) (lf 9408965512754617893054) (lf 88521223397525)) (node (lf 56628540153895) (lf 1108007568553853078) (lf 3252619) (lf 56628540153895)) (node (lf 103366241173652) (lf 6913040483) (lf 105565330604086) (lf 103366241173652)))) (node (node (node (lf 7231862348606289805445) (lf 8120623145) (lf 9076843046387410583718) (lf 139652339056726)) (node (lf 12147990677) (lf 140200551833775) (lf 16712130743) (lf 12147990677)) (node (lf 35736342749201) (lf 5436465223) (lf 1157564759124410592) (lf 35736342749201)) (node (lf 1044928033423917192) (lf 14832853149) (lf 85771570872336) (lf 1044928033423917192))) (node (node (lf 92918464454789) (lf 16845873339) (lf 68726792429645) (lf 92918464454789)) (node (lf 118209782161559) (lf 1153027620231151776) (lf 8523833435) (lf 118209782161559)) (node (lf 106113677910169) (lf 123709085573265) (lf 3178813) (lf 106113677910169)) (node (lf 15906218149) (lf 69825498701855) (lf 98966515908636) (lf 15906218149))) (node (node (lf 25840603766799) (lf 106115557138589) (lf 958547) (lf 25840603766799)) (node (lf 87971199107208) (lf 14430101703) (lf 1153060609606779068) (lf 87971199107208)) (node (lf 125905692598437) (lf 14094467220) (lf 3408225) (lf 125905692598437)) (node (lf 106114751733905) (lf 106390194929471084095537232) (lf 139648580960286) (lf 106114751733905))) (node (node (lf 10403111059) (lf 69823216705567) (lf 8121131109) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 1794253) (lf 70927023841345) (lf 8117414157133615890572)) (node (lf 100616656707719) (lf 66526963769369) (lf 3449251) (lf 100616656707719)) (node (lf 1499191) (lf 107598678076773038304280644) (lf 1490998) (lf 1499191))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182630383790c11 0x80e101846f0415 0x2740b3826903f9 0x18e60f382068417) (w 0x18ee04e816103f9 0xa0c31ec4bb09d1 0xa540d6463f8926 0x119c274428b8516)) (q (w 0x114004429588ca 0x14541fa46418072 0x159e2c485668a2b 0xda61b6846506d1) (w 0x154a1b6c25f03ed 0x13f431f44658b26 0x16242c34643877e 0x13342afc55f0b13))) (q (q (w 0x10fc1c8864587c2 0x3fc11e80ec8c8f 0x130426d40ed81fa 0x22404b8008847b) (w 0x192e2c985908c93 0x1344274864d8b0a 0x193e25d8491078e 0x1946073808d01f5)) (q (w 0x2c4329c0b70011 0xdc423683768cab 0x284167835e86e3 0xa2414981ac86ef) (w 0xa4e09f80de8513 0x195e2c885930af1 0x1966260850f09bd 0x137a32dc09b06b9)))) (q (q (q (w 0x98432c465d8982 0x19862c9855c8cbf 0x126c25a45918b22 0x15d42ab46638862) (w 0x10ec25b45578ade 0x128c15082068adf 0x199621c84088aeb 0xd9c2a9c6610aa5)) (q (w 0x158e2b2856286cf 0x139a330c2e306e9 0xb241ad446788ce 0x19a626084dc8ccf) (w 0x197213bc27709d1 0x5142de465d8a1a 0x16fe04d85be8cd7 0x1792336c1db0359))) (q (q (w 0x127c25a466f8136 0x17ca339c43b0ce3 0x26c06e46758136 0x17d604d85f48cef) (w 0x152a33cc09b0be1 0x69417d85350ab6 0x19ee24e84b28a97 0x12ca33ec17f0411)) (q (w 0x7ac0fb467f893e 0x22341c08f0d03 0x10ec25a4685811e 0x1a260ae81fc8d0f) (w 0x14da345c26109bd 0x81a293c1a50a4e 0x1a3614885378946 0xa3c347c17f0405))))) (q (q (q (q (w 0x57414582bc8d23 0x164431f469384c2 0x2542df463f87c6 0x1a560f381f68b7f) (w 0x1a5e17a831105ed 0x2234cc1b50359 0x9b40fb469b83de 0x1a7e0bc82028d3b)) (q (w 0x179a14cc2990359 0x15f2350c5eb02a2 0x164c2b546a38afe 0x11b423c82088ad7) (w 0x1a9625182088b27 0x12ca29ac5350349 0xf4c1f946a78932 0x1a6c10443f38282))) (q (q (w 0x1a6e0c084a705ce 0x1aa60ed815d0345 0x6b401681d70341 0x1aa404081e9019a) (w 0x51404980e08103 0x1ab625482088d57 0x2234ec1e70d39 0x1ac605d86af8166)) (q (w 0x1a12359c57f0b15 0xe4c26846b58142 0x1ae602580de8d6f 0x1032048c09101c1) (w 0x4842d646bb859a 0x165c2bf85548d7b 0x10340df844a8aab 0x9ac0d646bf8812)))) (q (q (q (w 0x161c268425b84b6 0x157c26845298a52 0x1b060f381f88b0f 0x102201fc03f0345) (w 0x164427446c3888a 0xa5c0dd81ac8d8b 0x79c31c81f903ee 0x1a0604686808d8f)) (q (w 0xf82364c1ed0359 0x161c1f0436786ce 0x132626481ac8b0f 0x432365c49b0961) (w 0xc3426646cd81d2 0x1b3e0f381f4861b 0x14e229dc52b0a75 0x5a4367452b8a56))) (q (q (w 0x14ce29981a48a73 0x6b22a4c54905f5 0x9640d646d184a6 0x6ec0fb425984d2) (w 0x1b56223840a8da7 0xf8236bc28f0575 0x64415d46d9824a 0x1b6e26084ee8323)) (q (w 0x2236ec2d70819 0x154c1f246df803a 0x7bc23d46e186d2 0x39c04246e386a6) (w 0x17dc0c085e0810b 0x83e10785fe8bc3 0x121412681190b0d 0x1b9e02780e08dcb)))))) (q (q (q (q (q (w 0x9c2368c25d0da1 0x6d40b841bb8376 0xaf40a182a88dd3 0x6d40d381a90586) (w 0xaa60fb801902e2 0x183a375c21d0bfd 0x1bac24f84b30a3a 0x1bb628e84b28dd7)) (q (w 0x101c0fa46ef893e 0x12cc234846f09ba 0x111c14546f1896e 0x130413084dd057e) (w 0x38c072854a8de7 0x1bac11a862e81c7 0x69c0d482a68dd7 0x1400180ca8353))) (q (q (w 0x1bde02c80fe8deb 0xdd237cc6b30ad1 0x30c00446fb869e 0x1bfe1a980088dfb) (w 0x95612a82630359 0x7d2131c4370969 0x147425b42a98552 0xbc01882088e03)) (q (w 0xcb6196845a8e07 0x116e22784510a95 0x62a382c3f90835 0x164c1038707839a) (w 0x9406f470988f2 0x81c38187068e17 0x1c0e05f83750412 0x25c070801103f1)))) (q (q (q (w 0x1c360a086550e0f 0x952387c09b01b5 0x1c4616082c3051a 0xe9e1d3834107e9) (w 0x10022b4c57f0ad1 0x11040ad84d30df2 0x19e40fc415b8906 0x10dc154825d02e2)) (q (w 0x127c24c851d031e 0x17c423781510e0e 0x1bac2dc87010422 0xaa6307849f0bfe) (w 0x2420adc24f02b5 0x17c0714091808a 0x183c15486ec80bf 0x37c00780da8553))) (q (q (w 0x7dc11d81ba801f 0x61410241bb83f2 0x1344359857c89a7 0x11f425d84fb095a) (w 0x1ace23285788afb 0xd741b180830dbd 0x195e32b84ac8ddb 0x1ace25686b306d5)) (q (w 0x138a074c0e90485 0xa4410247018746 0x195c31e47138946 0x18e238ac48709f6) (w 0x16e238bc4a700f2 0xb438546eb8dd6 0x1c6638386b08e17 0x1c3a34cc1c90d31))))) (q (q (q (q (w 0x79c38386b102a2 0x26c1af470f82a2 0xaac154862e8e37 0xaa410f85fe8553) (w 0x1c7623b81f48553 0x11dc0fc471f8816 0x1c8e1a7871a8e43 0x3cc07a805101c5)) (q (w 0x1c3c1544051822a 0x3ce215862681c7 0x6b2154c1870411 0x2bc2ed470f851a) (w 0x8ec15347258bfe 0x13fc13d864e854f 0xa6614f829884f7 0x7e2393c1ab04e1))) (q (q (w 0x79c38c472982da 0x7460e882048e57 0x128c260829f09de 0x18e40e682088e5b) (w 0x13140d681cd83ce 0xfdc20b472f88d2 0x134e25384d2882f 0xa9a398c4a70c71)) (q (w 0x183a153c639039a 0x1cce31780e30462 0x332369c6d303f1 0x5c2001c0050006) (w 0x7e43698005886e 0x85c38680030cde 0x38c0f8818f0c1e 0x127c237867b096e)))) (q (q (q (w 0x183a001c7330966 0x44002467b81c6 0x19bc06e81f90da6 0x127c001867b042e) (w 0x1ccc25b84b308de 0x1bb2001c1f1031e 0x192438381f907d6 0x50415381f6800b)) (q (w 0x5c21f5c1e701b6 0x8140c5842d000a 0x51c13881ab0476 0x127c25a8517031e) (w 0x7dc36086d30176 0x26c0f3871903ce 0x16399800301c6 0x1424f809b07d5))) (q (q (w 0x1ccc001851101c6 0x19ec10b85fe8007 0x71c10140038006 0x38e14c8638800b) (w 0x782138c55506d5 0x1b1c15341b5836a 0xa9e0f381f7039a 0x1342071c4a301c5)) (q (w 0x18e21f5c4bb09fe 0x16e2216c2910946 0xc3754511846a 0x79c396825a8aab) (w 0x94015806e8cf7 0x8bc00185b88d8f 0xb410240038aaa 0x15b62bf856c8aab))))))) (q (q (q (q (q (q (w 0x3822bfc3a306b9 0x2cc35880990c82 0x37c04586408dd7 0x1a8437586ed81b6) (w 0x8ac001823107ba 0x99412b81ac8d43 0x1c5623e87148e1b 0x1c6604c804501c1)) (q (w 0x88c30881510dd5 0x1cb635080030be6 0x1614680050581 0x18440a8872d0dd9) (w 0x1a8400185f30446 0x1bb6009835e8d43 0x14ba396c2230c1d 0x19fc350452f8a82))) (q (q (w 0x1cd600185f08e67 0x1a84399851d0e5a 0x1cb610885fe8d43 0x17ca350c6a10e6a) (w 0x16ea2f9c5af046a 0x17ce2f9822b0452 0x8442d986ef0b61 0x17cc39a82230452)) (q (w 0x18ca001c0030d42 0x2e42ba45038a06 0x11a427a457583ce 0x7ac06644f389e6) (w 0x6f40b844f583ce 0x127c31c4015802a 0x12c624f84b0837b 0xdb2350c49d0969)))) (q (q (q (w 0x11bc0fb47338126 0x1a4606286908e6b 0x15f213bc49304ed 0x11b4384457d890e) (w 0x191e24186468e13 0x2372c3930dc9 0x14c40d240018a4a 0x14962a382fa834b)) (q (w 0xc3a17dc54d05f5 0x15641c0430f8a9e 0xc3e2b2830e8703 0x692296c5410a59) (w 0x160c29241a58b06 0x14c62bb853c8a4b 0x151229ec5770a85 0x156c2a845418aee))) (q (q (w 0x62ad80008a87 0x1c0a2a2c50f0de5 0x79c04045478952 0x1b4c00881708103) (w 0x159c200454d83f2 0x107e253841e8a9f 0xf4418145518302 0x70426f45598796)) (q (w 0x14da2b2c4490ab7 0x26400445778532 0x1792379c08b0b07 0x7e2381c21b044e) (w 0x1ce60f3873782c2 0x2239dc4270c59 0x164e2c9873d82fe 0x18aa39fc56509b5))))) (q (q (q (q (w 0x196a315c47d08fe 0x12042f647418dfe 0xc6439f474388fe 0x8f4260874586b6) (w 0x17c08247478746 0x17e08280610206 0x7d2030c28d0581 0x6fc22441058032)) (q (w 0x137c0fa831b0e93 0x1d2e234846f09ba 0x105a3a6c4c109e1 0x7a4074441782ee) (w 0x1d3e147820681d3 0x31e25481e7018e 0x10623a8c4c509bd 0xb84178475382ee))) (q (q (w 0x1d5e04f835c8eab 0x199a3acc31b09bd 0x2841ae46678756 0x1d76287874c8eb7) (w 0x18e031805900dd 0x9423afc0c90011 0xa4428f42518a7e 0x134215dc2c30576)) (q (w 0x1bf225ec247097a 0x143c334453f8192 0x14942b884428dfb 0xc8c19284148887) (w 0xc9613086948647 0x183a292c2610d9d 0x18c431985718a1e 0x1d5e1a787568ec3)))) (q (q (q (w 0x13a23b1c4a90c71 0xc5c1d8476584e6 0x15cc229476786be 0xb94064837488a7) (w 0x125420b43758952 0x97c04f8694882f 0x133437c83fe8ae7 0xc16241843f060a)) (q (w 0x19a237cc4bb0b0d 0x12543a946698a16 0x1da61a783768ea7 0xd1a171c2e306e1) (w 0xbba34bc2f70d2e 0xd7a17bc2f70026 0x4140fb476b811e 0x1db60e98458820b))) (q (q (w 0xdc23acc7590cd1 0x139a3b7c2e50192 0x139a2c8c3e10b22 0x16c07f47718976) (w 0x27c12c81f68ee7 0xc8e19183e48eeb 0xc8c190831f0829 0x1d40068072863f)) (q (w 0x1ce0bc8204801b 0x118c191c6a30959 0x118e1f085870ac2 0x223bbc5630b01) (w 0x25c07047798072 0x1ac431c477b808a 0xaa625382a88efb 0x2dc3bfc03901bd)))))) (q (q (q (q (q (w 0x144e28986a68f03 0xf8a176c2ed06bd 0x9406e455f8abe 0x154c1b546a78412) (w 0x934231455387c2 0x1b923c1c4810726 0x1652372c3bf0976 0x93431e84bb0a52)) (q (w 0x143c36d45298726 0x1e1601e80e08c7b 0x37a3c3c5190965 0xce019813d016e) (w 0x4f606d802301c1 0x7e43c4c6d302e1 0x1940e3806e8f17 0x7460e981d08f1b))) (q (q (w 0x1e3e06080c50011 0x79c24f85550379 0x1e4e016818a8f23 0x110a362c6c507c1) (w 0x155c20a41b18362 0xb341ad441586d2 0x155e3b4875e8887 0x14e23afc1c70315)) (q (w 0x274394426984d2 0x1bee06486fa8f2b 0xe341da834b0aa5 0xd6c00d835c8f2f) (w 0x14bc14181028f33 0x40e32183bf0b36 0x7f40fb81eb0dbd 0x5be0df816e8dbf)))) (q (q (q (w 0x137a252c4a50cc1 0xb341af466184ce 0x130413284dc8f37 0xb342084447888e) (w 0xd7418b835e8f3b 0x1d9e3b3835c8f3f 0x9de25d84ff04ed 0xdbe1b7802f06e5)) (q (w 0x13fe276876d09e1 0x68213bc3b904ed 0xb9c17a476d806e 0x146c0a883f08f43) (w 0x1e9616683628f47 0xd4c3cd47a78136 0xf2c26383888f53 0xca419584f28f57))) (q (q (w 0xdbe1b7800889e7 0xd6c3d6c47109b5 0xf6a188c311062a 0xd5425247af8282) (w 0x1ec6027854c894b 0xdc401c832905e1 0xeec1f047b3817a 0x10340b784088f6b)) (q (w 0x22c3d4416f88ea 0x1ee605d877e8f6f 0x12ca353c0bb0d4d 0xe8c1ad47bb8a16) (w 0xe8c286823c8f7b 0x1f060c082088f7f 0xc923e1c09b03f1 0x13c06f47c58136))))) (q (q (q (q (w 0x1ec63d880dc8f8f 0x1f2625182a10419 0x3f2074c29b01d1 0x7d214dc3a900b6) (w 0x19b23e5c16303d2 0x129c102466d83ae 0x4cc09085a08f9b 0x1af609886bc8f9f)) (q (w 0xd0619d83410605 0x136c0e0823b0359 0xde41f047d189be 0x93435b47d38a12) (w 0x25c39446b78976 0x1f5e14680728fab 0x19f239bc0a10e6d 0xa3434f467d8192))) (q (q (w 0x1f6e0e4819c8fb3 0x1f760bf807f0195 0xdaa382c1850e09 0x11e40fc446788ce) (w 0x1f8609f82be8fbf 0x1c7a3f1c34f0f35 0x67238fc1630872 0x29433b47e582ba)) (q (w 0x26c37347e7809e 0x94c3e547e982a2 0x1ed608e87b48fd7 0xd82204c3150811) (w 0xca41fa436188e2 0x1c1625387048fdb 0x12923f7c1b90891 0x143c22344a5816a)))) (q (q (q (w 0x1eee24c87ba888f 0x1bea188c3130621 0x12a433e46fb8952 0xa6e0a4829a8cfb) (w 0x1d62372c4fd0dc9 0x121435b47598982 0x1a4e28786928d6f 0xc12286c50d0e8d)) (q (w 0x141c3c14305860e 0x14a627e85288e8f 0x118a233c49108cd 0x11ac210446388fa) (w 0x8c42f1441d883a 0x105e21484168843 0x1ada3acc50b0eb1 0x121429446b789fa))) (q (q (w 0x118e28384628a53 0xb1a3c1c15d0a49 0x138a163c5490a7a 0x13ec31944e38632) (w 0x128c23d453d8c62 0x29c1b547f18982 0xdc0bf819e814f 0x12b43bb83e68fe7)) (q (w 0x1dde04b878487cf 0x1e1605a808901b5 0x1e2604d87890f85 0xdda3fac15101c1) (w 0xb021bbc73708f2 0xeec30f47f78cda 0xee42ef461f877e 0x17e22efc61f0baa)))))))) (q (q (q (q (q (q (q (w 0x13da246c48b091a 0x2bc2a9461f88aa 0x11fc2fe86150bb2 0x158435184ad08be) (w 0x125c30d40af87c2 0x1c52246c48d0c02 0x66a24bc3c70506 0xadc2b7417b82f6)) (q (w 0x11bc343862e8bb3 0x18ba30ac09b03ee 0x26c0cc80e10bb2 0x65c07045d98c2a) (w 0x13c0d04197856a 0x1a5a0cbc09b032e 0x5f43b3830105d2 0x240d68353016a))) (q (q (w 0x3740a6802d0d2f 0x17640cb819301c2 0x94c130825d0136 0x17661bb861504be) (w 0xdc336817b0359 0x7e40bdc1eb0012 0x185412e82530bb2 0x5ea2ecc3770136)) (q (w 0x7f40fc825d04a6 0x1a5a0bdc3770136 0x5741bb826104a6 0x3840a686ab032a) (w 0x5ec0c980dd005a 0x1c8c27a41958136 0xb40ca81f70dbe 0x64c07080dd027e)))) (q (q (q (w 0x18620c9c17b0136 0x14f40cac0af06f2 0x44c15e828b0bbe 0x94e255848d027e) (w 0x2bc27ac3bb0bb5 0x12ac246861906f2 0x109412984f9015f 0x574310866d0102)) (q (w 0x58c32d838b03d2 0x2f409e813f0226 0x11e4004803701ba 0x5ec1bb81f703d6) (w 0x2062ec809b0d2a 0xae43b684250329 0x1bf426e85df09f2 0x112405e848d0102))) (q (q (w 0xdc089813f01ba 0x196c004838b027a 0x11cc23c81eb0f3e 0xddc04d81f70d2a) (w 0x58c2ec84ab0c42 0x2060c9817b02ba 0x2bc0cac5070c61 0xecc27885de815f)) (q (w 0x1aca129c47108da 0xe4c30e42b986f2 0xd2412982b90b8a 0x654057838b0cb6) (w 0x2f4255848d0c56 0x98412f86210176 0x44c21281630bb2 0x38415b82ad027e))))) (q (q (q (q (w 0x65c0cc80dd014a 0x26c0bd81930102 0x2d405980ae84a7 0x94c3a080090716) (w 0x38406e8113027e 0x9840cb84250332 0x5ec0b181930102 0x26c1bb86210bb2)) (q (w 0x2be3f683f08103 0xdaa0bdc1810e25 0xc0a0c9c0a90786 0xf820cbc343067e) (w 0x6820ccc3e5060e 0x178a01bc03702fe 0x88c2f142538876 0x8240bc81ac860f))) (q (q (w 0xdde2348473098a 0xc8e2b0845f0645 0xd5425480c306e5 0xc5e18b84e286e7) (w 0x221e1c31305e1 0x11cc26d43f1808e 0x13162f985e2891b 0x6ae0d381ab04dd)) (q (w 0x80c2bb81790d91 0x13c614c84f689c7 0x1f0227bc1c300b9 0x2641b145c5894e) (w 0x11e438d45d9859e 0x26c09e81f70dbe 0x37c03c80e08be7 0x187624e82628c2b)))) (q (q (q (w 0x18ae1028793040d 0x1a5e02280990fe9 0x1332355c7e90101 0x18f2359c4bb09f6) (w 0xc2f1463d8942 0x1b7e04580da8d93 0x1c8e05a808b01b9 0x1ef23b3c1e70f11)) (q (w 0xd3c3cc476d869e 0x2e410147898746 0x1e660f382048f27 0x6be0d781b30801) (w 0x10e0218161033d 0x1bea3cfc46f03e9 0x6260c581890062 0x116a267c4bb099d))) (q (q (w 0xee41ef46fb871a 0x1fa604a80da8f83 0xef61de844f09cd 0x14d2273c3930db1) (w 0xb0213cc27904ea 0x26406e42c1851e 0x2160f780848db3 0x44401581cf0315)) (q (w 0xf4c09d87c90542 0x1fb627d87708f93 0x1a723fcc5750bad 0x1fe42fd469d8126) (w 0x12e43b282068bf7 0xa1c38744b988d2 0x1a923b2c2070e1f 0xa443ae47f983ce)))))) (q (q (q (q (q (w 0x17ec2db475d8946 0x80a2f5c5eb0c4a 0x15d42e645fb818a 0x9422e6c5c10b7a) (w 0x74427841a5834a 0x183c09c85c884a3 0x5ee0f3817a8273 0xa2a312c1790da1)) (q (w 0x1fee15f82c303b6 0x7dc34981e90cd9 0x19b2349c26103fa 0xa2c3fb47fd84ae) (w 0x143c3fd826504ae 0x19ae09f866a8ff7 0xb0c15f82870cd9 0x1c343368060857f))) (q (q (w 0x1002030c2bf04ae 0x41c3ee440187ee 0x6b40f68243040a 0x16a2083c4a309c6) (w 0xfdc20145a98266 0x130425182508fbb 0x1284151861e84a3 0x1ce14c80728547)) (q (w 0xa7c14c82590d11 0x187e0bf86a48943 0x174a344c0bb0d1d 0x1b3a09ac66b026a) (w 0xa5c0d6466b82c6 0x1ff4160468f853a 0x75c0ed81068583 0xf62083c291057a)))) (q (q (q (w 0xaf63a686db065e 0xba2271c29909c5 0xbc417c802f086a 0x221f4c3d107d2) (w 0x16ac352c08d013a 0x187e0f3861e8ffb 0x15423ffc1e70b89 0x10d621a85c508ee)) (q (w 0x80a2a8c1810f99 0x96c0bc829d0f1e 0x17ea2e2c7390d2a 0xb0415f45fb82fe) (w 0x1ec12181ac8583 0x17ec101800902f2 0x4140ae868f06ee 0x1ee2e281e70d9e))) (q (q (w 0x9ac12d868f0d3d 0x50c160407b80f6 0x19b40d142c18a36 0xdde0b187eb0872) (w 0x1f8416181db0511 0x1e4e347879283b7 0x6b23f0c29d0d3d 0x10d2366c68f0d9a)) (q (w 0x75c12a44358d36 0x5140ebc2bf0e22 0x2e40a080da84ab 0x1b4c3b282a68d37) (w 0x6cc0d2471183ce 0x1b420d9c1c5034b 0x1b2a3b2c1e70fae 0x132407446cb8866))))) (q (q (q (q (w 0xd403140e9835a 0x1c7436a81ac806b 0x68c0e3825b0f96 0x44c2a94063833e) (w 0x132606e80e1014a 0x7f2058c0b10011 0xfb2049c09304b2 0xbfc18a83f50f5e)) (q (w 0x1b5639f84db05fa 0x6b2031c16300c5 0x7dc0fe81e902ba 0xd60ee803483d3) (w 0xba20a5c14b03ad 0x75e17a82f9064e 0x12441e282db0829 0xb6e235840c83bb))) (q (q (w 0x63219cc1330671 0x68c0cf818d838e 0xfac3268276878b 0x105614e820c87d7) (w 0x1fda326c1df0dad 0x76c13282570512 0x130408341db827e 0x111c145410780c2)) (q (w 0x13bc197874c84af 0x10dc25b42898982 0x8a611485e2865f 0x1d2a223c0790411) (w 0x178a277c51904c2 0x3cc2f146d78456 0x7b60f687cc81e7 0x18f238ec66d0341)))) (q (q (q (w 0x14c028445588aa 0x1c3c3e6405181ea 0x14e0f381810f06 0x1c34132828b08a9) (w 0xa2e3c1870e81eb 0x1002165c2cb0d85 0x48c2e344018852 0x115633f85fe8853)) (q (w 0x1cfa22cc4590db5 0x52403a463d862a 0x116614484588293 0x136a137c23b04dd) (w 0x61420a463d8c7a 0xc7427b4415894e 0x13de0f38736863b 0x4d2361c1e70fa9))) (q (q (w 0x121c3f6413581de 0x1ace23e86b28db7 0x64a3a6c37b0f69 0x128c27841938696) (w 0xef624783bc89e3 0x942074c25901d1 0x122c15c4251834e 0x12e623984b88573)) (q (w 0x17a083c50f020d 0x11e41ae405f822a 0x9b404f83af03ee 0x12dc202856484db) (w 0x136c236835b0632 0x145c25984690746 0xd609b8034875f 0x101626183990da9))))))) (q (q (q (q (q (q (w 0xb0e26e87ef0585 0x16aa26ec0eb0219 0xa9228bc12b0262 0xa960d584590476) (w 0x81a0f4c25b03d1 0x2222cc46b08ee 0x8cc2d7456585ce 0x116605c84588dab)) (q (w 0x1d4612d87510359 0x1b523d7c73b0c4d 0x1f6c10246d5844e 0x135426c875102f2) (w 0x79c0b1841105b6 0x16e2208c66b04d6 0x8bc2d744d5809e 0x183a2d7c3070bc6))) (q (q (w 0x126c21884af0a32 0xa44144449b8b5e 0x3d607a86588513 0x131200cc01906c5) (w 0xee425c449b8936 0x13042ad823c8973 0x42c0cb8070898b 0x19c088410b81d6)) (q (w 0xfe421786ba8223 0x10ce21984b08ab7 0x17c20e4c1c90359 0x10ca112c60f044a) (w 0x1b2a219c62f0a32 0x89421986010a32 0x1b5430742258936 0xfe40b286dc8867)))) (q (q (q (w 0x11e43a2848c8937 0x4ec085448d88e6 0x12fc1c0410b80ae 0x17c209dc3c10696) (w 0x896112834b845a 0x9cc21184770f99 0x119c14a82d9089a 0x1194325836b06d2)) (q (w 0x8942dc4295894e 0xd4c33080a2844b 0xe8c221836308e2 0x8921b4c2cd0a36) (w 0x8962dc85f10426 0x18ba169c2d30605 0xbfc1ec4381845a 0x4c03843c185fa))) (q (q (w 0x149c2294017802e 0x10e427982f887b3 0xa2212bc257059a 0x8542ff42898946) (w 0xaf41ce873e8847 0x128c3ae82910782 0xaf621182918982 0x76c1ee83650872)) (q (w 0xf741b282bc8783 0xbe41888346857b 0xf0415e82cd04ae 0x76c3fd804f029a) (w 0x13e4317860f0bc6 0xd441ad425787ba 0x8ac31742bd873a 0x1404319422b84ae))))) (q (q (q (q (w 0x142431742578c5e 0xf0411582568783 0xf0611685b88457 0x812115c22b0c5e) (w 0x682226c46d08f2 0x1360bc8155009a 0x114e1ce83ab0605 0x178a233c2210b71)) (q (w 0x1a4c2ff8477843e 0x17fa25fc5f1064a 0x26c2dc82210512 0xe741d58303097e) (w 0x8ac27c85f10cbe 0x8ae284860f04ae 0x18ba144c15d03e9 0x8442f1422b8456))) (q (q (w 0x8a611485b88423 0xc0a1cec4450605 0x84422a43ab8986 0x17c42b7822b09f2) (w 0xd8a25fc22b09f2 0x130411e873f0632 0x13ce3dd822a847b 0x98425986f109dd)) (q (w 0x13ce279863289df 0x13cc28284ef0c1d 0x8ae27c84bf0456 0x7da25fc47106b5) (w 0x8ac31044ef8136 0x13ce0a885148457 0x8f2282c6c90455 0xc0a284c3a30136)))) (q (q (q (w 0x11141d187a30796 0xd4422143cb8f7e 0x111622285158606 0xfd420283110605) (w 0x1cfa202c3a302a2 0x140c30743ab8756 0xfd418885148a07 0x140c27c83a302a2)) (q (w 0x2be0a880ae8a2b 0x18f22d7c2610695 0x13041d184f30796 0xfa401180ca8797) (w 0xb0425184e30dc6 0xc6426280610eba 0xfec3df84c10e7e 0x179207ac3a301ea))) (q (q (w 0xd9411080f50782 0x11142dc83a30cbe 0x3d61d187bf0796 0xb0627c85150809) (w 0xf6a18cc1f10695 0xe9c17f83ed0286 0xe8c1b283ab0622 0x13e4115850501ea)) (q (w 0x58c23981f485ff 0xd2c188c2610d16 0xb042dc82ff074f 0xe8c27c836501ea) (w 0xd2a07ac5050456 0x16bc38084490512 0x16e417e873f08e6 0xe8c07a80af0a0a)))))) (q (q (q (q (q (w 0x16e41d384f90456 0xe8c07a80af0a0a 0x66a07ac4f90456 0x5cc152818303c6) (w 0x11b4004814f0356 0x25404c808b01aa 0xfcc11e850d07ea 0x130431e84c50cba)) (q (w 0x34413785370746 0x123411e83f5012a 0x18f4262865d0a12 0x119c06ac3a30982) (w 0x13e411585050a06 0x354219414f81ea 0x13e411585050a06 0x19ec2ff40d581ea))) (q (q (w 0x197427c814f01aa 0x8ac1d180f50a06 0x140c1d187bf088a 0xfb206ac22b01ea) (w 0x3d428183d10676 0x13e411583a301aa 0xe8c057840481ab 0xa24224870081eb)) (q (w 0xe8c39f847304c2 0x35606a862e829f 0xb4c1ce87ad0f79 0xebc11541838746) (w 0x4642d540d581aa 0x1de20d5c3e10e9a 0x17641ae80d906a6 0x1d9a06cc5d90caa)))) (q (q (q (w 0xc8c1b341e38bb2 0x8ae1bc848b07c2 0x17fa11ec1b703c1 0x87c2f885b90f8a) (w 0x87e36b85e3046a 0x183a137c4bf09bd 0xf7a10fc421043e 0x1f4a152c7d30672)) (q (w 0x1cba160c3b5071e 0xb4e0f384690aaa 0x18ca17fc0990ca5 0xa4a148c5ff0522) (w 0x26432a43238172 0x13c37385d101be 0xce608985c10232 0x17643a080bb01b9))) (q (q (w 0x17fc26a85f10cf2 0x1ac406e433b819e 0x13c21c82f886cf 0xe76199838f859a) (w 0xf7430780810be1 0xe9e10d8215043e 0x1d0c23f80810c15 0x132c3b082908757)) (q (w 0xa3425c87d08523 0x1a2405d87b90566 0xa441b3808b0012 0xd942ff84d50bb2) (w 0x87c06783dd01aa 0xe2c2bc864b074e 0x12b42c0856307c2 0x3541bc848b0902))))) (q (q (q (q (w 0xf841c5833a8523 0x12b42c0856301aa 0xf7424580d50756 0xeae1d3821f06f2) (w 0x29433385d90b25 0x8ac37083030716 0xb6419385e50457 0xccc15e82f500c6)) (q (w 0xe3c16687b70872 0xde406a804f0756 0xc8a1d5c3a7043e 0xa4406785ff09aa) (w 0x183c1d583a7043e 0x16042b183e5073a 0x3541d58481095a 0xa4610f83790916))) (q (q (w 0x117c3a187e706d5 0x6c41ff43238916 0xc7c1ad82c50806 0x17bc2c982c107ee) (w 0xd9c21a808b0b7e 0x89c38185ed0d62 0x16042b1857b0ace 0x13c2458379095a)) (q (w 0x29415c41b18bb2 0x26c32d80dd0692 0x158c0cc804f0362 0x15ac19184ad0b02) (w 0x122c06a84cb08ca 0x666148821f06f2 0x26c02785d906cd 0x12b423f87430bfa)))) (q (q (q (w 0x122c06a81990af2 0x6661d3821f06f2 0x119435183230959 0xe2c3e9855d0ac2) (w 0xde424580d50332 0x1c0a0ccc291043e 0x18c16c83270456 0x10e419982bd05ea)) (q (w 0x13c1c782cd0f6e 0xde406a82910332 0x2dc2e74063843e 0x2642df80090232) (w 0x1b9c06f86150136 0x6660898215009e 0xce40d8c7b90011 0x1b9c30a8099012a))) (q (q (w 0x18c0cc8113009e 0x1d840ed4063843e 0x26c0f441998996 0x664307422b8b9e) (w 0x17443ae85d28333 0x76e28781da8523 0x173c11581e704a1 0x13d4031422b8ba2)) (q (w 0x87c03183b90332 0x94623a82ca8333 0x1b9a0ccc21b0331 0x4fc149861505fe) (w 0x160c06e4293809e 0x2e434484590dc6 0x17dc02782a10946 0x89c260829103b6))))))))) (q (q (q (q (q (q (q (q (w 0x18c1d983bb0332 0xa8434441db843e 0x264045866f0012 0x1c6c23c87368117) (w 0x195405c82cf0bca 0x8ac027808b01ba 0xeec1d9821f03b6 0x17d2045c19900c6)) (q (w 0x2e430980dd044e 0x177c302804f0526 0x18c1dc81990116 0x119c031c21f06ca) (w 0x66603185b88117 0x79c135807304b5 0xa643e640738946 0x17c4116819883b7))) (q (q (w 0xa4601d83f08457 0x137c1ab83fb0fe1 0x79c03981f70cd6 0xa4e26085710bfe) (w 0x174a15cc08b0bfd 0x1ee05280a900f6 0x13842bd843d0a9d 0x11fc1fb82d3095a)) (q (w 0x23c0ac86270012 0x1e0c14585250cd6 0xe2c3078261064a 0xde424580d507c2) (w 0x8ac15c821f09ee 0x98433586268153 0x117c23f836b00f6 0x158423286a3095a)))) (q (q (q (w 0x35415c80a90aba 0x66410f83790916 0x1ee0cc82330456 0x13dc2e286910d09) (w 0xa4c2ef86050c26 0xa4e21c86ba8153 0x1ec1dc82330151 0x87c045822b0826)) (q (w 0x183a03dc19906ca 0x18b2160c073020e 0x13a2169c0a50ffe 0x12b422e845f04e2) (w 0x184c13982950af2 0x18b40c080530f9a 0x3541b282c105a6 0x1ec03183790916))) (q (q (w 0x9c611581e7043e 0x18342f0815d03b5 0x63c03981070d9e 0x8cc138407383ce) (w 0x184a083c2b90332 0x8cc054807300a6 0xd9415c81070772 0x6640458063043e)) (q (w 0x1692031c07b0456 0x172413385db0c9a 0x4c410f860f0226 0x18c097811d024a) (w 0x17c2031c2b90332 0x159417a40738846 0x126c02787b7059a 0x16e4040860e80f7))))) (q (q (q (q (w 0x17fc1ee821f0442 0xb9c058407380e6 0x72c0ec841d02ae 0x3740be80430342) (w 0x13c373826d03d2 0x86c2ff40438136 0x199a039c0730103 0xbd4193830304a2)) (q (w 0xb34027838f057a 0x10943d785b90117 0xd4c047835c8137 0x41e3c981568153) (w 0x26c16684110695 0x18c212821f0f5e 0xa1c0f6409b80e6 0x183c027812f8e3a))) (q (q (w 0x5f60c084250b72 0x33c11280530c1d 0x26c039821f02fa 0x89c2f8405380c6) (w 0x109410f83dd0086 0x14c15580630136 0x18e11985b88087 0x10e31080530086)) (q (w 0x832029c09902dd 0x1b240214073818a 0x2bc1e580f48137 0xd9430783a30a36) (w 0xb2413740af8086 0x16e207ac14f04c2 0xe8c07a40af815e 0x26c021834b0a36)))) (q (q (q (w 0x86c057c60f015e 0xe8c113833a81eb 0x2bc04d80f50b72 0x2be05782330086) (w 0x22a053c34d014d 0x16e404d80af0872 0x5be28d831081eb 0x5f622184750525)) (q (w 0x5f20b2c36902ca 0x5920bec5e702c6 0x33c18c817d02de 0x2bc07a80430746) (w 0x10e07a82330136 0x1e62039c18700e5 0x103a04dc181094e 0x167a057c16d05ae))) (q (q (w 0x1b6207ac12b0266 0x2843944165808a 0x1d64203874882df 0x12c433d86cf0cd2) (w 0xd8c029835a82fb 0x66623586be80a7 0xe6426184430c79 0x10c30341d986a2)) (q (w 0xe640ec83ec83b7 0x4b408d85a083d3 0x146c1e481e883db 0x66c203817283d3) (w 0x115c0ea41738342 0x1bd40b9803b00d2 0xad438681790d3e 0x137c26d8265055a)))))) (q (q (q (q (q (w 0x1a2c18084a3094e 0x7a428d84c30732 0x1a60a881530286 0x7bc0b9803b0195) (w 0x5e434f82050dea 0x99415682b50e1a 0x1a434584df09b6 0x146c26183990d92)) (q (w 0x1a60a8814303d2 0x146c03481d907e9 0x18436440698732 0xebc31741438a36) (w 0x28c2bf41538086 0xdba051c34f0f12 0x1e240c183cf06e6 0x146c30c84a9069e))) (q (q (w 0x18620b9c15300d2 0xc5c0a7415382a6 0xc0a0a7c51b04c2 0x81c1e782ad062e) (w 0x28c0f780c306e6 0x1db40a7814b00c2 0x146c0b981530952 0x50a030c6c900d2)) (q (w 0x18d2030c06102a2 0xec2034c0d509fa 0x28e1b1835f070a 0x7da06ac1290e8d) (w 0x7c4122824b0b7e 0x32e03c80ca8253 0xac40368095020d 0xdc3dc80dd02be)))) (q (q (q (w 0xc401786890fe6 0x1ec1c782f503ae 0xde0278439059a 0x79c3b282890e1d) (w 0xd5c264407b8ec6 0x14ca083c3490716 0x15ba0a1c2dd0a82 0xe941b1414b8a3a)) (q (w 0x54e1d28756829f 0x1afa0b9c05901f5 0x2641af41838812 0x10b401687128337) (w 0x2ec30f402d83ce 0x75e0f387c283ab 0x584358804f0ced 0x17e411385e903ae))) (q (q (w 0x108411985b50436 0x7a621584ac83b3 0x2200cc01d0031 0x12a403d421f86ea) (w 0x896341873c80f7 0x3ea115c5df08c5 0x89207dc07900fe 0x89634f82030da2)) (q (w 0x66a128c3530ed5 0xe7c1ae419b859e 0x53e04a814e84cb 0x1bfa133c3af0c61) (w 0x4f4070835d0026 0x51e0a383a5029e 0x53e17e83010761 0x9b627e83b90df1))))) (q (q (q (q (w 0xfa0a5c14b0d91 0xefc31f403f83be 0x13340d986da84df 0x15e411c85890c96) (w 0x12b438a857d0af6 0x35a0d9c4870976 0x26437642718b7e 0x4c409281b28133)) (q (w 0x12b42c0856307c2 0x1404243837f08fa 0x11f426742958726 0xaf626384fe8573) (w 0x6de11d81b70391 0x61438281d30419 0x8ec34a41c9894e 0x74c041873083a7))) (q (q (w 0x1c5c34a407d80fa 0x1f423d823f0482 0x1f60f383f9094e 0x5a420581c103e9) (w 0x79c1fc8185035a 0x79c223418580fa 0x7ea0e9c4a7030a 0x7060b4840b0382)) (q (w 0x74c0e081d10359 0x129c03e81850836 0x2203ec1e707f2 0x616004816d0dba) (w 0x1f41fc841b030e 0xd6420641ad894e 0xa6423d81690382 0x724106832d09d6)))) (q (q (q (w 0x6140c3841f005e 0x129c03e81e707f2 0xd0c0a4407d835a 0x5b416a840e8293) (w 0x1f6217807c82d3 0x18ba039c4a700e5 0x1b4429c41878a22 0x46c2de41ad8e1e)) (q (w 0x72605d82a88383 0x79c3698577054d 0x168c08f85d683a3 0x836218867083a7) (w 0x1e1a0d2c2390349 0x9741444239893e 0x8fe24f874e8477 0x6b2120c4fb0571))) (q (q (w 0x1e9c0f141ad851a 0x5f6285817c83c7 0x7720f4c47f03d1 0x13f413741dd889e) (w 0x6ae1dd81aa84df 0x1f92028c11500a1 0x26c143870f0cda 0x1c3c2a841158302)) (q (w 0x13f41c9864e8513 0xa9e0d387268533 0x812154c49d0d0d 0xc841ec42b98e1e) (w 0x1b6c1ef845b038a 0xbc2160c5070e2a 0x79c360854d003a 0xe22164c2f7086e))))))) (q (q (q (q (q (q (w 0x110a169c0eb0736 0x67216ac351072e 0xb5e0b187eb0cda 0x1c1a16ec4990a41) (w 0x1dfa04cc09908f2 0x79c35642e7817a 0x4be0c0812e85ef 0x159c22081af0481)) (q (w 0x3c40d941818b12 0xe3409d83e10afa 0xde42c085630d46 0x53435c40f18772) (w 0x1acc0d284d08277 0x69627d84bb08fa 0xe441ef83090999 0x6ce18082bc835f))) (q (q (w 0x17c2120c6c30ef9 0xc2c18642bd84c2 0xc06021863085ff 0xa260f3823b0511) (w 0x262184c46d03a1 0x15bc108409981a6 0xefc14185288423 0x4fc0a285db0b92)) (q (w 0x18c428e86210926 0x144c31982110a32 0x176c05b83c48617 0x192c0f9864302b2) (w 0x1adc2c785850a56 0x12142ff81e5049a 0x2dc04a85c8816f 0x198c37387c7010e)))) (q (q (q (w 0x1cb42f1843b09aa 0x18c428e8621019e 0x144c31982110a32 0x2c205bc5ff0616) (w 0x147431040b18f02 0x18643c58299065e 0x22405a81eb0dce 0x2433c813c816b)) (q (w 0xa0c2f8877b016a 0x4f43db80cc816b 0x120c33c86270fc6 0x3362f8877b0162) (w 0x91412f80b50b91 0x17fc06685f30be2 0x1bc43a540b58be2 0x3363c382610a32))) (q (q (w 0x37c05ac0b50bb5 0x144c31980390f02 0x2dc2f880cd0c62 0x36c05880b483cb) (w 0x1dec0f280090112 0x33431885130c66 0x8da058c0b70be2 0x14c4230820102ee)) (q (w 0x394127854909a2 0x12ec249810300be 0xcdc14183bf09fa 0x14ec1c9826f066a) (w 0x16542c4859b0a5e 0x50c3a9405f8c86 0xfdc22884bd02b6 0x109431384170906))))) (q (q (q (q (w 0xaa4350861d0bc6 0x17c39280ad0c32 0x165c19a85890ada 0xe4c321826f0b2a) (w 0x16942ed85c909fa 0x53409f81450c42 0x12ec058811302a2 0x198c31680cd0c62)) (q (w 0xaac2ff80b70be2 0x144c31980cf0956 0x7dc068863880bf 0x19fc0f382b3056e) (w 0x53c17440ad893e 0x83416785d905e2 0x2ec05980d30012 0x158c1f18333017e))) (q (q (w 0x13f41df86b70b1a 0x172431886210726 0xbb406e40b18226 0x14423c80870ce2) (w 0x127c1398285040e 0x123c331862c80a3 0xcd405880510a52 0x1634296856307c6)) (q (w 0x17c412686b70b1e 0x13f41c983bf015a 0x18842d285db0b92 0x5440a6813f028a) (w 0x18c428986330226 0x62a028c05f0472 0x81c104828d0cc6 0x1f1c007800903de)))) (q (q (q (w 0x17c02887b9093e 0x11437980e0810f 0x1ee404380b30012 0xf92028c05f00a2) (w 0x624199861906f6 0x158c3ee82c505e2 0x13a42ca85990ace 0xc408e83bf02b2)) (q (w 0x62c2ed86cf004a 0x82411f8273055e 0x13e40f38639039a 0x109437786210cfe) (w 0x189c24184bb0876 0x123c11c8631086e 0x127c25a84310c5a 0x1b1202fc5130c66))) (q (q (w 0x18642ef827306f6 0xe4c0648791018a 0x2842e48009024a 0x23c31984bb013e) (w 0x18cc316848f0b72 0xf8c1db82c6810f 0xb6421f82c90666 0x10641de84010fba)) (q (w 0x15ac32585690ac6 0x13442c2858b0b1a 0x17240ba81250726 0x2c122825f0572) (w 0x1e2c34a86d302b2 0xfdc02f80870d82 0x18b42f18483091e 0x10c421d84bb0c4e)))))) (q (q (q (q (q (w 0x13e43108425086e 0x12d431986310b72 0x144c11c867f0dde 0x2e0f3849f00a2) (w 0x17e154821d0bc5 0x152c38f86470c4d 0x1914122824f087a 0xa0413e844f0b0e)) (q (w 0x154c362859108be 0x125409283930f2e 0xdec05584fd0976 0x27c1b640878772) (w 0x1a1c23780870b92 0x17c30c821d0bc6 0x144c31986630c5a 0x188202fc0cd0c62))) (q (q (w 0x16e42ff805f0296 0x2e02885f10016 0x17e1d4839b0605 0x8a2043c437095d) (w 0x17fa055c00b00a2 0x16e405586730426 0xb4a005c00b00a2 0x10c30c4051879a)) (q (w 0x2b6021862e8157 0x2c600582150c5d 0x1dec3c282e70011 0x2c233862e816b) (w 0x2dc3558476816f 0x2c42f8800b0c5e 0x2de14a86308163 0x1514260831b0585)))) (q (q (q (w 0x95c13086590dfa 0x13ba066c4f9032a 0x2fc2548639055a 0x1cea068c5f103ce) (w 0x12b42f18425022a 0xf842b086a303d2 0xeec31881950726 0x186424583790086)) (q (w 0x18bc313847f01a2 0x5142e485f10226 0x396027837681a3 0x19e40f181070f35) (w 0xde402183bb032a 0x17c403e862d0912 0x186425482408207 0xe4384879a820f))) (q (q (w 0x41c081867901a6 0x34403e81ad01ca 0x178a068c5f10c5e 0x189416b40d3830e) (w 0x396069866b0872 0x97c36882b50099 0x1cd407b8242809b 0x77c15c815508d2)) (q (w 0x68438e86a90562 0x1340f386830522 0x18ec01f815481ef 0x1a0c004403f82c2) (w 0x13407b817f007e 0x13dc2f8403f8202 0x3de05885ff009b 0x18c414a85730b91))))) (q (q (q (q (w 0x18642ef86330086 0x17c40f3867d005a 0x40c07b80088207 0x16e42f8803f084a) (w 0x17fc310810101a2 0x3de005862f0162 0x12a425183930455 0x97c3b286310b92)) (q (w 0x3dc341824504c2 0xdfc080803f084a 0x44c2f880d10b72 0x18bc05885ff0c42) (w 0x2c06880d30016 0xfe31080b10bfe 0x2c068c6d70c5d 0x4bc3d740f7807e))) (q (q (w 0xeec31880d5084a 0x186401b83790086 0x87a01bc04f0c42 0x2fc1a7872302ca) (w 0x13c2d285c9006e 0xf04317814d028a 0x2c317803f01ee 0xe0201bc0b10bfe)) (q (w 0xd542a3403f8016 0x3c00481ef094a 0x3e05f82e70f8e 0x1b942e482550dad) (w 0x18841bc84e50a3e 0x3c30c80430c62 0x5940d8400f8c5e 0x18cc375868d03de)))) (q (q (q (w 0x2c01f85b9001e 0x3e01b80b10bfe 0x147c00286d109dd 0x18bc05a86190086) (w 0xaea01fc42d03ce 0x1d94143828b0cda 0x8d425487630bc6 0xaea027c62f0c32)) (q (w 0x7d408282bf0dd2 0x10c28f80050da2 0xfc2dc80e5009e 0x1631781e7085a) (w 0x109407981150f5d 0x18c41c981aa807f 0x23c06183250c32 0x18c2027c5730b92))) (q (q (w 0xdfc02183bb09ce 0x30c2ab86188187 0x17242dc837f009e 0x5ec2f1404f8ae6) (w 0x12240c386330c5a 0x30e31784ad090e 0x30c2c08563009d 0x394313847f007e)) (q (w 0x2c31785b906fe 0x1439580b10bfe 0xdc00785f1019a 0x2c42ff800b0c5e) (w 0x1bcc06d40058c42 0x4fc05c800f8f72 0x2da027c0d3006f 0x19ac02183b9007e)))))))) (q (q (q (q (q (q (q (w 0x17c406386d10c32 0x17fc3178633045a 0xfe2ed82ab0272 0x1f6401f842d0695) (w 0x1e7a01fc62f0bfe 0x17c431c86d10322 0x13c3ec803f0702 0x16e414786210406)) (q (w 0xfe2ff85db006e 0x16e41a584f701a5 0x31406080090c5e 0x176c2ff8037007e) (w 0x16058800b000a 0x1ee400786970d5d 0x154187400f82a2 0xe5417f843f060a))) (q (q (w 0x64c05382fb0002 0x60423285270a6a 0x77413f82850b12 0x1c542bd85790b02) (w 0x12ec1e380c307ee 0x18cc29e86270f5e 0x1a4401683770bb6 0x11f400482910042)) (q (w 0x16e41be848b0c62 0x18ca000c62d0c5e 0xe2c3d784a30afa 0x2a43d482450eca) (w 0x29400080790d06 0x18bc2dc837d0c62 0x89414485730b92 0x3c030823b0e1e)))) (q (q (q (w 0x14fc03d400183ce 0x17c427b80010c32 0x3c2dc86c9045a 0x18bc05885ff000a) (w 0x122430b40018016 0x8c10140058916 0x6bc160400f804a 0x3c42c4864b0ac6)) (q (w 0x91c2bd85790b02 0xde42be84ad049e 0x12ec23e8501090e 0xe4437d40218726) (w 0xde1ea84dc805b 0x183a01fc29f09a5 0x96407f404f8002 0x1861a8826480ab))) (q (q (w 0x5ca03dc1f70be1 0x3ac15180e904b2 0x643ef40a5898e 0x1722053c75b0142) (w 0x11b425a40a98246 0x2c6166843706be 0x19c11e805f01fd 0x4c00b807700ca)) (q (w 0x4e02b81370036 0x17c200bc25f0be1 0xf5c088401b820a 0x19e16f87b280bf) (w 0x17c2029c2cd00a5 0x27c2f8407782a6 0x30e0de85f0816f 0x152063c1eb0be1))))) (q (q (q (q (w 0x59c2f84055813e 0x3360ae85f0813f 0x17c2069c1f90be1 0x18e42f840d58416) (w 0x3ae12e85f081cb 0x17c2078c1fb0be1 0x19442f840f383fa 0x3fe31d85f081ef)) (q (w 0x17c204ec09d0be1 0x2242f8408d811a 0x23e04785f08113 0x17c204bc0970be1) (w 0x5842f840a18142 0x4160f385f08207 0x17c2083c1630be1 0x9ac2f8411182da))) (q (q (w 0x47632d85f0822b 0x17c2092c6cf0be1 0x1b042f8412f84b2 0x4e62ba85f0826f) (w 0x17c209fc71b0be1 0x6ec2f841438da6 0x54612d85f08297 0x17c2071c0e30be1)) (q (w 0x1ca42f84153839a 0x56639085f082ab 0x17c20adc54d0be1 0x1dd42f8415d8a4a) (w 0x58e3bd85f082c3 0x17c20b2c7a70be1 0x1e542f8416784d2 0x5ce3d885f082db)))) (q (q (q (w 0x17c20bac7690be1 0x1ad42f841778eee 0x61e34e85f082f7 0x17c20c4c7f90be1) (w 0x1ccc2f841918e22 0x6563fe85f08327 0x17c2074c0e90be1 0x19ac2f841ab8d02)) (q (w 0x6c625085f0835b 0x17c20ddc5cd0be1 0x24c2f841bd8e6a 0x73627785f08127) (w 0x17c204dc09b0be1 0x4a42f840af815e 0x5f60be85f08253 0x17c20eac1d50be1))) (q (q (w 0x1a0c2f841dd84a2 0x7460e885f083bf 0x17c20b4c1690be1 0x1a942f84185830a) (w 0x5be0b785f083c7 0x17c203ec07d0be1 0x1f7c2f841e585ee 0x7ae39c85f083cf)) (q (w 0x17c20ebc1d70be1 0x19242f840b5816a 0x7ce18485f083df 0x17c204cc0990be1) (w 0x29c2f840a5814a 0x14e0f88052814f 0x1dc202ac0550be1 0x7c627d84870cae)))))) (q (q (q (q (q (w 0x7d609786f701d1 0x1e6a0fbc1b10135 0x9c0bd818508ea 0x9e0ee82ef05f2) (w 0x13f41c9855f0d6d 0xc740b4805c830b 0x5640a2814d01d6 0x11416880f3003e)) (q (w 0x34a022c11102c6 0x11e43cd405d88de 0x28a075c67900f6 0x3743fa802f0786) (w 0x1edc02280090c82 0x5c15e82cd02ca 0x5e303867901d6 0x112a022c1190309))) (q (q (w 0x2543cd40a389b2 0x103c0e1801e81d7 0x10dc068401f82d6 0x19041c782cd05f2) (w 0x28c07840d18f6e 0x7c0688111015e 0xb8437980090f4a 0xbc423a847905fa)) (q (w 0x7e16687b70c82 0xba4017867901b9 0xbe4217834f003e 0x1edc32082cd05e2) (w 0x7c183804e803f 0xc4c1d8401f871e 0x2be21b862e8147 0x7c1a080a300a6)))) (q (q (q (w 0xc54225405386a2 0xb34149866502be 0x18ba068c01f08ea 0x34402980950162) (w 0x346193830280a7 0x342029c6d700a5 0x10e433282f5062a 0x19041a88475059a)) (q (w 0x342088c01f0f6e 0x34623a82f50596 0x10dc1a780ab0c5d 0x1904166805301a2) (w 0x4443db8351003e 0x13b4021853c80a7 0x184a055c4f90c32 0x16042b187c10b52))) (q (q (w 0x18841bc84ad07ce 0x18c4051847d0326 0x18641c583330086 0x64c2914005800a) (w 0x108400b80430146 0x18bc055800509da 0xca417a8425085e 0xc0c195833d064e)) (q (w 0x59433c83130162 0x7c1a0811100a6 0x11e41a8834f0c82 0x1edc166846d08e2) (w 0xd043aa8302800b 0x110c16682d50742 0x66c3db80090072 0x10bc3d04017800a))))) (q (q (q (q (w 0x114c1c180a2803f 0xb94033837105e2 0x682029c039017a 0xc41a380df00da) (w 0xbd40a78313005e 0x1b5c21c808b071e 0x2400b8039027e 0x3ac221819b0f6e)) (q (w 0x112033c2cd000a 0x18d42ee86370bbe 0x21c0d986230b96 0x98c09d80330a46) (w 0xd1c18181990706 0xbac193802f08a6 0x14c01c801f027e 0x66c3db8009002e))) (q (q (w 0xccc03382cd01d6 0x5e00284430626 0xe400b80af05e9 0x66c3db800900ce) (w 0xbe200bc2cd000a 0xe40338017015e 0x66c16687b70012 0x23c0694005800a)) (q (w 0x5d40478008802f 0xee4010401f8fc6 0xce1d687728043 0x47400c86b103e5) (w 0x5ca00cc1d70cf2 0x2201cc679020a 0x1f8409781ab0036 0x7aa022c5fb020a)))) (q (q (q (w 0x116022878f013a 0x41425181b10409 0x19e0d685e280a7 0x178a036c38b04f5) (w 0x41c2f140878346 0x28e05f81528117 0x4f407080110011 0x2be08281c88157)) (q (w 0x51a058c0050bf9 0x67c2f140bd812a 0x8140bc812e81a3 0x18418140df820a) (w 0x1860a48075067e 0x69c0e5838709e1 0x15407e80ed0ab2 0xe94003806b0686))) (q (q (w 0x131c1814007816e 0x7840e5833109e2 0x1c402c805b0ab2 0x8c05b8061000e) (w 0x22003c029005e 0x128c0e8402382ee 0x13400480b30112 0xa62dc81d50556)) (q (w 0x54c0c4870b0315 0x2cc011402f8946 0x45c2d0802f0176 0x16e409c8113024e) (w 0x26435840238052 0x1362df80e1005f 0x16e2dc81130046 0x6240c5802504e1))))))) (q (q (q (q (q (q (w 0xa4011805b02a6 0x8e25181130b72 0x16f4014c2a101c9 0x8c091811b0946) (w 0x4143e485da80b7 0x186011811b00b6 0x5fc06a808d0011 0x39410480e30362)) (q (w 0x128c082805b00c2 0x16c01485d680b7 0x8c08d81310946 0x194020806e8053) (w 0x15c062875f0316 0x128c08282050f1e 0x37c07f40418542 0x175c3c782a10082))) (q (q (w 0x10625185c70b46 0x5e407480cd0249 0x128c08280df040a 0x42c2d2405b8542) (w 0x5b40e7810f02b6 0x2404e82050c56 0xa8406280c100b6 0x104251810507a6)) (q (w 0x4c408d81230052 0x16e0898023025a 0xc0c1e8833f07dd 0x1fc041829b0f56) (w 0x1c37a80090196 0x5840bc8052800f 0x4141d28007016e 0x16c0f680770556)))) (q (q (q (w 0x46c09180290082 0x8c067812d0262 0x8c09185c90226 0x8e05485b8800f) (w 0xe9402a83610545 0x29402b81970026 0x1cc0f183d30b4a 0xaac150809b020a)) (q (w 0x2401185b9025a 0x2e415080730182 0x4e0038113020a 0x4c014c11b0bb5) (w 0x2ac04940418b72 0x4140208095007e 0x3ca020c0070226 0xfc09780fb002a))) (q (q (w 0x1e40fb807d020a 0x5600381130082 0x10609181170b59 0x10602081c10b55) (w 0x10408981170099 0x1682026c013002a 0x6ec004812702ee 0x2cc02680410226)) (q (w 0x7fc00a80410392 0x4c00384e5020a 0x175c08d85b68027 0xfc0b040158d7a) (w 0x16f201fc007020a 0x171a020c12b0242 0x4e402085eb022e 0x4c27281ff019e))))) (q (q (q (q (w 0x10a42db4041807e 0x4c01f80410a2e 0x2404f80f08027 0x1b3409781e301ce) (w 0x1cc20a83d3021a 0x4c2ed81050542 0x16e4003811b0226 0xeb4181403f8046)) (q (w 0x4cc2ce805f03ea 0xdc07785b7032a 0xca020c0150226 0xc0c07b8009013a) (w 0x4c42d1805f00b2 0x3a40978041025a 0xa840398415006e 0x414011803f002a))) (q (q (w 0x8e00380130226 0x8c0e481ef03a1 0x41425180070026 0xf42d040078556) (w 0x4e2de8009024e 0x47c004803d0b3d 0x3840598013022e 0x19e408980db027a)) (q (w 0x4c33c869a8027 0x3c0a1868e8027 0x1fa4009400f820a 0x44c070802f0226) (w 0x74a009c013012a 0x240bb80238f9e 0x44c05c80bb0166 0x49c2e3402f8026)))) (q (q (q (w 0x54c04980f50b46 0x35c01e801100ba 0xbc0098113012e 0x3c04280088067) (w 0x3e04a80d703e6 0x35a01bc49f0321 0x49c2d1803d8096 0xbc019800f0b8e)) (q (w 0x19e400982ab0226 0x16fa007c0130bae 0x44c06d40338256 0x3e017800f0066) (w 0x8c2e380950079 0x3c08081170242 0x3e0898013005e 0x4c42d1401380c6))) (q (q (w 0x4cc2db40238b3a 0x1a64363402f825a 0x4bc02c8009024a 0x1a3c14b809d011a) (w 0x30c01b820902a6 0xce0828623093e 0xd436386e90249 0x654097816700b2)) (q (w 0x8240a9868f013a 0x16ec24f80c3006e 0x44c08280330262 0x5400980ef000e) (w 0xce007802f0046 0x4bc008878d0409 0x1ec06980570d1e 0x2424f80118286)))))) (q (q (q (q (q (w 0x3bc08285bb032a 0x127c04e8010806b 0xd409886230f1e 0x8c01980c50182) (w 0x44c0828015005e 0x32008c013001e 0x71c3c78065068a 0x15c0ad8070801b)) (q (w 0x65c022809d02aa 0x113423480510f1e 0xa74032800d040a 0x4140b0400d820a) (w 0x44c0088029001a 0x16e2006c00f0b72 0x4b42d24015801e 0xda006c00d002a))) (q (q (w 0x4b42d38015816e 0x8e0068013000e 0x1c01180150b75 0x560068013001e) (w 0x5fc0da834500e9 0xaac00480250056 0x494046809d0226 0xdc1048153025e)) (q (w 0x440038105093e 0x4c3178015001a 0x1e00785b90152 0x1a2006c0430bf1) (w 0x11f40f8400f8a02 0x4e12481288023 0x6200ac47f0301 0x1401c40198002)))) (q (q (q (w 0x9606685e28047 0x178a014c4390bc5 0xec2f1402b8092 0xce08185e2805f) (w 0x178a01ac1790bc5 0x5fc2f14037808e 0xee0ce85e28073 0x5c201ec18f0315)) (q (w 0x14305403f831e 0x11625186328083 0xf2023c1050399 0x126425a40498ede) (w 0xa9c01e82048097 0x41402386a70296 0xf633c80010946 0x75a025c2530095))) (q (q (w 0xac0ab404d8066 0x12d2015c0dd01b6 0x11ac0c1405184a6 0xb3421b8263004e) (w 0x14e24f8050804f 0x156043818d01a1 0xea02bc08b026d 0x21a01dc205036e)) (q (w 0x49202cc1b9037e 0x2240e84025804a 0x3240f2405b8166 0x454012405d8072) (w 0x3440188054804b 0x15605f80e48063 0x12da02fc49d00a1 0x88c027406184a6))))) (q (q (q (q (w 0x1a6107804e80cb 0x1a4317806500a5 0x14e02985fe80cb 0xde01b802f0011) (w 0x142034c0b10b61 0x180a030c06105ba 0xa43ce400d801a 0x13c113806480d7)) (q (w 0x175413b85d280cb 0x2fc0c8406f8c86 0xb9401782f480e3 0x194166801f0052) (w 0xa416d803a803f 0x19c082808b059a 0x142dc402f80ca 0xec11a801e8077))) (q (q (w 0x22c0ae800c803f 0x76411a822103b6 0x18c4021801f0b6a 0x163178065000a) (w 0x17fa006c219009d 0xec21b800d0ce2 0x31c00b4005800a 0xc5401882f2801b)) (q (w 0x36032800c802f 0x7e01d82210c5d 0x5ec017c039005d 0x1941fe806900ae) (w 0x12a433c80708063 0x4020403b80ca 0xc411885b907fa 0x5c225401f803e)))) (w 0x1ac2ad803700b2 0x1426582cd0052 0x8d4032808b001a 0x2f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,193),(1,1843241),(2,1876092),(3,100609676443681),(5,2040001),(6,1343635),(7,1116963634611494999),(8,38388007003778938716274776),(9,801724854700613693),(10,1032480380771010924905849700397),(11,125906296184857),(12,120958561230900),(13,103366039478324),(15,136354810765336),(16,2576175541247426891916886722117661),(17,100615582826548),(18,1139511322648936488),(19,138555177082932),(21,554655171869065638311988723752),(22,314474553005990655443782287404),(23,125906363408424),(25,90718635196456),(26,100617059360808),(28,100616522227752),(29,139652406632601),(30,631425590848506180246937436201),(31,1026915284114505769),(34,16577388670),(35,103366375186484),(36,69521425950584441463431209),(37,17114800168),(38,824242853374230568),(39,64),(40,16712122408),(41,16710549544),(42,9076766462650870865972),(45,9076662876009137332276),(46,968374534258720808),(47,16711868456),(48,1135044010328981544),(49,10201538625),(50,53),(54,547207885371119329798991085599),(55,945850874629641275556747812919),(64,12214804545),(69,125905154768936),(71,10000425012),(72,87971467567237),(75,84122639835188),(80,10000310324),(81,9076766458802043297844),(83,14765039668),(86,16980574295),(87,1040432129505288244),(90,118208238657588),(94,15100780697),(105,97867541938228),(108,990879889623294100),(130,12282388532),(142,120960373170228),(146,103366375276596),(154,725165861937610782),(161,97868145918004),(168,139100905914420),(183,125906027847732),(185,8412517022467934552116),(190,1148557009911996468),(195,1139511321576022068),(210,63140905975324750946952262498361131036),(212,1144019871287582878),(215,63145469524914422841368397206182887501),(222,135802303709236),(232,9076662876008936013876),(235,100616321048628),(236,117655865049153),(239,12617670708),(242,968374536339898420),(243,116009483796532),(244,113643749955258444944179241),(257,104465886920854),(297,16712015912),(307,16711950460),(310,2576175539736011340464121482543136),(316,1819524072808636460),(317,314474553190408551085539557407),(338,3925388515712633758514657782762701783212589121),(369,127008492937366),(384,8322490455),(501,2576175539736011340463570250334263),(554,17181909046),(587,314474553374930035569395687455),(671,118209782145156),(673,3318097),(689,3514721),(708,3416445),(748,14765203589),(772,8265105220903373578304),(805,3383679),(810,87421443301508),(817,2040039),(826,1116976830227611700),(828,10268876852),(839,105015642783903),(856,100615582834820),(879,87971199107219),(906,38388007003775639510253630),(908,10738671749),(960,87971601784967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727040,get4 s2727040 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727040 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x4140b7802f0011 0x8d4045800d002e 0x363178065003e 0x3400284cb004d) (w 0x194069400580ca 0x5e032808e801b 0x28200fc065012d 0x194082402780ca)) (q (w 0xbe032811c8053 0x19e2018c0650ce9 0x194092403780ca 0x10e03281428083) (w 0x6a02bc06502a1 0x1940b9401b80ca 0x19e032818680b3 0x5f2034c0650379))) (q (q (w 0x1940ef406b80ca 0x1ce03281d080e3 0x69203ac06503c9 0x1940f3407780ca) (w 0x1ee03281d680f3 0x8203ec0650169 0x194053402180ca 0x20e03280ae80ff)) (q (w 0x1a019c0650065 0x19400c400780ca 0x8e03280228033 0x11a042c0650145) (w 0x19402d404780ca 0x96032802480b7 0x17201ec0650079 0x194026405d80ca)))) (q (q (q (w 0x1560328054809b 0x1c6432a86df0011 0x86c31740658f02 0x17fc044c60f010f) (w 0x1c400d80088117 0x139401d80628037 0x9c019800c80e3 0x2400b8072804f)) (q (w 0x5e02e80270a7e 0x1c401d85bb045e 0x139404580290952 0xe402b801a8067) (w 0x943478203006a 0x76430d401b8052 0xa400b40258066 0x8d42d940178952))) (q (q (w 0x1844303803b002e 0x5e272808b004a 0x214171804900e9 0x400b40258952) (w 0x5c02f8618802f 0xcc10b860e8067 0x1040d4803e806b 0x9402b801f0212)) (q (w 0x2fc02a808500b2 0x1f401a85ff0052 0x1484307822f0b72 0x127401984e50966) (w 0x5c0058005002e 0x2b431840178c32 0xaa012c017003f 0x19c02686b10036))))) (q (q (q (q (w 0xc042dd80310c02 0x6e04480170c62 0x9e401685430549 0x162400a8563035e) (w 0x15ec2c08275089e 0xfdc25687150022 0x12ec1dc8491084e 0x14313847d06f2)) (q (w 0x13402d8008802b 0x18b42ff8083094e 0x18bc30780150b72 0x22400b800f0036) (w 0x24119860e8013 0x135c01740098c5e 0x94c25b846d00d2 0x562dc803700a2))) (q (q (w 0x6e017846d00a1 0x5600480150c61 0x14c00a82190c1d 0x18400440158012) (w 0x1fa004c0150996 0xfc00ac09101f2 0xa4023807b0086 0x1401882170c02)) (q (w 0x180405c80228057 0x92c13d83eb0bba 0x120c01585cb0726 0x5c1bc86290b76) (w 0xe2c1b14023800a 0x4c01f826d003a 0xa4003807b0086 0x120c01882170c02)))) (q (q (q (w 0x8c11886290b76 0x362003c005002e 0xdc24b806f026a 0x15e432585c30b66) (w 0x15ec2c480770716 0x714007849103d2 0x18241dc80110e2a 0x182c215802106ca)) (q (w 0x5c00480070c22 0xfa00ec005004a 0xa403d80430bb2 0x1dc1c5801d0bee) (w 0x442bd81c50b12 0x7a401b87150042 0x18442d986090856 0x12441b280070c16))) (q (q (w 0x5c00780090772 0x1842003c005004a 0x24003822f046a 0x3e021803e800f) (w 0x17641ae847900f2 0xdc2dc4011800a 0x11c26b8010802f 0x85c2ff85b908aa)) (q (w 0x1c0048631002e 0x463078009045e 0x139410b852108a9 0x4426580070012) (w 0x1e31080010c1e 0xca004c0050c4d 0x192008c0070006 0x3c00640178282)))))) (q (q (q (w 0x1b42ed4005800a 0xa400b80190026 0x11fc00f80870bfe 0x44003862f0012) (w 0x36027862f00c6 0x9ec001838b0035 0x120c2e485db0496 0x2413380bd002e)) (q (w 0x26003800d0022 0x14c00482190b71 0x13c0038003001a 0x1e040862e8007) (w 0xdc358804500e5 0xc01480270b72 0x18bc11980070556 0xe0018632800f))) (q (q (w 0x1e02780070096 0x1a000c0010115 0x2c30785ff042e 0x8c400340018002) (w 0x12004c62f009e 0xdc023803d002a 0x24331806b0b72 0x1c00180010052)) (w 0x278007045e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h42 h56 h81 h100 h108 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u106 := (R (R (R Z4120 u42 42) u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2727040 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1367,Z2563,Z4062⟩,⟨(R u65 Z446 65),Z1571,(R u57 Z2950 57),(R u65 Z446 65)⟩,⟨Z724,(R u101 Z1895 101),Z3270,Z724⟩,⟨Z971,Z2299,Z3863,Z971⟩⟩,⟨⟨Z88,(R u28 Z1404 28),Z2645,(R (R Z4137 u56 56) u120 120)⟩,⟨(R u106 Z505 106),Z1598,(R u121 Z3036 121),(R u106 Z505 106)⟩,⟨Z787,(R u37 Z1961 37),(R Z3314 u120 120),Z787⟩,⟨(R Z1040 u92 92),(R u106 Z2366 106),Z3897,(R Z1040 u92 92)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1488 85),Z2771,(R u100 Z180 100)⟩,⟨Z550,(R Z1657 u92 92),(R u121 Z3132 121),Z550⟩,⟨Z810,(R u100 Z2048 100),Z3620,Z810⟩,⟨(R u85 Z1111 85),Z2394,Z3945,(R u85 Z1111 85)⟩⟩,⟨⟨Z309,Z1539,(R u57 Z2918 57),Z309⟩,⟨(R (R Z617 u92 92) u108 108),(R u100 Z1798 100),(R Z3209 u122 122),(R (R Z617 u92 92) u108 108)⟩,⟨Z923,(R (R u106 Z2168 106) u122 122),Z3760,Z923⟩,⟨(R Z1230 u120 120),Z2458,Z4019,(R Z1230 u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1391 u92 92),(R Z2588 u122 122),Z4070⟩,⟨Z488,Z1582,(R u57 Z3001 57),Z488⟩,⟨Z760,(R u37 Z1908 37),Z3283,Z760⟩,⟨(R Z984 u81 81),Z2325,Z3875,(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z125 65),(R u28 Z1408 28),Z2651,Z4145⟩,⟨Z519,Z1605,(R u121 Z3041 121),Z519⟩,⟨Z792,(R u101 Z1986 101),Z3331,Z792⟩,⟨(R u85 Z1062 85),Z2370,Z3917,(R u85 Z1062 85)⟩⟩,⟨⟨Z184,Z1513,(R (R Z2802 u117 117) u120 120),Z184⟩,⟨Z558,(R u106 (R u100 Z1749 100) 106),(R u121 Z3144 121),Z558⟩,⟨Z818,Z2064,Z3665,Z818⟩,⟨(R u85 Z1157 85),Z2409,(R (R Z3957 u56 56) u120 120),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z348 u69 69),Z1543,(R u121 Z2935 121),(R Z348 u69 69)⟩,⟨Z647,(R Z1817 u97 97),Z3234,Z647⟩,⟨Z927,Z2192,Z3778,Z927⟩,⟨(R u121 Z1268 121),Z2470,Z4040,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u28 Z1396 28),(R Z2593 u122 122),Z4076⟩,⟨Z496,Z1586,(R u57 Z3011 57),Z496⟩,⟨Z775,(R u101 Z1932 101),Z3296,Z775⟩,⟨Z1016,Z2343,Z3880,Z1016⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1412 28),(R u100 Z2681 100),(R (R Z4163 u56 56) u120 120)⟩,⟨Z539,Z1640,(R (R Z3100 u92 92) u122 122),Z539⟩,⟨Z796,Z2009,Z3517,Z796⟩,⟨(R u21 Z1083 21),Z2379,Z3924,(R u21 Z1083 21)⟩⟩,⟨⟨Z261,Z1521,Z2824,Z261⟩,⟨Z592,(R u100 Z1754 100),Z3181,Z592⟩,⟨Z822,(R u121 (R u106 Z2096 106) 121),Z3694,Z822⟩,⟨(R u85 Z1168 85),Z2416,Z3965,(R u85 Z1168 85)⟩⟩,⟨⟨Z401,Z1550,(R u121 Z2940 121),Z401⟩,⟨Z674,(R (R u100 Z1866 100) u108 108),Z3260,Z674⟩,⟨(R Z932 u81 81),(R Z2218 u108 108),Z3810,(R Z932 u81 81)⟩,⟨Z1288,(R Z2484 u108 108),(R (R Z4046 u56 56) u120 120),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u28 Z1400 28),Z2618,(R (R Z4129 u56 56) u120 120)⟩,⟨(R u106 Z500 106),Z1592,(R u121 Z3026 121),(R u106 Z500 106)⟩,⟨Z781,(R u101 Z1937 101),Z3303,Z781⟩,⟨Z1031,Z2358,Z3885,Z1031⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1449 21),(R u100 Z2689 100),(R u100 Z176 100)⟩,⟨Z544,Z1652,Z3105,Z544⟩,⟨Z806,(R (R Z2034 u36 36) u56 56),Z3570,Z806⟩,⟨(R u85 Z1106 85),Z2388,(R (R Z3936 u56 56) u120 120),(R u85 Z1106 85)⟩⟩,⟨⟨Z287,Z1532,(R (R Z2855 u117 117) u120 120),Z287⟩,⟨(R Z613 u108 108),Z1765,Z3204,(R Z613 u108 108)⟩,⟨Z883,(R u106 Z2152 106),Z3737,Z883⟩,⟨Z1214,Z2430,Z3973,Z1214⟩⟩,⟨⟨(R u65 Z434 65),Z1562,(R u121 Z2944 121),(R u65 Z434 65)⟩,⟨Z713,(R (R u100 Z1870 100) u108 108),Z3264,Z713⟩,⟨Z967,Z2229,Z3858,Z967⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z2516 121),Z4055,(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1388 u92 92),Z2565,Z4063⟩,⟨(R u65 Z447 65),Z1572,(R u57 Z2951 57),(R u65 Z447 65)⟩,⟨Z747,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3271,Z747⟩,⟨Z972,(R u101 Z2304 101),Z3866,Z972⟩⟩,⟨⟨(R u65 Z116 65),(R u28 Z1405 28),Z2646,Z4138⟩,⟨Z506,Z1599,(R u121 Z3038 121),Z506⟩,⟨Z789,(R u37 Z1969 37),(R Z3316 u120 120),Z789⟩,⟨(R Z1041 u92 92),(R u106 Z2367 106),Z3909,(R Z1041 u92 92)⟩⟩,⟨⟨Z181,Z1496,(R (R Z2777 u53 53) u56 56),Z181⟩,⟨Z554,(R Z1658 u92 92),(R u121 Z3137 121),Z554⟩,⟨Z813,Z2052,Z3635,Z813⟩,⟨(R u85 Z1112 85),Z2395,Z3946,(R u85 Z1112 85)⟩⟩,⟨⟨Z331,Z1540,(R u57 Z2919 57),Z331⟩,⟨Z621,(R u100 Z1799 100),(R Z3210 u122 122),Z621⟩,⟨Z924,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3762,Z924⟩,⟨(R Z1232 u120 120),Z2459,(R (R Z4030 u56 56) u120 120),(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z1392 u92 92),(R Z2589 u122 122),Z4071⟩,⟨(R u106 Z489 106),Z1583,(R u57 Z3002 57),(R u106 Z489 106)⟩,⟨Z761,(R u37 Z1910 37),Z3291,Z761⟩,⟨(R Z985 u81 81),Z2329,Z3876,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u28 Z1409 28),Z2662,Z4146⟩,⟨Z522,Z1606,Z3052,Z522⟩,⟨Z793,(R u101 Z1987 101),Z3339,Z793⟩,⟨(R u85 Z1066 85),(R u106 Z2372 106),Z3918,(R u85 Z1066 85)⟩⟩,⟨⟨(R u100 Z185 100),Z1516,(R (R Z2803 u117 117) u120 120),(R u100 Z185 100)⟩,⟨Z560,(R u100 Z1750 100),Z3158,Z560⟩,⟨Z819,(R u57 Z2076 57),Z3668,Z819⟩,⟨(R u85 Z1159 85),Z2411,Z3958,(R u85 Z1159 85)⟩⟩,⟨⟨Z395,Z1544,(R u121 Z2936 121),Z395⟩,⟨Z648,(R u100 Z1850 100),Z3252,Z648⟩,⟨Z928,Z2193,Z3784,Z928⟩,⟨(R u121 Z1271 121),Z2477,Z4041,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u28 Z1397 28),Z2594,Z4078⟩,⟨Z497,Z1587,(R u57 Z3012 57),Z497⟩,⟨Z777,(R u101 Z1933 101),Z3297,Z777⟩,⟨Z1018,Z2345,Z3881,Z1018⟩⟩,⟨⟨Z172,(R u28 Z1413 28),Z2682,(R (R Z4164 u56 56) u120 120)⟩,⟨Z541,Z1642,(R (R (R Z3101 u92 92) u108 108) u122 122),Z541⟩,⟨Z797,Z2011,Z3521,Z797⟩,⟨(R u21 Z1085 21),Z2382,Z3925,(R u21 Z1085 21)⟩⟩,⟨⟨Z262,Z1527,(R (R Z2829 u53 53) u56 56),Z262⟩,⟨Z596,(R u106 Z1755 106),Z3183,Z596⟩,⟨Z823,(R u121 (R u106 Z2100 106) 121),Z3716,Z823⟩,⟨(R u85 Z1170 85),Z2418,Z3966,(R u85 Z1170 85)⟩⟩,⟨⟨Z403,Z1553,(R u121 Z2941 121),Z403⟩,⟨Z694,(R u100 Z1867 100),Z3261,Z694⟩,⟨(R Z934 u81 81),(R Z2219 u108 108),Z3825,(R Z934 u81 81)⟩,⟨Z1313,(R Z2486 u108 108),Z4047,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u28 Z1401 28),Z2642,Z4130⟩,⟨(R u106 Z501 106),Z1595,(R u121 Z3027 121),(R u106 Z501 106)⟩,⟨Z783,(R u101 Z1939 101),Z3306,Z783⟩,⟨(R Z1036 u92 92),Z2359,Z3886,(R Z1036 u92 92)⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1475 85),(R u100 Z2693 100),(R u100 Z177 100)⟩,⟨Z546,(R Z1653 u92 92),(R u57 Z3106 57),Z546⟩,⟨Z807,(R u100 Z2042 100),Z3579,Z807⟩,⟨(R u85 Z1107 85),Z2389,Z3937,(R u85 Z1107 85)⟩⟩,⟨⟨Z288,Z1533,(R (R Z2856 u117 117) u120 120),Z288⟩,⟨(R (R Z614 u92 92) u108 108),Z1782,(R Z3205 u122 122),(R (R Z614 u92 92) u108 108)⟩,⟨Z896,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3756,Z896⟩,⟨Z1219,Z2434,(R (R Z3977 u56 56) u120 120),Z1219⟩⟩,⟨⟨(R u65 Z437 65),Z1563,(R (R u121 Z2945 121) u122 122),(R u65 Z437 65)⟩,⟨Z718,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3265,Z718⟩,⟨Z968,Z2230,Z3859,Z968⟩,⟨(R Z1339 u122 122),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4056,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1389 u92 92),Z2579,Z4064⟩,⟨Z455,Z1573,(R u57 Z2953 57),Z455⟩,⟨Z749,(R u37 Z1906 37),Z3274,Z749⟩,⟨Z980,(R u101 Z2307 101),Z3873,Z980⟩⟩,⟨⟨(R u65 Z117 65),(R u28 Z1406 28),Z2647,Z4140⟩,⟨Z512,Z1600,(R u121 Z3039 121),Z512⟩,⟨Z790,(R u37 Z1972 37),Z3325,Z790⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u106 Z2368 106),(R (R Z3914 u56 56) u120 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u100 Z182 100),Z1500,Z2796,(R u100 Z182 100)⟩,⟨Z555,Z1712,(R u121 Z3138 121),Z555⟩,⟨Z815,(R u100 Z2055 100),Z3645,Z815⟩,⟨(R u21 Z1144 21),Z2399,Z3951,(R u21 Z1144 21)⟩⟩,⟨⟨Z334,Z1541,(R u57 Z2921 57),Z334⟩,⟨Z622,(R u100 Z1800 100),Z3211,Z622⟩,⟨Z925,Z2170,Z3763,Z925⟩,⟨(R u57 Z1239 57),Z2460,Z4034,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1393,(R Z2591 u122 122),Z4072⟩,⟨Z491,Z1584,(R u57 Z3003 57),Z491⟩,⟨Z773,(R u37 Z1911 37),Z3293,Z773⟩,⟨(R Z988 u81 81),Z2332,Z3878,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),(R u28 Z1410 28),Z2675,(R (R Z4150 u56 56) u120 120)⟩,⟨Z529,Z1635,Z3073,Z529⟩,⟨Z794,(R u101 Z1996 101),Z3458,Z794⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u106 Z2373 106),Z3919,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u100 Z186 100),Z1519,Z2806,(R u100 Z186 100)⟩,⟨Z564,(R u106 (R u100 Z1752 100) 106),Z3179,Z564⟩,⟨Z820,(R u57 Z2080 57),Z3670,Z820⟩,⟨(R u85 Z1166 85),Z2412,Z3960,(R u85 Z1166 85)⟩⟩,⟨⟨Z399,Z1545,(R u121 Z2937 121),Z399⟩,⟨(R Z670 u69 69),(R u100 Z1860 100),Z3258,(R Z670 u69 69)⟩,⟨Z929,Z2195,Z3787,Z929⟩,⟨(R u121 Z1274 121),(R Z2482 u108 108),Z4042,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u28 Z1398 28),Z2615,Z4125⟩,⟨(R u106 Z498 106),Z1588,(R u57 Z3014 57),(R u106 Z498 106)⟩,⟨Z779,(R u101 Z1934 101),Z3300,Z779⟩,⟨Z1019,Z2349,Z3882,Z1019⟩⟩,⟨⟨Z173,(R u28 Z1414 28),(R u100 Z2683 100),Z4165⟩,⟨Z542,Z1646,(R (R (R Z3102 u92 92) u108 108) u122 122),Z542⟩,⟨Z804,Z2020,Z3524,Z804⟩,⟨(R u85 Z1103 85),Z2383,Z3930,(R u85 Z1103 85)⟩⟩,⟨⟨Z265,Z1529,Z2850,Z265⟩,⟨Z602,Z1757,Z3199,Z602⟩,⟨Z825,(R u121 Z2106 121),Z3719,Z825⟩,⟨Z1180,Z2424,Z3971,Z1180⟩⟩,⟨⟨Z404,Z1557,(R u121 Z2942 121),Z404⟩,⟨Z697,(R (R u100 Z1868 100) u108 108),Z3262,Z697⟩,⟨Z936,(R Z2220 u108 108),Z3830,Z936⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2487 u108 108),Z4049,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u28 Z1402 28),Z2643,Z4131⟩,⟨Z502,Z1596,(R u121 Z3028 121),Z502⟩,⟨Z784,(R u101 Z1941 101),Z3309,Z784⟩,⟨(R Z1037 u92 92),(R u106 Z2361 106),Z3895,(R Z1037 u92 92)⟩⟩,⟨⟨Z178,(R u85 Z1481 85),Z2753,Z178⟩,⟨Z547,(R Z1654 u92 92),(R u57 Z3112 57),Z547⟩,⟨Z808,(R u100 Z2044 100),Z3583,Z808⟩,⟨(R u85 Z1108 85),Z2390,Z3940,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z297 u69 69),Z1537,(R u57 Z2915 57),(R Z297 u69 69)⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1787 u33 33) u36 36),(R Z3206 u122 122),(R (R Z615 u92 92) u108 108)⟩,⟨Z920,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3758,Z920⟩,⟨Z1220,Z2435,Z3978,Z1220⟩⟩,⟨⟨(R u65 Z441 65),Z1566,(R u57 Z2947 57),(R u65 Z441 65)⟩,⟨Z719,(R u101 Z1889 101),Z3267,Z719⟩,⟨Z969,Z2233,Z3860,Z969⟩,⟨(R (R Z1340 u92 92) u122 122),Z2541,Z4057,(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1390 u92 92),Z2580,Z4069⟩,⟨Z459,Z1580,(R u57 Z3000 57),Z459⟩,⟨Z751,(R u37 Z1907 37),Z3276,Z751⟩,⟨Z982,(R u101 Z2322 101),Z3874,Z982⟩⟩,⟨⟨(R u65 Z118 65),(R u28 Z1407 28),Z2649,(R (R Z4144 u56 56) u120 120)⟩,⟨Z516,Z1603,(R u121 Z3040 121),Z516⟩,⟨Z791,(R u101 Z1985 101),Z3328,Z791⟩,⟨(R u85 Z1060 85),Z2369,Z3915,(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1510,Z2797,(R u100 Z183 100)⟩,⟨Z557,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u121 Z3143 121),Z557⟩,⟨Z816,(R Z2061 u120 120),Z3661,Z816⟩,⟨(R u85 Z1156 85),Z2401,Z3952,(R u85 Z1156 85)⟩⟩,⟨⟨Z335,Z1542,(R u57 Z2924 57),Z335⟩,⟨Z645,(R u100 Z1801 100),Z3232,Z645⟩,⟨Z926,Z2191,Z3776,Z926⟩,⟨(R u121 Z1265 121),Z2461,Z4035,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u28 Z1395 28),(R Z2592 u122 122),(R (R Z4075 u56 56) u120 120)⟩,⟨(R u106 Z495 106),Z1585,(R u57 Z3010 57),(R u106 Z495 106)⟩,⟨Z774,Z1931,Z3294,Z774⟩,⟨Z989,Z2333,Z3879,Z989⟩⟩,⟨⟨(R u65 Z129 65),(R u28 Z1411 28),(R u100 Z2676 100),(R (R Z4162 u56 56) u120 120)⟩,⟨Z531,Z1636,(R (R Z3099 u108 108) u122 122),Z531⟩,⟨Z795,(R u101 Z1998 101),Z3467,Z795⟩,⟨(R u21 Z1081 21),(R u106 Z2374 106),Z3923,(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1520,Z2823,(R u100 Z187 100)⟩,⟨Z565,(R u106 (R u100 Z1753 100) 106),Z3180,Z565⟩,⟨Z821,(R u121 (R u106 Z2093 106) 121),Z3677,Z821⟩,⟨(R u85 Z1167 85),Z2413,Z3964,(R u85 Z1167 85)⟩⟩,⟨⟨Z400,Z1547,(R u121 Z2938 121),Z400⟩,⟨Z671,(R (R u100 Z1865 100) u108 108),Z3259,Z671⟩,⟨(R Z930 u81 81),(R Z2217 u108 108),Z3789,(R Z930 u81 81)⟩,⟨(R u121 Z1277 121),(R Z2483 u108 108),Z4043,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u28 Z1399 28),Z2616,Z4126⟩,⟨Z499,Z1591,(R u57 Z3015 57),Z499⟩,⟨Z780,(R u101 Z1936 101),Z3302,Z780⟩,⟨Z1027,(R u106 Z2356 106),Z3883,Z1027⟩⟩,⟨⟨Z175,(R u28 Z1420 28),(R u100 Z2687 100),Z4166⟩,⟨Z543,Z1648,(R (R (R Z3104 u92 92) u108 108) u122 122),Z543⟩,⟨Z805,Z2026,Z3525,Z805⟩,⟨(R u85 Z1104 85),Z2385,Z3931,(R u85 Z1104 85)⟩⟩,⟨⟨Z284,Z1530,(R (R Z2853 u117 117) u120 120),Z284⟩,⟨(R Z612 u92 92),(R u106 Z1758 106),Z3200,(R Z612 u92 92)⟩,⟨Z827,(R u106 Z2150 106),Z3721,Z827⟩,⟨Z1213,Z2428,Z3972,Z1213⟩⟩,⟨⟨Z405,Z1560,(R u121 Z2943 121),Z405⟩,⟨Z698,(R (R u100 Z1869 100) u108 108),Z3263,Z698⟩,⟨Z945,(R Z2221 u108 108),Z3854,Z945⟩,⟨(R (R Z1337 u92 92) u122 122),(R u57 Z2490 57),Z4050,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z87,(R u28 Z1403 28),Z2644,Z4132⟩,⟨(R u106 Z504 106),Z1597,(R u121 Z3029 121),(R u106 Z504 106)⟩,⟨Z785,(R u37 Z1959 37),(R Z3311 u120 120),Z785⟩,⟨(R Z1039 u92 92),(R u106 Z2362 106),Z3896,(R Z1039 u92 92)⟩⟩,⟨⟨Z179,(R u85 Z1482 85),Z2770,Z179⟩,⟨Z548,(R Z1655 u92 92),(R u57 Z3117 57),Z548⟩,⟨Z809,Z2046,Z3598,Z809⟩,⟨(R u85 Z1109 85),Z2392,Z3944,(R u85 Z1109 85)⟩⟩,⟨⟨Z308,Z1538,(R u57 Z2917 57),Z308⟩,⟨(R (R Z616 u92 92) u108 108),(R u100 Z1796 100),(R Z3207 u122 122),(R (R Z616 u92 92) u108 108)⟩,⟨Z922,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3759,Z922⟩,⟨Z1225,Z2456,Z3980,Z1225⟩⟩,⟨⟨(R u65 Z443 65),Z1569,(R u57 Z2948 57),(R u65 Z443 65)⟩,⟨Z723,(R u101 Z1891 101),Z3268,Z723⟩,⟨Z970,Z2242,Z3861,Z970⟩,⟨Z1341,Z2562,(R (R Z4061 u56 56) u120 120),Z1341⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
