import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12550840499) (lf 13577312605488510795824) (lf 9518817198302440767492)) (node (lf 927837190414786694) (lf 35738356211759) (lf 3522847) (lf 927837190414786694)) (node (lf 121506572181645) (lf 15906480325) (lf 3539315) (lf 121506572181645)) (node (lf 1384489) (lf 13134568226422339960868) (lf 1384489) (lf 1384489))) (node (node (lf 10000343173) (lf 846777897163456660) (lf 16712130791) (lf 10000343173)) (node (lf 1946329107) (lf 9371810785588751483038) (lf 3375413) (lf 1946329107)) (node (lf 35736342749213) (lf 1513254010252525584) (lf 2064536) (lf 35736342749213)) (node (lf 1053944579064430754) (lf 8781695141208057757862) (lf 1053944579064430754) (lf 1053944579064430754))) (node (node (lf 11208417415) (lf 136901614297257) (lf 16980353213) (lf 11208417415)) (node (lf 87421443301523) (lf 6778560517) (lf 3162443) (lf 87421443301523)) (node (lf 29140078370853) (lf 14967070875) (lf 16912924726) (lf 29140078370853)) (node (lf 7449485359) (lf 136904835899561) (lf 7449485359) (lf 7449485359))) (node (node (lf 42333143965709) (lf 35738222026805) (lf 3187075) (lf 42333143965709)) (node (lf 17044376608787) (lf 1044949476249747592) (lf 3457381) (lf 17044376608787)) (node (lf 30239724216359) (lf 14967070879) (lf 2064619) (lf 30239724216359)) (node (lf 62126769446953) (lf 139104127393965) (lf 62126769446953) (lf 62126769446953)))) (node (node (node (lf 1204359) (lf 1482805) (lf 1007715) (lf 1204359)) (node (lf 6493974569610265067656) (lf 69823350956079) (lf 3309863) (lf 6493974569610265067656)) (node (lf 8117414157133615890572) (lf 8707854109071898083468) (lf 3219847) (lf 8117414157133615890572)) (node (lf 10920940892388331929608) (lf 1062977070778040484) (lf 10920940892388331929608) (lf 10920940892388331929608))) (node (node (lf 11074117765) (lf 1396146124410372118) (lf 16712130745) (lf 11074117765)) (node (lf 86321931657363) (lf 1441187619047702576) (lf 3359031) (lf 86321931657363)) (node (lf 88521357598865) (lf 114912724066449) (lf 16912728094) (lf 88521357598865)) (node (lf 90673421238059478307602444) (lf 1908841) (lf 90673421238059478307602444) (lf 90673421238059478307602444))) (node (node (lf 1122313) (lf 136901614280873) (lf 1720444884832075870) (lf 1122313)) (node (lf 100615582834823) (lf 1026932878448541828) (lf 3293521) (lf 100615582834823)) (node (lf 55528088969221) (lf 1567303803656044572) (lf 2031811) (lf 55528088969221)) (node (lf 16040468655) (lf 893035) (lf 16040468655) (lf 16040468655))) (node (node (lf 112710479093893) (lf 35738221912093) (lf 3326211) (lf 112710479093893)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 3457383) (lf 102815008792731)) (node (lf 56627600613383) (lf 1827025) (lf 17047683198) (lf 56627600613383)) (node (lf 97318390276241) (lf 69826572574823) (lf 97318390276241) (lf 97318390276241)))) (node (node (node (lf 873787397950718084) (lf 1387137825643986964) (lf 2056439) (lf 873787397950718084)) (node (lf 1204243) (lf 106115691405495) (lf 3457321) (lf 1204243)) (node (lf 122606218076311) (lf 16040730831) (lf 3408255) (lf 122606218076311)) (node (lf 8560081976655523119240) (lf 1892455) (lf 8560081976655523119240) (lf 8560081976655523119240))) (node (node (lf 13221798021) (lf 9076653869361651925142) (lf 8523833435) (lf 13221798021)) (node (lf 99516071190661) (lf 1441187618913386528) (lf 3506487) (lf 99516071190661)) (node (lf 10805780625) (lf 119860928987282) (lf 2064547) (lf 10805780625)) (node (lf 11611185293) (lf 62129454227497) (lf 11611185293) (lf 11611185293))) (node (node (lf 110511187370119) (lf 136901614182553) (lf 2089213) (lf 110511187370119)) (node (lf 101715631349911) (lf 127007083520135) (lf 3359063) (lf 101715631349911)) (node (lf 99517145063557) (lf 16980353229) (lf 2064584) (lf 99517145063557)) (node (lf 12819226767) (lf 1958123) (lf 12819226767) (lf 12819226767))) (node (node (lf 17043571204103) (lf 139100905971885) (lf 3547567) (lf 17043571204103)) (node (lf 981886983818403986) (lf 1794243) (lf 3342701) (lf 981886983818403986)) (node (lf 127005338443943) (lf 122060556337312) (lf 127005338443943) (lf 127005338443943)) (node (lf 8855301943827363070096) (lf 69826572574767) (lf 8855301943827363070096) (lf 8855301943827363070096)))) (node (node (node (lf 2483200005) (lf 846777897163571364) (lf 2056371) (lf 2483200005)) (node (lf 10403094675) (lf 105015642808479) (lf 3244331) (lf 10403094675)) (node (lf 8191210140627843104918) (lf 16040714383) (lf 3539327) (lf 8191210140627843104918)) (node (lf 10994736881380318609442) (lf 13208337187768711561254) (lf 10994736881380318609442) (lf 10994736881380318609442))) (node (node (lf 2617434119) (lf 101717107974313) (lf 16980598971) (lf 2617434119)) (node (lf 3691175955) (lf 1728707) (lf 3440961) (lf 3691175955)) (node (lf 1351843) (lf 778311) (lf 16912810024) (lf 1351843)) (node (lf 15906218125) (lf 136904835915977) (lf 15906218125) (lf 15906218125))) (node (node (lf 110512261111941) (lf 12685107355) (lf 2072769) (lf 110512261111941)) (node (lf 828746454143238280) (lf 1044949476249747652) (lf 3318163) (lf 828746454143238280)) (node (lf 6641602578041397330052) (lf 1826911) (lf 16913317990) (lf 6641602578041397330052)) (node (lf 1450033) (lf 13429734148749316948012) (lf 1450033) (lf 1450033))) (node (node (lf 113810124972175) (lf 9298023808194401697964) (lf 3457297) (lf 113810124972175)) (node (lf 85837127663781805736280084) (lf 7315497029) (lf 3457393) (lf 85837127663781805736280084)) (node (lf 127005875364007) (lf 1876069) (lf 127005875364007) (lf 127005875364007)) (node (lf 3557187603) (lf 9372026984762365821102) (lf 3557187603) (lf 3557187603))))) (node (node (node (node (lf 1106053) (lf 12148170899) (lf 13577312605488242360368) (lf 1106053)) (node (lf 44532435656717) (lf 35738356211743) (lf 3309861) (lf 44532435656717)) (node (lf 8117288054694580748428) (lf 13758931085) (lf 3252619) (lf 8117288054694580748428)) (node (lf 57727112241161) (lf 130307766132933) (lf 57727112241161) (lf 57727112241161))) (node (node (lf 11074084997) (lf 1499191) (lf 16712130743) (lf 11074084997)) (node (lf 3556941843) (lf 9371810785588483047582) (lf 3391797) (lf 3556941843)) (node (lf 35736342749201) (lf 14027448521) (lf 16644276252) (lf 35736342749201)) (node (lf 4094042157) (lf 9076843046387410583718) (lf 4094042157) (lf 4094042157))) (node (node (lf 13355901063) (lf 136901614297241) (lf 1139548160517701820) (lf 13355901063)) (node (lf 100615582834835) (lf 125907840344261) (lf 3293515) (lf 100615582834835)) (node (lf 55528357437477) (lf 14698569883) (lf 16644571200) (lf 55528357437477)) (node (lf 7449600047) (lf 128108474212521) (lf 7449600047) (lf 7449600047))) (node (node (lf 86321394720901) (lf 35738222026781) (lf 3227907) (lf 86321394720901)) (node (lf 32437673631771) (lf 1044949476249731208) (lf 3539301) (lf 32437673631771)) (node (lf 56628003282983) (lf 14966972575) (lf 16644964464) (lf 56628003282983)) (node (lf 62126769446929) (lf 8855504637150434525356) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 1597575) (lf 33538661720085) (lf 1007667) (lf 1597575)) (node (lf 7674566190327676371080) (lf 69823350956063) (lf 3375401) (lf 7674566190327676371080)) (node (lf 86441664369572614550798358) (lf 7449731143) (lf 3416479) (lf 86441664369572614550798358)) (node (lf 10920940892388331913224) (lf 1044961022799544484) (lf 10920940892388331913224) (lf 10920940892388331913224))) (node (node (lf 13221601413) (lf 1396149973036613654) (lf 16712016057) (lf 13221601413)) (node (lf 99516071190675) (lf 1441187619047702560) (lf 3408183) (lf 99516071190675)) (node (lf 10805829785) (lf 16174948553) (lf 2031651) (lf 10805829785)) (node (lf 11879686285) (lf 62129454243941) (lf 11879686285) (lf 11879686285))) (node (node (lf 1188959098322862084) (lf 136901614280857) (lf 1720444884832075838) (lf 1188959098322862084)) (node (lf 819742003734659206) (lf 1630279) (lf 3375445) (lf 819742003734659206)) (node (lf 88255274378863047984037892) (lf 16980353243) (lf 2064451) (lf 88255274378863047984037892)) (node (lf 12819226791) (lf 909419) (lf 12819226791) (lf 12819226791))) (node (node (lf 112711552966797) (lf 33538661785629) (lf 3350935) (lf 112711552966797)) (node (lf 120407194837147) (lf 1695949) (lf 3539303) (lf 120407194837147)) (node (lf 56628540203047) (lf 1810641) (lf 17047715966) (lf 56628540203047)) (node (lf 8855301943827497320616) (lf 62129856897103) (lf 8855301943827497320616) (lf 8855301943827497320616)))) (node (node (node (lf 1089541) (lf 11363464594523139899412) (lf 2023651) (lf 1089541)) (node (lf 1543675923) (lf 106115691372719) (lf 3522857) (lf 1543675923)) (node (lf 122606218076303) (lf 14027448463) (lf 3441023) (lf 122606218076303)) (node (lf 8560118005452542083208) (lf 57731273482279) (lf 8560118005452542083208) (lf 8560118005452542083208))) (node (node (lf 1105927) (lf 9076626847213796245654) (lf 8523833403) (lf 1105927)) (node (lf 810733704834072708) (lf 581699) (lf 3522871) (lf 810733704834072708)) (node (lf 12953329817) (lf 761925) (lf 98967321215016) (lf 12953329817)) (node (lf 15906218149) (lf 136904835916005) (lf 15906218149) (lf 15906218149))) (node (node (lf 110512261111943) (lf 9150449853405433594024) (lf 2089209) (lf 110512261111943)) (node (lf 101715094446217) (lf 1035941177349128326) (lf 3424599) (lf 101715094446217)) (node (lf 125906229469349) (lf 14832738461) (lf 16644866148) (lf 125906229469349)) (node (lf 16040583343) (lf 1941613) (lf 16040583343) (lf 16040583343))) (node (node (lf 25840603766799) (lf 139100905971869) (lf 3383707) (lf 25840603766799)) (node (lf 981886983952621714) (lf 1053962173398220994) (lf 3375473) (lf 981886983952621714)) (node (lf 100616656707719) (lf 1859683) (lf 100616656707719) (lf 100616656707719)) (node (lf 1466419) (lf 140203773452495) (lf 1466419) (lf 1466419)))) (node (node (node (lf 4630683653) (lf 846777897163571348) (lf 1859763) (lf 4630683653)) (node (lf 10403111059) (lf 140200551833775) (lf 3309867) (lf 10403111059)) (node (lf 8191210140627843072142) (lf 8781650092566125265038) (lf 16644177936) (lf 8191210140627843072142)) (node (lf 1433773) (lf 13208364209916567142438) (lf 1433773) (lf 1433773))) (node (node (lf 4764917767) (lf 101717107974297) (lf 16980599005) (lf 4764917767)) (node (lf 2080563207) (lf 1613893) (lf 3473729) (lf 2080563207)) (node (lf 1368227) (lf 778263) (lf 16644472884) (lf 1368227)) (node (lf 8707709976289488437388) (lf 136904835915945) (lf 8707709976289488437388) (lf 8707709976289488437388))) (node (node (lf 110511187435657) (lf 12819325083) (lf 2040049) (lf 110511187435657)) (node (lf 828750302635278472) (lf 936859236700815496) (lf 3514795) (lf 828750302635278472)) (node (lf 8412490009117514285188) (lf 8523604059) (lf 2031723) (lf 8412490009117514285188)) (node (lf 26941189333009) (lf 13429720636300764741676) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 96217938911367) (lf 1564735) (lf 3490067) (lf 96217938911367)) (node (lf 103914386186389) (lf 7315628109) (lf 3482023) (lf 103914386186389)) (node (lf 127005875298439) (lf 13134568226422340206660) (lf 127005875298439) (lf 127005875298439)) (node (lf 3959873587) (lf 1974385) (lf 3959873587) (lf 3959873587))))) (node (node (node (node (lf 1204357) (lf 12550856883) (lf 13577312604388730732592) (lf 1204357)) (node (lf 82209907429036952849055752) (lf 69823350956087) (lf 3211559) (lf 82209907429036952849055752)) (node (lf 8117414157133615939732) (lf 14832738445) (lf 3449251) (lf 8117414157133615939732)) (node (lf 10920940892388331929636) (lf 128108474179749) (lf 10920940892388331929636) (lf 10920940892388331929636))) (node (node (lf 13221568645) (lf 1396149973036711974) (lf 17114783927) (lf 13221568645)) (node (lf 3557007381) (lf 1581121) (lf 3473717) (lf 3557007381)) (node (lf 35736342732817) (lf 114912858284177) (lf 16912711708) (lf 35736342732817)) (node (lf 7315267629) (lf 9076870068535266164902) (lf 7315267629) (lf 7315267629))) (node (node (lf 13356032135) (lf 106115288703129) (lf 2089087) (lf 13356032135)) (node (lf 87421443301511) (lf 112713432342661) (lf 3342667) (lf 87421443301511)) (node (lf 29139809902597) (lf 9224371956933029675162) (lf 16913006656) (lf 29139809902597)) (node (lf 11879702695) (lf 132506789159081) (lf 11879702695) (lf 11879702695))) (node (node (lf 95118293082253) (lf 35738221977645) (lf 3252619) (lf 95118293082253)) (node (lf 50029859676187) (lf 647245) (lf 3359079) (lf 50029859676187)) (node (lf 30239321546759) (lf 1144036915530023070) (lf 16913399920) (lf 30239321546759)) (node (lf 97318524493969) (lf 9298240007368015970476) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 1335443) (lf 1387141674136125476) (lf 811059) (lf 1335443)) (node (lf 7674638256168252850312) (lf 69823216705591) (lf 3408169) (lf 7674638256168252850312)) (node (lf 86441664369572614550765582) (lf 5302181903) (lf 3359103) (lf 86441664369572614550765582)) (node (lf 128104984289445) (lf 1062975421309026468) (lf 128104984289445) (lf 128104984289445))) (node (node (lf 11074183301) (lf 7010591510958326464662) (lf 136905708339384) (lf 11074183301)) (node (lf 86321931657349) (lf 11806208975238779502624) (lf 3424567) (lf 86321931657349)) (node (lf 88521223381137) (lf 14027399313) (lf 2031779) (lf 88521223381137)) (node (lf 15906250925) (lf 57731273498665) (lf 15906250925) (lf 15906250925))) (node (node (lf 110510650499207) (lf 106115288604825) (lf 1720444884831944766) (lf 110510650499207)) (node (lf 88520954929301) (lf 6912860231) (lf 3391829) (lf 88520954929301)) (node (lf 99517413531813) (lf 14832853149) (lf 2064579) (lf 99517413531813)) (node (lf 11745419407) (lf 876643) (lf 11745419407) (lf 11745419407))) (node (node (lf 918828891648401540) (lf 139100906021045) (lf 3449251) (lf 918828891648401540)) (node (lf 120407060603027) (lf 1794253) (lf 3178861) (lf 120407060603027)) (node (lf 88859811120685952352403462) (lf 1810593) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8855301943827497320592) (lf 62129856897071) (lf 8855301943827497320592) (lf 8855301943827497320592)))) (node (node (node (lf 1409359877) (lf 1387141674136010772) (lf 2023603) (lf 1409359877)) (node (lf 10109040946669330530323) (lf 105015911309471) (lf 3162411) (lf 10109040946669330530323)) (node (lf 7010483411371519295630) (lf 16040714439) (lf 3473791) (lf 7010483411371519295630)) (node (lf 8560118009301034123400) (lf 13208364209916567371846) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 2617319431) (lf 9076653869361651826838) (lf 8255135803) (lf 2617319431)) (node (lf 1237015) (lf 1614019) (lf 3375425) (lf 1237015)) (node (lf 303139) (lf 565269) (lf 105564391079976) (lf 303139)) (node (lf 12684992653) (lf 128108608659657) (lf 12684992653) (lf 12684992653))) (node (node (lf 110510650499205) (lf 4228358203) (lf 2072825) (lf 110510650499205)) (node (lf 720660063086346376) (lf 114912455614661) (lf 3490135) (lf 720660063086346376)) (node (lf 125905424130181) (lf 16980353181) (lf 16913301604) (lf 125905424130181)) (node (lf 16040452239) (lf 62129722662989) (lf 16040452239) (lf 16040452239))) (node (node (lf 87420906365063) (lf 139100905906333) (lf 3178761) (lf 87420906365063)) (node (lf 33537319477269) (lf 6241787981) (lf 3408241) (lf 33537319477269)) (node (lf 127005875314855) (lf 6913040483) (lf 127005875314855) (lf 127005875314855)) (node (lf 3691421747) (lf 131407143362735) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 4630814725) (lf 828761849185206420) (lf 1126035161941164210) (lf 4630814725)) (node (lf 14161240211) (lf 9371810785588751548590) (lf 3326251) (lf 14161240211)) (node (lf 1318945) (lf 1712209) (lf 16912613392) (lf 1318945)) (node (lf 1532077) (lf 9076870068535266394310) (lf 1532077) (lf 1532077))) (node (node (lf 11208302727) (lf 136901614297269) (lf 16980484317) (lf 11208302727)) (node (lf 3691241495) (lf 6778626117) (lf 3522881) (lf 3691241495)) (node (lf 1466531) (lf 581655) (lf 16912908340) (lf 1466531)) (node (lf 3288719399) (lf 128108608430249) (lf 3288719399) (lf 3288719399))) (node (node (lf 110512261243017) (lf 9224227824150620029082) (lf 2040001) (lf 110512261243017)) (node (lf 828750302635262088) (lf 8560226109437932765320) (lf 3375461) (lf 828750302635262088)) (node (lf 8412526037914533249156) (lf 8523604047) (lf 2031851) (lf 8412526037914533249156)) (node (lf 26941055115281) (lf 139104127590605) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 113810124955783) (lf 35738356244511) (lf 3391773) (lf 113810124955783)) (node (lf 121506572230805) (lf 100344827939109294114897932) (lf 3539313) (lf 121506572230805)) (node (lf 6715398561535624495238) (lf 13134568226422340206628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 3691405331) (lf 62129856946225) (lf 3691405331) (lf 3691405331))))) (node (node (node (node (lf 1597573) (lf 12282388627) (lf 16175177905) (lf 1597573)) (node (lf 114908697059465) (lf 35738356146207) (lf 3227943) (lf 114908697059465)) (node (lf 8117414157133615939724) (lf 15906480269) (lf 3187075) (lf 8117414157133615939724)) (node (lf 10920940888539839889416) (lf 1062977070778040516) (lf 10920940888539839889416) (lf 10920940888539839889416))) (node (node (lf 10000375941) (lf 1396149973036711958) (lf 16577781943) (lf 10000375941)) (node (lf 3556941829) (lf 11806208975238779502624) (lf 3522869) (lf 3556941829)) (node (lf 88521357631641) (lf 14027432137) (lf 16644292638) (lf 88521357631641)) (node (lf 7315365933) (lf 9076870067985174806694) (lf 7315365933) (lf 7315365933))) (node (node (lf 7305658333200028598407) (lf 101716973658265) (lf 69826438225983) (lf 7305658333200028598407)) (node (lf 100615985504407) (lf 125907571875973) (lf 3391821) (lf 100615985504407)) (node (lf 55528894308389) (lf 1810525) (lf 2031683) (lf 55528894308389)) (node (lf 12819243183) (lf 136904835670185) (lf 12819243183) (lf 12819243183))) (node (node (lf 112710479126669) (lf 35738221977629) (lf 3293443) (lf 112710479126669)) (node (lf 87421711769747) (lf 745551) (lf 3424615) (lf 87421711769747)) (node (lf 56628540153895) (lf 1827037) (lf 2064632) (lf 56628540153895)) (node (lf 132503030849705) (lf 1957999) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 1597587) (lf 1387141674136125460) (lf 203417839222834) (lf 1597587)) (node (lf 7674638256168252833928) (lf 69823216705567) (lf 3424553) (lf 7674638256168252833928)) (node (lf 87421577519247) (lf 14027448519) (lf 3383707) (lf 87421577519247)) (node (lf 6789194545579406164104) (lf 1062977070777794724) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 13221666949) (lf 9076653869361651925158) (lf 2056315) (lf 13221666949)) (node (lf 99516339658901) (lf 1441187619047604256) (lf 3473719) (lf 99516339658901)) (node (lf 10805813401) (lf 14698569875) (lf 2064419) (lf 10805813401)) (node (lf 12684992677) (lf 62129454243881) (lf 12684992677) (lf 12684992677))) (node (node (lf 92919001325703) (lf 136902151184537) (lf 1720444884026638398) (lf 92919001325703)) (node (lf 84122774184073) (lf 127007486189767) (lf 3539285) (lf 84122774184073)) (node (lf 125905692598437) (lf 139103053766813) (lf 2031816) (lf 125905692598437)) (node (lf 16040452263) (lf 1941739) (lf 16040452263) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 3514795) (lf 918828892453707908)) (node (lf 120407194820755) (lf 1794255) (lf 3309933) (lf 120407194820755)) (node (lf 96218610196615) (lf 1712289) (lf 96218610196615) (lf 96218610196615)) (node (lf 8855301943827497287824) (lf 69826572574799) (lf 8855301943827497287824) (lf 8855301943827497287824)))) (node (node (node (lf 4630618117) (lf 103915996881045) (lf 2056419) (lf 4630618117)) (node (lf 10134659219) (lf 140200551866551) (lf 3195179) (lf 10134659219)) (node (lf 8191075032088930599054) (lf 16040845519) (lf 3506559) (lf 8191075032088930599054)) (node (lf 8560118009301034107016) (lf 13208364209916567371814) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 4764852231) (lf 9076653868811560468630) (lf 16980599003) (lf 4764852231)) (node (lf 2080563219) (lf 1630403) (lf 3408193) (lf 2080563219)) (node (lf 319523) (lf 186923151294484) (lf 16644374568) (lf 319523)) (node (lf 15906349229) (lf 128108608659625) (lf 15906349229) (lf 15906349229))) (node (node (lf 110511187370117) (lf 12819341499) (lf 2072817) (lf 110511187370117)) (node (lf 828750302635278484) (lf 110514274869385) (lf 3293533) (lf 828750302635278484)) (node (lf 125906229436549) (lf 139103053652125) (lf 16644882534) (lf 125906229436549)) (node (lf 8781505959783715618958) (lf 62129722662957) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 113809185431687) (lf 7084401006900703232156) (lf 3293449) (lf 113809185431687)) (node (lf 51131384602653) (lf 7315529805) (lf 3441009) (lf 51131384602653)) (node (lf 127004935774343) (lf 15504023779) (lf 127004935774343) (lf 127004935774343)) (node (lf 3959857203) (lf 9372026984762366017742) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 9463472261) (lf 846776247694688404) (lf 17114800375) (lf 9463472261)) (node (lf 1220629) (lf 9371810785588751548574) (lf 3457325) (lf 1220629)) (node (lf 18144022470673) (lf 62127843418129) (lf 2031768) (lf 18144022470673)) (node (lf 1532079) (lf 9076870068535266394278) (lf 1532079) (lf 1532079))) (node (node (lf 10134610055) (lf 101717107875993) (lf 16980484285) (lf 10134610055)) (node (lf 3691175943) (lf 5167947781) (lf 3547567) (lf 3691175943)) (node (lf 1351717) (lf 188022797156374) (lf 16644489270) (lf 1351717)) (node (lf 4228259887) (lf 136904835899593) (lf 4228259887) (lf 4228259887))) (node (node (lf 24740957921293) (lf 1548349) (lf 3162371) (lf 24740957921293)) (node (lf 1269787) (lf 1044945627757707400) (lf 3391845) (lf 1269787)) (node (lf 1368103) (lf 8523603999) (lf 2064491) (lf 1368103)) (node (lf 35737416572945) (lf 139104127590573) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 113811198828687) (lf 69823350956091) (lf 3359007) (lf 113811198828687)) (node (lf 103914386186381) (lf 14027432133) (lf 3391859) (lf 103914386186381)) (node (lf 8486322024707295297670) (lf 13134550210374361710628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12282405043) (lf 13577312605488510992432) (lf 12282405043) (lf 12282405043))))))
set_option maxRecDepth 65536 in
private def p1652298 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b611684150469 0xb7211ac1ff0461 0x142c26f42dd877a 0x1b227ac4f509bf) (w 0x143c268456d8606 0x15c628784a88adf 0x89a2b9c3e90895 0x144c258844d0816)) (q (w 0x134c26a846d08de 0x2f40fa822688db 0x15d6287850c88df 0x15de103820501e1) (w 0x14d62a182510a69 0x15e622a845d0a89 0x14f22bdc12b01b5 0x12da2bec53b08aa))) (q (q (w 0x11f623e857f8a16 0x14da127c24f0a69 0x93629a824f049a 0x93e123824b0a6d) (w 0x133229ac5710941 0x15fc25144cd8a16 0x14cc128853a8aff 0xa14226424f849e)) (q (w 0x160628784b48a67 0x45a2c1c1270229 0x12a41124585824e 0x13ce28784f28b0f) (w 0x1364261458989ca 0x130e0cc82e90936 0x12722c5c3c70859 0x8c224ec19908d6)))) (q (q (q (w 0x1140c9458d884a 0x16460b9822c8b1f 0xb822c9c40d06fd 0x128a17fc2df05fe) (w 0x152400844a38a16 0x94429f45498a5a 0x81c0084595847e 0x1666139821a8b2f)) (q (w 0x143214bc2970341 0x15fc158459b8b02 0x167e28784e48b3b 0x662212c4250465) (w 0x13cc286449b8936 0xef40bb819489e7 0xb442cb8232832b 0xd122cbc175084e))) (q (q (w 0x1662076c32f01da 0x167410a432f83fe 0x3521a2c14703c2 0x2b406e459980b6) (w 0x123c28284b88b3b 0x168e18083e48b43 0x12b2269c50509a5 0x118a256c5130a0a)) (q (w 0x169600084990a06 0xf940d681b3032d 0x9c613881a08367 0x9c2247c505091d) (w 0x7fc10e426d84da 0x169e1ee838684e3 0x6822d4c1f50449 0xdfa2d5c26f04ea))))) (q (q (q (q (w 0x96c14e45ad828e 0x11a22d7c11b022e 0x101c2d1446988d6 0xe240cb838b035a) (w 0x6820d6c24902a6 0x87410d8295035e 0x1352203c1ff046a 0x51c0c2446b89b6)) (q (w 0x6822d1c3b109ab 0xa142d445b1840a 0x83c2bf82aa8b67 0x119423180008557) (w 0x1196239858688c7 0x8c2239c0e90231 0x161e09d81790b62 0x124a2d8c1ff0431))) (q (q (w 0x11c4259449388e2 0x6822dac2250967 0x11c4253417182e2 0x129e2d2819888e3) (w 0x66211ec23d04e1 0x103411242718932 0x13e627d84f88933 0x6822d2c419043d)) (q (w 0x7842d141e983d2 0x16e60d7821a8b6f 0x4222ddc40b0a65 0xf7c1c445bd80c6) (w 0x1706205844c8b7f 0x117e230845f0001 0x1242230c56f0941 0x1604268449189f6)))) (q (q (q (w 0x1606073810489a3 0x12a42e1c50f0915 0x171607581048953 0x37213cc25904f1) (w 0x172612885c780ba 0x13722e5c535041d 0xa2c22645cd8a1e 0x106c1c645cf86be)) (q (w 0x174e1f484488ba3 0x100a286c5cd0a19 0x141428944f389e6 0x66c0ce82a08b9b) (w 0xecc1bb83a28bab 0xefc21645d78842 0xc5618a83f88bb3 0x10b22c4c5890729))) (q (q (w 0x141427b45db8772 0x13de1cb84e707fe 0x8722eec03d01b5 0x177e05880dd0046) (w 0x3c227ac4f507fd 0x139a2f0c11506c2 0x13ec27445cd8b9a 0x13962e184e489d3)) (q (w 0x129a2cec0570b39 0x38c070807100e6 0x1c608f810b021a 0x1ce2b5835f0a51) (w 0x35a071c4fb09c1 0x972010c0db0042 0xaec16d40e981d2 0x9761ac811a823f)))))) (q (q (q (q (q (w 0x2270c41b0431 0x95c150446988d2 0xa5e14d82968543 0x8ca14dc1570439) (w 0x72e0ff82350396 0xab42e1c59b089d 0x72c0d045e387d2 0xe5a2f2c4110872)) (q (w 0x72c15045e786ea 0x16e410e4235846a 0x1400180ca8543 0x145c235833e800b) (w 0xd7c14585e28b73 0x12f625f84bc8bd3 0x46a117c27b045d 0x17ae14c822d039a))) (q (q (w 0x86c0e584070469 0x173422741cb83fe 0x101e28284e6846b 0x1202042c0610109) (w 0x2f42a04481897e 0x80c06544bf8a52 0x6c40ad40cb83fe 0xac2b644e78052)) (q (w 0x139e09c84e68a0b 0xb4a1fbc3d107ed 0xae419842d3856e 0xad615a82c88573) (w 0x5fa0bec13b02f9 0xf441fc417f8276 0xcc61e783e28593 0x56a1f1c3cf07c9)))) (q (q (q (w 0x4e40ac415b8272 0x57609c815c82b3 0xf6a18ac3d10629 0xf241ec43d18792) (w 0x4de09b816c87b3 0x65209ac1350295 0x10842ed414b80a6 0x656213858682db)) (q (w 0x165a0d9c3cf0365 0x119c00043cf856e 0x25623d80948003 0x6621edc4950331) (w 0x127c0d44199892e 0xf9626082e88353 0xbf2174c4c505d1 0x13fc20742fd898e))) (q (q (w 0x103e280840e87f3 0xbf2233c50f08fd 0x142c1fc42fd8a16 0x11e627d847887f3) (w 0x2520d4c4fb0351 0x141c1ed409589b6 0xf9628383e487b7 0x121a0ccc5090331)) (q (w 0x136423b447b8a06 0x11fe26c84c888ef 0x2243c4d909ad 0xadc008400189b2) (w 0xbc61788010856f 0xbca008c54d0021 0x1c179400f801e 0x2e00582f2800f))))) (q (q (q (q (w 0x8b2008c5310021 0xf040d64195832a 0xbce0a38380835b 0xe060a385930419) (w 0x129a1e0c2670a49 0x83c0a281f903ee 0x8c0ad4495842a 0xe02011c21d0542)) (q (w 0x15221c0c4a309be 0x1574003800b001e 0x3240618548892f 0xa0c05e8226893f) (w 0x5d421383a28983 0xa5e14b858c898b 0xcae19583c505c1 0x7fc263c1510439))) (q (q (w 0x7d42e5846e8993 0x7cc11344d78506 0x136e016821889b3 0x129a27dc4930315) (w 0xe5a27fc16302d2 0x14061ba83e902ce 0xcc4281c4190885 0x139c0328067043e)) (q (w 0x59c2f340678212 0x7f60fe82268a0f 0x23a284c3b10aa5 0xe52285c06300aa) (w 0x23a287c37507d2 0x18c02a8007064a 0xa3e147844c864b 0xf241f284ed07b1)))) (q (q (q (w 0xf660d283d887cb 0xe621e6c3cd06f9 0x6f42f3403b8076 0xe401d41c18382) (w 0xf361e483cc8077 0x622298c179046d 0x8aa0c4c2af0b42 0x170c157454d8966)) (q (w 0xd5c1a784968adb 0x10e621c844286af 0x15c42ba85bb044d 0x141c18583988b0f) (w 0xc2e0b38375075a 0x122a1ccc4b309d5 0x15c4113446588ca 0x80410f458d896a))) (q (q (w 0xbfc15a82de8b27 0x161e142858685ff 0xe8c1ce81cf02f9 0xb8401282d8839f) (w 0xb6615a82d8804b 0xb6a26dc4db0435 0x15602a82c50652 0x1362162c2b505b5)) (q (w 0xc4416444d98966 0x168603c84968b2f 0x5ae140816b0449 0x2022ddc09b01e5) (w 0x170e08c811703a2 0xa8a2e5c2ef06c2 0x1ba14fc29f033e 0x6ac01383050202))))))) (q (q (q (q (q (q (w 0x372013c08b011a 0x100a080c0570162 0xfa422742a389f2 0x1736165839c860b) (w 0xdf22edc2d305b5 0x152a2f6c3750756 0x174410f45ef88aa 0x17c618e83708ba3)) (q (w 0x46a2f9c32306e1 0x29410745f58626 0xb6601282d88bef 0x3522fcc2510b15) (w 0x7e0568109003e 0xdea094c1290b31 0x4ac06b437b8a1a 0x17ee0ef82ae8b33))) (q (q (w 0xb6a2fec1f507f1 0xddc1c545ff8586 0x180e1b183708c03 0x18160fa8285044d) (w 0x10b20dbc1b707c5 0x17bc2a343bb8776 0x17be0f0840287c7 0x352303c05d0045)) (q (w 0x5dc0c9460980a2 0x1836121842c8c17 0x36a307c1750325 0xac2308c0c900a2) (w 0xfa42b64613897a 0x185e0ba82328c2b 0x183227dc4fb09c5 0x872306c423077e)))) (q (q (q (w 0x36a30cc1530156 0x181c06c461b80ba 0x11ee23d81368c0f 0xb2230ec1b102b1) (w 0x80410c461f8392 0xc40ac462182a6 0x6842d584388c47 0x3c612d80f08873)) (q (w 0x2e19183270015 0x45a12bc2570341 0x2c426440f181e2 0x8d41cb41178472) (w 0x108c120842c846b 0xcc60dc833084b7 0x11542954307860e 0x17406a44c98a5e))) (q (q (w 0x3a610280e88a57 0x1402102c2470c31 0xeac2874501875e 0x7bc0cd81f08a1f) (w 0xe8420983a483df 0x816101820483e3 0xbfa1d0c3ad0a0d 0x16b21d2c2df005e)) (q (w 0xc1c084450786ea 0x24c01d84a6860f 0x84410681bf04aa 0x11c42d48229030a) (w 0x59c0fa84b30926 0x68c10641bf8992 0x124c23881bf030a 0x6120d1c16703ea))))) (q (q (q (q (w 0xeb40e081c308ca 0x20dfc3a102ce 0x8a400d803b0126 0x137c2b8821106fe) (w 0x7d4246848b0946 0xeb40a3837507c6 0x84200dc4c902ce 0x7d423881a3002a)) (q (w 0xff41ec401587c6 0x138c1bf837d05f2 0x6c0c38185002a 0xeb424d83db09da) (w 0x7d40df837502ce 0x13241d083cb028e 0xee21a840e8037 0x6c01d82f907c9))) (q (q (w 0xdfc1be83fd034a 0xc2c1f1801509c6 0x61c0c283a10796 0x561ba8167075a) (w 0x7a201dc47f09dd 0x18840c98197038a 0x12641cb409382a6 0x2400180b28347)) (q (w 0x6fe1aa8442834b 0xa140fa858d0551 0x7440da82568383 0x4642c28103020a) (w 0x746279844e8387 0xdf417c83d70985 0xb120f4c4c906fe 0x1122026c003009a)))) (q (q (q (w 0x130a114c43106b6 0x956264835b06ba 0x1252038c4c900e1 0x132427f42578992) (w 0xc2e264845e85f3 0x118a1d0c4c908d1 0x132400043cb8992 0xf66264849a8003)) (q (w 0x9c21edc4c90939 0x13240cc42718992 0xf9626484c28333 0xff605480ad0a91) (w 0x103e1e3805d032d 0x8d221ac15f031d 0x117e1ba83e90756 0x120a185c30b08e9))) (q (q (w 0xba209ac1350002 0x4ec0b842e98742 0x6409a417183e2 0x40200cc20d041e) (w 0x67c13b4135848a 0x8e42d8419b8336 0x2c411d829a848b 0xa6e13385f684ef)) (q (w 0x3721d0c4270c2d 0x842231c0db012e 0x59c2d444658a6a 0xa340d3801a88d3) (w 0x128c0fa8469041a 0xdf4245859f0ae2 0xdd40a3848d09be 0x11542b0401b875a)))))) (q (q (q (q (q (w 0xe243118386834f 0x11d602085dc851b 0x35405680a9056d 0x31c2bd412d825a) (w 0x15fc15442b780ba 0x120e02d82e088ff 0x862185c30b0095 0xbe40c24495882a)) (q (w 0xfb61f683e48933 0x126e26a84e50bcd 0x12761eb83d507c9 0xaa2106c1470419) (w 0xb041bf44a78b36 0xcb41b841498292 0x132605485808987 0xe5a0d3c1a70ab9))) (q (q (w 0xfa42e984d58812 0x50e0a183d889c7 0xaa2272c2990231 0xb9c1a440f581ea) (w 0x110c217844885cf 0x2bc11d832e8693 0x109611d8424865f 0x58e166816307c9)) (q (w 0xe8a224c1a70bc9 0x4ec0d044ed82f6 0x8c411982910526 0x76c138413b834e) (w 0xa3e219828e83b7 0x76a148c2fb07a1 0x98424c41db83ba 0xc2c0c341dd84ca)))) (q (q (q (w 0xf2c13881db037a 0xa1c138418787c6 0xb9417341bd84fa 0xbe40c3818483b7) (w 0xa430e418787c6 0x504135821484fb 0x61e0fb81868283 0x25607080b70129)) (q (w 0x7f20fbc0c90021 0xf7c0ac41fd8172 0x6860d381a084d7 0x6b20cac1a70329) (w 0x69c2d541ad834e 0x9b60d3826c8527 0xa5a0e5c1a70395 0x69c0034297834e))) (q (q (w 0x3e0d3800e800f 0x2a172c1a70649 0x69c21c400b834e 0x24e0d3809285cf) (w 0x5c20e1c1a70385 0x7842024171834e 0x1c0078010834f 0xbee19383230016)) (q (w 0x8720a1c0010285 0x35a09cc13d0272 0x3c408d413d816a 0x180203ec0c500fa) (w 0x4bc2e340f1876e 0xcae02e832a864b 0x3621dbc1730849 0x79404440d980ba))))) (q (q (q (q (w 0x40c084810f0526 0x3242c8406380c6 0x43e0a982448113 0x79614c82950341) (w 0x9160b7807b008d 0x15020e1c0e70385 0x9841ec41f783ee 0x7fc1d040198032)) (q (w 0xe8420d84c4852b 0x3040e143a1877a 0x63a0e1c12b06aa 0x15ea202c26d038e) (w 0x1024226442580ba 0x79423981a08873 0xe861e783a088e7 0xc921e7c12f0a55))) (q (q (w 0x31c2cc4325815e 0x131609780d68933 0x127a277c4530ad5 0x42263c1ff098e) (w 0x30e06480c308aa 0x7fc150813b0395 0x85e10b84048277 0x158c1be850d0609)) (q (w 0xdd422183d308ae 0xedc2a4436d86da 0xdf605880ab093e 0x154a1dbc45b0ac9) (w 0x1254087813f06da 0x175411982170892 0x2ac2a4808902e6 0xa5430d80d90aae)))) (q (q (q (w 0xa2c2b38117093e 0x14b40ff844506be 0xa9415b852700ba 0x43e26380d88113) (w 0x15a408781ff06f9 0x4d424f40898112 0x2242a1813301b6 0x22628f854f00ba)) (q (w 0x10b41e384550aa1 0x2262be80890846 0x14ea087c14f0b7d 0x22604482410472) (w 0x4d606080c50a91 0x53e1e281e7032d 0x147c09581010269 0x5ce2a784250a9e))) (q (q (w 0x172a0f3c363092d 0x11442b440ef81de 0x2c403e8548842f 0x11642a142418156) (w 0xdf62df81a086db 0x17419583c50b1d 0x155c2f482168657 0x158c0f18193077a)) (q (w 0x32c0a7851b0082 0x87412f826d0262 0x14b411080d90b8e 0xc94291812100ba) (w 0x178c2ab414f8a4e 0x64c0c783bd03b2 0x14b412f826d02de 0xdd41bd830482df)))))))) (q (q (q (q (q (q (q (w 0x8861de860a831f 0x63c10c83d30a05 0x8842ab835f02de 0x4841a38333042e) (w 0x158c29383250a46 0x2ac05885490656 0x147c02e8173029e 0xc34174418f8a9e)) (q (w 0x10c419f82bd0582 0x134c04a810d066e 0x7cc24084cd07f2 0x146428885130a2e) (w 0xd7c0b783050432 0x155c1ba80330242 0x63c04f82170442 0x2c42a4832b0ac6))) (q (q (w 0xf8c141814f0156 0x153c192852300ba 0x147c0b98527017a 0xd9204ac5670a7e) (w 0xb2c19f416f85da 0x12d41de856f05fe 0x63e2f182ad0aae 0xfdc18882eb0589)) (q (w 0xbfc0c683bd03ae 0x6840208043007e 0x97c10d82010196 0x4c428d81e3031e) (w 0x17429680d90b8e 0x53419285230242 0x149c1af844502a2 0xfc04640418ac6)))) (q (q (q (w 0x146c098832d0c36 0xfe02e81d903c6 0x5361de82d10749 0xfc0a686150aad) (w 0x158c02080ab0a92 0x11141af829f08ae 0x14fc14180bd00ba 0x148c22c85430242)) (q (w 0x5441bc8527064a 0x150c2a78095042e 0x147c0b9856708b2 0x24c2df81ec807f) (w 0x1524136832b09c2 0x64c0cb80b1038a 0x54c10283c3029e 0x11642a1803f0aa6))) (q (q (w 0x153c0b9805d0ace 0xfe29680890a3e 0x9b431084e106f9 0xf0c0c98197038a) (w 0x15ea049c15300ba 0xb8a027c04f018a 0x1140bf4095856a 0x64c10e81c5074a)) (q (w 0x105402e83c7081e 0x252022c5f90842 0x25617f82eb061e 0x13742cf850f0ac9) (w 0x15ac2ac837506fe 0x116c1b782e30576 0x155402e80db078e 0x25416582d30086))))) (q (q (q (q (w 0x11409f815105fe 0x104c20f8421035a 0x15441e385f900ba 0x11601f808908aa) (w 0xdc2044c4210775 0xad416e400b8016 0x72430f859705d6 0x5dc0a582d103e2)) (q (w 0xb0c0db409580a6 0x104c24a838b0712 0x54c1e3858b08b6 0x11422a85208297) (w 0xd4c007403f807e 0xfc29e4045869a 0xfe01f853b08aa 0x9240c0824f0a3d))) (q (q (w 0x152201fc57d007e 0xc3c16941538156 0x14820bfc2df05c6 0xb1c1c7418d84a2) (w 0x15220c9c3c302aa 0x183c0bf419781ce 0x127c0648155058e 0x32602e83c3047e)) (q (w 0x27c05283cf0a45 0x3ac0058548835b 0x26409580ad01fa 0x26610385488017) (w 0x84a07ec299046d 0x142c28d41b7827e 0xb920e2c1d903c6 0x146c1948063069e)))) (q (q (q (w 0x14b40ec81e3038a 0x97c2e2800680c7 0xdc40e08323064e 0x2d409a835500c6) (w 0x27c05281ad0a46 0x125a0e2c12b00ba 0x183a0e4c34b06a2 0xa2c18241d7877a)) (q (w 0x8060f185e283db 0x16ba102c61309f9 0x84e1fa83170632 0x16920a0c14104ad) (w 0xcc4083421989ce 0x7cc11785c08443 0xa421e8108845f 0x1522014c38b070e))) (q (q (w 0x2b4014425782f6 0x9ac1c54029858e 0x1442a4426b870e 0xb1c0ab838a84db) (w 0x2ac04a85488583 0x55407840958162 0x13a400a40f1858e 0x7d40a384af0922)) (q (w 0x167c2ba84e2802b 0xb16191849682ab 0x169a169c3ab0ac5 0x14c0a642dd8586) (w 0x536247818a80a7 0x424075806b092d 0x842172c357020a 0x3a40d042e98b82)))))) (q (q (q (q (q (w 0xa1400a846881d3 0x10dc1a78442802b 0x42400f861c85db 0xc3e2b8846e861b) (w 0x13da188c4f50bd9 0x7940ca431782be 0x90c06380da832b 0x8440fc81868633)) (q (w 0x16a20c3c48b0942 0xa040b085b70952 0xe0425b82a883f3 0xf7c0f280e88503) (w 0x67414e40e98886 0x12b4182419d80da 0xc5c11b429d88d2 0x3f60bc80fc862f))) (q (q (w 0x9d621f82750519 0x6f6143847b0379 0x1622143c3eb07d9 0xa1c24d85ef02c6) (w 0xdd40f0826504c2 0x99401a81bc850f 0xac415785b70316 0x51c0f084bd0926)) (q (w 0x82c0ee41bd8762 0x6e60dc810683bb 0x144089808b03dd 0x1ac1fe81070376) (w 0xd8c1b0849705ca 0x44e1aa812b06d2 0x109c0f2853105cd 0x13403b816e8377)))) (q (q (q (w 0xff4168817b008e 0x16f2026c05b01aa 0x11fc10a4077815a 0x165c30182c882df) (w 0x109c1ce83a302f2 0xb5c1fe80d483df 0x10fc186420b85a2 0x82c1fe83870716)) (q (w 0xddc06381ef05a2 0xa361aa812b076a 0xb1c06a802d0715 0xd841b842e580ae) (w 0x152416182d5001e 0xb4416782e504d6 0xed41bb80c703de 0xf4c18b41ef8256))) (q (q (w 0xdcc07481bf0532 0xd5420984170836 0x16c2df85048533 0xb5608480d5061a) (w 0x14fc129813d0381 0x17ba09ec53b054a 0x55427e83590be2 0x77417c848b0926)) (q (w 0xebc0f0826504c2 0x109c07e41dd87d2 0x3ce1a080f281fb 0x27604e83430571) (w 0x15d425185c1041d 0xae615484b5096e 0x7d4142847f041d 0x9de0ff8276861b))))) (q (q (q (q (w 0x141a11cc2390529 0x4c42614295875a 0xade11f82b6862f 0xc2a192c2510c35) (w 0x24077430b87c6 0x24e123809281df 0x1f20a5c4550295 0x91c0b9407d8012)) (q (w 0x3600681c282e7 0x12720e1c3f30425 0x4e40e542138792 0xca61d6849a8397) (w 0x58a188c3ab0621 0xbbc12041638566 0x7a61e681e88483 0x1f20a5c2490295))) (q (q (w 0x2a4006407d85de 0x9060578240801b 0x16d2074c29301d1 0xc1411a8519081a) (w 0x5240c3423587d2 0x51c288857509be 0xd7c0f6418786ea 0x99c13d816e8493)) (q (w 0x11bc25682488567 0x13ac19d854c85df 0xeb40b38501046a 0xa14177432b850a) (w 0x104420c823685df 0x79e1b081e68663 0x41a199c4570ac5 0xc4c164406d80da)))) (q (q (q (w 0x11c12282e103e2 0x54a122c2d102ee 0x4ac24c80210c22 0x155a0a9c23b018e) (w 0x65c0824095812a 0xd54139801f0c12 0x17820cbc12b015e 0x7ac18b819f038e)) (q (w 0x234013808b0356 0x2ac058854900ea 0x4ac02d8129065a 0x1a42f98006804f) (w 0x41409a811101d6 0xd5413981970212 0xb6a045c12b015e 0x65406983fd05a2))) (q (q (w 0x14b41f08301060e 0x44c20c81ba8223 0x4ac2968111037e 0x4460f3836906aa) (w 0x13a41e985150691 0x44e1f4850f0622 0xbb407581b908e5 0x5ec168804700f6)) (q (w 0xc8c2a4849700a2 0x4441b8800d064e 0x7c0ae81130aae 0x97c133852306aa) (w 0x158c0f082a50a5a 0x14ec0a383790256 0x5c02540478a6e 0x6a40d3808305e6))))))) (q (q (q (q (q (q (w 0x12240cc847707ae 0x62c01c8137090a 0x38c27c850f0b46 0x1284252859f0922) (w 0xd1410a827f0512 0xec40a381e10572 0x2d42a7855b008e 0x14fc29b85630a76)) (q (w 0x73408a40178a3e 0x106c14c823701fe 0x794173838d0826 0xc24034806b02b2) (w 0xda40f383dd0586 0x14dc1d783550a5a 0x12e0758118808f 0xc8c0e8849704f6))) (q (q (w 0x11c1b8831d064e 0xd542ab83e9075e 0x158c2b48537051a 0x15dc20e40478256) (w 0x10ec1a58119013a 0xddc21381ef06ce 0x101c1cd406b8256 0xd24198851302be)) (q (w 0xe40a040838886 0x12d425b81550946 0x1d42ed4039875e 0x6d40d08259022a) (w 0xb0c18480830336 0xda40f3836307ba 0x20e2ab852d06ce 0x46c1a583510b41)))) (q (q (q (w 0x146c02d8083062e 0xebc01c82b1024a 0xa24035855707d2 0x148c13382b904f6) (w 0x4ac00b8553008e 0x153c28f85470ab6 0x15a429d80b5054a 0x14fc29b856303c2)) (q (w 0xe625182e8802f 0xabc0de84b70a32 0x2760a3828b03c2 0x146c196804d062d) (w 0x156c1c8809d0246 0x99c291812f0a7e 0x784293828b0572 0x1361bc85690a6e))) (q (q (w 0x1342ab818703d9 0x153c28f855b0762 0x149c14582b904ca 0x1362b4853703c2) (w 0xb5410584ed07f9 0xed41bb842704d6 0x514108409d803e 0xe541cd840d05f2)) (q (w 0x14642898471080e 0x155c1f483af03da 0x4bc0268553013a 0x994133852306aa) (w 0x2dc15c825f04c2 0x5c293828b0176 0x147c2a3855b0a7e 0xcec19e80b50a9e))))) (q (q (q (q (w 0x115c2b181e10a76 0x5e22a85370ad2 0x148c02883fd01ad 0x149c133857b0256) (w 0x88c05e830d04a6 0x115c2b181e1002e 0x14dc2a7851f0a76 0x2d415284550ad2)) (q (w 0x5240a181e8802f 0x3bc2a440b78762 0xb7416782d1092e 0xed41bb82c103e2) (w 0x8940af80b70aa6 0x170420484310866 0x15c42ba84df0a66 0xfa425a84b70aae))) (q (q (w 0xabc1f383ef07e2 0x2e405f81250ada 0x14fc291851b050a 0x54c095808b004e) (w 0x153c28f85470ab6 0x5c19d80b5054a 0x115c2b181e10ad2 0x95a05cc4550a6e)) (q (w 0x4ec11980ab0162 0x15b41f48557084e 0x8ec19785230242 0xa2c05e853f03fe) (w 0x158c0f080b90a4e 0x2d419d801708ae 0x15a429b851f0a5a 0x134419f401788aa)))) (q (q (q (w 0xb6c0ef82cb054e 0x97c09880310a36 0x2c426d85df043a 0x8ec0ff853700ae) (w 0x12dc2ba80388173 0x4441b84039896a 0x2ee1aa812b018e 0x10dc0758221037d)) (q (w 0x2ec1938323092e 0x61a05dc3550256 0x155c182845f02d2 0xd5400f815d0176) (w 0x97c13282670a46 0xa942a7855b0572 0x14dc1d8837903c2 0x4ac063853b0ac6))) (q (q (w 0x4941a240e38a3e 0x148c03c82670a36 0xd9c1aa81c90236 0x7c0ae80ba81ff) (w 0x160a00fc12b018e 0xe9c06a81d501f6 0xcfc0c582cb0092 0x129420d856f0922)) (q (w 0x85407e81790942 0x14b400f825f0526 0x51c2b183b106f2 0x4ac06385370a76) (w 0x26411b40bb884e 0x79c165815f00aa 0xc5c19f85a3034a 0x146c2b784910252)))))) (q (q (q (q (q (w 0x85409284a1094a 0x2ec2918267068a 0x784152854f084e 0x31c09580ff028e) (w 0x14dc2b1853b0a3e 0x118419f405588aa 0x8a420581630422 0xf5c1ea81870ba6)) (q (w 0xfa4194831102d2 0x9ec13f80550aae 0x15a400b855b01c6 0x115c2b183b103c2) (w 0x115429b853b028e 0x35401983fc80ab 0x16c03b849f009a 0x47409183550a36))) (q (q (w 0x97c13382af0a46 0x149c14582b90072 0x153c28f853f00aa 0x115c2b181e10ad2) (w 0x115429b853b028e 0x161c25082108073 0x15a400b803903ea 0x115429b853b028e)) (q (w 0x3fc15985228073 0x14dc0a381e106aa 0xa1c1ea8310809b 0x148c00f855707d2) (w 0x151c2ad825f04ce 0xde40f08569054a 0x14ec0a385630762 0xa8c25240558a6e)))) (q (q (q (w 0x1540b78215088e 0x31c0268371063a 0x51c2b183b103c2 0xd6c1ac85370a76) (w 0x15a41af85270256 0x7d42328604809b 0x51c01c804d0a7e 0x14dc2a7851f0a76)) (q (w 0x115c00b84550ad2 0xdc20480b68073 0x173c14780e101ca 0x137c085810d067e) (w 0x12dc233856f0aea 0xabc1f783f1096a 0x4841af828b0ada 0xcbc0a985230a4e))) (q (q (w 0x153c28f85470ab6 0x158c0f08569002e 0xe422a853708ae 0x16c196811e806f) (w 0x49407b851b066e 0x19c091851a809b 0xd5404580af0a4e 0x97c08e804d0a46)) (q (w 0xcfc15482af0596 0x161c23684b50996 0x78400b854f0a3e 0xde429b84570ac6) (w 0xdc29f82850072 0xbf202ac4550ad2 0x84c15e8061063e 0xabc0b084b704aa))))) (q (q (q (q (w 0x146c02481250312 0x151c2ad802701aa 0x14dc1d881e1054a 0xd6c1ae82850ac6) (w 0x9a41af85270256 0x133a030c52304c6 0xc419b821f09b2 0xc602b82db0576)) (q (w 0x87c25c813f0299 0x18410180490552 0xc409a854901aa 0x72403e8241059e) (w 0x5c1a3844106d6 0x155c14283b103c2 0x158c01b853f0656 0x4ac1ac853708ae))) (q (q (w 0x1541af85270116 0xe42a7851f0ad2 0x7ec109403188aa 0x8ac11381a702c2) (w 0x12d425d857109f2 0x146c18e8125055e 0x148c018831706e2 0xd6c293812b0116)) (q (w 0x1541ac835f06ba 0xe401b853f050a 0x153c28f85470762 0x158c0f08569002e) (w 0xc622a853708ae 0x494158847d01f1 0x46c06f80790a36 0xd1c1b381c90232)))) (q (q (q (w 0x128c0b48140806f 0xebc25a84b702aa 0x79c16585fe8073 0x16c19683170106) (w 0xe415881250a36 0x155c1f483af006e 0xae413d828900d6 0x31c023852304ce)) (q (w 0x147c2a3855b0256 0x7842b482a50a9e 0xe629d85370ac6 0xbdc1e8803b0641) (w 0x13e419f83ff059a 0x144c28a812309a6 0xebc0f6856d03a2 0xee14581e107d2))) (q (q (w 0xed404e8029093d 0xec2ab802986ee 0x99c2918355025e 0xa2c15c825f04ca) (w 0x153c28f80390a4e 0x158c0f08569002e 0xc42a9853708ae 0x3a201cc4550a76)) (q (w 0x125c21b80eb09ca 0xd541b883270646 0x10f41c4403b8a5a 0x155c1bb83b503de) (w 0x128c14d840b0ae6 0x4fc25a84b70aea 0x7842b4816f0552 0x14ec13385370ac6))))))))) (q (q (q (q (q (q (q (q (w 0x494102840280ab 0xdc41d7851b063a 0x1ac01b8557062e 0x99c02a827b088e) (w 0x4ac063803b0a46 0xe41ac835f0a4e 0x7842b4854f0a3e 0x154c29b84570ac6)) (q (w 0xde22a853b0062 0x1524082809b05a9 0x7c4135847507fa 0xb2c1f38377076a) (w 0xa7419f844f0aae 0x167429d85690a6e 0x3413680da8073 0xd641af8527026a))) (q (q (w 0xd54097859d0072 0x12cc291846b0a32 0x181412f82670962 0x14fc1298285061a) (w 0x153c28f853b006e 0x7842b48017054a 0x154c29b84570ac6 0x132006c4550062)) (q (w 0xcfc15482af0596 0x161c23684b50996 0x22c29f8523050a 0x15a42a7851f02a6) (w 0x173419f403788aa 0x15bc2138377076a 0xf9c1f484b50aae 0x148c090856d055e)))) (q (q (q (w 0x1362b4828b065e 0x1941c1819f05cd 0xb6c170809b01e6 0xc5c082810901aa) (w 0xd54057805b065a 0x48409185230a36 0xabc165825f023a 0x11b425a833f0552)) (q (w 0xa2c026853f0b0e 0x147c29680370a4e 0xde22a85690a9e 0x9541ec82bf0001) (w 0x8ac0b28161066e 0x12d425b8571099a 0x4942a482af0122 0x9c06a851b00ae))) (q (q (w 0x78415285470ab6 0xa1409585370ac6 0xd7c29381530a7e 0x136291826304d2) (w 0x4d416381570ba1 0x72403e8241009a 0x4ac1ac8347087a 0x147c1af85270116)) (q (w 0x13612f84550a9e 0x5840c1808504a9 0x13e41e9822b034e 0x12ec221857108f2) (w 0x125c1578437096a 0xc741938323024a 0x13418b83710a36 0x156c12f826904c6))))) (q (q (q (q (w 0x14dc2b181e10a8e 0x22c291812b06b2 0x149c0a9853f050a 0x115428f854f06be) (w 0x125c07782f0809b 0x4d416782d1004e 0xf9c16082dd03e2 0x155c2258377076a)) (q (w 0x89c0af81670816 0x12d42b885750456 0x14fc142804d0552 0x149c0a9812b0116) (w 0x154c006803706be 0x115c2b181e10062 0x147c29682a5002e 0x11542b485370a9e))) (q (q (w 0x36228845506da 0x17a422f81d90869 0x5e13381d70aae 0x15d4251822f036d) (w 0xef40ba84270c1e 0xab42ab84b5096e 0x48400b40278bd2 0xff40598523005a)) (q (w 0x17430880dd08c6 0xa2c1af823f0a76 0x9a00bc2b70a4e 0x148c28d826703c6) (w 0x5c08e812f0262 0x8fc293835f0516 0x5e29d805d056e 0x3ac03482c505c5)))) (q (q (q (w 0x42408281350056 0xff2013c05d0a56 0xb61de802700a6 0x101c302833d0a1d) (w 0xc628c85130966 0xcec1ca83990c09 0xeac01883050672 0xc6142837507d2)) (q (w 0xe9417f80050a55 0x2f4236833f0596 0x15a402e852706be 0xd5401640058a7e) (w 0xb612f82670a46 0x23c181802b0569 0x78c28d832d05c6 0x14016830d03b2))) (q (q (w 0x15a4142851f00ba 0x153c00683bd0a7e 0x99c291402b88aa 0xac08e812f0556) (w 0x7d414280310aae 0x158c2a180170a7e 0x147c1bc845708b2 0x14ec2b4800d0a9e)) (q (w 0x32430d401788aa 0x9141fe402b847e 0xc602e8027026a 0x125c0bb80ed05e1) (w 0xf9c191836903e2 0x173c22782e1085e 0x12cc19f85190596 0xd7c05e84c108da)))))) (q (q (q (q (q (w 0xddc16e80310a4e 0xf0c02e852d01e2 0x15a4015853f050a 0xf92018c35508ae) (w 0xe4c17a85fd0862 0xa440ed83ff0802 0x7427881d9066e 0xf6c09f8191090e)) (q (w 0x8440af80190002 0x13e42d981fd02d6 0x14542598471099a 0x7d40c085190a22) (w 0x1b2000c3e9050a 0xc5c00583dd07be 0xc142178359037e 0x2b401980010ae6))) (q (q (w 0xbbc293802707fa 0x148c1aa80310aae 0x97c130826504ce 0xf0c02e85470ab6) (w 0x158c2b4828503ea 0x34015853f08ae 0x5c2a9851f0a9e 0x642000c4550a76)) (q (w 0xb0c096806f0362 0x1d40af80b5058e 0x181417182e1011e 0x15c4196808d0b66) (w 0x7640f184a10a36 0x135c186820f0a4e 0x14b422b85630002 0x7d41e1856900ba)))) (q (q (q (w 0x5c2a9802b0a7e 0x14ec28f854f001a 0x622a836d08aa 0xcca005c0f10741) (w 0x32400585570402 0x99c26b853f0b2a 0x146c2a1835f0516 0x4c409985270a46)) (q (w 0x408e812b025e 0x14b429d80170aa6 0x15a428f854f001a 0x1040a7400188aa) (w 0x14fc05e829f0516 0x91c0b984570a4e 0x11642a1854f0126 0x34296851f0002))) (q (q (w 0x252005c4550ad2 0x115c2b1800b0756 0x147c0498553048e 0xfc1d4854f0a5a) (w 0x11542ad800d0412 0x115c169400b8002 0x45c24f82390aae 0x24c01f85530016)) (q (w 0x14b42ad80010412 0x3422a854f0a3e 0x3d4157400188a2 0x152410380fc8017) (w 0x354304829300ae 0xd5429680c7003e 0x3622c8457025e 0x137c2ba843906fd))))) (q (q (q (q (w 0x15b200bc48d0916 0xf2c091827107e2 0x16dc0c580350616 0xa041308265002e) (w 0x7840a3835f0516 0x12427d8294802f 0x31c00680d50aae 0x4bc2a9853b028e)) (q (w 0x11642a181e10a12 0x3622b85630a6e 0x94c2ce813501ad 0x5c293800d0033) (w 0x11642b185430a12 0x153c228856908ae 0x148c28f812f066a 0x14ec05280a3014e))) (q (q (w 0x151c2ad8001013e 0x3622a85530a6e 0xc1c0848219037d 0x5e22b827306aa) (w 0x27c00b812f0a3d 0x5e00684550002 0x181c0ad80b50171 0x8ec0ff821d0542)) (q (w 0x11642a181210516 0x2da00ec35f0a7e 0x10c421983ef07e2 0x113422780bf0812) (w 0x7e2ba82850b0e 0x7ec0b28161016d 0xd6c113822b081a 0x137c00f833b06ba)))) (q (q (q (w 0x2c25a84b70ae2 0x7e0f080a1050a 0x8c00e836f01b9 0x54c11d81ff0a4e) (w 0x150c2a7801f0a7e 0x115c22c85690ac6 0x5c291851f08a2 0x404f8553001a)) (q (w 0x115429b85470ab6 0x11c1ac803a801b 0x150c0f08451018e 0x115c2b1853708b2) (w 0x4bc22c8019025e 0xed413a8028802f 0x774253401986ee 0x7614581e10492))) (q (q (w 0x97c23684ad0071 0x94c09e80bd08de 0x742ab80190a7e 0x5c293835f0516) (w 0x147c1aa812f0a9e 0x29405180a70a46 0x156c000809f0a76 0x11442b4800d0a8e)) (q (w 0x14dc22c854303c2 0x5e22a84570ac6 0xc6c0f8807f02f9 0x3c19181c3059e) (w 0x4a4304854901de 0xb0416e813503ce 0x54c0958377076a 0x59c26a85728033))))))) (q (q (q (q (q (q (w 0x642ab83e9075e 0x2c25a859f0aea 0x27c0a9853f050a 0x6629b854303c2) (w 0x148a00ec4270395 0x164a00cc08b0032 0xb8416d85bb070a 0xc5c02d834101aa)) (q (w 0xb2c091851b065a 0x11b425a833f055e 0x14fc08280bd0b0e 0xd54197812f04e6) (w 0x7e293828b06be 0x14fc11d849f0039 0xddc1da84c10582 0x15c42ba85570b82))) (q (q (w 0x2c2b684b507d2 0xa2c00f85230242 0x153c00c852706be 0x150c0f080170a3e) (w 0x115c22c85690ac6 0x115429b800d08a2 0x712005c001013e 0x18c0e0400d86b2)) (q (w 0x27c0028135005a 0x158c05a823f00ba 0xa14052852308ae 0x6b406884510ad2) (w 0x9342a78001049e 0x147c00585950302 0x34293400588aa 0x115c2b182ef060a)))) (q (q (q (w 0x18142598519050a 0x2d42ca84510ad2 0x9342a78001035a 0x60422a851f049e) (w 0x1414084400d8016 0xb840b8832d04de 0x113c16583e705be 0x43c293835f067e)) (q (w 0x140788377026a 0x14640068557077a 0xa1425884b308d6 0xd5422885690c0a) (w 0x6b429180b501a2 0x1654127824d014a 0x1740c08001013e 0x2c22a851f0a9e))) (q (q (w 0x85c1af818e800b 0xa0c065821b04be 0x158c29f804303c6 0x54422b849f05fe) (w 0xfc049814f0752 0x150c29380a50a76 0x4ac05a85230a36 0x47409781310266)) (q (w 0x17400285c701b2 0x156c296851f0a9e 0x404f800b08aa 0x16076800e8003) (w 0x161a005c47f0419 0x14f2006c35f017a 0x75412e400f8496 0xf9c18a844f03a6))))) (q (q (q (q (w 0x2d40af85d7073e 0x4ac2b586050b66 0x14a42ac837708a6 0xfec21584290aaa) (w 0x11a42ba81f50016 0x78415484b50ae2 0x12d200bc00f0782 0x5c1e082a9061e)) (q (w 0x14e41db800f03c2 0xa14277400f84a2 0x17d41b8400f801e 0x3c2a0401786c6) (w 0x294155400f8486 0x4fc1b983888033 0x12442748185072e 0x7e1d9838a803b))) (q (q (w 0x42011c3b9039d 0x108401140278002 0x1e00380268047 0x9e1dc82cf05b1) (w 0xa608182790211 0x6ca00fc377003d 0xb1c0c982e3064e 0xb60b685588057)) (q (w 0x14941e080a50571 0xce09185fa8063 0x131201ac0ad01a9 0x59c11a40378152) (w 0x68a01cc3af050a 0x146428984b3080e 0x102427b403b8896 0xee14283e90076)))) (q (q (q (w 0x15b2020c18d0a71 0xa5c0e5404786be 0x9a026c1ff0542 0x4e4026402785d6) (w 0xae02c802a809b 0x422029c05d05c1 0xa613e8029035e 0x1e07580e7000d)) (q (w 0x12a023c28b008d 0x59c2db404b824e 0x155429c85590036 0x6e1df83c70772) (w 0x151429283c10031 0x7d408e8133025e 0x44017817e8033 0x33c04b83a50086))) (q (q (w 0x10e1d583b6805f 0x148429c84250aa1 0x108c2c5855080ab 0x15629c8055097e) (w 0x14c12482cb0b71 0x10941b7852900e6 0x14842a883c7064a 0x116c2b280550af2)) (q (w 0x2242ac84530ad6 0x13c00840538a72 0xbbc00c852908c6 0xf1c0a5802b0a7a) (w 0xfa015c05d050a 0xbc02185c90032 0xf1c2af802b0aaa 0x150429082850ab2)))))) (q (q (q (q (q (w 0x15441e3816d04b6 0x15e41db845b0ad6 0x10429c805308a6 0xbe09783c08057) (w 0x4201fc0870101 0x184400280418042 0x173c2a0842f0486 0xcc25a8575001a)) (q (w 0x1544193832d0a3a 0xda41b585790056 0x16229856b06de 0x14021c3230aa1) (w 0x114c2b5835f0062 0xac2bc83b703c2 0x90c2ce80c2800b 0xcc25a800d0a82))) (q (q (w 0x142a8832d0a3a 0xedc0f0835f0062 0x15ac1b7802b0af2 0x1c082400588a6) (w 0xf041918327015a 0x440e0855104be 0x31c06280c10a82 0x784229856b016a)) (q (w 0xdac0158579076e 0x1844020400786de 0x1ec0ce40418486 0x12c12f8585020e) (w 0x27c0d2830d01d6 0x8242b580110c12 0x3a025c54101de 0xc01085c301d6)))) (q (q (q (w 0xcb407780410096 0x117422982fb064e 0xac2bc83b703c2 0x15441b7836906d6) (w 0x142948043000e 0x5c23a803e800b 0xc642f5822d0236 0x150429480c70486)) (q (w 0x15e413d82850516 0xda41b584530ad6 0x1442a8400786de 0x35c01080ab0022) (w 0x5e2be824b01b6 0x1cc01c802d0aa1 0x2400180c503ee 0x15ac1db85790056))) (q (q (w 0x1cc01c400388a6 0x5b400885590182 0xedc2bc802b0202 0x92c00184530ad6) (w 0x7fc2ef40038aa2 0xc2a080098186 0x142be824b002e 0x22002c36f000e)) (q (w 0x1502003c57d0496 0xe2be80070006 0xcc003c00d0969 0x15e4229856b0516) (w 0x17c0d440098056 0x1c42aa825f07ae 0x4c13b84db027e 0x30c0ff823d00e6))))) (q (q (q (q (w 0x12ec23380090a82 0x14741458033096a 0x4c406685250a52 0x92c001812f0256) (w 0x15ac2a5855f0afa 0x15e41db81e108a6 0xc2001c0b50056 0x4ac294828b00e6)) (q (w 0x784229856b025e 0xc0158579076e 0xc42ce85508013 0x30c29480730516) (w 0x114c2b580c70486 0xac2bc83b703c2 0x120a004c0090006 0xcc19f851d0596))) (q (q (w 0xbca009c52900e6 0x15540fc83b10426 0xaec163835b06ba 0x15c16582e3067e) (w 0x3140608011004a 0x152c2a8801b0026 0x7041308285000a 0x137c01583b703c2)) (q (w 0x12d4258846b0956 0x242a086050ae2 0x2d4229856b0006 0xf4c00e40038af2) (w 0xfa40b381e10076 0x15c01a4009875e 0x2a416880108027 0x7600980d505c2)))) (q (q (q (w 0x11400684c90a51 0x1440c580110916 0xf04009801d0092 0x51c1d8800b04be) (w 0xac0f08555004e 0x640fa8003000a 0x15ac2a8801b050a 0x361db857908a6)) (q (w 0xb3c00f80450051 0x34c008802305ae 0x3c172801d00a2 0x108400685d906ee) (w 0x1422e802b0302 0x6411182090006 0x15ac2a8801b050a 0x161db857908a6))) (q (q (w 0x5425780090aa9 0x6c002855908d2 0x15e401582850aa2 0x16229856b076e) (w 0x81c005802f0081 0x8b4119827b03e6 0xac2bc83b703c2 0x18342aa82430846)) (q (w 0x47401b80408013 0x78415482af0782 0x16dc24884bb0486 0x1554015800902be) (w 0x261db85790c1a 0x14a4103812b0081 0x2413d828b0462 0x108c229856b0af2)))))))) (q (q (w 0x142a085510486 0xfa402340058006 0x15ec08e85590a52 0x4401e847502f6) (w 0x13411980ab0162 0x15ac22e842303fe 0x15e41db81e108a6 0x15f412580030056)) (q (w 0x1c2944009800a 0x78408e812b055e 0x1504142802b076e 0x114c2b585790012) (w 0x14840018005002e 0x10ace 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1652298 : (runProg 5 (evenMask 217) (s1652298,get4 s1652298 0) p1652298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h44 h58 h59 h62 h112 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u44 (R u43 (R u42 Z2224 42) 43) 44)
  have u36 := (R u44 (R u43 (R u42 Z2225 42) 43) 44)
  have u60 := (R u44 (R u43 (R u42 Z2226 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2227 42) 43) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1268 121),(R Z2883 u64 64),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z349 u69 69),Z1558,Z3467,(R Z349 u69 69)⟩,⟨Z715,(R u101 Z1937 101),Z3841,Z715⟩,⟨Z989,(R Z2567 u58 58),Z989,Z989⟩⟩,⟨⟨(R u65 Z63 65),(R Z1340 u122 122),(R u121 Z3027 121),(R u65 Z63 65)⟩,⟨(R u42 Z466 42),Z1603,Z3563,(R u42 Z466 42)⟩,⟨Z780,(R (R Z2033 u36 36) u48 48),(R (R Z3938 u12 12) u62 62),Z780⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2643,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1429,(R u128 Z3200 128),(R u65 Z128 65)⟩,⟨Z539,(R u42 Z1732 42),Z3661,Z539⟩,⟨Z894,(R u101 Z2317 101),(R Z4063 u62 62),Z894⟩,⟨(R u21 Z1133 21),Z2688,(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨Z262,Z1501,Z3318,Z262⟩,⟨Z619,(R Z1869 u108 108),Z3780,Z619⟩,⟨Z941,(R u112 Z2412 112),(R Z4159 u62 62),Z941⟩,⟨Z1200,Z2799,Z1200,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,(R u57 Z2923 57),(R u65 Z25 65)⟩,⟨Z400,Z1562,Z3505,Z400⟩,⟨Z723,Z1957,Z3868,Z723⟩,⟨(R Z1014 u28 28),(R Z2589 u122 122),(R Z1014 u28 28),(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1365 u28 28) u59 59),(R u128 Z3085 128),(R u65 Z67 65)⟩,⟨Z486,(R (R Z1628 u28 28) u64 64),Z3572,Z486⟩,⟨Z808,Z2050,(R Z3979 u62 62),Z808⟩,⟨Z1102,Z2647,Z1102,Z1102⟩⟩,⟨⟨Z141,Z1435,(R (R Z3232 u59 59) u64 64),Z141⟩,⟨Z546,(R Z1763 u106 106),Z3694,Z546⟩,⟨Z899,(R (R Z2353 u48 48) u62 62),(R Z4098 u60 60),Z899⟩,⟨(R u85 Z1159 85),(R u37 (R u21 Z2710 21) 37),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨Z291,Z1514,Z3327,Z291⟩,⟨Z647,(R u37 (R Z1888 u5 5) 37),Z3789,Z647⟩,⟨Z946,(R u128 (R u112 Z2469 112) 128),(R Z4166 u60 60),Z946⟩,⟨Z1220,Z2811,Z1220,Z1220⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1312 u28 28) u58 58),(R u121 Z2935 121),(R (R u65 Z34 65) u69 69)⟩,⟨Z406,Z1580,Z3512,Z406⟩,⟨Z763,(R u101 Z1987 101),Z3882,Z763⟩,⟨Z1038,Z2594,Z1038,Z1038⟩⟩,⟨⟨(R u65 Z71 65),Z1390,(R u57 Z3117 57),(R u65 Z71 65)⟩,⟨Z499,(R (R Z1632 u28 28) u64 64),Z3578,Z499⟩,⟨(R u112 Z821 112),(R (R Z2112 u106 106) u107 107),(R Z4014 u62 62),(R u112 Z821 112)⟩,⟨(R u85 Z1108 85),Z2660,(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z176,Z1440,(R u128 (R u112 Z3293 112) 128),Z176⟩,⟨Z597,Z1801,Z3716,Z597⟩,⟨Z923,(R u112 Z2369 112),(R (R Z4112 u36 36) u62 62),Z923⟩,⟨(R u85 Z1169 85),(R u101 (R u85 Z2742 85) 101),(R u85 Z1169 85),(R u85 Z1169 85)⟩⟩,⟨⟨Z305,Z1544,Z3339,Z305⟩,⟨(R Z669 u69 69),(R u101 Z1898 101),Z3817,(R Z669 u69 69)⟩,⟨Z969,(R u112 (R Z2483 u108 108) 112),Z969,Z969⟩,⟨Z1234,Z2815,Z1234,Z1234⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1336 u122 122),(R u121 Z2941 121),(R u1 Z43 1)⟩,⟨(R u65 Z437 65),Z1596,Z3521,(R u65 Z437 65)⟩,⟨Z773,(R u101 Z2000 101),Z3886,Z773⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2618 u59 59),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1422,(R u121 Z3138 121),(R u1 Z102 1)⟩,⟨(R u43 Z528 43),(R u101 (R u65 Z1703 65) 101),Z3616,(R u43 Z528 43)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u44 (R u43 Z2175 43) 44),(R Z4032 u62 62),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),Z2681,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨Z183,(R u85 Z1481 85),(R u128 (R u112 Z3306 112) 128),Z183⟩,⟨(R Z615 u108 108),(R Z1865 u108 108),Z3756,(R Z615 u108 108)⟩,⟨Z930,Z2382,(R Z4152 u62 62),Z930⟩,⟨Z1182,(R Z2777 u62 62),Z1182,Z1182⟩⟩,⟨⟨Z335,Z1548,Z3395,Z335⟩,⟨Z694,(R u37 Z1911 37),Z3829,Z694⟩,⟨Z980,Z2541,Z980,Z980⟩,⟨(R u57 Z1245 57),Z2856,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1271 121),(R Z2884 u64 64),(R u65 Z19 65)⟩,⟨Z368,Z1559,Z3495,Z368⟩,⟨Z719,(R u101 Z1938 101),Z3854,Z719⟩,⟨Z999,Z2579,Z999,Z999⟩⟩,⟨⟨(R u65 Z64 65),Z1341,(R u121 Z3029 121),(R u65 Z64 65)⟩,⟨(R u42 Z469 42),Z1604,Z3564,(R u42 Z469 42)⟩,⟨Z785,(R u112 Z2042 112),(R Z3958 u60 60),Z785⟩,⟨(R u21 Z1078 21),Z2644,(R u21 Z1078 21),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1430,(R Z3209 u122 122),(R u65 Z129 65)⟩,⟨Z541,Z1750,Z3668,Z541⟩,⟨Z896,(R u101 Z2320 101),(R Z4076 u60 60),Z896⟩,⟨(R u21 Z1144 21),Z2689,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z284,Z1503,Z3321,Z284⟩,⟨Z621,(R Z1870 u108 108),Z3783,Z621⟩,⟨Z943,(R u112 Z2417 112),(R Z4162 u60 60),Z943⟩,⟨Z1202,Z2802,Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1305,(R u57 Z2925 57),(R u65 Z27 65)⟩,⟨Z401,Z1563,Z3508,Z401⟩,⟨Z747,(R u37 Z1970 37),Z3875,Z747⟩,⟨(R Z1015 u28 28),(R Z2591 u122 122),(R Z1015 u28 28),(R Z1015 u28 28)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1366 u28 28) u59 59),(R u128 Z3096 128),(R u65 Z68 65)⟩,⟨Z488,(R (R Z1629 u28 28) u64 64),Z3574,Z488⟩,⟨(R u112 Z810 112),(R u112 Z2054 112),(R Z4011 u60 60),(R u112 Z810 112)⟩,⟨(R u85 Z1105 85),Z2648,(R u85 Z1105 85),(R u85 Z1105 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1436,(R (R Z3233 u59 59) u64 64),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z564 u107 107),Z1765,Z3707,(R Z564 u107 107)⟩,⟨Z906,(R u112 Z2358 112),(R Z4099 u62 62),Z906⟩,⟨(R u85 Z1166 85),(R u37 (R u21 Z2716 21) 37),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z293,Z1517,Z3328,Z293⟩,⟨Z648,(R u101 Z1889 101),Z3792,Z648⟩,⟨Z954,(R u128 (R u112 Z2475 112) 128),(R Z4167 u62 62),Z954⟩,⟨Z1230,Z2812,Z1230,Z1230⟩⟩⟩,⟨⟨⟨Z35,(R Z1313 u58 58),(R u121 Z2936 121),Z35⟩,⟨(R u1 Z408 1),Z1584,Z3515,(R u1 Z408 1)⟩,⟨Z765,(R u101 Z1988 101),Z3883,Z765⟩,⟨Z1039,Z2598,Z1039,Z1039⟩⟩,⟨⟨Z88,Z1391,(R u57 Z3118 57),Z88⟩,⟨(R Z510 u106 106),(R u37 (R u1 Z1672 1) 37),Z3579,(R Z510 u106 106)⟩,⟨(R u112 Z822 112),(R u44 (R u42 Z2128 42) 44),Z4017,(R u112 Z822 112)⟩,⟨(R u85 Z1109 85),Z2675,(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨Z177,Z1442,(R u128 (R u112 Z3296 112) 128),Z177⟩,⟨Z605,(R Z1817 u107 107),Z3719,Z605⟩,⟨Z924,(R u112 Z2370 112),(R Z4145 u60 60),Z924⟩,⟨(R u85 Z1170 85),Z2753,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z308,Z1545,Z3341,Z308⟩,⟨(R Z670 u69 69),(R u101 (R Z1904 u69 69) 101),Z3826,(R Z670 u69 69)⟩,⟨Z970,Z2488,Z970,Z970⟩,⟨Z1235,Z2849,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1337 u122 122),(R u121 Z2943 121),(R u1 Z44 1)⟩,⟨(R u65 Z443 65),Z1597,Z3524,(R u65 Z443 65)⟩,⟨Z775,Z2009,(R Z3915 u60 60),Z775⟩,⟨(R u85 Z1060 85),(R Z2619 u59 59),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1423,(R u128 Z3187 128),(R u1 Z103 1)⟩,⟨(R u43 Z530 43),Z1712,Z3617,(R u43 Z530 43)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 (R u43 Z2177 43) 44),(R Z4047 u60 60),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1128,Z2682,Z1128,Z1128⟩⟩,⟨⟨Z185,(R u85 Z1487 85),(R u128 (R u112 Z3307 112) 128),Z185⟩,⟨(R Z616 u108 108),(R Z1866 u108 108),Z3763,(R Z616 u108 108)⟩,⟨Z932,(R u43 Z2394 43),(R Z4156 u60 60),Z932⟩,⟨Z1188,(R Z2778 u62 62),Z1188,Z1188⟩⟩,⟨⟨Z343,Z1553,Z3408,Z343⟩,⟨Z703,(R u37 Z1913 37),Z3830,Z703⟩,⟨Z982,(R Z2562 u58 58),Z982,Z982⟩,⟨(R u57 Z1248 57),Z2859,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1274 121),(R Z2885 u64 64),(R u65 Z21 65)⟩,⟨Z379,Z1560,Z3500,Z379⟩,⟨Z720,(R u101 Z1940 101),Z3861,Z720⟩,⟨(R Z1011 u28 28),Z2583,(R Z1011 u28 28),(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1363 u28 28) u59 59),(R u121 Z3038 121),(R u65 Z65 65)⟩,⟨(R u42 Z478 42),Z1606,Z3568,(R u42 Z478 42)⟩,⟨Z791,Z2044,(R Z3959 u62 62),Z791⟩,⟨(R u21 Z1080 21),Z2645,(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1432,Z3211,(R u65 Z130 65)⟩,⟨Z543,Z1751,Z3670,Z543⟩,⟨Z897,Z2325,(R Z4077 u62 62),Z897⟩,⟨(R u85 Z1156 85),Z2692,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z287,Z1511,Z3322,Z287⟩,⟨Z622,(R u37 Z1873 37),Z3784,Z622⟩,⟨Z944,(R Z2434 u107 107),(R Z4163 u62 62),Z944⟩,⟨Z1214,Z2803,Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1310 u28 28) u58 58),(R u57 Z2927 57),(R u65 Z31 65)⟩,⟨Z404,Z1566,Z3509,Z404⟩,⟨Z749,(R u37 Z1971 37),Z3880,Z749⟩,⟨Z1028,(R Z2592 u122 122),Z1028,Z1028⟩⟩,⟨⟨(R u65 Z69 65),Z1388,(R (R Z3102 u108 108) u122 122),(R u65 Z69 65)⟩,⟨Z496,(R Z1630 u64 64),Z3575,Z496⟩,⟨Z814,(R u112 Z2055 112),(R Z4012 u60 60),Z814⟩,⟨(R u85 Z1106 85),Z2651,(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨Z174,Z1437,(R (R Z3234 u59 59) u64 64),Z174⟩,⟨Z592,(R u43 Z1782 43),Z3708,Z592⟩,⟨Z920,(R u112 Z2359 112),(R Z4100 u62 62),Z920⟩,⟨(R u85 Z1167 85),(R u37 (R u21 Z2719 21) 37),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1533,Z3333,(R Z296 u69 69)⟩,⟨Z651,(R u101 Z1891 101),Z3810,Z651⟩,⟨Z962,(R u128 (R u112 Z2477 112) 128),Z962,Z962⟩,⟨Z1232,Z2813,Z1232,Z1232⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1314 u28 28) u58 58),(R u121 Z2938 121),(R u1 Z37 1)⟩,⟨(R Z429 u41 41),Z1591,Z3517,(R Z429 u41 41)⟩,⟨Z771,(R u101 Z1996 101),Z3884,Z771⟩,⟨Z1040,(R Z2615 u59 59),Z1040,Z1040⟩⟩,⟨⟨(R u1 Z91 1),Z1392,(R u57 Z3124 57),(R u1 Z91 1)⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),Z3614,Z512⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 (R u42 Z2132 42) 44),Z4019,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1110 85),Z2676,(R u85 Z1110 85),(R u85 Z1110 85)⟩⟩,⟨⟨Z180,(R u21 Z1449 21),(R u128 (R u112 Z3302 112) 128),Z180⟩,⟨(R Z613 u108 108),Z1845,Z3722,(R Z613 u108 108)⟩,⟨Z925,(R u112 Z2371 112),(R Z4146 u62 62),Z925⟩,⟨(R u85 Z1171 85),Z2765,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z331,Z1546,Z3351,Z331⟩,⟨Z683,(R u37 Z1907 37),Z3827,Z683⟩,⟨Z971,(R u57 Z2490 57),Z971,Z971⟩,⟨(R u57 Z1239 57),Z2851,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1338 u122 122),(R (R u121 Z2945 121) u122 122),(R u1 Z45 1)⟩,⟨(R u65 Z450 65),Z1601,Z3525,(R u65 Z450 65)⟩,⟨Z777,Z2011,(R Z3916 u62 62),Z777⟩,⟨(R u85 Z1062 85),Z2641,(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1424,(R u128 Z3198 128),(R u65 Z117 65)⟩,⟨(R u43 Z531 43),(R u42 Z1729 42),Z3619,(R u43 Z531 43)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u44 (R u43 Z2179 43) 44),(R Z4048 u62 62),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1130 21),Z2683,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z187,Z1496,(R u128 (R u112 Z3309 112) 128),Z187⟩,⟨(R Z617 u108 108),Z1867,Z3775,(R Z617 u108 108)⟩,⟨Z933,(R u43 Z2399 43),(R Z4157 u60 60),Z933⟩,⟨Z1194,Z2796,Z1194,Z1194⟩⟩,⟨⟨Z344,Z1556,Z3452,Z344⟩,⟨Z704,Z1931,Z3832,Z704⟩,⟨Z983,(R Z2563 u58 58),Z983,Z983⟩,⟨(R u57 Z1251 57),Z2863,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z1277 121),(R u128 Z2900 128),(R u65 Z23 65)⟩,⟨Z386,Z1561,Z3501,Z386⟩,⟨Z721,(R u101 Z1941 101),Z3866,Z721⟩,⟨(R Z1013 u28 28),(R Z2588 u122 122),(R Z1013 u28 28),(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1364 u28 28) u59 59),(R u121 Z3040 121),(R u65 Z66 65)⟩,⟨(R u42 Z479 42),(R Z1627 u28 28),Z3570,(R u42 Z479 42)⟩,⟨Z804,(R u112 Z2048 112),(R Z3978 u60 60),Z804⟩,⟨(R u21 Z1085 21),Z2646,(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨Z139,Z1434,Z3231,Z139⟩,⟨Z544,Z1754,Z3672,Z544⟩,⟨Z898,Z2329,(R Z4097 u60 60),Z898⟩,⟨(R u85 Z1157 85),Z2693,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z288,Z1512,Z3325,Z288⟩,⟨Z645,(R u37 Z1879 37),Z3787,Z645⟩,⟨Z945,(R u128 (R u112 Z2464 112) 128),(R (R Z4165 u60 60) u62 62),Z945⟩,⟨Z1215,Z2806,Z1215,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1311 u28 28) u58 58),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R u65 Z32 65)⟩,⟨Z405,Z1569,Z3510,Z405⟩,⟨Z761,(R u101 Z1985 101),Z3881,Z761⟩,⟨Z1036,(R Z2593 u122 122),Z1036,Z1036⟩⟩,⟨⟨(R u65 Z70 65),Z1389,Z3105,(R u65 Z70 65)⟩,⟨Z497,(R (R Z1631 u28 28) u64 64),Z3577,Z497⟩,⟨(R u112 Z816 112),(R u121 Z2109 121),(R Z4013 u62 62),(R u112 Z816 112)⟩,⟨(R u85 Z1107 85),Z2654,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z175,Z1439,(R (R Z3236 u59 59) u64 64),Z175⟩,⟨Z593,Z1797,Z3715,Z593⟩,⟨Z922,Z2365,(R (R Z4111 u36 36) u60 60),Z922⟩,⟨(R u85 Z1168 85),(R u101 (R u85 Z2736 85) 101),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1536,Z3337,(R Z298 u69 69)⟩,⟨Z657,(R u101 Z1895 101),Z3816,Z657⟩,⟨Z968,(R u128 (R u112 Z2481 112) 128),Z968,Z968⟩,⟨Z1233,Z2814,Z1233,Z1233⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1331,(R u121 Z2939 121),(R u1 Z42 1)⟩,⟨(R u65 Z434 65),Z1592,Z3519,(R u65 Z434 65)⟩,⟨Z772,(R u101 Z1998 101),Z3885,Z772⟩,⟨Z1041,(R Z2616 u59 59),Z1041,Z1041⟩⟩,⟨⟨(R u1 Z101 1),Z1393,(R u121 Z3137 121),(R u1 Z101 1)⟩,⟨(R u43 Z525 43),(R u101 (R u65 Z1698 65) 101),Z3615,(R u43 Z525 43)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R Z4031 u60 60),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1111 85),Z2677,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z182,(R u85 Z1475 85),(R u128 (R u112 Z3304 112) 128),Z182⟩,⟨(R Z614 u108 108),Z1848,Z3747,(R Z614 u108 108)⟩,⟨Z929,Z2375,(R Z4151 u60 60),Z929⟩,⟨Z1180,Z2766,Z1180,Z1180⟩⟩,⟨⟨Z333,Z1547,Z3357,Z333⟩,⟨Z687,(R u37 Z1908 37),Z3828,Z687⟩,⟨Z972,(R u121 Z2516 121),Z972,Z972⟩,⟨(R u57 Z1242 57),Z2853,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1339 u122 122),(R u121 Z3026 121),(R u65 Z62 65)⟩,⟨Z459,Z1602,Z3531,Z459⟩,⟨Z779,Z2027,(R (R Z3937 u12 12) u60 60),Z779⟩,⟨(R u85 Z1066 85),Z2642,(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1428,(R u128 Z3199 128),(R u65 Z125 65)⟩,⟨(R u43 Z532 43),(R u42 Z1730 42),Z3620,(R u43 Z532 43)⟩,⟨Z883,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R Z4062 u60 60),Z883⟩,⟨(R u21 Z1131 21),Z2687,(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z261,Z1500,Z3317,Z261⟩,⟨Z618,(R Z1868 u108 108),Z3776,Z618⟩,⟨Z936,(R u43 Z2401 43),(R Z4158 u62 62),Z936⟩,⟨Z1199,Z2797,Z1199,Z1199⟩⟩,⟨⟨Z346,Z1557,Z3460,Z346⟩,⟨Z705,(R u101 Z1932 101),Z3835,Z705⟩,⟨Z988,(R Z2565 u58 58),Z988,Z988⟩,⟨(R u121 Z1265 121),(R Z2881 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1652298 ok1652298)
